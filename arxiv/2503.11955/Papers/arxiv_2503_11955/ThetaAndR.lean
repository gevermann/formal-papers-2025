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

public import Papers.arxiv_2503_11955.Defs
public import PaperLib.NumberTheory.ModularForms.MordellIntegral
public import PaperLib.NumberTheory.ModularForms.MatrixTheta
public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
public import PaperLib.NumberTheory.ModularForms.EtaMultiplier

import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Normed.Group.InfiniteSum
import TauCeti.Analysis.Complex.Sqrt

/-!
# Transformation Laws for $\nu_{N,k}$, $\Phi_N$, $h$, and $R$

This module formalizes the theta-series and Mordell/completion transformation lemmas from
Section 3 of G. Shibukawa and S. Tsuchimi, *"A generalization of Zwegers' multivariable
$\mu$-function"* (`arXiv:2503.11955`), proved under standard Lean axioms on canonical
`Mathlib`/`PaperLib` carriers.

## Main declarations

* `h_add_one`, `h_add_tau`, `h_unique`: Mordell integral transformations and uniqueness
  (Lemma 3).
* `sHatInvCosetEquiv`, `summable_nuShift`, `nuShift_add_N`, `nuShift_eq_matrixTheta`,
  `dualMatrixTheta_sHat_eq_sum_nuShift`, `nuShift_add_one`, `nuShift_add_tau`,
  `nuShift_add_one_tau`, `nuShift_S_smul`: properties and modular transformations of
  $\nu_{N,k}$ (Lemma 4).
* `phiVec_add_one`, `phiVec_add_tau`, `phiVec_add_one_tau`, `phiVec_S_smul`: modular and
  quasi-periodic transformations of $\Phi_N$ (Proposition 2).
* `zwegersR_add_one`, `zwegersR_add_tau`, `zwegersR_add_one_tau`, `zwegersR_S_transform`:
  transformation laws for Zwegers' completion $R(u;\tau)$ (Lemma 5).
* `zwegersR_mul_sq`, `zwegersR_div_relation`: level-$N$ decomposition identity for $R(u;\tau/N)$
  (Lemma 6).

## Source correspondence

* Section 3 (`main.tex:1257-1675`).
-/

namespace Papers.arxiv_2503_11955

open Complex Matrix
open scoped UpperHalfPlane Real

public section

/-! ### 1. Lemma 3: Functional Equations and Uniqueness of the Mordell Integral -/

/-- First Mordell functional equation under $u \mapsto u + 1$ (`main.tex:1268-1269`). -/
theorem h_add_one (u : ℂ) (τ : ℍ) :
    ModularForm.mordellIntegral u τ + ModularForm.mordellIntegral (u + 1) τ =
      (2 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) * cexp (π * I / (τ : ℂ) * (u + 1 / 2) ^ 2) :=
  ModularForm.mordellIntegral_add_one u τ

/-- Second Mordell functional equation under $u \mapsto u + \tau$ (`main.tex:1271-1272`). -/
theorem h_add_tau (u : ℂ) (τ : ℍ) :
    ModularForm.mordellIntegral u τ +
        cexp (-2 * π * I * u - π * I * (τ : ℂ)) * ModularForm.mordellIntegral (u + τ) τ =
      2 * cexp (-π * I * u - π * I * (τ : ℂ) / 4) :=
  ModularForm.mordellIntegral_add_tau u τ

/-- Liouville uniqueness characterization of the Mordell integral (`main.tex:1274`). -/
theorem h_unique {τ : ℍ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h1 : ∀ u : ℂ, f u + f (u + 1) =
      (2 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) * cexp (π * I / (τ : ℂ) * (u + 1 / 2) ^ 2))
    (h2 : ∀ u : ℂ, f u + cexp (-2 * π * I * u - π * I * (τ : ℂ)) * f (u + (τ : ℂ)) =
      2 * cexp (-π * I * u - π * I * (τ : ℂ) / 4)) :
    ∀ u : ℂ, f u = ModularForm.mordellIntegral u τ :=
  ModularForm.mordellIntegral_unique hf h1 h2

/-! ### 2. Upper Half-Plane Scaling and Algebraic Helpers -/

/-- Rescaling $\tau \mapsto N \tau$ on the upper half-plane for $N > 0$. -/
noncomputable def mulUpperHalfPlane {N : ℕ} (hN : 0 < N) (τ : ℍ) : ℍ :=
  ⟨(N : ℂ) * (τ : ℂ), by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hN) τ.im_pos⟩

@[simp]
lemma coe_mulUpperHalfPlane {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    ((mulUpperHalfPlane hN τ : ℍ) : ℂ) = (N : ℂ) * (τ : ℂ) := by
  rw [mulUpperHalfPlane]

@[simp]
lemma im_mulUpperHalfPlane {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    (mulUpperHalfPlane hN τ).im = (N : ℝ) * τ.im := by
  rw [← UpperHalfPlane.coe_im, coe_mulUpperHalfPlane]; simp

/-- Rescaling $\tau \mapsto \tau / N$ on the upper half-plane for $N > 0$. -/
noncomputable def divUpperHalfPlane {N : ℕ} (hN : 0 < N) (τ : ℍ) : ℍ :=
  ⟨(τ : ℂ) / (N : ℂ), by
    have h : ((τ : ℂ) / (N : ℂ)).im = τ.im / (N : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, UpperHalfPlane.coe_im]
    rw [h]; exact div_pos τ.im_pos (Nat.cast_pos.mpr hN)⟩

@[simp]
lemma coe_divUpperHalfPlane {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    ((divUpperHalfPlane hN τ : ℍ) : ℂ) = (τ : ℂ) / (N : ℂ) := by
  rw [divUpperHalfPlane]

@[simp]
lemma im_divUpperHalfPlane {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    (divUpperHalfPlane hN τ).im = τ.im / (N : ℝ) := by
  rw [← UpperHalfPlane.coe_im, coe_divUpperHalfPlane, ← Complex.ofReal_natCast,
    Complex.div_ofReal_im, UpperHalfPlane.coe_im]

lemma mulUpperHalfPlane_divUpperHalfPlane {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    mulUpperHalfPlane hN (divUpperHalfPlane hN τ) = τ := by
  apply UpperHalfPlane.ext
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [coe_mulUpperHalfPlane, coe_divUpperHalfPlane, mul_div_cancel₀ _ hN0]

lemma mulUpperHalfPlane_mulUpperHalfPlane {N : ℕ} (hN : 0 < N) (τ : ℍ) :
    mulUpperHalfPlane (Nat.mul_pos hN hN) τ = mulUpperHalfPlane hN (mulUpperHalfPlane hN τ) := by
  apply UpperHalfPlane.ext
  simp [coe_mulUpperHalfPlane, Nat.cast_mul, mul_assoc]

private lemma coe_modular_T_smul (τ : ℍ) :
    ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  push_cast; ring

private lemma coe_modular_S_smul (τ : ℍ) :
    ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]; simp [neg_div]

/-! ### 3. Lemma 4: Lattice Cosets and Modular Transformations of $\nu_{N,k}$ -/

/-- Coset decomposition $\mathbb{Z}^{N-1} \simeq \bigsqcup_{k=0}^{N-1} (\mathbb{Z}^{N-1} + e_k)$
induced by $\widehat{S}$ (`main.tex:1384-1385`), valid for all $N > 0$. -/
def sHatInvCosetEquiv {N : ℕ} (hN : 0 < N) :
    Fin N × (Fin (N - 1) → ℤ) ≃ (Fin (N - 1) → ℤ) where
  toFun p i := p.2 i + (∑ j : Fin (N - 1), p.2 j) + (p.1 : ℤ)
  invFun n :=
    let s : ℤ := ∑ j : Fin (N - 1), n j
    let k : ℤ := (-s) % (N : ℤ)
    let q : ℤ := (-s) / (N : ℤ)
    have hk0 : 0 ≤ k := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hN.ne')
    have hkN : k < (N : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hN)
    (⟨k.toNat, by omega⟩, fun i ↦ n i + q)
  left_inv p := by
    rcases p with ⟨k, m⟩
    dsimp only
    have hsum : ∑ i : Fin (N - 1), (m i + ∑ j : Fin (N - 1), m j + (k : ℤ)) =
        (N : ℤ) * ((∑ j : Fin (N - 1), m j) + (k : ℤ)) - (k : ℤ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hcard : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
      rw [hcard]; ring
    have hneg : -(∑ i : Fin (N - 1), (m i + ∑ j : Fin (N - 1), m j + (k : ℤ))) =
        (k : ℤ) + (N : ℤ) * (-((∑ j : Fin (N - 1), m j) + (k : ℤ))) := by
      rw [hsum]; ring
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg _
    have hkN : (k : ℤ) < (N : ℤ) := by exact_mod_cast k.isLt
    have hmod : (-(∑ i : Fin (N - 1), (m i + ∑ j : Fin (N - 1), m j + (k : ℤ)))) % (N : ℤ) =
        (k : ℤ) := by
      rw [hneg, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hk0 hkN]
    have hdiv : (-(∑ i : Fin (N - 1), (m i + ∑ j : Fin (N - 1), m j + (k : ℤ)))) / (N : ℤ) =
        -((∑ j : Fin (N - 1), m j) + (k : ℤ)) := by
      rw [hneg, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr hN.ne'),
        Int.ediv_eq_zero_of_lt hk0 hkN, zero_add]
    ext1
    · ext; dsimp only; rw [hmod, Int.toNat_natCast]
    · funext i; dsimp only; rw [hdiv]; ring
  right_inv n := by
    funext i
    dsimp only
    set s : ℤ := ∑ j : Fin (N - 1), n j
    set q : ℤ := (-s) / (N : ℤ)
    set k : ℤ := (-s) % (N : ℤ)
    have hN0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hN.ne'
    have hk0 : 0 ≤ k := Int.emod_nonneg _ hN0
    have hdiv_mod : (N : ℤ) * q + k = -s := Int.mul_ediv_add_emod (-s) (N : ℤ)
    have hsum : ∑ j : Fin (N - 1), (n j + q) = s + ((N : ℤ) - 1) * q := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hcard : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
      rw [hcard]
    have hk_coe : ((⟨k.toNat, by
        have hkN : k < (N : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hN)
        omega⟩ : Fin N) : ℤ) = k := by
      simpa using Int.toNat_of_nonneg hk0
    rw [hsum, hk_coe]
    linear_combination hdiv_mod

private lemma sHat_row_sum_eq {N : ℕ} (hN : 0 < N) (i : Fin (N - 1)) :
    ∑ j : Fin (N - 1), (sHat N i j : ℂ) = (N : ℂ) := by
  simp only [sHat_apply]
  have hsplit : ∑ j : Fin (N - 1), ((if i = j then (2 : ℝ) else 1 : ℝ) : ℂ) =
      ∑ j : Fin (N - 1), ((if i = j then (1 : ℂ) else 0) + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> norm_num
  rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, mul_one]
  have hsub : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  rw [hsub]; ring

private lemma sHat_col_sum_eq {N : ℕ} (hN : 0 < N) (j : Fin (N - 1)) :
    ∑ i : Fin (N - 1), (sHat N i j : ℂ) = (N : ℂ) := by
  have hsymm : ∀ i : Fin (N - 1), (sHat N i j : ℂ) = (sHat N j i : ℂ) := fun i ↦ by
    congr 1; exact ((sHat_isSymm N).apply i j).symm
  simp_rw [hsymm]
  exact sHat_row_sum_eq hN j

private lemma sHat_all_sum_eq {N : ℕ} (hN : 0 < N) :
    ∑ i : Fin (N - 1), ∑ j : Fin (N - 1), (sHat N i j : ℂ) = ((N : ℂ) - 1) * (N : ℂ) := by
  simp_rw [sHat_row_sum_eq hN, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsub : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  rw [hsub]

private lemma sum_vVec_eq {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) :
    ∑ j : Fin (N - 1), vVec hN u j = (N : ℂ) * (u 0 + u ⟨1, by omega⟩) - sumVec u := by
  rw [sumVec_def]
  have htail : ∑ j : Fin (N + 1), u j =
      u 0 + u ⟨1, by omega⟩ + ∑ j : Fin (N - 1), u ⟨j.1 + 2, by omega⟩ := by
    rcases Nat.exists_eq_succ_of_ne_zero hN.ne' with ⟨m, rfl⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one]
    have h1 : u (1 : Fin (m + 1 + 1)) = u ⟨1, by omega⟩ := by congr 1
    have hcongr : ∑ j : Fin m, u (Fin.succ (Fin.succ j)) =
        ∑ j : Fin (m.succ - 1), u ⟨j.1 + 2, by omega⟩ :=
      Finset.sum_congr rfl fun j _ ↦ by
        congr 1
    rw [h1, hcongr, ← add_assoc]
  have hsub : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  simp only [vVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, hsub, htail]
  ring

private lemma nuShiftTerm_eq_matrixThetaTerm {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ)
    (k : ℤ) (τ : ℍ) (n : Fin (N - 1) → ℤ) :
    cexp (π * I *
        (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
          ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
            ((n j : ℂ) + (k : ℂ) / (N : ℂ))) * (τ : ℂ) +
      2 * π * I * ∑ j : Fin (N - 1), vVec hN u j * ((n j : ℂ) + (k : ℂ) / (N : ℂ))) =
      cexp (2 * π * I * (k : ℂ) * (u 0 + u ⟨1, by omega⟩) -
          2 * π * I * (k : ℂ) * sumVec u / (N : ℂ) +
          π * I * (k : ℂ) ^ 2 * ((N : ℂ) - 1) / (N : ℂ) * (τ : ℂ)) *
        ModularForm.matrixThetaTerm (sHat N)
          (fun j ↦ vVec hN u j + (k : ℂ) * (τ : ℂ)) τ n := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [ModularForm.matrixThetaTerm_def, ← Complex.exp_add]
  congr 1
  have hquad :
      (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
          ((n j : ℂ) + (k : ℂ) / (N : ℂ))) =
        (∑ i : Fin (N - 1), ∑ j : Fin (N - 1), (n i : ℂ) * (sHat N i j : ℂ) * (n j : ℂ)) +
          2 * (k : ℂ) * (∑ j : Fin (N - 1), (n j : ℂ)) +
          (k : ℂ) ^ 2 * ((N : ℂ) - 1) / (N : ℂ) := by
    have hsplit : ∀ i j : Fin (N - 1),
        ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
          ((n j : ℂ) + (k : ℂ) / (N : ℂ)) =
          (n i : ℂ) * (sHat N i j : ℂ) * (n j : ℂ) +
            ((k : ℂ) / (N : ℂ)) * ((sHat N i j : ℂ) * (n j : ℂ)) +
            ((k : ℂ) / (N : ℂ)) * ((n i : ℂ) * (sHat N i j : ℂ)) +
            ((k : ℂ) / (N : ℂ)) ^ 2 * (sHat N i j : ℂ) := fun i j ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hc1 : ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        ((k : ℂ) / (N : ℂ)) * ((sHat N i j : ℂ) * (n j : ℂ)) =
        ((k : ℂ) / (N : ℂ)) * ((N : ℂ) * ∑ j : Fin (N - 1), (n j : ℂ)) := by
      simp_rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, sHat_col_sum_eq hN, ← Finset.mul_sum]
    have hc2 : ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        ((k : ℂ) / (N : ℂ)) * ((n i : ℂ) * (sHat N i j : ℂ)) =
        ((k : ℂ) / (N : ℂ)) * ((N : ℂ) * ∑ i : Fin (N - 1), (n i : ℂ)) := by
      simp_rw [← Finset.mul_sum]; congr 1
      simp_rw [sHat_row_sum_eq hN, ← Finset.sum_mul, mul_comm _ (N : ℂ)]
    have hc3 : ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        ((k : ℂ) / (N : ℂ)) ^ 2 * (sHat N i j : ℂ) =
        ((k : ℂ) / (N : ℂ)) ^ 2 * (((N : ℂ) - 1) * (N : ℂ)) := by
      simp_rw [← Finset.mul_sum, sHat_all_sum_eq hN]
    rw [hc1, hc2, hc3]
    field_simp [hN0]
    ring
  have hlin1 :
      ∑ j : Fin (N - 1), vVec hN u j * ((n j : ℂ) + (k : ℂ) / (N : ℂ)) =
        (∑ j : Fin (N - 1), vVec hN u j * (n j : ℂ)) +
          ((k : ℂ) * (u 0 + u ⟨1, by omega⟩) - (k : ℂ) * sumVec u / (N : ℂ)) := by
    have h1 : ∀ j : Fin (N - 1),
        vVec hN u j * ((n j : ℂ) + (k : ℂ) / (N : ℂ)) =
          vVec hN u j * (n j : ℂ) + vVec hN u j * ((k : ℂ) / (N : ℂ)) := fun j ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, sum_vVec_eq hN]
    field_simp [hN0]
  have hlin2 :
      ∑ j : Fin (N - 1), (vVec hN u j + (k : ℂ) * (τ : ℂ)) * (n j : ℂ) =
        (∑ j : Fin (N - 1), vVec hN u j * (n j : ℂ)) +
          (k : ℂ) * (τ : ℂ) * ∑ j : Fin (N - 1), (n j : ℂ) := by
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hquad, hlin1, hlin2]
  ring

/-- Absolute summability of the defining series of $\nu_{N,k}$ for $N > 0$. -/
theorem summable_nuShift {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (k : ℤ) (τ : ℍ) :
    Summable fun n : Fin (N - 1) → ℤ ↦
      cexp (π * I *
          (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
            ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
              ((n j : ℂ) + (k : ℂ) / (N : ℂ))) * (τ : ℂ) +
        2 * π * I * ∑ j : Fin (N - 1), vVec hN u j * ((n j : ℂ) + (k : ℂ) / (N : ℂ))) := by
  simp_rw [nuShiftTerm_eq_matrixThetaTerm hN u k τ]
  exact (ModularForm.summable_matrixThetaTerm (sHat_posDef N) _ τ).mul_left _

/-- Periodicity of $\nu_{N,k}$ in the index $k$ modulo $N$: $\nu_{N,k+N} = \nu_{N,k}$. -/
theorem nuShift_add_N {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (k : ℤ) (τ : ℍ) :
    nuShift hN u (k + (N : ℤ)) τ = nuShift hN u k τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [nuShift_def, nuShift_def]
  conv_rhs => rw [← (Equiv.addRight (fun _ : Fin (N - 1) ↦ (1 : ℤ))).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hcoord : ∀ i : Fin (N - 1),
      ((n i : ℂ) + ((k + (N : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
        ((((Equiv.addRight (fun _ : Fin (N - 1) ↦ (1 : ℤ)) n) i : ℤ) : ℂ) +
          (k : ℂ) / (N : ℂ)) := fun i ↦ by
    rw [Equiv.coe_addRight]; dsimp only; rw [Pi.add_apply]; push_cast
    field_simp [hN0]; ring
  have hq : ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        ((n i : ℂ) + ((k + (N : ℤ) : ℤ) : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
          ((n j : ℂ) + ((k + (N : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
      ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        ((((Equiv.addRight (fun _ : Fin (N - 1) ↦ (1 : ℤ)) n) i : ℤ) : ℂ) +
          (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
          ((((Equiv.addRight (fun _ : Fin (N - 1) ↦ (1 : ℤ)) n) j : ℤ) : ℂ) +
            (k : ℂ) / (N : ℂ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoord i, hcoord j]
  have hl : ∑ j : Fin (N - 1), vVec hN u j * ((n j : ℂ) + ((k + (N : ℤ) : ℤ) : ℂ) / (N : ℂ)) =
      ∑ j : Fin (N - 1), vVec hN u j *
        ((((Equiv.addRight (fun _ : Fin (N - 1) ↦ (1 : ℤ)) n) j : ℤ) : ℂ) +
          (k : ℂ) / (N : ℂ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoord j]
  rw [hq, hl]

/-- Expressing $\nu_{N,k}$ in terms of $\Theta_{\widehat{S}}$ (`main.tex:1382`). -/
theorem nuShift_eq_matrixTheta {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (k : ℤ) (τ : ℍ) :
    nuShift hN u k τ =
      cexp (2 * π * I * (k : ℂ) * (u 0 + u ⟨1, by omega⟩) -
          2 * π * I * (k : ℂ) * sumVec u / (N : ℂ) +
          π * I * (k : ℂ) ^ 2 * ((N : ℂ) - 1) / (N : ℂ) * (τ : ℂ)) *
        ModularForm.matrixTheta (sHat N) (fun j ↦ vVec hN u j + (k : ℂ) * (τ : ℂ)) τ := by
  rw [nuShift_def]
  simp_rw [nuShiftTerm_eq_matrixThetaTerm hN u k τ]
  rw [tsum_mul_left, ModularForm.matrixTheta_def]

private lemma sHatInv_mulVec_coset {N : ℕ} (hN : 0 < N) (j : Fin N) (m : Fin (N - 1) → ℤ)
    (r : Fin (N - 1)) :
    ∑ s : Fin (N - 1), (sHatInv N r s : ℂ) * ((sHatInvCosetEquiv hN (j, m) s : ℤ) : ℂ) =
      (m r : ℂ) + (j : ℂ) / (N : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsub : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have hn : ∀ s : Fin (N - 1), ((sHatInvCosetEquiv hN (j, m) s : ℤ) : ℂ) =
      (m s : ℂ) + (∑ x : Fin (N - 1), (m x : ℂ)) + (j : ℂ) := fun s ↦ by
    simp [sHatInvCosetEquiv]
  have hsum_n : ∑ s : Fin (N - 1), ((m s : ℂ) + ∑ x : Fin (N - 1), (m x : ℂ) + (j : ℂ)) =
      (N : ℂ) * (∑ x : Fin (N - 1), (m x : ℂ) + (j : ℂ)) - (j : ℂ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsub]
    ring
  have hterm : ∀ s : Fin (N - 1), (sHatInv N r s : ℂ) *
        ((m s : ℂ) + ∑ x : Fin (N - 1), (m x : ℂ) + (j : ℂ)) =
      (if r = s then ((m s : ℂ) + ∑ x : Fin (N - 1), (m x : ℂ) + (j : ℂ)) else 0) -
        (1 / (N : ℂ)) * ((m s : ℂ) + ∑ x : Fin (N - 1), (m x : ℂ) + (j : ℂ)) := fun s ↦ by
    rw [sHatInv_apply]; split_ifs <;> push_cast <;> ring
  simp_rw [hn, hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, hsum_n]
  field_simp [hN0]; ring

private lemma sHat_mulVec_coset {N : ℕ} (hN : 0 < N) (j : Fin N) (m : Fin (N - 1) → ℤ)
    (r : Fin (N - 1)) :
    ∑ s : Fin (N - 1), (sHat N r s : ℂ) * ((m s : ℂ) + (j : ℂ) / (N : ℂ)) =
      (sHatInvCosetEquiv hN (j, m) r : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [sHatInvCosetEquiv, Equiv.coe_fn_mk, Int.cast_add, Int.cast_sum, Int.cast_natCast]
  have h1 : ∀ s : Fin (N - 1), (sHat N r s : ℂ) * ((m s : ℂ) + (j : ℂ) / (N : ℂ)) =
      (sHat N r s : ℂ) * (m s : ℂ) + (sHat N r s : ℂ) * ((j : ℂ) / (N : ℂ)) := fun s ↦ by ring
  have h2 : ∑ s : Fin (N - 1), (sHat N r s : ℂ) * (m s : ℂ) =
      (m r : ℂ) + ∑ s : Fin (N - 1), (m s : ℂ) := by
    have hterm : ∀ s : Fin (N - 1), (sHat N r s : ℂ) * (m s : ℂ) =
        (if r = s then (m s : ℂ) else 0) + (m s : ℂ) := fun s ↦ by
      rw [sHat_apply]; split_ifs <;> push_cast <;> ring
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, sHat_row_sum_eq hN r, h2]
  field_simp [hN0]

/-- Coset decomposition of $\Theta_{\widehat{S}}^*(v - k\mathbf{1}; \tau)$ into $\nu_{N,j}$
(`main.tex:1388-1403`). -/
theorem dualMatrixTheta_sHat_sub_const_eq_sum_nuShift {N : ℕ} (hN : 0 < N)
    (u : Fin (N + 1) → ℂ) (k : ℤ) (τ : ℍ) :
    ModularForm.dualMatrixTheta (sHat N) (fun j ↦ vVec hN u j - (k : ℂ)) τ =
      ∑ j : Fin N, zetaRoot N ^ ((j : ℤ) * k) * nuShift hN u (j : ℤ) τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [ModularForm.dualMatrixTheta_def]
  have hsum_p : Summable fun p : Fin N × (Fin (N - 1) → ℤ) ↦
      ModularForm.dualMatrixThetaTerm (sHat N) (fun j ↦ vVec hN u j - (k : ℂ)) τ
        (sHatInvCosetEquiv hN p) :=
    (ModularForm.summable_dualMatrixThetaTerm (sHat_posDef N) _ τ).comp_injective
      (sHatInvCosetEquiv hN).injective
  have hterm_rw :
      (∑' n : Fin (N - 1) → ℤ,
        cexp (π * I * (∑ i, ∑ j, (n i : ℂ) * ((sHat N)⁻¹ i j : ℂ) * (n j : ℂ)) * (τ : ℂ) +
          2 * π * I * (∑ i, ∑ j, (vVec hN u i - (k : ℂ)) *
            ((sHat N)⁻¹ i j : ℂ) * (n j : ℂ)))) =
      ∑' n : Fin (N - 1) → ℤ,
        ModularForm.dualMatrixThetaTerm (sHat N) (fun j ↦ vVec hN u j - (k : ℂ)) τ n := by
    refine tsum_congr fun n ↦ (ModularForm.dualMatrixThetaTerm_def _ _ _ _).symm
  rw [hterm_rw, ← (sHatInvCosetEquiv hN).tsum_eq, hsum_p.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nuShift_def, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [ModularForm.dualMatrixThetaTerm_def, sHat_inv_eq hN]
  have hy : ∀ r : Fin (N - 1),
      ∑ s : Fin (N - 1), (sHatInv N r s : ℂ) * ((sHatInvCosetEquiv hN (j, m) s : ℤ) : ℂ) =
        (m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ) := fun r ↦ by
    simpa using sHatInv_mulVec_coset hN j m r
  have hq :
      ∑ r : Fin (N - 1), ∑ s : Fin (N - 1),
        ((sHatInvCosetEquiv hN (j, m) r : ℤ) : ℂ) * (sHatInv N r s : ℂ) *
          ((sHatInvCosetEquiv hN (j, m) s : ℤ) : ℂ) =
      ∑ r : Fin (N - 1), ∑ s : Fin (N - 1),
        ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) * (sHat N r s : ℂ) *
          ((m s : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) := by
    have hlhs :
        ∑ r : Fin (N - 1), ∑ s : Fin (N - 1),
          ((sHatInvCosetEquiv hN (j, m) r : ℤ) : ℂ) * (sHatInv N r s : ℂ) *
            ((sHatInvCosetEquiv hN (j, m) s : ℤ) : ℂ) =
        ∑ r : Fin (N - 1), ((sHatInvCosetEquiv hN (j, m) r : ℤ) : ℂ) *
          ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, hy r]
    have hrhs :
        ∑ r : Fin (N - 1), ∑ s : Fin (N - 1),
          ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) * (sHat N r s : ℂ) *
            ((m s : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) =
        ∑ r : Fin (N - 1), ((sHatInvCosetEquiv hN (j, m) r : ℤ) : ℂ) *
          ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsymm : ∑ r : Fin (N - 1), ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) *
            (sHat N r s : ℂ) =
          (sHatInvCosetEquiv hN (j, m) s : ℤ) := by
        have h' : ∀ r : Fin (N - 1), ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) * (sHat N r s : ℂ) =
            (sHat N s r : ℂ) * ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) := fun r ↦ by
          rw [((sHat_isSymm N).apply s r), mul_comm]
        simp_rw [h']
        simpa using sHat_mulVec_coset hN j m s
      simp_rw [← Finset.sum_mul, hsymm]
    rw [hlhs, hrhs]
  have hl :
      ∑ r : Fin (N - 1), ∑ s : Fin (N - 1),
        (vVec hN u r - (k : ℂ)) * (sHatInv N r s : ℂ) *
          ((sHatInvCosetEquiv hN (j, m) s : ℤ) : ℂ) =
      (∑ r : Fin (N - 1), vVec hN u r * ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ))) -
        (k : ℂ) * ∑ r : Fin (N - 1), ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) := by
    have hsplit : ∀ r : Fin (N - 1), ∑ s : Fin (N - 1),
        (vVec hN u r - (k : ℂ)) * (sHatInv N r s : ℂ) *
          ((sHatInvCosetEquiv hN (j, m) s : ℤ) : ℂ) =
        (vVec hN u r - (k : ℂ)) * ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) := fun r ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, hy r]
    simp_rw [hsplit, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hlin_int :
      cexp (2 * π * I * (-(k : ℂ) * ∑ r : Fin (N - 1), ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)))) =
        zetaRoot N ^ ((j : ℤ) * k) := by
    have hcard : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    have hsum_m : -(k : ℂ) * ∑ r : Fin (N - 1), ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) =
        (((-(k * ∑ r : Fin (N - 1), m r) - k * (j : ℤ) : ℤ) : ℂ)) +
          (((j : ℤ) * k : ℤ) : ℂ) / (N : ℂ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hcard]
      push_cast
      field_simp [hN0]
      ring
    rw [hsum_m, mul_add, Complex.exp_add,
      show 2 * π * I * (((-(k * ∑ r : Fin (N - 1), m r) - k * (j : ℤ) : ℤ) : ℂ)) =
        ((-(k * ∑ r : Fin (N - 1), m r) - k * (j : ℤ) : ℤ) : ℂ) * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul, zetaRoot_pow]
    congr 1; push_cast; ring
  rw [hq, hl]
  calc
    cexp (π * I * (∑ r, ∑ s, ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) * (sHat N r s : ℂ) *
          ((m s : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ))) * (τ : ℂ) +
        2 * π * I * ((∑ r, vVec hN u r * ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ))) -
          (k : ℂ) * ∑ r, ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ))))
      = cexp ((2 * π * I * (-(k : ℂ) * ∑ r, ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)))) +
          (π * I * (∑ r, ∑ s, ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) * (sHat N r s : ℂ) *
            ((m s : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ))) * (τ : ℂ) +
          2 * π * I * ∑ r, vVec hN u r * ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)))) := by
        congr 1; ring
    _ = zetaRoot N ^ ((j : ℤ) * k) *
          cexp (π * I * (∑ r, ∑ s, ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ)) * (sHat N r s : ℂ) *
            ((m s : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ))) * (τ : ℂ) +
          2 * π * I * ∑ r, vVec hN u r * ((m r : ℂ) + ((j : ℤ) : ℂ) / (N : ℂ))) := by
        rw [Complex.exp_add, hlin_int]

/-- Dual theta decomposition $\Theta_{\widehat{S}}^*(v; \tau) = \sum_{k=0}^{N-1} \nu_{N,k}$
(`main.tex:1388-1393`). -/
theorem dualMatrixTheta_sHat_eq_sum_nuShift {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (τ : ℍ) :
    ModularForm.dualMatrixTheta (sHat N) (vVec hN u) τ =
      ∑ k : Fin N, nuShift hN u (k : ℤ) τ := by
  have h := dualMatrixTheta_sHat_sub_const_eq_sum_nuShift hN u 0 τ
  simp only [Int.cast_zero, sub_zero, mul_zero, zpow_zero, one_mul] at h
  exact h

/-- Shift of $u_0$ by $1$ multiplies $\nu_{N,k}$ by $\zeta_N^{-k}$ (`main.tex:1349-1350`). -/
theorem nuShift_add_one {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (k : ℤ) (τ : ℍ) :
    nuShift hN (Function.update u 0 (u 0 + 1)) k τ =
      zetaRoot N ^ (-k) * nuShift hN u k τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hv : ∀ j : Fin (N - 1), vVec hN (Function.update u 0 (u 0 + 1)) j = vVec hN u j + 1 :=
    fun j ↦ by
      simp only [vVec_apply, Function.update_self]
      have h1 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
      have h2 : (⟨j.1 + 2, by omega⟩ : Fin (N + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
      rw [Function.update_of_ne h1, Function.update_of_ne h2]; ring
  rw [nuShift_def, nuShift_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp_rw [hv]
  have hsum : ∑ j : Fin (N - 1), (vVec hN u j + 1) * ((n j : ℂ) + (k : ℂ) / (N : ℂ)) =
      (∑ j : Fin (N - 1), vVec hN u j * ((n j : ℂ) + (k : ℂ) / (N : ℂ))) +
        ((∑ j : Fin (N - 1), (n j : ℂ)) + ((N : ℂ) - 1) * (k : ℂ) / (N : ℂ)) := by
    have hcard : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    simp only [add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, hcard]
    ring
  have hzeta : cexp (2 * π * I *
        ((∑ j : Fin (N - 1), (n j : ℂ)) + ((N : ℂ) - 1) * (k : ℂ) / (N : ℂ))) =
      zetaRoot N ^ (-k) := by
    have heq : 2 * π * I * ((∑ j : Fin (N - 1), (n j : ℂ)) + ((N : ℂ) - 1) * (k : ℂ) / (N : ℂ)) =
        (((∑ j : Fin (N - 1), n j + k : ℤ) : ℂ) * (2 * π * I)) +
          2 * π * I * ((-k : ℤ) : ℂ) / (N : ℂ) := by
      push_cast; field_simp [hN0]; ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, zetaRoot_pow]
  rw [hsum, mul_add, ← add_assoc, add_comm (_ + _), Complex.exp_add, hzeta]

/-- Shift of $u_0$ by $\tau$ increments the coset index $k \mapsto k+1$ (`main.tex:1353-1354`). -/
theorem nuShift_add_tau {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (k : ℤ) (τ : ℍ) :
    nuShift hN (Function.update u 0 (u 0 + (τ : ℂ))) k τ =
      cexp (-2 * π * I * (∑ j : Fin (N - 1), vVec hN u j / (N : ℂ))) *
        cexp (-π * I * ((N : ℂ) - 1) * (τ : ℂ) / (N : ℂ)) *
        nuShift hN u (k + 1) τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hv : ∀ j : Fin (N - 1),
      vVec hN (Function.update u 0 (u 0 + (τ : ℂ))) j = vVec hN u j + (τ : ℂ) := fun j ↦ by
    simp only [vVec_apply, Function.update_self]
    have h1 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
    have h2 : (⟨j.1 + 2, by omega⟩ : Fin (N + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
    rw [Function.update_of_ne h1, Function.update_of_ne h2]; ring
  rw [nuShift_def, nuShift_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp_rw [hv]
  have hsum_v : ∑ j : Fin (N - 1), (vVec hN u j + (τ : ℂ)) * ((n j : ℂ) + (k : ℂ) / (N : ℂ)) =
      (∑ j : Fin (N - 1), vVec hN u j * ((n j : ℂ) + (k : ℂ) / (N : ℂ))) +
        (τ : ℂ) * ∑ j : Fin (N - 1), ((n j : ℂ) + (k : ℂ) / (N : ℂ)) := by
    have h1 : ∀ j : Fin (N - 1),
        (vVec hN u j + (τ : ℂ)) * ((n j : ℂ) + (k : ℂ) / (N : ℂ)) =
          vVec hN u j * ((n j : ℂ) + (k : ℂ) / (N : ℂ)) +
            (τ : ℂ) * ((n j : ℂ) + (k : ℂ) / (N : ℂ)) := fun j ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_v_rhs :
      ∑ j : Fin (N - 1), vVec hN u j * ((n j : ℂ) + ((k + 1 : ℤ) : ℂ) / (N : ℂ)) =
        (∑ j : Fin (N - 1), vVec hN u j * ((n j : ℂ) + (k : ℂ) / (N : ℂ))) +
          ∑ j : Fin (N - 1), vVec hN u j / (N : ℂ) := by
    have h1 : ∀ j : Fin (N - 1),
        vVec hN u j * ((n j : ℂ) + ((k + 1 : ℤ) : ℂ) / (N : ℂ)) =
          vVec hN u j * ((n j : ℂ) + (k : ℂ) / (N : ℂ)) + vVec hN u j / (N : ℂ) := fun j ↦ by
      push_cast; field_simp [hN0]; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib]
  have hquad_rhs :
      ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
          ((n i : ℂ) + ((k + 1 : ℤ) : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
            ((n j : ℂ) + ((k + 1 : ℤ) : ℂ) / (N : ℂ)) =
        (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
            ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
              ((n j : ℂ) + (k : ℂ) / (N : ℂ))) +
          2 * (∑ j : Fin (N - 1), ((n j : ℂ) + (k : ℂ) / (N : ℂ))) +
          ((N : ℂ) - 1) / (N : ℂ) := by
    have hsplit : ∀ i j : Fin (N - 1),
        ((n i : ℂ) + ((k + 1 : ℤ) : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
          ((n j : ℂ) + ((k + 1 : ℤ) : ℂ) / (N : ℂ)) =
          ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) * ((n j : ℂ) + (k : ℂ) / (N : ℂ)) +
            (1 / (N : ℂ)) * ((sHat N i j : ℂ) * ((n j : ℂ) + (k : ℂ) / (N : ℂ))) +
            (1 / (N : ℂ)) * (((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ)) +
            (1 / (N : ℂ)) ^ 2 * (sHat N i j : ℂ) := fun i j ↦ by
      push_cast; ring
    have hc1 : ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        (1 / (N : ℂ)) * ((sHat N i j : ℂ) * ((n j : ℂ) + (k : ℂ) / (N : ℂ))) =
        ∑ j : Fin (N - 1), ((n j : ℂ) + (k : ℂ) / (N : ℂ)) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, sHat_col_sum_eq hN, ← Finset.mul_sum, ← mul_assoc,
        one_div_mul_cancel hN0, one_mul]
    have hc2 : ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        (1 / (N : ℂ)) * (((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ)) =
        ∑ i : Fin (N - 1), ((n i : ℂ) + (k : ℂ) / (N : ℂ)) := by
      simp_rw [← Finset.mul_sum, sHat_row_sum_eq hN, ← Finset.sum_mul, mul_comm _ (N : ℂ),
        ← mul_assoc, one_div_mul_cancel hN0, one_mul]
    have hc3 : ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        (1 / (N : ℂ)) ^ 2 * (sHat N i j : ℂ) = ((N : ℂ) - 1) / (N : ℂ) := by
      simp_rw [← Finset.mul_sum, sHat_all_sum_eq hN]
      field_simp [hN0]
    conv_lhs =>
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j]
      simp only [Finset.sum_add_distrib]
    rw [hc1, hc2, hc3]
    ring
  rw [hsum_v, hsum_v_rhs, hquad_rhs]
  ring

private lemma even_sum_sq_add_sq_sum {d : ℕ} (n : Fin d → ℤ) :
    Even (∑ i : Fin d, n i ^ 2 + (∑ i : Fin d, n i) ^ 2) := by
  have h1 : ∀ m : ℤ, Even (m ^ 2 - m) := fun m ↦ by
    obtain ⟨q, hq⟩ := Int.even_mul_pred_self m
    exact ⟨q, by linear_combination hq⟩
  have hsum : ∀ s : Finset (Fin d), Even (∑ i ∈ s, (n i ^ 2 - n i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h1 (n a)).add ih
  have hdiff :
      Even ((∑ i : Fin d, (n i ^ 2 - n i)) + ((∑ i : Fin d, n i) ^ 2 - ∑ i : Fin d, n i)) :=
    (hsum Finset.univ).add (h1 (∑ i : Fin d, n i))
  have h2 : Even (2 * ∑ i : Fin d, n i) := ⟨∑ i : Fin d, n i, by ring⟩
  convert hdiff.add h2 using 1
  simp only [Finset.sum_sub_distrib]; ring

/-- Modular $T$-transformation $\tau \mapsto \tau + 1$ of $\nu_{N,k}$ (`main.tex:1357-1358`). -/
theorem nuShift_add_one_tau {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (k : ℤ) (τ : ℍ) :
    nuShift hN u k (ModularGroup.T • τ) =
      (-1 : ℂ) ^ k * zetaRoot (2 * N) ^ (-(k ^ 2)) * nuShift hN u k τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := coe_modular_T_smul τ
  rw [nuShift_def, nuShift_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hT]
  have hquad_n :
      ∑ i : Fin (N - 1), ∑ j : Fin (N - 1), (n i : ℂ) * (sHat N i j : ℂ) * (n j : ℂ) =
        ((∑ i : Fin (N - 1), n i ^ 2 + (∑ i : Fin (N - 1), n i) ^ 2 : ℤ) : ℂ) := by
    have hsplit : ∀ i : Fin (N - 1),
        ∑ j : Fin (N - 1), (n i : ℂ) * (sHat N i j : ℂ) * (n j : ℂ) =
          (n i : ℂ) ^ 2 + (n i : ℂ) * ∑ j : Fin (N - 1), (n j : ℂ) := fun i ↦ by
      have hterm : ∀ j : Fin (N - 1), (n i : ℂ) * (sHat N i j : ℂ) * (n j : ℂ) =
          (if i = j then (n i : ℂ) ^ 2 else 0) + (n i : ℂ) * (n j : ℂ) := fun j ↦ by
        rw [sHat_apply]; split_ifs with hij <;> push_cast
        · subst hij; ring
        · ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast; ring
  have hquad :
      ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
          ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
            ((n j : ℂ) + (k : ℂ) / (N : ℂ)) =
        ((∑ i : Fin (N - 1), n i ^ 2 + (∑ i : Fin (N - 1), n i) ^ 2 : ℤ) : ℂ) +
          2 * (k : ℂ) * (∑ j : Fin (N - 1), (n j : ℂ)) +
          (k : ℂ) ^ 2 - (k : ℂ) ^ 2 / (N : ℂ) := by
    have hsplit : ∀ i j : Fin (N - 1),
        ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
          ((n j : ℂ) + (k : ℂ) / (N : ℂ)) =
          (n i : ℂ) * (sHat N i j : ℂ) * (n j : ℂ) +
            ((k : ℂ) / (N : ℂ)) * ((sHat N i j : ℂ) * (n j : ℂ)) +
            ((k : ℂ) / (N : ℂ)) * ((n i : ℂ) * (sHat N i j : ℂ)) +
            ((k : ℂ) / (N : ℂ)) ^ 2 * (sHat N i j : ℂ) := fun i j ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hc1 : ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        ((k : ℂ) / (N : ℂ)) * ((sHat N i j : ℂ) * (n j : ℂ)) =
        ((k : ℂ) / (N : ℂ)) * ((N : ℂ) * ∑ j : Fin (N - 1), (n j : ℂ)) := by
      simp_rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, sHat_col_sum_eq hN, ← Finset.mul_sum]
    have hc2 : ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        ((k : ℂ) / (N : ℂ)) * ((n i : ℂ) * (sHat N i j : ℂ)) =
        ((k : ℂ) / (N : ℂ)) * ((N : ℂ) * ∑ i : Fin (N - 1), (n i : ℂ)) := by
      simp_rw [← Finset.mul_sum]; congr 1
      simp_rw [sHat_row_sum_eq hN, ← Finset.sum_mul, mul_comm _ (N : ℂ)]
    have hc3 : ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        ((k : ℂ) / (N : ℂ)) ^ 2 * (sHat N i j : ℂ) =
        ((k : ℂ) / (N : ℂ)) ^ 2 * (((N : ℂ) - 1) * (N : ℂ)) := by
      simp_rw [← Finset.mul_sum, sHat_all_sum_eq hN]
    rw [hquad_n, hc1, hc2, hc3]
    field_simp [hN0]; ring
  obtain ⟨m, hm⟩ := even_sum_sq_add_sq_sum n
  obtain ⟨q, hq⟩ := Int.even_mul_pred_self k
  have hk_sq_even : Even (k ^ 2 - k) := ⟨q, by linear_combination hq⟩
  obtain ⟨r, hr⟩ := hk_sq_even
  have hm_eq : ((∑ i : Fin (N - 1), n i ^ 2 + (∑ i : Fin (N - 1), n i) ^ 2 : ℤ) : ℂ) =
      2 * (m : ℂ) := by
    rw [hm]; push_cast; ring
  have hk2_eq : (k : ℂ) ^ 2 = (k : ℂ) + 2 * (r : ℂ) := by
    have : k ^ 2 = k + 2 * r := by linarith
    exact_mod_cast this
  have hpref :
      (-1 : ℂ) ^ k * zetaRoot (2 * N) ^ (-(k ^ 2)) =
        cexp (π * I * ((2 * (m : ℂ)) + 2 * (k : ℂ) * (∑ j : Fin (N - 1), (n j : ℂ)) +
          (k : ℂ) ^ 2 - (k : ℂ) ^ 2 / (N : ℂ))) := by
    have hminus : (-1 : ℂ) ^ k = cexp (π * I * (k : ℂ)) := by
      rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [show (-1 : ℂ) ^ (t + t) = 1 by rw [← two_mul, _root_.zpow_mul]; simp,
          show π * I * ((t + t : ℤ) : ℂ) = (t : ℂ) * (2 * π * I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      · rw [show (-1 : ℂ) ^ (2 * t + 1) = -1 by
            rw [zpow_add₀ (by norm_num), _root_.zpow_mul]; simp,
          show π * I * ((2 * t + 1 : ℤ) : ℂ) = (t : ℂ) * (2 * π * I) + π * I by
            push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
    have hzeta : zetaRoot (2 * N) ^ (-(k ^ 2)) = cexp (-(π * I * (k : ℂ) ^ 2 / (N : ℂ))) := by
      rw [zetaRoot_pow]; congr 1; push_cast; field_simp [hN0]
    have heven_exp : cexp (((m + k * ∑ j : Fin (N - 1), n j + r : ℤ) : ℂ) * (2 * π * I)) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I _
    rw [hminus, hzeta, ← Complex.exp_add]
    calc
      cexp (π * I * (k : ℂ) + -(π * I * (k : ℂ) ^ 2 / (N : ℂ)))
        = 1 * cexp (π * I * (k : ℂ) + -(π * I * (k : ℂ) ^ 2 / (N : ℂ))) := (one_mul _).symm
      _ = cexp (((m + k * ∑ j : Fin (N - 1), n j + r : ℤ) : ℂ) * (2 * π * I)) *
            cexp (π * I * (k : ℂ) + -(π * I * (k : ℂ) ^ 2 / (N : ℂ))) := by rw [heven_exp]
      _ = _ := by rw [← Complex.exp_add, hk2_eq]; congr 1; push_cast; ring
  have hmain_exp :
      π * I *
          (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
            ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
              ((n j : ℂ) + (k : ℂ) / (N : ℂ))) * ((τ : ℂ) + 1) +
        2 * π * I * ∑ j : Fin (N - 1), vVec hN u j * ((n j : ℂ) + (k : ℂ) / (N : ℂ)) =
      (π * I * ((2 * (m : ℂ)) + 2 * (k : ℂ) * (∑ j : Fin (N - 1), (n j : ℂ)) +
          (k : ℂ) ^ 2 - (k : ℂ) ^ 2 / (N : ℂ))) +
        (π * I *
            (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
              ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
                ((n j : ℂ) + (k : ℂ) / (N : ℂ))) * (τ : ℂ) +
          2 * π * I * ∑ j : Fin (N - 1), vVec hN u j * ((n j : ℂ) + (k : ℂ) / (N : ℂ))) := by
    have hsplit_t :
        π * I * (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
          ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
            ((n j : ℂ) + (k : ℂ) / (N : ℂ))) * ((τ : ℂ) + 1) =
        π * I * (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
          ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
            ((n j : ℂ) + (k : ℂ) / (N : ℂ))) * (τ : ℂ) +
          π * I * (∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
            ((n i : ℂ) + (k : ℂ) / (N : ℂ)) * (sHat N i j : ℂ) *
              ((n j : ℂ) + (k : ℂ) / (N : ℂ))) := by ring
    rw [hsplit_t]
    conv_lhs => arg 1; arg 2; rw [hquad, hm_eq]
    ring
  rw [hpref, hmain_exp, Complex.exp_add]

private lemma sHatInv_row_sum_eq {N : ℕ} (hN : 0 < N) (i : Fin (N - 1)) :
    ∑ j : Fin (N - 1), (sHatInv N i j : ℂ) = 1 / (N : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcard : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have hterm : ∀ j : Fin (N - 1), (sHatInv N i j : ℂ) =
      (if i = j then (1 : ℂ) else 0) - 1 / (N : ℂ) := fun j ↦ by
    rw [sHatInv_apply]; split_ifs <;> push_cast <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, hcard]
  field_simp [hN0]; ring

private lemma sHatInv_quad_sub_const {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (k : ℤ) :
    ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        (vVec hN u i - (k : ℂ)) * (sHatInv N i j : ℂ) * (vVec hN u j - (k : ℂ)) =
      (∑ i : Fin (N - 1), ∑ j : Fin (N - 1), vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j) -
        2 * (k : ℂ) * (u 0 + u ⟨1, by omega⟩ - sumVec u / (N : ℂ)) +
        (k : ℂ) ^ 2 * ((N : ℂ) - 1) / (N : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcard : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have hsymm : ∀ i j : Fin (N - 1), (sHatInv N i j : ℂ) = (sHatInv N j i : ℂ) := fun i j ↦ by
    rw [sHatInv_apply, sHatInv_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp [hij, hji]
  have hsplit : ∀ i j : Fin (N - 1),
      (vVec hN u i - (k : ℂ)) * (sHatInv N i j : ℂ) * (vVec hN u j - (k : ℂ)) =
        vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j -
          (k : ℂ) * (vVec hN u i * (sHatInv N i j : ℂ)) -
          (k : ℂ) * ((sHatInv N i j : ℂ) * vVec hN u j) +
          (k : ℂ) ^ 2 * (sHatInv N i j : ℂ) := fun i j ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hc1 : ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
      (k : ℂ) * (vVec hN u i * (sHatInv N i j : ℂ)) =
      (k : ℂ) * (u 0 + u ⟨1, by omega⟩ - sumVec u / (N : ℂ)) := by
    simp_rw [← Finset.mul_sum]; congr 1
    simp_rw [sHatInv_row_sum_eq hN, ← Finset.sum_mul, sum_vVec_eq hN]
    field_simp [hN0]
  have hc2 : ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
      (k : ℂ) * ((sHatInv N i j : ℂ) * vVec hN u j) =
      (k : ℂ) * (u 0 + u ⟨1, by omega⟩ - sumVec u / (N : ℂ)) := by
    simp_rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin (N - 1), ∑ i : Fin (N - 1), (sHatInv N i j : ℂ) = 1 / (N : ℂ) :=
      fun j ↦ by simp_rw [hsymm _ j]; exact sHatInv_row_sum_eq hN j
    simp_rw [← Finset.sum_mul, hcol, ← Finset.mul_sum, sum_vVec_eq hN]
    field_simp [hN0]
  have hc3 : ∑ i : Fin (N - 1), ∑ j : Fin (N - 1), (k : ℂ) ^ 2 * (sHatInv N i j : ℂ) =
      (k : ℂ) ^ 2 * ((N : ℂ) - 1) / (N : ℂ) := by
    simp_rw [← Finset.mul_sum, sHatInv_row_sum_eq hN, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, hcard]
    field_simp [hN0]
  rw [hc1, hc2, hc3]; ring

/-- Modular $S$-transformation of $\nu_{N,k}$ (`main.tex:1361-1362`). -/
theorem nuShift_S_smul {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (k : ℤ) (τ : ℍ) :
    nuShift hN (fun j ↦ u j / (τ : ℂ)) k (ModularGroup.S • τ) =
      ((-I * (τ : ℂ)) ^ (((N : ℂ) - 1) / 2) / (N : ℂ) ^ (1 / 2 : ℂ)) *
        cexp (π * I / (τ : ℂ) *
          ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
            vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j) *
        ∑ j : Fin N, zetaRoot N ^ ((j : ℤ) * k) * nuShift hN u (j : ℤ) τ := by
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hS : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := coe_modular_S_smul τ
  have hv_div : ∀ j : Fin (N - 1),
      vVec hN (fun r ↦ u r / (τ : ℂ)) j + (k : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) =
        (vVec hN u j - (k : ℂ)) / (τ : ℂ) := fun j ↦ by
    simp only [vVec_apply, hS]; field_simp [hτ]; ring
  have hsum_div : sumVec (fun r ↦ u r / (τ : ℂ)) = sumVec u / (τ : ℂ) := by
    simp only [sumVec_def, Finset.sum_div]
  rw [nuShift_eq_matrixTheta hN _ k (ModularGroup.S • τ)]
  simp_rw [hv_div]
  rw [ModularForm.matrixTheta_S_smul (sHat_posDef N) (fun j ↦ vVec hN u j - (k : ℂ)) τ,
    dualMatrixTheta_sHat_sub_const_eq_sum_nuShift hN u k τ]
  have hdet : (Real.sqrt (sHat N).det : ℂ) = (N : ℂ) ^ (1 / 2 : ℂ) := by
    rw [sHat_det_eq hN, Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg N)]
    push_cast; rfl
  have hdim : (((N - 1 : ℕ) : ℂ) / 2) = ((N : ℂ) - 1) / 2 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  simp_rw [sHat_inv_eq hN, sHatInv_quad_sub_const hN u k, hdet, hdim, hsum_div, hS]
  have hexp_eq :
      cexp (2 * π * I * (k : ℂ) * (u 0 / (τ : ℂ) + u ⟨1, by omega⟩ / (τ : ℂ)) -
          2 * π * I * (k : ℂ) * (sumVec u / (τ : ℂ)) / (N : ℂ) +
          π * I * (k : ℂ) ^ 2 * ((N : ℂ) - 1) / (N : ℂ) * (-1 / (τ : ℂ))) *
        cexp (π * I / (τ : ℂ) *
          ((∑ i, ∑ j, vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j) -
            2 * (k : ℂ) * (u 0 + u ⟨1, by omega⟩ - sumVec u / (N : ℂ)) +
            (k : ℂ) ^ 2 * ((N : ℂ) - 1) / (N : ℂ))) =
      cexp (π * I / (τ : ℂ) *
        ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
          vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hτ, hN0]; ring
  calc
    cexp (2 * π * I * (k : ℂ) * (u 0 / (τ : ℂ) + u ⟨1, by omega⟩ / (τ : ℂ)) -
          2 * π * I * (k : ℂ) * (sumVec u / (τ : ℂ)) / (N : ℂ) +
          π * I * (k : ℂ) ^ 2 * ((N : ℂ) - 1) / (N : ℂ) * (-1 / (τ : ℂ))) *
        ((-I * (τ : ℂ)) ^ (((N : ℂ) - 1) / 2) *
          cexp (π * I / (τ : ℂ) *
            ((∑ i, ∑ j, vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j) -
              2 * (k : ℂ) * (u 0 + u ⟨1, by omega⟩ - sumVec u / (N : ℂ)) +
              (k : ℂ) ^ 2 * ((N : ℂ) - 1) / (N : ℂ))) /
          (N : ℂ) ^ (1 / 2 : ℂ) *
          ∑ j : Fin N, zetaRoot N ^ ((j : ℤ) * k) * nuShift hN u (j : ℤ) τ)
      = ((-I * (τ : ℂ)) ^ (((N : ℂ) - 1) / 2) / (N : ℂ) ^ (1 / 2 : ℂ)) *
          (cexp (2 * π * I * (k : ℂ) * (u 0 / (τ : ℂ) + u ⟨1, by omega⟩ / (τ : ℂ)) -
            2 * π * I * (k : ℂ) * (sumVec u / (τ : ℂ)) / (N : ℂ) +
            π * I * (k : ℂ) ^ 2 * ((N : ℂ) - 1) / (N : ℂ) * (-1 / (τ : ℂ))) *
          cexp (π * I / (τ : ℂ) *
            ((∑ i, ∑ j, vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j) -
              2 * (k : ℂ) * (u 0 + u ⟨1, by omega⟩ - sumVec u / (N : ℂ)) +
              (k : ℂ) ^ 2 * ((N : ℂ) - 1) / (N : ℂ)))) *
          ∑ j : Fin N, zetaRoot N ^ ((j : ℤ) * k) * nuShift hN u (j : ℤ) τ := by ring
    _ = _ := by rw [hexp_eq]

/-! ### 4. Proposition 2: Transformation Laws of $\Phi_N$ -/

private lemma jacobiOddTheta_sub_one (τ : ℍ) (w : ℂ) :
    τ.jacobiOddTheta (w - 1) = -τ.jacobiOddTheta w := by
  have h := UpperHalfPlane.jacobiOddTheta_add_one τ (w - 1)
  rw [sub_add_cancel] at h
  linear_combination h

private lemma jacobiOddTheta_sub_tau (τ : ℍ) (w : ℂ) :
    τ.jacobiOddTheta (w - (τ : ℂ)) =
      -cexp (-π * I * (τ : ℂ) + 2 * π * I * w) * τ.jacobiOddTheta w := by
  have h := UpperHalfPlane.jacobiOddTheta_add_tau τ (w - (τ : ℂ))
  rw [sub_add_cancel] at h
  have hexp : cexp (-π * I * (τ : ℂ) + 2 * π * I * w) *
      cexp (-π * I * (τ : ℂ) - 2 * π * I * (w - (τ : ℂ))) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  calc
    τ.jacobiOddTheta (w - (τ : ℂ))
      = (cexp (-π * I * (τ : ℂ) + 2 * π * I * w) *
          cexp (-π * I * (τ : ℂ) - 2 * π * I * (w - (τ : ℂ)))) *
          τ.jacobiOddTheta (w - (τ : ℂ)) := by rw [hexp, one_mul]
    _ = -cexp (-π * I * (τ : ℂ) + 2 * π * I * w) *
          (-cexp (-π * I * (τ : ℂ) - 2 * π * I * (w - (τ : ℂ))) *
            τ.jacobiOddTheta (w - (τ : ℂ))) := by ring
    _ = -cexp (-π * I * (τ : ℂ) + 2 * π * I * w) * τ.jacobiOddTheta w := by rw [← h]

private lemma cexp_neg_pi_I_div_four_mul_sqrt (τ : ℍ) :
    cexp (-(π * I / 4)) * Complex.sqrt (τ : ℂ) = (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) := by
  set a : ℂ := Complex.sqrt (τ : ℂ)
  set w : ℂ := cexp (-(π * I / 4)) * a
  set s : ℂ := (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)
  have hs_eq : s = Complex.sqrt (-I * (τ : ℂ)) := ModularForm.cpow_half_neg_I_mul_eq_sqrt τ
  have hs_sq : s ^ 2 = -I * (τ : ℂ) := by rw [hs_eq, Complex.sq_sqrt]
  have hs_re : 0 < s.re := by
    rw [hs_eq, Complex.sqrt_re_pos_iff, Complex.mem_slitPlane_iff]
    left; simpa [Complex.mul_re] using τ.im_pos
  have ha_sq : a ^ 2 = (τ : ℂ) := Complex.sq_sqrt (τ : ℂ)
  have ha_re : 0 < a.re := by
    dsimp only [a]; rw [Complex.sqrt_re_pos_iff, Complex.mem_slitPlane_iff]
    right; exact τ.im_pos.ne'
  have ha_im : 0 ≤ a.im := Complex.sqrt_im_nonneg τ.im_pos.le
  have hexp_sq : cexp (-(π * I / 4)) ^ 2 = -I := by
    rw [← Complex.exp_nat_mul,
      show (2 : ℕ) * -(π * I / 4) = -(π / 2 * I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have hw_sq : w ^ 2 = -I * (τ : ℂ) := by dsimp only [w]; rw [mul_pow, hexp_sq, ha_sq]
  have hexp_re : (cexp (-(π * I / 4))).re = Real.sqrt 2 / 2 := by
    rw [Complex.exp_re]; simp [Real.cos_pi_div_four]
  have hexp_im : (cexp (-(π * I / 4))).im = -(Real.sqrt 2 / 2) := by
    rw [Complex.exp_im]; simp [Real.sin_pi_div_four]
  have hw_re : 0 < w.re := by
    dsimp only [w]; rw [Complex.mul_re, hexp_re, hexp_im]
    have hsqrt2 : 0 < Real.sqrt 2 / 2 := by positivity
    nlinarith
  have hmul : (w - s) * (w + s) = 0 := by linear_combination hw_sq - hs_sq
  rcases mul_eq_zero.mp hmul with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hre : w.re + s.re = 0 := by rw [← Complex.add_re, h, Complex.zero_re]
    linarith

private lemma cpow_half_pow_nat (z : ℂ) (hz : z ≠ 0) (m : ℕ) :
    (z ^ (1 / 2 : ℂ)) ^ m = z ^ ((m : ℂ) / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← Complex.cpow_add _ _ hz]
    congr 1; push_cast; ring

private lemma sHatInv_quad_vVec_identity {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) :
    -2 * u 0 * u ⟨1, by omega⟩ - (∑ j : Fin (N + 1), u j ^ 2) +
      ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
        vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j =
      -(sumVec u ^ 2) / (N : ℂ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcard : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  set a : ℂ := u 0 + u ⟨1, by omega⟩
  set T : ℂ := ∑ j : Fin (N - 1), u ⟨j.1 + 2, by omega⟩
  set Q : ℂ := ∑ j : Fin (N - 1), u ⟨j.1 + 2, by omega⟩ ^ 2
  have hsum_u : sumVec u = a + T := by
    have hv := sum_vVec_eq hN u
    have hsum_v : ∑ j : Fin (N - 1), vVec hN u j = ((N : ℂ) - 1) * a - T := by
      simp only [vVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, hcard]; rfl
    linear_combination hv - hsum_v
  have hsum_sq : ∑ j : Fin (N + 1), u j ^ 2 = u 0 ^ 2 + u ⟨1, by omega⟩ ^ 2 + Q := by
    rcases Nat.exists_eq_succ_of_ne_zero hN.ne' with ⟨m, rfl⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp only [Fin.succ_zero_eq_one]
    have h1 : u (1 : Fin (m + 1 + 1)) ^ 2 = u ⟨1, by omega⟩ ^ 2 := by congr 1
    have hcongr : ∑ j : Fin m, u (Fin.succ (Fin.succ j)) ^ 2 = Q :=
      Finset.sum_congr rfl fun j _ ↦ by congr 2
    rw [h1, hcongr, ← add_assoc]
  have hsum_v_sq : ∑ i : Fin (N - 1), vVec hN u i ^ 2 =
      ((N : ℂ) - 1) * a ^ 2 - 2 * a * T + Q := by
    have hterm : ∀ i : Fin (N - 1), vVec hN u i ^ 2 =
        a ^ 2 - 2 * a * u ⟨i.1 + 2, by omega⟩ + u ⟨i.1 + 2, by omega⟩ ^ 2 := fun i ↦ by
      rw [vVec_apply]; dsimp only [a]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hcard]
    rfl
  have hquad_v :
      ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
          vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j =
        (∑ i : Fin (N - 1), vVec hN u i ^ 2) -
          (1 / (N : ℂ)) * (∑ i : Fin (N - 1), vVec hN u i) ^ 2 := by
    have hsplit : ∀ i j : Fin (N - 1),
        vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j =
          (if i = j then vVec hN u i ^ 2 else 0) -
            (1 / (N : ℂ)) * (vVec hN u i * vVec hN u j) := fun i j ↦ by
      rw [sHatInv_apply]; split_ifs with hij <;> push_cast
      · subst hij; ring
      · ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hquad_v, hsum_v_sq, sum_vVec_eq hN u, hsum_sq, hsum_u]
  dsimp only [a]; field_simp [hN0]; ring

/-- Shift of $u_0$ by $1$ on $\Phi_N$ (`main.tex:1413-1415`). -/
theorem phiVec_add_one {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (z : ℂ) (τ : ℍ) :
    phiVec hN (Function.update u 0 (u 0 + 1)) z τ =
      -(diagZetaInvMatrix N *ᵥ phiVec hN u z τ) := by
  funext k
  have h1 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
  have hu0 : Function.update u 0 (u 0 + 1) 0 = u 0 + 1 := Function.update_self 0 _ u
  have hu1 : Function.update u 0 (u 0 + 1) ⟨1, by omega⟩ = u ⟨1, by omega⟩ :=
    Function.update_of_ne h1 _ u
  have hprod : ∏ j : Fin (N + 1), τ.jacobiOddTheta (Function.update u 0 (u 0 + 1) j) =
      -(∏ j : Fin (N + 1), τ.jacobiOddTheta (u j)) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hu0, UpperHalfPlane.jacobiOddTheta_add_one]
    have htail : ∏ j : Fin N, τ.jacobiOddTheta (Function.update u 0 (u 0 + 1) j.succ) =
        ∏ j : Fin N, τ.jacobiOddTheta (u j.succ) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne (Fin.succ_ne_zero j)]
    rw [htail, neg_mul]
  have hθ_num : τ.jacobiOddTheta (z - (u 0 + 1) + u ⟨1, by omega⟩) =
      -τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩) := by
    rw [show z - (u 0 + 1) + u ⟨1, by omega⟩ = (z - u 0 + u ⟨1, by omega⟩) - 1 by ring]
    exact jacobiOddTheta_sub_one τ _
  have hθ_den : τ.jacobiOddTheta (z - (u 0 + 1)) = -τ.jacobiOddTheta (z - u 0) := by
    rw [show z - (u 0 + 1) = (z - u 0) - 1 by ring]
    exact jacobiOddTheta_sub_one τ _
  simp only [Pi.neg_apply, diagZetaInvMatrix_mulVec, phiVec_apply, hu0, hu1, hprod, hθ_num,
    hθ_den, nuShift_add_one hN u (k : ℤ) τ]
  ring

/-- Shift of $u_0$ by $\tau$ on $\Phi_N$ (`main.tex:1418-1428`). -/
theorem phiVec_add_tau {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (z : ℂ) (τ : ℍ) :
    phiVec hN (Function.update u 0 (u 0 + (τ : ℂ))) z τ =
      (-cexp (2 * π * I * sumVec u / (N : ℂ)) * cexp (π * I * (τ : ℂ) / (N : ℂ))) •
        (upShiftMatrix N *ᵥ phiVec hN u z τ) := by
  funext k
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : (⟨1, by omega⟩ : Fin (N + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
  have hu0 : Function.update u 0 (u 0 + (τ : ℂ)) 0 = u 0 + (τ : ℂ) :=
    Function.update_self 0 _ u
  have hu1 : Function.update u 0 (u 0 + (τ : ℂ)) ⟨1, by omega⟩ = u ⟨1, by omega⟩ :=
    Function.update_of_ne h1 _ u
  have hprod : ∏ j : Fin (N + 1), τ.jacobiOddTheta (Function.update u 0 (u 0 + (τ : ℂ)) j) =
      -cexp (-π * I * (τ : ℂ) - 2 * π * I * u 0) *
        ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hu0, UpperHalfPlane.jacobiOddTheta_add_tau]
    have htail : ∏ j : Fin N, τ.jacobiOddTheta (Function.update u 0 (u 0 + (τ : ℂ)) j.succ) =
        ∏ j : Fin N, τ.jacobiOddTheta (u j.succ) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [Function.update_of_ne (Fin.succ_ne_zero j)]
    rw [htail, mul_assoc]
  have hθ_num : τ.jacobiOddTheta (z - (u 0 + (τ : ℂ)) + u ⟨1, by omega⟩) =
      -cexp (-π * I * (τ : ℂ) + 2 * π * I * (z - u 0 + u ⟨1, by omega⟩)) *
        τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩) := by
    rw [show z - (u 0 + (τ : ℂ)) + u ⟨1, by omega⟩ =
      (z - u 0 + u ⟨1, by omega⟩) - (τ : ℂ) by ring]
    exact jacobiOddTheta_sub_tau τ _
  have hθ_den : τ.jacobiOddTheta (z - (u 0 + (τ : ℂ))) =
      -cexp (-π * I * (τ : ℂ) + 2 * π * I * (z - u 0)) * τ.jacobiOddTheta (z - u 0) := by
    rw [show z - (u 0 + (τ : ℂ)) = (z - u 0) - (τ : ℂ) by ring]
    exact jacobiOddTheta_sub_tau τ _
  have hnu_shift : nuShift hN u ((k : ℤ) + 1) τ =
      nuShift hN u ((⟨(k.1 + 1) % N, Nat.mod_lt _ hN⟩ : Fin N) : ℤ) τ := by
    rcases lt_or_ge (k.1 + 1) N with hlt | hge
    · congr 1; exact_mod_cast (Nat.mod_eq_of_lt hlt).symm
    · have hk_eq : k.1 + 1 = N := by omega
      simp only [hk_eq, Nat.mod_self, Nat.cast_zero]
      rw [show (k : ℤ) + 1 = 0 + (N : ℤ) by omega]
      exact nuShift_add_N hN u 0 τ
  have hexp_comb :
      (cexp (-π * I * (τ : ℂ) + 2 * π * I * (z - u 0 + u ⟨1, by omega⟩)) /
          (cexp (-π * I * (τ : ℂ) + 2 * π * I * (z - u 0)) *
            cexp (-π * I * (τ : ℂ) - 2 * π * I * u 0))) *
        (cexp (-2 * π * I * (∑ j : Fin (N - 1), vVec hN u j / (N : ℂ))) *
          cexp (-π * I * ((N : ℂ) - 1) * (τ : ℂ) / (N : ℂ))) =
      cexp (2 * π * I * sumVec u / (N : ℂ)) * cexp (π * I * (τ : ℂ) / (N : ℂ)) := by
    have hsum_div : ∑ j : Fin (N - 1), vVec hN u j / (N : ℂ) =
        u 0 + u ⟨1, by omega⟩ - sumVec u / (N : ℂ) := by
      rw [← Finset.sum_div, sum_vVec_eq hN u]; field_simp [hN0]
    rw [hsum_div]
    simp_rw [← Complex.exp_add]
    rw [← Complex.exp_sub, ← Complex.exp_add]
    congr 1; field_simp [hN0]; ring
  simp only [Pi.smul_apply, smul_eq_mul, upShiftMatrix_mulVec hN, phiVec_apply, hu0, hu1, hprod,
    hθ_num, hθ_den, nuShift_add_tau hN u (k : ℤ) τ, hnu_shift]
  set E_num : ℂ := cexp (-π * I * (τ : ℂ) + 2 * π * I * (z - u 0 + u ⟨1, by omega⟩))
  set E_den1 : ℂ := cexp (-π * I * (τ : ℂ) + 2 * π * I * (z - u 0))
  set E_den2 : ℂ := cexp (-π * I * (τ : ℂ) - 2 * π * I * u 0)
  have hfrac :
      I * ModularForm.eta (τ : ℂ) ^ 3 * τ.jacobiOddTheta z *
          (-E_num * τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩)) /
          (-E_den1 * τ.jacobiOddTheta (z - u 0) * τ.jacobiOddTheta (z + u ⟨1, by omega⟩) *
            (-E_den2 * ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j))) *
          (cexp (-2 * π * I * (∑ j : Fin (N - 1), vVec hN u j / (N : ℂ))) *
            cexp (-π * I * ((N : ℂ) - 1) * (τ : ℂ) / (N : ℂ))) =
        -(cexp (2 * π * I * sumVec u / (N : ℂ)) * cexp (π * I * (τ : ℂ) / (N : ℂ))) *
          (I * ModularForm.eta (τ : ℂ) ^ 3 * τ.jacobiOddTheta z *
            τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩) /
            (τ.jacobiOddTheta (z - u 0) * τ.jacobiOddTheta (z + u ⟨1, by omega⟩) *
              ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j))) := by
    rw [← hexp_comb]; simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
  rw [← mul_assoc _ _ (nuShift hN u _ τ), hfrac]
  ring

/-- Modular $T$-transformation of $\Phi_N$ (`main.tex:1431-1435`). -/
theorem phiVec_add_one_tau {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (z : ℂ) (τ : ℍ) :
    phiVec hN u z (ModularGroup.T • τ) =
      cexp (-π * I * (N : ℂ) / 4) • (diagTInvMatrix N *ᵥ phiVec hN u z τ) := by
  funext k
  have hT : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := coe_modular_T_smul τ
  have heta : ModularForm.eta ((ModularGroup.T • τ : ℍ) : ℂ) ^ 3 =
      cexp (π * I / 4) * ModularForm.eta (τ : ℂ) ^ 3 := by
    rw [hT, show (τ : ℂ) + 1 = (τ : ℂ) + ((1 : ℤ) : ℂ) by push_cast; rfl,
      ModularForm.eta_add_int 1 (τ : ℂ), mul_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring
  have hexp_ratio :
      (cexp (π * I / 4) * cexp (π * I / 4) * cexp (π * I / 4)) /
        (cexp (π * I / 4) * cexp (π * I / 4) * cexp (π * I / 4) ^ (N + 1)) =
      cexp (-π * I * (N : ℂ) / 4) := by
    simp_rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  simp only [Pi.smul_apply, smul_eq_mul, diagTInvMatrix_mulVec, phiVec_apply, heta,
    UpperHalfPlane.jacobiOddTheta_add_one_tau, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_fin, nuShift_add_one_tau hN u (k : ℤ) τ]
  set e : ℂ := cexp (π * I / 4)
  have hfrac :
      I * (e * ModularForm.eta (τ : ℂ) ^ 3) * (e * τ.jacobiOddTheta z) *
          (e * τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩)) /
          (e * τ.jacobiOddTheta (z - u 0) * (e * τ.jacobiOddTheta (z + u ⟨1, by omega⟩)) *
            (e ^ (N + 1) * ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j))) =
        cexp (-π * I * (N : ℂ) / 4) *
          (I * ModularForm.eta (τ : ℂ) ^ 3 * τ.jacobiOddTheta z *
            τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩) /
            (τ.jacobiOddTheta (z - u 0) * τ.jacobiOddTheta (z + u ⟨1, by omega⟩) *
              ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j))) := by
    rw [← hexp_ratio]; simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
  rw [hfrac]; simp only [zpow_natCast]; ring

/-- Modular $S$-transformation of $\Phi_N$ (`main.tex:1438-1440`). -/
theorem phiVec_S_smul {N : ℕ} (hN : 0 < N) (u : Fin (N + 1) → ℂ) (z : ℂ) (τ : ℍ) :
    phiVec hN (fun j ↦ u j / (τ : ℂ)) (z / (τ : ℂ)) (ModularGroup.S • τ) =
      (((-I * (τ : ℂ)) ^ (1 / 2 : ℂ) / ((-I) ^ (N + 1) * (N : ℂ) ^ (1 / 2 : ℂ))) *
        cexp (-π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ)))) •
        (conjFourierMatrix N *ᵥ phiVec hN u z τ) := by
  funext k
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set s : ℂ := (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)
  have hbase_ne : -I * (τ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ
  have hs_ne : s ≠ 0 := by
    dsimp only [s]; rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hbase_ne
  have hs_pow : (-I * (τ : ℂ)) ^ (((N : ℂ) - 1) / 2) = s ^ (N - 1) := by
    rw [cpow_half_pow_nat _ hbase_ne (N - 1), Nat.cast_sub hN, Nat.cast_one]
  have heta : ModularForm.eta ((ModularGroup.S • τ : ℍ) : ℂ) ^ 3 =
      s ^ 3 * ModularForm.eta (τ : ℂ) ^ 3 := by
    rw [coe_modular_S_smul τ, ModularForm.eta_neg_one_div τ,
      cexp_neg_pi_I_div_four_mul_sqrt τ, mul_pow]
  have hdiv_arg : z / (τ : ℂ) - u 0 / (τ : ℂ) + u ⟨1, by omega⟩ / (τ : ℂ) =
      (z - u 0 + u ⟨1, by omega⟩) / (τ : ℂ) := by ring
  have hdiv_arg1 : z / (τ : ℂ) - u 0 / (τ : ℂ) = (z - u 0) / (τ : ℂ) := by ring
  have hdiv_arg2 : z / (τ : ℂ) + u ⟨1, by omega⟩ / (τ : ℂ) = (z + u ⟨1, by omega⟩) / (τ : ℂ) := by
    ring
  have hprod : ∏ j : Fin (N + 1), (ModularGroup.S • τ).jacobiOddTheta (u j / (τ : ℂ)) =
      ((-I * s) ^ (N + 1) * cexp (π * I * (∑ j : Fin (N + 1), u j ^ 2) / (τ : ℂ))) *
        ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j) := by
    simp_rw [UpperHalfPlane.jacobiOddTheta_neg_inv_tau, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_fin, ← Complex.exp_sum]
    rw [show (-I * ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) = -I * s from rfl,
      Finset.mul_sum, Finset.sum_div]
    ring
  have hquad_exp :
      (cexp (π * I * z ^ 2 / (τ : ℂ)) *
          cexp (π * I * (z - u 0 + u ⟨1, by omega⟩) ^ 2 / (τ : ℂ))) /
          (cexp (π * I * (z - u 0) ^ 2 / (τ : ℂ)) *
            cexp (π * I * (z + u ⟨1, by omega⟩) ^ 2 / (τ : ℂ)) *
            cexp (π * I * (∑ j : Fin (N + 1), u j ^ 2) / (τ : ℂ))) *
        cexp (π * I / (τ : ℂ) *
          ∑ i : Fin (N - 1), ∑ j : Fin (N - 1),
            vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j) =
      cexp (-π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ))) := by
    simp_rw [← Complex.exp_add]
    rw [← Complex.exp_sub, ← Complex.exp_add]
    congr 1
    have hpoly : z ^ 2 + (z - u 0 + u ⟨1, by omega⟩) ^ 2 -
        ((z - u 0) ^ 2 + (z + u ⟨1, by omega⟩) ^ 2) = -2 * u 0 * u ⟨1, by omega⟩ := by ring
    calc
      π * I * z ^ 2 / (τ : ℂ) + π * I * (z - u 0 + u ⟨1, by omega⟩) ^ 2 / (τ : ℂ) -
          (π * I * (z - u 0) ^ 2 / (τ : ℂ) + π * I * (z + u ⟨1, by omega⟩) ^ 2 / (τ : ℂ) +
            π * I * (∑ j : Fin (N + 1), u j ^ 2) / (τ : ℂ)) +
          π * I / (τ : ℂ) * ∑ i, ∑ j, vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j
        = π * I / (τ : ℂ) * (-2 * u 0 * u ⟨1, by omega⟩ - (∑ j : Fin (N + 1), u j ^ 2) +
            ∑ i, ∑ j, vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j) := by
          linear_combination (π * I / (τ : ℂ)) * hpoly
      _ = π * I / (τ : ℂ) * (-(sumVec u ^ 2) / (N : ℂ)) := by
          rw [sHatInv_quad_vVec_identity hN u]
      _ = _ := by ring
  have hscal_alg :
      ((-I * s) * (-I * s) * s ^ 3) / ((-I * s) * (-I * s) * (-I * s) ^ (N + 1)) *
        (s ^ (N - 1) / (N : ℂ) ^ (1 / 2 : ℂ)) =
      s / ((-I) ^ (N + 1) * (N : ℂ) ^ (1 / 2 : ℂ)) := by
    have hI_ne : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
    have hN_pow_ne : (N : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hN0
    have hs_pow_eq : s ^ (N + 3) = s ^ (N - 1) * s ^ 4 := by rw [← pow_add]; congr 1; omega
    rw [mul_pow, show (-I * s) * (-I * s) * s ^ 3 = (-I) ^ 2 * s ^ 5 by ring,
      show (-I * s) * (-I * s) * ((-I) ^ (N + 1) * s ^ (N + 1)) =
        (-I) ^ 2 * (-I) ^ (N + 1) * s ^ (N + 3) by
        rw [← pow_add, show (N + 1) + 2 = N + 3 by omega]; ring,
      hs_pow_eq]
    field_simp [hs_ne, pow_ne_zero 2 hI_ne, pow_ne_zero (N + 1) hI_ne,
      pow_ne_zero (N - 1) hs_ne, hN_pow_ne]
  simp only [Pi.smul_apply, smul_eq_mul, phiVec_apply]
  rw [hdiv_arg, hdiv_arg1, hdiv_arg2, heta, hprod]
  simp only [UpperHalfPlane.jacobiOddTheta_neg_inv_tau, nuShift_S_smul hN u (k : ℤ) τ, hs_pow]
  rw [show (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) = s from rfl]
  set N0 : ℂ := I * ModularForm.eta (τ : ℂ) ^ 3 * τ.jacobiOddTheta z *
    τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩)
  set D0 : ℂ := τ.jacobiOddTheta (z - u 0) * τ.jacobiOddTheta (z + u ⟨1, by omega⟩) *
    ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j)
  set E1 : ℂ := cexp (π * I * z ^ 2 / (τ : ℂ))
  set E2 : ℂ := cexp (π * I * (z - u 0 + u ⟨1, by omega⟩) ^ 2 / (τ : ℂ))
  set E3 : ℂ := cexp (π * I * (z - u 0) ^ 2 / (τ : ℂ))
  set E4 : ℂ := cexp (π * I * (z + u ⟨1, by omega⟩) ^ 2 / (τ : ℂ))
  set E5 : ℂ := cexp (π * I * (∑ j : Fin (N + 1), u j ^ 2) / (τ : ℂ))
  set E6 : ℂ := cexp (π * I / (τ : ℂ) *
    ∑ i : Fin (N - 1), ∑ j : Fin (N - 1), vVec hN u i * (sHatInv N i j : ℂ) * vVec hN u j)
  have hsum_rhs :
      (conjFourierMatrix N *ᵥ phiVec hN u z τ) k =
        (N0 / D0) * ∑ j : Fin N, zetaRoot N ^ ((j : ℤ) * (k : ℤ)) * nuShift hN u (j : ℤ) τ := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [conjFourierMatrix_apply, phiVec_apply,
      show ((j : ℤ) * (k : ℤ) : ℤ) = ((k.1 * j.1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    dsimp only [N0, D0]; ring
  have hfrac :
      I * (s ^ 3 * ModularForm.eta (τ : ℂ) ^ 3) * (-I * s * E1 * τ.jacobiOddTheta z) *
          (-I * s * E2 * τ.jacobiOddTheta (z - u 0 + u ⟨1, by omega⟩)) /
          ((-I * s * E3 * τ.jacobiOddTheta (z - u 0)) *
            (-I * s * E4 * τ.jacobiOddTheta (z + u ⟨1, by omega⟩)) *
            ((-I * s) ^ (N + 1) * E5 * ∏ j : Fin (N + 1), τ.jacobiOddTheta (u j))) *
          (s ^ (N - 1) / (N : ℂ) ^ (1 / 2 : ℂ) * E6) =
        (s / ((-I) ^ (N + 1) * (N : ℂ) ^ (1 / 2 : ℂ)) *
          cexp (-π * I * sumVec u ^ 2 / ((N : ℂ) * (τ : ℂ)))) * (N0 / D0) := by
    rw [← hscal_alg, ← hquad_exp]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring
  rw [hsum_rhs, ← mul_assoc _ _ (∑ j : Fin N, _), hfrac]
  ring

/-! ### 5. Lemma 5: Transformation Laws of Zwegers' Completion $R(u; \tau)$ -/

/-- Shift transformation $R(u + 1; \tau) = -R(u; \tau)$ (`main.tex:1611-1613`). -/
theorem zwegersR_add_one (u : ℂ) (τ : ℍ) :
    ModularForm.zwegersR (u + 1) τ = -ModularForm.zwegersR u τ :=
  ModularForm.zwegersR_add_one u τ

/-- Quasi-periodicity of $R(u; \tau)$ under $u \mapsto u + \tau$ (`main.tex:1616-1618`). -/
theorem zwegersR_add_tau (u : ℂ) (τ : ℍ) :
    ModularForm.zwegersR (u + (τ : ℂ)) τ =
      -cexp (2 * π * I * u + π * I * (τ : ℂ)) * ModularForm.zwegersR u τ +
        2 * cexp (π * I * u + 3 * π * I * (τ : ℂ) / 4) :=
  ModularForm.zwegersR_add_tau u τ

/-- Modular $T$-transformation of $R(u; \tau)$ (`main.tex:1621-1623`). -/
theorem zwegersR_add_one_tau (u : ℂ) (τ : ℍ) :
    ModularForm.zwegersR u (ModularGroup.T • τ) =
      cexp (-π * I / 4) * ModularForm.zwegersR u τ :=
  ModularForm.zwegersR_add_one_tau u τ

/-- Modular $S$-transformation of $R(u; \tau)$ (`main.tex:1626-1627`). -/
theorem zwegersR_S_transform (u : ℂ) (τ : ℍ) :
    cexp (π * I * u ^ 2 / (τ : ℂ)) / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
      ModularForm.zwegersR (u / (τ : ℂ)) (ModularGroup.S • τ) =
      -ModularForm.zwegersR u τ + ModularForm.mordellIntegral u τ :=
  ModularForm.zwegersR_S_transform u τ

/-! ### 6. Lemma 6: Level-$N$ Decomposition Relation for $R(u; \tau / N)$ -/

/-- Division-with-remainder bijection $(k, n) \mapsto N n + k$ on
$\mathrm{Fin}\,N \times \mathbb{Z} \simeq \mathbb{Z}$ for $N > 0$ (`main.tex:1661`). -/
def divRemEquiv {N : ℕ} (hN : 0 < N) : Fin N × ℤ ≃ ℤ where
  toFun p := (N : ℤ) * p.2 + (p.1 : ℤ)
  invFun m :=
    let k : ℤ := m % (N : ℤ)
    have hk0 : 0 ≤ k := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hN.ne')
    have hkN : k < (N : ℤ) := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hN)
    (⟨k.toNat, by omega⟩, m / (N : ℤ))
  left_inv p := by
    rcases p with ⟨k, n⟩
    have hN0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hN.ne'
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg _
    have hkN : (k : ℤ) < (N : ℤ) := by exact_mod_cast k.isLt
    have hmod : ((N : ℤ) * n + (k : ℤ)) % (N : ℤ) = (k : ℤ) := by
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hk0 hkN]
    have hdiv : ((N : ℤ) * n + (k : ℤ)) / (N : ℤ) = n := by
      rw [add_comm, Int.add_mul_ediv_left _ _ hN0, Int.ediv_eq_zero_of_lt hk0 hkN, zero_add]
    ext1
    · ext; dsimp only; rw [hmod, Int.toNat_natCast]
    · dsimp only; exact hdiv
  right_inv m := by
    dsimp only
    have hk0 : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hN.ne')
    have hcoe : ((⟨(m % (N : ℤ)).toNat, by
        have hkN : m % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hN)
        omega⟩ : Fin N) : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg hk0
    rw [hcoe]; exact Int.mul_ediv_add_emod m (N : ℤ)

/-- Level-$N$ $N^2 \tau$ decomposition identity for Zwegers' completion $R$
(`main.tex:1658-1672`). -/
theorem zwegersR_mul_sq {N : ℕ} (hN : 0 < N) (u : ℂ) (τ : ℍ) :
    ModularForm.zwegersR u τ =
      I ^ (N + 1) * cexp (π * I * ((N : ℂ) - 1) * u) *
        cexp (-π * I * ((N : ℂ) - 1) ^ 2 * (τ : ℂ) / 4) *
        ∑ k : Fin N, (-1 : ℂ) ^ (k : ℕ) * cexp (-2 * π * I * (k : ℂ) * u) *
          cexp (-π * I * (k : ℂ) * ((k : ℂ) - (N : ℂ) + 1) * (τ : ℂ)) *
          ModularForm.zwegersR
            ((N : ℂ) * u + (N : ℂ) * (2 * (k : ℂ) - (N : ℂ) + 1) / 2 * (τ : ℂ) +
              ((N : ℂ) + 1) / 2)
            (mulUpperHalfPlane (Nat.mul_pos hN hN) τ) := by
  have hNR0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm_rw : ModularForm.zwegersR u τ =
      ∑' m : ℤ, ModularForm.zwegersRTerm m u τ := by
    rw [ModularForm.zwegersR_def]
    exact tsum_congr fun m ↦ (ModularForm.zwegersRTerm_def m u τ).symm
  have hsum_p : Summable fun p : Fin N × ℤ ↦
      ModularForm.zwegersRTerm (divRemEquiv hN p) u τ :=
    (ModularForm.summable_zwegersR u τ).comp_injective (divRemEquiv hN).injective
  rw [hterm_rw, ← (divRemEquiv hN).tsum_eq, hsum_p.tsum_prod, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set τ' : ℍ := mulUpperHalfPlane (Nat.mul_pos hN hN) τ
  set u' : ℂ := (N : ℂ) * u + (N : ℂ) * (2 * (k : ℂ) - (N : ℂ) + 1) / 2 * (τ : ℂ) +
    ((N : ℂ) + 1) / 2
  have hrhs_rw : ModularForm.zwegersR u' τ' = ∑' n : ℤ, ModularForm.zwegersRTerm n u' τ' := by
    rw [ModularForm.zwegersR_def]
    exact tsum_congr fun n ↦ (ModularForm.zwegersRTerm_def n u' τ').symm
  rw [hrhs_rw, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  dsimp only [divRemEquiv, Equiv.coe_fn_mk]
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg _
  have hkN : (k : ℤ) < (N : ℤ) := by exact_mod_cast k.isLt
  have hiff : (0 ≤ (N : ℤ) * n + (k : ℤ)) ↔ 0 ≤ n := by
    constructor <;> intro hn
    · by_contra hlt
      have hn1 : n ≤ -1 := by omega
      have hbad : (N : ℤ) * n + (k : ℤ) < 0 := by nlinarith
      omega
    · nlinarith
  have hu'_im : u'.im = (N : ℝ) * u.im + (N : ℝ) * (2 * (k : ℝ) - (N : ℝ) + 1) / 2 * τ.im := by
    dsimp only [u']; simp [Complex.add_im, Complex.mul_im]
  have hτ'_im : τ'.im = (N : ℝ) ^ 2 * τ.im := by
    dsimp only [τ']; rw [im_mulUpperHalfPlane, Nat.cast_mul, sq]
  have hsqrt' : Real.sqrt (2 * τ'.im) = (N : ℝ) * Real.sqrt (2 * τ.im) := by
    rw [hτ'_im, show 2 * ((N : ℝ) ^ 2 * τ.im) = (N : ℝ) ^ 2 * (2 * τ.im) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg N)]
  have hargE :
      ((((N : ℤ) * n + (k : ℤ) : ℤ) : ℝ) + 1 / 2 + u.im / τ.im) * Real.sqrt (2 * τ.im) =
        ((n : ℝ) + 1 / 2 + u'.im / τ'.im) * Real.sqrt (2 * τ'.im) := by
    rw [hu'_im, hsqrt', hτ'_im]; push_cast; field_simp [hNR0, τ.im_ne_zero]; ring
  have hneg_one_pow : (-1 : ℂ) ^ ((N : ℤ) * n + (k : ℤ)) =
      (-1 : ℂ) ^ ((N : ℤ) * n) * (-1 : ℂ) ^ (k : ℕ) := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]
  have hexp_half : cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * (((N : ℂ) + 1) / 2)) =
      (-I) ^ (N + 1) * (-1 : ℂ) ^ ((N : ℤ) * n) * (-1 : ℂ) ^ n := by
    have h1 : cexp (((-(n * ((N : ℤ) + 1)) : ℤ) : ℂ) * (π * I)) =
        (-1 : ℂ) ^ ((N : ℤ) * n) * (-1 : ℂ) ^ n := by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I, _root_.zpow_neg, ← _root_.inv_zpow, inv_neg,
        inv_one, show n * ((N : ℤ) + 1) = (N : ℤ) * n + n by ring, zpow_add₀ (by norm_num)]
    have h2 : cexp (-((N + 1 : ℕ) : ℂ) * (π * I / 2)) = (-I) ^ (N + 1) := by
      rw [show -((N + 1 : ℕ) : ℂ) * (π * I / 2) = ((N + 1 : ℕ) : ℂ) * (-(π * I / 2)) by ring,
        Complex.exp_nat_mul, Complex.exp_neg,
        show π * I / 2 = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I, inv_I]
    rw [show -2 * π * I * ((n : ℂ) + 1 / 2) * (((N : ℂ) + 1) / 2) =
        (-((N + 1 : ℕ) : ℂ) * (π * I / 2)) +
          (((-(n * ((N : ℤ) + 1)) : ℤ) : ℂ) * (π * I)) by push_cast; ring,
      Complex.exp_add, h1, h2]
    ring
  have hI_cancel : I ^ (N + 1) * (-I) ^ (N + 1) = 1 := by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  have hnn_cancel : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, _root_.zpow_mul]; simp
  have hexp_main :
      cexp (-2 * π * I * ((((N : ℤ) * n + (k : ℤ) : ℤ) : ℂ) + 1 / 2) * u -
          π * I * ((((N : ℤ) * n + (k : ℤ) : ℤ) : ℂ) + 1 / 2) ^ 2 * (τ : ℂ)) =
        cexp (π * I * ((N : ℂ) - 1) * u) * cexp (-π * I * ((N : ℂ) - 1) ^ 2 * (τ : ℂ) / 4) *
          (cexp (-2 * π * I * (k : ℂ) * u) *
            cexp (-π * I * (k : ℂ) * ((k : ℂ) - (N : ℂ) + 1) * (τ : ℂ))) *
          cexp (-2 * π * I * ((n : ℂ) + 1 / 2) *
              ((N : ℂ) * u + (N : ℂ) * (2 * (k : ℂ) - (N : ℂ) + 1) / 2 * (τ : ℂ)) -
            π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ' : ℂ)) := by
    simp_rw [← Complex.exp_add]
    congr 1; dsimp only [τ']; rw [coe_mulUpperHalfPlane]; push_cast; ring
  have hτ'_exp :
      cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * u' - π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ' : ℂ)) =
        cexp (-2 * π * I * ((n : ℂ) + 1 / 2) * (((N : ℂ) + 1) / 2)) *
          cexp (-2 * π * I * ((n : ℂ) + 1 / 2) *
              ((N : ℂ) * u + (N : ℂ) * (2 * (k : ℂ) - (N : ℂ) + 1) / 2 * (τ : ℂ)) -
            π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ' : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp only [u']; ring
  have hite :
      (if 0 ≤ (N : ℤ) * n + (k : ℤ) then (1 : ℝ) else -1) = if 0 ≤ n then (1 : ℝ) else -1 := by
    simp only [hiff]
  rw [ModularForm.zwegersRTerm_def, ModularForm.zwegersRTerm_def, hite, hargE,
    hτ'_exp, hexp_main, hexp_half, hneg_one_pow]
  have h1 : (I ^ (N + 1) * (-I) ^ (N + 1)) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) = 1 := by
    rw [hI_cancel, hnn_cancel, one_mul]
  conv_lhs =>
    rw [← one_mul (_ * _ * _)]
    arg 1
    rw [← h1]
  ring

/-- Level-$N$ decomposition identity for $R(u; \tau / N)$ (`main.tex:1634-1637`). -/
theorem zwegersR_div_relation {N : ℕ} (hN : 0 < N) (u : ℂ) (τ : ℍ) :
    (-I) ^ (N + 1) * cexp (-π * I * ((N : ℂ) - 1) * u) *
        cexp (π * I * ((N : ℂ) - 1) ^ 2 * (τ : ℂ) / (4 * (N : ℂ))) *
        ModularForm.zwegersR u (divUpperHalfPlane hN τ) =
      ∑ k : Fin N, (-1 : ℂ) ^ (k : ℕ) * cexp (-2 * π * I * (k : ℂ) * u) *
        cexp (-π * I * (k : ℂ) * ((k : ℂ) - (N : ℂ) + 1) * (τ : ℂ) / (N : ℂ)) *
        ModularForm.zwegersR
          ((N : ℂ) * u + (k : ℂ) * (τ : ℂ) - ((N : ℂ) - 1) / 2 * (τ : ℂ) + ((N : ℂ) + 1) / 2)
          (mulUpperHalfPlane hN τ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hR := zwegersR_mul_sq hN u (divUpperHalfPlane hN τ)
  have hτ_sq : mulUpperHalfPlane (Nat.mul_pos hN hN) (divUpperHalfPlane hN τ) =
      mulUpperHalfPlane hN τ := by
    rw [mulUpperHalfPlane_mulUpperHalfPlane hN, mulUpperHalfPlane_divUpperHalfPlane hN]
  have hI_cancel : (-I) ^ (N + 1) * I ^ (N + 1) = 1 := by
    rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  have hexp_u : cexp (-π * I * ((N : ℂ) - 1) * u) * cexp (π * I * ((N : ℂ) - 1) * u) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp_τ : cexp (π * I * ((N : ℂ) - 1) ^ 2 * (τ : ℂ) / (4 * (N : ℂ))) *
      cexp (-π * I * ((N : ℂ) - 1) ^ 2 * ((divUpperHalfPlane hN τ : ℍ) : ℂ) / 4) = 1 := by
    rw [coe_divUpperHalfPlane, ← Complex.exp_add]; convert Complex.exp_zero using 2
    field_simp [hN0]; ring
  have harg_k : ∀ k : Fin N,
      (N : ℂ) * u + (N : ℂ) * (2 * (k : ℂ) - (N : ℂ) + 1) / 2 *
          ((divUpperHalfPlane hN τ : ℍ) : ℂ) + ((N : ℂ) + 1) / 2 =
        (N : ℂ) * u + (k : ℂ) * (τ : ℂ) - ((N : ℂ) - 1) / 2 * (τ : ℂ) + ((N : ℂ) + 1) / 2 := by
    intro k; rw [coe_divUpperHalfPlane]; field_simp [hN0]; ring
  have hpow_k : ∀ k : Fin N,
      -π * I * (k : ℂ) * ((k : ℂ) - (N : ℂ) + 1) * ((divUpperHalfPlane hN τ : ℍ) : ℂ) =
        -π * I * (k : ℂ) * ((k : ℂ) - (N : ℂ) + 1) * (τ : ℂ) / (N : ℂ) := by
    intro k; rw [coe_divUpperHalfPlane]; ring
  have hpref :
      (-I) ^ (N + 1) * cexp (-π * I * ((N : ℂ) - 1) * u) *
          cexp (π * I * ((N : ℂ) - 1) ^ 2 * (τ : ℂ) / (4 * (N : ℂ))) *
          (I ^ (N + 1) * cexp (π * I * ((N : ℂ) - 1) * u) *
            cexp (-π * I * ((N : ℂ) - 1) ^ 2 * ((divUpperHalfPlane hN τ : ℍ) : ℂ) / 4)) =
        1 := by
    calc
      _ = ((-I) ^ (N + 1) * I ^ (N + 1)) *
            (cexp (-π * I * ((N : ℂ) - 1) * u) * cexp (π * I * ((N : ℂ) - 1) * u)) *
            (cexp (π * I * ((N : ℂ) - 1) ^ 2 * (τ : ℂ) / (4 * (N : ℂ))) *
              cexp (-π * I * ((N : ℂ) - 1) ^ 2 * ((divUpperHalfPlane hN τ : ℍ) : ℂ) / 4)) := by
            ring
      _ = 1 := by rw [hI_cancel, hexp_u, hexp_τ, one_mul, one_mul]
  rw [hR, ← mul_assoc _ _ (∑ k : Fin N, _), hpref, one_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hτ_sq, harg_k k, hpow_k k]

end

end Papers.arxiv_2503_11955
