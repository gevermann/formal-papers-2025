module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matěj Kuře, Adam Peichl, Jaroslav Bušek,
   Nejat Olgac, Tomáš Vyhlídal, "Non-collocated vibration absorption using delayed resonator for
   spectral and spacial tuning -- analysis and experimental validation", arXiv:2504.01812 (v1),
   https://arxiv.org/abs/2504.01812. Original paper copyright (c) 2024 by the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01812.ResonatorTuning
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Physical Well-Posedness and Experimental Three-Cart Validation Setup

Formalizes Section 4 of `arXiv:2504.01812v1` together with general
physical-chain imaginary-axis invertibility of the open-loop resonant dynamic stiffness matrix
`D_R(iω)`. Constructive intended-domain non-vacuity and errata witnesses reside in
`Papers.arxiv_2504_01812.NonVacuityAndErrata`.

## Main declarations

- `MassSpringDamperChain.det_openLoopResonant_imag_ne_zero`: proves that for every physically
  valid chain (`IsPhysical`), every target index `n : Fin d`, and every real frequency `ω : ℝ`,
  the open-loop resonant dynamic stiffness matrix `D_R(iω) = M_R (iω)² + C_R (iω) + K_R` is
  invertible (`det(D_R(iω)) ≠ 0`).
- `experimentalCartChain`, `experimentalCartChain_isPhysical`, `experimentalCartChain_massMatrix`,
  `experimentalCartChain_dampingMatrix`, `experimentalCartChain_stiffnessMatrix`,
  `experimentalCartChain_input_vecs`: the 3-cart mechatronic testbed of Section 4 and Table 1
  (`d = 3`, `p = 1` in 1-based indexing), with exact `4 × 4` structural matrices and input vectors.
- `experimentalCartChain_resonantCompliance_ne_zero_zero`,
  `experimentalCartChain_resonantCompliance_ne_zero_one`,
  `experimentalCartChain_resonantCompliance_ne_zero_two`: non-vanishing of the resonant compliance
  at all three targets `m_1, m_2, m_3` for the low-frequency (`4.20 Hz`) and high-frequency
  (`8.30 Hz`) operating regimes of Sections 4.2–4.3.
- `experimentalCartChain_negativeGainBranch_poles`: conjugate resonant pole placement at `±iω`
  and transfer-function annihilation `P(iω; g, τ) = 0` on the invertible locus across all three
  targets and both operating frequencies.

## Source correspondence

Corresponds to `modal_main_Automatica.tex`:
- Section 4, Table 1, and
  unnumbered `4 × 4` matrices `M, C, K, B_f, B_u, E_1, E_2, E_3`: `experimentalCartChain` and
  its matrix/vector evaluation lemmas.
- Sections 4.2–4.3 (`\eqref{eq:set1}`–`\eqref{eq:set3}`, `\eqref{eq:set1h}`–`\eqref{eq:set3h}`):
  operating frequencies `4.20 Hz` and `8.30 Hz` and sequential targets `n = 0, 1, 2`.
-/

@[expose] public section

namespace Papers.arxiv_2504_01812

open Complex Matrix
open scoped BigOperators

/-! ### 1. Open-Loop Resonant Invertibility on the Imaginary Axis -/

private lemma hermitian_quadratic_re_im {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → ℂ) :
    (star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v)).re =
      ∑ i, ∑ j, A i j * ((v i).re * (v j).re + (v i).im * (v j).im) ∧
    (star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v)).im =
      ∑ i, ∑ j, A i j * ((v i).re * (v j).im - (v i).im * (v j).re) := by
  simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
    Finset.mul_sum, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hermitian_transpose_quadratic_im_eq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hsym : Aᵀ = A) (v : Fin m → ℂ) :
    (star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v)).im = 0 := by
  rw [(hermitian_quadratic_re_im A v).2]
  have hswap : ∑ i : Fin m, ∑ j : Fin m, A i j * ((v i).re * (v j).im - (v i).im * (v j).re) =
      -(∑ i : Fin m, ∑ j : Fin m, A i j * ((v i).re * (v j).im - (v i).im * (v j).re)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = A i j := by simpa using congrFun (congrFun hsym i) j
    rw [hij]
    ring
  linarith

private lemma rankOne_quadratic_re {m : ℕ} (u : Fin m → ℝ) (v : Fin m → ℂ) :
    (star v ⬝ᵥ ((vecMulVec u u).map Complex.ofReal *ᵥ v)).re =
      (∑ i, u i * (v i).re) ^ 2 + (∑ i, u i * (v i).im) ^ 2 := by
  rw [(hermitian_quadratic_re_im (vecMulVec u u) v).1]
  simp only [vecMulVec_apply, sq]
  have h1 : ∑ i, ∑ j, u i * u j * ((v i).re * (v j).re + (v i).im * (v j).im) =
      (∑ i, ∑ j, (u i * (v i).re) * (u j * (v j).re)) +
      (∑ i, ∑ j, (u i * (v i).im) * (u j * (v j).im)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, Finset.sum_mul_sum, Finset.sum_mul_sum]

private def restrictedElementVec {d : ℕ} (n : Fin d) (j : Fin (d + 1))
    (i : Fin (n.val + 1)) : ℝ :=
  chainElementVec d j (resonantIndex n i)

private lemma restrictedElementVec_eq_of_pos {d : ℕ} (n : Fin d)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n.val) (i : Fin (n.val + 1)) :
    restrictedElementVec n ⟨j, by omega⟩ i =
      (if i.val = j then 1 else 0) - (if i.val = j + 1 then 1 else 0) := by
  simp only [restrictedElementVec, chainElementVec_def, resonantIndex_def]
  have hj0 : j ≠ 0 := by omega
  have hjd : j ≠ d := by omega
  simp [hj0, hjd]

private def restrictedAbsorberDiffVec {d : ℕ} (ch : MassSpringDamperChain d) (n : Fin d)
    (i : Fin (n.val + 1)) : ℝ :=
  (absorberVec d - massVec ch.absorberPos) (resonantIndex n i)

private lemma restrictedAbsorberDiffVec_zero {d : ℕ} (ch : MassSpringDamperChain d) (n : Fin d) :
    restrictedAbsorberDiffVec ch n 0 = 1 := by
  have hne : (0 : Fin (d + 1)) ≠ ch.absorberPos.succ :=
    fun h ↦ Fin.succ_ne_zero ch.absorberPos h.symm
  simp [restrictedAbsorberDiffVec, Pi.sub_apply, absorberVec_apply, massVec_apply,
    resonantIndex_def, hne]

private lemma resonantCoupling_eq_sum_vecMulVec {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (n : Fin d) (wAbs : ℝ) (wLink : Fin (d + 1) → ℝ) :
    (chainCouplingMatrix wAbs wLink ch.absorberPos).submatrix (resonantIndex n) (resonantIndex n) =
      wAbs • vecMulVec (restrictedAbsorberDiffVec ch n) (restrictedAbsorberDiffVec ch n) +
        ∑ j : Fin (d + 1),
          wLink j • vecMulVec (restrictedElementVec n j) (restrictedElementVec n j) := by
  ext i k
  simp [chainCouplingMatrix_eq_sum_vecMulVec wAbs wLink ch.absorberPos, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
    restrictedAbsorberDiffVec, restrictedElementVec, smul_eq_mul]

private lemma resonantCoupling_kernel_trivial {d : ℕ} [NeZero d]
    (ch : MassSpringDamperChain d) (n : Fin d) {wAbs : ℝ} (hwAbs : 0 < wAbs)
    {wLink : Fin (d + 1) → ℝ} (hwLink : ∀ j, 0 < wLink j)
    {v : Fin (n.val + 1) → ℂ}
    (hquad : (star v ⬝ᵥ
      (((chainCouplingMatrix wAbs wLink ch.absorberPos).submatrix (resonantIndex n)
        (resonantIndex n)).map Complex.ofReal *ᵥ v)).re = 0) :
    v = 0 := by
  rw [resonantCoupling_eq_sum_vecMulVec] at hquad
  have hsum : wAbs * ((∑ i, restrictedAbsorberDiffVec ch n i * (v i).re) ^ 2 +
      (∑ i, restrictedAbsorberDiffVec ch n i * (v i).im) ^ 2) +
      ∑ j : Fin (d + 1), wLink j * ((∑ i, restrictedElementVec n j i * (v i).re) ^ 2 +
        (∑ i, restrictedElementVec n j i * (v i).im) ^ 2) = 0 := by
    have hre_lin : (star v ⬝ᵥ ((wAbs • vecMulVec (restrictedAbsorberDiffVec ch n)
        (restrictedAbsorberDiffVec ch n) +
        ∑ j : Fin (d + 1), wLink j •
          vecMulVec (restrictedElementVec n j) (restrictedElementVec n j)).map
          Complex.ofReal *ᵥ v)).re =
        wAbs * (star v ⬝ᵥ ((vecMulVec (restrictedAbsorberDiffVec ch n)
          (restrictedAbsorberDiffVec ch n)).map Complex.ofReal *ᵥ v)).re +
        ∑ j : Fin (d + 1), wLink j * (star v ⬝ᵥ ((vecMulVec (restrictedElementVec n j)
          (restrictedElementVec n j)).map Complex.ofReal *ᵥ v)).re := by
      rw [(hermitian_quadratic_re_im _ v).1, (hermitian_quadratic_re_im _ v).1]
      simp_rw [(hermitian_quadratic_re_im _ v).1]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, add_mul, Finset.sum_mul]
      simp_rw [Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      · conv_lhs =>
          rw [Finset.sum_comm]
          arg 2; ext k
          rw [Finset.sum_comm]
        conv_lhs =>
          rw [Finset.sum_comm]
          arg 2; ext j
          rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hre_lin, rankOne_quadratic_re] at hquad
    simpa only [rankOne_quadratic_re] using hquad
  have hnonneg_abs : 0 ≤ wAbs * ((∑ i, restrictedAbsorberDiffVec ch n i * (v i).re) ^ 2 +
      (∑ i, restrictedAbsorberDiffVec ch n i * (v i).im) ^ 2) := by
    positivity
  have hnonneg_links : ∀ j ∈ Finset.univ, 0 ≤ wLink j *
      ((∑ i, restrictedElementVec n j i * (v i).re) ^ 2 +
        (∑ i, restrictedElementVec n j i * (v i).im) ^ 2) := fun j _ ↦ by
    have := hwLink j
    positivity
  have habs_zero : (∑ i, restrictedAbsorberDiffVec ch n i * (v i).re) ^ 2 +
      (∑ i, restrictedAbsorberDiffVec ch n i * (v i).im) ^ 2 = 0 := by
    have hle : wAbs * ((∑ i, restrictedAbsorberDiffVec ch n i * (v i).re) ^ 2 +
        (∑ i, restrictedAbsorberDiffVec ch n i * (v i).im) ^ 2) ≤ 0 := by
      have hsum_nonneg := Finset.sum_nonneg hnonneg_links
      linarith
    have hzero : wAbs * ((∑ i, restrictedAbsorberDiffVec ch n i * (v i).re) ^ 2 +
        (∑ i, restrictedAbsorberDiffVec ch n i * (v i).im) ^ 2) = 0 := le_antisymm hle hnonneg_abs
    exact (mul_eq_zero.mp hzero).resolve_left hwAbs.ne'
  have hlink_zero : ∀ j : Fin (d + 1),
      (∑ i, restrictedElementVec n j i * (v i).re) ^ 2 +
        (∑ i, restrictedElementVec n j i * (v i).im) ^ 2 = 0 := by
    intro j
    have hsum_links : ∑ l : Fin (d + 1), wLink l *
        ((∑ i, restrictedElementVec n l i * (v i).re) ^ 2 +
          (∑ i, restrictedElementVec n l i * (v i).im) ^ 2) = 0 := by
      linarith [show wAbs * ((∑ i, restrictedAbsorberDiffVec ch n i * (v i).re) ^ 2 +
        (∑ i, restrictedAbsorberDiffVec ch n i * (v i).im) ^ 2) = 0 by rw [habs_zero, mul_zero]]
    have hj_zero : wLink j * ((∑ i, restrictedElementVec n j i * (v i).re) ^ 2 +
        (∑ i, restrictedElementVec n j i * (v i).im) ^ 2) = 0 :=
      le_antisymm (by have := Finset.single_le_sum hnonneg_links (Finset.mem_univ j); linarith)
        (hnonneg_links j (Finset.mem_univ j))
    exact (mul_eq_zero.mp hj_zero).resolve_left (hwLink j).ne'
  have hv_tail : ∀ m : ℕ, (hm : m < n.val) → v ⟨n.val - m, by omega⟩ = 0 := by
    intro m
    induction m with
    | zero =>
      intro hnpos
      have hj := hlink_zero ⟨n.val, by omega⟩
      have hre : ∑ i, restrictedElementVec n ⟨n.val, by omega⟩ i * (v i).re = 0 := by nlinarith
      have him : ∑ i, restrictedElementVec n ⟨n.val, by omega⟩ i * (v i).im = 0 := by nlinarith
      have heval : ∀ i : Fin (n.val + 1),
          restrictedElementVec n ⟨n.val, by omega⟩ i = if i = ⟨n.val, by omega⟩ then 1 else 0 := by
        intro i
        rw [restrictedElementVec_eq_of_pos n (by omega) le_rfl i]
        have hne1 : i.val ≠ n.val + 1 := by omega
        simp [hne1, Fin.ext_iff]
      simp only [heval, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hre him
      exact Complex.ext hre him
    | succ m ih =>
      intro hm1
      have hprev := ih (by omega)
      set j : ℕ := n.val - (m + 1)
      have hj1 : 1 ≤ j := by omega
      have hjn : j ≤ n.val := by omega
      have hj := hlink_zero ⟨j, by omega⟩
      have hre : ∑ i, restrictedElementVec n ⟨j, by omega⟩ i * (v i).re = 0 := by nlinarith
      have him : ∑ i, restrictedElementVec n ⟨j, by omega⟩ i * (v i).im = 0 := by nlinarith
      let idx1 : Fin (n.val + 1) := ⟨j, by omega⟩
      let idx2 : Fin (n.val + 1) := ⟨j + 1, by omega⟩
      have hidx2_eq : idx2 = ⟨n.val - m, by omega⟩ := Fin.ext (by dsimp [idx2, j]; omega)
      have heval : ∀ i : Fin (n.val + 1),
          restrictedElementVec n ⟨j, by omega⟩ i =
            (if i = idx1 then 1 else 0) - (if i = idx2 then 1 else 0) := by
        intro i
        rw [restrictedElementVec_eq_of_pos n hj1 hjn i]
        simp [idx1, idx2, Fin.ext_iff]
      simp only [heval, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hre him
      have hv2_re : (v idx2).re = 0 := by rw [hidx2_eq]; exact congrArg Complex.re hprev
      have hv2_im : (v idx2).im = 0 := by rw [hidx2_eq]; exact congrArg Complex.im hprev
      apply Complex.ext
      · change (v idx1).re = 0; linarith
      · change (v idx1).im = 0; linarith
  have hv_pos : ∀ k : Fin (n.val + 1), k ≠ 0 → v k = 0 := by
    intro k hk
    have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h ↦ hk (Fin.ext h))
    have h := hv_tail (n.val - k.val) (by omega)
    have hidx : (⟨n.val - (n.val - k.val), by omega⟩ : Fin (n.val + 1)) = k :=
      Fin.ext (Nat.sub_sub_self (by omega))
    rwa [hidx] at h
  have hv_zero : v 0 = 0 := by
    have habs_re : ∑ i, restrictedAbsorberDiffVec ch n i * (v i).re = 0 := by nlinarith
    have habs_im : ∑ i, restrictedAbsorberDiffVec ch n i * (v i).im = 0 := by nlinarith
    have hsum_re : ∑ i, restrictedAbsorberDiffVec ch n i * (v i).re = (v 0).re := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n.val + 1)))]
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (n.val + 1)),
          restrictedAbsorberDiffVec ch n i * (v i).re = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [hv_pos i (Finset.ne_of_mem_erase hi), Complex.zero_re, mul_zero]
      rw [hrest, add_zero, restrictedAbsorberDiffVec_zero, one_mul]
    have hsum_im : ∑ i, restrictedAbsorberDiffVec ch n i * (v i).im = (v 0).im := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n.val + 1)))]
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (n.val + 1)),
          restrictedAbsorberDiffVec ch n i * (v i).im = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [hv_pos i (Finset.ne_of_mem_erase hi), Complex.zero_im, mul_zero]
      rw [hrest, add_zero, restrictedAbsorberDiffVec_zero, one_mul]
    apply Complex.ext <;> simp <;> linarith
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · exact hv_zero
  · exact hv_pos i hi

/-- For every physically valid chain (`IsPhysical`), every target index `n : Fin d`, and every real
frequency `ω : ℝ`, the open-loop resonant dynamic stiffness matrix `D_R(iω)` is invertible. -/
theorem MassSpringDamperChain.det_openLoopResonant_imag_ne_zero {d : ℕ}
    (ch : MassSpringDamperChain d) (hphys : ch.IsPhysical) (n : Fin d) (ω : ℝ) :
    (ch.openLoopResonant n (I * ω)).det ≠ 0 := by
  have hd : d ≠ 0 := by rintro rfl; exact Fin.elim0 n
  have : NeZero d := ⟨hd⟩
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rcases hphys with ⟨_, hkAbs, hcAbs, _, hkk, hcc⟩
  have hquad : star v ⬝ᵥ ((ch.openLoopResonant n (I * ω)) *ᵥ v) = 0 := by
    rw [hv_ker, dotProduct_zero]
  have hdecomp : star v ⬝ᵥ ((ch.openLoopResonant n (I * ω)) *ᵥ v) =
      -((ω : ℂ) ^ 2) * (star v ⬝ᵥ ((ch.resonantMassMatrix n).map Complex.ofReal *ᵥ v)) +
      (I * (ω : ℂ)) * (star v ⬝ᵥ ((ch.resonantDampingMatrix n).map Complex.ofReal *ᵥ v)) +
      (star v ⬝ᵥ ((ch.resonantStiffnessMatrix n).map Complex.ofReal *ᵥ v)) := by
    have hmat : ch.openLoopResonant n (I * ω) =
        (-((ω : ℂ) ^ 2)) • (ch.resonantMassMatrix n).map Complex.ofReal +
        (I * (ω : ℂ)) • (ch.resonantDampingMatrix n).map Complex.ofReal +
        (ch.resonantStiffnessMatrix n).map Complex.ofReal := by
      ext i j
      have hI2 : (I * (ω : ℂ)) ^ 2 = -((ω : ℂ) ^ 2) := by
        calc (I * (ω : ℂ)) ^ 2 = I ^ 2 * (ω : ℂ) ^ 2 := by ring
          _ = -1 * (ω : ℂ) ^ 2 := by rw [Complex.I_sq]
          _ = -((ω : ℂ) ^ 2) := by ring
      simp [openLoopResonant_apply, hI2]
    rw [hmat, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have him_M : (star v ⬝ᵥ ((ch.resonantMassMatrix n).map Complex.ofReal *ᵥ v)).im = 0 := by
    refine hermitian_transpose_quadratic_im_eq_zero ?_ v
    ext i j
    simp only [transpose_apply, resonantMassMatrix_apply, massMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : resonantIndex n i ≠ resonantIndex n j := fun h ↦
        hij (Fin.ext (by simpa [resonantIndex_def] using congrArg Fin.val h))
      simp [hne, Ne.symm hne]
  have him_C : (star v ⬝ᵥ ((ch.resonantDampingMatrix n).map Complex.ofReal *ᵥ v)).im = 0 := by
    refine hermitian_transpose_quadratic_im_eq_zero ?_ v
    ext i j
    simpa [transpose_apply, resonantDampingMatrix_apply] using
      congrFun (congrFun ch.dampingMatrix_transpose (resonantIndex n i)) (resonantIndex n j)
  have him_K : (star v ⬝ᵥ ((ch.resonantStiffnessMatrix n).map Complex.ofReal *ᵥ v)).im = 0 := by
    refine hermitian_transpose_quadratic_im_eq_zero ?_ v
    ext i j
    simpa [transpose_apply, resonantStiffnessMatrix_apply] using
      congrFun (congrFun ch.stiffnessMatrix_transpose (resonantIndex n i)) (resonantIndex n j)
  rw [hdecomp] at hquad
  rcases eq_or_ne ω 0 with rfl | hω
  · have hre := congrArg Complex.re hquad
    simp only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_mul,
      mul_zero, zero_add, Complex.zero_re] at hre
    exact hv_ne (resonantCoupling_kernel_trivial ch n hkAbs hkk hre)
  · have him := congrArg Complex.im hquad
    have hI2im : (-((ω : ℂ) ^ 2)).im = 0 := by
      simp [sq, Complex.mul_im]
    have hIwre : (I * (ω : ℂ)).re = 0 := by simp
    have hIwim : (I * (ω : ℂ)).im = ω := by simp
    simp only [Complex.add_im, Complex.mul_im, hI2im, hIwre, hIwim, him_M, him_C, him_K,
      zero_mul, mul_zero, zero_add, add_zero, Complex.zero_im] at him
    have hC_re : (star v ⬝ᵥ ((ch.resonantDampingMatrix n).map Complex.ofReal *ᵥ v)).re = 0 :=
      (mul_eq_zero.mp him).resolve_left hω
    exact hv_ne (resonantCoupling_kernel_trivial ch n hcAbs hcc hC_re)

/-! ### 2. Section 4 Experimental Validation Setup (`d = 3`, Table 1) -/

/-- The 3-cart experimental delayed-resonator testbed of Section 4
and Table 1, with absorber `m_a` mounted on cart `m_1`
(`absorberPos = 0`, corresponding to `p = 1` in 1-based indexing). -/
noncomputable def experimentalCartChain : MassSpringDamperChain 3 where
  mAbs := 0.520
  kAbs := 407
  cAbs := 1.80
  mass := ![1.175, 0.509, 0.705]
  stiffness := ![1001, 749, 711, 950]
  damping := ![4.35, 0.85, 1.85, 4.95]
  absorberPos := 0

/-- Physical strict positivity of all masses, stiffnesses, and dampings of
`experimentalCartChain`. -/
theorem experimentalCartChain_isPhysical : experimentalCartChain.IsPhysical := by
  refine ⟨by norm_num [experimentalCartChain], by norm_num [experimentalCartChain],
    by norm_num [experimentalCartChain], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [experimentalCartChain]
  · intro j; fin_cases j <;> norm_num [experimentalCartChain]
  · intro j; fin_cases j <;> norm_num [experimentalCartChain]

/-- Exact `4 × 4` mass matrix `M = diag(m_a, m_1, m_2, m_3)` of Section 4. -/
theorem experimentalCartChain_massMatrix :
    experimentalCartChain.massMatrix =
      Matrix.of
        ![![0.520, 0, 0, 0],
          ![0, 1.175, 0, 0],
          ![0, 0, 0.509, 0],
          ![0, 0, 0, 0.705]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [MassSpringDamperChain.massMatrix_apply,
    experimentalCartChain]

/-- Exact `4 × 4` damping matrix `C` of Section 4. -/
theorem experimentalCartChain_dampingMatrix :
    experimentalCartChain.dampingMatrix =
      Matrix.of
        ![![1.80, -1.80, 0, 0],
          ![-1.80, 4.35 + 0.85 + 1.80, -0.85, 0],
          ![0, -0.85, 0.85 + 1.85, -1.85],
          ![0, 0, -1.85, 1.85 + 4.95]] := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [MassSpringDamperChain.dampingMatrix_def, chainCouplingMatrix_zero_zero,
        experimentalCartChain]
    | succ j =>
      simp only [MassSpringDamperChain.dampingMatrix_def, chainCouplingMatrix_zero_succ,
        experimentalCartChain]
      fin_cases j <;> simp
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      simp only [MassSpringDamperChain.dampingMatrix_def, chainCouplingMatrix_succ_zero,
        experimentalCartChain]
      fin_cases i <;> simp
    | succ j =>
      simp only [MassSpringDamperChain.dampingMatrix_def, chainCouplingMatrix_succ_succ,
        experimentalCartChain]
      fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff]

/-- Exact `4 × 4` stiffness matrix `K` of Section 4. -/
theorem experimentalCartChain_stiffnessMatrix :
    experimentalCartChain.stiffnessMatrix =
      Matrix.of
        ![![407, -407, 0, 0],
          ![-407, 1001 + 749 + 407, -749, 0],
          ![0, -749, 749 + 711, -711],
          ![0, 0, -711, 711 + 950]] := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [MassSpringDamperChain.stiffnessMatrix_def, chainCouplingMatrix_zero_zero,
        experimentalCartChain]
    | succ j =>
      simp only [MassSpringDamperChain.stiffnessMatrix_def, chainCouplingMatrix_zero_succ,
        experimentalCartChain]
      fin_cases j <;> simp
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      simp only [MassSpringDamperChain.stiffnessMatrix_def, chainCouplingMatrix_succ_zero,
        experimentalCartChain]
      fin_cases i <;> simp
    | succ j =>
      simp only [MassSpringDamperChain.stiffnessMatrix_def, chainCouplingMatrix_succ_succ,
        experimentalCartChain]
      fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff]

/-- Exact excitation vector `B_f = [0, 0, 0, 1]ᵀ` and control vector `B_u = [1, -1, 0, 0]ᵀ` of
Section 4. -/
theorem experimentalCartChain_input_vecs :
    excitationVec 3 = ![0, 0, 0, 1] ∧
      experimentalCartChain.controlVec = ![1, -1, 0, 0] := by
  constructor
  · ext i; fin_cases i <;> simp [excitationVec_apply]
  · ext i; fin_cases i <;> simp [MassSpringDamperChain.controlVec_apply, experimentalCartChain]

/-- Exact target output vectors `E_1, E_2, E_3` of Section 4 (`y_n(t) = E_iᵀ x(t)`). -/
theorem experimentalCartChain_output_vecs :
    massVec (0 : Fin 3) = ![0, 1, 0, 0] ∧
      massVec (1 : Fin 3) = ![0, 0, 1, 0] ∧
      massVec (2 : Fin 3) = ![0, 0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> · ext i; fin_cases i <;> simp [massVec_apply]

/-- Open-loop resonant invertibility at all three targets `n = 0, 1, 2` and all frequencies
`ω : ℝ` for `experimentalCartChain`. -/
theorem experimentalCartChain_det_openLoopResonant_imag_ne_zero (n : Fin 3) (ω : ℝ) :
    (experimentalCartChain.openLoopResonant n (I * ω)).det ≠ 0 :=
  experimentalCartChain.det_openLoopResonant_imag_ne_zero experimentalCartChain_isPhysical n ω

/-- Non-vanishing of the resonant compliance `c_R(iω)` for collocated suppression (`n = 0`,
stopping `m_1`) at every frequency `ω : ℝ`. -/
theorem experimentalCartChain_resonantCompliance_ne_zero_zero (ω : ℝ) :
    experimentalCartChain.resonantCompliance 0 (I * ω) ≠ 0 := by
  have hD := experimentalCartChain_det_openLoopResonant_imag_ne_zero 0 ω
  have hdet0 : experimentalCartChain.openLoopResonant 0 (I * ω) 0 0 ≠ 0 := by
    simpa [Matrix.det_fin_one] using hD
  have hinv : (experimentalCartChain.openLoopResonant 0 (I * ω))⁻¹ =
      Matrix.of (fun _ _ : Fin 1 ↦
        (experimentalCartChain.openLoopResonant 0 (I * ω) 0 0)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp only [Matrix.of_apply, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ hdet0
    · intro b _ hb; fin_cases b; exact absurd rfl hb
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [MassSpringDamperChain.resonantCompliance_def, hinv]
  simpa [dotProduct, mulVec, resonantAbsorberVec_apply,
    MassSpringDamperChain.resonantControlVec_apply,
    experimentalCartChain, resonantIndex_def] using inv_ne_zero hdet0

/-- Non-vanishing of the resonant compliance `c_R(iω)` for non-collocated suppression (`n = 1`,
stopping `m_2`) at every nonzero frequency `ω ≠ 0`. -/
theorem experimentalCartChain_resonantCompliance_ne_zero_one {ω : ℝ} (hω : ω ≠ 0) :
    experimentalCartChain.resonantCompliance 1 (I * ω) ≠ 0 := by
  let A := experimentalCartChain.openLoopResonant 1 (I * ω)
  have hD : A.det ≠ 0 := experimentalCartChain_det_openLoopResonant_imag_ne_zero 1 ω
  intro hc
  have hmul : A.det * experimentalCartChain.resonantCompliance 1 (I * ω) = 0 := by
    rw [hc, mul_zero]
  rw [MassSpringDamperChain.resonantCompliance_def, Matrix.inv_def, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Ring.inverse_eq_inv', mul_inv_cancel_left₀ hD] at hmul
  have hexpand : dotProduct (Complex.ofReal ∘ resonantAbsorberVec (1 : Fin 3))
      (A.adjugate *ᵥ (Complex.ofReal ∘ experimentalCartChain.resonantControlVec 1)) =
      A 1 1 + A 0 1 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      resonantAbsorberVec_apply, MassSpringDamperChain.resonantControlVec_apply,
      experimentalCartChain, resonantIndex_def]
  rw [hexpand] at hmul
  have him := congrArg Complex.im hmul
  have hA11 : (A 1 1).im = (4.35 + 0.85 + 1.80) * ω := by
    simp [A, MassSpringDamperChain.openLoopResonant_apply,
      MassSpringDamperChain.resonantMassMatrix_apply,
      MassSpringDamperChain.resonantDampingMatrix_apply,
      MassSpringDamperChain.resonantStiffnessMatrix_apply,
      experimentalCartChain_dampingMatrix,
      experimentalCartChain_stiffnessMatrix, resonantIndex_def, sq, Complex.mul_im]
    norm_num; ring
  have hA01 : (A 0 1).im = -1.80 * ω := by
    simp [A, MassSpringDamperChain.openLoopResonant_apply,
      MassSpringDamperChain.resonantMassMatrix_apply,
      MassSpringDamperChain.resonantDampingMatrix_apply,
      MassSpringDamperChain.resonantStiffnessMatrix_apply,
      experimentalCartChain_dampingMatrix,
      experimentalCartChain_stiffnessMatrix, resonantIndex_def, sq, Complex.mul_im]
    norm_num; ring
  rw [Complex.add_im, hA11, hA01, Complex.zero_im] at him
  have hfac : (4.35 + 0.85 + 1.80 + -1.80) * ω = 0 := by linarith
  exact hω ((mul_eq_zero.mp hfac).resolve_left (by norm_num))

/-- Non-vanishing of the resonant compliance `c_R(iω)` for non-collocated suppression (`n = 2`,
stopping `m_3`) at both Section 4.2 (`4.20 Hz`) and Section 4.3 (`8.30 Hz`) frequencies. -/
theorem experimentalCartChain_resonantCompliance_ne_zero_two {ω : ℝ}
    (hω : ω = 2 * Real.pi * (420 / 100) ∨ ω = 2 * Real.pi * (830 / 100)) :
    experimentalCartChain.resonantCompliance 2 (I * ω) ≠ 0 := by
  let A := experimentalCartChain.openLoopResonant 2 (I * ω)
  have hD : A.det ≠ 0 := experimentalCartChain_det_openLoopResonant_imag_ne_zero 2 ω
  intro hc
  have hmul : A.det * experimentalCartChain.resonantCompliance 2 (I * ω) = 0 := by
    rw [hc, mul_zero]
  rw [MassSpringDamperChain.resonantCompliance_def, Matrix.inv_def, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Ring.inverse_eq_inv', mul_inv_cancel_left₀ hD] at hmul
  have hA02 : A 0 2 = 0 := by
    simp [A, MassSpringDamperChain.openLoopResonant_apply,
      MassSpringDamperChain.resonantMassMatrix_apply,
      MassSpringDamperChain.resonantDampingMatrix_apply,
      MassSpringDamperChain.resonantStiffnessMatrix_apply,
      experimentalCartChain_dampingMatrix, experimentalCartChain_stiffnessMatrix,
      resonantIndex_def]
  have hexpand : dotProduct (Complex.ofReal ∘ resonantAbsorberVec (2 : Fin 3))
      (A.adjugate *ᵥ (Complex.ofReal ∘ experimentalCartChain.resonantControlVec 2)) =
      (A 1 1 + A 0 1) * A 2 2 - A 1 2 * A 2 1 := by
    simp [dotProduct, mulVec, Fin.sum_univ_three, Matrix.adjugate_fin_three,
      resonantAbsorberVec_apply, MassSpringDamperChain.resonantControlVec_apply,
      experimentalCartChain, resonantIndex_def, hA02]
    ring
  rw [hexpand] at hmul
  have him := congrArg Complex.im hmul
  have h11_01 : A 1 1 + A 0 1 =
      ((-1.175 * ω ^ 2 + (1001 + 749) : ℝ) : ℂ) + ((4.35 + 0.85 : ℝ) : ℂ) * ω * I := by
    apply Complex.ext <;>
      · simp only [A, MassSpringDamperChain.openLoopResonant_apply,
          MassSpringDamperChain.resonantMassMatrix_apply,
          MassSpringDamperChain.resonantDampingMatrix_apply,
          MassSpringDamperChain.resonantStiffnessMatrix_apply,
          experimentalCartChain_dampingMatrix, experimentalCartChain_stiffnessMatrix,
          resonantIndex_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
        simp [experimentalCartChain]
        norm_num; ring
  have h22 : A 2 2 =
      ((-0.509 * ω ^ 2 + (749 + 711) : ℝ) : ℂ) + ((0.85 + 1.85 : ℝ) : ℂ) * ω * I := by
    apply Complex.ext <;>
      · simp only [A, MassSpringDamperChain.openLoopResonant_apply,
          MassSpringDamperChain.resonantMassMatrix_apply,
          MassSpringDamperChain.resonantDampingMatrix_apply,
          MassSpringDamperChain.resonantStiffnessMatrix_apply,
          experimentalCartChain_dampingMatrix, experimentalCartChain_stiffnessMatrix,
          resonantIndex_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
        simp [experimentalCartChain]
        norm_num; ring
  have h12 : A 1 2 = ((-749 : ℝ) : ℂ) + ((-0.85 : ℝ) : ℂ) * ω * I := by
    apply Complex.ext
    · simp only [A, MassSpringDamperChain.openLoopResonant_apply,
        MassSpringDamperChain.resonantMassMatrix_apply,
        MassSpringDamperChain.resonantDampingMatrix_apply,
        MassSpringDamperChain.resonantStiffnessMatrix_apply,
        experimentalCartChain_dampingMatrix, experimentalCartChain_stiffnessMatrix,
        resonantIndex_def, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
      norm_num
    · simp only [A, MassSpringDamperChain.openLoopResonant_apply,
        MassSpringDamperChain.resonantMassMatrix_apply,
        MassSpringDamperChain.resonantDampingMatrix_apply,
        MassSpringDamperChain.resonantStiffnessMatrix_apply,
        experimentalCartChain_dampingMatrix, experimentalCartChain_stiffnessMatrix,
        resonantIndex_def, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
      norm_num; ring
  have h21 : A 2 1 = ((-749 : ℝ) : ℂ) + ((-0.85 : ℝ) : ℂ) * ω * I := by
    apply Complex.ext
    · simp only [A, MassSpringDamperChain.openLoopResonant_apply,
        MassSpringDamperChain.resonantMassMatrix_apply,
        MassSpringDamperChain.resonantDampingMatrix_apply,
        MassSpringDamperChain.resonantStiffnessMatrix_apply,
        experimentalCartChain_dampingMatrix, experimentalCartChain_stiffnessMatrix,
        resonantIndex_def, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
      norm_num
    · simp only [A, MassSpringDamperChain.openLoopResonant_apply,
        MassSpringDamperChain.resonantMassMatrix_apply,
        MassSpringDamperChain.resonantDampingMatrix_apply,
        MassSpringDamperChain.resonantStiffnessMatrix_apply,
        experimentalCartChain_dampingMatrix, experimentalCartChain_stiffnessMatrix,
        resonantIndex_def, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
      norm_num; ring
  rw [h11_01, h22, h12, h21] at him
  simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero,
    zero_mul, sub_zero, mul_one, Complex.zero_im] at him
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 4 := Real.pi_lt_four
  rcases hω with rfl | rfl <;> nlinarith [sq_nonneg Real.pi]

/-- For the experimental 3-cart setup (`d = 3`, `p = 1`) at both the low-frequency (`4.20 Hz`,
Section 4.2) and high-frequency (`8.30 Hz`, Section 4.3) operating frequencies and at every
target cart `n : Fin 3` (`m_1, m_2, m_3`) and integer branch `k : ℤ`, selecting `(g, τ)` on the
negative-gain tuning branch (`\eqref{eq:control_design:g_2_tau_2}`) assigns conjugate resonant
substructure poles at `±iω` and annihilates the disturbance-to-target transfer function
`P(iω; g, τ) = 0` on the invertible overall locus `det(R(iω; g, τ)) ≠ 0`. -/
theorem experimentalCartChain_negativeGainBranch_poles (n : Fin 3) {ω : ℝ}
    (hω : ω = 2 * Real.pi * (420 / 100) ∨ ω = 2 * Real.pi * (830 / 100)) (k : ℤ) :
    let gt := experimentalCartChain.negativeGainBranch n ω k
    ((experimentalCartChain.resonantCharMatrix n (I * ω) gt.1 gt.2).det = 0 ∧
      (experimentalCartChain.resonantCharMatrix n (-I * ω) gt.1 gt.2).det = 0) ∧
    ((experimentalCartChain.charMatrix (I * ω) gt.1 gt.2).det ≠ 0 →
      experimentalCartChain.targetTransferFun n (I * ω) gt.1 gt.2 = 0) := by
  dsimp only
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hω_ne : ω ≠ 0 := by
    rcases hω with rfl | rfl <;> positivity
  have hD := experimentalCartChain_det_openLoopResonant_imag_ne_zero n ω
  have hc : experimentalCartChain.resonantCompliance n (I * ω) ≠ 0 := by
    fin_cases n
    · exact experimentalCartChain_resonantCompliance_ne_zero_zero ω
    · exact experimentalCartChain_resonantCompliance_ne_zero_one hω_ne
    · exact experimentalCartChain_resonantCompliance_ne_zero_two hω
  have hAR := experimentalCartChain.negativeGainBranch_det_eq_zero n hω_ne hD hc k
  have hAR_neg := experimentalCartChain.det_resonantCharMatrix_neg_imag_eq_zero n ω _ _ hAR
  have hp : experimentalCartChain.absorberPos ≤ n := by
    fin_cases n <;> simp [experimentalCartChain]
  exact ⟨⟨hAR, hAR_neg⟩, fun hdetR ↦
    experimentalCartChain.targetTransferFun_eq_zero_of_det_resonantCharMatrix_eq_zero
      hp hdetR hAR⟩

end Papers.arxiv_2504_01812
