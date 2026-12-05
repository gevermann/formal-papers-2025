module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying-ying Sun, Da-jun Zhang, Frank Nijhoff,
   "Elliptic solutions of the lattice CKP equation and its elliptic direct linearisation
   scheme", arXiv:2511.18300 (v1), https://arxiv.org/abs/2511.18300v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18300.DirectLinearisation
public import Papers.arxiv_2511_18300.EllipticSolitonLax
public import Papers.arxiv_2511_18300.EllipticSolitonWitness

/-!
# Errata Counterexamples for Printed Equations in Section 3

This module constructs concrete counterexamples on `PeriodPair.lemniscatic` under all standing
hypotheses of `DirectLinearisation` falsifying the literal printed discrepancies in:

* `\eqref{eq:S-dyna-pqr-1}` (`Ell-CKP.tex`, line 731): printed with
  `+ (1 / h) * (...) = 1` instead of `-` (or reversed numerator).
* `\eqref{eq:S-dyna-pqr-2}` (`Ell-CKP.tex`, lines 735–737):
  printed with `+` before the second term instead of `-`.
* `\eqref{eq:uvssyst}` (`Ell-CKP.tex`, lines 790–796): printed with
  `+` between the two $s_{\alpha,\beta}$ terms on the left-hand side instead of `-`.
* Lax triplet (`Ell-CKP.tex`, line 839): printed with
  `\widetilde{v_\varepsilon}` instead of `\widetilde{v_\delta}` in the third-term denominator.

See `README.md#formalization-notes` for details and the corresponding repaired theorems
`sShift_three_param_eps_nu`, `coupledUVSSystem_first_dir`, and `laxTriplet_first_eq`
(plus their unconditional $N$-soliton instantiations in `EllipticSolitonCoupled` and
`EllipticSolitonLax`).
-/

public section

noncomputable section

open Complex PeriodPair

namespace Papers.arxiv_2511_18300

private lemma lemniscatic_rat_notMem (q : ℚ) (hq : q.den ≠ 1) :
    (q : ℂ) ∉ PeriodPair.lemniscatic.lattice := by
  have h := (PeriodPair.lemniscatic.mul_ω₁_add_mul_ω₂_mem_lattice (α := q) (β := 0)).not.mpr
    (by simp [hq])
  simpa [PeriodPair.lemniscatic_ω₁] using h

private lemma lemniscatic_rat_hKernel_ne_zero (qx qa qb : ℚ)
    (hx : qx.den ≠ 1) (ha : qa.den ≠ 1) (hb : qb.den ≠ 1)
    (hxa : (qx + qa).den ≠ 1) (hxb : (qx + qb).den ≠ 1)
    (hab : (qa + qb).den ≠ 1) (hxab : (qx + qa + qb).den ≠ 1) :
    hKernel PeriodPair.lemniscatic (qx : ℂ) (qa : ℂ) (qb : ℂ) ≠ 0 := by
  have hx' := lemniscatic_rat_notMem qx hx
  have ha' := lemniscatic_rat_notMem qa ha
  have hb' := lemniscatic_rat_notMem qb hb
  have hxa' : (qx : ℂ) + qa ∉ PeriodPair.lemniscatic.lattice := by
    convert lemniscatic_rat_notMem (qx + qa) hxa using 1; push_cast; rfl
  have hxb' : (qx : ℂ) + qb ∉ PeriodPair.lemniscatic.lattice := by
    convert lemniscatic_rat_notMem (qx + qb) hxb using 1; push_cast; rfl
  have hab' : (qa : ℂ) + qb ∉ PeriodPair.lemniscatic.lattice := by
    convert lemniscatic_rat_notMem (qa + qb) hab using 1; push_cast; rfl
  have hxab' : (qx : ℂ) + qa + qb ∉ PeriodPair.lemniscatic.lattice := by
    convert lemniscatic_rat_notMem (qx + qa + qb) hxab using 1; push_cast; rfl
  rw [hKernel_eq_lamePhi_div PeriodPair.lemniscatic hx' ha' hxa' hb' hxab']
  exact div_ne_zero
    (mul_ne_zero (lamePhi_ne_zero _ hx' hb' hxb') (lamePhi_ne_zero _ ha' hb' hab'))
    (lamePhi_ne_zero _ hxa' hb' hxab')

/-- Counterexample on `PeriodPair.lemniscatic` showing that the literal printed sign in
`\eqref{eq:S-dyna-pqr-1}` (`line 731`) is false under the standing hypotheses of
`sShift_three_param_eps_nu`. -/
theorem erratum_sShift_pqr_1_counterexample :
    ∃ (ξ δ ε ν s_en s_en_shift s_ed_shift s_dn_shift s_ndn tau tau_shift : ℂ),
      hKernel PeriodPair.lemniscatic ξ (-δ) (-δ) ≠ 0 ∧
      hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ δ ≠ 0 ∧
      hKernel PeriodPair.lemniscatic ξ ε ν ≠ 0 ∧
      hKernel PeriodPair.lemniscatic (ξ - 2 * δ) ε ν ≠ 0 ∧
      tau ≠ 0 ∧ tau_shift ≠ 0 ∧
      (1 - hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ ν * s_dn_shift) /
        (1 - hKernel PeriodPair.lemniscatic ξ (-δ) ν * s_ndn) = tau / tau_shift ∧
      (hKernel PeriodPair.lemniscatic ξ ε (-δ) *
          hKernel PeriodPair.lemniscatic ξ (-δ) ν * s_en -
        hKernel PeriodPair.lemniscatic (ξ - 2 * δ) ε δ *
          hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ ν * s_en_shift) /
          hKernel PeriodPair.lemniscatic ξ (-δ) (-δ) +
        (1 - hKernel PeriodPair.lemniscatic (ξ - 2 * δ) ε δ * s_ed_shift) *
          (1 - hKernel PeriodPair.lemniscatic ξ (-δ) ν * s_ndn) = 1 ∧
      (1 - hKernel PeriodPair.lemniscatic (ξ - 2 * δ) ε δ * s_ed_shift) *
          (1 - hKernel PeriodPair.lemniscatic ξ (-δ) ν * s_ndn) +
        (1 / hKernel PeriodPair.lemniscatic ξ (-δ) (-δ)) *
          (hKernel PeriodPair.lemniscatic (ξ - 2 * δ) ε δ *
              hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ ν * s_en_shift -
            hKernel PeriodPair.lemniscatic ξ ε (-δ) *
              hKernel PeriodPair.lemniscatic ξ (-δ) ν * s_en) ≠ 1 := by
  let ξ0 : ℂ := ((1 / 16 : ℚ) : ℂ)
  let δ0 : ℂ := ((1 / 8 : ℚ) : ℂ)
  let ε0 : ℂ := ((1 / 4 : ℚ) : ℂ)
  let ν0 : ℂ := ((3 / 8 : ℚ) : ℂ)
  have h1 : hKernel PeriodPair.lemniscatic ξ0 (-δ0) (-δ0) ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (1 / 16) (-1 / 8) (-1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2 <;> norm_num [ξ0, δ0]
  have h2 : hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) δ0 δ0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (-3 / 16) (1 / 8) (1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [ξ0, δ0]
  have h3 : hKernel PeriodPair.lemniscatic ξ0 ε0 ν0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (1 / 16) (1 / 4) (3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2
  have h4 : hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) ε0 ν0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (-3 / 16) (1 / 4) (3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [ξ0, δ0]
  have h5 : hKernel PeriodPair.lemniscatic ξ0 ε0 (-δ0) ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (1 / 16) (1 / 4) (-1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [δ0]
  have h6 : hKernel PeriodPair.lemniscatic ξ0 (-δ0) ν0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (1 / 16) (-1 / 8) (3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [δ0]
  have h7 : hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) ε0 δ0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (-3 / 16) (1 / 4) (1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [ξ0, δ0]
  set k1 := hKernel PeriodPair.lemniscatic ξ0 (-δ0) (-δ0)
  set k5 := hKernel PeriodPair.lemniscatic ξ0 ε0 (-δ0)
  set k6 := hKernel PeriodPair.lemniscatic ξ0 (-δ0) ν0
  set k7 := hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) ε0 δ0
  let s_en0 := k1 / (k5 * k6)
  let s_ed0 := k7⁻¹
  refine ⟨ξ0, δ0, ε0, ν0, s_en0, 0, s_ed0, 0, 0, 1, 1,
    h1, h2, h3, h4, one_ne_zero, one_ne_zero, by simp, ?_, ?_⟩
  · change (k5 * k6 * (k1 / (k5 * k6)) - k7 * _ * 0) / k1 +
        (1 - k7 * k7⁻¹) * (1 - k6 * 0) = 1
    field_simp [h1, h5, h6, h7]
    ring
  · intro hEq
    change (1 - k7 * k7⁻¹) * (1 - k6 * 0) +
        (1 / k1) * (k7 * _ * 0 - k5 * k6 * (k1 / (k5 * k6))) = 1 at hEq
    have hneg : (-1 : ℂ) = 1 := by
      calc (-1 : ℂ) = (1 - k7 * k7⁻¹) * (1 - k6 * 0) +
            (1 / k1) * (k7 * _ * 0 - k5 * k6 * (k1 / (k5 * k6))) := by
              field_simp [h1, h5, h6, h7]; ring
        _ = 1 := hEq
    norm_num at hneg

/-- Counterexample on `PeriodPair.lemniscatic` showing that the literal printed sign in
`\eqref{eq:S-dyna-pqr-2}` (`line 735`, `+` instead of `-`) is false under the standing
hypotheses of `sShift_three_param_eps_nu`. -/
theorem erratum_sShift_pqr_2_counterexample :
    ∃ (ξ δ ε ν s_en s_en_shift s_ed_shift s_dn_shift s_ndn tau tau_shift : ℂ),
      hKernel PeriodPair.lemniscatic ξ (-δ) (-δ) ≠ 0 ∧
      hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ δ ≠ 0 ∧
      hKernel PeriodPair.lemniscatic ξ ε ν ≠ 0 ∧
      hKernel PeriodPair.lemniscatic (ξ - 2 * δ) ε ν ≠ 0 ∧
      tau ≠ 0 ∧ tau_shift ≠ 0 ∧
      (1 - hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ ν * s_dn_shift) /
        (1 - hKernel PeriodPair.lemniscatic ξ (-δ) ν * s_ndn) = tau / tau_shift ∧
      (hKernel PeriodPair.lemniscatic ξ ε (-δ) *
          hKernel PeriodPair.lemniscatic ξ (-δ) ν * s_en -
        hKernel PeriodPair.lemniscatic (ξ - 2 * δ) ε δ *
          hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ ν * s_en_shift) /
          hKernel PeriodPair.lemniscatic ξ (-δ) (-δ) +
        (1 - hKernel PeriodPair.lemniscatic (ξ - 2 * δ) ε δ * s_ed_shift) *
          (1 - hKernel PeriodPair.lemniscatic ξ (-δ) ν * s_ndn) = 1 ∧
      (1 - hKernel PeriodPair.lemniscatic (ξ - 2 * δ) ε δ * s_ed_shift) *
          (1 - hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ ν * s_dn_shift) *
          (tau_shift / tau) +
        (hKernel PeriodPair.lemniscatic (ξ - 2 * δ) ε δ *
            hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ ν) /
          (hKernel PeriodPair.lemniscatic (ξ - 2 * δ) ε ν *
            hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ δ) *
          (1 - hKernel PeriodPair.lemniscatic (ξ - 2 * δ) ε ν * s_en_shift) -
        (hKernel PeriodPair.lemniscatic ξ ε (-δ) * hKernel PeriodPair.lemniscatic ξ (-δ) ν) /
          (hKernel PeriodPair.lemniscatic ξ ε ν * hKernel PeriodPair.lemniscatic ξ (-δ) (-δ)) *
          (1 - hKernel PeriodPair.lemniscatic ξ ε ν * s_en) ≠ 0 := by
  let ξ0 : ℂ := ((1 / 16 : ℚ) : ℂ)
  let δ0 : ℂ := ((1 / 8 : ℚ) : ℂ)
  let ε0 : ℂ := ((1 / 4 : ℚ) : ℂ)
  let ν0 : ℂ := ((3 / 8 : ℚ) : ℂ)
  have h1 : hKernel PeriodPair.lemniscatic ξ0 (-δ0) (-δ0) ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (1 / 16) (-1 / 8) (-1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2 <;> norm_num [ξ0, δ0]
  have h2 : hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) δ0 δ0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (-3 / 16) (1 / 8) (1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [ξ0, δ0]
  have h3 : hKernel PeriodPair.lemniscatic ξ0 ε0 ν0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (1 / 16) (1 / 4) (3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2
  have h4 : hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) ε0 ν0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (-3 / 16) (1 / 4) (3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [ξ0, δ0]
  have h7 : hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) ε0 δ0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (-3 / 16) (1 / 4) (1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [ξ0, δ0]
  have h8 : hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) δ0 ν0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (-3 / 16) (1 / 8) (3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [ξ0, δ0]
  refine ⟨ξ0, δ0, ε0, ν0, 0, 0, 0, 0, 0, 1, 1,
    h1, h2, h3, h4, one_ne_zero, one_ne_zero, by simp, by simp, ?_⟩
  have hid := hKernel_three_param_id PeriodPair.lemniscatic (ξ := ξ0) (δ := δ0)
    (ε := ε0) (ν := ν0)
    (by simpa [ξ0] using lemniscatic_rat_notMem (1 / 16) (by norm_num))
    (by convert lemniscatic_rat_notMem (-1 / 16) (by norm_num) using 1; simp [ξ0, δ0]; norm_num)
    (by convert lemniscatic_rat_notMem (-3 / 16) (by norm_num) using 1; simp [ξ0, δ0]; norm_num)
    (by simpa [δ0] using lemniscatic_rat_notMem (1 / 8) (by norm_num))
    (by convert lemniscatic_rat_notMem (1 / 4) (by norm_num) using 1; simp [δ0]; norm_num)
    (by simpa [ε0] using lemniscatic_rat_notMem (1 / 4) (by norm_num))
    (by simpa [ν0] using lemniscatic_rat_notMem (3 / 8) (by norm_num))
    (by convert lemniscatic_rat_notMem (5 / 8) (by norm_num) using 1; simp [ε0, ν0]; norm_num)
    (by convert lemniscatic_rat_notMem (5 / 16) (by norm_num) using 1; simp [ξ0, ε0]; norm_num)
    (by convert lemniscatic_rat_notMem (7 / 16) (by norm_num) using 1; simp [ξ0, ν0]; norm_num)
    (by convert lemniscatic_rat_notMem (3 / 16) (by norm_num) using 1; simp [ξ0, δ0, ε0]; norm_num)
    (by convert lemniscatic_rat_notMem (1 / 16) (by norm_num) using 1; simp [ξ0, δ0, ε0]; norm_num)
    (by convert lemniscatic_rat_notMem (5 / 16) (by norm_num) using 1; simp [ξ0, δ0, ν0]; norm_num)
    (by convert lemniscatic_rat_notMem (3 / 16) (by norm_num) using 1; simp [ξ0, δ0, ν0]; norm_num)
    (by convert lemniscatic_rat_notMem (11 / 16) (by norm_num) using 1
        simp [ξ0, ε0, ν0]; norm_num)
    (by convert lemniscatic_rat_notMem (7 / 16) (by norm_num) using 1
        simp [ξ0, δ0, ε0, ν0]; norm_num)
    (by convert lemniscatic_rat_notMem (3 / 8) (by norm_num) using 1; simp [ε0, δ0]; norm_num)
    (by convert lemniscatic_rat_notMem (1 / 8) (by norm_num) using 1; simp [ε0, δ0]; norm_num)
    (by convert lemniscatic_rat_notMem (1 / 2) (by norm_num) using 1; simp [ν0, δ0]; norm_num)
    (by convert lemniscatic_rat_notMem (1 / 4) (by norm_num) using 1; simp [ν0, δ0]; norm_num)
  simp only [mul_zero, sub_zero, mul_one, div_one]
  intro hEq
  rw [mul_comm (hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) δ0 δ0),
    mul_comm (hKernel PeriodPair.lemniscatic ξ0 (-δ0) (-δ0))] at hid
  have hdiv : (hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) ε0 δ0 *
        hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) δ0 ν0) /
      (hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) ε0 ν0 *
        hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) δ0 δ0) = 0 := by
    linear_combination (hEq - hid) / 2
  exact div_ne_zero (mul_ne_zero h7 h8) (mul_ne_zero h4 h2) hdiv

/-- Counterexample on `PeriodPair.lemniscatic` showing that the literal printed sign in
`\eqref{eq:uvssyst-t}` (`line 790`, `+` instead of `-`) is false under the standing hypotheses
of `coupledUVSSystem_first_dir`. -/
theorem erratum_coupledUVSSystem_counterexample :
    ∃ (ξ δ α β u u_shift v_a v_a_shift v_b v_b_shift v_d_shift v_nd
        s_ab s_ab_shift s_ad_shift s_ndb : ℂ),
      hKernel PeriodPair.lemniscatic ξ (-δ) (-δ) ≠ 0 ∧
      hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ δ ≠ 0 ∧
      hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ α ≠ 0 ∧
      hKernel PeriodPair.lemniscatic ξ (-δ) β ≠ 0 ∧
      v_nd ≠ 0 ∧ v_d_shift ≠ 0 ∧
      hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ δ + u - u_shift =
        hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ δ * v_d_shift * v_nd ∧
      v_a_shift - (hKernel PeriodPair.lemniscatic ξ (-δ) α /
          hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ α) * v_a =
        hKernel PeriodPair.lemniscatic ξ (-δ) (-δ) *
          (s_ad_shift - 1 / hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ α) * v_nd ∧
      v_b - (hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ β /
          hKernel PeriodPair.lemniscatic ξ (-δ) β) * v_b_shift =
        hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ δ *
          (s_ndb - 1 / hKernel PeriodPair.lemniscatic ξ (-δ) β) * v_d_shift ∧
      (hKernel PeriodPair.lemniscatic ξ α (-δ) *
          hKernel PeriodPair.lemniscatic ξ (-δ) β * s_ab -
        hKernel PeriodPair.lemniscatic (ξ - 2 * δ) α δ *
          hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ β * s_ab_shift) /
          hKernel PeriodPair.lemniscatic ξ (-δ) (-δ) +
        (1 - hKernel PeriodPair.lemniscatic (ξ - 2 * δ) α δ * s_ad_shift) *
          (1 - hKernel PeriodPair.lemniscatic ξ (-δ) β * s_ndb) = 1 ∧
      hKernel PeriodPair.lemniscatic ξ α (-δ) * hKernel PeriodPair.lemniscatic ξ (-δ) β * s_ab +
          hKernel PeriodPair.lemniscatic (ξ - 2 * δ) α δ *
            hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ β * s_ab_shift -
        ((hKernel PeriodPair.lemniscatic ξ α (-δ) * v_a -
            hKernel PeriodPair.lemniscatic (ξ - 2 * δ) α δ * v_a_shift) *
          (hKernel PeriodPair.lemniscatic ξ β (-δ) * v_b -
            hKernel PeriodPair.lemniscatic (ξ - 2 * δ) β δ * v_b_shift)) /
          (u - u_shift + hKernel PeriodPair.lemniscatic (ξ - 2 * δ) δ δ) ≠
        hKernel PeriodPair.lemniscatic ξ (-δ) (-δ) := by
  let ξ0 : ℂ := ((1 / 16 : ℚ) : ℂ)
  let δ0 : ℂ := ((1 / 8 : ℚ) : ℂ)
  let α0 : ℂ := ((1 / 4 : ℚ) : ℂ)
  let β0 : ℂ := ((3 / 8 : ℚ) : ℂ)
  have h_ndnd : hKernel PeriodPair.lemniscatic ξ0 (-δ0) (-δ0) ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (1 / 16) (-1 / 8) (-1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2 <;> norm_num [ξ0, δ0]
  have h_dd : hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) δ0 δ0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (-3 / 16) (1 / 8) (1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [ξ0, δ0]
  have h_da : hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) δ0 α0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (-3 / 16) (1 / 8) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [ξ0, δ0]
  have h_ndb : hKernel PeriodPair.lemniscatic ξ0 (-δ0) β0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (1 / 16) (-1 / 8) (3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [δ0]
  have h_and : hKernel PeriodPair.lemniscatic ξ0 α0 (-δ0) ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (1 / 16) (1 / 4) (-1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [δ0]
  have h_db : hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) δ0 β0 ≠ 0 := by
    convert lemniscatic_rat_hKernel_ne_zero (-3 / 16) (1 / 8) (3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      using 2; norm_num [ξ0, δ0]
  have h_ad : hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) α0 δ0 ≠ 0 := by
    rw [hKernel_comm_right]; exact h_da
  set k_ndnd := hKernel PeriodPair.lemniscatic ξ0 (-δ0) (-δ0)
  set k_dd := hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) δ0 δ0
  set k_da := hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) δ0 α0
  set k_ndb := hKernel PeriodPair.lemniscatic ξ0 (-δ0) β0
  set k_and := hKernel PeriodPair.lemniscatic ξ0 α0 (-δ0)
  set k_db := hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) δ0 β0
  set k_ad := hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) α0 δ0
  have h_ad_eq : k_ad = k_da := hKernel_comm_right _ _ _ _
  let s_ab0 := (k_ndnd + 1) / (k_and * k_ndb)
  let s_ab_shift0 := (k_ad * k_db)⁻¹
  let s_ad0 := k_da⁻¹
  let s_ndb0 := k_ndb⁻¹
  refine ⟨ξ0, δ0, α0, β0, 0, 0, 0, 0, 0, 0, 1, 1, s_ab0, s_ab_shift0, s_ad0, s_ndb0,
    h_ndnd, h_dd, h_da, h_ndb, one_ne_zero, one_ne_zero, by ring, ?_, ?_, ?_, ?_⟩
  · change 0 - _ = k_ndnd * (k_da⁻¹ - 1 / k_da) * 1
    simp [div_eq_mul_inv]
  · change 0 - _ = k_dd * (k_ndb⁻¹ - 1 / k_ndb) * 1
    simp [div_eq_mul_inv]
  · change (k_and * k_ndb * ((k_ndnd + 1) / (k_and * k_ndb)) -
        k_ad * k_db * (k_ad * k_db)⁻¹) / k_ndnd +
      (1 - k_ad * k_da⁻¹) * (1 - k_ndb * k_ndb⁻¹) = 1
    rw [h_ad_eq]
    field_simp [h_ndnd, h_da, h_ndb, h_and, h_db]
    ring
  · intro hEq
    change k_and * k_ndb * ((k_ndnd + 1) / (k_and * k_ndb)) +
        k_ad * k_db * (k_ad * k_db)⁻¹ -
      ((k_and * 0 - k_ad * 0) * (_ * 0 - _ * 0)) / (0 - 0 + k_dd) = k_ndnd at hEq
    have h2 : k_ndnd + 2 = k_ndnd := by
      calc k_ndnd + 2
          = k_and * k_ndb * ((k_ndnd + 1) / (k_and * k_ndb)) + k_ad * k_db * (k_ad * k_db)⁻¹ -
            ((k_and * 0 - k_ad * 0) *
              (hKernel PeriodPair.lemniscatic ξ0 β0 (-δ0) * 0 -
                hKernel PeriodPair.lemniscatic (ξ0 - 2 * δ0) β0 δ0 * 0)) /
              (0 - 0 + k_dd) := by
              field_simp [h_and, h_ndb, h_ad, h_db]; ring
        _ = k_ndnd := hEq
    have h20 : (2 : ℂ) = 0 := by linear_combination h2
    norm_num at h20

/-- Counterexample on a genuine $N = 1$ lemniscatic elliptic soliton solution showing that the
literal printed third-term denominator `\widetilde{v_\varepsilon}` in the Lax triplet
(`Ell-CKP.tex`, line 839) is false (`v_e_NM / v_e_N` with `v_e_N := solitonV ... ε (n + 1) m l`),
whereas replacing it with `\widetilde{v_\delta}` holds (`soliton_laxTriplet_first_eq`). All
lattice-avoidance, determinant invertibility, nonvanishing (`v_d_N, v_e_M, v_e_N, v_e_NM ≠ 0`),
and `(3.36)–(3.38)` / `soliton_laxTriplet_first_eq` conditions are verified jointly at
`(ξ₀, δ, ε, ν, κ₀, κ, ρ₀) = (i/3, 1/8, 1/4, 3/8, i/7, i/5, 1)` for a positive real coupling
constant `a > 0`. -/
theorem erratum_laxTriplet_counterexample :
    ∃ (a : ℝ), 0 < a ∧
      let L := PeriodPair.lemniscatic
      let ξ₀ : ℂ := Complex.I / 3
      let δ : ℂ := 1 / 8
      let ε : ℂ := 1 / 4
      let ν : ℂ := 3 / 8
      let κ₀ : ℂ := Complex.I / 7
      let ρ₀_k : ℂ := 1
      let κ : Fin 1 → ℂ := fun _ ↦ Complex.I / 5
      let ρ₀ : Fin 1 → ℂ := fun _ ↦ 1
      let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (a : ℂ)
      let n : ℤ := 0
      let m : ℤ := 0
      let l : ℤ := 0
      let ξ := ckpParam ξ₀ δ ε ν n m l
      let phi := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n m l
      let phi_N := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (n + 1) m l
      let phi_M := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A n (m + 1) l
      let phi_NM := solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A (n + 1) (m + 1) l
      let v_d_N := solitonV L ξ₀ δ ε ν κ ρ₀ A δ (n + 1) m l
      let v_e_M := solitonV L ξ₀ δ ε ν κ ρ₀ A ε n (m + 1) l
      let v_e_N := solitonV L ξ₀ δ ε ν κ ρ₀ A ε (n + 1) m l
      let v_e_NM := solitonV L ξ₀ δ ε ν κ ρ₀ A ε (n + 1) (m + 1) l
      let s_ned_N := solitonS L ξ₀ δ ε ν κ ρ₀ A (-ε) δ (n + 1) m l
      (∀ n' m' l' : ℤ, IsUnit (1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l').det) ∧
      v_d_N ≠ 0 ∧ v_e_M ≠ 0 ∧ v_e_N ≠ 0 ∧ v_e_NM ≠ 0 ∧
      (hKernel L (ξ - 2 * δ) δ (-ε) / hKernel L (ξ - 2 * δ) (-ε) (-ε)) * (phi_N + phi_NM) =
        -(hKernel L ξ (-δ) (-ε) / hKernel L ξ (-ε) (-ε)) * (v_e_NM / v_e_M) * (phi + phi_M) +
          (1 - hKernel L (ξ - 2 * δ) δ (-ε) * s_ned_N) *
            (v_e_NM / v_d_N) * (phi + phi_N) ∧
      (hKernel L (ξ - 2 * δ) δ (-ε) / hKernel L (ξ - 2 * δ) (-ε) (-ε)) * (phi_N + phi_NM) ≠
        -(hKernel L ξ (-δ) (-ε) / hKernel L ξ (-ε) (-ε)) * (v_e_NM / v_e_M) * (phi + phi_M) +
          (1 - hKernel L (ξ - 2 * δ) δ (-ε) * s_ned_N) *
            (v_e_NM / v_e_N) * (phi + phi_N) := by
  let L := PeriodPair.lemniscatic
  let ξ₀ : ℂ := Complex.I / 3
  let δ : ℂ := 1 / 8
  let ε : ℂ := 1 / 4
  let ν : ℂ := 3 / 8
  let κ₀ : ℂ := Complex.I / 7
  let ρ₀_k : ℂ := 1
  let κ : Fin 1 → ℂ := fun _ ↦ Complex.I / 5
  let ρ₀ : Fin 1 → ℂ := fun _ ↦ 1
  let κ0 : ℂ := Complex.I / 5
  have hnot_rat : ∀ q : ℚ, q.den ≠ 1 → (q : ℂ) ∉ L.lattice := fun q hq ↦ by
    have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := q) (β := 0)).not.mpr (by simp [hq])
    simpa [L, PeriodPair.lemniscatic_ω₁] using h
  have hnot_imag : ∀ q : ℚ, q.den ≠ 1 → ((q : ℂ) * Complex.I) ∉ L.lattice := fun q hq ↦ by
    have h := (PeriodPair.lemniscatic_I_mul_mem_lattice (q : ℂ)).not.mp (hnot_rat q hq)
    simpa [mul_comm] using h
  have hnot_mix_rat : ∀ qx qy : ℚ, qy.den ≠ 1 →
      ((qx : ℂ) + (qy : ℂ) * Complex.I) ∉ L.lattice := fun qx qy hqy ↦ by
    intro hmem
    rw [PeriodPair.mem_lattice] at hmem
    rcases hmem with ⟨m', n', hmn⟩
    have him := congrArg Complex.im hmn
    simp [L, PeriodPair.lemniscatic_ω₁, PeriodPair.lemniscatic_ω₂] at him
    have hq : qy = n' := by exact_mod_cast him.symm
    simp [hq] at hqy
  have hδ : δ ∉ L.lattice := by convert hnot_rat (1 / 8) (by norm_num) using 1; norm_num [δ]
  have h2δ : 2 * δ ∉ L.lattice := by convert hnot_rat (1 / 4) (by norm_num) using 1; norm_num [δ]
  have hε : ε ∉ L.lattice := by convert hnot_rat (1 / 4) (by norm_num) using 1; norm_num [ε]
  have h2ε : 2 * ε ∉ L.lattice := by convert hnot_rat (1 / 2) (by norm_num) using 1; norm_num [ε]
  have hεδ : ε + δ ∉ L.lattice := by convert hnot_rat (3 / 8) (by norm_num) using 1; norm_num [ε, δ]
  have hενδ : ε - δ ∉ L.lattice := by
    convert hnot_rat (1 / 8) (by norm_num) using 1; norm_num [ε, δ]
  have hκ₀ : κ₀ ∉ L.lattice := by
    rw [show κ₀ = (((1 / 7 : ℚ) : ℂ) * Complex.I) by dsimp [κ₀]; push_cast; ring]
    exact hnot_imag (1 / 7) (by norm_num)
  have hκ₀δ : κ₀ - δ ∉ L.lattice := by
    rw [show κ₀ - δ = (((-1 / 8 : ℚ) : ℂ) + ((1 / 7 : ℚ) : ℂ) * Complex.I) by
      dsimp [κ₀, δ]; push_cast; ring]
    exact hnot_mix_rat (-1 / 8) (1 / 7) (by norm_num)
  have hκ₀nδ : κ₀ + δ ∉ L.lattice := by
    rw [show κ₀ + δ = (((1 / 8 : ℚ) : ℂ) + ((1 / 7 : ℚ) : ℂ) * Complex.I) by
      dsimp [κ₀, δ]; push_cast; ring]
    exact hnot_mix_rat (1 / 8) (1 / 7) (by norm_num)
  have hκ₀ε : κ₀ - ε ∉ L.lattice := by
    rw [show κ₀ - ε = (((-1 / 4 : ℚ) : ℂ) + ((1 / 7 : ℚ) : ℂ) * Complex.I) by
      dsimp [κ₀, ε]; push_cast; ring]
    exact hnot_mix_rat (-1 / 4) (1 / 7) (by norm_num)
  have hκ₀nε : κ₀ + ε ∉ L.lattice := by
    rw [show κ₀ + ε = (((1 / 4 : ℚ) : ℂ) + ((1 / 7 : ℚ) : ℂ) * Complex.I) by
      dsimp [κ₀, ε]; push_cast; ring]
    exact hnot_mix_rat (1 / 4) (1 / 7) (by norm_num)
  have hξ_at : ∀ q : ℚ, ckpParam ξ₀ δ ε ν 0 0 0 + (q : ℂ) ∉ L.lattice := fun q ↦ by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 + (q : ℂ) = ((q : ℂ) + ((1 / 3 : ℚ) : ℂ) * Complex.I) by
      simp only [ckpParam_def, ξ₀]; push_cast; ring]
    exact hnot_mix_rat q (1 / 3) (by norm_num)
  have hξ : ckpParam ξ₀ δ ε ν 0 0 0 ∉ L.lattice := by simpa using hξ_at 0
  have hξδ : ckpParam ξ₀ δ ε ν 0 0 0 - δ ∉ L.lattice := by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - δ = ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 8 : ℚ) : ℂ) by
      dsimp [δ]; norm_num; ring]
    exact hξ_at (-1 / 8)
  have hξ2δ : ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ ∉ L.lattice := by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ = ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 4 : ℚ) : ℂ) by
      dsimp [δ]; norm_num; ring]
    exact hξ_at (-1 / 4)
  have hξε : ckpParam ξ₀ δ ε ν 0 0 0 - ε ∉ L.lattice := by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - ε = ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 4 : ℚ) : ℂ) by
      dsimp [ε]; norm_num; ring]
    exact hξ_at (-1 / 4)
  have hξ2ε : ckpParam ξ₀ δ ε ν 0 0 0 - 2 * ε ∉ L.lattice := by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - 2 * ε = ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 2 : ℚ) : ℂ) by
      dsimp [ε]; norm_num; ring]
    exact hξ_at (-1 / 2)
  have hξδε : ckpParam ξ₀ δ ε ν 0 0 0 - δ - ε ∉ L.lattice := by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - δ - ε = ckpParam ξ₀ δ ε ν 0 0 0 + ((-3 / 8 : ℚ) : ℂ) by
      dsimp [δ, ε]; norm_num; ring]
    exact hξ_at (-3 / 8)
  have hξ2δε : ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ - ε ∉ L.lattice := by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ - ε = ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 2 : ℚ) : ℂ) by
      dsimp [δ, ε]; norm_num; ring]
    exact hξ_at (-1 / 2)
  have hξ2δ2ε : ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ - 2 * ε ∉ L.lattice := by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ - 2 * ε =
        ckpParam ξ₀ δ ε ν 0 0 0 + ((-3 / 4 : ℚ) : ℂ) by
      dsimp [δ, ε]; norm_num; ring]
    exact hξ_at (-3 / 4)
  have hκ_i : ∀ i : Fin 1, κ i ∉ L.lattice := fun _ ↦ by
    rw [show κ 0 = (((1 / 5 : ℚ) : ℂ) * Complex.I) by dsimp [κ]; push_cast; ring]
    exact hnot_imag (1 / 5) (by norm_num)
  have hκδ_i : ∀ i : Fin 1, κ i - δ ∉ L.lattice := fun _ ↦ by
    rw [show κ 0 - δ = (((-1 / 8 : ℚ) : ℂ) + ((1 / 5 : ℚ) : ℂ) * Complex.I) by
      dsimp [κ, δ]; push_cast; ring]
    exact hnot_mix_rat (-1 / 8) (1 / 5) (by norm_num)
  have hκnδ_i : ∀ i : Fin 1, κ i + δ ∉ L.lattice := fun _ ↦ by
    rw [show κ 0 + δ = (((1 / 8 : ℚ) : ℂ) + ((1 / 5 : ℚ) : ℂ) * Complex.I) by
      dsimp [κ, δ]; push_cast; ring]
    exact hnot_mix_rat (1 / 8) (1 / 5) (by norm_num)
  have hκε_i : ∀ i : Fin 1, κ i - ε ∉ L.lattice := fun _ ↦ by
    rw [show κ 0 - ε = (((-1 / 4 : ℚ) : ℂ) + ((1 / 5 : ℚ) : ℂ) * Complex.I) by
      dsimp [κ, ε]; push_cast; ring]
    exact hnot_mix_rat (-1 / 4) (1 / 5) (by norm_num)
  have hκnε_i : ∀ i : Fin 1, κ i + ε ∉ L.lattice := fun _ ↦ by
    rw [show κ 0 + ε = (((1 / 4 : ℚ) : ℂ) + ((1 / 5 : ℚ) : ℂ) * Complex.I) by
      dsimp [κ, ε]; push_cast; ring]
    exact hnot_mix_rat (1 / 4) (1 / 5) (by norm_num)
  have hκκ_i : ∀ i j : Fin 1, κ j + κ i ∉ L.lattice := fun _ _ ↦ by
    rw [show κ 0 + κ 0 = (((2 / 5 : ℚ) : ℂ) * Complex.I) by dsimp [κ]; push_cast; ring]
    exact hnot_imag (2 / 5) (by norm_num)
  have hκ₀κ_i : ∀ i : Fin 1, κ₀ + κ i ∉ L.lattice := fun _ ↦ by
    rw [show κ₀ + κ 0 = (((12 / 35 : ℚ) : ℂ) * Complex.I) by dsimp [κ₀, κ]; push_cast; ring]
    exact hnot_imag (12 / 35) (by norm_num)
  have hξκ₀_at : ∀ q : ℚ, ckpParam ξ₀ δ ε ν 0 0 0 + (q : ℂ) + κ₀ ∉ L.lattice := fun q ↦ by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 + (q : ℂ) + κ₀ =
        ((q : ℂ) + ((10 / 21 : ℚ) : ℂ) * Complex.I) by
      simp only [ckpParam_def, ξ₀, κ₀]; push_cast; ring]
    exact hnot_mix_rat q (10 / 21) (by norm_num)
  have hξκ₀ : ckpParam ξ₀ δ ε ν 0 0 0 + κ₀ ∉ L.lattice := by simpa using hξκ₀_at 0
  have hξδκ₀ : ckpParam ξ₀ δ ε ν 0 0 0 - δ + κ₀ ∉ L.lattice := by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - δ + κ₀ =
        ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 8 : ℚ) : ℂ) + κ₀ by
      dsimp [δ]; norm_num; ring]
    exact hξκ₀_at (-1 / 8)
  have hξ2δκ₀ : ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ + κ₀ ∉ L.lattice := by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ + κ₀ =
        ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 4 : ℚ) : ℂ) + κ₀ by
      dsimp [δ]; norm_num; ring]
    exact hξκ₀_at (-1 / 4)
  have hξεκ₀ : ckpParam ξ₀ δ ε ν 0 0 0 - ε + κ₀ ∉ L.lattice := by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - ε + κ₀ =
        ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 4 : ℚ) : ℂ) + κ₀ by
      dsimp [ε]; norm_num; ring]
    exact hξκ₀_at (-1 / 4)
  have hξ2εκ₀ : ckpParam ξ₀ δ ε ν 0 0 0 - 2 * ε + κ₀ ∉ L.lattice := by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - 2 * ε + κ₀ =
        ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 2 : ℚ) : ℂ) + κ₀ by
      dsimp [ε]; norm_num; ring]
    exact hξκ₀_at (-1 / 2)
  have hξ2δεκ₀ : ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ - ε + κ₀ ∉ L.lattice := by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ - ε + κ₀ =
        ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 2 : ℚ) : ℂ) + κ₀ by
      dsimp [δ, ε]; norm_num; ring]
    exact hξκ₀_at (-1 / 2)
  have hξ2δ2εκ₀ : ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ - 2 * ε + κ₀ ∉ L.lattice := by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ - 2 * ε + κ₀ =
        ckpParam ξ₀ δ ε ν 0 0 0 + ((-3 / 4 : ℚ) : ℂ) + κ₀ by
      dsimp [δ, ε]; norm_num; ring]
    exact hξκ₀_at (-3 / 4)
  have hξκ_at : ∀ q : ℚ, ckpParam ξ₀ δ ε ν 0 0 0 + (q : ℂ) + κ0 ∉ L.lattice := fun q ↦ by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 + (q : ℂ) + κ0 =
        ((q : ℂ) + ((8 / 15 : ℚ) : ℂ) * Complex.I) by
      simp only [ckpParam_def, ξ₀, κ0]; push_cast; ring]
    exact hnot_mix_rat q (8 / 15) (by norm_num)
  have hξκ_i : ∀ i : Fin 1, ckpParam ξ₀ δ ε ν 0 0 0 + κ i ∉ L.lattice := fun _ ↦ by
    simpa [κ, κ0] using hξκ_at 0
  have hξδκ_i : ∀ i : Fin 1, ckpParam ξ₀ δ ε ν 0 0 0 - δ + κ i ∉ L.lattice := fun _ ↦ by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - δ + κ 0 =
        ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 8 : ℚ) : ℂ) + κ0 by
      dsimp [κ, κ0, δ]; norm_num; ring]
    exact hξκ_at (-1 / 8)
  have hξ2δκ_i : ∀ i : Fin 1, ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ + κ i ∉ L.lattice := fun _ ↦ by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ + κ 0 =
        ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 4 : ℚ) : ℂ) + κ0 by
      dsimp [κ, κ0, δ]; norm_num; ring]
    exact hξκ_at (-1 / 4)
  have hξεκ_i : ∀ i : Fin 1, ckpParam ξ₀ δ ε ν 0 0 0 - ε + κ i ∉ L.lattice := fun _ ↦ by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - ε + κ 0 =
        ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 4 : ℚ) : ℂ) + κ0 by
      dsimp [κ, κ0, ε]; norm_num; ring]
    exact hξκ_at (-1 / 4)
  have hξ2εκ_i : ∀ i : Fin 1, ckpParam ξ₀ δ ε ν 0 0 0 - 2 * ε + κ i ∉ L.lattice := fun _ ↦ by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - 2 * ε + κ 0 =
        ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 2 : ℚ) : ℂ) + κ0 by
      dsimp [κ, κ0, ε]; norm_num; ring]
    exact hξκ_at (-1 / 2)
  have hξ2δεκ_i : ∀ i : Fin 1,
      ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ - ε + κ i ∉ L.lattice := fun _ ↦ by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ - ε + κ 0 =
        ckpParam ξ₀ δ ε ν 0 0 0 + ((-1 / 2 : ℚ) : ℂ) + κ0 by
      dsimp [κ, κ0, δ, ε]; norm_num; ring]
    exact hξκ_at (-1 / 2)
  have hξ2δ2εκ_i : ∀ i : Fin 1,
      ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ - 2 * ε + κ i ∉ L.lattice := fun _ ↦ by
    rw [show ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ - 2 * ε + κ 0 =
        ckpParam ξ₀ δ ε ν 0 0 0 + ((-3 / 4 : ℚ) : ℂ) + κ0 by
      dsimp [κ, κ0, δ, ε]; norm_num; ring]
    exact hξκ_at (-3 / 4)
  obtain ⟨a₀, ha₀_pos, hsmall⟩ := oneSoliton_lemniscatic_small_a
  have hpwf_ne : ∀ n' m' l' : ℤ, solitonPWF L δ ε ν κ0 1 n' m' l' ≠ 0 := by
    have hLδ : ckpLeftFactor L δ κ0 ≠ 0 := by
      have hκ_not : κ0 ∉ L.lattice := hκ_i 0
      have hκnδ_not : κ0 + δ ∉ L.lattice := hκnδ_i 0
      have hκδ_not : κ0 - δ ∉ L.lattice := hκδ_i 0
      exact div_ne_zero (lamePhi_ne_zero L hδ hκ_not (by rwa [add_comm]))
        (lamePhi_ne_zero L hδ (mt L.lattice.neg_mem_iff.mp hκ_not)
          (by rw [show δ + -κ0 = -(κ0 - δ) by ring, L.lattice.neg_mem_iff]; exact hκδ_not))
    have hLε : ckpLeftFactor L ε κ0 ≠ 0 := by
      have hκ_not : κ0 ∉ L.lattice := hκ_i 0
      have hκnε_not : κ0 + ε ∉ L.lattice := hκnε_i 0
      have hκε_not : κ0 - ε ∉ L.lattice := hκε_i 0
      exact div_ne_zero (lamePhi_ne_zero L hε hκ_not (by rwa [add_comm]))
        (lamePhi_ne_zero L hε (mt L.lattice.neg_mem_iff.mp hκ_not)
          (by rw [show ε + -κ0 = -(κ0 - ε) by ring, L.lattice.neg_mem_iff]; exact hκε_not))
    have hLν : ckpLeftFactor L ν κ0 ≠ 0 := by
      have hκ_not : κ0 ∉ L.lattice := hκ_i 0
      have hν_not : ν ∉ L.lattice := by convert hnot_rat (3 / 8) (by norm_num) using 1; norm_num [ν]
      have hκν : κ0 - ν ∉ L.lattice := by
        rw [show κ0 - ν = (((-3 / 8 : ℚ) : ℂ) + ((1 / 5 : ℚ) : ℂ) * Complex.I) by
          dsimp [κ0, ν]; push_cast; ring]
        exact hnot_mix_rat (-3 / 8) (1 / 5) (by norm_num)
      have hκnν : κ0 + ν ∉ L.lattice := by
        rw [show κ0 + ν = (((3 / 8 : ℚ) : ℂ) + ((1 / 5 : ℚ) : ℂ) * Complex.I) by
          dsimp [κ0, ν]; push_cast; ring]
        exact hnot_mix_rat (3 / 8) (1 / 5) (by norm_num)
      exact div_ne_zero (lamePhi_ne_zero L hν_not hκ_not (by rwa [add_comm]))
        (lamePhi_ne_zero L hν_not (mt L.lattice.neg_mem_iff.mp hκ_not)
          (by rw [show ν + -κ0 = -(κ0 - ν) by ring, L.lattice.neg_mem_iff]; exact hκν))
    intro n' m' l'
    rw [solitonPWF_def]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hLδ) (zpow_ne_zero _ hLε))
      (zpow_ne_zero _ hLν)) one_ne_zero
  have hξ0_eq : ckpParam ξ₀ δ ε ν 0 0 0 = ξ₀ := by simp [ckpParam_def]
  have hξ1_eq : ckpParam ξ₀ δ ε ν 1 0 0 = ξ₀ - 2 * δ := by simp [ckpParam_def]
  have hnδ : -δ ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hδ
  have hnε : -ε ∉ L.lattice := mt L.lattice.neg_mem_iff.mp hε
  have hξ0_not : ξ₀ ∉ L.lattice := by simpa [hξ0_eq] using hξ
  have hξ0δ_not : ξ₀ - δ ∉ L.lattice := by simpa [hξ0_eq] using hξδ
  have hξ02δ_not : ξ₀ - 2 * δ ∉ L.lattice := by simpa [hξ0_eq] using hξ2δ
  have hξ0δκ₀_not : ξ₀ - δ + κ₀ ∉ L.lattice := by simpa [hξ0_eq] using hξδκ₀
  have hκ0_eq : κ 0 = κ0 := rfl
  have hξ02δε_not : ξ₀ - 2 * δ + ε ∉ L.lattice := by
    rw [show ξ₀ - 2 * δ + ε = ckpParam ξ₀ δ ε ν 0 0 0 + (0 : ℚ) by
      rw [hξ0_eq]; dsimp [δ, ε]; norm_num]
    exact hξ_at 0
  have hξ02δεκ_not : ξ₀ - 2 * δ + ε + κ0 ∉ L.lattice := by
    rw [show ξ₀ - 2 * δ + ε + κ0 = ckpParam ξ₀ δ ε ν 0 0 0 + (0 : ℚ) + κ0 by
      rw [hξ0_eq]; dsimp [δ, ε]; norm_num]
    exact hξκ_at 0
  have hξ0δε_not : ξ₀ - 2 * δ + δ + ε ∉ L.lattice := by
    rw [show ξ₀ - 2 * δ + δ + ε = ckpParam ξ₀ δ ε ν 0 0 0 + ((1 / 8 : ℚ) : ℂ) by
      rw [hξ0_eq]; dsimp [δ, ε]; norm_num; ring]
    exact hξ_at (1 / 8)
  have hξ0δεκ_not : ξ₀ - 2 * δ + δ + ε + κ0 ∉ L.lattice := by
    rw [show ξ₀ - 2 * δ + δ + ε + κ0 = ckpParam ξ₀ δ ε ν 0 0 0 + ((1 / 8 : ℚ) : ℂ) + κ0 by
      rw [hξ0_eq]; dsimp [δ, ε]; norm_num; ring]
    exact hξκ_at (1 / 8)
  have hh_εk₀ : hKernel L (ξ₀ - 2 * δ) ε κ0 ≠ 0 := by
    rw [hKernel_eq_lamePhi_div L hξ02δ_not hε hξ02δε_not (hκ_i 0) hξ02δεκ_not]
    exact div_ne_zero (mul_ne_zero
      (lamePhi_ne_zero L hξ02δ_not (hκ_i 0)
        (by simpa [hξ0_eq, κ, κ0] using hξ2δκ_i 0))
      (lamePhi_ne_zero L hε (hκ_i 0) (by rw [add_comm]; exact hκnε_i 0)))
      (lamePhi_ne_zero L hξ02δε_not (hκ_i 0) hξ02δεκ_not)
  have hh_δ_ne_ε : hKernel L (ξ₀ - 2 * δ) δ κ0 ≠ hKernel L (ξ₀ - 2 * δ) ε κ0 := by
    intro hEq
    have hid := hKernel_div_hKernel L hξ02δ_not hδ hε (hκ_i 0)
      (by rwa [show ξ₀ - 2 * δ + δ = ξ₀ - δ by ring])
      hξ02δε_not hξ0δε_not
      (by simpa [hξ0_eq, κ, κ0] using hξ2δκ_i 0)
      (by rw [add_comm]; exact hκnδ_i 0)
      (by rw [add_comm]; exact hκnε_i 0)
      (by rw [show ξ₀ - 2 * δ + δ + κ 0 = ckpParam ξ₀ δ ε ν 0 0 0 - δ + κ 0 by
        rw [hξ0_eq]; ring]; exact hξδκ_i 0)
      hξ02δεκ_not hξ0δεκ_not
    rw [hEq, div_self hh_εk₀] at hid
    have hden_ne : hKernel L (ξ₀ - 2 * δ + δ) ε κ0 ≠ 0 := by
      have h1 : ξ₀ - 2 * δ + δ ∉ L.lattice := by rwa [show ξ₀ - 2 * δ + δ = ξ₀ - δ by ring]
      rw [hKernel_eq_lamePhi_div L h1 hε hξ0δε_not (hκ_i 0) hξ0δεκ_not]
      exact div_ne_zero (mul_ne_zero
        (lamePhi_ne_zero L h1 (hκ_i 0)
          (by rw [show ξ₀ - 2 * δ + δ + κ 0 = ckpParam ξ₀ δ ε ν 0 0 0 - δ + κ 0 by
            rw [hξ0_eq]; ring]; exact hξδκ_i 0))
        (lamePhi_ne_zero L hε (hκ_i 0) (by rw [add_comm]; exact hκnε_i 0)))
        (lamePhi_ne_zero L hξ0δε_not (hκ_i 0) hξ0δεκ_not)
    have hnum_zero : L.weierstrassZeta δ + L.weierstrassZeta (ξ₀ - 2 * δ + ε) -
        L.weierstrassZeta ε - L.weierstrassZeta (ξ₀ - 2 * δ + δ) = 0 := by
      have hdiv0 : (L.weierstrassZeta δ + L.weierstrassZeta (ξ₀ - 2 * δ + ε) -
          L.weierstrassZeta ε - L.weierstrassZeta (ξ₀ - 2 * δ + δ)) /
          hKernel L (ξ₀ - 2 * δ + δ) ε κ0 = 0 := by
        linear_combination -hid
      exact (div_eq_zero_iff.mp hdiv0).resolve_right hden_ne
    have hker_ne : hKernel L δ (ξ₀ - 2 * δ + ε) (-ε) ≠ 0 := by
      have h2 : δ + (ξ₀ - 2 * δ + ε) ∉ L.lattice := by
        rw [show δ + (ξ₀ - 2 * δ + ε) = ξ₀ - 2 * δ + δ + ε by ring]; exact hξ0δε_not
      have h3 : δ + (ξ₀ - 2 * δ + ε) + -ε ∉ L.lattice := by
        rwa [show δ + (ξ₀ - 2 * δ + ε) + -ε = ξ₀ - δ by ring]
      rw [hKernel_eq_lamePhi_div L hδ hξ02δε_not h2 hnε h3]
      refine div_ne_zero (mul_ne_zero
        (lamePhi_ne_zero L hδ hnε ?_)
        (lamePhi_ne_zero L hξ02δε_not hnε
          (by rwa [show ξ₀ - 2 * δ + ε + -ε = ξ₀ - 2 * δ by ring])))
        (lamePhi_ne_zero L h2 hnε h3)
      rw [show δ + -ε = -(ε - δ) by ring, L.lattice.neg_mem_iff]
      exact hενδ
    have hker0' : hKernel L δ (ξ₀ - 2 * δ + ε) (-ε) = 0 := by
      simp only [hKernel_def, show δ + (ξ₀ - 2 * δ + ε) + (-ε) = ξ₀ - 2 * δ + δ by ring,
        L.weierstrassZeta_neg]
      linear_combination hnum_zero
    exact hker_ne hker0'
  have hr1_ne : solitonVecR L ξ₀ δ ε ν κ ρ₀ 1 0 0 0 ≠ 0 := by
    rw [solitonVecR_def]
    refine mul_ne_zero (hpwf_ne 1 0 0) ?_
    rw [hξ1_eq]
    exact lamePhi_ne_zero L hξ02δ_not (hκ_i 0) (by simpa [hξ0_eq, κ, κ0] using hξ2δκ_i 0)
  have hphi_sum_0_ne :
      lamePhi L ξ₀ κ₀ + ckpLeftFactor L δ κ₀ * lamePhi L (ξ₀ - 2 * δ) κ₀ ≠ 0 := by
    have hσδ : L.weierstrassSigma δ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hδ
    have hσ2δ : L.weierstrassSigma (2 * δ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2δ
    have hσξ0 : L.weierstrassSigma ξ₀ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hξ0_not
    have hσξ0δ : L.weierstrassSigma (ξ₀ - δ) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp hξ0δ_not
    have hσξ02δ : L.weierstrassSigma (ξ₀ - 2 * δ) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp hξ02δ_not
    have hσκ₀ : L.weierstrassSigma κ₀ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hκ₀
    have hσκ₀δ : L.weierstrassSigma (δ - κ₀) ≠ 0 := by
      intro hz; apply hκ₀δ
      rw [← L.lattice.neg_mem_iff, show -(κ₀ - δ) = δ - κ₀ by ring]
      exact (L.weierstrassSigma_eq_zero_iff _).mp hz
    have hσξ0δκ₀ : L.weierstrassSigma (ξ₀ - δ + κ₀) ≠ 0 :=
      mt (L.weierstrassSigma_eq_zero_iff _).mp hξ0δκ₀_not
    have hL_eq : ckpLeftFactor L δ κ₀ =
        -(L.weierstrassSigma (δ + κ₀) / L.weierstrassSigma (δ - κ₀)) := by
      rw [ckpLeftFactor_def, lamePhi_def, lamePhi_def, show δ + -κ₀ = δ - κ₀ by ring,
        L.weierstrassSigma_neg]
      field_simp [hσδ, hσκ₀, hσκ₀δ]
    have hrie := L.weierstrassSigma_riemann_addition (ξ₀ - δ + κ₀ / 2) (δ + κ₀ / 2)
      (δ - κ₀ / 2) (-κ₀ / 2)
    have hrie' :
        L.weierstrassSigma (ξ₀ + κ₀) * L.weierstrassSigma (ξ₀ - 2 * δ) *
            L.weierstrassSigma (δ - κ₀) * L.weierstrassSigma δ -
          L.weierstrassSigma (ξ₀ - 2 * δ + κ₀) * L.weierstrassSigma ξ₀ *
            L.weierstrassSigma (δ + κ₀) * L.weierstrassSigma δ +
          L.weierstrassSigma (ξ₀ - δ + κ₀) * L.weierstrassSigma (ξ₀ - δ) *
            L.weierstrassSigma (2 * δ) * L.weierstrassSigma κ₀ = 0 := by
      rw [show (ξ₀ - δ + κ₀ / 2) + (δ + κ₀ / 2) = ξ₀ + κ₀ by ring,
        show (ξ₀ - δ + κ₀ / 2) - (δ + κ₀ / 2) = ξ₀ - 2 * δ by ring,
        show (δ - κ₀ / 2) + (-κ₀ / 2) = δ - κ₀ by ring,
        show (δ - κ₀ / 2) - (-κ₀ / 2) = δ by ring,
        show (ξ₀ - δ + κ₀ / 2) + (δ - κ₀ / 2) = ξ₀ by ring,
        show (ξ₀ - δ + κ₀ / 2) - (δ - κ₀ / 2) = ξ₀ - 2 * δ + κ₀ by ring,
        show (δ + κ₀ / 2) + (-κ₀ / 2) = δ by ring,
        show (δ + κ₀ / 2) - (-κ₀ / 2) = δ + κ₀ by ring,
        show (ξ₀ - δ + κ₀ / 2) + (-κ₀ / 2) = ξ₀ - δ by ring,
        show (ξ₀ - δ + κ₀ / 2) - (-κ₀ / 2) = ξ₀ - δ + κ₀ by ring,
        show (δ + κ₀ / 2) + (δ - κ₀ / 2) = 2 * δ by ring,
        show (δ + κ₀ / 2) - (δ - κ₀ / 2) = κ₀ by ring] at hrie
      linear_combination hrie
    intro hz
    rw [hL_eq, lamePhi_def, lamePhi_def] at hz
    have hmul :
        (L.weierstrassSigma (ξ₀ + κ₀) / (L.weierstrassSigma ξ₀ * L.weierstrassSigma κ₀) +
          -(L.weierstrassSigma (δ + κ₀) / L.weierstrassSigma (δ - κ₀)) *
            (L.weierstrassSigma (ξ₀ - 2 * δ + κ₀) /
              (L.weierstrassSigma (ξ₀ - 2 * δ) * L.weierstrassSigma κ₀))) *
          (L.weierstrassSigma ξ₀ * L.weierstrassSigma (ξ₀ - 2 * δ) *
            L.weierstrassSigma (δ - κ₀) * L.weierstrassSigma κ₀) = 0 := by
      rw [hz, zero_mul]
    have hcross : L.weierstrassSigma (ξ₀ + κ₀) * L.weierstrassSigma (ξ₀ - 2 * δ) *
          L.weierstrassSigma (δ - κ₀) -
        L.weierstrassSigma (ξ₀ - 2 * δ + κ₀) * L.weierstrassSigma ξ₀ *
          L.weierstrassSigma (δ + κ₀) = 0 := by
      have ht1 : (L.weierstrassSigma (ξ₀ + κ₀) /
            (L.weierstrassSigma ξ₀ * L.weierstrassSigma κ₀)) *
          (L.weierstrassSigma ξ₀ * L.weierstrassSigma (ξ₀ - 2 * δ) *
            L.weierstrassSigma (δ - κ₀) * L.weierstrassSigma κ₀) =
          L.weierstrassSigma (ξ₀ + κ₀) * L.weierstrassSigma (ξ₀ - 2 * δ) *
            L.weierstrassSigma (δ - κ₀) := by
        calc _ = (L.weierstrassSigma (ξ₀ + κ₀) /
              (L.weierstrassSigma ξ₀ * L.weierstrassSigma κ₀)) *
            (L.weierstrassSigma ξ₀ * L.weierstrassSigma κ₀) *
            (L.weierstrassSigma (ξ₀ - 2 * δ) * L.weierstrassSigma (δ - κ₀)) := by ring
          _ = L.weierstrassSigma (ξ₀ + κ₀) * L.weierstrassSigma (ξ₀ - 2 * δ) *
              L.weierstrassSigma (δ - κ₀) := by
              rw [div_mul_cancel₀ _ (mul_ne_zero hσξ0 hσκ₀)]; ring
      have ht2 : (-(L.weierstrassSigma (δ + κ₀) / L.weierstrassSigma (δ - κ₀)) *
            (L.weierstrassSigma (ξ₀ - 2 * δ + κ₀) /
              (L.weierstrassSigma (ξ₀ - 2 * δ) * L.weierstrassSigma κ₀))) *
          (L.weierstrassSigma ξ₀ * L.weierstrassSigma (ξ₀ - 2 * δ) *
            L.weierstrassSigma (δ - κ₀) * L.weierstrassSigma κ₀) =
          -(L.weierstrassSigma (ξ₀ - 2 * δ + κ₀) * L.weierstrassSigma ξ₀ *
            L.weierstrassSigma (δ + κ₀)) := by
        calc _ = -((L.weierstrassSigma (δ + κ₀) / L.weierstrassSigma (δ - κ₀)) *
              L.weierstrassSigma (δ - κ₀)) *
            ((L.weierstrassSigma (ξ₀ - 2 * δ + κ₀) /
              (L.weierstrassSigma (ξ₀ - 2 * δ) * L.weierstrassSigma κ₀)) *
              (L.weierstrassSigma (ξ₀ - 2 * δ) * L.weierstrassSigma κ₀)) *
            L.weierstrassSigma ξ₀ := by ring
          _ = -(L.weierstrassSigma (ξ₀ - 2 * δ + κ₀) * L.weierstrassSigma ξ₀ *
              L.weierstrassSigma (δ + κ₀)) := by
              rw [div_mul_cancel₀ _ hσκ₀δ,
                div_mul_cancel₀ _ (mul_ne_zero hσξ02δ hσκ₀)]; ring
      have hmul' : (L.weierstrassSigma (ξ₀ + κ₀) /
            (L.weierstrassSigma ξ₀ * L.weierstrassSigma κ₀)) *
          (L.weierstrassSigma ξ₀ * L.weierstrassSigma (ξ₀ - 2 * δ) *
            L.weierstrassSigma (δ - κ₀) * L.weierstrassSigma κ₀) +
          (-(L.weierstrassSigma (δ + κ₀) / L.weierstrassSigma (δ - κ₀)) *
            (L.weierstrassSigma (ξ₀ - 2 * δ + κ₀) /
              (L.weierstrassSigma (ξ₀ - 2 * δ) * L.weierstrassSigma κ₀))) *
          (L.weierstrassSigma ξ₀ * L.weierstrassSigma (ξ₀ - 2 * δ) *
            L.weierstrassSigma (δ - κ₀) * L.weierstrassSigma κ₀) = 0 := by
        linear_combination hmul
      rw [ht1, ht2] at hmul'
      linear_combination hmul'
    have hzero : L.weierstrassSigma (ξ₀ - δ + κ₀) * L.weierstrassSigma (ξ₀ - δ) *
        L.weierstrassSigma (2 * δ) * L.weierstrassSigma κ₀ = 0 := by
      linear_combination hrie' - hcross * L.weierstrassSigma δ
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hσξ0δκ₀ hσξ0δ) hσ2δ) hσκ₀ hzero
  set ξ1 := ckpParam ξ₀ δ ε ν 1 0 0
  set M00 := solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ 0 0 0 0 0
  set M10 := solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ 1 0 0 0 0
  set M01 := solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ 0 1 0 0 0
  set M11 := solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ 1 1 0 0 0
  set r00 := solitonVecR L ξ₀ δ ε ν κ ρ₀ 0 0 0 0
  set r10 := solitonVecR L ξ₀ δ ε ν κ ρ₀ 1 0 0 0
  set r01 := solitonVecR L ξ₀ δ ε ν κ ρ₀ 0 1 0 0
  set r11 := solitonVecR L ξ₀ δ ε ν κ ρ₀ 1 1 0 0
  set c00 := lamePhi L ξ₀ (κ₀ + κ0) * solitonPWF L δ ε ν κ0 1 0 0 0
  set c10 := ckpLeftFactor L δ κ₀ * lamePhi L (ξ₀ - 2 * δ) (κ₀ + κ0) *
    solitonPWF L δ ε ν κ0 1 1 0 0
  set s0 := r10 ^ 2 / (hKernel L ξ1 (-ε) κ0 * hKernel L ξ1 δ κ0)
  set h_dne_N := hKernel L (ξ₀ - 2 * δ) δ (-ε)
  set phi0_base := lamePhi L ξ₀ κ₀ + ckpLeftFactor L δ κ₀ * lamePhi L (ξ₀ - 2 * δ) κ₀
  set err_phi0 := ‖r00 * c00‖ + ‖r10 * c10‖
  set K_bound : ℝ :=
    max (max (max ‖M00‖ ‖M10‖) (max ‖M01‖ ‖M11‖))
      (max
        (max (‖r10 ^ 2 / hKernel L ξ1 δ κ0‖)
          (‖r01 ^ 2 / hKernel L (ckpParam ξ₀ δ ε ν 0 1 0) ε κ0‖))
        (max (‖r10 ^ 2 / hKernel L ξ1 ε κ0‖)
          (‖r11 ^ 2 / hKernel L (ckpParam ξ₀ δ ε ν 1 1 0) ε κ0‖)))
  set vdiff_base := ‖r10 ^ 2 * ((hKernel L ξ1 δ κ0)⁻¹ - (hKernel L ξ1 ε κ0)⁻¹)‖
  have hvdiff_base_pos : 0 < vdiff_base := by
    dsimp only [vdiff_base]
    rw [norm_pos_iff]
    refine mul_ne_zero (pow_ne_zero 2 hr1_ne) (sub_ne_zero.mpr ?_)
    intro hinv
    have hh1 : hKernel L ξ1 δ κ0 = hKernel L ξ1 ε κ0 := inv_injective hinv
    rw [show ξ1 = ξ₀ - 2 * δ from hξ1_eq] at hh1
    exact hh_δ_ne_ε hh1
  set S_bound : ℝ :=
    max 1
      (max K_bound
        (max (4 * ‖h_dne_N‖ * ‖s0‖)
          (max (4 * err_phi0 / ‖phi0_base‖)
            (max (4 * ‖r10 ^ 2‖ * (‖(hKernel L ξ1 δ κ0)⁻¹‖ + ‖(hKernel L ξ1 ε κ0)⁻¹‖) *
                ‖M10‖ / vdiff_base)
              (4 * ‖M10‖)))))
  let a : ℝ := min (a₀ / 2) (1 / (4 * S_bound + 4))
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  have ha_norm_pos : 0 < ‖(a : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    exact ha_pos
  have ha_norm_lt : ‖(a : ℂ)‖ < a₀ := by
    rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ha_le_inv : a ≤ 1 / (4 * S_bound + 4) := min_le_right _ _
  have ha_mul_lt : ∀ X : ℝ, 0 ≤ X → X ≤ S_bound → a * X < 1 / 4 := by
    intro X hX0 hXS
    calc a * X ≤ (1 / (4 * S_bound + 4)) * S_bound :=
          mul_le_mul ha_le_inv hXS hX0 (by positivity)
      _ < 1 / 4 := by
          rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
  obtain ⟨_, _, hdet_all⟩ := hsmall (a : ℂ) ha_norm_pos ha_norm_lt
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (a : ℂ)
  have hA : A.transpose = A := by ext i j; rfl
  have hM_le_S : ∀ Mval : ℂ, ‖Mval‖ ≤ K_bound → ‖(a : ℂ) * Mval‖ < 1 / 4 := by
    intro Mval hMle
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    exact ha_mul_lt ‖Mval‖ (norm_nonneg _)
      (le_trans hMle (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hden_ge : ∀ Mval : ℂ, ‖Mval‖ ≤ K_bound → 3 / 4 ≤ ‖1 + (a : ℂ) * Mval‖ := by
    intro Mval hMle
    have hlt := hM_le_S Mval hMle
    have h1 : 1 - ‖(a : ℂ) * Mval‖ ≤ ‖1 + (a : ℂ) * Mval‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-((a : ℂ) * Mval))
      simpa [sub_neg_eq_add, norm_neg, norm_one] using this
    linarith
  have hK00_eval : ∀ (n' m' l' : ℤ),
      ((1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l')⁻¹ * A) 0 0 =
        (a : ℂ) / (1 + (a : ℂ) * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l' 0 0) := by
    intro n' m' l'
    set B := 1 + A * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l'
    have hmul_id : B 0 0 * B⁻¹ 0 0 = 1 := by
      have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv B (hdet_all n' m' l')) 0) 0
      simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] using h1
    have hB00_eq : B 0 0 = 1 + (a : ℂ) * solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l' 0 0 := by
      simp only [B, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_one,
        Matrix.of_apply, A]
    have hinv00 : B⁻¹ 0 0 = (B 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hmul_id
    simp only [Matrix.mul_apply, Fin.sum_univ_one, hinv00, hB00_eq, Matrix.of_apply, A]
    ring
  have hv_ne_of : ∀ (n' m' l' : ℤ) (α : ℂ),
      ‖solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l' 0 0‖ ≤ K_bound →
      ‖solitonVecR L ξ₀ δ ε ν κ ρ₀ n' m' l' 0 ^ 2 /
        hKernel L (ckpParam ξ₀ δ ε ν n' m' l') α κ0‖ ≤ K_bound →
      solitonV L ξ₀ δ ε ν κ ρ₀ A α n' m' l' ≠ 0 := by
    intro n' m' l' α hMb hrb
    set Mv := solitonCauchyMatrix L ξ₀ δ ε ν κ ρ₀ n' m' l' 0 0
    set rv := solitonVecR L ξ₀ δ ε ν κ ρ₀ n' m' l' 0
    set hv := hKernel L (ckpParam ξ₀ δ ε ν n' m' l') α κ0
    have hdg := hden_ge Mv hMb
    have hnum := hM_le_S (rv ^ 2 / hv) hrb
    have hval : solitonV L ξ₀ δ ε ν κ ρ₀ A α n' m' l' =
        1 - ((a : ℂ) * (rv ^ 2 / hv)) / (1 + (a : ℂ) * Mv) := by
      simp only [solitonV_def, Fin.sum_univ_one, hK00_eval n' m' l']
      change 1 - rv * hv⁻¹ * ((a : ℂ) / (1 + (a : ℂ) * Mv)) * rv =
        1 - ((a : ℂ) * (rv ^ 2 / hv)) / (1 + (a : ℂ) * Mv)
      ring
    have hflt : ‖((a : ℂ) * (rv ^ 2 / hv)) / (1 + (a : ℂ) * Mv)‖ < 1 / 2 := by
      rw [norm_div, div_lt_iff₀ (by linarith)]
      linarith
    intro hz
    rw [hval] at hz
    have h1 : ((a : ℂ) * (rv ^ 2 / hv)) / (1 + (a : ℂ) * Mv) = 1 := by linear_combination -hz
    rw [h1, norm_one] at hflt
    linarith
  have hM00_le : ‖M00‖ ≤ K_bound :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM10_le : ‖M10‖ ≤ K_bound :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM01_le : ‖M01‖ ≤ K_bound :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hM11_le : ‖M11‖ ≤ K_bound :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hv_d_N_ne : solitonV L ξ₀ δ ε ν κ ρ₀ A δ 1 0 0 ≠ 0 :=
    hv_ne_of 1 0 0 δ hM10_le
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hv_e_M_ne : solitonV L ξ₀ δ ε ν κ ρ₀ A ε 0 1 0 ≠ 0 :=
    hv_ne_of 0 1 0 ε hM01_le
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hv_e_N_ne : solitonV L ξ₀ δ ε ν κ ρ₀ A ε 1 0 0 ≠ 0 :=
    hv_ne_of 1 0 0 ε hM10_le
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hv_e_NM_ne : solitonV L ξ₀ δ ε ν κ ρ₀ A ε 1 1 0 ≠ 0 :=
    hv_ne_of 1 1 0 ε hM11_le
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hL_first := soliton_laxTriplet_first_eq L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A hA 0 0 0
    hδ h2δ hε h2ε hεδ hενδ hκ₀ hκ₀δ hκ₀nδ hκ₀ε hκ₀nε
    hξ hξδ hξ2δ hξε hξ2ε hξδε hξ2δε hξ2δ2ε
    hκ_i hκδ_i hκnδ_i hκε_i hκnε_i hκκ_i hκ₀κ_i
    hξκ₀ hξδκ₀ hξ2δκ₀ hξεκ₀ hξ2εκ₀ hξ2δεκ₀ hξ2δ2εκ₀
    hξκ_i hξδκ_i hξ2δκ_i hξεκ_i hξ2εκ_i hξ2δεκ_i hξ2δ2εκ_i
    (hdet_all 0 0 0) (hdet_all 1 0 0) (hdet_all 0 1 0) (hdet_all 1 1 0)
    hv_d_N_ne hv_e_M_ne hv_e_NM_ne
  dsimp only at hL_first
  simp only [zero_add] at hL_first
  have hs_small : ‖h_dne_N * solitonS L ξ₀ δ ε ν κ ρ₀ A (-ε) δ 1 0 0‖ < 1 := by
    have hS10 : solitonS L ξ₀ δ ε ν κ ρ₀ A (-ε) δ 1 0 0 =
        ((a : ℂ) * s0) / (1 + (a : ℂ) * M10) := by
      simp only [solitonS_def, Fin.sum_univ_one, hK00_eval 1 0 0]
      change r10 * (hKernel L ξ1 (-ε) κ0)⁻¹ * ((a : ℂ) / (1 + (a : ℂ) * M10)) *
          (hKernel L ξ1 δ κ0)⁻¹ * r10 =
        ((a : ℂ) * (r10 ^ 2 / (hKernel L ξ1 (-ε) κ0 * hKernel L ξ1 δ κ0))) / (1 + (a : ℂ) * M10)
      ring
    have hdg := hden_ge M10 hM10_le
    have hprod_lt : ‖(a : ℂ) * (h_dne_N * s0)‖ < 1 / 2 := by
      have h4_le : 4 * ‖h_dne_N‖ * ‖s0‖ ≤ S_bound :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      have hlt := ha_mul_lt (4 * ‖h_dne_N‖ * ‖s0‖) (by positivity) h4_le
      linarith
    have hhs_eq : h_dne_N * solitonS L ξ₀ δ ε ν κ ρ₀ A (-ε) δ 1 0 0 =
        ((a : ℂ) * (h_dne_N * s0)) / (1 + (a : ℂ) * M10) := by
      rw [hS10]; ring
    rw [hhs_eq, norm_div, div_lt_one (by linarith)]
    linarith
  have h1s_ne :
      1 - hKernel L (ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ) δ (-ε) *
        solitonS L ξ₀ δ ε ν κ ρ₀ A (-ε) δ 1 0 0 ≠ 0 := by
    intro hz
    have hnorm : ‖h_dne_N * solitonS L ξ₀ δ ε ν κ ρ₀ A (-ε) δ 1 0 0‖ = 1 := by
      have heq : h_dne_N * solitonS L ξ₀ δ ε ν κ ρ₀ A (-ε) δ 1 0 0 = 1 := by
        simpa only [h_dne_N, hξ0_eq] using (sub_eq_zero.mp hz).symm
      rw [heq, norm_one]
    linarith
  have hphi_sum_ne :
      solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A 0 0 0 +
        solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A 1 0 0 ≠ 0 := by
    have h0_eq : solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A 0 0 0 =
        lamePhi L ξ₀ κ₀ - ((a : ℂ) * (r00 * c00)) / (1 + (a : ℂ) * M00) := by
      have hp := solitonPhi_eq_bilinear L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A 0 0 0
      dsimp only at hp
      have hpwf0 : solitonPWF L δ ε ν κ₀ ρ₀_k 0 0 0 = 1 := by simp [solitonPWF_def, ρ₀_k]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hK00_eval 0 0 0, hξ0_eq, hpwf0,
        one_mul] at hp
      rw [hp]
      change lamePhi L ξ₀ κ₀ - r00 * (((a : ℂ) / (1 + (a : ℂ) * M00)) * c00) =
        lamePhi L ξ₀ κ₀ - ((a : ℂ) * (r00 * c00)) / (1 + (a : ℂ) * M00)
      ring
    have h1_eq : solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A 1 0 0 =
        ckpLeftFactor L δ κ₀ * lamePhi L (ξ₀ - 2 * δ) κ₀ -
          ((a : ℂ) * (r10 * c10)) / (1 + (a : ℂ) * M10) := by
      have hp := solitonPhi_eq_bilinear L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A 1 0 0
      dsimp only at hp
      have hpwf1 : solitonPWF L δ ε ν κ₀ ρ₀_k 1 0 0 = ckpLeftFactor L δ κ₀ := by
        simp [solitonPWF_def, ρ₀_k]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hK00_eval 1 0 0, hpwf1] at hp
      rw [show ckpParam ξ₀ δ ε ν 1 0 0 = ξ₀ - 2 * δ from hξ1_eq] at hp
      rw [hp]
      change ckpLeftFactor L δ κ₀ * lamePhi L (ξ₀ - 2 * δ) κ₀ -
          r10 * (((a : ℂ) / (1 + (a : ℂ) * M10)) *
            (ckpLeftFactor L δ κ₀ * lamePhi L (ξ₀ - 2 * δ) (κ₀ + κ 0) *
              solitonPWF L δ ε ν (κ 0) (ρ₀ 0) 1 0 0)) =
        ckpLeftFactor L δ κ₀ * lamePhi L (ξ₀ - 2 * δ) κ₀ -
          ((a : ℂ) * (r10 * c10)) / (1 + (a : ℂ) * M10)
      ring
    have hdg0 := hden_ge M00 hM00_le
    have hdg1 := hden_ge M10 hM10_le
    have hphi_pos : 0 < ‖phi0_base‖ := norm_pos_iff.mpr hphi_sum_0_ne
    have h4_le : 4 * err_phi0 / ‖phi0_base‖ ≤ S_bound :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hmul_lt := ha_mul_lt (4 * err_phi0 / ‖phi0_base‖) (by positivity) h4_le
    have herr_lt : ‖((a : ℂ) * (r00 * c00)) / (1 + (a : ℂ) * M00) +
        ((a : ℂ) * (r10 * c10)) / (1 + (a : ℂ) * M10)‖ < ‖phi0_base‖ := by
      have ht1 : ‖((a : ℂ) * (r00 * c00)) / (1 + (a : ℂ) * M00)‖ * (3 / 4) ≤
          a * ‖r00 * c00‖ := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
        calc (a * ‖r00 * c00‖ / ‖1 + (a : ℂ) * M00‖) * (3 / 4)
            ≤ (a * ‖r00 * c00‖ / (3 / 4)) * (3 / 4) := by
              gcongr
          _ = a * ‖r00 * c00‖ := by ring
      have ht2 : ‖((a : ℂ) * (r10 * c10)) / (1 + (a : ℂ) * M10)‖ * (3 / 4) ≤
          a * ‖r10 * c10‖ := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
        calc (a * ‖r10 * c10‖ / ‖1 + (a : ℂ) * M10‖) * (3 / 4)
            ≤ (a * ‖r10 * c10‖ / (3 / 4)) * (3 / 4) := by
              gcongr
          _ = a * ‖r10 * c10‖ := by ring
      have htri := norm_add_le
        (((a : ℂ) * (r00 * c00)) / (1 + (a : ℂ) * M00))
        (((a : ℂ) * (r10 * c10)) / (1 + (a : ℂ) * M10))
      have hmul4 : a * err_phi0 < (1 / 4) * ‖phi0_base‖ := by
        have := mul_lt_mul_of_pos_right hmul_lt hphi_pos
        have h1 : a * (4 * err_phi0 / ‖phi0_base‖) * ‖phi0_base‖ = 4 * (a * err_phi0) := by
          field_simp [hphi_pos.ne']
        linarith
      linarith
    intro hz
    rw [h0_eq, h1_eq] at hz
    have heq : phi0_base =
        ((a : ℂ) * (r00 * c00)) / (1 + (a : ℂ) * M00) +
          ((a : ℂ) * (r10 * c10)) / (1 + (a : ℂ) * M10) := by
      dsimp only [phi0_base]
      linear_combination hz
    rw [← heq] at herr_lt
    exact lt_irrefl _ herr_lt
  have hv_d_ne_e :
      solitonV L ξ₀ δ ε ν κ ρ₀ A δ 1 0 0 ≠ solitonV L ξ₀ δ ε ν κ ρ₀ A ε 1 0 0 := by
    have hv_d_eq : solitonV L ξ₀ δ ε ν κ ρ₀ A δ 1 0 0 =
        1 - ((a : ℂ) * (r10 ^ 2 * (hKernel L ξ1 δ κ0)⁻¹)) / (1 + (a : ℂ) * M10) := by
      simp only [solitonV_def, Fin.sum_univ_one, hK00_eval 1 0 0]
      change 1 - r10 * (hKernel L ξ1 δ κ0)⁻¹ * ((a : ℂ) / (1 + (a : ℂ) * M10)) * r10 =
        1 - ((a : ℂ) * (r10 ^ 2 * (hKernel L ξ1 δ κ0)⁻¹)) / (1 + (a : ℂ) * M10)
      ring
    have hv_e_eq : solitonV L ξ₀ δ ε ν κ ρ₀ A ε 1 0 0 =
        1 - ((a : ℂ) * (r10 ^ 2 * (hKernel L ξ1 ε κ0)⁻¹)) / (1 + (a : ℂ) * M10) := by
      simp only [solitonV_def, Fin.sum_univ_one, hK00_eval 1 0 0]
      change 1 - r10 * (hKernel L ξ1 ε κ0)⁻¹ * ((a : ℂ) / (1 + (a : ℂ) * M10)) * r10 =
        1 - ((a : ℂ) * (r10 ^ 2 * (hKernel L ξ1 ε κ0)⁻¹)) / (1 + (a : ℂ) * M10)
      ring
    have hden10 : 1 + (a : ℂ) * M10 ≠ 0 := by
      have hdg := hden_ge M10 hM10_le
      intro hz; rw [hz, norm_zero] at hdg; linarith
    intro heq
    rw [hv_d_eq, hv_e_eq] at heq
    have hdiff : ((a : ℂ) * (r10 ^ 2 * ((hKernel L ξ1 δ κ0)⁻¹ - (hKernel L ξ1 ε κ0)⁻¹))) /
        (1 + (a : ℂ) * M10) = 0 := by
      linear_combination heq.symm
    have hnum0 := (div_eq_zero_iff.mp hdiff).resolve_right hden10
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hbase0 : r10 ^ 2 * ((hKernel L ξ1 δ κ0)⁻¹ - (hKernel L ξ1 ε κ0)⁻¹) = 0 :=
      (mul_eq_zero.mp hnum0).resolve_left ha_ne
    dsimp only [vdiff_base] at hvdiff_base_pos
    rw [hbase0, norm_zero] at hvdiff_base_pos
    exact lt_irrefl 0 hvdiff_base_pos
  refine ⟨a, ha_pos, hdet_all, hv_d_N_ne, hv_e_M_ne, hv_e_N_ne, hv_e_NM_ne, hL_first, ?_⟩
  intro hPrinted
  simp only [zero_add] at hPrinted
  have hcancel := hPrinted.symm.trans hL_first
  have heq_term :
      (1 - hKernel L (ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ) δ (-ε) *
          solitonS L ξ₀ δ ε ν κ ρ₀ A (-ε) δ 1 0 0) *
        (solitonV L ξ₀ δ ε ν κ ρ₀ A ε 1 1 0 / solitonV L ξ₀ δ ε ν κ ρ₀ A ε 1 0 0) *
        (solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A 0 0 0 +
          solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A 1 0 0) =
      (1 - hKernel L (ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ) δ (-ε) *
          solitonS L ξ₀ δ ε ν κ ρ₀ A (-ε) δ 1 0 0) *
        (solitonV L ξ₀ δ ε ν κ ρ₀ A ε 1 1 0 / solitonV L ξ₀ δ ε ν κ ρ₀ A δ 1 0 0) *
        (solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A 0 0 0 +
          solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A 1 0 0) := by
    linear_combination hcancel
  have hfac1 :
      (1 - hKernel L (ckpParam ξ₀ δ ε ν 0 0 0 - 2 * δ) δ (-ε) *
          solitonS L ξ₀ δ ε ν κ ρ₀ A (-ε) δ 1 0 0) *
        (solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A 0 0 0 +
          solitonPhi L ξ₀ δ ε ν κ₀ ρ₀_k κ ρ₀ A 1 0 0) ≠ 0 :=
    mul_ne_zero h1s_ne hphi_sum_ne
  have hratio_eq :
      solitonV L ξ₀ δ ε ν κ ρ₀ A ε 1 1 0 / solitonV L ξ₀ δ ε ν κ ρ₀ A ε 1 0 0 =
        solitonV L ξ₀ δ ε ν κ ρ₀ A ε 1 1 0 / solitonV L ξ₀ δ ε ν κ ρ₀ A δ 1 0 0 := by
    apply mul_left_cancel₀ hfac1
    linear_combination heq_term
  have hinv_eq :
      (solitonV L ξ₀ δ ε ν κ ρ₀ A ε 1 0 0)⁻¹ =
        (solitonV L ξ₀ δ ε ν κ ρ₀ A δ 1 0 0)⁻¹ := by
    apply mul_left_cancel₀ hv_e_NM_ne
    simpa only [div_eq_mul_inv] using hratio_eq
  exact hv_d_ne_e (inv_injective hinv_eq).symm

end Papers.arxiv_2511_18300

end
