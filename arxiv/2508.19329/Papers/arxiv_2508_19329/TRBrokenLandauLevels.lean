module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Gioia, Anton A. Burkov, Taylor L.
   Hughes, "No-go theorem for single time-reversal invariant symmetry-protected Dirac fermions
   in 3+1d", arXiv:2508.19329 (v1), https://arxiv.org/abs/2508.19329. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19329.TRBrokenConverse

/-!
# Appendix B Lowest-Landau-Level Eigenspinors and Screw-Rotation Chiral Anomaly

Formalization of Appendix B.4 (`sec:nonsymchiralanomaly`, `arxiv.tex:1608–1668`) of
`arXiv:2508.19329v1` under standard Lean axioms:

1. Axis mass matrix `hAxisMass` (`arxiv.tex:1613–1614`) and its commutation with the non-symmorphic
   screw unitary `c2zScrew`.
2. Lowest-Landau-level eigenspinors `u1Minus`, `u2Minus` (`arxiv.tex:1627–1643`): disproof of the
   negative published radicand `-2 + √2 < 0` and of the published `C₂^z` eigenvalue
   `-e^{i k_z / 2}`, together with the repaired unit normalization `1 / (2 √(2 - √2))`, exact
   `C₂^z` eigenvalues `∓ i e^{i k_z / 2}` (which exchange under `k_z ↦ k_z + 2π`), and exact
   `H_axis` eigenvalues and expectation values `± cos(k_z / 2)`.
3. Non-symmorphic screw-charge chiral anomaly (`arxiv.tex:1649–1663`): `ΔQ_c = 1` (nontrivial mod
   `2`) while lattice momentum shifts by a reciprocal lattice vector `ΔP = 2π / ã`.
-/

public section

namespace Papers.arxiv_2508_19329

open Complex Matrix
open scoped Kronecker Matrix

/-! ## 1. Repaired Lowest-Landau-Level Eigenspinors (`arxiv.tex:1627–1639`) -/

/-- The published radicand `-2 + √2` in Eqs. (1627) and (1633) is strictly negative. -/
theorem appB_radicand_neg : -2 + Real.sqrt 2 < 0 := by
  have h : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
  linarith

/-- No real number squares to the published radicand `-2 + √2`. -/
theorem appB_no_real_sqrt : ¬ ∃ r : ℝ, r ^ 2 = -2 + Real.sqrt 2 := by
  rintro ⟨r, hr⟩
  linarith [sq_nonneg r, appB_radicand_neg]

/-- Repaired radicand `2 - √2 > 0` yielding unit-normalized lowest-Landau-level spinors. -/
private theorem appB_repaired_radicand_pos : 0 < 2 - Real.sqrt 2 := by linarith [appB_radicand_neg]

/-- Repaired normalization constant `1 / (2 √(2 - √2))` for the Appendix B LLL spinors. -/
noncomputable def appBNorm : ℝ := 1 / (2 * Real.sqrt (2 - Real.sqrt 2))

theorem appBNorm_def : appBNorm = 1 / (2 * Real.sqrt (2 - Real.sqrt 2)) := (rfl)

theorem appBNorm_pos : 0 < appBNorm :=
  div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.mpr appB_repaired_radicand_pos))

/-- Unnormalized Appendix B LLL spinor family parameterized by sign `s ∈ {+1, -1}`. -/
noncomputable def uVec (s kz : ℝ) : Fin 4 → ℂ :=
  ![(s : ℂ) * ((-1 + Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-(I * kz / 2)),
    (s : ℂ) * Complex.exp (-(I * kz / 2)), ((1 - Real.sqrt 2 : ℝ) : ℂ), 1]

theorem uVec_def (s kz : ℝ) :
    uVec s kz =
      ![(s : ℂ) * ((-1 + Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-(I * kz / 2)),
        (s : ℂ) * Complex.exp (-(I * kz / 2)), ((1 - Real.sqrt 2 : ℝ) : ℂ), 1] := (rfl)

/-- Unit-normalized lowest-Landau-level eigenspinor `|u₁⁻⟩` (repaired normalization). -/
noncomputable def u1Minus (kz : ℝ) : Fin 4 → ℂ := (appBNorm : ℂ) • uVec 1 kz

theorem u1Minus_def (kz : ℝ) : u1Minus kz = (appBNorm : ℂ) • uVec 1 kz := (rfl)

/-- Unit-normalized lowest-Landau-level eigenspinor `|u₂⁻⟩` (repaired normalization). -/
noncomputable def u2Minus (kz : ℝ) : Fin 4 → ℂ := (appBNorm : ℂ) • uVec (-1) kz

theorem u2Minus_def (kz : ℝ) : u2Minus kz = (appBNorm : ℂ) • uVec (-1) kz := (rfl)

private theorem star_exp_mul_exp (kz : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-(I * kz / 2))) * Complex.exp (-(I * kz / 2)) = 1 := by
  rw [← Complex.exp_conj, map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat, ← Complex.exp_add,
    show -((-I) * (kz : ℂ) / 2) + -(I * (kz : ℂ) / 2) = 0 by ring, Complex.exp_zero]

private theorem uVec_norm {s : ℝ} (hs : s ^ 2 = 1) (kz : ℝ) :
    (appBNorm : ℂ) ^ 2 * (star (uVec s kz) ⬝ᵥ uVec s kz) = 1 := by
  have hpos := appB_repaired_radicand_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : Real.sqrt (2 - Real.sqrt 2) ^ 2 = 2 - Real.sqrt 2 := Real.sq_sqrt hpos.le
  have hre : appBNorm ^ 2 * ((-1 + Real.sqrt 2) ^ 2 + 1 + (1 - Real.sqrt 2) ^ 2 + 1) = 1 := by
    dsimp [appBNorm]
    rw [show (-1 + Real.sqrt 2) ^ 2 + 1 + (1 - Real.sqrt 2) ^ 2 + 1 =
      4 * (2 - Real.sqrt 2) by nlinarith [hsq2], div_pow, one_pow, mul_pow, hsq]
    field_simp [hpos.ne']; ring
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hdot : star (uVec s kz) ⬝ᵥ uVec s kz =
      (((-1 + Real.sqrt 2) ^ 2 + 1 + (1 - Real.sqrt 2) ^ 2 + 1 : ℝ) : ℂ) := by
    simp only [uVec, dotProduct, Pi.star_apply, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_one, Complex.star_def, map_mul, map_one,
      Complex.conj_ofReal]
    calc _ = (s : ℂ) ^ 2 * (((-1 + Real.sqrt 2 : ℝ) : ℂ) ^ 2 + 1) *
          ((starRingEnd ℂ) (Complex.exp (-(I * kz / 2))) * Complex.exp (-(I * kz / 2))) +
          (((1 - Real.sqrt 2 : ℝ) : ℂ) ^ 2 + 1) := by ring
      _ = _ := by rw [hsC, one_mul, star_exp_mul_exp kz, mul_one]; push_cast; ring
  rw [hdot]; exact_mod_cast hre

theorem u1Minus_norm (kz : ℝ) : star (u1Minus kz) ⬝ᵥ u1Minus kz = 1 := by
  simp only [u1Minus, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal]
  rw [← mul_assoc, ← sq]; exact uVec_norm (by norm_num) kz

theorem u2Minus_norm (kz : ℝ) : star (u2Minus kz) ⬝ᵥ u2Minus kz = 1 := by
  simp only [u2Minus, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal]
  rw [← mul_assoc, ← sq]; exact uVec_norm (by norm_num) kz

theorem u1Minus_u2Minus_orthogonal (kz : ℝ) : star (u1Minus kz) ⬝ᵥ u2Minus kz = 0 := by
  suffices h : star (uVec 1 kz) ⬝ᵥ uVec (-1) kz = 0 by
    simp only [u1Minus, u2Minus, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul,
      h, mul_zero]
  simp only [uVec, dotProduct, Pi.star_apply, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_one, Complex.star_def, map_mul, map_one,
    Complex.conj_ofReal, Complex.ofReal_one, Complex.ofReal_neg]
  calc _ = -((((-1 + Real.sqrt 2 : ℝ) : ℂ) ^ 2 + 1) *
        ((starRingEnd ℂ) (Complex.exp (-(I * kz / 2))) * Complex.exp (-(I * kz / 2)))) +
        (((1 - Real.sqrt 2 : ℝ) : ℂ) ^ 2 + 1) := by ring
    _ = 0 := by rw [star_exp_mul_exp kz, mul_one]; push_cast; ring

/-- Shifting `k_z` by `2π` exchanges the two lowest-Landau-level eigenspinors
(`arxiv.tex:1640`, double Brillouin-zone winding). -/
theorem u1Minus_add_two_pi (kz : ℝ) : u1Minus (kz + 2 * Real.pi) = u2Minus kz := by
  have hexp : Complex.exp (-(I * ((kz : ℂ) + 2 * (Real.pi : ℂ)) / 2)) =
      -Complex.exp (-(I * (kz : ℂ) / 2)) := by
    rw [show -(I * ((kz : ℂ) + 2 * (Real.pi : ℂ)) / 2) =
      -(I * (kz : ℂ) / 2) + -((Real.pi : ℂ) * I) by ring,
      Complex.exp_add, show Complex.exp (-((Real.pi : ℂ) * I)) = -1 by
        rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num]
    ring
  ext i
  fin_cases i <;>
    (dsimp only [u1Minus, u2Minus, uVec, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one,
        Complex.ofReal_neg, hexp]; ring_nf)

theorem u2Minus_add_two_pi (kz : ℝ) : u2Minus (kz + 2 * Real.pi) = u1Minus kz := by
  have hexp : Complex.exp (-(I * ((kz : ℂ) + 2 * (Real.pi : ℂ)) / 2)) =
      -Complex.exp (-(I * (kz : ℂ) / 2)) := by
    rw [show -(I * ((kz : ℂ) + 2 * (Real.pi : ℂ)) / 2) =
      -(I * (kz : ℂ) / 2) + -((Real.pi : ℂ) * I) by ring,
      Complex.exp_add, show Complex.exp (-((Real.pi : ℂ) * I)) = -1 by
        rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num]
    ring
  ext i
  fin_cases i <;>
    (dsimp only [u1Minus, u2Minus, uVec, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one,
        Complex.ofReal_neg, hexp]; ring_nf)

/-! ## 2. Screw-Rotation Eigenvalues and `H_axis` Dispersions (`arxiv.tex:1613–1643`) -/

private theorem c2zScrew_uVec {s : ℝ} (hs : s ^ 2 = 1) (kz : ℝ) :
    (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ uVec s kz =
      (-(s : ℂ) * I * Complex.exp (I * kz / 2)) • uVec s kz := by
  have hexp : Complex.exp (I * kz) * Complex.exp (-(I * kz / 2)) = Complex.exp (I * kz / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexpPM : Complex.exp (I * kz / 2) * Complex.exp (-(I * kz / 2)) = 1 := by
    rw [← Complex.exp_add, show I * (kz : ℂ) / 2 + -(I * (kz : ℂ) / 2) = 0 by ring,
      Complex.exp_zero]
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  rw [c2zScrew_coe, Matrix.smul_mulVec, uVec, kron4_mulVec_cons]
  ext i; fin_cases i <;>
    (rw [screwT_def, pauliZ_eq_of]; dsimp; push_cast)
  · calc
      _ = (s : ℂ) ^ 2 * I * (1 - (Real.sqrt 2 : ℂ)) *
            (Complex.exp (I * kz / 2) * Complex.exp (-(I * kz / 2))) := by
        rw [hsC, hexpPM]; ring
      _ = _ := by ring
  · calc
      _ = -(s : ℂ) ^ 2 * I * (Complex.exp (I * kz / 2) * Complex.exp (-(I * kz / 2))) := by
        rw [hsC, hexpPM]; ring
      _ = _ := by ring
  · calc
      _ = I * (s : ℂ) * (-1 + (Real.sqrt 2 : ℂ)) *
            (Complex.exp (I * kz) * Complex.exp (-(I * kz / 2))) := by ring
      _ = _ := by rw [hexp]; ring
  · calc
      _ = -I * (s : ℂ) * (Complex.exp (I * kz) * Complex.exp (-(I * kz / 2))) := by ring
      _ = _ := by rw [hexp]; ring

/-- `|u₁⁻⟩` has exact `C₂^z` eigenvalue `-i e^{i k_z / 2}` (correcting the missing factor `i` in
`arxiv.tex:1640`). -/
theorem c2zScrew_u1Minus (kz : ℝ) :
    (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ u1Minus kz =
      (-I * Complex.exp (I * kz / 2)) • u1Minus kz := by
  simp only [u1Minus, mulVec_smul]; rw [c2zScrew_uVec (by norm_num), smul_comm]; simp

/-- `|u₂⁻⟩` has exact `C₂^z` eigenvalue `+i e^{i k_z / 2}`. -/
theorem c2zScrew_u2Minus (kz : ℝ) :
    (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ u2Minus kz =
      (I * Complex.exp (I * kz / 2)) • u2Minus kz := by
  simp only [u2Minus, mulVec_smul]; rw [c2zScrew_uVec (by norm_num), smul_comm]; simp

/-- Counterexample to the published `C₂^z` eigenvalue `-e^{i k_z / 2}` in `arxiv.tex:1640`. -/
theorem c2zScrew_u1Minus_ne_paper_eigenvalue (kz : ℝ) :
    (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ u1Minus kz ≠
      (-Complex.exp (I * kz / 2)) • u1Minus kz := by
  rw [c2zScrew_u1Minus]; intro h
  have h3 := congrFun h 3
  have hu3 : uVec 1 kz 3 = 1 := (rfl)
  simp only [u1Minus, Pi.smul_apply, smul_eq_mul, hu3, mul_one] at h3
  have hn : (appBNorm : ℂ) ≠ 0 := by exact_mod_cast appBNorm_pos.ne'
  have h4 := mul_right_cancel₀ hn (by linear_combination h3 :
    (-I * Complex.exp (I * kz / 2)) * (appBNorm : ℂ) =
      (-Complex.exp (I * kz / 2)) * (appBNorm : ℂ))
  have h5 : (-I : ℂ) = -1 :=
    mul_right_cancel₀ (Complex.exp_ne_zero (I * kz / 2)) (by linear_combination h4)
  have hI := congrArg Complex.im h5; norm_num at hI

/-- Axis mass matrix `H_axis(0, 0, k_z)` from `arxiv.tex:1613–1614` (at `ã = 1`). -/
noncomputable def hAxisMass (kz : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  -((1 + Real.cos kz) / 2 : ℝ) • kron4 pauliX pauliZ -
    ((Real.sin kz / 2 : ℝ) : ℂ) • kron4 pauliY pauliZ

theorem hAxisMass_def (kz : ℝ) :
    hAxisMass kz =
      -((1 + Real.cos kz) / 2 : ℝ) • kron4 pauliX pauliZ -
        ((Real.sin kz / 2 : ℝ) : ℂ) • kron4 pauliY pauliZ := (rfl)

theorem hAxisMass_comm_c2zScrew (kz : ℝ) :
    hAxisMass kz * (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ) =
      (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ) * hAxisMass kz := by
  have hZ : pauliZ * pauliZ * pauliZ = pauliZ := by rw [pauliZ_sq, pauliI_eq_one, one_mul]
  have hX' : screwT kz * (((-(1 + Real.cos kz) / 2 : ℝ) : ℂ) • pauliX +
      ((-(Real.sin kz / 2) : ℝ) : ℂ) • pauliY) * star (screwT kz) =
      ((-(1 + Real.cos kz) / 2 : ℝ) : ℂ) • pauliX +
      ((-(Real.sin kz / 2) : ℝ) : ℂ) • pauliY := by
    rw [screwT_conj_xy]; congr 1
    · congr 1; exact_mod_cast (by nlinarith [Real.sin_sq_add_cos_sq kz] :
        (-(1 + Real.cos kz) / 2) * Real.cos kz + (-(Real.sin kz / 2)) * Real.sin kz =
          -(1 + Real.cos kz) / 2)
    · congr 1; exact_mod_cast (by ring :
        (-(1 + Real.cos kz) / 2) * Real.sin kz - (-(Real.sin kz / 2)) * Real.cos kz =
          -(Real.sin kz / 2))
  have hAx : hAxisMass kz = kron4 (((-(1 + Real.cos kz) / 2 : ℝ) : ℂ) • pauliX +
      ((-(Real.sin kz / 2) : ℝ) : ℂ) • pauliY) pauliZ := by
    rw [hAxisMass, kron4_add_left, kron4_smul_left, kron4_smul_left, sub_eq_add_neg]; congr 1
    · ext a b; simp [Complex.ofReal_neg, Complex.ofReal_div]; ring
    · rw [Complex.ofReal_neg, neg_smul]
  have hconj : (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ) * hAxisMass kz *
      star (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ) = hAxisMass kz := by
    rw [hAx, c2zScrew_conj_kron4, hZ, hX']
  calc hAxisMass kz * (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ)
      = ((c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ) * hAxisMass kz *
          star (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ)) *
            (c2zScrew kz : Matrix (Fin 4) (Fin 4) ℂ) := by rw [hconj]
    _ = _ := by
        simp only [mul_assoc]; rw [mem_unitaryGroup_iff'.mp (c2zScrew kz).2, mul_one]

private theorem hAxisMass_half_angle (kz : ℝ) :
    (-((1 + Real.cos kz) / 2 : ℝ) : ℂ) + I * (Real.sin kz / 2 : ℂ) =
      -(Real.cos (kz / 2) : ℂ) * Complex.exp (-(I * kz / 2)) ∧
    (-((1 + Real.cos kz) / 2 : ℝ) : ℂ) - I * (Real.sin kz / 2 : ℂ) =
      -(Real.cos (kz / 2) : ℂ) * Complex.exp (I * kz / 2) := by
  have hc : Real.cos kz = 2 * Real.cos (kz / 2) ^ 2 - 1 := by
    simpa [show 2 * (kz / 2) = kz by ring] using Real.cos_two_mul (kz / 2)
  have hs : Real.sin kz = 2 * Real.sin (kz / 2) * Real.cos (kz / 2) := by
    simpa [show 2 * (kz / 2) = kz by ring] using Real.sin_two_mul (kz / 2)
  have hexpP : Complex.exp (I * kz / 2) =
      (Real.cos (kz / 2) : ℂ) + (Real.sin (kz / 2) : ℂ) * I := by
    rw [show I * (kz : ℂ) / 2 = ((kz / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]; simp
  have hexpM : Complex.exp (-(I * kz / 2)) =
      (Real.cos (kz / 2) : ℂ) - (Real.sin (kz / 2) : ℂ) * I := by
    rw [show -(I * (kz : ℂ) / 2) = ((-(kz / 2) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  rw [hexpP, hexpM, hc, hs]
  constructor <;> push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

private theorem hAxisMass_uVec {s : ℝ} (hs : s ^ 2 = 1) (kz : ℝ) :
    hAxisMass kz *ᵥ uVec s kz = ((s * Real.cos (kz / 2) : ℝ) : ℂ) • uVec s kz := by
  obtain ⟨hM, hP⟩ := hAxisMass_half_angle kz
  push_cast at hM hP
  have hexpPM : Complex.exp (I * kz / 2) * Complex.exp (-(I * kz / 2)) = 1 := by
    rw [← Complex.exp_add, show I * (kz : ℂ) / 2 + -(I * (kz : ℂ) / 2) = 0 by ring,
      Complex.exp_zero]
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  rw [hAxisMass, sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, uVec,
    kron4_mulVec_cons, kron4_mulVec_cons]
  ext i; fin_cases i <;>
    (rw [pauliX_eq_of, pauliY_eq_of, pauliZ_eq_of]; dsimp; push_cast)
  · calc
      _ = (-((1 + Complex.cos ↑kz) / 2) + I * (Complex.sin ↑kz / 2)) * (1 - ↑√2) := by ring
      _ = (-Complex.cos (↑kz / 2) * Complex.exp (-(I * ↑kz / 2))) * (1 - ↑√2) := by rw [hM]
      _ = (s : ℂ) ^ 2 * Complex.cos (↑kz / 2) * (-1 + ↑√2) * Complex.exp (-(I * ↑kz / 2)) := by
        rw [hsC]; ring
      _ = _ := by ring
  · calc
      _ = -(-((1 + Complex.cos ↑kz) / 2) + I * (Complex.sin ↑kz / 2)) := by ring
      _ = -(-Complex.cos (↑kz / 2) * Complex.exp (-(I * ↑kz / 2))) := by rw [hM]
      _ = (s : ℂ) ^ 2 * Complex.cos (↑kz / 2) * Complex.exp (-(I * ↑kz / 2)) := by rw [hsC]; ring
      _ = _ := by ring
  · calc
      _ = (-((1 + Complex.cos ↑kz) / 2) - I * (Complex.sin ↑kz / 2)) *
            ((s : ℂ) * (-1 + ↑√2) * Complex.exp (-(I * ↑kz / 2))) := by ring
      _ = (-Complex.cos (↑kz / 2) * Complex.exp (I * ↑kz / 2)) *
            ((s : ℂ) * (-1 + ↑√2) * Complex.exp (-(I * ↑kz / 2))) := by rw [hP]
      _ = (s : ℂ) * Complex.cos (↑kz / 2) * (1 - ↑√2) *
            (Complex.exp (I * ↑kz / 2) * Complex.exp (-(I * ↑kz / 2))) := by ring
      _ = _ := by rw [hexpPM, mul_one]
  · calc
      _ = -(-((1 + Complex.cos ↑kz) / 2) - I * (Complex.sin ↑kz / 2)) *
            ((s : ℂ) * Complex.exp (-(I * ↑kz / 2))) := by ring
      _ = -(-Complex.cos (↑kz / 2) * Complex.exp (I * ↑kz / 2)) *
            ((s : ℂ) * Complex.exp (-(I * ↑kz / 2))) := by rw [hP]
      _ = (s : ℂ) * Complex.cos (↑kz / 2) *
            (Complex.exp (I * ↑kz / 2) * Complex.exp (-(I * ↑kz / 2))) := by ring
      _ = _ := by rw [hexpPM, mul_one]

theorem hAxisMass_u1Minus (kz : ℝ) :
    hAxisMass kz *ᵥ u1Minus kz = (Real.cos (kz / 2) : ℂ) • u1Minus kz := by
  simp only [u1Minus, mulVec_smul]; rw [hAxisMass_uVec (by norm_num), smul_comm]; simp

theorem hAxisMass_u2Minus (kz : ℝ) :
    hAxisMass kz *ᵥ u2Minus kz = (-Real.cos (kz / 2) : ℂ) • u2Minus kz := by
  simp only [u2Minus, mulVec_smul]; rw [hAxisMass_uVec (by norm_num), smul_comm]; simp

/-- `⟨u₁⁻ | H_axis | u₁⁻⟩ = cos(k_z / 2)` (`arxiv.tex:1642`). -/
theorem hAxisMass_u1Minus_expectation (kz : ℝ) :
    star (u1Minus kz) ⬝ᵥ (hAxisMass kz *ᵥ u1Minus kz) = (Real.cos (kz / 2) : ℂ) := by
  rw [hAxisMass_u1Minus, dotProduct_smul, u1Minus_norm, smul_eq_mul, mul_one]

/-- `⟨u₂⁻ | H_axis | u₂⁻⟩ = -cos(k_z / 2)` (`arxiv.tex:1642`). -/
theorem hAxisMass_u2Minus_expectation (kz : ℝ) :
    star (u2Minus kz) ⬝ᵥ (hAxisMass kz *ᵥ u2Minus kz) = (-Real.cos (kz / 2) : ℂ) := by
  rw [hAxisMass_u2Minus, dotProduct_smul, u2Minus_norm, smul_eq_mul, mul_one]

/-! ## 3. Non-Symmorphic Screw-Charge Chiral Anomaly (`arxiv.tex:1649–1663`) -/

/-- Non-symmorphic `C₂^z` charge `Q_c = (n_R - n_L) / 2` at `k_z = -π / ã` (`arxiv.tex:1651`). -/
noncomputable def screwChiralCharge (nR nL : ℝ) : ℝ := (nR - nL) / 2

theorem screwChiralCharge_def (nR nL : ℝ) : screwChiralCharge nR nL = (nR - nL) / 2 := (rfl)

/-- Threading one flux quantum (`n_R ↦ n_R + 1`, `n_L ↦ n_L - 1`) changes `Q_c` by `1`
(nontrivial modulo `2ℤ`) while the lattice momentum shifts by `2π / ã` (`arxiv.tex:1655–1662`). -/
theorem screwChiralCharge_flux_quantum (nR nL aTilde : ℝ) (ha : aTilde ≠ 0) :
    screwChiralCharge (nR + 1) (nL - 1) - screwChiralCharge nR nL = 1 ∧
      ¬ (2 : ℤ) ∣ (1 : ℤ) ∧
      (2 * Real.pi / aTilde) *
        (screwChiralCharge (nR + 1) (nL - 1) - screwChiralCharge nR nL) =
        2 * Real.pi / aTilde := by
  refine ⟨by simp only [screwChiralCharge]; ring, by omega, ?_⟩
  simp only [screwChiralCharge]
  field_simp [ha]
  ring

end Papers.arxiv_2508_19329
