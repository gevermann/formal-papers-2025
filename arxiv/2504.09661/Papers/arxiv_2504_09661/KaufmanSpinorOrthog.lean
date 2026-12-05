module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09661.KaufmanSpinorBlocks

import Mathlib.Algebra.Field.GeomSum
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Kaufman's Spinor Analysis: Real Orthogonal Diagonalization and Cartan–Dieudonné Spinor Lift

Formalization of the real orthogonal standing-wave diagonalization of the $2n \times 2n$ sector
rotation matrices $V_0^\pm$ and the unitary Cartan–Dieudonné Householder spinor lift for
$O(2n, \mathbb{R})$ in Section 6 (`chapter:6.5`, lines 4031–4098 and 4520–4567) of
"Ising 100: review of solutions" (`arXiv:2504.09661v1`):

1. **Standing-wave real orthogonal diagonalization**: `kaufmanModeAngle`, `kaufmanModeFreq`,
   `kaufmanOrthogParam`, `kaufmanSectorGamma`, `kaufmanOrthogParam_mul_transpose`, and
   `kaufmanOrthogParam_conj_v0Rot`.
2. **Cartan–Dieudonné Householder unitary spinor lift**: `exists_unitary_kaufmanSpinLift` lifting
   every $O \in O(2n, \mathbb{R})$ to a unitary operator on `QubitSpace n` transforming parity
   by $\det O$.

## Source correspondence
- Section 6 (`chapter:6.5`), lines 4031–4098 and 4520–4567 of `arXiv:2504.09661v1`.
-/

public section

namespace Papers.arxiv_2504_09661

open Complex Matrix QuantumInformation

/-! ### 1. Standing-Wave Real Orthogonal Diagonalization of $V_0^\pm$ -/

/-- Mirror-symmetric mode angle assignment $\alpha_r$ for sector `pos` and parameter vector
$\theta : \mathrm{Fin}\,n \to \mathbb{R}$, guaranteeing pairwise isotropic Bloch vectors. -/
noncomputable def kaufmanModeAngle (n : ℕ) (pos : Bool) (θ : Fin n → ℝ) (r : Fin n) : ℝ :=
  if pos then
    if 2 * r.val + 1 < n then θ r
    else if 2 * r.val + 1 = n then Real.pi
    else -θ ⟨n - 1 - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt r.pos Nat.one_pos)⟩
  else
    if hr0 : r.val = 0 then 0
    else if 2 * r.val < n then θ r
    else if 2 * r.val = n then Real.pi
    else -θ ⟨n - r.val, Nat.sub_lt r.pos (Nat.pos_of_ne_zero hr0)⟩

/-- Definitional formula for `kaufmanModeAngle`. -/
theorem kaufmanModeAngle_def (n : ℕ) (pos : Bool) (θ : Fin n → ℝ) (r : Fin n) :
    kaufmanModeAngle n pos θ r =
      if pos then
        if 2 * r.val + 1 < n then θ r
        else if 2 * r.val + 1 = n then Real.pi
        else -θ ⟨n - 1 - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt r.pos Nat.one_pos)⟩
      else
        if hr0 : r.val = 0 then 0
        else if 2 * r.val < n then θ r
        else if 2 * r.val = n then Real.pi
        else -θ ⟨n - r.val, Nat.sub_lt r.pos (Nat.pos_of_ne_zero hr0)⟩ := by rfl

/-- Sector Fourier momentum $w_r^\pm = \pi (2r + 1) / n$ (`pos = true`) or $w_r^\pm = 2 \pi r / n$
(`pos = false`). -/
noncomputable def kaufmanModeFreq (n : ℕ) (pos : Bool) (r : Fin n) : ℝ :=
  ((if pos then 2 * r.val + 1 else 2 * r.val : ℕ) : ℝ) * Real.pi / n

/-- Definitional formula for `kaufmanModeFreq`. -/
theorem kaufmanModeFreq_def (n : ℕ) (pos : Bool) (r : Fin n) :
    kaufmanModeFreq n pos r =
      ((if pos then 2 * r.val + 1 else 2 * r.val : ℕ) : ℝ) * Real.pi / n := by rfl

private noncomputable def kaufmanModePsi (n : ℕ) (pos : Bool) (θ : Fin n → ℝ) (r : Fin n) :
    Fin (2 * n) → ℂ :=
  kaufmanBlochVec n (kaufmanModeFreq n pos r) (kaufmanUkUpVec (kaufmanModeAngle n pos θ r))

/-- Real $2n \times 2n$ standing-wave orthogonal matrix $T^\pm(\theta)$ whose rows are the
real-valued orthonormal vectors $y_r = \sqrt{2}\,\mathrm{Im}(\psi_r)$ (row $2r$) and
$x_r = \sqrt{2}\,\mathrm{Re}(\psi_r)$ (row $2r + 1$). -/
noncomputable def kaufmanOrthogParam (n : ℕ) (pos : Bool) (θ : Fin n → ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j ↦
    if h : i.val / 2 < n then
      if i.val % 2 = 0 then
        Real.sqrt 2 * (kaufmanModePsi n pos θ ⟨i.val / 2, h⟩ j).im
      else
        Real.sqrt 2 * (kaufmanModePsi n pos θ ⟨i.val / 2, h⟩ j).re
    else 0

/-- Entrywise evaluation of `kaufmanOrthogParam` in terms of `kaufmanBlochVec` and
`kaufmanUkUpVec`. -/
theorem kaufmanOrthogParam_apply (n : ℕ) (pos : Bool) (θ : Fin n → ℝ) (i j : Fin (2 * n)) :
    kaufmanOrthogParam n pos θ i j =
      if h : i.val / 2 < n then
        if i.val % 2 = 0 then
          Real.sqrt 2 *
            (kaufmanBlochVec n (kaufmanModeFreq n pos ⟨i.val / 2, h⟩)
              (kaufmanUkUpVec (kaufmanModeAngle n pos θ ⟨i.val / 2, h⟩)) j).im
        else
          Real.sqrt 2 *
            (kaufmanBlochVec n (kaufmanModeFreq n pos ⟨i.val / 2, h⟩)
              (kaufmanUkUpVec (kaufmanModeAngle n pos θ ⟨i.val / 2, h⟩)) j).re
      else 0 := by rfl

/-- Signed sector excitation angles $\gamma^\pm_r$: nonnegative $\gamma(w_{2r+1})$ in the odd
sector (`pos = true`), and $\gamma_0 = 2(a - \bar{b})$ alongside $\gamma(w_{2r})$ for $r \ge 1$
in the even sector (`pos = false`). -/
noncomputable def kaufmanSectorGamma (n : ℕ) (pos : Bool) (a bDual : ℝ) (r : Fin n) : ℝ :=
  if pos then
    kaufmanGammaAngle a bDual (((2 * r.val + 1 : ℕ) : ℝ) * Real.pi / n)
  else if r.val = 0 then
    2 * (a - bDual)
  else
    kaufmanGammaAngle a bDual (((2 * r.val : ℕ) : ℝ) * Real.pi / n)

/-- Definitional formula for `kaufmanSectorGamma`. -/
theorem kaufmanSectorGamma_def (n : ℕ) (pos : Bool) (a bDual : ℝ) (r : Fin n) :
    kaufmanSectorGamma n pos a bDual r =
      if pos then
        kaufmanGammaAngle a bDual (((2 * r.val + 1 : ℕ) : ℝ) * Real.pi / n)
      else if r.val = 0 then
        2 * (a - bDual)
      else
        kaufmanGammaAngle a bDual (((2 * r.val : ℕ) : ℝ) * Real.pi / n) := by rfl

private lemma fin_two_cases (p : Fin 2) : p = 0 ∨ p = 1 := by
  match p with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma sum_exp_two_pi_div {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    (∑ s : Fin n, Complex.exp (2 * Real.pi * I * (d : ℂ) * (s.val : ℂ) / (n : ℂ))) =
      if (n : ℤ) ∣ d then (n : ℂ) else 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * Real.pi * I * (d : ℂ) / (n : ℂ))
  have hpow : ∀ s : Fin n,
      Complex.exp (2 * Real.pi * I * (d : ℂ) * (s.val : ℂ) / (n : ℂ)) = ζ ^ s.val := fun s ↦ by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow, Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) n]
  by_cases hd : (n : ℤ) ∣ d
  · rcases hd with ⟨k, rfl⟩
    have hζ : ζ = 1 := by
      dsimp only [ζ]
      rw [show 2 * Real.pi * I * (((n : ℤ) * k : ℤ) : ℂ) / (n : ℂ) =
        (k : ℂ) * (2 * Real.pi * I) by push_cast; field_simp [hnC]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hζ]
  · simp only [hd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (2 * Real.pi * I : ℂ) * ((d : ℂ) - (n : ℂ) * (k : ℂ)) = 0 := by
        have hmul_eq : 2 * Real.pi * I * (d : ℂ) / (n : ℂ) * (n : ℂ) =
            (k : ℂ) * (2 * Real.pi * I) * (n : ℂ) := congrArg (· * (n : ℂ)) hk
        rw [div_mul_cancel₀ _ hnC] at hmul_eq
        linear_combination hmul_eq
      have hzero : (d : ℂ) - (n : ℂ) * (k : ℂ) = 0 := (mul_eq_zero.mp hmul).resolve_left h2piI
      have hd_eq : (d : ℂ) = ((n : ℤ) * k : ℤ) := by push_cast; linear_combination hzero
      exact hd ⟨k, Int.cast_injective hd_eq⟩
    rw [geom_sum_eq hζ_ne]
    have hζn : ζ ^ n = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul,
        show (n : ℂ) * (2 * Real.pi * I * (d : ℂ) / (n : ℂ)) =
          (d : ℂ) * (2 * Real.pi * I) by field_simp [hnC]]
      exact Complex.exp_int_mul_two_pi_mul_I d
    simp [hζn]

private lemma ukUpVec_inner_self (α : ℝ) :
    (∑ p : Fin 2, star (kaufmanUkUpVec α p) * kaufmanUkUpVec α p) = 1 := by
  have h1 : star (Complex.exp (((α / 2 : ℝ) : ℂ) * I)) =
      Complex.exp (-(((α / 2 : ℝ) : ℂ) * I)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring_nf
  have h2 : star (Complex.exp (-(((α / 2 : ℝ) : ℂ) * I))) =
      Complex.exp (((α / 2 : ℝ) : ℂ) * I) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal,
      Complex.conj_I]; ring_nf
  have he1 : Complex.exp (-(((α / 2 : ℝ) : ℂ) * I)) * Complex.exp (((α / 2 : ℝ) : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have he2 : Complex.exp (((α / 2 : ℝ) : ℂ) * I) * Complex.exp (-(((α / 2 : ℝ) : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    have hR : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Complex.ofReal_mul, hR, Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [Fin.sum_univ_two, kaufmanUkUpVec_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (Complex.exp (((α / 2 : ℝ) : ℂ) * I)) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (((α / 2 : ℝ) : ℂ) * I)) +
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-I) * star (Complex.exp (-(((α / 2 : ℝ) : ℂ) * I))) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * I * Complex.exp (-(((α / 2 : ℝ) : ℂ) * I))) = 1
  rw [h1, h2]
  calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        (Complex.exp (-(((α / 2 : ℝ) : ℂ) * I)) * Complex.exp (((α / 2 : ℝ) : ℂ) * I)) +
      (-(I * I)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
        (Complex.exp (((α / 2 : ℝ) : ℂ) * I) * Complex.exp (-(((α / 2 : ℝ) : ℂ) * I))) := by ring
    _ = 1 := by rw [he1, he2, Complex.I_mul_I, hsq]; ring

private lemma ukUpVec_dot_eq_zero_of_add {α β : ℝ} (h : α + β = 0 ∨ α + β = 2 * Real.pi) :
    (∑ p : Fin 2, kaufmanUkUpVec α p * kaufmanUkUpVec β p) = 0 := by
  simp only [Fin.sum_univ_two, kaufmanUkUpVec_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have he1 : Complex.exp (((α / 2 : ℝ) : ℂ) * I) * Complex.exp (((β / 2 : ℝ) : ℂ) * I) =
      Complex.exp (((α + β : ℝ) / 2 : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he2 : Complex.exp (-(((α / 2 : ℝ) : ℂ) * I)) * Complex.exp (-(((β / 2 : ℝ) : ℂ) * I)) =
      Complex.exp (-(((α + β : ℝ) / 2 : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (((α / 2 : ℝ) : ℂ) * I) * Complex.exp (((β / 2 : ℝ) : ℂ) * I) +
          (I * I) * (Complex.exp (-(((α / 2 : ℝ) : ℂ) * I)) *
            Complex.exp (-(((β / 2 : ℝ) : ℂ) * I)))) := by ring
    _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (((α + β : ℝ) / 2 : ℂ) * I) -
          Complex.exp (-(((α + β : ℝ) / 2 : ℂ) * I))) := by rw [he1, he2, Complex.I_mul_I]; ring
    _ = 0 := by
      rcases h with h0 | h2pi
      · simp [h0]
      · rw [h2pi, show (((2 * Real.pi : ℝ) : ℂ) / 2) * I = Real.pi * I by push_cast; ring,
          Complex.exp_neg, Complex.exp_pi_mul_I]
        ring

private lemma modePsi_herm_orthonormal {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (θ : Fin n → ℝ)
    (r r' : Fin n) :
    (∑ j : Fin (2 * n), star (kaufmanModePsi n pos θ r j) * kaufmanModePsi n pos θ r' j) =
      if r = r' then 1 else 0 := by
  let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun ⟨s, p⟩ ↦ ⟨2 * s.val + p.val, by omega⟩
      invFun := fun k ↦ (⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ two_pos⟩)
      left_inv := fun ⟨s, p⟩ ↦ by ext <;> dsimp only <;> omega
      right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
  rw [← Fintype.sum_equiv eIdx
    (fun sp : Fin n × Fin 2 ↦
      star (kaufmanModePsi n pos θ r (eIdx sp)) * kaufmanModePsi n pos θ r' (eIdx sp))
    (fun j : Fin (2 * n) ↦ star (kaufmanModePsi n pos θ r j) * kaufmanModePsi n pos θ r' j)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqn : (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt n)⁻¹ : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
    have hR : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    rw [← Complex.ofReal_mul, hR, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hterm : ∀ s : Fin n,
      (∑ p : Fin 2, star (kaufmanModePsi n pos θ r (eIdx (s, p))) *
        kaufmanModePsi n pos θ r' (eIdx (s, p))) =
      (n : ℂ)⁻¹ * Complex.exp (2 * Real.pi * I * (((r'.val : ℤ) - (r.val : ℤ) : ℤ) : ℂ) *
          (s.val : ℂ) / (n : ℂ)) *
        ∑ p : Fin 2, star (kaufmanUkUpVec (kaufmanModeAngle n pos θ r) p) *
          kaufmanUkUpVec (kaufmanModeAngle n pos θ r') p := by
    intro s
    have hexp : star (Complex.exp (((s.val : ℝ) * kaufmanModeFreq n pos r : ℝ) * I)) *
        Complex.exp (((s.val : ℝ) * kaufmanModeFreq n pos r' : ℝ) * I) =
        Complex.exp (2 * Real.pi * I * (((r'.val : ℤ) - (r.val : ℤ) : ℤ) : ℂ) *
          (s.val : ℂ) / (n : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_add]
      congr 1; unfold kaufmanModeFreq; cases pos <;> (simp; field_simp [hn0]; ring)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [eIdx, Equiv.coe_fn_mk, kaufmanModePsi]
    rw [kaufmanBlochVec_block, kaufmanBlochVec_block, star_mul', star_mul',
      show star ((((Real.sqrt n)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) by
        rw [Complex.star_def, Complex.conj_ofReal]]
    calc _ = ((((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt n)⁻¹ : ℝ) : ℂ)) *
          (star (Complex.exp (((s.val : ℝ) * kaufmanModeFreq n pos r : ℝ) * I)) *
            Complex.exp (((s.val : ℝ) * kaufmanModeFreq n pos r' : ℝ) * I)) *
          (star (kaufmanUkUpVec (kaufmanModeAngle n pos θ r) p) *
            kaufmanUkUpVec (kaufmanModeAngle n pos θ r') p) := by ring
      _ = _ := by rw [hsqn, hexp]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, sum_exp_two_pi_div hn]
  have hdvd : ((n : ℤ) ∣ (r'.val : ℤ) - (r.val : ℤ)) ↔ r = r' := by
    constructor
    · rintro ⟨k, hk⟩
      have h1 : -(n : ℤ) < (r'.val : ℤ) - (r.val : ℤ) := by omega
      have h2 : (r'.val : ℤ) - (r.val : ℤ) < (n : ℤ) := by omega
      have hk_gt : -1 < k := by nlinarith
      have hk_lt : k < 1 := by nlinarith
      have hk0 : k = 0 := by omega
      subst hk0
      exact Fin.ext (by omega)
    · rintro rfl; simp
  simp only [hdvd]
  by_cases hrr : r = r'
  · subst hrr
    rw [ukUpVec_inner_self]
    simp [inv_mul_cancel₀ hn0]
  · simp [hrr]

private lemma modePsi_isotropic {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (θ : Fin n → ℝ)
    (r r' : Fin n) :
    (∑ j : Fin (2 * n), kaufmanModePsi n pos θ r j * kaufmanModePsi n pos θ r' j) = 0 := by
  let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun ⟨s, p⟩ ↦ ⟨2 * s.val + p.val, by omega⟩
      invFun := fun k ↦ (⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ two_pos⟩)
      left_inv := fun ⟨s, p⟩ ↦ by ext <;> dsimp only <;> omega
      right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
  rw [← Fintype.sum_equiv eIdx
    (fun sp : Fin n × Fin 2 ↦
      kaufmanModePsi n pos θ r (eIdx sp) * kaufmanModePsi n pos θ r' (eIdx sp))
    (fun j : Fin (2 * n) ↦ kaufmanModePsi n pos θ r j * kaufmanModePsi n pos θ r' j)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqn : (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt n)⁻¹ : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
    have hR : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    rw [← Complex.ofReal_mul, hR, Complex.ofReal_inv, Complex.ofReal_natCast]
  let d : ℤ := if pos then (r.val : ℤ) + (r'.val : ℤ) + 1 else (r.val : ℤ) + (r'.val : ℤ)
  have hterm : ∀ s : Fin n,
      (∑ p : Fin 2, kaufmanModePsi n pos θ r (eIdx (s, p)) *
        kaufmanModePsi n pos θ r' (eIdx (s, p))) =
      (n : ℂ)⁻¹ * Complex.exp (2 * Real.pi * I * (d : ℂ) * (s.val : ℂ) / (n : ℂ)) *
        ∑ p : Fin 2, kaufmanUkUpVec (kaufmanModeAngle n pos θ r) p *
          kaufmanUkUpVec (kaufmanModeAngle n pos θ r') p := by
    intro s
    have hexp : Complex.exp (((s.val : ℝ) * kaufmanModeFreq n pos r : ℝ) * I) *
        Complex.exp (((s.val : ℝ) * kaufmanModeFreq n pos r' : ℝ) * I) =
        Complex.exp (2 * Real.pi * I * (d : ℂ) * (s.val : ℂ) / (n : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      dsimp only [d]; unfold kaufmanModeFreq
      cases pos
      · simp; field_simp [hn0]
      · simp; field_simp [hn0]; ring
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [eIdx, Equiv.coe_fn_mk, kaufmanModePsi]
    rw [kaufmanBlochVec_block, kaufmanBlochVec_block]
    calc _ = ((((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt n)⁻¹ : ℝ) : ℂ)) *
          (Complex.exp (((s.val : ℝ) * kaufmanModeFreq n pos r : ℝ) * I) *
            Complex.exp (((s.val : ℝ) * kaufmanModeFreq n pos r' : ℝ) * I)) *
          (kaufmanUkUpVec (kaufmanModeAngle n pos θ r) p *
            kaufmanUkUpVec (kaufmanModeAngle n pos θ r') p) := by ring
      _ = _ := by rw [hsqn, hexp]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, sum_exp_two_pi_div hn]
  by_cases hd : (n : ℤ) ∣ d
  · have hang : kaufmanModeAngle n pos θ r + kaufmanModeAngle n pos θ r' = 0 ∨
        kaufmanModeAngle n pos θ r + kaufmanModeAngle n pos θ r' = 2 * Real.pi := by
      cases pos
      · dsimp only [d] at hd
        simp only [Bool.false_eq_true, ↓reduceIte] at hd
        have hcase : (r.val = 0 ∧ r'.val = 0) ∨ r.val + r'.val = n := by
          rcases hd with ⟨k, hk⟩
          have hk_gt : -1 < k := by nlinarith [r.isLt, r'.isLt]
          have hk_lt : k < 2 := by nlinarith [r.isLt, r'.isLt]
          have hk0 : k = 0 ∨ k = 1 := by omega
          rcases hk0 with rfl | rfl
          · left; omega
          · right; omega
        unfold kaufmanModeAngle
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases hcase with ⟨h1, h2⟩ | hsum
        · simp [h1, h2]
        · have hr0 : r.val ≠ 0 := by omega
          have hr'0 : r'.val ≠ 0 := by omega
          simp only [hr0, hr'0]
          by_cases hlt : 2 * r.val < n
          · have h1 : ¬(2 * r'.val < n) := by omega
            have h2 : ¬(2 * r'.val = n) := by omega
            have hidx : (⟨n - r'.val, by omega⟩ : Fin n) = r := Fin.ext (by dsimp only; omega)
            simp [hlt, h1, h2, hidx]
          · by_cases heq : 2 * r.val = n
            · have h2 : 2 * r'.val = n := by omega
              right; simp [heq, h2]; ring
            · have h1 : 2 * r'.val < n := by omega
              have hidx : (⟨n - r.val, by omega⟩ : Fin n) = r' := Fin.ext (by dsimp only; omega)
              simp [hlt, heq, h1, hidx]
      · dsimp only [d] at hd
        simp only [↓reduceIte] at hd
        have hsum : r.val + r'.val + 1 = n := by
          rcases hd with ⟨k, hk⟩
          have hk_gt : 0 < k := by nlinarith [r.isLt, r'.isLt]
          have hk_lt : k < 2 := by nlinarith [r.isLt, r'.isLt]
          have hk1 : k = 1 := by omega
          subst hk1; omega
        unfold kaufmanModeAngle
        simp only [↓reduceIte]
        by_cases hlt : 2 * r.val + 1 < n
        · have h1 : ¬(2 * r'.val + 1 < n) := by omega
          have h2 : ¬(2 * r'.val + 1 = n) := by omega
          have hidx : (⟨n - 1 - r'.val, by omega⟩ : Fin n) = r := Fin.ext (by dsimp only; omega)
          simp [hlt, h1, h2, hidx]
        · by_cases heq : 2 * r.val + 1 = n
          · have h2 : 2 * r'.val + 1 = n := by omega
            right; simp [heq, h2]; ring
          · have h1 : 2 * r'.val + 1 < n := by omega
            have hidx : (⟨n - 1 - r.val, by omega⟩ : Fin n) = r' := Fin.ext (by dsimp only; omega)
            simp [hlt, heq, h1, hidx]
    rw [ukUpVec_dot_eq_zero_of_add hang, mul_zero]
  · simp [hd]

/-- **Orthogonality of the standing-wave matrix**:
$T^\pm(\theta) T^\pm(\theta)^{\mathsf{T}} = I_{2n}$ for every $n \ge 1$ and every real angle vector
$\theta : \mathrm{Fin}\,n \to \mathbb{R}$. -/
theorem kaufmanOrthogParam_mul_transpose {n : ℕ} (hn : 1 ≤ n) (pos : Bool) (θ : Fin n → ℝ) :
    kaufmanOrthogParam n pos θ * (kaufmanOrthogParam n pos θ)ᵀ = 1 := by
  have hxy : ∀ r r' : Fin n,
      (∑ j : Fin (2 * n), (Real.sqrt 2 * (kaufmanModePsi n pos θ r j).re) *
        (Real.sqrt 2 * (kaufmanModePsi n pos θ r' j).re)) = (if r = r' then 1 else 0) ∧
      (∑ j : Fin (2 * n), (Real.sqrt 2 * (kaufmanModePsi n pos θ r j).im) *
        (Real.sqrt 2 * (kaufmanModePsi n pos θ r' j).im)) = (if r = r' then 1 else 0) ∧
      (∑ j : Fin (2 * n), (Real.sqrt 2 * (kaufmanModePsi n pos θ r j).im) *
        (Real.sqrt 2 * (kaufmanModePsi n pos θ r' j).re)) = 0 := by
    intro r r'
    have hH := modePsi_herm_orthonormal hn pos θ r r'
    have hI := modePsi_isotropic hn pos θ r r'
    have hHre := congrArg Complex.re hH
    have hHim := congrArg Complex.im hH
    have hIre := congrArg Complex.re hI
    have hIim := congrArg Complex.im hI
    simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im, neg_mul, sub_neg_eq_add,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      at hHre hHim hIre hIim
    have hδre : (if r = r' then (1 : ℂ) else 0).re = if r = r' then 1 else 0 := by
      split_ifs <;> simp
    have hδim : (if r = r' then (1 : ℂ) else 0).im = 0 := by split_ifs <;> simp
    rw [hδre] at hHre; rw [hδim] at hHim
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hmul2 : ∀ f g : Fin (2 * n) → ℝ,
        (∑ j : Fin (2 * n), (Real.sqrt 2 * f j) * (Real.sqrt 2 * g j)) =
          2 * ∑ j : Fin (2 * n), f j * g j := fun f g ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      linear_combination f j * g j * hsq2
    rw [hmul2, hmul2, hmul2]
    refine ⟨by linarith, by linarith, by linarith⟩
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hi_lt : i.val / 2 < n := by omega
  have hk_lt : k.val / 2 < n := by omega
  have h123 := hxy ⟨i.val / 2, hi_lt⟩ ⟨k.val / 2, hk_lt⟩
  have hswap : (∑ j : Fin (2 * n),
      (Real.sqrt 2 * (kaufmanModePsi n pos θ ⟨i.val / 2, hi_lt⟩ j).re) *
      (Real.sqrt 2 * (kaufmanModePsi n pos θ ⟨k.val / 2, hk_lt⟩ j).im)) = 0 := by
    have h0 := (hxy ⟨k.val / 2, hk_lt⟩ ⟨i.val / 2, hi_lt⟩).2.2
    rw [← h0]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [Matrix.transpose_apply, kaufmanOrthogParam, Matrix.of_apply, hi_lt, hk_lt, ↓reduceDIte]
  by_cases hi : i.val % 2 = 0 <;> by_cases hk : k.val % 2 = 0
  · simp only [hi, hk, ↓reduceIte]
    rw [h123.2.1]
    have hiff : (⟨i.val / 2, hi_lt⟩ : Fin n) = ⟨k.val / 2, hk_lt⟩ ↔ i = k :=
      ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega),
       fun h ↦ by subst h; rfl⟩
    simp [hiff]
  · simp only [hi, hk, ↓reduceIte]
    rw [h123.2.2]
    have hne : i ≠ k := fun h ↦ by subst h; exact hk hi
    simp [hne]
  · simp only [hi, hk, ↓reduceIte]
    rw [hswap]
    have hne : i ≠ k := fun h ↦ by subst h; exact hi hk
    simp [hne]
  · simp only [hi, hk, ↓reduceIte]
    rw [h123.1]
    have hiff : (⟨i.val / 2, hi_lt⟩ : Fin n) = ⟨k.val / 2, hk_lt⟩ ↔ i = k :=
      ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega),
       fun h ↦ by subst h; rfl⟩
    simp [hiff]

private lemma modePsi_eig_pair {n : ℕ} (hn : 1 ≤ n) (pos : Bool) {a bDual : ℝ}
    (ha : 0 ≤ a) (hbDual : 0 < bDual) (r : Fin n) :
    let θ : Fin n → ℝ := fun t ↦ kaufmanDelta a bDual (kaufmanModeFreq n pos t)
    let γ : ℝ := kaufmanSectorGamma n pos a bDual r
    kaufmanV0Rot n pos a bDual *ᵥ kaufmanModePsi n pos θ r =
      (Real.exp γ : ℂ) • kaufmanModePsi n pos θ r ∧
    kaufmanV0Rot n pos a bDual *ᵥ (fun j ↦ star (kaufmanModePsi n pos θ r j)) =
      (Real.exp (-γ) : ℂ) • (fun j ↦ star (kaufmanModePsi n pos θ r j)) := by
  intro θ γ
  set w : ℝ := kaufmanModeFreq n pos r
  set α : ℝ := kaufmanModeAngle n pos θ r
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbc : Complex.exp (((n : ℝ) * w : ℝ) * I) = if pos then -1 else 1 := by
    dsimp only [w, kaufmanModeFreq]
    rw [mul_div_cancel₀ _ hn0]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (((2 * r.val : ℕ) : ℝ) * Real.pi : ℝ) * I =
        ((2 * r.val : ℕ) : ℂ) * (Real.pi * I) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      simp [(even_two_mul r.val).neg_one_pow]
    · simp only [↓reduceIte]
      rw [show (((2 * r.val + 1 : ℕ) : ℝ) * Real.pi : ℝ) * I =
        ((2 * r.val + 1 : ℕ) : ℂ) * (Real.pi * I) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      simpa using (odd_two_mul_add_one r.val).neg_one_pow
  have hbc_neg : Complex.exp (((n : ℝ) * (-w) : ℝ) * I) = if pos then -1 else 1 := by
    rw [show (((n : ℝ) * (-w) : ℝ) : ℂ) * I = -((((n : ℝ) * w : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.exp_neg, hbc]
    cases pos <;> simp
  have htri : Real.cosh γ = kaufmanMkDiag a bDual w ∧
      Real.sinh γ * Real.cos α =
        Real.cos w * Real.sinh (2 * a) * Real.cosh (2 * bDual) -
          Real.cosh (2 * a) * Real.sinh (2 * bDual) ∧
      Real.sinh γ * Real.sin α = -Real.sin w * Real.sinh (2 * a) := by
    have hpi_case : w = Real.pi → γ = kaufmanGammaAngle a bDual Real.pi → α = Real.pi →
        Real.cosh γ = kaufmanMkDiag a bDual w ∧
        Real.sinh γ * Real.cos α =
          Real.cos w * Real.sinh (2 * a) * Real.cosh (2 * bDual) -
            Real.cosh (2 * a) * Real.sinh (2 * bDual) ∧
        Real.sinh γ * Real.sin α = -Real.sin w * Real.sinh (2 * a) := by
      intro hw hγ hα
      have hdiag : kaufmanMkDiag a bDual Real.pi = Real.cosh (2 * (a + bDual)) := by
        rw [kaufmanMkDiag_def, Real.cos_pi, show 2 * (a + bDual) = 2 * a + 2 * bDual by ring,
          Real.cosh_add]
        ring
      have hγ_eq : γ = 2 * (a + bDual) := by
        rw [hγ, kaufmanGammaAngle_def, hdiag, Real.arcosh_cosh (by linarith)]
      rw [hw, hα, hγ_eq]
      refine ⟨hdiag.symm, ?_, by simp⟩
      rw [Real.cos_pi, show 2 * (a + bDual) = 2 * a + 2 * bDual by ring, Real.sinh_add]
      ring
    have hmirror : ∀ (r0 : Fin n),
        w = 2 * Real.pi - kaufmanModeFreq n pos r0 →
        γ = kaufmanGammaAngle a bDual w →
        α = -θ r0 →
        Real.cosh γ = kaufmanMkDiag a bDual w ∧
        Real.sinh γ * Real.cos α =
          Real.cos w * Real.sinh (2 * a) * Real.cosh (2 * bDual) -
            Real.cosh (2 * a) * Real.sinh (2 * bDual) ∧
        Real.sinh γ * Real.sin α = -Real.sin w * Real.sinh (2 * a) := by
      intro r0 hw hγ hα
      have hcos_eq : Real.cos w = Real.cos (kaufmanModeFreq n pos r0) := by
        rw [hw, Real.cos_two_pi_sub]
      have hsin_eq : Real.sin w = -Real.sin (kaufmanModeFreq n pos r0) := by
        rw [hw, Real.sin_two_pi_sub]
      have hγ_eq : γ = kaufmanGammaAngle a bDual (kaufmanModeFreq n pos r0) := by
        rw [hγ, kaufmanGammaAngle_def, kaufmanGammaAngle_def, kaufmanMkDiag_def,
          kaufmanMkDiag_def, hcos_eq]
      rw [hγ_eq, hα, Real.cos_neg, Real.sin_neg]
      refine ⟨?_, ?_, ?_⟩
      · rw [kaufmanMkDiag_def, cosh_kaufmanGammaAngle, hcos_eq]
      · rw [hcos_eq]; exact sinh_kaufmanGammaAngle_mul_cos_delta a bDual _
      · rw [mul_neg, hsin_eq, sinh_kaufmanGammaAngle_mul_sin_delta]; ring
    cases hpos : pos
    · by_cases hr0 : r.val = 0
      · have hw0 : w = 0 := by simp [w, kaufmanModeFreq, hpos, hr0]
        have hγ0 : γ = 2 * (a - bDual) := by simp [γ, kaufmanSectorGamma, hpos, hr0]
        have hα0 : α = 0 := by simp [α, kaufmanModeAngle, hpos, hr0]
        rw [hw0, hγ0, hα0, kaufmanMkDiag_def, Real.cos_zero, Real.sin_zero,
          show 2 * (a - bDual) = 2 * a - 2 * bDual by ring, Real.cosh_sub, Real.sinh_sub]
        exact ⟨by ring, by ring, by ring⟩
      · by_cases hlt : 2 * r.val < n
        · have hw0 : w = ((2 * r.val : ℕ) : ℝ) * Real.pi / n := by
            simp [w, kaufmanModeFreq, hpos]
          have hγ0 : γ = kaufmanGammaAngle a bDual w := by
            simp [γ, kaufmanSectorGamma, hpos, hr0, hw0]
          have hα0 : α = kaufmanDelta a bDual w := by
            dsimp only [α, θ, w]; simp [kaufmanModeAngle, hpos, hr0, hlt]
          rw [hγ0, hα0]
          exact ⟨by rw [kaufmanMkDiag_def]; exact cosh_kaufmanGammaAngle a bDual w,
            sinh_kaufmanGammaAngle_mul_cos_delta a bDual w,
            sinh_kaufmanGammaAngle_mul_sin_delta a bDual w⟩
        · by_cases heq : 2 * r.val = n
          · have hw : w = Real.pi := by
              dsimp only [w, kaufmanModeFreq]
              simp only [hpos, Bool.false_eq_true, ↓reduceIte, heq]
              exact mul_div_cancel_left₀ Real.pi hn0
            have hγ0 : γ = kaufmanGammaAngle a bDual Real.pi := by
              rw [← hw]; simp [γ, w, kaufmanSectorGamma, kaufmanModeFreq, hpos, hr0]
            have hα0 : α = Real.pi := by simp [α, kaufmanModeAngle, hpos, hr0, heq]
            exact hpi_case hw hγ0 hα0
          · let r0 : Fin n := ⟨n - r.val, by omega⟩
            have hadd : ((2 * r.val : ℕ) : ℝ) + ((2 * r0.val : ℕ) : ℝ) = 2 * (n : ℝ) := by
              have hN : 2 * r.val + 2 * r0.val = 2 * n := by dsimp only [r0]; omega
              exact_mod_cast hN
            have hw : w = 2 * Real.pi - kaufmanModeFreq n pos r0 := by
              dsimp only [w, kaufmanModeFreq]
              simp only [hpos, Bool.false_eq_true, ↓reduceIte]
              field_simp [hn0]; linarith [hadd]
            have hγ0 : γ = kaufmanGammaAngle a bDual w := by
              simp [γ, w, kaufmanSectorGamma, kaufmanModeFreq, hpos, hr0]
            have hα0 : α = -θ r0 := by
              dsimp only [α]; simp [kaufmanModeAngle, hpos, hr0, hlt, heq, r0]
            exact hmirror r0 hw hγ0 hα0
    · by_cases hlt : 2 * r.val + 1 < n
      · have hw0 : w = ((2 * r.val + 1 : ℕ) : ℝ) * Real.pi / n := by
          simp [w, kaufmanModeFreq, hpos]
        have hγ0 : γ = kaufmanGammaAngle a bDual w := by
          simp [γ, kaufmanSectorGamma, hpos, hw0]
        have hα0 : α = kaufmanDelta a bDual w := by
          dsimp only [α, θ, w]; simp [kaufmanModeAngle, hpos, hlt]
        rw [hγ0, hα0]
        exact ⟨by rw [kaufmanMkDiag_def]; exact cosh_kaufmanGammaAngle a bDual w,
          sinh_kaufmanGammaAngle_mul_cos_delta a bDual w,
          sinh_kaufmanGammaAngle_mul_sin_delta a bDual w⟩
      · by_cases heq : 2 * r.val + 1 = n
        · have hw : w = Real.pi := by
            dsimp only [w, kaufmanModeFreq]
            simp only [hpos, ↓reduceIte, heq]
            exact mul_div_cancel_left₀ Real.pi hn0
          have hγ0 : γ = kaufmanGammaAngle a bDual Real.pi := by
            rw [← hw]; simp [γ, w, kaufmanSectorGamma, kaufmanModeFreq, hpos]
          have hα0 : α = Real.pi := by simp [α, kaufmanModeAngle, hpos, heq]
          exact hpi_case hw hγ0 hα0
        · let r0 : Fin n := ⟨n - 1 - r.val, by omega⟩
          have hadd : ((2 * r.val + 1 : ℕ) : ℝ) + ((2 * r0.val + 1 : ℕ) : ℝ) = 2 * (n : ℝ) := by
            have hN : (2 * r.val + 1) + (2 * r0.val + 1) = 2 * n := by dsimp only [r0]; omega
            exact_mod_cast hN
          have hw : w = 2 * Real.pi - kaufmanModeFreq n pos r0 := by
            dsimp only [w, kaufmanModeFreq]
            simp only [hpos, ↓reduceIte]
            field_simp [hn0]; linarith [hadd]
          have hγ0 : γ = kaufmanGammaAngle a bDual w := by
            simp [γ, w, kaufmanSectorGamma, kaufmanModeFreq, hpos]
          have hα0 : α = -θ r0 := by
            dsimp only [α]; simp [kaufmanModeAngle, hpos, hlt, heq, r0]
          exact hmirror r0 hw hγ0 hα0
  constructor
  · exact kaufmanV0Rot_mulVec_blochVec hn pos a bDual w (kaufmanUkUpVec α) _ hbc
      (kaufmanMk_mulVec_ukUpVec a bDual w γ α htri.1 htri.2.1 htri.2.2)
  · have hconj_vec : (fun j : Fin (2 * n) ↦ star (kaufmanModePsi n pos θ r j)) =
        (-I) • kaufmanBlochVec n (-w) (kaufmanUkDownVec (-α)) := by
      let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) :=
        { toFun := fun ⟨t, v⟩ ↦ ⟨2 * t.val + v.val, by omega⟩
          invFun := fun k ↦ (⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ two_pos⟩)
          left_inv := fun ⟨t, v⟩ ↦ by ext <;> dsimp only <;> omega
          right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
      ext j
      obtain ⟨⟨t, v⟩, rfl⟩ := eIdx.surjective j
      dsimp only [eIdx, Equiv.coe_fn_mk]
      simp only [kaufmanModePsi, Pi.smul_apply, smul_eq_mul, kaufmanBlochVec_block, star_mul']
      have hc1 : star ((((Real.sqrt n)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hc2 : star (Complex.exp (((t.val : ℝ) * w : ℝ) * I)) =
          Complex.exp (((t.val : ℝ) * (-w) : ℝ) * I) := by
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; push_cast; ring
      have hc3 : star (kaufmanUkUpVec α v) = (-I) * kaufmanUkDownVec (-α) v := by
        rcases fin_two_cases v with rfl | rfl
        · simp only [kaufmanUkUpVec_def, kaufmanUkDownVec_def, Matrix.cons_val_zero,
            Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
          have he : Complex.exp (((α / 2 : ℝ) : ℂ) * (-I)) =
              Complex.exp (((-α / 2 : ℝ) : ℂ) * I) := by congr 1; push_cast; ring
          rw [he]
          calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (((-α / 2 : ℝ) : ℂ) * I) =
              -(I * I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                Complex.exp (((-α / 2 : ℝ) : ℂ) * I) := by rw [Complex.I_mul_I]; ring
            _ = -I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * I *
                Complex.exp (((-α / 2 : ℝ) : ℂ) * I)) := by ring
        · simp only [kaufmanUkUpVec_def, kaufmanUkDownVec_def, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Complex.star_def, map_mul, Complex.conj_ofReal,
            Complex.conj_I, ← Complex.exp_conj, map_neg]
          have he : Complex.exp (-(((α / 2 : ℝ) : ℂ) * (-I))) =
              Complex.exp (-(((-α / 2 : ℝ) : ℂ) * I)) := by congr 1; push_cast; ring
          rw [he]; ring
      rw [hc1, hc2, hc3]; ring
    have htri_neg : Real.cosh γ = kaufmanMkDiag a bDual (-w) ∧
        Real.sinh γ * Real.cos (-α) =
          Real.cos (-w) * Real.sinh (2 * a) * Real.cosh (2 * bDual) -
            Real.cosh (2 * a) * Real.sinh (2 * bDual) ∧
        Real.sinh γ * Real.sin (-α) = -Real.sin (-w) * Real.sinh (2 * a) := by
      refine ⟨by rw [kaufmanMkDiag_def, Real.cos_neg, ← kaufmanMkDiag_def]; exact htri.1,
        by rw [Real.cos_neg, Real.cos_neg]; exact htri.2.1,
        by rw [Real.sin_neg, Real.sin_neg, mul_neg, htri.2.2]; ring⟩
    rw [hconj_vec, Matrix.mulVec_smul,
      kaufmanV0Rot_mulVec_blochVec hn pos a bDual (-w) (kaufmanUkDownVec (-α)) _ hbc_neg
        (kaufmanMk_mulVec_ukDownVec a bDual (-w) γ (-α) htri_neg.1 htri_neg.2.1 htri_neg.2.2),
      smul_comm]

/-- **Real orthogonal block-diagonalization of $V_0^\pm$**: choosing $\theta_r = \delta(w_r)$ gives
$T^\pm V_0^\pm (T^\pm)^{\mathsf{T}} = \bigoplus_{r=0}^{n-1} R_{\gamma_r^\pm}$ for all
$n \ge 1$, $a \ge 0$, $\bar{b} > 0$. -/
theorem kaufmanOrthogParam_conj_v0Rot {n : ℕ} (hn : 1 ≤ n) (pos : Bool) {a bDual : ℝ}
    (ha : 0 ≤ a) (hbDual : 0 < bDual) :
    let T := kaufmanOrthogParam n pos (fun t ↦ kaufmanDelta a bDual (kaufmanModeFreq n pos t))
    T.map Complex.ofReal * kaufmanV0Rot n pos a bDual * (Tᵀ).map Complex.ofReal =
      kaufmanDiagRot n (kaufmanSectorGamma n pos a bDual) := by
  intro T
  set θ : Fin n → ℝ := fun t ↦ kaufmanDelta a bDual (kaufmanModeFreq n pos t)
  set γ : Fin n → ℝ := kaufmanSectorGamma n pos a bDual
  have hinv_sqrt2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = (Real.sqrt 2 : ℂ) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hR : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
      calc (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by rw [h2]
        _ = Real.sqrt 2 := inv_mul_cancel_left₀ hne _
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, hR]
  have hrow_action : ∀ (r : Fin n),
      let y : Fin (2 * n) → ℂ := fun j ↦ (T ⟨2 * r.val, by omega⟩ j : ℂ)
      let x : Fin (2 * n) → ℂ := fun j ↦ (T ⟨2 * r.val + 1, by omega⟩ j : ℂ)
      kaufmanV0Rot n pos a bDual *ᵥ y =
        (Real.cosh (γ r) : ℂ) • y + (-I * (Real.sinh (γ r) : ℂ)) • x ∧
      kaufmanV0Rot n pos a bDual *ᵥ x =
        (I * (Real.sinh (γ r) : ℂ)) • y + (Real.cosh (γ r) : ℂ) • x := by
    intro r y x
    have hpair := modePsi_eig_pair hn pos ha hbDual r
    set ψ := kaufmanModePsi n pos θ r
    set ψc : Fin (2 * n) → ℂ := fun j ↦ star (ψ j)
    have hx_eq : x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ψ + ψc) := by
      ext j
      have hd : (2 * r.val + 1) / 2 = r.val := by omega
      have hm : (2 * r.val + 1) % 2 ≠ 0 := by omega
      have hTj : T ⟨2 * r.val + 1, by omega⟩ j = Real.sqrt 2 * (ψ j).re := by
        dsimp only [T, kaufmanOrthogParam]
        simp only [Matrix.of_apply, hd, r.isLt, ↓reduceDIte, hm, ↓reduceIte, Fin.eta]
        rfl
      change (T ⟨2 * r.val + 1, by omega⟩ j : ℂ) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ j + star (ψ j))
      rw [hTj, Complex.ofReal_mul]
      have hre : ((ψ j).re : ℂ) = (ψ j + star (ψ j)) / 2 := by
        have hadd := Complex.add_conj (ψ j)
        rw [Complex.star_def, hadd, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      rw [hre, ← hinv_sqrt2]; ring
    have hy_eq : y = ((-I) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • (ψ - ψc) := by
      ext j
      have hd : (2 * r.val) / 2 = r.val := by omega
      have hm : (2 * r.val) % 2 = 0 := by omega
      have hTj : T ⟨2 * r.val, by omega⟩ j = Real.sqrt 2 * (ψ j).im := by
        dsimp only [T, kaufmanOrthogParam]
        simp only [Matrix.of_apply, hd, r.isLt, ↓reduceDIte, hm, ↓reduceIte, Fin.eta]
        rfl
      change (T ⟨2 * r.val, by omega⟩ j : ℂ) =
        (-I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * (ψ j - star (ψ j))
      rw [hTj, Complex.ofReal_mul]
      have him : ((ψ j).im : ℂ) = (-I) * (ψ j - star (ψ j)) / 2 := by
        have hsub := Complex.sub_conj (ψ j)
        rw [Complex.star_def, hsub, Complex.ofReal_mul, Complex.ofReal_ofNat]
        calc ((ψ j).im : ℂ) = -(I * I) * ((ψ j).im : ℂ) := by rw [Complex.I_mul_I]; ring
          _ = -I * (2 * ((ψ j).im : ℂ) * I) / 2 := by ring
      rw [him, ← hinv_sqrt2]; ring
    have hch : (Real.cosh (γ r) : ℂ) = ((Real.exp (γ r) : ℂ) + (Real.exp (-γ r) : ℂ)) / 2 := by
      exact_mod_cast Real.cosh_eq (γ r)
    have hsh : (Real.sinh (γ r) : ℂ) = ((Real.exp (γ r) : ℂ) - (Real.exp (-γ r) : ℂ)) / 2 := by
      exact_mod_cast Real.sinh_eq (γ r)
    have hp1 : kaufmanV0Rot n pos a bDual *ᵥ ψ = (Real.exp (γ r) : ℂ) • ψ := hpair.1
    have hp2 : kaufmanV0Rot n pos a bDual *ᵥ ψc = (Real.exp (-γ r) : ℂ) • ψc := hpair.2
    constructor
    · rw [hy_eq, Matrix.mulVec_smul, Matrix.mulVec_sub, hp1, hp2, hx_eq]
      ext j; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, hch, hsh]
      ring_nf
    · rw [hx_eq, Matrix.mulVec_smul, Matrix.mulVec_add, hp1, hp2, hy_eq]
      ext j; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, hch, hsh]
      ring_nf; rw [Complex.I_sq]; ring
  have hdot : ∀ i k : Fin (2 * n),
      (∑ j : Fin (2 * n), (T i j : ℂ) * (T k j : ℂ)) = if i = k then 1 else 0 := fun i k ↦ by
    have h : (T * Tᵀ) i k = (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) i k :=
      congrFun (congrFun (kaufmanOrthogParam_mul_transpose hn pos θ) i) k
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [Matrix.transpose_apply] at h
    have hC := congrArg Complex.ofReal h
    rw [Complex.ofReal_sum] at hC
    simp only [Complex.ofReal_mul] at hC
    rw [hC]; split_ifs <;> simp
  let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun ⟨t, v⟩ ↦ ⟨2 * t.val + v.val, by omega⟩
      invFun := fun k ↦ (⟨k.val / 2, by omega⟩, ⟨k.val % 2, Nat.mod_lt _ two_pos⟩)
      left_inv := fun ⟨t, v⟩ ↦ by ext <;> dsimp only <;> omega
      right_inv := fun k ↦ Fin.ext (by dsimp only; omega) }
  ext i k
  obtain ⟨⟨r, p⟩, rfl⟩ := eIdx.surjective i
  obtain ⟨⟨s, q⟩, rfl⟩ := eIdx.surjective k
  dsimp only [eIdx, Equiv.coe_fn_mk]
  rw [kaufmanDiagRot_block]
  have hmul : (T.map Complex.ofReal * kaufmanV0Rot n pos a bDual * (Tᵀ).map Complex.ofReal)
      ⟨2 * r.val + p.val, by omega⟩ ⟨2 * s.val + q.val, by omega⟩ =
      ∑ j : Fin (2 * n), (T ⟨2 * r.val + p.val, by omega⟩ j : ℂ) *
        (kaufmanV0Rot n pos a bDual *ᵥ (fun l ↦ (T ⟨2 * s.val + q.val, by omega⟩ l : ℂ))) j := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmul]
  have hact := hrow_action s
  have hev_ne_odd : ∀ (a' b' : Fin n),
      (⟨2 * a'.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * b'.val + 1, by omega⟩ := fun a' b' h ↦ by
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  have hev_eq_iff : ∀ (a' b' : Fin n),
      ((⟨2 * a'.val, by omega⟩ : Fin (2 * n)) = ⟨2 * b'.val, by omega⟩) ↔ a' = b' := fun a' b' ↦
    ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega),
      fun h ↦ by subst h; rfl⟩
  have hodd_eq_iff : ∀ (a' b' : Fin n),
      ((⟨2 * a'.val + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * b'.val + 1, by omega⟩) ↔ a' = b' :=
    fun a' b' ↦
    ⟨fun h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega),
      fun h ↦ by subst h; rfl⟩
  have hsum_comb : ∀ (i₁ i₂ i₃ : Fin (2 * n)) (c₁ c₂ : ℂ),
      (∑ j : Fin (2 * n), (T i₁ j : ℂ) * (c₁ * (T i₂ j : ℂ) + c₂ * (T i₃ j : ℂ))) =
        c₁ * (if i₁ = i₂ then 1 else 0) + c₂ * (if i₁ = i₃ then 1 else 0) :=
    fun i₁ i₂ i₃ c₁ c₂ ↦ by
    calc (∑ j : Fin (2 * n), (T i₁ j : ℂ) * (c₁ * (T i₂ j : ℂ) + c₂ * (T i₃ j : ℂ))) =
          c₁ * (∑ j : Fin (2 * n), (T i₁ j : ℂ) * (T i₂ j : ℂ)) +
            c₂ * (∑ j : Fin (2 * n), (T i₁ j : ℂ) * (T i₃ j : ℂ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = c₁ * (if i₁ = i₂ then 1 else 0) + c₂ * (if i₁ = i₃ then 1 else 0) := by
          rw [hdot i₁ i₂, hdot i₁ i₃]
  rcases fin_two_cases p with rfl | rfl <;>
    rcases fin_two_cases q with rfl | rfl <;>
    simp only [Fin.val_zero, Fin.val_one, add_zero]
  · rw [hact.1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum_comb]
    simp only [hev_eq_iff, hev_ne_odd, ↓reduceIte, mul_zero, add_zero]
    by_cases hrs : r = s
    · subst hrs; simp [kaufmanRot2_def]
    · simp [hrs]
  · rw [hact.2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum_comb]
    simp only [hev_eq_iff, hev_ne_odd, ↓reduceIte, mul_zero, add_zero]
    by_cases hrs : r = s
    · subst hrs; simp [kaufmanRot2_def]
    · simp [hrs]
  · rw [hact.1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum_comb]
    simp only [hodd_eq_iff, (hev_ne_odd _ _).symm, ↓reduceIte, mul_zero, zero_add]
    by_cases hrs : r = s
    · subst hrs; simp [kaufmanRot2_def]
    · simp [hrs]
  · rw [hact.2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum_comb]
    simp only [hodd_eq_iff, (hev_ne_odd _ _).symm, ↓reduceIte, mul_zero, zero_add]
    by_cases hrs : r = s
    · subst hrs; simp [kaufmanRot2_def]
    · simp [hrs]

/-! ### 2. Cartan–Dieudonné Householder Unitary Spinor Lift for $O(2n, \mathbb{R})$ -/

private noncomputable def householderMat {m : ℕ} (u : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec u u

private lemma householderMat_transpose {m : ℕ} (u : Fin m → ℝ) :
    (householderMat u)ᵀ = householderMat u := by
  ext i j
  simp only [householderMat, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, eq_comm, mul_comm]

private lemma householderMat_mul_self {m : ℕ} {u : Fin m → ℝ} (hu : u ⬝ᵥ u = 1) :
    householderMat u * householderMat u = 1 := by
  ext i j
  simp only [Matrix.mul_apply, householderMat, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Matrix.one_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum : (∑ x : Fin m, 2 * (u i * u x) * (2 * (u x * u j))) = 4 * u i * u j * (u ⬝ᵥ u) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum, hu]; ring

private lemma householderMat_det {m : ℕ} {u : Fin m → ℝ} (hu : u ⬝ᵥ u = 1) :
    (householderMat u).det = -1 := by
  have heq : householderMat u =
      1 + Matrix.replicateCol Unit ((-2 : ℝ) • u) * Matrix.replicateRow Unit u := by
    ext i j
    simp [householderMat, Matrix.mul_apply, Matrix.vecMulVec_apply]
    ring
  rw [heq, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul, hu]
  ring

private lemma householderMat_mulVec {m : ℕ} (u v : Fin m → ℝ) :
    householderMat u *ᵥ v = v - (2 * (u ⬝ᵥ v)) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, householderMat, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.sub_apply,
    Pi.smul_apply]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_mulVec_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ ((Mᵀ * M) *ᵥ y) := by
  have hL : (M *ᵥ x) ⬝ᵥ (M *ᵥ y) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m, x j * (M i j * M i l * y l) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hR : x ⬝ᵥ ((Mᵀ * M) *ᵥ y) =
      ∑ j : Fin m, ∑ i : Fin m, ∑ l : Fin m, x j * (M i j * M i l * y l) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hinner : ∀ l : Fin m,
        x j * ((Mᵀ * M) j l * y l) = ∑ i : Fin m, x j * (M i j * M i l * y l) := fun l ↦ by
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply]
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hL, hR, Finset.sum_comm]

private lemma cartan_dieudonne_real {m : ℕ} (O : Matrix (Fin m) (Fin m) ℝ)
    (hO : O * Oᵀ = 1) :
    ∃ us : List (Fin m → ℝ), (∀ u ∈ us, u ⬝ᵥ u = 1) ∧
      O = (us.map householderMat).prod := by
  have haux : ∀ (k : ℕ), k ≤ m → ∀ (M : Matrix (Fin m) (Fin m) ℝ),
      M * Mᵀ = 1 → (∀ i : Fin m, i.val < m - k → M *ᵥ Pi.single i 1 = Pi.single i 1) →
      ∃ us : List (Fin m → ℝ), (∀ u ∈ us, u ⬝ᵥ u = 1) ∧
        (us.map householderMat).prod * M = 1 := by
    intro k
    induction k with
    | zero =>
      intro _ M _ hfix
      refine ⟨[], by simp, ?_⟩
      simp only [List.map_nil, List.prod_nil, one_mul]
      ext i j
      have hj := congrFun (hfix j (by omega)) i
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
      rw [hj, Matrix.one_apply, eq_comm]
    | succ k ih =>
      intro hk M hM hfix
      have hMtM : Mᵀ * M = 1 := mul_eq_one_comm.mp hM
      let i₀ : Fin m := ⟨m - (k + 1), by omega⟩
      let v : Fin m → ℝ := M *ᵥ Pi.single i₀ 1
      have hvv : v ⬝ᵥ v = 1 := by
        dsimp only [v]
        rw [dotProduct_mulVec_mulVec, hMtM, Matrix.one_mulVec, dotProduct_single, mul_one,
          Pi.single_eq_same]
      have hv_lt : ∀ j : Fin m, j.val < m - (k + 1) → v j = 0 := by
        intro j hj
        have hfixj := hfix j hj
        have h1 : v ⬝ᵥ Pi.single j (1 : ℝ) = (Pi.single i₀ (1 : ℝ)) ⬝ᵥ Pi.single j 1 := by
          dsimp only [v]
          calc (M *ᵥ Pi.single i₀ 1) ⬝ᵥ Pi.single j 1 =
                (M *ᵥ Pi.single i₀ 1) ⬝ᵥ (M *ᵥ Pi.single j 1) := by rw [hfixj]
            _ = Pi.single i₀ 1 ⬝ᵥ ((Mᵀ * M) *ᵥ Pi.single j 1) := dotProduct_mulVec_mulVec _ _ _
            _ = Pi.single i₀ 1 ⬝ᵥ Pi.single j 1 := by rw [hMtM, Matrix.one_mulVec]
        have hne : j ≠ i₀ := fun h ↦ by subst h; dsimp only [i₀] at hj; omega
        rw [dotProduct_single, mul_one, dotProduct_single, mul_one, Pi.single_eq_of_ne hne] at h1
        exact h1
      by_cases hv_eq : v = Pi.single i₀ 1
      · refine ih (by omega) M hM fun j hj ↦ ?_
        by_cases hlt : j.val < m - (k + 1)
        · exact hfix j hlt
        · have hji : j = i₀ := Fin.ext (by dsimp only [i₀]; omega)
          rw [hji]; exact hv_eq
      · let w : Fin m → ℝ := v - Pi.single i₀ 1
        have hw_ne : w ≠ 0 := sub_ne_zero.mpr hv_eq
        have hww_pos : 0 < w ⬝ᵥ w := by
          have hne0 : ∃ j : Fin m, w j ≠ 0 := by
            by_contra hall; push Not at hall; exact hw_ne (funext hall)
          rcases hne0 with ⟨j₀, hj₀⟩
          calc 0 < w j₀ * w j₀ := mul_self_pos.mpr hj₀
            _ ≤ ∑ j : Fin m, w j * w j :=
              Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ j₀)
        let u : Fin m → ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹ • w
        have hu : u ⬝ᵥ u = 1 := by
          dsimp only [u]
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
            ← mul_inv, Real.mul_self_sqrt hww_pos.le, inv_mul_cancel₀ hww_pos.ne']
        have hwv : 2 * (w ⬝ᵥ v) = w ⬝ᵥ w := by
          dsimp only [w]
          simp only [sub_dotProduct, dotProduct_sub, hvv, dotProduct_single, single_dotProduct,
            Pi.sub_apply, Pi.single_eq_same, mul_one, one_mul]
          ring
        have hHu_v : householderMat u *ᵥ v = Pi.single i₀ 1 := by
          rw [householderMat_mulVec]
          dsimp only [u]
          rw [smul_dotProduct, smul_eq_mul, smul_smul,
            show 2 * ((Real.sqrt (w ⬝ᵥ w))⁻¹ * (w ⬝ᵥ v)) * (Real.sqrt (w ⬝ᵥ w))⁻¹ =
              ((Real.sqrt (w ⬝ᵥ w))⁻¹ * (Real.sqrt (w ⬝ᵥ w))⁻¹) * (2 * (w ⬝ᵥ v)) by ring,
            ← mul_inv, Real.mul_self_sqrt hww_pos.le, hwv, inv_mul_cancel₀ hww_pos.ne', one_smul]
          dsimp only [w]; abel
        have hHu_lt : ∀ j : Fin m, j.val < m - (k + 1) →
            householderMat u *ᵥ Pi.single j 1 = Pi.single j 1 := by
          intro j hj
          have hne : j ≠ i₀ := fun h ↦ by subst h; dsimp only [i₀] at hj; omega
          have huj : u j = 0 := by
            simp [u, w, hv_lt j hj, Pi.single_eq_of_ne hne]
          rw [householderMat_mulVec, dotProduct_single, mul_one, huj]; simp
        have hHM : (householderMat u * M) * (householderMat u * M)ᵀ = 1 := by
          rw [Matrix.transpose_mul, householderMat_transpose, ← Matrix.mul_assoc,
            Matrix.mul_assoc (householderMat u) M Mᵀ, hM, Matrix.mul_one,
            householderMat_mul_self hu]
        have hfix' : ∀ j : Fin m, j.val < m - k →
            (householderMat u * M) *ᵥ Pi.single j 1 = Pi.single j 1 := by
          intro j hj
          rw [← Matrix.mulVec_mulVec]
          by_cases hlt : j.val < m - (k + 1)
          · rw [hfix j hlt, hHu_lt j hlt]
          · have hji : j = i₀ := Fin.ext (by dsimp only [i₀]; omega)
            rw [hji]; exact hHu_v
        rcases ih (by omega) (householderMat u * M) hHM hfix' with ⟨us, hus, hprod⟩
        refine ⟨us ++ [u], ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with h1 | h2
          · exact hus x h1
          · rcases List.mem_singleton.mp h2 with rfl; exact hu
        · simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one, Matrix.mul_assoc]
          exact hprod
  rcases haux m le_rfl O hO (fun i hi ↦ by omega) with ⟨us, hus, hprod⟩
  refine ⟨us.reverse, fun u hu ↦ hus u (List.mem_reverse.mp hu), ?_⟩
  have hrev_mul : ∀ xs : List (Fin m → ℝ), (∀ u ∈ xs, u ⬝ᵥ u = 1) →
      (xs.reverse.map householderMat).prod * (xs.map householderMat).prod = 1 := by
    intro xs
    induction xs with
    | nil => simp
    | cons hd tl ih =>
      intro hxs
      have hhd : hd ⬝ᵥ hd = 1 := hxs hd List.mem_cons_self
      have htl := ih fun u hu ↦ hxs u (List.mem_cons_of_mem hd hu)
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      calc (tl.reverse.map householderMat).prod * householderMat hd *
            (householderMat hd * (tl.map householderMat).prod) =
          (tl.reverse.map householderMat).prod * (householderMat hd * householderMat hd) *
            (tl.map householderMat).prod := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [householderMat_mul_self hhd, Matrix.mul_one, htl]
  calc O = 1 * O := (Matrix.one_mul O).symm
    _ = ((us.reverse.map householderMat).prod * (us.map householderMat).prod) * O := by
        rw [hrev_mul us hus]
    _ = (us.reverse.map householderMat).prod * ((us.map householderMat).prod * O) := by
        rw [Matrix.mul_assoc]
    _ = (us.reverse.map householderMat).prod := by rw [hprod, Matrix.mul_one]

private lemma end_mul_apply {n : ℕ} (A B : QubitSpace n →ₗ[ℂ] QubitSpace n) (ψ : QubitSpace n) :
    (A * B) ψ = A (B ψ) := rfl

private noncomputable def householderSpinLift {n : ℕ} (u : Fin (2 * n) → ℝ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  kaufmanParity n * ∑ j : Fin (2 * n), (u j : ℂ) • kaufmanGamma n j

private lemma householderSpinLift_spec {n : ℕ} {u : Fin (2 * n) → ℝ} (hu : u ⬝ᵥ u = 1) :
    IsKaufmanSpinLift n ((householderMat u).map Complex.ofReal)
      (householderSpinLift u) (-householderSpinLift u) ∧
    (∀ ψ φ : QubitSpace n,
      inner ℂ (householderSpinLift u ψ) φ = inner ℂ ψ ((-householderSpinLift u) φ)) ∧
    (-householderSpinLift u) * kaufmanParity n * householderSpinLift u =
      ((householderMat u).det : ℂ) • kaufmanParity n := by
  set G : QubitSpace n →ₗ[ℂ] QubitSpace n := ∑ j : Fin (2 * n), (u j : ℂ) • kaufmanGamma n j
  have hG_anti : kaufmanParity n * G = -(G * kaufmanParity n) := by
    dsimp only [G]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_neg, kaufmanParity_anticomm_gamma]
  have hGk_anti : ∀ k : Fin (2 * n),
      G * kaufmanGamma n k + kaufmanGamma n k * G = (2 * (u k : ℂ)) • 1 := fun k ↦ by
    dsimp only [G]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc (∑ j : Fin (2 * n), ((u j : ℂ) • kaufmanGamma n j * kaufmanGamma n k +
          kaufmanGamma n k * ((u j : ℂ) • kaufmanGamma n j))) =
        ∑ j : Fin (2 * n), (u j : ℂ) • (kaufmanGamma n j * kaufmanGamma n k +
          kaufmanGamma n k * kaufmanGamma n j) := by
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
      _ = (2 * (u k : ℂ)) • 1 := by
          simp_rw [kaufmanGamma_anticomm]
          rw [Finset.sum_eq_single k]
          · simp [smul_smul, mul_comm]
          · intro j _ hjk; simp [hjk]
          · intro habs; exact absurd (Finset.mem_univ k) habs
  have hG_sq : G * G = 1 := by
    have hsum : G * G + G * G = (2 : ℂ) • 1 := by
      have hL : G * G = ∑ k : Fin (2 * n), G * ((u k : ℂ) • kaufmanGamma n k) := by
        conv_lhs => rhs; dsimp only [G]
        exact Finset.mul_sum _ _ _
      have hR : G * G = ∑ k : Fin (2 * n), ((u k : ℂ) • kaufmanGamma n k) * G := by
        conv_lhs => lhs; dsimp only [G]
        exact Finset.sum_mul _ _ _
      calc G * G + G * G =
            (∑ k : Fin (2 * n), G * ((u k : ℂ) • kaufmanGamma n k)) +
              (∑ k : Fin (2 * n), ((u k : ℂ) • kaufmanGamma n k) * G) := by
            conv_lhs =>
              lhs; rw [hL]
            conv_lhs =>
              rhs; rw [hR]
        _ = ∑ k : Fin (2 * n),
              (u k : ℂ) • (G * kaufmanGamma n k + kaufmanGamma n k * G) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
        _ = ∑ k : Fin (2 * n), (2 * ((u k : ℂ) * (u k : ℂ))) •
              (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hGk_anti k, smul_smul]; congr 1; ring
        _ = (2 : ℂ) • 1 := by
            rw [← Finset.sum_smul, ← Finset.mul_sum]
            have huC : (∑ k : Fin (2 * n), (u k : ℂ) * (u k : ℂ)) = 1 := by exact_mod_cast hu
            rw [huC, mul_one]
    have h2 : (2 : ℂ) • (G * G) = (2 : ℂ) • (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) := by
      rw [two_smul]; exact hsum
    have hinv := congrArg ((2⁻¹ : ℂ) • ·) h2
    simpa [smul_smul] using hinv
  have hS_sq : householderSpinLift u * householderSpinLift u = -1 := by
    change (kaufmanParity n * G) * (kaufmanParity n * G) = -1
    calc (kaufmanParity n * G) * (kaufmanParity n * G) =
          kaufmanParity n * (G * kaufmanParity n) * G := by simp [mul_assoc]
      _ = kaufmanParity n * (-(kaufmanParity n * G)) * G := by rw [← neg_eq_iff_eq_neg.mpr hG_anti]
      _ = -((kaufmanParity n * kaufmanParity n) * (G * G)) := by
            rw [mul_neg, neg_mul, ← mul_assoc, ← mul_assoc]
      _ = -(1 * (G * G)) := by rw [kaufmanParity_mul_self]
      _ = -1 := by rw [one_mul, hG_sq]
  have hS_inv1 : householderSpinLift u * (-householderSpinLift u) = 1 := by
    rw [mul_neg, hS_sq, neg_neg]
  have hS_inv2 : (-householderSpinLift u) * householderSpinLift u = 1 := by
    rw [neg_mul, hS_sq, neg_neg]
  have hG_herm : ∀ ψ φ : QubitSpace n, inner ℂ (G ψ) φ = inner ℂ ψ (G φ) := by
    intro ψ φ
    dsimp only [G]
    rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_kaufmanGamma_left]
  refine ⟨⟨hS_inv1, hS_inv2, fun k ↦ ?_⟩, fun ψ φ ↦ ?_, ?_⟩
  · have hGkG : G * kaufmanGamma n k * G = (2 * (u k : ℂ)) • G - kaufmanGamma n k := by
      have h1 : G * kaufmanGamma n k = (2 * (u k : ℂ)) • 1 - kaufmanGamma n k * G :=
        eq_sub_of_add_eq (hGk_anti k)
      rw [h1, sub_mul, smul_mul_assoc, one_mul, mul_assoc, hG_sq, mul_one]
    change (-(kaufmanParity n * G)) * kaufmanGamma n k * (kaufmanParity n * G) =
      ∑ j : Fin (2 * n), ((householderMat u).map Complex.ofReal) k j • kaufmanGamma n j
    calc (-(kaufmanParity n * G)) * kaufmanGamma n k * (kaufmanParity n * G) =
          (G * kaufmanParity n) * kaufmanGamma n k * (kaufmanParity n * G) := by
            rw [hG_anti, neg_neg]
      _ = G * (kaufmanParity n * kaufmanGamma n k) * kaufmanParity n * G := by simp [mul_assoc]
      _ = -(G * kaufmanGamma n k * (kaufmanParity n * kaufmanParity n) * G) := by
            rw [kaufmanParity_anticomm_gamma]; simp [mul_assoc]
      _ = -(G * kaufmanGamma n k * G) := by rw [kaufmanParity_mul_self, mul_one]
      _ = kaufmanGamma n k - (2 * (u k : ℂ)) • G := by rw [hGkG, neg_sub]
      _ = ∑ j : Fin (2 * n), ((householderMat u).map Complex.ofReal) k j • kaufmanGamma n j := by
            dsimp only [G]
            rw [Finset.smul_sum]
            have h1 : kaufmanGamma n k =
                ∑ j : Fin (2 * n), (if k = j then (1 : ℂ) else 0) • kaufmanGamma n j := by
              simp
            conv_lhs => rw [h1]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Matrix.map_apply, householderMat, Matrix.sub_apply, Matrix.one_apply,
              Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Complex.ofReal_sub,
              Complex.ofReal_mul, Complex.ofReal_ofNat, smul_smul, sub_smul]
            congr 1
            · split_ifs <;> simp
            · congr 1; ring
  · change inner ℂ ((kaufmanParity n * G) ψ) φ = inner ℂ ψ ((-(kaufmanParity n * G)) φ)
    rw [end_mul_apply, inner_kaufmanParity_left, hG_herm, LinearMap.neg_apply, inner_neg_right,
      ← end_mul_apply, ← neg_eq_iff_eq_neg.mpr hG_anti, LinearMap.neg_apply, inner_neg_right]
  · rw [householderMat_det hu]
    change (-(kaufmanParity n * G)) * kaufmanParity n * (kaufmanParity n * G) =
      ((-1 : ℝ) : ℂ) • kaufmanParity n
    calc (-(kaufmanParity n * G)) * kaufmanParity n * (kaufmanParity n * G) =
          -(kaufmanParity n * G * (kaufmanParity n * kaufmanParity n) * G) := by
            rw [neg_mul, neg_mul, ← mul_assoc]; simp [mul_assoc]
      _ = -(kaufmanParity n * G * 1 * G) := by rw [kaufmanParity_mul_self]
      _ = -(kaufmanParity n * (G * G)) := by rw [mul_one, mul_assoc]
      _ = ((-1 : ℝ) : ℂ) • kaufmanParity n := by rw [hG_sq, mul_one]; simp

/-- **Cartan–Dieudonné unitary spinor lift**: every real orthogonal matrix
$O \in O(2n, \mathbb{R})$ lifts to a unitary operator $S$ on `QubitSpace n` satisfying
$S^{-1} \Gamma_k S = \sum_j O_{kj} \Gamma_j$ and
$S^{-1} U_X S = (\det O)\, U_X$. -/
theorem exists_unitary_kaufmanSpinLift {n : ℕ} (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hO : O * Oᵀ = 1) :
    ∃ S S_inv : QubitSpace n →ₗ[ℂ] QubitSpace n,
      IsKaufmanSpinLift n (O.map Complex.ofReal) S S_inv ∧
      (∀ ψ φ : QubitSpace n, inner ℂ (S ψ) φ = inner ℂ ψ (S_inv φ)) ∧
      S_inv * kaufmanParity n * S = (O.det : ℂ) • kaufmanParity n := by
  rcases cartan_dieudonne_real O hO with ⟨us, hus, rfl⟩
  clear hO
  induction us with
  | nil =>
    refine ⟨1, 1, ⟨one_mul 1, one_mul 1, fun k ↦ ?_⟩, fun _ _ ↦ rfl, by simp⟩
    rw [one_mul, mul_one]
    change kaufmanGamma n k = ∑ j : Fin (2 * n), _ • kaufmanGamma n j
    simp [Matrix.one_apply]
  | cons u tl ih =>
    have hu : u ⬝ᵥ u = 1 := hus u List.mem_cons_self
    have htl : ∀ v ∈ tl, v ⬝ᵥ v = 1 := fun v hv ↦ hus v (List.mem_cons_of_mem u hv)
    rcases ih htl with ⟨S₂, S₂_inv, hlift₂, hunit₂, hpar₂⟩
    rcases householderSpinLift_spec hu with ⟨hlift₁, hunit₁, hpar₁⟩
    refine ⟨householderSpinLift u * S₂, S₂_inv * (-householderSpinLift u), ?_, ?_, ?_⟩
    · have hmul := hlift₁.mul hlift₂
      have hmap : ((householderMat u * (tl.map householderMat).prod).map Complex.ofReal) =
          (householderMat u).map Complex.ofReal *
            (tl.map householderMat).prod.map Complex.ofReal := by
        ext i j; simp [Matrix.mul_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      simpa only [List.map_cons, List.prod_cons, hmap] using hmul
    · intro ψ φ
      rw [end_mul_apply, hunit₁, hunit₂, ← end_mul_apply]
    · simp only [List.map_cons, List.prod_cons, Matrix.det_mul, Complex.ofReal_mul]
      calc (S₂_inv * (-householderSpinLift u)) * kaufmanParity n *
            (householderSpinLift u * S₂) =
            S₂_inv * ((-householderSpinLift u) * kaufmanParity n * householderSpinLift u) *
              S₂ := by simp [mul_assoc]
        _ = ((householderMat u).det : ℂ) • (S₂_inv * kaufmanParity n * S₂) := by
              rw [hpar₁, mul_smul_comm, smul_mul_assoc]
        _ = _ := by rw [hpar₂, smul_smul]

end Papers.arxiv_2504_09661
