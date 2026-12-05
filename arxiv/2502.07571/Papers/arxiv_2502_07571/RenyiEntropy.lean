module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Tzu-Chieh Wei, "Estimation
   of Nonlinear Physical Quantities By Measuring Ancillas", arXiv:2502.07571v1,
   https://arxiv.org/abs/2502.07571v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2502_07571.Transformations

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Rényi Entropy Estimation for Integer and `α > 1` Regimes (Sections 2, 3.1, and 3.2)

This module formalizes the von Neumann limit and Rényi entropy estimation theorems of Sections 2,
3.1, and 3.2 of arXiv:2502.07571 unconditionally under standard Lean axioms (the `0 < α < 1`
regime and purification circuit live in `Papers.«arxiv-2502.07571».RenyiSmallAlpha`):

1. **Von Neumann limit (`main.tex:97`)**: `tendsto_renyiEntropy_one` proves
   `lim_{α → 1} S_α(ρ) = S_v(ρ)`.
2. **Spectral scaling helpers**: `cfc_smul_eq`, `smul_rpow_eq`, `pi_div_four_smul_spec`,
   `rpow_isHermitian`, `pow_mul_rpow_eq`, `cfc_mul_rpow_eq_trace`.
3. **Purity, rank, and error propagation (Section 3.1, `main.tex:244-268`)**:
   `one_div_rank_le_re_trace_sq`, `re_trace_rpow_ge_trace_sq_rpow`,
   `re_trace_rpow_ge_trace_sq`, `abs_log_sub_log_le_two_mul_div`,
   `renyiEntropy_error_bound_of_trace_error`, `renyiEntropy_error_bound_rank`, and
   `renyiEntropy_log_scale_shift`.
4. **Non-integer `α > 1` (Section 3.2, `main.tex:271-420`)**:
   `odd_floor_decomp`, Case 1 (`c ∈ (0, 1)`, `renyi_case1_exact_ancillaProb`,
   `renyi_case1_exact_ancillaProb_unscaled`, `renyi_case1_protocol`), and Case 2 (`c ∈ (-1, 0)`,
   `renyi_case2_exact_ancillaProb`, `renyi_case2_protocol`).

## Main results

- `Papers.«arxiv-2502.07571».tendsto_renyiEntropy_one`
- `Papers.«arxiv-2502.07571».one_div_rank_le_re_trace_sq`
- `Papers.«arxiv-2502.07571».renyiEntropy_error_bound_of_trace_error`
- `Papers.«arxiv-2502.07571».renyiEntropy_error_bound_rank`
- `Papers.«arxiv-2502.07571».renyi_case1_protocol`
- `Papers.«arxiv-2502.07571».renyi_case2_protocol`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07571

open Matrix Finset Filter Topology Cslib.Quantum
open scoped Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### Part 1: Von Neumann Limit of Rényi Entropy (`main.tex:97`) -/

/-- **Limit `α → 1` of Rényi entropy (`main.tex:97`)**: for any density matrix `ρ`, the `α`-order
Rényi entropy `S_α(ρ)` converges to the von Neumann entropy `S_v(ρ)` as `α → 1` (`α ≠ 1`). -/
theorem tendsto_renyiEntropy_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    Tendsto (fun α : ℝ ↦ renyiEntropy α ρ) (𝓝[≠] (1 : ℝ)) (𝓝 (vonNeumannEntropy ρ)) := by
  let hH := hρ.posSemidef.isHermitian
  let S : Finset n := Finset.univ.filter fun i ↦ 0 < hH.eigenvalues i
  have hsum_pos : ∀ α : ℝ, 0 < α →
      ∑ i : n, (hH.eigenvalues i) ^ α = ∑ i ∈ S, (hH.eigenvalues i) ^ α := by
    intro α hα
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · have h0 : hH.eigenvalues i = 0 :=
        le_antisymm (not_lt.mp hi) (isDensityMatrix_eigenvalues_nonneg hρ i)
      rw [h0, Real.zero_rpow hα.ne']
  have hsum1 : ∑ i ∈ S, (hH.eigenvalues i) ^ (1 : ℝ) = 1 := by
    rw [← hsum_pos 1 zero_lt_one]
    simp_rw [Real.rpow_one]
    exact isDensityMatrix_sum_eigenvalues_eq_one hρ
  have hF_deriv : HasDerivAt (fun α : ℝ ↦ ∑ i ∈ S, (hH.eigenvalues i) ^ α)
      (∑ i ∈ S, Real.log (hH.eigenvalues i) * hH.eigenvalues i) 1 := by
    have hterm : ∀ i ∈ S, HasDerivAt (fun α : ℝ ↦ (hH.eigenvalues i) ^ α)
        (Real.log (hH.eigenvalues i) * hH.eigenvalues i) 1 := by
      intro i hi
      have hpos : 0 < hH.eigenvalues i := (Finset.mem_filter.mp hi).2
      have hd := (hasDerivAt_id (1 : ℝ)).const_rpow hpos
      simpa only [id_eq, mul_one, Real.rpow_one] using hd
    exact HasDerivAt.fun_sum hterm
  have hlog_deriv : HasDerivAt (fun α : ℝ ↦ Real.log (∑ i ∈ S, (hH.eigenvalues i) ^ α))
      (∑ i ∈ S, Real.log (hH.eigenvalues i) * hH.eigenvalues i) 1 := by
    have h := hF_deriv.log (by rw [hsum1]; exact one_ne_zero)
    simpa only [hsum1, div_one] using h
  have hvn : -(∑ i ∈ S, Real.log (hH.eigenvalues i) * hH.eigenvalues i) =
      vonNeumannEntropy ρ := by
    rw [vonNeumannEntropy_eq_sum_negMulLog hH, ← Finset.sum_neg_distrib,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [Real.negMulLog]; ring
    · have h0 : hH.eigenvalues i = 0 :=
        le_antisymm (not_lt.mp hi) (isDensityMatrix_eigenvalues_nonneg hρ i)
      rw [h0, Real.negMulLog]; ring
  have hslope := hasDerivAt_iff_tendsto_slope.mp hlog_deriv
  have hneg := hslope.neg
  rw [hvn] at hneg
  refine hneg.congr' ?_
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝[≠] (1 : ℝ) :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hmem, self_mem_nhdsWithin] with α hα0 hα1
  rw [renyiEntropy_eq_div_log_sum_eigenvalues hρ.posSemidef α, hsum_pos α hα0, slope_def_field,
    hsum1, Real.log_one, sub_zero]
  have hne : α - 1 ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hα1)
  have hne' : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm (Set.mem_compl_singleton_iff.mp hα1))
  field_simp [hne, hne']; ring

/-! ### Part 2: Spectral Functional Calculus Scaling Helpers -/

private theorem ofReal_smul_eq_real_smul_vec {n : Type*} (r : ℝ) (v : n → ℂ) :
    r • v = (r : ℂ) • v := by
  ext j; simp [Complex.real_smul]

private theorem posSemidef_ofReal_smul {n : Type*}
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef := by
  have heq : (c : ℂ) • A = c • A := by ext i j; simp [Complex.real_smul]
  rw [heq]
  exact hA.smul hc

/-- Scaling a Hermitian matrix by a real scalar `c` inside the real continuous functional calculus:
`cfc f (c • A) = cfc (fun x ↦ f (c * x)) A`. -/
theorem cfc_smul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    cfc f ((c : ℂ) • A) = cfc (fun x : ℝ ↦ f (c * x)) A := by
  have hcA : ((c : ℂ) • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
  refine eq_of_mulVec_eigenvectorBasis_eq hA fun i ↦ ?_
  have heig : ((c : ℂ) • A).toEuclideanLin (hA.eigenvectorBasis i) =
      ((c * hA.eigenvalues i : ℝ) : ℂ) • hA.eigenvectorBasis i := by
    ext k
    change (((c : ℂ) • A) *ᵥ (hA.eigenvectorBasis i).ofLp) k =
      ((c * hA.eigenvalues i : ℝ) : ℂ) * (hA.eigenvectorBasis i).ofLp k
    rw [Matrix.smul_mulVec, hA.mulVec_eigenvectorBasis, Pi.smul_apply, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast; ring
  have hlhs := congrArg WithLp.ofLp
    (hcA.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig)
  change cfc f ((c : ℂ) • A) *ᵥ (hA.eigenvectorBasis i).ofLp =
    (f (c * hA.eigenvalues i) : ℂ) • (hA.eigenvectorBasis i).ofLp at hlhs
  rw [hlhs, cfc_mulVec_eigenvector]

/-- Positive scalar factoring out of matrix real powers: for positive semidefinite `A`, `c > 0`,
and any real `s`, `(c • A) ^ s = (c ^ s) • A ^ s`. -/
theorem smul_rpow_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ((c : ℂ) • A) ^ s = ((c ^ s : ℝ) : ℂ) • A ^ s := by
  have hcA_psd : ((c : ℂ) • A).PosSemidef := posSemidef_ofReal_smul hA hc.le
  rw [CFC.rpow_eq_cfc_real hcA_psd.nonneg, CFC.rpow_eq_cfc_real hA.nonneg,
    cfc_smul_eq hA.isHermitian c]
  refine eq_of_mulVec_eigenvectorBasis_eq hA.isHermitian fun i ↦ ?_
  rw [Matrix.smul_mulVec, cfc_mulVec_eigenvector, cfc_mulVec_eigenvector, smul_smul]
  congr 1
  rw [Real.mul_rpow hc.le (hA.eigenvalues_nonneg i)]; push_cast; rfl

/-- Any real power `A ^ s` of a positive semidefinite matrix `A` is Hermitian. -/
theorem rpow_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (s : ℝ) : (A ^ s).IsHermitian := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg]
  exact (IsSelfAdjoint.cfc (R := ℝ) (f := fun x : ℝ ↦ x ^ s) (a := A)).isHermitian

/-- Natural power times real power for a positive definite matrix `A`:
`A ^ k * A ^ s = A ^ (k + s)`. -/
theorem pow_mul_rpow_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (hpd : ∀ i : n, 0 < hA.isHermitian.eigenvalues i) (k : ℕ) (s : ℝ) :
    A ^ k * A ^ s = A ^ ((k : ℝ) + s) := by
  have hH := hA.isHermitian
  rw [CFC.rpow_eq_cfc_real hA.nonneg, CFC.rpow_eq_cfc_real hA.nonneg]
  refine eq_of_mulVec_eigenvectorBasis_eq hH fun i ↦ ?_
  have hpow_mv : ∀ m : ℕ, A ^ m *ᵥ (hH.eigenvectorBasis i).ofLp =
      ((hH.eigenvalues i ^ m : ℝ) : ℂ) • (hH.eigenvectorBasis i).ofLp := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hH.mulVec_eigenvectorBasis,
        ofReal_smul_eq_real_smul_vec, Matrix.mulVec_smul, ih, smul_smul]
      congr 1; push_cast; ring
  rw [← Matrix.mulVec_mulVec, cfc_mulVec_eigenvector, Matrix.mulVec_smul, hpow_mv k,
    cfc_mulVec_eigenvector, smul_smul]
  congr 1
  have hi := hpd i
  rw [← Complex.ofReal_mul, mul_comm, ← Real.rpow_natCast (hH.eigenvalues i) k,
    ← Real.rpow_add hi]

/-- Trace identity `Tr(ρ ^ s * ρ * ρ ^ s) = Tr(ρ ^ (2 s + 1))` for positive definite `ρ`. -/
theorem cfc_mul_rpow_eq_trace {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    (hpd : ∀ i : n, 0 < hρ.posSemidef.isHermitian.eigenvalues i) (s : ℝ) :
    (ρ ^ s * ρ * ρ ^ s).trace = (ρ ^ (2 * s + 1)).trace := by
  have hH := hρ.posSemidef.isHermitian
  have hprod : ρ ^ s * ρ * ρ ^ s = ρ ^ (2 * s + 1) := by
    rw [CFC.rpow_eq_cfc_real hρ.posSemidef.nonneg, CFC.rpow_eq_cfc_real hρ.posSemidef.nonneg]
    refine eq_of_mulVec_eigenvectorBasis_eq hH fun i ↦ ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cfc_mulVec_eigenvector,
      Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis, ofReal_smul_eq_real_smul_vec,
      Matrix.mulVec_smul, Matrix.mulVec_smul,
      cfc_mulVec_eigenvector, cfc_mulVec_eigenvector, smul_smul, smul_smul]
    congr 1
    have hi := hpd i
    have hpow : (hH.eigenvalues i) ^ s * (hH.eigenvalues i * (hH.eigenvalues i) ^ s) =
        (hH.eigenvalues i) ^ (2 * s + 1) := by
      calc
        (hH.eigenvalues i) ^ s * (hH.eigenvalues i * (hH.eigenvalues i) ^ s)
            = ((hH.eigenvalues i) ^ s * (hH.eigenvalues i) ^ s) *
                (hH.eigenvalues i) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
        _ = (hH.eigenvalues i) ^ (s + s) * (hH.eigenvalues i) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hi]
        _ = (hH.eigenvalues i) ^ (2 * s + 1) := by
          rw [← Real.rpow_add hi]; ring_nf
    have hcomm : (((hH.eigenvalues i) ^ s : ℝ) : ℂ) *
        ((hH.eigenvalues i : ℂ) * (((hH.eigenvalues i) ^ s : ℝ) : ℂ)) =
        (((hH.eigenvalues i) ^ (2 * s + 1) : ℝ) : ℂ) := by exact_mod_cast hpow
    rw [← hcomm]; ring
  rw [hprod]

/-- Spectral bounds for `A = (π / 4) • ρ` when every eigenvalue of the density matrix `ρ` is at
least `ρ_min > 0`: `A` is Hermitian and positive semidefinite, `‖A‖ ≤ 1`, `κ = 4 / (π ρ_min) ≥ 1`,
and `κ⁻¹ • 1 ≤ A ≤ 1`. -/
theorem pi_div_four_smul_spec {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min : ℝ} (hmin0 : 0 < ρ_min)
    (hmin : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i) :
    let A : Matrix n n ℂ := ((Real.pi / 4 : ℝ) : ℂ) • ρ
    let κ : ℝ := 4 / (Real.pi * ρ_min)
    A.IsHermitian ∧ A.PosSemidef ∧ ‖A‖ ≤ 1 ∧ 1 ≤ κ ∧
      (((κ⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ 1) := by
  intro A κ
  have hpi4_pos : 0 < Real.pi / 4 := by positivity
  have hpi4_lt1 : Real.pi / 4 < 1 := by linarith [Real.pi_lt_d2]
  have hρmin_le1 : ρ_min ≤ 1 := by
    have hex : ∃ i : n, 0 < hρ.posSemidef.isHermitian.eigenvalues i := by
      by_contra hall
      push Not at hall
      linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hall i,
        isDensityMatrix_sum_eigenvalues_eq_one hρ]
    obtain ⟨i₀, _⟩ := hex
    exact (hmin i₀).trans (isDensityMatrix_eigenvalues_le_one hρ i₀)
  have hA_herm : A.IsHermitian := by
    dsimp only [A]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hρ.posSemidef.isHermitian.eq,
      Complex.star_def, Complex.conj_ofReal]
  have hA_psd : A.PosSemidef := posSemidef_ofReal_smul hρ.posSemidef hpi4_pos.le
  have hA_norm : ‖A‖ ≤ 1 := by
    dsimp only [A]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hpi4_pos.le]
    calc
      (Real.pi / 4) * ‖ρ‖ ≤ (Real.pi / 4) * 1 :=
        mul_le_mul_of_nonneg_left (isDensityMatrix_norm_le_one hρ) hpi4_pos.le
      _ ≤ 1 := by linarith
  have hκ_ge1 : 1 ≤ κ := by
    dsimp only [κ]
    rw [one_le_div (by positivity)]
    nlinarith [Real.pi_lt_d2]
  have hκ_inv : κ⁻¹ = (Real.pi / 4) * ρ_min := by
    dsimp only [κ]; field_simp [Real.pi_ne_zero, hmin0.ne']
  have hlo : (((κ⁻¹ : ℝ) : ℂ) • (1 : Matrix n n ℂ)) ≤ A := by
    rw [hκ_inv, Matrix.le_iff]
    have hdiff : A - ((((Real.pi / 4) * ρ_min : ℝ) : ℂ) • (1 : Matrix n n ℂ)) =
        cfc (fun x : ℝ ↦ (Real.pi / 4) * (x - ρ_min)) ρ := by
      refine eq_of_mulVec_eigenvectorBasis_eq hρ.posSemidef.isHermitian fun i ↦ ?_
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hρ.posSemidef.isHermitian.mulVec_eigenvectorBasis, ofReal_smul_eq_real_smul_vec,
        cfc_mulVec_eigenvector, smul_smul, ← sub_smul]
      congr 1; push_cast; ring
    rw [hdiff]
    refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x hx ↦ ?_)
    rw [hρ.posSemidef.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact mul_nonneg hpi4_pos.le (sub_nonneg.mpr (hmin i))
  have hhi : A ≤ 1 := by
    rw [Matrix.le_iff]
    have hdiff : (1 : Matrix n n ℂ) - A = cfc (fun x : ℝ ↦ 1 - (Real.pi / 4) * x) ρ := by
      refine eq_of_mulVec_eigenvectorBasis_eq hρ.posSemidef.isHermitian fun i ↦ ?_
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        hρ.posSemidef.isHermitian.mulVec_eigenvectorBasis, ofReal_smul_eq_real_smul_vec,
        cfc_mulVec_eigenvector, smul_smul,
        show (hρ.posSemidef.isHermitian.eigenvectorBasis i).ofLp -
            (((Real.pi / 4 : ℝ) : ℂ) * (hρ.posSemidef.isHermitian.eigenvalues i : ℂ)) •
              (hρ.posSemidef.isHermitian.eigenvectorBasis i).ofLp =
          ((1 : ℂ) - ((Real.pi / 4 : ℝ) : ℂ) * (hρ.posSemidef.isHermitian.eigenvalues i : ℂ)) •
            (hρ.posSemidef.isHermitian.eigenvectorBasis i).ofLp by rw [sub_smul, one_smul]]
      congr 1; push_cast; ring
    rw [hdiff]
    refine Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x hx ↦ ?_)
    rw [hρ.posSemidef.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hle1 := isDensityMatrix_eigenvalues_le_one hρ i
    nlinarith
  exact ⟨hA_herm, hA_psd, hA_norm, hκ_ge1, hlo, hhi⟩

/-! ### Part 3: Section 3.1 — Purity, Rank, Moment Inequalities, and Error Propagation -/

/-- **Purity lower bound by inverse rank (`main.tex:255`)**: for any density matrix `ρ`,
`1 / r_ρ ≤ Tr(ρ²)` where `r_ρ = ρ.rank` is the rank of `ρ`. -/
theorem one_div_rank_le_re_trace_sq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    ((ρ.rank : ℝ)⁻¹) ≤ RCLike.re (ρ ^ (2 : ℝ)).trace := by
  let hH := hρ.posSemidef.isHermitian
  let S : Finset n := Finset.univ.filter fun i ↦ hH.eigenvalues i ≠ 0
  have hrank : ρ.rank = S.card := by
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hsumS : ∑ i ∈ S, hH.eigenvalues i = 1 := by
    rw [Finset.sum_filter]
    have heq : ∑ i : n, (if hH.eigenvalues i ≠ 0 then hH.eigenvalues i else 0) =
        ∑ i : n, hH.eigenvalues i :=
      Finset.sum_congr rfl fun i _ ↦ by
        split_ifs with h
        · rfl
        · exact (not_not.mp h).symm
    rw [heq]
    exact isDensityMatrix_sum_eigenvalues_eq_one hρ
  have hS_pos : (0 : ℝ) < S.card := by
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsumS
      norm_num at hsumS
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hcs : (∑ i ∈ S, hH.eigenvalues i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (hH.eigenvalues i) ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, (hH.eigenvalues i - hH.eigenvalues j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ S, ∑ j ∈ S, (hH.eigenvalues i - hH.eigenvalues j) ^ 2 =
        2 * ((S.card : ℝ) * ∑ i ∈ S, (hH.eigenvalues i) ^ 2 - (∑ i ∈ S, hH.eigenvalues i) ^ 2) := by
      have hterm : ∀ i ∈ S, ∑ j ∈ S, (hH.eigenvalues i - hH.eigenvalues j) ^ 2 =
          (S.card : ℝ) * (hH.eigenvalues i) ^ 2 -
            2 * hH.eigenvalues i * (∑ j ∈ S, hH.eigenvalues j) +
            ∑ j ∈ S, (hH.eigenvalues j) ^ 2 := by
        intro i _
        have hsq : ∀ j : n, (hH.eigenvalues i - hH.eigenvalues j) ^ 2 =
            (hH.eigenvalues i) ^ 2 - 2 * hH.eigenvalues i * hH.eigenvalues j +
              (hH.eigenvalues j) ^ 2 := fun j ↦ by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ i ∈ S, 2 * hH.eigenvalues i = 2 * ∑ i ∈ S, hH.eigenvalues i :=
        (Finset.mul_sum _ _ _).symm
      rw [h2]; ring
    linarith
  rw [hsumS, one_pow] at hcs
  have htr2 : RCLike.re (ρ ^ (2 : ℝ)).trace = ∑ i ∈ S, (hH.eigenvalues i) ^ 2 := by
    rw [re_trace_rpow_eq_sum_eigenvalues hρ.posSemidef 2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_two]
    split_ifs with h
    · rfl
    · have h0 : hH.eigenvalues i = 0 := not_not.mp h
      rw [h0, zero_pow two_ne_zero]
  rw [hrank, htr2, inv_le_iff_one_le_mul₀ hS_pos, mul_comm]
  exact hcs

private theorem convexOn_rpow_neg {p : ℝ} (hp : p < 0) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ p) := by
  have hd1 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
    fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hderiv_eq : Set.EqOn (deriv fun y : ℝ ↦ y ^ p) (fun x : ℝ ↦ p * x ^ (p - 1))
      (Set.Ioi 0) := fun x hx ↦ (hd1 x hx).deriv
  have hd2 : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y : ℝ ↦ p * y ^ (p - 1)) (p * ((p - 1) * x ^ (p - 2))) x := by
    intro x hx
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := p - 1) (Or.inl hx.ne')).const_mul p
    simpa only [show p - 1 - 1 = p - 2 by ring] using h
  refine convexOn_of_deriv2_nonneg' (convex_Ioi 0)
    (fun x hx ↦ (hd1 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact ((hd2 x hx).differentiableAt.differentiableWithinAt).congr hderiv_eq (hderiv_eq hx)
  · rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply]
    have hEq : deriv (deriv fun y : ℝ ↦ y ^ p) x = deriv (fun y : ℝ ↦ p * y ^ (p - 1)) x :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) hderiv_eq)
    rw [hEq, (hd2 x hx).deriv, ← mul_assoc]
    have hpp : 0 < p * (p - 1) := mul_pos_of_neg_of_neg hp (by linarith)
    exact mul_nonneg hpp.le (Real.rpow_pos_of_pos hx (p - 2)).le

/-- **Moment inequality for `α ∈ (0, 1) ∪ (2, ∞)` (`main.tex:251`)**: for any density matrix `ρ`,
`(Tr(ρ²)) ^ (α - 1) ≤ Tr(ρ^α)`. Proved via Jensen's inequality on the convex function
`t ↦ t ^ (α - 1)` over `(0, ∞)`. -/
theorem re_trace_rpow_ge_trace_sq_rpow {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) {α : ℝ}
    (hα : (0 < α ∧ α < 1) ∨ 2 < α) :
    (RCLike.re (ρ ^ (2 : ℝ)).trace) ^ (α - 1) ≤ RCLike.re (ρ ^ α).trace := by
  let hH := hρ.posSemidef.isHermitian
  let S : Finset n := Finset.univ.filter fun i ↦ 0 < hH.eigenvalues i
  have hα_pos : 0 < α := by rcases hα with ⟨h, _⟩ | h <;> linarith
  have hsumS : ∑ i ∈ S, hH.eigenvalues i = 1 := by
    rw [Finset.sum_filter]
    have heq : ∑ i : n, (if 0 < hH.eigenvalues i then hH.eigenvalues i else 0) =
        ∑ i : n, hH.eigenvalues i :=
      Finset.sum_congr rfl fun i _ ↦ by
        split_ifs with h
        · rfl
        · exact (le_antisymm (not_lt.mp h) (isDensityMatrix_eigenvalues_nonneg hρ i)).symm
    rw [heq]
    exact isDensityMatrix_sum_eigenvalues_eq_one hρ
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ (α - 1)) := by
    rcases hα with ⟨_, hlt1⟩ | hgt2
    · exact convexOn_rpow_neg (by linarith)
    · exact (convexOn_rpow (by linarith : (1 : ℝ) ≤ α - 1)).subset Set.Ioi_subset_Ici_self
        (convex_Ioi 0)
  have hjensen := hconv.map_sum_le (t := S) (w := hH.eigenvalues) (p := hH.eigenvalues)
    (fun i _ ↦ isDensityMatrix_eigenvalues_nonneg hρ i) hsumS
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)
  have hlhs : ∑ i ∈ S, hH.eigenvalues i • hH.eigenvalues i = RCLike.re (ρ ^ (2 : ℝ)).trace := by
    rw [re_trace_rpow_eq_sum_eigenvalues hρ.posSemidef 2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_two, smul_eq_mul]
    split_ifs with h
    · ring
    · have h0 : hH.eigenvalues i = 0 :=
        le_antisymm (not_lt.mp h) (isDensityMatrix_eigenvalues_nonneg hρ i)
      rw [h0, zero_pow two_ne_zero]
  have hrhs : ∑ i ∈ S, hH.eigenvalues i • (hH.eigenvalues i) ^ (α - 1) =
      RCLike.re (ρ ^ α).trace := by
    rw [re_trace_rpow_eq_sum_eigenvalues hρ.posSemidef α, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [smul_eq_mul, ← Real.rpow_one_add' h.le (by linarith : 1 + (α - 1) ≠ 0)]
      congr 1; ring
    · have h0 : hH.eigenvalues i = 0 :=
        le_antisymm (not_lt.mp h) (isDensityMatrix_eigenvalues_nonneg hρ i)
      rw [h0, Real.zero_rpow hα_pos.ne']
  rw [hlhs, hrhs] at hjensen
  exact hjensen

/-- **Moment inequality for `α ∈ (1, 2]` (`main.tex:252`)**: for any density matrix `ρ`,
`Tr(ρ²) ≤ Tr(ρ^α)`. -/
theorem re_trace_rpow_ge_trace_sq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) :
    RCLike.re (ρ ^ (2 : ℝ)).trace ≤ RCLike.re (ρ ^ α).trace := by
  rw [re_trace_rpow_eq_sum_eigenvalues hρ.posSemidef 2,
    re_trace_rpow_eq_sum_eigenvalues hρ.posSemidef α]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h0 := isDensityMatrix_eigenvalues_nonneg hρ i
  have h1 := isDensityMatrix_eigenvalues_le_one hρ i
  rcases h0.eq_or_lt with hzero | hpos
  · rw [← hzero, Real.zero_rpow two_ne_zero, Real.zero_rpow (by linarith)]
  · exact Real.rpow_le_rpow_of_exponent_ge hpos h1 hα2

/-- **Sharp logarithm error bound**: if `x > 0`, `|xHat - x| ≤ δ`, and `δ ≤ x / 2`, then
`xHat > 0` and `|log xHat - log x| ≤ 2 δ / x`. -/
theorem abs_log_sub_log_le_two_mul_div {x xHat δ : ℝ} (hx : 0 < x)
    (herr : |xHat - x| ≤ δ) (hguard : δ ≤ x / 2) :
    0 < xHat ∧ |Real.log xHat - Real.log x| ≤ 2 * δ / x := by
  have hxhat_lo : x / 2 ≤ xHat := by linarith [(abs_le.mp herr).1]
  have hxhat_pos : 0 < xHat := by linarith
  refine ⟨hxhat_pos, ?_⟩
  have hlog : Real.log xHat - Real.log x = Real.log (xHat / x) :=
    (Real.log_div hxhat_pos.ne' hx.ne').symm
  rw [hlog, abs_le]
  constructor
  · have hinv : Real.log (xHat / x) = -Real.log (x / xHat) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv, neg_le_neg_iff]
    have hstep := Real.log_le_sub_one_of_pos (div_pos hx hxhat_pos)
    have hdiff : x / xHat - 1 = (x - xHat) / xHat := by field_simp [hxhat_pos.ne']
    rw [hdiff] at hstep
    have hnum : x - xHat ≤ δ := by linarith [(abs_le.mp herr).1]
    calc
      Real.log (x / xHat) ≤ (x - xHat) / xHat := hstep
      _ ≤ δ / (x / 2) := by
        have hδ0 : 0 ≤ δ := (abs_nonneg _).trans herr
        exact (div_le_div_of_nonneg_right hnum hxhat_pos.le).trans
          (div_le_div_of_nonneg_left hδ0 (by linarith) hxhat_lo)
      _ = 2 * δ / x := by ring
  · have hstep := Real.log_le_sub_one_of_pos (div_pos hxhat_pos hx)
    have hdiff : xHat / x - 1 = (xHat - x) / x := by field_simp [hx.ne']
    rw [hdiff] at hstep
    have hnum : xHat - x ≤ δ := (abs_le.mp herr).2
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans herr
    calc
      Real.log (xHat / x) ≤ (xHat - x) / x := hstep
      _ ≤ δ / x := div_le_div_of_nonneg_right hnum hx.le
      _ ≤ 2 * δ / x := div_le_div_of_nonneg_right (by linarith) hx.le

/-- **Section 3.1 Rényi entropy error propagation (`main.tex:248-254`)**: given an estimate `tHat`
of `Tr(ρ^α)` with `|tHat - Tr(ρ^α)| ≤ δ` and the sharp guard `δ ≤ Tr(ρ^α) / 2`, the error in
`(1 - α)⁻¹ log tHat` relative to `S_α(ρ)` satisfies:
- general bound `≤ 2 δ / (|1 - α| · Tr(ρ^α))`;
- for `α ∈ (0, 1) ∪ (2, ∞)`: `≤ 2 δ / (|1 - α| · (Tr(ρ²))^(α - 1))`;
- for `α ∈ (1, 2]`: `≤ 2 δ / (|1 - α| · Tr(ρ²))`. -/
theorem renyiEntropy_error_bound_of_trace_error {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) {α tHat δ : ℝ}
    (hα_ne1 : α ≠ 1)
    (herr : |tHat - RCLike.re (ρ ^ α).trace| ≤ δ)
    (hguard : δ ≤ RCLike.re (ρ ^ α).trace / 2) :
    |(1 - α)⁻¹ * Real.log tHat - renyiEntropy α ρ| ≤
        2 * δ / (|1 - α| * RCLike.re (ρ ^ α).trace) ∧
      (((0 < α ∧ α < 1) ∨ 2 < α) →
        |(1 - α)⁻¹ * Real.log tHat - renyiEntropy α ρ| ≤
          2 * δ / (|1 - α| * (RCLike.re (ρ ^ (2 : ℝ)).trace) ^ (α - 1))) ∧
      (1 < α ∧ α ≤ 2 →
        |(1 - α)⁻¹ * Real.log tHat - renyiEntropy α ρ| ≤
          2 * δ / (|1 - α| * RCLike.re (ρ ^ (2 : ℝ)).trace)) := by
  have htr_pos : 0 < RCLike.re (ρ ^ α).trace := re_trace_rpow_pos hρ α
  have htr2_pos : 0 < RCLike.re (ρ ^ (2 : ℝ)).trace := re_trace_rpow_pos hρ 2
  have hlog := (abs_log_sub_log_le_two_mul_div htr_pos herr hguard).2
  have h1α : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr hα_ne1.symm)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans herr
  have hgen : |(1 - α)⁻¹ * Real.log tHat - renyiEntropy α ρ| ≤
      2 * δ / (|1 - α| * RCLike.re (ρ ^ α).trace) := by
    rw [renyiEntropy_eq_inv_mul_log_re_trace_rpow, ← mul_sub, abs_mul, abs_inv]
    calc
      |1 - α|⁻¹ * |Real.log tHat - Real.log (RCLike.re (ρ ^ α).trace)|
          ≤ |1 - α|⁻¹ * (2 * δ / RCLike.re (ρ ^ α).trace) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h1α.le)
      _ = 2 * δ / (|1 - α| * RCLike.re (ρ ^ α).trace) := by ring
  refine ⟨hgen, fun hcase1 ↦ ?_, fun ⟨hgt1, hle2⟩ ↦ ?_⟩
  · have hmom := re_trace_rpow_ge_trace_sq_rpow hρ hcase1
    have hden_pos : 0 < |1 - α| * (RCLike.re (ρ ^ (2 : ℝ)).trace) ^ (α - 1) :=
      mul_pos h1α (Real.rpow_pos_of_pos htr2_pos _)
    exact hgen.trans (div_le_div_of_nonneg_left (by linarith) hden_pos
      (mul_le_mul_of_nonneg_left hmom h1α.le))
  · have hmom := re_trace_rpow_ge_trace_sq hρ hgt1 hle2
    exact hgen.trans (div_le_div_of_nonneg_left (by linarith) (mul_pos h1α htr2_pos)
      (mul_le_mul_of_nonneg_left hmom h1α.le))

/-- **Section 3.1 Rank-based error propagation (Eq. `eqn: errorinequality`, `main.tex:257-263`)**:
combining `renyiEntropy_error_bound_of_trace_error` with `one_div_rank_le_re_trace_sq` gives:
- for `α > 2`: error `≤ 2 δ (r_ρ)^(α - 1) / |1 - α|`;
- for `1 < α ≤ 2`: error `≤ 2 δ r_ρ / |1 - α|`. -/
theorem renyiEntropy_error_bound_rank {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) {α tHat δ : ℝ}
    (hα_gt1 : 1 < α)
    (herr : |tHat - RCLike.re (ρ ^ α).trace| ≤ δ)
    (hguard : δ ≤ RCLike.re (ρ ^ α).trace / 2) :
    (2 < α →
      |(1 - α)⁻¹ * Real.log tHat - renyiEntropy α ρ| ≤
        2 * δ * (ρ.rank : ℝ) ^ (α - 1) / |1 - α|) ∧
    (α ≤ 2 →
      |(1 - α)⁻¹ * Real.log tHat - renyiEntropy α ρ| ≤
        2 * δ * (ρ.rank : ℝ) / |1 - α|) := by
  have hmain := renyiEntropy_error_bound_of_trace_error hρ (by linarith) herr hguard
  have hpur := one_div_rank_le_re_trace_sq hρ
  have h1α : 0 < |1 - α| := abs_pos.mpr (by linarith)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans herr
  have hrank_pos : (0 : ℝ) < ρ.rank := by
    by_contra hle
    have h0 : ρ.rank = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast not_lt.mp hle)
    have hne : ∃ i : n, hρ.posSemidef.isHermitian.eigenvalues i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hs : ∑ i : n, hρ.posSemidef.isHermitian.eigenvalues i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hall i
      linarith [isDensityMatrix_sum_eigenvalues_eq_one hρ]
    rw [hρ.posSemidef.isHermitian.rank_eq_card_non_zero_eigs] at h0
    obtain ⟨i₀, hi₀⟩ := hne
    have hcard : 0 < Fintype.card {i // hρ.posSemidef.isHermitian.eigenvalues i ≠ 0} :=
      Fintype.card_pos_iff.mpr ⟨⟨i₀, hi₀⟩⟩
    omega
  constructor
  · intro hgt2
    have h1 := hmain.2.1 (Or.inr hgt2)
    have hpow : ((ρ.rank : ℝ)⁻¹) ^ (α - 1) ≤ (RCLike.re (ρ ^ (2 : ℝ)).trace) ^ (α - 1) :=
      Real.rpow_le_rpow (inv_nonneg.mpr hrank_pos.le) hpur (by linarith)
    have hden_pos : 0 < |1 - α| * ((ρ.rank : ℝ)⁻¹) ^ (α - 1) :=
      mul_pos h1α (Real.rpow_pos_of_pos (inv_pos.mpr hrank_pos) _)
    refine h1.trans ((div_le_div_of_nonneg_left (by linarith) hden_pos
      (mul_le_mul_of_nonneg_left hpow h1α.le)).trans_eq ?_)
    rw [Real.inv_rpow hrank_pos.le]
    field_simp [h1α.ne', (Real.rpow_pos_of_pos hrank_pos (α - 1)).ne']
  · intro hle2
    have h1 := hmain.2.2 ⟨hα_gt1, hle2⟩
    have hden_pos : 0 < |1 - α| * (ρ.rank : ℝ)⁻¹ := mul_pos h1α (inv_pos.mpr hrank_pos)
    refine h1.trans ((div_le_div_of_nonneg_left (by linarith) hden_pos
      (mul_le_mul_of_nonneg_left hpur h1α.le)).trans_eq ?_)
    field_simp [h1α.ne', hrank_pos.ne']

/-- **Additive shift under positive rescaling (`main.tex:330-331, 409-410, 450-451`)**: for any
constant `s > 0`, `(1 - α)⁻¹ log (s · Tr(ρ^α)) = (1 - α)⁻¹ log s + S_α(ρ)`. -/
theorem renyiEntropy_log_scale_shift {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) {α s : ℝ} (hs : 0 < s) :
    (1 - α)⁻¹ * Real.log (s * RCLike.re (ρ ^ α).trace) =
      (1 - α)⁻¹ * Real.log s + renyiEntropy α ρ := by
  rw [Real.log_mul hs.ne' (re_trace_rpow_pos hρ α).ne', mul_add,
    renyiEntropy_eq_inv_mul_log_re_trace_rpow]

/-! ### Part 4: Section 3.2 — Non-integer `α > 1` (Cases 1 and 2) -/

/-- **Odd-integer decomposition of any non-integer `α > 1` (`main.tex:273`)**: every real `α > 1`
decomposes as `α = (2 * k + 1 : ℕ) + c` with `-1 ≤ c < 1` (and strictly `-1 < c < 1` when `α` is
not an integer, i.e., `⌊α⌋₊ < α`), where `0 ≤ c` when `⌊α⌋₊` is odd (Case 1) and `c < 0` when
`⌊α⌋₊` is even (Case 2). -/
theorem odd_floor_decomp {α : ℝ} (hα : 1 < α) :
    ∃ (k : ℕ) (c : ℝ),
      α = ((2 * k + 1 : ℕ) : ℝ) + c ∧ -1 ≤ c ∧ c < 1 ∧
      ((⌊α⌋₊ : ℝ) < α → -1 < c) ∧
      (Odd ⌊α⌋₊ → 0 ≤ c) ∧ (Even ⌊α⌋₊ → c < 0) := by
  have hfl_ge1 : 1 ≤ ⌊α⌋₊ := Nat.le_floor (by exact_mod_cast hα.le)
  have hfl_le : (⌊α⌋₊ : ℝ) ≤ α := Nat.floor_le (by linarith)
  have hlt_fl : α < (⌊α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one α
  rcases Nat.even_or_odd ⌊α⌋₊ with ⟨m, hm⟩ | ⟨k, hk⟩
  · have hcast : (⌊α⌋₊ : ℝ) = 2 * (m : ℝ) := by
      have : ⌊α⌋₊ = 2 * m := by omega
      exact_mod_cast this
    refine ⟨m, α - ((2 * m + 1 : ℕ) : ℝ), by ring, ?_, ?_, ?_, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · intro hstrict; push_cast; linarith
    · intro hodd; exact absurd hodd (Nat.not_odd_iff_even.mpr ⟨m, hm⟩)
    · intro _; push_cast; linarith
  · have hcast : (⌊α⌋₊ : ℝ) = ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hk
    refine ⟨k, α - ((2 * k + 1 : ℕ) : ℝ), by ring, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · intro _; linarith
    · intro _; linarith
    · intro heven; exact absurd heven (Nat.not_even_iff_odd.mpr ⟨k, hk⟩)

private theorem renyi_case1_trace_eq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    (hpd : ∀ i : n, 0 < hρ.posSemidef.isHermitian.eigenvalues i) (k : ℕ) (c : ℝ) :
    let B : Matrix n n ℂ :=
      ((2 : ℝ)⁻¹ : ℂ) • (((Real.pi / 4 : ℝ) : ℂ) • ρ) ^ ((k : ℝ) + c / 2)
    (B * ρ * Bᴴ).trace.re =
      (1 / 4 : ℝ) * (Real.pi / 4) ^ (2 * (k : ℝ) + c) *
        RCLike.re (ρ ^ ((2 * k + 1 : ℕ) + c)).trace := by
  intro B
  have hpi4 : 0 < Real.pi / 4 := by positivity
  have hA_psd : (((Real.pi / 4 : ℝ) : ℂ) • ρ).PosSemidef :=
    posSemidef_ofReal_smul hρ.posSemidef hpi4.le
  have hB_herm : B.IsHermitian := by
    dsimp only [B]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (rpow_isHermitian hA_psd _).eq]; simp
  rw [hB_herm.eq]
  have hB_eq : B = ((((2 : ℝ)⁻¹ * (Real.pi / 4) ^ ((k : ℝ) + c / 2) : ℝ) : ℂ) •
      ρ ^ ((k : ℝ) + c / 2)) := by
    dsimp only [B]
    rw [smul_rpow_eq hρ.posSemidef hpi4 _, smul_smul]
    congr 1; push_cast; rfl
  rw [hB_eq, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, cfc_mul_rpow_eq_trace hρ hpd]
  have hscal : ((((2 : ℝ)⁻¹ * (Real.pi / 4) ^ ((k : ℝ) + c / 2) : ℝ) : ℂ) *
      (((2 : ℝ)⁻¹ * (Real.pi / 4) ^ ((k : ℝ) + c / 2) : ℝ) : ℂ)) =
      (((1 / 4 : ℝ) * (Real.pi / 4) ^ (2 * (k : ℝ) + c) : ℝ) : ℂ) := by
    have hr : ((2 : ℝ)⁻¹ * (Real.pi / 4) ^ ((k : ℝ) + c / 2)) *
        ((2 : ℝ)⁻¹ * (Real.pi / 4) ^ ((k : ℝ) + c / 2)) =
        (1 / 4 : ℝ) * (Real.pi / 4) ^ (2 * (k : ℝ) + c) := by
      calc
        ((2 : ℝ)⁻¹ * (Real.pi / 4) ^ ((k : ℝ) + c / 2)) *
            ((2 : ℝ)⁻¹ * (Real.pi / 4) ^ ((k : ℝ) + c / 2))
            = (1 / 4 : ℝ) * ((Real.pi / 4) ^ ((k : ℝ) + c / 2) *
                (Real.pi / 4) ^ ((k : ℝ) + c / 2)) := by ring
        _ = (1 / 4 : ℝ) * (Real.pi / 4) ^ (2 * (k : ℝ) + c) := by
          rw [← Real.rpow_add hpi4]; ring_nf
    exact_mod_cast hr
  rw [hscal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hexp : 2 * ((k : ℝ) + c / 2) + 1 = ((2 * k + 1 : ℕ) : ℝ) + c := by push_cast; ring
  rw [hexp]; rfl

/-- **Section 3.2, Case 1 exact ancilla measurement probability (Eq. `eqn: p0`,
`main.tex:318-321`)**: for an exact block encoding `U` of `(1 / 2) • ((π / 4) • ρ) ^ (k + c / 2)`
(carrying the factor `1 / 2` from `lemma_positive`), measuring the ancilla on `|a₀⟩⟨a₀| ⊗ ρ` yields
`p_0 = (1 / 4) * (π / 4) ^ (2 k + c) * Tr(ρ ^ (2 k + 1 + c))`. -/
theorem renyi_case1_exact_ancillaProb {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] {a₀ : a} {U : Matrix (a × n) (a × n) ℂ}
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    (hpd : ∀ i : n, 0 < hρ.posSemidef.isHermitian.eigenvalues i)
    (k : ℕ) (c : ℝ)
    (hU : IsExactBlockEncoding a₀ U
      (((2 : ℝ)⁻¹ : ℂ) • (((Real.pi / 4 : ℝ) : ℂ) • ρ) ^ ((k : ℝ) + c / 2))) :
    ancillaZeroProb a₀ U ρ =
      (1 / 4 : ℝ) * (Real.pi / 4) ^ (2 * (k : ℝ) + c) *
        RCLike.re (ρ ^ ((2 * k + 1 : ℕ) + c)).trace := by
  rw [ancillaZeroProb_eq_re_trace_mul_conjTranspose hU ρ]
  exact renyi_case1_trace_eq hρ hpd k c

/-- **Section 3.2, Case 1 literal Eq. (`main.tex:320`) without the `1 / 2` subnormalization**:
an exact block encoding of `((π / 4) • ρ) ^ (k + c / 2)` yields
`p_0 = (π / 4) ^ (α - 1) * Tr(ρ ^ α)` for `α = 2 k + 1 + c`. -/
theorem renyi_case1_exact_ancillaProb_unscaled {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] {a₀ : a} {U : Matrix (a × n) (a × n) ℂ}
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    (hpd : ∀ i : n, 0 < hρ.posSemidef.isHermitian.eigenvalues i)
    (k : ℕ) (c : ℝ)
    (hU : IsExactBlockEncoding a₀ U ((((Real.pi / 4 : ℝ) : ℂ) • ρ) ^ ((k : ℝ) + c / 2))) :
    let α : ℝ := ((2 * k + 1 : ℕ) : ℝ) + c
    ancillaZeroProb a₀ U ρ = (Real.pi / 4) ^ (α - 1) * RCLike.re (ρ ^ α).trace := by
  intro α
  have hpi4 : 0 < Real.pi / 4 := by positivity
  have hA_psd : (((Real.pi / 4 : ℝ) : ℂ) • ρ).PosSemidef :=
    posSemidef_ofReal_smul hρ.posSemidef hpi4.le
  rw [ancillaZeroProb_eq_re_trace_mul_conjTranspose hU ρ, (rpow_isHermitian hA_psd _).eq,
    smul_rpow_eq hρ.posSemidef hpi4 _, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.trace_smul, smul_eq_mul, cfc_mul_rpow_eq_trace hρ hpd]
  have hscal : (((Real.pi / 4) ^ ((k : ℝ) + c / 2) : ℝ) : ℂ) *
      (((Real.pi / 4) ^ ((k : ℝ) + c / 2) : ℝ) : ℂ) =
      (((Real.pi / 4) ^ (α - 1) : ℝ) : ℂ) := by
    have hr : (Real.pi / 4) ^ ((k : ℝ) + c / 2) * (Real.pi / 4) ^ ((k : ℝ) + c / 2) =
        (Real.pi / 4) ^ (α - 1) := by
      rw [← Real.rpow_add hpi4]; congr 1; dsimp only [α]; push_cast; ring
    exact_mod_cast hr
  rw [hscal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hexp : 2 * ((k : ℝ) + c / 2) + 1 = α := by dsimp only [α]; push_cast; ring
  rw [hexp]; rfl

/-- Output probability distribution on the ancilla register `a` after applying unitary `U` to
`|a₀⟩⟨a₀| ⊗ σ` and measuring `ancillaPOVM a n`. -/
def ancillaOutcomePMF {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n] [DecidableEq n]
    (a₀ : a) {U : Matrix (a × n) (a × n) ℂ} (hU : U ∈ Matrix.unitaryGroup (a × n) ℂ)
    {σ : Matrix n n ℂ} (hσ : IsDensityMatrix σ) : PMF a :=
  let hinit : IsDensityMatrix (pureState (ket a₀) ⊗ₖ σ) :=
    ⟨(posSemidef_pureState _).kronecker hσ.posSemidef, by
      rw [Matrix.trace_kronecker, trace_pureState, norm_ket, hσ.trace_eq_one]; simp⟩
  (ancillaPOVM a n).measureDensity
    (U * (pureState (ket a₀) ⊗ₖ σ) * Uᴴ) (hinit.conj_unitary hU)

/-- Hoeffding concentration bound for `m` independent samples from `ancillaOutcomePMF`. -/
theorem hoeffding_ancillaOutcomePMF {a n : Type*} [Fintype a] [DecidableEq a] [Fintype n]
    [DecidableEq n] (a₀ : a) {U : Matrix (a × n) (a × n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (a × n) ℂ) {σ : Matrix n n ℂ} (hσ : IsDensityMatrix σ)
    {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Cslib.Probability.PMF.pi fun _ : Fin m ↦ ancillaOutcomePMF a₀ hU hσ).toOuterMeasure
      {ω | δ ≤ |(∑ j : Fin m, if ω j = a₀ then (1 : ℝ) else 0) / (m : ℝ) -
        ancillaZeroProb a₀ U σ|}).toReal ≤
      2 * Real.exp (-2 * (m : ℝ) * δ ^ 2) :=
  hoeffding_ancillaZeroProb a₀ hU hσ hm hδ

/-- Ancilla index type for the Section 3.2 `α > 1` product-and-QSVT block encodings (`k` integer
powers combined with one QSVT fractional-power transformation). -/
abbrev RenyiLargeAlphaAncilla (k : ℕ) : Type :=
  (Fin k → Bool × (Bool × Bool)) × (Bool × (Bool × (Bool × (Bool × Bool))))

/-- Distinguished zero ancilla index in `RenyiLargeAlphaAncilla k`. -/
abbrev renyiLargeAlphaZero (k : ℕ) : RenyiLargeAlphaAncilla k :=
  ((fun _ ↦ (false, (false, false))), (false, (false, (false, (false, false)))))

/-- **Section 3.2, Case 1 End-to-End Protocol (`main.tex:288-358`, `α = 2 k + 1 + c`,
`c ∈ (0, 1)`)**: chaining `lemma_logU`, `lemma_pow_approx`, `lemma_positive`,
`lemma_product_approx`, `abs_ancillaZeroProb_sub_le`, and `hoeffding_ancillaZeroProb` constructs a
unitary block encoding `U` of `(1 / 2) • ((π / 4) • ρ) ^ (k + c / 2)` with approximation error
`2 δ`, ancilla probability within `4 δ` of `target = (1 / 4) (π / 4) ^ (2 k + c) Tr(ρ ^ α)`
(yielding total error `≤ 5 δ` after `m`-shot estimation with Hoeffding failure probability
`≤ 2 exp(-2 m δ²)`), and explicit Rényi entropy error bound `≤ 10 δ / (|1 - α| · target)` whenever
`5 δ ≤ target / 2`. -/
theorem renyi_case1_protocol {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min : ℝ} (hmin0 : 0 < ρ_min)
    (hmin : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i)
    (k : ℕ) {c δ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let α : ℝ := ((2 * k + 1 : ℕ) : ℝ) + c
    let scale : ℝ := (1 / 4 : ℝ) * (Real.pi / 4) ^ (2 * (k : ℝ) + c)
    let target : ℝ := scale * RCLike.re (ρ ^ α).trace
    ∃ (U : Matrix (RenyiLargeAlphaAncilla k × n) (RenyiLargeAlphaAncilla k × n) ℂ)
      (hU : IsApproxBlockEncoding (renyiLargeAlphaZero k) (2 * δ) U
        (((2 : ℝ)⁻¹ : ℂ) • (((Real.pi / 4 : ℝ) : ℂ) • ρ) ^ ((k : ℝ) + c / 2))),
      |ancillaZeroProb (renyiLargeAlphaZero k) U ρ - target| ≤ 4 * δ ∧
      (∀ (m : ℕ), 0 < m →
        ((Cslib.Probability.PMF.pi fun _ : Fin m ↦
            ancillaOutcomePMF (renyiLargeAlphaZero k) hU.mem_unitaryGroup hρ).toOuterMeasure
          {ω | δ ≤ |(∑ j : Fin m, if ω j = renyiLargeAlphaZero k then (1 : ℝ) else 0) / (m : ℝ) -
            ancillaZeroProb (renyiLargeAlphaZero k) U ρ|}).toReal ≤
          2 * Real.exp (-2 * (m : ℝ) * δ ^ 2)) ∧
      (∀ pHat : ℝ, |pHat - ancillaZeroProb (renyiLargeAlphaZero k) U ρ| ≤ δ →
        5 * δ ≤ target / 2 →
        |(1 - α)⁻¹ * (Real.log pHat - Real.log scale) - renyiEntropy α ρ| ≤
          10 * δ / (|1 - α| * target)) := by
  intro α scale target
  have hpd : ∀ i : n, 0 < hρ.posSemidef.isHermitian.eigenvalues i := fun i ↦ hmin0.trans_le (hmin i)
  obtain ⟨hA_herm, hA_psd, hA_norm, hκ_ge1, hA_spec⟩ := pi_div_four_smul_spec hρ hmin0 hmin
  let A : Matrix n n ℂ := ((Real.pi / 4 : ℝ) : ℂ) • ρ
  let κ : ℝ := 4 / (Real.pi * ρ_min)
  have hκ_pos : 0 < κ := by linarith
  -- Step 1: `(δ / max 1 k)`-approx block encoding of `A = (π/4) ρ`, raised to `A ^ k`
  let Δ₁ : ℝ := δ / ((max 1 k : ℕ) : ℝ)
  have hmax_pos : (0 : ℝ) < ((max 1 k : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one
    (le_max_left 1 k))
  have hΔ₁_0 : 0 < Δ₁ := div_pos hδ0 hmax_pos
  have hΔ₁_1 : Δ₁ ≤ 1 / 2 := by
    have hge1 : (1 : ℝ) ≤ ((max 1 k : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 k
    exact (div_le_self hδ0.le hge1).trans hδ1
  obtain ⟨φ₁, hU₁⟩ := lemma_logU hρ hΔ₁_0 hΔ₁_1
  obtain ⟨W_pow, hW_pow⟩ := lemma_pow_approx hU₁ hA_norm k
  have hkΔ₁ : (k : ℝ) * Δ₁ ≤ δ := by
    dsimp only [Δ₁]
    have hkle : (k : ℝ) ≤ ((max 1 k : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 k
    rw [mul_div_assoc', div_le_iff₀ hmax_pos, mul_comm δ]
    exact mul_le_mul_of_nonneg_right hkle hδ0.le
  have hW_pow' : IsApproxBlockEncoding (fun _ : Fin k ↦ (false, (false, false))) δ W_pow (A ^ k) :=
    ⟨hW_pow.mem_unitaryGroup, hW_pow.norm_sub_le.trans hkΔ₁⟩
  -- Step 2: `Δ₂ = δ / (2 κ)`-approx block encoding of `A`, then `lemma_positive` with `c / 2`
  let Δ₂ : ℝ := δ / (2 * κ)
  have hΔ₂_0 : 0 < Δ₂ := by positivity
  have hΔ₂_1 : Δ₂ ≤ 1 / 2 :=
    (div_le_self hδ0.le (by linarith : (1 : ℝ) ≤ 2 * κ)).trans hδ1
  obtain ⟨φ₂, hU₂⟩ := lemma_logU hρ hΔ₂_0 hΔ₂_1
  obtain ⟨φ_pos, hU_pos⟩ :=
    lemma_positive (by linarith : 0 < c / 2) (by linarith : c / 2 < 1)
      hκ_ge1 hδ0 hδ1 le_rfl hU₂ hA_herm hA_spec
  -- Step 3: Product block encoding of `A ^ k * ((1 / 2) • A ^ (c / 2))`
  have hAk_norm : ‖A ^ k‖ ≤ 1 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa only [pow_zero] using
        norm_unitary_le_one (OneMemClass.one_mem (Matrix.unitaryGroup n ℂ))
    · exact (norm_pow_le' A (Nat.pos_of_ne_zero hk0)).trans (pow_le_one₀ (norm_nonneg _) hA_norm)
  have hprod := lemma_product_approx hW_pow' hU_pos hAk_norm
  have hA_pd : ∀ i : n, 0 < hA_herm.eigenvalues i := by
    intro i
    have hlo := (loewner_Icc_iff_eigenvalues hA_herm (a := κ⁻¹) (b := 1)).mp
      ⟨hA_spec.1, by simpa only [Complex.ofReal_one, one_smul] using hA_spec.2⟩ i
    exact (inv_pos.mpr hκ_pos).trans_le hlo.1
  have hprod_eq : A ^ k * (((2 : ℝ)⁻¹ : ℂ) • A ^ (c / 2)) =
      ((2 : ℝ)⁻¹ : ℂ) • A ^ ((k : ℝ) + c / 2) := by
    rw [Matrix.mul_smul, pow_mul_rpow_eq hA_psd hA_pd k (c / 2)]
  rw [hprod_eq, show δ + δ = 2 * δ by ring] at hprod
  let U_log2 := qsvtRealUnitary false
    (sinBlockEncoding (NormedSpace.exp (((-Complex.I) * ((1 / 2 : ℝ) : ℂ)) • ρ) ^ 3)) φ₂
  let U := productBlockEncodingUnitary W_pow (qsvtRealUnitary (false, (false, false)) U_log2 φ_pos)
  let B := ((2 : ℝ)⁻¹ : ℂ) • A ^ ((k : ℝ) + c / 2)
  have hB_norm : ‖B‖ ≤ 1 := by
    dsimp only [B]
    have hnorm2 : ‖((2 : ℝ)⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ := by simp
    rw [norm_smul, hnorm2, CFC.rpow_eq_cfc_real hA_psd.nonneg]
    have hc_le : ‖cfc (fun x : ℝ ↦ x ^ ((k : ℝ) + c / 2)) A‖ ≤ 1 := by
      refine norm_cfc_le hA_herm _ zero_le_one fun i ↦ ?_
      have hlo := (loewner_Icc_iff_eigenvalues hA_herm (a := κ⁻¹) (b := 1)).mp
        ⟨hA_spec.1, by simpa only [Complex.ofReal_one, one_smul] using hA_spec.2⟩ i
      rw [abs_of_nonneg (Real.rpow_nonneg ((inv_pos.mpr hκ_pos).le.trans hlo.1) _)]
      exact Real.rpow_le_one ((inv_pos.mpr hκ_pos).le.trans hlo.1) hlo.2 (by positivity)
    linarith
  have hpert : |ancillaZeroProb (renyiLargeAlphaZero k) U ρ - target| ≤ 4 * δ := by
    have h1 := abs_ancillaZeroProb_sub_le hprod hB_norm hρ
    rw [renyi_case1_trace_eq hρ hpd k c] at h1
    linarith
  refine ⟨U, hprod, hpert, ?_, ?_⟩
  · intro m hm
    exact hoeffding_ancillaOutcomePMF (renyiLargeAlphaZero k) hprod.mem_unitaryGroup hρ hm hδ0.le
  · intro pHat hpHat hguard
    have htot : |pHat - target| ≤ 5 * δ := by
      have htri : pHat - target =
          (pHat - ancillaZeroProb (renyiLargeAlphaZero k) U ρ) +
            (ancillaZeroProb (renyiLargeAlphaZero k) U ρ - target) := by ring
      rw [htri]
      exact (abs_add_le _ _).trans (by linarith)
    have hscale_pos : 0 < scale := by
      dsimp only [scale]
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have htarget_pos : 0 < target := mul_pos hscale_pos (re_trace_rpow_pos hρ α)
    have hlog := (abs_log_sub_log_le_two_mul_div htarget_pos htot hguard).2
    have h1α : 0 < |1 - α| := abs_pos.mpr (by dsimp only [α]; push_cast; linarith)
    have hshift := renyiEntropy_log_scale_shift hρ (α := α) hscale_pos
    have hdiff : (1 - α)⁻¹ * (Real.log pHat - Real.log scale) - renyiEntropy α ρ =
        (1 - α)⁻¹ * (Real.log pHat - Real.log target) := by
      have : renyiEntropy α ρ = (1 - α)⁻¹ * Real.log target - (1 - α)⁻¹ * Real.log scale := by
        dsimp only [target]; linarith [hshift]
      rw [this]; ring
    rw [hdiff, abs_mul, abs_inv]
    calc
      |1 - α|⁻¹ * |Real.log pHat - Real.log target|
          ≤ |1 - α|⁻¹ * (2 * (5 * δ) / target) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h1α.le)
      _ = 10 * δ / (|1 - α| * target) := by ring

private theorem renyi_case2_trace_eq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) {ρ_min : ℝ} (hmin0 : 0 < ρ_min)
    (hpd : ∀ i : n, 0 < hρ.posSemidef.isHermitian.eigenvalues i) (k : ℕ) (c : ℝ) :
    let B : Matrix n n ℂ :=
      ((((1 / 2 : ℝ) * (Real.pi / 4) ^ k * (1 / ρ_min) ^ (c / 2) : ℝ) : ℂ) •
        ρ ^ ((k : ℝ) + c / 2))
    (B * ρ * Bᴴ).trace.re =
      (1 / 4 : ℝ) * (Real.pi / 4) ^ (2 * k) * (1 / ρ_min) ^ c *
        RCLike.re (ρ ^ ((2 * k + 1 : ℕ) + c)).trace := by
  intro B
  let coeff : ℝ := (1 / 2 : ℝ) * (Real.pi / 4) ^ k * (1 / ρ_min) ^ (c / 2)
  have hB_herm : B.IsHermitian := by
    dsimp only [B]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (rpow_isHermitian hρ.posSemidef _).eq]; simp
  rw [hB_herm.eq]
  change (((coeff : ℂ) • ρ ^ ((k : ℝ) + c / 2)) * ρ *
      ((coeff : ℂ) • ρ ^ ((k : ℝ) + c / 2))).trace.re = _
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
    cfc_mul_rpow_eq_trace hρ hpd]
  have hscal : (coeff : ℂ) * (coeff : ℂ) =
      (((1 / 4 : ℝ) * (Real.pi / 4) ^ (2 * k) * (1 / ρ_min) ^ c : ℝ) : ℂ) := by
    have hr : coeff * coeff = (1 / 4 : ℝ) * (Real.pi / 4) ^ (2 * k) * (1 / ρ_min) ^ c := by
      dsimp only [coeff]
      have h1 : (Real.pi / 4) ^ k * (Real.pi / 4) ^ k = (Real.pi / 4) ^ (2 * k) := by
        rw [← pow_add, two_mul]
      have h2 : (1 / ρ_min) ^ (c / 2) * (1 / ρ_min) ^ (c / 2) = (1 / ρ_min) ^ c := by
        rw [← Real.rpow_add (by positivity)]; ring_nf
      calc
        ((1 / 2 : ℝ) * (Real.pi / 4) ^ k * (1 / ρ_min) ^ (c / 2)) *
            ((1 / 2 : ℝ) * (Real.pi / 4) ^ k * (1 / ρ_min) ^ (c / 2))
            = (1 / 4 : ℝ) * ((Real.pi / 4) ^ k * (Real.pi / 4) ^ k) *
                ((1 / ρ_min) ^ (c / 2) * (1 / ρ_min) ^ (c / 2)) := by ring
        _ = (1 / 4 : ℝ) * (Real.pi / 4) ^ (2 * k) * (1 / ρ_min) ^ c := by rw [h1, h2]
    exact_mod_cast hr
  rw [hscal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hexp : 2 * ((k : ℝ) + c / 2) + 1 = ((2 * k + 1 : ℕ) : ℝ) + c := by push_cast; ring
  rw [hexp]; rfl

/-- **Section 3.2, Case 2 exact ancilla measurement probability (`main.tex:397`, `c ∈ (-1, 0)`)**:
for an exact block encoding `U` of
`(1 / 2) • (π / 4) ^ k • (1 / ρ_min) ^ (c / 2) • ρ ^ (k + c / 2)`, measuring the ancilla on
`|a₀⟩⟨a₀| ⊗ ρ` yields `p_0 = (1 / 4) * (π / 4) ^ (2 k) * (1 / ρ_min) ^ c * Tr(ρ ^ (2 k + 1 + c))`.
-/
theorem renyi_case2_exact_ancillaProb {a n : Type*} [Fintype a] [DecidableEq a]
    [Fintype n] [DecidableEq n] {a₀ : a} {U : Matrix (a × n) (a × n) ℂ}
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min : ℝ} (hmin0 : 0 < ρ_min)
    (hpd : ∀ i : n, 0 < hρ.posSemidef.isHermitian.eigenvalues i)
    (k : ℕ) (c : ℝ)
    (hU : IsExactBlockEncoding a₀ U
      ((((1 / 2 : ℝ) * (Real.pi / 4) ^ k * (1 / ρ_min) ^ (c / 2) : ℝ) : ℂ) •
        ρ ^ ((k : ℝ) + c / 2))) :
    ancillaZeroProb a₀ U ρ =
      (1 / 4 : ℝ) * (Real.pi / 4) ^ (2 * k) * (1 / ρ_min) ^ c *
        RCLike.re (ρ ^ ((2 * k + 1 : ℕ) + c)).trace := by
  rw [ancillaZeroProb_eq_re_trace_mul_conjTranspose hU ρ]
  exact renyi_case2_trace_eq hρ hmin0 hpd k c

/-- **Section 3.2, Case 2 End-to-End Protocol (`main.tex:368-420`, `α = 2 k + 1 + c`,
`c ∈ (-1, 0)`)**: applying `lemma_negative` with `s = -c / 2 ∈ (0, 1 / 2)` and
`κ = 4 / (π ρ_min)` to `π ρ / 4` cancels the `π / 4` factor identically, producing a block encoding
of `(1 / 2) (π / 4) ^ k (1 / ρ_min) ^ (c / 2) ρ ^ (k + c / 2)` with approximation error `2 δ`,
ancilla probability within `4 δ` of
`target = (1 / 4) (π / 4) ^ (2 k) (1 / ρ_min) ^ c Tr(ρ ^ α)`, Hoeffding concentration
`≤ 2 exp(-2 m δ²)`, and Rényi entropy error `≤ 10 δ / (|1 - α| · target)` whenever
`5 δ ≤ target / 2`. -/
theorem renyi_case2_protocol {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ)
    {ρ_min : ℝ} (hmin0 : 0 < ρ_min)
    (hmin : ∀ i : n, ρ_min ≤ hρ.posSemidef.isHermitian.eigenvalues i)
    (k : ℕ) (hk : 1 ≤ k) {c δ : ℝ} (hc_lo : -1 < c) (hc_hi : c < 0)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    let α : ℝ := ((2 * k + 1 : ℕ) : ℝ) + c
    let scale : ℝ := (1 / 4 : ℝ) * (Real.pi / 4) ^ (2 * k) * (1 / ρ_min) ^ c
    let target : ℝ := scale * RCLike.re (ρ ^ α).trace
    ∃ (U : Matrix (RenyiLargeAlphaAncilla k × n) (RenyiLargeAlphaAncilla k × n) ℂ)
      (hU : IsApproxBlockEncoding (renyiLargeAlphaZero k) (2 * δ) U
        ((((1 / 2 : ℝ) * (Real.pi / 4) ^ k * (1 / ρ_min) ^ (c / 2) : ℝ) : ℂ) •
          ρ ^ ((k : ℝ) + c / 2))),
      |ancillaZeroProb (renyiLargeAlphaZero k) U ρ - target| ≤ 4 * δ ∧
      (∀ (m : ℕ), 0 < m →
        ((Cslib.Probability.PMF.pi fun _ : Fin m ↦
            ancillaOutcomePMF (renyiLargeAlphaZero k) hU.mem_unitaryGroup hρ).toOuterMeasure
          {ω | δ ≤ |(∑ j : Fin m, if ω j = renyiLargeAlphaZero k then (1 : ℝ) else 0) / (m : ℝ) -
            ancillaZeroProb (renyiLargeAlphaZero k) U ρ|}).toReal ≤
          2 * Real.exp (-2 * (m : ℝ) * δ ^ 2)) ∧
      (∀ pHat : ℝ, |pHat - ancillaZeroProb (renyiLargeAlphaZero k) U ρ| ≤ δ →
        5 * δ ≤ target / 2 →
        |(1 - α)⁻¹ * (Real.log pHat - Real.log scale) - renyiEntropy α ρ| ≤
          10 * δ / (|1 - α| * target)) := by
  intro α scale target
  have hpd : ∀ i : n, 0 < hρ.posSemidef.isHermitian.eigenvalues i := fun i ↦ hmin0.trans_le (hmin i)
  obtain ⟨hA_herm, _, hA_norm, hκ_ge1, hA_spec⟩ := pi_div_four_smul_spec hρ hmin0 hmin
  let A : Matrix n n ℂ := ((Real.pi / 4 : ℝ) : ℂ) • ρ
  let κ : ℝ := 4 / (Real.pi * ρ_min)
  have hκ_pos : 0 < κ := by linarith
  have hpi4_pos : 0 < Real.pi / 4 := by positivity
  -- Step 1: `A ^ k` via `lemma_logU` + `lemma_pow_approx`
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let Δ₁ : ℝ := δ / (k : ℝ)
  have hΔ₁_0 : 0 < Δ₁ := div_pos hδ0 hk_pos
  have hΔ₁_1 : Δ₁ ≤ 1 / 2 := (div_le_self hδ0.le (by exact_mod_cast hk)).trans hδ1
  obtain ⟨φ₁, hU₁⟩ := lemma_logU hρ hΔ₁_0 hΔ₁_1
  obtain ⟨W_pow, hW_pow⟩ := lemma_pow_approx hU₁ hA_norm k
  have hkΔ₁ : (k : ℝ) * Δ₁ = δ := mul_div_cancel₀ δ hk_pos.ne'
  rw [hkΔ₁] at hW_pow
  -- Step 2: `lemma_negative` with `s = -c / 2 ∈ (0, 1 / 2)`
  let s : ℝ := -c / 2
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  let Δ₂ : ℝ := δ / (5 * κ)
  have hΔ₂_0 : 0 < Δ₂ := by positivity
  have hΔ₂_1 : Δ₂ ≤ 1 / 2 :=
    (div_le_self hδ0.le (by linarith : (1 : ℝ) ≤ 5 * κ)).trans hδ1
  obtain ⟨φ₂, hU₂⟩ := lemma_logU hρ hΔ₂_0 hΔ₂_1
  obtain ⟨d, φ_neg, _, hU_neg⟩ :=
    lemma_negative hs0 hs1 hκ_ge1 hδ0 hδ1 le_rfl hU₂ hA_herm hA_spec
  -- Cancellation of `π / 4`
  have hcancel : ((((2 * κ ^ s)⁻¹ : ℝ) : ℂ) • A ^ (-s)) =
      ((((1 / 2 : ℝ) * (1 / ρ_min) ^ (c / 2) : ℝ) : ℂ) • ρ ^ (c / 2)) := by
    have hms : -s = c / 2 := by dsimp only [s]; ring
    dsimp only [A]
    rw [hms, smul_rpow_eq hρ.posSemidef hpi4_pos (c / 2), smul_smul]
    congr 1
    have hr : (2 * κ ^ s)⁻¹ * (Real.pi / 4) ^ (c / 2) = (1 / 2 : ℝ) * (1 / ρ_min) ^ (c / 2) := by
      have hκ_eq : κ = (Real.pi / 4)⁻¹ * (1 / ρ_min) := by
        dsimp only [κ]; field_simp [Real.pi_ne_zero, hmin0.ne']
      rw [hκ_eq, Real.mul_rpow (inv_nonneg.mpr hpi4_pos.le) (by positivity),
        Real.inv_rpow hpi4_pos.le, ← Real.rpow_neg hpi4_pos.le,
        show -s = c / 2 by dsimp only [s]; ring]
      have h2 : ((1 / ρ_min) ^ s)⁻¹ = (1 / ρ_min) ^ (c / 2) := by
        rw [← Real.rpow_neg (by positivity), show -s = c / 2 by dsimp only [s]; ring]
      have hne : (Real.pi / 4) ^ (c / 2) ≠ 0 := (Real.rpow_pos_of_pos hpi4_pos _).ne'
      calc
        (2 * ((Real.pi / 4) ^ (c / 2) * (1 / ρ_min) ^ s))⁻¹ * (Real.pi / 4) ^ (c / 2)
            = (1 / 2 : ℝ) * ((1 / ρ_min) ^ s)⁻¹ *
                (((Real.pi / 4) ^ (c / 2))⁻¹ * (Real.pi / 4) ^ (c / 2)) := by ring
        _ = (1 / 2 : ℝ) * (1 / ρ_min) ^ (c / 2) * 1 := by rw [h2, inv_mul_cancel₀ hne]
        _ = (1 / 2 : ℝ) * (1 / ρ_min) ^ (c / 2) := mul_one _
    exact_mod_cast hr
  rw [hcancel] at hU_neg
  -- Step 3: Product block encoding
  have hAk_norm : ‖A ^ k‖ ≤ 1 :=
    (norm_pow_le' A (by omega)).trans (pow_le_one₀ (norm_nonneg _) hA_norm)
  have hprod := lemma_product_approx hW_pow hU_neg hAk_norm
  have hAk_eq : A ^ k = ((((Real.pi / 4) ^ k : ℝ) : ℂ) • ρ ^ k) := by
    dsimp only [A]; rw [smul_pow]; congr 1; push_cast; rfl
  have hprod_eq : A ^ k * ((((1 / 2 : ℝ) * (1 / ρ_min) ^ (c / 2) : ℝ) : ℂ) • ρ ^ (c / 2)) =
      ((((1 / 2 : ℝ) * (Real.pi / 4) ^ k * (1 / ρ_min) ^ (c / 2) : ℝ) : ℂ) •
        ρ ^ ((k : ℝ) + c / 2)) := by
    rw [hAk_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pow_mul_rpow_eq hρ.posSemidef hpd k (c / 2)]
    congr 1; push_cast; ring
  rw [hprod_eq, show δ + δ = 2 * δ by ring] at hprod
  let coeff : ℝ := (1 / 2 : ℝ) * (Real.pi / 4) ^ k * (1 / ρ_min) ^ (c / 2)
  have hB_norm : ‖((coeff : ℂ) • ρ ^ ((k : ℝ) + c / 2))‖ ≤ 1 := by
    have hcoeff_pos : 0 < coeff := by
      dsimp only [coeff]
      exact mul_pos (mul_pos (by norm_num) (pow_pos hpi4_pos k))
        (Real.rpow_pos_of_pos (by positivity) _)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hcoeff_pos.le,
      CFC.rpow_eq_cfc_real hρ.posSemidef.nonneg]
    have hcfc_le : ‖cfc (fun x : ℝ ↦ x ^ ((k : ℝ) + c / 2)) ρ‖ ≤ 1 := by
      refine norm_cfc_le hρ.posSemidef.isHermitian _ zero_le_one fun i ↦ ?_
      have hi0 := hpd i
      have hi1 := isDensityMatrix_eigenvalues_le_one hρ i
      rw [abs_of_nonneg (Real.rpow_nonneg hi0.le _)]
      have hexp : 0 ≤ (k : ℝ) + c / 2 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact Real.rpow_le_one hi0.le hi1 hexp
    have hρmin_le1 : ρ_min ≤ 1 := by
      have hex : ∃ i : n, 0 < hρ.posSemidef.isHermitian.eigenvalues i := by
        by_contra hall; push Not at hall
        linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hall i,
          isDensityMatrix_sum_eigenvalues_eq_one hρ]
      obtain ⟨i₀, _⟩ := hex
      exact (hmin i₀).trans (isDensityMatrix_eigenvalues_le_one hρ i₀)
    have hinv_ge1 : 1 ≤ 1 / ρ_min := (one_le_div hmin0).mpr hρmin_le1
    have hrc_le1 : (1 / ρ_min) ^ (c / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hinv_ge1 (by linarith)
    have hpi_le1 : (Real.pi / 4) ^ k ≤ 1 :=
      pow_le_one₀ hpi4_pos.le (by linarith [Real.pi_lt_d2])
    have hcoeff_le1 : coeff ≤ 1 := by
      dsimp only [coeff]
      have h1 : (1 / 2 : ℝ) * (Real.pi / 4) ^ k ≤ 1 / 2 := by nlinarith
      nlinarith [Real.rpow_pos_of_pos (by positivity : 0 < 1 / ρ_min) (c / 2)]
    exact (mul_le_mul hcoeff_le1 hcfc_le (norm_nonneg _) zero_le_one).trans (by norm_num)
  let U_log2 := qsvtRealUnitary false
    (sinBlockEncoding (NormedSpace.exp (((-Complex.I) * ((1 / 2 : ℝ) : ℂ)) • ρ) ^ 3)) φ₂
  let U := productBlockEncodingUnitary W_pow (qsvtRealUnitary (false, (false, false)) U_log2 φ_neg)
  have hpert : |ancillaZeroProb (renyiLargeAlphaZero k) U ρ - target| ≤ 4 * δ := by
    have h1 := abs_ancillaZeroProb_sub_le hprod hB_norm hρ
    rw [renyi_case2_trace_eq hρ hmin0 hpd k c] at h1
    linarith
  refine ⟨U, hprod, hpert, ?_, ?_⟩
  · intro m hm
    exact hoeffding_ancillaOutcomePMF (renyiLargeAlphaZero k) hprod.mem_unitaryGroup hρ hm hδ0.le
  · intro pHat hpHat hguard
    have htot : |pHat - target| ≤ 5 * δ := by
      have htri : pHat - target =
          (pHat - ancillaZeroProb (renyiLargeAlphaZero k) U ρ) +
            (ancillaZeroProb (renyiLargeAlphaZero k) U ρ - target) := by ring
      rw [htri]
      exact (abs_add_le _ _).trans (by linarith)
    have hscale_pos : 0 < scale := by
      dsimp only [scale]
      exact mul_pos (mul_pos (by norm_num) (pow_pos hpi4_pos (2 * k)))
        (Real.rpow_pos_of_pos (by positivity) _)
    have htarget_pos : 0 < target := mul_pos hscale_pos (re_trace_rpow_pos hρ α)
    have hlog := (abs_log_sub_log_le_two_mul_div htarget_pos htot hguard).2
    have h1α : 0 < |1 - α| := abs_pos.mpr (by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      dsimp only [α]; push_cast; linarith)
    have hshift := renyiEntropy_log_scale_shift hρ (α := α) hscale_pos
    have hdiff : (1 - α)⁻¹ * (Real.log pHat - Real.log scale) - renyiEntropy α ρ =
        (1 - α)⁻¹ * (Real.log pHat - Real.log target) := by
      have : renyiEntropy α ρ = (1 - α)⁻¹ * Real.log target - (1 - α)⁻¹ * Real.log scale := by
        dsimp only [target]; linarith [hshift]
      rw [this]; ring
    rw [hdiff, abs_mul, abs_inv]
    calc
      |1 - α|⁻¹ * |Real.log pHat - Real.log target|
          ≤ |1 - α|⁻¹ * (2 * (5 * δ) / target) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr h1α.le)
      _ = 10 * δ / (|1 - α| * target) := by ring

end Papers.arxiv_2502_07571
