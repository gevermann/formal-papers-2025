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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Free-Fermion Bloch Carrier, Kramers Parity, and Chirality No-Go

Formalization of the free-fermion Bloch band framework in `arXiv:2508.19329v1` (Corollaries
1.1–1.2 and Appendix E, `sec:pottingsoil`), using standard Lean axioms: `BlochHamiltonian`,
`IsTRIM`, `HasTimeReversalSymm`, Kramers degeneracy (`kramers_even_dim`,
`kramers_even_finrank_eigenspace`), Appendix E even-filling theorem, 2-band TRIM gaplessness near a
Weyl node, and opposite-momentum chirality preservation (`4 ∣ nodes`).
-/

@[expose] public section

namespace Papers.arxiv_2508_19329

open Matrix Complex Finset
open scoped ComplexConjugate Topology

/-! ## Section 1: Bloch Hamiltonian Carrier, TRIMs, Time-Reversal, and Spectral Gap -/

/-- A continuous `2π`-periodic Hermitian Bloch Hamiltonian in `d` dimensions with `n` bands. -/
@[ext] structure BlochHamiltonian (d n : ℕ) where
  /-- Momentum-space Hermitian matrix function `k ↦ H(k)`. -/
  toFun : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ
  continuous_toFun : Continuous toFun
  isHermitian : ∀ k, (toFun k).IsHermitian
  periodic : ∀ k (i : Fin d), toFun (k + Pi.single i (2 * Real.pi)) = toFun k
instance (d n : ℕ) : FunLike (BlochHamiltonian d n) (Fin d → ℝ) (Matrix (Fin n) (Fin n) ℂ) where
  coe := BlochHamiltonian.toFun
  coe_injective H₁ H₂ h := by cases H₁; cases H₂; simp only [BlochHamiltonian.mk.injEq]; exact h
namespace BlochHamiltonian
variable {d n : ℕ}
@[simp] theorem toFun_eq_coe (H : BlochHamiltonian d n) : H.toFun = ⇑H := rfl
@[simp] theorem coe_mk (f : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) hc hh hp :
    ⇑(BlochHamiltonian.mk f hc hh hp) = f := rfl
@[fun_prop] theorem continuous (H : BlochHamiltonian d n) :
    Continuous (H : (Fin d → ℝ) → _) := H.continuous_toFun
@[simp] theorem periodic_single (H : BlochHamiltonian d n) (k : Fin d → ℝ) (i : Fin d) :
    H (k + Pi.single i (2 * Real.pi)) = H k := H.periodic k i
@[simp] theorem periodic_sub_single (H : BlochHamiltonian d n) (k : Fin d → ℝ) (i : Fin d) :
    H (k - Pi.single i (2 * Real.pi)) = H k := by
  conv_rhs => rw [← sub_add_cancel k (Pi.single i (2 * Real.pi)), H.periodic_single]
theorem periodic_zsmul_single (H : BlochHamiltonian d n) (k : Fin d → ℝ) (i : Fin d) (m : ℤ) :
    H (k + m • Pi.single i (2 * Real.pi)) = H k := by
  induction m using Int.induction_on generalizing k with
  | zero => simp
  | succ m ih => rw [add_zsmul, one_zsmul, ← add_assoc, H.periodic_single, ih]
  | pred m ih => rw [sub_zsmul, one_zsmul, ← add_assoc, ← sub_eq_add_neg, H.periodic_sub_single, ih]
theorem periodic_zsmul (H : BlochHamiltonian d n) (k : Fin d → ℝ) (m : Fin d → ℤ) :
    H (k + fun i => (m i : ℝ) * (2 * Real.pi)) = H k := by
  rw [show (fun i : Fin d => (m i : ℝ) * (2 * Real.pi)) =
    ∑ i : Fin d, m i • Pi.single i (2 * Real.pi) by ext j; simp [zsmul_eq_mul, Pi.single_apply]]
  exact (Finset.univ : Finset (Fin d)).induction (motive := fun s =>
    H (k + ∑ i ∈ s, m i • Pi.single i (2 * Real.pi)) = H k) (by simp) fun a s ha ih => by
      rw [sum_insert ha, add_comm (m a • _), ← add_assoc, H.periodic_zsmul_single, ih]
theorem periodic_neg_pi_eq_pi (H : BlochHamiltonian d n) (k : Fin d → ℝ) (i : Fin d) :
    H (Function.update k i (-Real.pi)) = H (Function.update k i Real.pi) := by
  rw [show Function.update k i Real.pi = Function.update k i (-Real.pi) + Pi.single i (2 * Real.pi)
    by ext j; by_cases hj : j = i <;> [ (subst hj; simp; ring); simp [hj] ], H.periodic_single]
end BlochHamiltonian
/-- `k : Fin d → ℝ` is a time-reversal invariant momentum (TRIM) iff `k i ∈ πℤ` for all `i`. -/
def IsTRIM (d : ℕ) (k : Fin d → ℝ) : Prop := ∀ i, ∃ m : ℤ, k i = m * Real.pi
theorem isTRIM_def (d : ℕ) (k : Fin d → ℝ) : IsTRIM d k ↔ ∀ i, ∃ m : ℤ, k i = m * Real.pi :=
  Iff.rfl
theorem isTRIM_iff_periodic_neg (d : ℕ) (k : Fin d → ℝ) :
    IsTRIM d k ↔ ∃ m : Fin d → ℤ, -k = k + fun i => (m i : ℝ) * (2 * Real.pi) := by
  refine ⟨fun hk => ?_, fun ⟨m, hm⟩ i => ⟨-m i, ?_⟩⟩
  · choose m hm using hk; exact ⟨fun i => -m i, by ext i; simp [hm i]; ring⟩
  · have hi := congrFun hm i; simp only [Pi.neg_apply, Pi.add_apply] at hi; push_cast; linarith
@[simp] theorem isTRIM_zero (d : ℕ) : IsTRIM d 0 := fun _ => ⟨0, by simp⟩
theorem isTRIM_pi_single {d : ℕ} (i : Fin d) : IsTRIM d (Pi.single i Real.pi) := fun j =>
  if hj : j = i then ⟨1, by simp [hj]⟩ else ⟨0, by simp [hj]⟩
theorem isTRIM_const_pi (d : ℕ) : IsTRIM d (fun _ => Real.pi) := fun _ => ⟨1, by simp⟩
/-- Canonical representatives of the `2^d` TRIMs inside `[0, 2π)^d`. -/
noncomputable def trimInIco {d : ℕ} (b : Fin d → Bool) : Fin d → ℝ :=
  fun i => if b i then Real.pi else 0
theorem trimInIco_injective (d : ℕ) : Function.Injective (trimInIco (d := d)) := fun b₁ b₂ h =>
  funext fun i => by have hi := congrFun h i; cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;>
    simp [trimInIco, hb₁, hb₂, Real.pi_ne_zero, Real.pi_ne_zero.symm] at hi ⊢
theorem isTRIM_trimInIco {d : ℕ} (b : Fin d → Bool) : IsTRIM d (trimInIco b) := fun i => by
  cases hb : b i <;> [exact ⟨0, by simp [trimInIco, hb]⟩; exact ⟨1, by simp [trimInIco, hb]⟩]
theorem trimInIco_mem_Ico {d : ℕ} (b : Fin d → Bool) (i : Fin d) :
    trimInIco b i ∈ Set.Ico 0 (2 * Real.pi) := by
  cases hb : b i <;> simp only [trimInIco, hb, Bool.false_eq_true, ↓reduceIte, Set.mem_Ico] <;>
    constructor <;> linarith [Real.pi_pos]
theorem BlochHamiltonian.apply_neg_of_isTRIM {d n : ℕ} (H : BlochHamiltonian d n)
    {k : Fin d → ℝ} (hk : IsTRIM d k) : H (-k) = H k := by
  obtain ⟨m, hm⟩ := (isTRIM_iff_periodic_neg d k).mp hk; rw [hm, H.periodic_zsmul]
/-- Fermionic time-reversal symmetry `Θ = UT K` with `Θ² = -1` on a Bloch Hamiltonian `H`. -/
def HasTimeReversalSymm {d n : ℕ} (H : BlochHamiltonian d n)
    (UT : Matrix.unitaryGroup (Fin n) ℂ) : Prop :=
  (UT : Matrix (Fin n) (Fin n) ℂ) * (UT : Matrix (Fin n) (Fin n) ℂ).map star = -1 ∧
    ∀ k, (UT : Matrix (Fin n) (Fin n) ℂ) * (H k).map star *
      star (UT : Matrix (Fin n) (Fin n) ℂ) = H (-k)
theorem hasTimeReversalSymm_def {d n : ℕ} (H : BlochHamiltonian d n)
    (UT : Matrix.unitaryGroup (Fin n) ℂ) : HasTimeReversalSymm H UT ↔
      (UT : Matrix (Fin n) (Fin n) ℂ) * (UT : Matrix (Fin n) (Fin n) ℂ).map star = -1 ∧
        ∀ k, (UT : Matrix (Fin n) (Fin n) ℂ) * (H k).map star *
          star (UT : Matrix (Fin n) (Fin n) ℂ) = H (-k) := Iff.rfl
theorem BlochHamiltonian.map_star_eq_transpose {d n : ℕ} (H : BlochHamiltonian d n)
    (k : Fin d → ℝ) : (H k).map star = (H k)ᵀ := by
  ext i j; simpa [conjTranspose_apply] using congrFun (congrFun (H.isHermitian k).eq j) i
theorem HasTimeReversalSymm.trim_comm {d n : ℕ} {H : BlochHamiltonian d n}
    {UT : Matrix.unitaryGroup (Fin n) ℂ} (hTR : HasTimeReversalSymm H UT) {k : Fin d → ℝ}
    (hk : IsTRIM d k) : (UT : Matrix (Fin n) (Fin n) ℂ) * (H k).map star *
      star (UT : Matrix (Fin n) (Fin n) ℂ) = H k := by rw [hTR.2 k, H.apply_neg_of_isTRIM hk]
/-- Canonical spin-`1/2` time-reversal unitary `i σ_y = !![0, 1; -1, 0]`. -/
def spinHalfTR : Matrix.unitaryGroup (Fin 2) ℂ := ⟨!![(0 : ℂ), 1; -1, 0], by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
@[simp] theorem spinHalfTR_coe :
    (spinHalfTR : Matrix (Fin 2) (Fin 2) ℂ) = !![(0 : ℂ), 1; -1, 0] := rfl
theorem spinHalfTR_sq : (spinHalfTR : Matrix (Fin 2) (Fin 2) ℂ) *
    (spinHalfTR : Matrix (Fin 2) (Fin 2) ℂ).map star = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- `H` has a spectral gap at Fermi energy `EF` at momentum `k`. -/
def BlochHamiltonian.HasGapAt {d n : ℕ} (H : BlochHamiltonian d n) (k : Fin d → ℝ) (EF : ℝ) :
    Prop := ∀ i, (H.isHermitian k).eigenvalues₀ i ≠ EF
/-- `H` is gapped at Fermi energy `EF` everywhere in momentum space. -/
def BlochHamiltonian.IsGapped {d n : ℕ} (H : BlochHamiltonian d n) (EF : ℝ) : Prop :=
  ∀ k, H.HasGapAt k EF
/-- Number of bands of `H` strictly below Fermi energy `EF` at momentum `k`. -/
noncomputable def BlochHamiltonian.numOccupiedBands {d n : ℕ} (H : BlochHamiltonian d n)
    (EF : ℝ) (k : Fin d → ℝ) : ℕ := #{i | (H.isHermitian k).eigenvalues₀ i < EF}
theorem BlochHamiltonian.numOccupiedBands_def {d n : ℕ} (H : BlochHamiltonian d n)
    (EF : ℝ) (k : Fin d → ℝ) :
    H.numOccupiedBands EF k = #{i | (H.isHermitian k).eigenvalues₀ i < EF} := rfl
theorem BlochHamiltonian.numOccupiedBands_le {d n : ℕ} (H : BlochHamiltonian d n) (EF : ℝ)
    (k : Fin d → ℝ) : H.numOccupiedBands EF k ≤ n := (card_filter_le _ _).trans (by simp)
private theorem isHermitian_sub_smul_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (μ : ℝ) :
    A - (μ : ℂ) • 1 = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i => ((hA.eigenvalues i - μ : ℝ) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
  let U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply,
    show (μ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = U * ((μ : ℂ) • 1) * star U by
      rw [mul_smul_comm, smul_mul_assoc, mul_one, mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2]]
  simp only [U, ← sub_mul, ← mul_sub]; congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
private theorem isHermitian_det_sub_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (EF : ℝ) :
    (A - (EF : ℂ) • 1).det =
      ∏ i : Fin (Fintype.card (Fin n)), ((hA.eigenvalues₀ i - EF : ℝ) : ℂ) := by
  rw [isHermitian_sub_smul_eq hA EF, det_mul, det_mul, mul_right_comm, ← det_mul,
    mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2, det_one, one_mul, det_diagonal]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  exact Fintype.prod_equiv e.symm _ (fun i => ((hA.eigenvalues₀ i - EF : ℝ) : ℂ)) fun i => by
    rw [← hA.eigenvalues_apply_equivOfCardEq (e.symm i), e.apply_symm_apply]
theorem BlochHamiltonian.hasGapAt_iff_det_ne_zero {d n : ℕ} (H : BlochHamiltonian d n)
    (k : Fin d → ℝ) (EF : ℝ) : H.HasGapAt k EF ↔ (H k - (EF : ℂ) • 1).det ≠ 0 := by
  rw [← H.toFun_eq_coe, isHermitian_det_sub_smul (H.isHermitian k) EF, prod_ne_zero_iff]
  simp [HasGapAt, sub_eq_zero]
theorem BlochHamiltonian.hasGapAt_iff_isUnit {d n : ℕ} (H : BlochHamiltonian d n)
    (k : Fin d → ℝ) (EF : ℝ) : H.HasGapAt k EF ↔ IsUnit (H k - (EF : ℂ) • 1) := by
  rw [H.hasGapAt_iff_det_ne_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
theorem BlochHamiltonian.isGapped_iff_det_ne_zero {d n : ℕ} (H : BlochHamiltonian d n)
    (EF : ℝ) : H.IsGapped EF ↔ ∀ k, (H k - (EF : ℂ) • 1).det ≠ 0 :=
  forall_congr' fun k => H.hasGapAt_iff_det_ne_zero k EF
/-! ## Section 2: Kramers Degeneracy Theorem -/
/-- Anti-linear time-reversal operator `θ(v) = UT *ᵥ conj(v)` on `Fin n → ℂ`. -/
def timeReversalMap {n : ℕ} (UT : Matrix.unitaryGroup (Fin n) ℂ) (v : Fin n → ℂ) : Fin n → ℂ :=
  (UT : Matrix (Fin n) (Fin n) ℂ) *ᵥ star v
@[simp] theorem timeReversalMap_add {n : ℕ} (UT : Matrix.unitaryGroup (Fin n) ℂ) (v w : Fin n → ℂ) :
    timeReversalMap UT (v + w) = timeReversalMap UT v + timeReversalMap UT w := by
  simp only [timeReversalMap, star_add, mulVec_add]
@[simp] theorem timeReversalMap_smul {n : ℕ} (UT : Matrix.unitaryGroup (Fin n) ℂ) (c : ℂ)
    (v : Fin n → ℂ) : timeReversalMap UT (c • v) = star c • timeReversalMap UT v := by
  simp only [timeReversalMap, star_smul, mulVec_smul]
theorem timeReversalMap_involutive {n : ℕ} (UT : Matrix.unitaryGroup (Fin n) ℂ)
    (hUT2 : (UT : Matrix (Fin n) (Fin n) ℂ) * (UT : Matrix (Fin n) (Fin n) ℂ).map star = -1)
    (v : Fin n → ℂ) : timeReversalMap UT (timeReversalMap UT v) = -v := by
  have hmap : star ((UT : Matrix (Fin n) (Fin n) ℂ) *ᵥ star v) =
      (UT : Matrix (Fin n) (Fin n) ℂ).map star *ᵥ v := by ext i; simp [mulVec, dotProduct]
  simp only [timeReversalMap, hmap, mulVec_mulVec, hUT2, neg_mulVec, one_mulVec]
private theorem dotProduct_star_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (star M *ᵥ y) := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_apply, sum_mul, mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem dotProduct_star_timeReversalMap_timeReversalMap {n : ℕ}
    (UT : Matrix.unitaryGroup (Fin n) ℂ) (v w : Fin n → ℂ) :
    dotProduct (star (timeReversalMap UT v)) (timeReversalMap UT w) = dotProduct (star w) v := by
  rw [timeReversalMap, timeReversalMap, dotProduct_star_mulVec, mulVec_mulVec,
    mem_unitaryGroup_iff'.mp UT.2, one_mulVec]
  simp only [dotProduct, Pi.star_apply, star_star]; exact sum_congr rfl fun _ _ => mul_comm _ _
theorem dotProduct_star_timeReversalMap_self {n : ℕ} (UT : Matrix.unitaryGroup (Fin n) ℂ)
    (hUT2 : (UT : Matrix (Fin n) (Fin n) ℂ) * (UT : Matrix (Fin n) (Fin n) ℂ).map star = -1)
    (v : Fin n → ℂ) : dotProduct (star (timeReversalMap UT v)) v = 0 := by
  let U := (UT : Matrix (Fin n) (Fin n) ℂ)
  have hT : (star U)ᵀ = -star U := by rw [show (star U)ᵀ = U.map star by ext i j; simp,
    ← one_mul (U.map star), ← mem_unitaryGroup_iff'.mp UT.2, mul_assoc, hUT2, mul_neg, mul_one]
  change star (U *ᵥ star v) ⬝ᵥ v = 0; rw [dotProduct_star_mulVec, star_star]
  have hneg : v ⬝ᵥ star U *ᵥ v = -(v ⬝ᵥ star U *ᵥ v) := by conv_lhs =>
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, neg_mulVec, neg_dotProduct, dotProduct_comm]
  exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero
private theorem dotProduct_star_self_eq_zero_iff {n : ℕ} (v : Fin n → ℂ) :
    star v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h => funext fun i => norm_eq_zero.mp (sq_eq_zero_iff.mp ?_), fun h => by simp [h]⟩
  have hre : ∑ j : Fin n, ‖v j‖ ^ 2 = 0 := by
    simpa [dotProduct, Complex.star_def, Complex.conj_mul', Complex.re_sum,
      ← Complex.ofReal_pow] using congrArg Complex.re h
  exact (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hre i (mem_univ i)
private theorem dotProduct_star_comm {n : ℕ} (x y : Fin n → ℂ) :
    star x ⬝ᵥ y = star (star y ⬝ᵥ x) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact sum_congr rfl fun _ _ => mul_comm _ _
theorem timeReversalMap_mulVec_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {UT : Matrix.unitaryGroup (Fin n) ℂ} (hsymm :
      (UT : Matrix (Fin n) (Fin n) ℂ) * A.map star * star (UT : Matrix (Fin n) (Fin n) ℂ) = A)
    (v : Fin n → ℂ) : A *ᵥ timeReversalMap UT v = timeReversalMap UT (A *ᵥ v) := by
  let U := (UT : Matrix (Fin n) (Fin n) ℂ)
  have hconj : A * U = U * A.map star := by
    conv_lhs => rw [← hsymm]
    rw [mul_assoc (U * A.map star), mem_unitaryGroup_iff'.mp UT.2, mul_one]
  rw [timeReversalMap, timeReversalMap, mulVec_mulVec, hconj,
    show star (A *ᵥ v) = A.map star *ᵥ star v by ext i; simp [mulVec, dotProduct], mulVec_mulVec]
/-- Any `θ`-invariant subspace of `Fin n → ℂ` has even dimension when `Θ² = -1`. -/
theorem even_finrank_of_timeReversal_invariant {n : ℕ} (UT : Matrix.unitaryGroup (Fin n) ℂ)
    (hUT2 : (UT : Matrix (Fin n) (Fin n) ℂ) * (UT : Matrix (Fin n) (Fin n) ℂ).map star = -1)
    (W : Submodule ℂ (Fin n → ℂ)) (hinv : ∀ v ∈ W, timeReversalMap UT v ∈ W) :
    Even (Module.finrank ℂ W) := by
  classical
  suffices ∀ m (W : Submodule ℂ (Fin n → ℂ)), (∀ v ∈ W, timeReversalMap UT v ∈ W) →
      Module.finrank ℂ W = m → Even m from this _ W hinv rfl
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
  intro W hinvW hm; by_cases hm0 : m = 0
  · subst hm0; exact ⟨0, rfl⟩
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun (hbot : W = ⊥) => hm0 (by rw [← hm, hbot, finrank_bot]))
  let θv := timeReversalMap UT v
  have hθv0 : θv ≠ 0 := fun hz => hv0 <| neg_eq_zero.mp <| by
    have hi := timeReversalMap_involutive UT hUT2 v
    change timeReversalMap UT θv = -v at hi; rw [hz] at hi; simpa [timeReversalMap] using hi.symm
  have horth : star θv ⬝ᵥ v = 0 := dotProduct_star_timeReversalMap_self UT hUT2 v
  have horth' : star v ⬝ᵥ θv = 0 := by rw [dotProduct_star_comm, horth, star_zero]
  have hvv := mt (dotProduct_star_self_eq_zero_iff v).mp hv0
  have hθθ := mt (dotProduct_star_self_eq_zero_iff θv).mp hθv0
  let orth (u : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := (star u ⬝ᵥ ·), map_add' := fun _ _ => dotProduct_add _ _ _,
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  let P := Submodule.span ℂ {v, θv}
  let W' := W ⊓ LinearMap.ker (orth v) ⊓ LinearMap.ker (orth θv)
  have hPW : P ≤ W := Submodule.span_le.mpr <| by
    rintro x (rfl | rfl) <;> [exact hvW; exact hinvW v hvW]
  have hpair : ∀ a b : ℂ, star v ⬝ᵥ (a • v + b • θv) = 0 →
      star θv ⬝ᵥ (a • v + b • θv) = 0 → a = 0 ∧ b = 0 := fun a b h1 h2 =>
    ⟨by simpa [dotProduct_add, dotProduct_smul, horth', hvv] using h1,
     by simpa [dotProduct_add, dotProduct_smul, horth, hθθ] using h2⟩
  have hsup : P ⊔ W' = W := le_antisymm (sup_le hPW fun _ hx => hx.1.1) fun w hw => by
    let p := (star v ⬝ᵥ w / (star v ⬝ᵥ v)) • v + (star θv ⬝ᵥ w / (star θv ⬝ᵥ θv)) • θv
    have hpP : p ∈ P := Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
    refine (show w = p + (w - p) by abel) ▸ Submodule.add_mem_sup hpP ⟨⟨W.sub_mem hw
      (hPW hpP), by simp [p, orth, dotProduct_sub, dotProduct_add, dotProduct_smul, horth',
        div_mul_cancel₀ _ hvv]⟩, by simp [p, orth, dotProduct_sub, dotProduct_add,
          dotProduct_smul, horth, div_mul_cancel₀ _ hθθ]⟩
  have hinf : P ⊓ W' = ⊥ := eq_bot_iff.mpr fun x ⟨hxP, ⟨_, hv⟩, hθ⟩ => by
    rcases Submodule.mem_span_pair.mp hxP with ⟨a, b, rfl⟩
    obtain ⟨rfl, rfl⟩ := hpair a b hv hθ; simp
  have hfinP : Module.finrank ℂ P = 2 := by
    have hlin : LinearIndependent ℂ ![v, θv] := Fintype.linearIndependent_iff.mpr fun g hg i => by
      have hg' : g 0 • v + g 1 • θv = 0 := by simpa [Fin.sum_univ_two] using hg
      have := hpair (g 0) (g 1) (by rw [hg', dotProduct_zero]) (by rw [hg', dotProduct_zero])
      fin_cases i <;> tauto
    rw [show P = Submodule.span ℂ (Set.range ![v, θv]) from by
        dsimp only [P]; congr 1; ext x; simp; tauto, finrank_span_eq_card hlin, Fintype.card_fin]
  have hinvW' : ∀ w ∈ W', timeReversalMap UT w ∈ W' := fun w ⟨⟨hw1, hw2⟩, hw3⟩ =>
    ⟨⟨hinvW w hw1, by
      have h := dotProduct_star_timeReversalMap_timeReversalMap UT θv w
      rw [show timeReversalMap UT θv = -v from timeReversalMap_involutive UT hUT2 v, star_neg,
        neg_dotProduct, dotProduct_star_comm w θv, show star θv ⬝ᵥ w = 0 from hw3, star_zero,
        neg_eq_zero] at h; exact h⟩,
     by simpa [orth, dotProduct_star_comm w v, show star v ⬝ᵥ w = 0 from hw2] using
       dotProduct_star_timeReversalMap_timeReversalMap UT v w⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P W'
  rw [hsup, hinf, finrank_bot, add_zero, hfinP] at hsum
  obtain ⟨r, hr⟩ := ih _ (by omega) W' hinvW' rfl; exact ⟨r + 1, by omega⟩
/-- **Kramers Degeneracy Theorem (eigenspace form)**: every eigenspace of a `Θ`-invariant
Hermitian matrix (`Θ² = -1`) has even dimension. -/
theorem kramers_even_finrank_eigenspace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {UT : Matrix.unitaryGroup (Fin n) ℂ}
    (hUT2 : (UT : Matrix (Fin n) (Fin n) ℂ) * (UT : Matrix (Fin n) (Fin n) ℂ).map star = -1)
    (hsymm : (UT : Matrix (Fin n) (Fin n) ℂ) * A.map star *
      star (UT : Matrix (Fin n) (Fin n) ℂ) = A) (μ : ℝ) :
    2 ∣ Module.finrank ℂ (LinearMap.ker (A.mulVecLin - (μ : ℂ) • LinearMap.id)) := by
  rw [← even_iff_two_dvd]; refine even_finrank_of_timeReversal_invariant UT hUT2 _ fun v hv => ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, mulVecLin_apply,
    LinearMap.id_apply, sub_eq_zero] at hv ⊢
  rw [timeReversalMap_mulVec_comm hsymm, hv, timeReversalMap_smul]; simp
/-- Every `Θ`-invariant space with `Θ² = -1` has even dimension `n`. -/
theorem kramers_even_dim {n : ℕ} (UT : Matrix.unitaryGroup (Fin n) ℂ)
    (hUT2 : (UT : Matrix (Fin n) (Fin n) ℂ) * (UT : Matrix (Fin n) (Fin n) ℂ).map star = -1) :
    Even n := by simpa using even_finrank_of_timeReversal_invariant UT hUT2 ⊤ fun _ _ => trivial
/-- **Kramers Degeneracy Theorem (eigenvalue multiplicity form)**: every eigenvalue `μ : ℝ` of a
`Θ`-invariant Hermitian matrix occurs with even multiplicity. -/
theorem kramers_even_eigenvalue_multiplicity {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {UT : Matrix.unitaryGroup (Fin n) ℂ}
    (hUT2 : (UT : Matrix (Fin n) (Fin n) ℂ) * (UT : Matrix (Fin n) (Fin n) ℂ).map star = -1)
    (hsymm : (UT : Matrix (Fin n) (Fin n) ℂ) * A.map star *
      star (UT : Matrix (Fin n) (Fin n) ℂ) = A) (μ : ℝ) : Even #{i | hA.eigenvalues₀ i = μ} := by
  classical
  let U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU1 : U * star U = 1 := mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hU2 : star U * U = 1 := mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  let d : Fin n → ℂ := fun i => ((hA.eigenvalues i - μ : ℝ) : ℂ)
  let g (f : {i : Fin n // hA.eigenvalues i = μ} → ℂ) (i : Fin n) : ℂ :=
    if hi : hA.eigenvalues i = μ then f ⟨i, hi⟩ else 0
  let e : ({i : Fin n // hA.eigenvalues i = μ} → ℂ) ≃ₗ[ℂ]
      LinearMap.ker (A.mulVecLin - (μ : ℂ) • LinearMap.id) :=
    { toFun := fun f => ⟨U *ᵥ g f, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, mulVecLin_apply,
          LinearMap.id_apply, show A *ᵥ (U *ᵥ g f) - (μ : ℂ) • (U *ᵥ g f) =
          (A - (μ : ℂ) • 1) *ᵥ (U *ᵥ g f) by rw [sub_mulVec, smul_mulVec, one_mulVec],
          mulVec_mulVec, isHermitian_sub_smul_eq hA μ, mul_assoc, hU2, mul_one, ← mulVec_mulVec,
          show diagonal d *ᵥ g f = 0 from funext fun i => by
            by_cases hi : hA.eigenvalues i = μ <;> simp [d, g, hi, mulVec_diagonal], mulVec_zero]⟩
      map_add' := fun f₁ f₂ => Subtype.ext <| by
        change U *ᵥ g (f₁ + f₂) = U *ᵥ g f₁ + U *ᵥ g f₂; rw [← mulVec_add]; congr 1; ext i
        by_cases hi : hA.eigenvalues i = μ <;> simp [g, hi]
      map_smul' := fun c f => Subtype.ext <| by
        change U *ᵥ g (c • f) = c • (U *ᵥ g f); rw [← mulVec_smul]; congr 1; ext i
        by_cases hi : hA.eigenvalues i = μ <;> simp [g, hi]
      invFun := fun w i => (star U *ᵥ w.1) i.1
      left_inv := fun f => funext fun ⟨i, hi⟩ => by
        simpa [g, hi] using congrFun (by simp [mulVec_mulVec, hU2] : star U *ᵥ (U *ᵥ g f) = g f) i
      right_inv := fun ⟨w, hw⟩ => Subtype.ext <| by
        have hw0 : (A - (μ : ℂ) • 1) *ᵥ w = 0 := by
          rw [sub_mulVec, smul_mulVec, one_mulVec]; exact hw
        have hdw : diagonal d *ᵥ (star U *ᵥ w) = 0 := by
          rw [mulVec_mulVec, show diagonal d * star U = star U * (A - (μ : ℂ) • 1) by
              rw [isHermitian_sub_smul_eq hA μ, ← mul_assoc, ← mul_assoc, hU2, one_mul],
            ← mulVec_mulVec, hw0, mulVec_zero]
        have hg : g (fun i => (star U *ᵥ w) i.1) = star U *ᵥ w := funext fun i => by
          by_cases hi : hA.eigenvalues i = μ
          · simp [g, hi]
          · have hdi : d i ≠ 0 := by dsimp [d]; exact_mod_cast sub_ne_zero.mpr hi
            simp [g, hi]; simpa [mulVec_diagonal, hdi, eq_comm] using congrFun hdw i
        change U *ᵥ g (fun i => (star U *ᵥ w) i.1) = w; rw [hg, mulVec_mulVec, hU1, one_mulVec] }
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  rw [show #{i | hA.eigenvalues₀ i = μ} =
      Module.finrank ℂ (LinearMap.ker (A.mulVecLin - (μ : ℂ) • LinearMap.id)) by
    rw [← Fintype.card_coe, ← e.finrank_eq, Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_congr (Equiv.subtypeEquiv eqv fun i => by
      simp [hA.eigenvalues_apply_equivOfCardEq, eqv])]
  exact even_iff_two_dvd.mpr (kramers_even_finrank_eigenspace hUT2 hsymm μ)
/-- **Kramers Degeneracy Theorem (occupied count form)**: for any Fermi energy `EF : ℝ`, the
number of eigenvalues strictly below `EF` of a `Θ`-invariant Hermitian matrix is even. -/
theorem kramers_even_occupied_count {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) {UT : Matrix.unitaryGroup (Fin n) ℂ}
    (hUT2 : (UT : Matrix (Fin n) (Fin n) ℂ) * (UT : Matrix (Fin n) (Fin n) ℂ).map star = -1)
    (hsymm : (UT : Matrix (Fin n) (Fin n) ℂ) * A.map star *
      star (UT : Matrix (Fin n) (Fin n) ℂ) = A) (EF : ℝ) : Even #{i | hA.eigenvalues₀ i < EF} := by
  classical
  let t : Finset ℝ := (univ.image hA.eigenvalues₀).filter (· < EF)
  have hsum : #{i | hA.eigenvalues₀ i < EF} = ∑ μ ∈ t, #{i | hA.eigenvalues₀ i = μ} := by
    rw [card_eq_sum_card_fiberwise (f := hA.eigenvalues₀) (t := t) fun i hi =>
      mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.mp hi).2⟩]
    refine sum_congr rfl fun μ hμ => congrArg Finset.card <| ext fun i => by
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      exact fun h => h ▸ (mem_filter.mp hμ).2
  exact hsum ▸ even_iff_two_dvd.mpr (dvd_sum fun μ _ =>
    even_iff_two_dvd.mp (kramers_even_eigenvalue_multiplicity hA hUT2 hsymm μ))
/-- At every TRIM `k`, a `Θ`-invariant Bloch Hamiltonian has an even number of occupied bands. -/
theorem BlochHamiltonian.even_numOccupiedBands_at_isTRIM {d n : ℕ} (H : BlochHamiltonian d n)
    {UT : Matrix.unitaryGroup (Fin n) ℂ} (hTR : HasTimeReversalSymm H UT)
    {k : Fin d → ℝ} (hk : IsTRIM d k) (EF : ℝ) : Even (H.numOccupiedBands EF k) :=
  kramers_even_occupied_count (H.isHermitian k) hTR.1 (hTR.trim_comm hk) EF
/-! ## Section 3: Gapped Band Constancy & Appendix E (`sec:pottingsoil`) -/
@[fun_prop] theorem BlochHamiltonian.continuous_eigenvalues₀ {d n : ℕ} (H : BlochHamiltonian d n) :
    Continuous (fun k => (H.isHermitian k).eigenvalues₀) :=
  Matrix.continuous_eigenvalues₀.comp (H.continuous.subtype_mk H.isHermitian)
theorem BlochHamiltonian.eigenvalue_lt_const_of_isPreconnected {d n : ℕ}
    (H : BlochHamiltonian d n) {EF : ℝ} {S : Set (Fin d → ℝ)}
    (hS : IsPreconnected S) (hgap : ∀ k ∈ S, H.HasGapAt k EF)
    {k₁ k₂ : Fin d → ℝ} (hk₁ : k₁ ∈ S) (hk₂ : k₂ ∈ S) (i : Fin (Fintype.card (Fin n))) :
    (H.isHermitian k₁).eigenvalues₀ i < EF ↔ (H.isHermitian k₂).eigenvalues₀ i < EF := by
  let f : (Fin d → ℝ) → ℝ := fun k => (H.isHermitian k).eigenvalues₀ i
  have himg := hS.image f ((continuous_apply i).comp H.continuous_eigenvalues₀).continuousOn
  have havoid : ∀ y ∈ f '' S, y ≠ EF := by rintro _ ⟨k, hk, rfl⟩; exact hgap k hk i
  constructor <;> intro hlt <;> by_contra hge <;> rw [not_lt] at hge
  · exact havoid EF (himg.Icc_subset ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, rfl⟩ ⟨hlt.le, hge⟩) rfl
  · exact havoid EF (himg.Icc_subset ⟨k₂, hk₂, rfl⟩ ⟨k₁, hk₁, rfl⟩ ⟨hlt.le, hge⟩) rfl
/-- On any preconnected gapped subset of momentum space, `numOccupiedBands` is constant. -/
theorem BlochHamiltonian.numOccupiedBands_const_of_isPreconnected {d n : ℕ}
    (H : BlochHamiltonian d n) {EF : ℝ} {S : Set (Fin d → ℝ)}
    (hS : IsPreconnected S) (hgap : ∀ k ∈ S, H.HasGapAt k EF)
    {k₁ k₂ : Fin d → ℝ} (hk₁ : k₁ ∈ S) (hk₂ : k₂ ∈ S) :
    H.numOccupiedBands EF k₁ = H.numOccupiedBands EF k₂ := by
  simp only [BlochHamiltonian.numOccupiedBands_def]; congr 1; ext i
  simpa using H.eigenvalue_lt_const_of_isPreconnected hS hgap hk₁ hk₂ i
theorem BlochHamiltonian.numOccupiedBands_const_of_isGapped {d n : ℕ}
    (H : BlochHamiltonian d n) {EF : ℝ} (hgap : H.IsGapped EF) (k₁ k₂ : Fin d → ℝ) :
    H.numOccupiedBands EF k₁ = H.numOccupiedBands EF k₂ :=
  H.numOccupiedBands_const_of_isPreconnected convex_univ.isPreconnected
    (fun k _ => hgap k) (Set.mem_univ k₁) (Set.mem_univ k₂)
/-- **Appendix E (`sec:pottingsoil`)**: Any gapped `Θ`-invariant Bloch Hamiltonian in arbitrary
dimension `d` and lattice size `L : Fin d → ℕ` (odd or even) has constant even band filling
`2r ∈ 2ℤ` per unit cell. -/
theorem kramers_even_filling_per_unit_cell {d n : ℕ} (H : BlochHamiltonian d n)
    {UT : Matrix.unitaryGroup (Fin n) ℂ} (hTR : HasTimeReversalSymm H UT)
    {EF : ℝ} (hgap : H.IsGapped EF) (L : Fin d → ℕ) :
    (∀ k, H.numOccupiedBands EF k = H.numOccupiedBands EF 0) ∧
      ∃ r : ℕ, H.numOccupiedBands EF 0 = 2 * r ∧
        ∑ m : ((i : Fin d) → Fin (L i)),
          H.numOccupiedBands EF (fun i => 2 * Real.pi * (m i : ℝ) / (L i : ℝ)) =
            (∏ i, L i) * (2 * r) := by
  have hconst := fun k => H.numOccupiedBands_const_of_isGapped hgap k 0
  obtain ⟨r, hr⟩ := H.even_numOccupiedBands_at_isTRIM hTR (isTRIM_zero d) EF
  exact ⟨hconst, r, by omega, by simp_rw [hconst, sum_const, card_univ, Fintype.card_pi,
    Fintype.prod_congr _ _ (fun i => Fintype.card_fin (L i)), smul_eq_mul, hr, two_mul]⟩
/-- **Appendix E (1D flux-threading ring)**: for any `L ≥ 1` and flux `Φ : ℝ`, a gapped 1D
`Θ`-invariant Bloch Hamiltonian has `L * (2r)` occupied states on `k_m(Φ) = (2π m + Φ) / L`. -/
theorem kramers_even_filling_ring_1d {n : ℕ} (H : BlochHamiltonian 1 n)
    {UT : Matrix.unitaryGroup (Fin n) ℂ} (hTR : HasTimeReversalSymm H UT)
    {EF : ℝ} (hgap : H.IsGapped EF) (L : ℕ) (Φ : ℝ) :
    ∃ r : ℕ, H.numOccupiedBands EF 0 = 2 * r ∧
      ∑ m : Fin L,
        H.numOccupiedBands EF (fun _ => (2 * Real.pi * (m : ℝ) + Φ) / (L : ℝ)) = L * (2 * r) := by
  obtain ⟨r, hr⟩ := H.even_numOccupiedBands_at_isTRIM hTR (isTRIM_zero 1) EF
  have hconst : ∀ k, H.numOccupiedBands EF k = 2 * r := fun k => by
    rw [H.numOccupiedBands_const_of_isGapped hgap k 0]; omega
  exact ⟨r, by omega, by simp_rw [hconst, sum_const, card_fin, smul_eq_mul]⟩
/-- **Appendix E no-go**: odd integer filling `ν` per unit cell rules out a gapped `Θ`-invariant
Bloch insulator. -/
theorem not_isGapped_of_odd_filling_per_unit_cell {d n : ℕ} (H : BlochHamiltonian d n)
    {UT : Matrix.unitaryGroup (Fin n) ℂ} (hTR : HasTimeReversalSymm H UT)
    (EF : ℝ) (L : Fin d → ℕ) (hL : ∀ i, 0 < L i) {ν : ℕ} (hν : Odd ν)
    (hfill : ∑ m : ((i : Fin d) → Fin (L i)),
      H.numOccupiedBands EF (fun i => 2 * Real.pi * (m i : ℝ) / (L i : ℝ)) = (∏ i, L i) * ν) :
    ¬ H.IsGapped EF := by
  intro hgap; obtain ⟨_, r, _, hr⟩ := kramers_even_filling_per_unit_cell H hTR hgap L
  have := mul_left_cancel₀ (prod_pos fun i _ => hL i).ne' (hfill.symm.trans hr)
  obtain ⟨k, hk⟩ := hν; omega
/-! ## Section 4: 2-Band TRIM No-Pair & Non-TRIM Chirality Preservation -/
/-- Any `2 × 2` unitary matrix `UT` with `UT * conj(UT) = -1` reverses every Pauli matrix
under anti-unitary conjugation `A ↦ UT * conj(A) * UT†`. -/
theorem pauli_conj_timeReversal (UT : Matrix.unitaryGroup (Fin 2) ℂ)
    (hUT2 : (UT : Matrix (Fin 2) (Fin 2) ℂ) * (UT : Matrix (Fin 2) (Fin 2) ℂ).map star = -1)
    (x : Fin 3 → ℝ) :
    (UT : Matrix (Fin 2) (Fin 2) ℂ) * (TauCeti.pauli x).map star *
      star (UT : Matrix (Fin 2) (Fin 2) ℂ) = -TauCeti.pauli x := by
  let U := (UT : Matrix (Fin 2) (Fin 2) ℂ)
  have hmap : U.map star = -star U := by
    rw [← one_mul (U.map star), ← mem_unitaryGroup_iff'.mp UT.2, mul_assoc, hUT2, mul_neg, mul_one]
  have hskew : ∀ i j, U i j = -U j i := fun i j => by
    simpa [conjTranspose_apply] using congrArg star (congrFun (congrFun hmap i) j)
  have hdiag : ∀ i, U i i = 0 := fun i =>
    (mul_eq_zero.mp (by linear_combination hskew i i : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero
  let c : ℂ := U 0 1; let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have hc : c * star c = 1 := by
    simpa [c, U, Matrix.mul_apply, Fin.sum_univ_two, hdiag 0] using
      congrFun (congrFun (mem_unitaryGroup_iff.mp UT.2) 0) 0
  have hUJ : (UT : Matrix (Fin 2) (Fin 2) ℂ) = c • J := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c, J, U, hdiag 0, hdiag 1, hskew 1 0]
  have hJ : J * (TauCeti.pauli x).map star * star J = -TauCeti.pauli x := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two, TauCeti.pauli_apply]; ring
  rw [hUJ]; simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (star c),
    hc, one_smul, hJ]
/-- A `2 × 2` `Θ`-invariant Hermitian matrix is a real scalar multiple of the identity. -/
theorem twoBand_hermitian_tr_eq_smul_one {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    {UT : Matrix.unitaryGroup (Fin 2) ℂ}
    (hUT2 : (UT : Matrix (Fin 2) (Fin 2) ℂ) * (UT : Matrix (Fin 2) (Fin 2) ℂ).map star = -1)
    (hsymm : (UT : Matrix (Fin 2) (Fin 2) ℂ) * A.map star *
      star (UT : Matrix (Fin 2) (Fin 2) ℂ) = A) : ∃ c : ℝ, A = (c : ℂ) • 1 := by
  classical
  let μ := hA.eigenvalues₀ 0
  obtain ⟨r, hr⟩ := kramers_even_eigenvalue_multiplicity hA hUT2 hsymm μ
  have hpos : 0 < #{i | hA.eigenvalues₀ i = μ} := card_pos.mpr ⟨0, by simp [μ]⟩
  have hle : #{i | hA.eigenvalues₀ i = μ} ≤ 2 := (card_filter_le _ _).trans (by simp)
  have huniv := eq_univ_of_card (univ.filter fun i => hA.eigenvalues₀ i = μ)
    (by simpa using (by omega : #{i | hA.eigenvalues₀ i = μ} = 2))
  have hall : ∀ i : Fin 2, hA.eigenvalues i = μ := fun i => (mem_filter.mp
    (eq_univ_iff_forall.mp huniv ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i))).2
  exact ⟨μ, by rw [hA.spectral_theorem, show diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
    (μ : ℂ) • 1 by ext i j; by_cases hij : i = j <;> simp [hij, hall], map_smul, map_one]⟩
theorem BlochHamiltonian.twoBand_trim_eq_scalar {d : ℕ} (H : BlochHamiltonian d 2)
    {UT : Matrix.unitaryGroup (Fin 2) ℂ} (hTR : HasTimeReversalSymm H UT)
    {k : Fin d → ℝ} (hk : IsTRIM d k) : ∃ c : ℝ, H k = (c : ℂ) • 1 :=
  twoBand_hermitian_tr_eq_smul_one (H.isHermitian k) hTR.1 (hTR.trim_comm hk)
theorem BlochHamiltonian.twoBand_trim_numOccupiedBands_ne_one {d : ℕ} (H : BlochHamiltonian d 2)
    {UT : Matrix.unitaryGroup (Fin 2) ℂ} (hTR : HasTimeReversalSymm H UT) {k : Fin d → ℝ}
    (hk : IsTRIM d k) {EF : ℝ} : H.numOccupiedBands EF k ≠ 1 := by
  obtain ⟨r, hr⟩ := H.even_numOccupiedBands_at_isTRIM hTR hk EF; omega
private theorem one_lt_rank_fin {d : ℕ} (hd : 2 ≤ d) :
    (1 : Cardinal.{0}) < Module.rank ℝ (Fin d → ℝ) := by
  simpa [Module.finrank_eq_rank, Module.finrank_fin_fun ℝ] using
    (Nat.cast_lt (α := Cardinal.{0})).mpr (by omega : 1 < d)
/-- **2-band TRIM no-pair core**: if `d ≥ 2`, `H` is a `2`-band `Θ`-invariant Bloch Hamiltonian
gapped outside a countable set `S`, and some gapped momentum has `1` occupied band, then **every**
TRIM must be gapless (`¬ H.HasGapAt k EF` and `k ∈ S`). -/
theorem BlochHamiltonian.twoBand_all_trim_gapless_of_numOccupied_one {d : ℕ}
    (hd : 2 ≤ d) (H : BlochHamiltonian d 2) {UT : Matrix.unitaryGroup (Fin 2) ℂ}
    (hTR : HasTimeReversalSymm H UT) {EF : ℝ} {S : Set (Fin d → ℝ)} (hS : S.Countable)
    (hgap : ∀ k ∈ Sᶜ, H.HasGapAt k EF) (hocc : ∃ k₁ ∈ Sᶜ, H.numOccupiedBands EF k₁ = 1) :
    ∀ k, IsTRIM d k → ¬ H.HasGapAt k EF ∧ k ∈ S := by
  have hrank := one_lt_rank_fin hd
  have : Nontrivial (Fin d → ℝ) := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hrank)
  have hconn := (hS.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected
  obtain ⟨k₁, hk₁, hocc₁⟩ := hocc; intro k hk
  have hnotgap : ¬ H.HasGapAt k EF := fun hkgap => by
    have hopen : IsOpen {k' : Fin d → ℝ | H.HasGapAt k' EF} := by
      simp only [BlochHamiltonian.HasGapAt, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_ne.preimage ((continuous_apply i).comp H.continuous_eigenvalues₀)
    obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hopen k hkgap
    obtain ⟨y, hyB, hyS⟩ := (hS.dense_compl ℝ).inter_open_nonempty (Metric.ball k r)
      Metric.isOpen_ball ⟨k, Metric.mem_ball_self hr0⟩
    exact H.twoBand_trim_numOccupiedBands_ne_one hTR hk <|
      (H.numOccupiedBands_const_of_isPreconnected (convex_ball k r).isPreconnected
        (fun _ hz => hball hz) (Metric.mem_ball_self hr0) hyB).trans
        ((H.numOccupiedBands_const_of_isPreconnected hconn hgap hyS hk₁).trans hocc₁)
  exact ⟨hnotgap, by by_contra hnot; exact hnotgap (hgap k hnot)⟩
private theorem hasFDerivAt_line_tendsto {d : ℕ} {H : BlochHamiltonian d 2}
    {k₀ u : Fin d → ℝ} {L : (Fin d → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hderiv : HasFDerivAt H.toFun L k₀) :
    Filter.Tendsto (fun t : ℝ => t⁻¹ • (H (k₀ + t • u) - H k₀)) (𝓝[≠] 0) (𝓝 (L u)) := by
  let g : ℝ → (Fin d → ℝ) := fun t => k₀ + t • u
  have hg : Filter.Tendsto g (𝓝[≠] 0) (𝓝 k₀) := by
    have hc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    simpa [g] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hbig : (fun t : ℝ => t • u) =O[ℝ; 𝓝[≠] 0] (fun t : ℝ => t) :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u).isBigOTVS_fun_comp
  have ho : (fun t : ℝ => H (k₀ + t • u) - H k₀ - t • L u) =o[ℝ; 𝓝[≠] 0] fun t => t :=
    ((hderiv.isLittleOTVS.comp_tendsto hg).congr (fun t => by simp [g, map_smul])
      (fun t => by simp [g])).trans_isBigOTVS hbig
  have hsub : Filter.Tendsto (fun t : ℝ => t⁻¹ • (H (k₀ + t • u) - H k₀) - L u) (𝓝[≠] 0)
      (𝓝 0) := ho.tendsto_inv_smul.congr' (eventually_nhdsWithin_of_forall fun t ht => by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ht, one_smul])
  simpa using hsub.add (tendsto_const_nhds (x := L u))
private theorem hasFDerivAt_hermitian_apply {d : ℕ} {H : BlochHamiltonian d 2}
    {k₀ : Fin d → ℝ} {L : (Fin d → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hderiv : HasFDerivAt H.toFun L k₀) (u : Fin d → ℝ) : (L u).IsHermitian := by
  have hct : Continuous (Matrix.conjTranspose : Matrix (Fin 2) (Fin 2) ℂ → _) :=
    continuous_pi fun _ => continuous_pi fun _ => continuous_star.comp (by fun_prop)
  have heq : (fun t : ℝ => (t⁻¹ • (H (k₀ + t • u) - H k₀))ᴴ) =
      (fun t : ℝ => t⁻¹ • (H (k₀ + t • u) - H k₀)) := funext fun t => by
    rw [conjTranspose_smul, star_trivial, ← H.toFun_eq_coe,
      ((H.isHermitian (k₀ + t • u)).sub (H.isHermitian k₀)).eq]
  exact tendsto_nhds_unique (heq ▸ hct.continuousAt.tendsto.comp
    (hasFDerivAt_line_tendsto hderiv)) (hasFDerivAt_line_tendsto hderiv)
/-- Near a linear `2`-band Weyl node `k₀` (`H k₀ = EF • 1` with some traceless nonzero directional
derivative `L u`), any countable set `S` is avoided by a point `k₁ ∉ S` with `1` occupied band. -/
theorem BlochHamiltonian.twoBand_exists_numOccupied_one_near_weyl {d : ℕ} (H : BlochHamiltonian d 2)
    {EF : ℝ} {k₀ : Fin d → ℝ} (hk₀ : H k₀ = (EF : ℂ) • 1)
    {L : (Fin d → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} (hderiv : HasFDerivAt H.toFun L k₀)
    {u : Fin d → ℝ} (htr : (L u).trace = 0) (hne : L u ≠ 0)
    {S : Set (Fin d → ℝ)} (hS : S.Countable) : ∃ k₁ ∈ Sᶜ, H.numOccupiedBands EF k₁ = 1 := by
  have hu0 : u ≠ 0 := fun h => hne (by simp [h])
  obtain ⟨x, hx⟩ := TauCeti.exists_pauli_eq_iff.mpr ⟨hasFDerivAt_hermitian_apply hderiv u, htr⟩
  have hx0 : x ≠ 0 := fun h => hne (by rw [← hx, h, map_zero])
  have hdet_neg : ((L u).det).re < 0 := by
    rw [← hx, TauCeti.det_pauli, Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) fun h =>
      hx0 <| funext fun i => mul_self_eq_zero.mp
        ((sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h.symm i (mem_univ i))
  have hslope : Filter.Tendsto (fun t : ℝ => ((t⁻¹ • (H (k₀ + t • u) - (EF : ℂ) • 1)).det).re)
      (𝓝[>] 0) (𝓝 ((L u).det).re) := by
    simpa only [Function.comp_def, hk₀, BlochHamiltonian.toFun_eq_coe, id_eq] using
      (Complex.continuous_re.comp (Continuous.matrix_det continuous_id)).continuousAt.tendsto.comp
        ((hasFDerivAt_line_tendsto hderiv (u := u)).mono_left (nhdsWithin_mono 0 fun _ => ne_of_gt))
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hslope.eventually (Iio_mem_nhds hdet_neg)))
  have hT : {t : ℝ | k₀ + t • u ∈ S}.Countable := hS.preimage fun a b hab => sub_eq_zero.mp
    ((smul_eq_zero.mp (by simpa [sub_smul] using sub_eq_zero.mpr hab)).resolve_right hu0)
  obtain ⟨t, htI, htS⟩ := (hT.dense_compl ℝ).inter_open_nonempty (Set.Ioo 0 δ) isOpen_Ioo
    ⟨δ / 2, half_pos hδ0, half_lt_self hδ0⟩
  have hdet_t : ((H (k₀ + t • u) - (EF : ℂ) • 1).det).re < 0 := by
    have hneg_t := hδ (by simpa [Real.dist_eq, abs_of_pos htI.1] using htI.2) htI.1
    rw [show t⁻¹ • (H (k₀ + t • u) - (EF : ℂ) • 1) = ((t⁻¹ : ℝ) : ℂ) •
        (H (k₀ + t • u) - (EF : ℂ) • 1) by ext i j; simp [Complex.real_smul],
      det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hneg_t
    nlinarith [sq_pos_of_pos (inv_pos.mpr htI.1)]
  refine ⟨k₀ + t • u, htS, ?_⟩; let hH := H.isHermitian (k₀ + t • u)
  have hprod : (hH.eigenvalues₀ 0 - EF) * (hH.eigenvalues₀ 1 - EF) < 0 := by
    change ((H.toFun (k₀ + t • u) - (EF : ℂ) • 1).det).re < 0 at hdet_t
    rw [isHermitian_det_sub_smul hH EF] at hdet_t
    change (∏ i : Fin 2, ((hH.eigenvalues₀ i - EF : ℝ) : ℂ)).re < 0 at hdet_t
    rwa [Fin.prod_univ_two, ← Complex.ofReal_mul, Complex.ofReal_re] at hdet_t
  have hanti : hH.eigenvalues₀ 1 ≤ hH.eigenvalues₀ 0 := hH.eigenvalues₀_antitone (by decide)
  have hsplit : hH.eigenvalues₀ 1 < EF ∧ EF < hH.eigenvalues₀ 0 := by
    rcases mul_neg_iff.mp hprod with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨sub_neg.mp h1, sub_pos.mp h0⟩
    · exfalso; linarith
  rw [BlochHamiltonian.numOccupiedBands_def, show univ.filter (fun i : Fin (Fintype.card (Fin 2))
      => hH.eigenvalues₀ i < EF) = {1} by
    ext i; fin_cases i
    · simp [not_lt.mpr hsplit.2.le]
    · simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact iff_of_true hsplit.1 rfl,
    card_singleton]
/-- In `3D`, a `2`-band `Θ`-invariant Bloch Hamiltonian with a linear Weyl node and countable
gapless locus `S` must be gapless at all `8` distinct TRIMs in `[0, 2π)³`. -/
theorem twoBand_trim_no_pair_three_d (H : BlochHamiltonian 3 2)
    {UT : Matrix.unitaryGroup (Fin 2) ℂ} (hTR : HasTimeReversalSymm H UT)
    {EF : ℝ} {S : Set (Fin 3 → ℝ)} (hS : S.Countable) (hgap : ∀ k ∈ Sᶜ, H.HasGapAt k EF)
    {k₀ : Fin 3 → ℝ} (hk₀ : H k₀ = (EF : ℂ) • 1) {L : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hderiv : HasFDerivAt H.toFun L k₀) {u : Fin 3 → ℝ} (htr : (L u).trace = 0) (hne : L u ≠ 0) :
    (∀ b : Fin 3 → Bool, ¬ H.HasGapAt (trimInIco b) EF ∧ trimInIco b ∈ S) ∧
      ∃ T : Finset (Fin 3 → ℝ), T.card = 8 ∧
        (∀ k ∈ T, IsTRIM 3 k ∧ (∀ i, k i ∈ Set.Ico 0 (2 * Real.pi)) ∧ k ∈ S) := by
  have hall := H.twoBand_all_trim_gapless_of_numOccupied_one (by decide) hTR hS hgap
    (H.twoBand_exists_numOccupied_one_near_weyl hk₀ hderiv htr hne hS)
  refine ⟨fun b => hall (trimInIco b) (isTRIM_trimInIco b), univ.image (trimInIco (d := 3)),
    by rw [card_image_of_injective _ (trimInIco_injective 3), card_univ]; simp, fun k hk => by
      obtain ⟨b, _, rfl⟩ := mem_image.mp hk
      exact ⟨isTRIM_trimInIco b, trimInIco_mem_Ico b, (hall _ (isTRIM_trimInIco b)).2⟩⟩
/-- A `3D` 2-band Weyl linearization `H_lin q = ∑ a j, (v a j * q j) • σ_a = pauli (v *ᵥ q)`. -/
def IsTwoBandWeylLinearization (v : Matrix (Fin 3) (Fin 3) ℝ)
    (H_lin : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ q, H_lin q = TauCeti.pauli (v *ᵥ q)
theorem isTwoBandWeylLinearization_iff_sum (v : Matrix (Fin 3) (Fin 3) ℝ)
    (H_lin : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ) :
    IsTwoBandWeylLinearization v H_lin ↔ ∀ q, H_lin q = ∑ a : Fin 3, ∑ j : Fin 3,
      ((v a j * q j : ℝ) : ℂ) • TauCeti.pauli (Pi.single a 1) := by
  refine forall_congr' fun q => ?_
  have hv : v *ᵥ q = ∑ a : Fin 3, (∑ j : Fin 3, v a j * q j) • Pi.single a (1 : ℝ) := by
    ext a; simp [mulVec, dotProduct, Pi.single_apply]
  simp only [hv, map_sum, map_smul, sum_smul]; rfl
/-- Chirality sign `±1` of a non-degenerate `3 × 3` Weyl velocity matrix (`0` if singular). -/
noncomputable def weylChirality (v : Matrix (Fin 3) (Fin 3) ℝ) : ℤ :=
  if v.det = 0 then 0 else if 0 < v.det then 1 else -1
theorem weylChirality_eq_pos_or_neg {v : Matrix (Fin 3) (Fin 3) ℝ} (hv : v.det ≠ 0) :
    weylChirality v = 1 ∨ weylChirality v = -1 := by
  simp only [weylChirality, hv, ↓reduceIte]; split_ifs <;> simp
theorem weylChirality_ne_zero {v : Matrix (Fin 3) (Fin 3) ℝ} (hv : v.det ≠ 0) :
    weylChirality v ≠ 0 := by rcases weylChirality_eq_pos_or_neg hv with h | h <;> simp [h]
theorem weylChirality_def (v : Matrix (Fin 3) (Fin 3) ℝ) :
    weylChirality v = if v.det = 0 then 0 else if 0 < v.det then 1 else -1 := rfl
theorem weylChirality_of_det_pos {v : Matrix (Fin 3) (Fin 3) ℝ} (hv : 0 < v.det) :
    weylChirality v = 1 := by simp [weylChirality, hv.ne', hv]
theorem weylChirality_of_det_neg {v : Matrix (Fin 3) (Fin 3) ℝ} (hv : v.det < 0) :
    weylChirality v = -1 := by simp [weylChirality, hv.ne, hv.not_gt]
theorem weylChirality_of_det_zero {v : Matrix (Fin 3) (Fin 3) ℝ} (hv : v.det = 0) :
    weylChirality v = 0 := by simp [weylChirality, hv]
/-- Traceless part `A - (tr(A)/2) • 1` of a `2 × 2` complex matrix. -/
noncomputable def tracelessPart (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A - (A.trace / 2) • 1
@[simp] theorem trace_tracelessPart (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (tracelessPart A).trace = 0 := by simp [tracelessPart, trace_sub, trace_smul]
theorem isHermitian_tracelessPart {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (tracelessPart A).IsHermitian := by
  have htr : star (A.trace / 2) = A.trace / 2 := by
    simp only [star_div₀, star_ofNat]; rw [← trace_conjTranspose, hA.eq]
  exact hA.sub (by simp only [IsHermitian, conjTranspose_smul, conjTranspose_one, htr])
/-- Real `3 × 3` Weyl velocity matrix extracted from the traceless part of `L`. -/
noncomputable def weylVelocity (L : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a j => TauCeti.pauliCoord (tracelessPart (L (Pi.single j 1))) a
theorem weylVelocity_mulVec (L : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (q : Fin 3 → ℝ) :
    weylVelocity L *ᵥ q = TauCeti.pauliCoord (tracelessPart (L q)) := by
  have hlin : tracelessPart (L q) = ∑ j : Fin 3, q j • tracelessPart (L (Pi.single j 1)) := by
    conv_lhs => rw [show q = ∑ j : Fin 3, q j • Pi.single j (1 : ℝ) by
      ext i; simp [Pi.single_apply], map_sum]
    simp only [tracelessPart, map_smul, trace_sum, trace_smul, sum_div, sum_smul,
      ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ext a b; simp [Complex.real_smul, mul_div_assoc]; ring
  rw [hlin, map_sum]; simp only [map_smul]; ext a; simp [weylVelocity, mulVec, dotProduct, mul_comm]
/-- **Opposite-momentum chirality preservation (linearization form)**: any `Θ` with `Θ² = -1`
maps `H_lin(-q)` at `-k₀` to `H_lin(q)` at `k₀`, leaving `v` and `weylChirality v` unchanged. -/
theorem twoBandWeylLinearization_tr_eq {v v' : Matrix (Fin 3) (Fin 3) ℝ}
    {H_lin H_lin' : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ}
    (h1 : IsTwoBandWeylLinearization v H_lin) (h2 : IsTwoBandWeylLinearization v' H_lin')
    {UT : Matrix.unitaryGroup (Fin 2) ℂ}
    (hUT2 : (UT : Matrix (Fin 2) (Fin 2) ℂ) * (UT : Matrix (Fin 2) (Fin 2) ℂ).map star = -1)
    (hsymm : ∀ q, (UT : Matrix (Fin 2) (Fin 2) ℂ) * (H_lin (-q)).map star *
      star (UT : Matrix (Fin 2) (Fin 2) ℂ) = H_lin' q) :
    v' = v ∧ weylChirality v' = weylChirality v := by
  have hv : v' = v := Matrix.ext_iff_mulVec.mpr fun q => TauCeti.pauli_injective <| by
    have hL := hsymm q; rw [h1 (-q), h2 q, mulVec_neg, map_neg, show
      (-TauCeti.pauli (v *ᵥ q)).map star = -(TauCeti.pauli (v *ᵥ q)).map star by ext i j; simp,
      mul_neg, neg_mul, pauli_conj_timeReversal UT hUT2, neg_neg] at hL; exact hL.symm
  exact ⟨hv, by rw [hv]⟩
/-- **Opposite-momentum chirality preservation (Bloch derivative form)**: for a `3D` `2`-band
`Θ`-invariant Bloch Hamiltonian differentiable at `k₀` and `-k₀`, the Weyl velocity matrices and
chiralities at `k₀` and `-k₀` are identical. -/
theorem BlochHamiltonian.weylVelocity_neg_eq_of_tr (H : BlochHamiltonian 3 2)
    {UT : Matrix.unitaryGroup (Fin 2) ℂ} (hTR : HasTimeReversalSymm H UT)
    {k₀ : Fin 3 → ℝ} {L L' : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hL : HasFDerivAt H.toFun L k₀) (hL' : HasFDerivAt H.toFun L' (-k₀)) :
    weylVelocity (L' : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) =
      weylVelocity (L : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ∧
    weylChirality (weylVelocity (L' : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) =
      weylChirality (weylVelocity (L : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) := by
  let U := (UT : Matrix (Fin 2) (Fin 2) ℂ)
  let trConjCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun A => U * A.map star * star U
      map_add' := fun A B => by
        rw [show (A + B).map star = A.map star + B.map star by ext i j; simp, mul_add, add_mul]
      map_smul' := fun r A => by
        ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]; ring
      cont := continuous_pi fun _ => continuous_pi fun _ => by
        simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two]; fun_prop }
  let negCLM := -ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
  have hf1 : HasFDerivAt (fun k => trConjCLM (H.toFun k)) (-L') k₀ := by
    have ho : (fun k : Fin 3 → ℝ => H.toFun (-k) - H.toFun (-k₀) - (-L') (k - k₀))
        =o[ℝ; 𝓝 k₀] (fun k => -(k - k₀)) :=
      (hL'.isLittleOTVS.comp_tendsto continuous_neg.continuousAt.tendsto).congr
        (fun k => by simp; abel) (fun k => by simp; abel)
    simpa only [show (fun k => H.toFun (-k)) = (fun k => trConjCLM (H.toFun k)) from
      funext fun k => (hTR.2 k).symm] using HasFDerivAt.of_isLittleOTVS
        (ho.trans_isBigOTVS (negCLM.isBigOTVS_fun_comp.congr_left fun k => by simp [negCLM]))
  have huniq : trConjCLM.comp L = -L' := (HasFDerivAt.of_isLittleOTVS <|
    (trConjCLM.isBigOTVS_comp.trans_isLittleOTVS hL.isLittleOTVS).congr_left
      fun k => by simp [map_sub]).unique hf1
  have hv : weylVelocity (L' : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) =
      weylVelocity (L : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) := by
    refine Matrix.ext_iff_mulVec.mpr fun q => ?_; rw [weylVelocity_mulVec, weylVelocity_mulVec]
    have hLq : L' q = -(U * (L q).map star * star U) :=
      (neg_eq_iff_eq_neg.mpr (DFunLike.congr_fun huniq q)).symm
    let c := TauCeti.pauliCoord (tracelessPart (L q))
    have hLq_herm := hasFDerivAt_hermitian_apply hL q
    have htp : tracelessPart (L q) = TauCeti.pauli c :=
      (TauCeti.pauli_pauliCoord (isHermitian_tracelessPart hLq_herm) (trace_tracelessPart _)).symm
    have htr0 : (starRingEnd ℂ) (L q).trace = (L q).trace := by
      simpa [trace_conjTranspose, Complex.star_def] using congrArg Matrix.trace hLq_herm.eq
    have hmap_split : (L q).map star = ((L q).trace / 2) • 1 + (TauCeti.pauli c).map star := by
      conv_lhs => rw [show L q = ((L q).trace / 2) • 1 + TauCeti.pauli c by
        rw [← htp, tracelessPart, add_sub_cancel]]
      ext i j; by_cases hij : i = j <;> simp [hij, map_ofNat, htr0]
    have hLq' : L' q = TauCeti.pauli c - ((L q).trace / 2) • 1 := by
      rw [hLq, hmap_split, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
        mem_unitaryGroup_iff.mp UT.2, pauli_conj_timeReversal UT hTR.1, neg_add, neg_neg,
        add_comm, ← sub_eq_add_neg]
    have htr' : (L' q).trace = -(L q).trace := by simp [hLq', TauCeti.trace_pauli]
    have htp' : tracelessPart (L' q) = TauCeti.pauli c := by
      rw [tracelessPart, htr', hLq', neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
    exact (congrArg TauCeti.pauliCoord htp').trans (TauCeti.pauliCoord_pauli c)
  exact ⟨hv, by rw [hv]⟩
/-- Canonical representative of `-k` modulo `2π` in `[0, 2π)^d`. -/
noncomputable def negModTwoPi {d : ℕ} (k : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if k i = 0 then 0 else 2 * Real.pi - k i
theorem negModTwoPi_mem_Ico {d : ℕ} {k : Fin d → ℝ} (hk : ∀ i, k i ∈ Set.Ico 0 (2 * Real.pi))
    (i : Fin d) : negModTwoPi k i ∈ Set.Ico 0 (2 * Real.pi) := by
  by_cases hi : k i = 0
  · simp [negModTwoPi, hi, mul_pos two_pos Real.pi_pos]
  · have := lt_of_le_of_ne (hk i).1 (Ne.symm hi)
    simp only [negModTwoPi, hi, ↓reduceIte]; exact ⟨by linarith [(hk i).2], by linarith⟩
theorem negModTwoPi_negModTwoPi {d : ℕ} {k : Fin d → ℝ}
    (hk : ∀ i, k i ∈ Set.Ico 0 (2 * Real.pi)) : negModTwoPi (negModTwoPi k) = k := by
  ext i; by_cases hi : k i = 0 <;> simp [negModTwoPi, hi, sub_ne_zero.mpr (hk i).2.ne']
theorem negModTwoPi_eq_self_iff_isTRIM {d : ℕ} {k : Fin d → ℝ}
    (hk : ∀ i, k i ∈ Set.Ico 0 (2 * Real.pi)) : negModTwoPi k = k ↔ IsTRIM d k := by
  refine ⟨fun heq i => ?_, fun htrim => funext fun i => ?_⟩
  · refine (em (k i = 0)).elim (fun h0 => ⟨0, by simp [h0]⟩) fun h0 => ⟨1, ?_⟩
    have hi := congrFun heq i; simp only [negModTwoPi, h0, ↓reduceIte] at hi; simp; linarith
  · obtain ⟨m, hm⟩ := htrim i
    have hm0 : 0 ≤ m := by exact_mod_cast nonneg_of_mul_nonneg_left (hm ▸ (hk i).1) Real.pi_pos
    have hm2 : m < 2 := by exact_mod_cast
      (lt_of_mul_lt_mul_right (by simpa [hm] using (hk i).2) Real.pi_pos.le : (m : ℝ) < (2 : ℤ))
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
      [simp [negModTwoPi, hm]; (simp [negModTwoPi, hm, Real.pi_ne_zero]; ring)]
theorem BlochHamiltonian.weylChirality_negModTwoPi_eq_of_tr (H : BlochHamiltonian 3 2)
    {UT : Matrix.unitaryGroup (Fin 2) ℂ} (hTR : HasTimeReversalSymm H UT)
    {k₀ : Fin 3 → ℝ} {L L' : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hL : HasFDerivAt H.toFun L k₀) (hL' : HasFDerivAt H.toFun L' (negModTwoPi k₀)) :
    weylChirality (weylVelocity (L' : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) =
      weylChirality (weylVelocity (L : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) := by
  let m : Fin 3 → ℤ := fun i => if k₀ i = 0 then 0 else 1
  let mVec : Fin 3 → ℝ := fun i => (m i : ℝ) * (2 * Real.pi)
  rw [show negModTwoPi k₀ = -k₀ + mVec by ext i; by_cases hi : k₀ i = 0 <;>
    [simp [negModTwoPi, m, mVec, hi]; (simp [negModTwoPi, m, mVec, hi]; ring)]] at hL'
  have hL'' : HasFDerivAt H.toFun L' (-k₀) := HasFDerivAt.of_isLittleOTVS <|
    (hL'.isLittleOTVS.comp_tendsto
      (continuous_id.add continuous_const).continuousAt.tendsto).congr
      (fun x => by simp [BlochHamiltonian.toFun_eq_coe, mVec, H.periodic_zsmul x m,
        H.periodic_zsmul (-k₀) m]) (fun x => by simp [mVec])
  exact (H.weylVelocity_neg_eq_of_tr hTR hL hL'').2
private theorem even_card_of_involutive {α : Type*} : ∀ n : ℕ, ∀ s : Finset α, s.card = n →
    ∀ f : α → α, (∀ a ∈ s, f a ∈ s ∧ f a ≠ a ∧ f (f a) = a) → Even s.card := by
  classical
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro s hsn f hf; rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · obtain ⟨hfa, hne, hff⟩ := hf a ha; let s' := (s.erase a).erase (f a)
    have hcard : s.card = s'.card + 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne, hfa⟩), card_erase_of_mem ha]
      have : 1 < s.card := one_lt_card.mpr ⟨a, ha, f a, hfa, hne.symm⟩; omega
    have hf' : ∀ x ∈ s', f x ∈ s' ∧ f x ≠ x ∧ f (f x) = x := fun x hx => by
      simp only [s', mem_erase] at hx ⊢; obtain ⟨hfxS, hfxne, hffx⟩ := hf x hx.2.2
      exact ⟨⟨fun h => hx.2.1 (by rw [← hffx, h, hff]),
        fun h => hx.1 (by rw [← hffx, h]), hfxS⟩, hfxne, hffx⟩
    obtain ⟨r, hr⟩ := ih s'.card (by omega) s' rfl f hf'; exact ⟨r + 1, by omega⟩
/-- **Non-TRIM `4`-Weyl no-go**: a finite set of non-TRIM Weyl nodes in `[0, 2π)³` closed under
`k ↦ -k mod 2π` with TR-preserved chirality `±1` and zero total chirality has cardinality
divisible by `4` (never `2`, and `≥ 4` if nonempty). -/
theorem four_dvd_card_non_trim_weyl_nodes {nodes : Finset (Fin 3 → ℝ)} {χ : (Fin 3 → ℝ) → ℤ}
    (hIco : ∀ k ∈ nodes, ∀ i, k i ∈ Set.Ico 0 (2 * Real.pi))
    (hnonTRIM : ∀ k ∈ nodes, ¬ IsTRIM 3 k) (hclosed : ∀ k ∈ nodes, negModTwoPi k ∈ nodes)
    (hnonzero : ∀ k ∈ nodes, χ k = 1 ∨ χ k = -1) (hTRχ : ∀ k ∈ nodes, χ (negModTwoPi k) = χ k)
    (hsum : ∑ k ∈ nodes, χ k = 0) : 4 ∣ nodes.card := by
  classical
  let pos := nodes.filter (fun k => χ k = 1); let neg := nodes.filter (fun k => χ k = -1)
  have hdisj : Disjoint pos neg := disjoint_filter.mpr fun k _ h1 h2 => by omega
  have hunion : pos ∪ neg = nodes := ext fun k => by
    simp only [mem_union, mem_filter, pos, neg]
    exact ⟨fun h => h.elim And.left And.left, fun hk => (hnonzero k hk).imp (⟨hk, ·⟩) (⟨hk, ·⟩)⟩
  have hsum_eq : ∑ k ∈ nodes, χ k = (pos.card : ℤ) - (neg.card : ℤ) := by
    rw [← hunion, sum_union hdisj, sum_congr rfl fun k hk => (mem_filter.mp hk).2, sum_const,
      sum_congr rfl fun k hk => (mem_filter.mp hk).2, sum_const]; simp; ring
  have heven_pos : 2 ∣ pos.card := even_iff_two_dvd.mp <|
    even_card_of_involutive pos.card pos rfl negModTwoPi fun k hk => by
      obtain ⟨hkN, hk1⟩ := mem_filter.mp hk
      exact ⟨mem_filter.mpr ⟨hclosed k hkN, by rw [hTRχ k hkN, hk1]⟩,
        fun heq => hnonTRIM k hkN ((negModTwoPi_eq_self_iff_isTRIM (hIco k hkN)).mp heq),
        negModTwoPi_negModTwoPi (hIco k hkN)⟩
  obtain ⟨r, hr⟩ := heven_pos
  exact ⟨r, by rw [← hunion, card_union_of_disjoint hdisj]; omega⟩
theorem card_non_trim_weyl_nodes_ne_two {nodes : Finset (Fin 3 → ℝ)} {χ : (Fin 3 → ℝ) → ℤ}
    (hIco : ∀ k ∈ nodes, ∀ i, k i ∈ Set.Ico 0 (2 * Real.pi))
    (hnonTRIM : ∀ k ∈ nodes, ¬ IsTRIM 3 k) (hclosed : ∀ k ∈ nodes, negModTwoPi k ∈ nodes)
    (hnonzero : ∀ k ∈ nodes, χ k = 1 ∨ χ k = -1) (hTRχ : ∀ k ∈ nodes, χ (negModTwoPi k) = χ k)
    (hsum : ∑ k ∈ nodes, χ k = 0) : nodes.card ≠ 2 := by
  have := four_dvd_card_non_trim_weyl_nodes hIco hnonTRIM hclosed hnonzero hTRχ hsum; omega
/-- **Non-TRIM Weyl no-go for Bloch Hamiltonians (`thm:noweyl`)**: any nonempty finite
chirality-neutral collection of non-degenerate non-TRIM Weyl nodes in `[0, 2π)³` of a `2`-band
`Θ`-invariant Bloch Hamiltonian has cardinality divisible by `4` (hence `≥ 4` and `≠ 2`). -/
theorem BlochHamiltonian.four_dvd_card_non_trim_weyl_nodes_of_fderiv
    (H : BlochHamiltonian 3 2) {UT : Matrix.unitaryGroup (Fin 2) ℂ}
    (hTR : HasTimeReversalSymm H UT) {nodes : Finset (Fin 3 → ℝ)}
    (L : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hIco : ∀ k ∈ nodes, ∀ i, k i ∈ Set.Ico 0 (2 * Real.pi))
    (hnonTRIM : ∀ k ∈ nodes, ¬ IsTRIM 3 k) (hclosed : ∀ k ∈ nodes, negModTwoPi k ∈ nodes)
    (hderiv : ∀ k ∈ nodes, HasFDerivAt H.toFun (L k) k)
    (hnondeg : ∀ k ∈ nodes,
      (weylVelocity (L k : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0)
    (hsum : ∑ k ∈ nodes,
      weylChirality (weylVelocity (L k : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) = 0) :
    4 ∣ nodes.card ∧ (nodes.Nonempty → 4 ≤ nodes.card) ∧ nodes.card ≠ 2 := by
  have hdvd := four_dvd_card_non_trim_weyl_nodes hIco hnonTRIM hclosed
    (fun k hk => weylChirality_eq_pos_or_neg (hnondeg k hk))
    (fun k hk => H.weylChirality_negModTwoPi_eq_of_tr hTR (hderiv k hk) (hderiv _ (hclosed k hk)))
    hsum
  exact ⟨hdvd, fun ⟨k, hk⟩ => Nat.le_of_dvd (card_pos.mpr ⟨k, hk⟩) hdvd, by omega⟩
end Papers.arxiv_2508_19329
