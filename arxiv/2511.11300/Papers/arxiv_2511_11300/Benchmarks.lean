module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abrar Ahmed Naqash, Fardeen Ahmad Sofi,
   Mohammad Haris Khan, Sundus Abdi, "Solving a Nonlinear Eigenvalue Equation in Quantum
   Information Theory: A Hybrid Approach to Entanglement Quantification", arXiv:2511.11300 (v1),
   https://arxiv.org/abs/2511.11300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11300.Defs

/-!
# Analytical Benchmarks for Multipartite GHZ and Three-Qubit W Entanglement

This module formalizes the exact analytical geometric measure of entanglement (GME), closest
separable product states, nonlinear eigenvalue stationarity, and self-consistent fixed-point
stability for the canonical $N$-qubit Greenberger--Horne--Zeilinger ($\mathrm{GHZ}_N$) and
three-qubit $W_3$ benchmark states, under standard Lean axioms:

* Single-qubit Hilbert space `SingleQubit := EuclideanSpace ℂ (Fin 2)`, computational basis kets
  $\lvert 0 \rangle$ (`qubitKet0`) and $\lvert 1 \rangle$ (`qubitKet1`), orthonormality, and the
  two-level Parseval norm identity.
* $N$-qubit GHZ state $\lvert \mathrm{GHZ}_N \rangle = \frac{1}{\sqrt{2}}(\lvert 0 \rangle^{\otimes
  N} + \lvert 1 \rangle^{\otimes N})$ (`ghzState`, `ghz3State`): unit normalization for $N \ge 1$,
  sharp global overlap bound $\Lambda_{\max}(\mathrm{GHZ}_N) = 1 / \sqrt{2}$ and
  $E_G(\mathrm{GHZ}_N) = 1 / 2$ for all $N \ge 2$, and proof that both computational-basis product
  states $\lvert 0 \rangle^{\otimes N}$ and $\lvert 1 \rangle^{\otimes N}$ are closest product
  states, stationary nonlinear eigenvectors, and exact fixed points of `fixedPointMap`.
* Three-qubit $W$ state $\lvert W_3 \rangle = \frac{1}{\sqrt{3}}(\lvert 100 \rangle +
  \lvert 010 \rangle + \lvert 001 \rangle)$ (`w3State`) and symmetric non-computational-basis
  maximizer $\big(\sqrt{2/3}\lvert 0 \rangle + \sqrt{1/3}\lvert 1 \rangle\big)^{\otimes 3}$
  (`w3OptFactor`, `w3OptTuple`): unit normalization, elementary global optimization proof of
  $\Lambda_{\max}(W_3) = 2 / 3$, $\Lambda_{\max}^2(W_3) = 4 / 9$, and $E_G(W_3) = 5 / 9$,
  nonlinear stationarity and fixed-point invariance of `w3OptTuple`, and the strict entanglement
  ordering $E_G(\mathrm{GHZ}_3) = 1 / 2 < 5 / 9 = E_G(W_3)$.

## Main declarations

* `Papers.arxiv_2511_11300.SingleQubit`, `Papers.arxiv_2511_11300.qubitKet0`,
  `Papers.arxiv_2511_11300.qubitKet1`
* `Papers.arxiv_2511_11300.ghzState`, `Papers.arxiv_2511_11300.ghz3State`
* `Papers.arxiv_2511_11300.maxProductOverlap_ghzState`,
  `Papers.arxiv_2511_11300.geometricEntanglement_ghzState`
* `Papers.arxiv_2511_11300.w3State`, `Papers.arxiv_2511_11300.w3OptFactor`,
  `Papers.arxiv_2511_11300.w3OptTuple`
* `Papers.arxiv_2511_11300.maxProductOverlap_w3State`,
  `Papers.arxiv_2511_11300.geometricEntanglement_w3State`
* `Papers.arxiv_2511_11300.geometricEntanglement_ghz3State_lt_w3State`,
  `Papers.arxiv_2511_11300.sq_maxProductOverlap_w3State_lt_ghz3State`

## Source correspondence

* `arXiv:2511.11300v1` (`main.tex`), Subsections 3.5--3.6
  (lines 445--546): $N$-qubit GHZ state Eq. 24 (lines 447--452), three-qubit $W_3$ state and
  optimal product state Eqs. 25--26 (lines 453--465), comparison $E_G(W_3) = 5/9 > 1/2 =
  E_G(\mathrm{GHZ}_3)$ (lines 462--464), and benchmark summary Table 1 (lines 534--546).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_11300

open QuantumInformation InnerProductSpace
open scoped InnerProductSpace TensorProduct PiTensorProduct

/-! ### Single-qubit Hilbert space and computational basis -/

section SingleQubitBasis

/-- Canonical two-dimensional complex Hilbert space `ℂ²` of a single qubit. -/
abbrev SingleQubit : Type := EuclideanSpace ℂ (Fin 2)

/-- Computational basis state `|0⟩` in `SingleQubit`. -/
def qubitKet0 : SingleQubit := EuclideanSpace.single 0 1

theorem qubitKet0_def : qubitKet0 = EuclideanSpace.single 0 1 := by rfl

/-- Computational basis state `|1⟩` in `SingleQubit`. -/
def qubitKet1 : SingleQubit := EuclideanSpace.single 1 1

theorem qubitKet1_def : qubitKet1 = EuclideanSpace.single 1 1 := by rfl

@[simp]
theorem norm_qubitKet0 : ‖qubitKet0‖ = 1 := by
  rw [qubitKet0_def]; simp

@[simp]
theorem norm_qubitKet1 : ‖qubitKet1‖ = 1 := by
  rw [qubitKet1_def]; simp

/-- Self-inner product `⟪|0⟩, |0⟩⟫ = 1`. -/
theorem inner_qubitKet0_self : ⟪qubitKet0, qubitKet0⟫_ℂ = 1 := by
  simp

/-- Self-inner product `⟪|1⟩, |1⟩⟫ = 1`. -/
theorem inner_qubitKet1_self : ⟪qubitKet1, qubitKet1⟫_ℂ = 1 := by
  simp

@[simp]
theorem inner_qubitKet0_qubitKet1 : ⟪qubitKet0, qubitKet1⟫_ℂ = 0 := by
  rw [qubitKet0_def, qubitKet1_def, EuclideanSpace.inner_single_left]; simp

@[simp]
theorem inner_qubitKet1_qubitKet0 : ⟪qubitKet1, qubitKet0⟫_ℂ = 0 := by
  rw [qubitKet1_def, qubitKet0_def, EuclideanSpace.inner_single_left]; simp

/-- `qubitKet0` is a normalized single-qubit state (`‖qubitKet0‖ = 1`). -/
theorem qubitKet0_isNormalizedState : IsNormalizedState qubitKet0 :=
  (isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ) qubitKet0).mpr inner_qubitKet0_self

/-- `qubitKet1` is a normalized single-qubit state (`‖qubitKet1‖ = 1`). -/
theorem qubitKet1_isNormalizedState : IsNormalizedState qubitKet1 :=
  (isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ) qubitKet1).mpr inner_qubitKet1_self

/-- Parseval norm decomposition of any single-qubit vector `v` in the `{|0⟩, |1⟩}` basis. -/
theorem norm_inner_qubitKet0_sq_add_qubitKet1_sq (v : SingleQubit) :
    ‖⟪v, qubitKet0⟫_ℂ‖ ^ 2 + ‖⟪v, qubitKet1⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 := by
  simp [qubitKet0_def, qubitKet1_def, EuclideanSpace.inner_single_right,
    EuclideanSpace.norm_sq_eq v, Fin.sum_univ_two]

private theorem ext_singleQubit_of_inner {u w : SingleQubit}
    (h0 : ⟪qubitKet0, u⟫_ℂ = ⟪qubitKet0, w⟫_ℂ)
    (h1 : ⟪qubitKet1, u⟫_ℂ = ⟪qubitKet1, w⟫_ℂ) : u = w := by
  have hc0 : ∀ v : SingleQubit, ⟪qubitKet0, v⟫_ℂ = v 0 := fun v ↦ by
    rw [qubitKet0_def, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hc1 : ∀ v : SingleQubit, ⟪qubitKet1, v⟫_ℂ = v 1 := fun v ↦ by
    rw [qubitKet1_def, EuclideanSpace.inner_single_left, map_one, one_mul]
  ext i
  rcases i with ⟨_ | _ | n, hn⟩
  · exact (hc0 u).symm.trans (h0.trans (hc0 w))
  · exact (hc1 u).symm.trans (h1.trans (hc1 w))
  · omega

private theorem isNormalizedState_of_unitFactor {ι : Type*} {φ : ι → SingleQubit}
    (hφ : IsUnitFactorTuple φ) (i : ι) : IsNormalizedState (φ i) := by
  rw [isUnitFactorTuple_def] at hφ
  exact hφ i

private theorem fixedPointMap_eq_self_of_stationary_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : ⨂[ℂ] _ : ι, SingleQubit} {φ : ι → SingleQubit}
    (hstat : IsStationaryProductState ψ φ) (hpos : 0 < sqProductOverlap ψ φ) :
    fixedPointMap ψ φ = φ := by
  obtain ⟨hunit, heig⟩ := (isStationaryProductState_iff ψ φ).mp hstat
  ext i : 1
  have hnorm_φ : ‖φ i‖ = 1 := (isNormalizedState_of_unitFactor hunit i).norm_eq_one
  have hne : reducedOp ψ i φ (φ i) ≠ 0 := by
    rw [heig i]
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))
      (isNormalizedState_of_unitFactor hunit i).ne_zero
  rw [fixedPointMap_apply_of_ne_zero hne, heig i, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt hpos), hnorm_φ, mul_one, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)), one_smul]

end SingleQubitBasis

/-! ### Multipartite GHZ state and three-qubit GHZ benchmark -/

section GHZBenchmark

/-- `N`-qubit Greenberger--Horne--Zeilinger state
`|GHZ_N⟩ = (1 / √2) (|0⟩^{⊗ N} + |1⟩^{⊗ N})`. -/
def ghzState (N : ℕ) : ⨂[ℂ] _ : Fin N, SingleQubit :=
  ((Real.sqrt 2)⁻¹ : ℂ) • ((⨂ₜ[ℂ] _ : Fin N, qubitKet0) + (⨂ₜ[ℂ] _ : Fin N, qubitKet1))

theorem ghzState_def (N : ℕ) :
    ghzState N =
      ((Real.sqrt 2)⁻¹ : ℂ) • ((⨂ₜ[ℂ] _ : Fin N, qubitKet0) + (⨂ₜ[ℂ] _ : Fin N, qubitKet1)) := by
  rfl

/-- Three-qubit Greenberger--Horne--Zeilinger state `|GHZ_3⟩`. -/
abbrev ghz3State : ⨂[ℂ] _ : Fin 3, SingleQubit :=
  ghzState 3

theorem ghz3State_def : ghz3State = ghzState 3 := by rfl

private theorem ket0Tuple_isUnitFactorTuple (N : ℕ) :
    IsUnitFactorTuple (fun _ : Fin N ↦ qubitKet0) := by
  rw [isUnitFactorTuple_def]
  exact fun _ ↦ qubitKet0_isNormalizedState

private theorem ket1Tuple_isUnitFactorTuple (N : ℕ) :
    IsUnitFactorTuple (fun _ : Fin N ↦ qubitKet1) := by
  rw [isUnitFactorTuple_def]
  exact fun _ ↦ qubitKet1_isNormalizedState

private theorem inner_tprod_ket0_ket1_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    ⟪(⨂ₜ[ℂ] _ : Fin N, qubitKet0), (⨂ₜ[ℂ] _ : Fin N, qubitKet1)⟫_ℂ = 0 := by
  rw [PiTensorProduct.inner_tprod]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hN⟩) inner_qubitKet0_qubitKet1

/-- `ghzState N` is normalized (`‖ghzState N‖ = 1`) for every `N ≥ 1`. -/
theorem ghzState_isNormalizedState {N : ℕ} (hN : 1 ≤ N) :
    IsNormalizedState (ghzState N) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), ghzState_def, inner_smul_left,
    inner_smul_right, map_inv₀, Complex.conj_ofReal, inner_add_left, inner_add_right,
    inner_add_right]
  have h00 : ⟪(⨂ₜ[ℂ] _ : Fin N, qubitKet0), (⨂ₜ[ℂ] _ : Fin N, qubitKet0)⟫_ℂ = 1 := by
    rw [PiTensorProduct.inner_tprod]
    exact Finset.prod_eq_one fun _ _ ↦ inner_qubitKet0_self
  have h11 : ⟪(⨂ₜ[ℂ] _ : Fin N, qubitKet1), (⨂ₜ[ℂ] _ : Fin N, qubitKet1)⟫_ℂ = 1 := by
    rw [PiTensorProduct.inner_tprod]
    exact Finset.prod_eq_one fun _ _ ↦ inner_qubitKet1_self
  have h01 := inner_tprod_ket0_ket1_eq_zero hN
  have h10 : ⟪(⨂ₜ[ℂ] _ : Fin N, qubitKet1), (⨂ₜ[ℂ] _ : Fin N, qubitKet0)⟫_ℂ = 0 := by
    rw [← inner_conj_symm (⨂ₜ[ℂ] _ : Fin N, qubitKet1), h01, map_zero]
  rw [h00, h01, h10, h11]
  have hsq : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * 2) = 1 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    linarith
  exact_mod_cast hsq

/-- Overlap of `ghzState N` with `|0⟩^{⊗ N}` equals `(Real.sqrt 2)⁻¹` for `N ≥ 1`. -/
theorem productOverlap_ghzState_ket0 {N : ℕ} (hN : 1 ≤ N) :
    productOverlap (ghzState N) (fun _ ↦ qubitKet0) = (Real.sqrt 2)⁻¹ := by
  rw [productOverlap_apply, ghzState_def, inner_smul_right, inner_add_right,
    inner_tprod_ket0_ket1_eq_zero hN, add_zero, PiTensorProduct.inner_tprod]
  have h00 : (∏ _ : Fin N, ⟪qubitKet0, qubitKet0⟫_ℂ) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ inner_qubitKet0_self
  rw [h00, mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Squared overlap of `ghzState N` with `|0⟩^{⊗ N}` equals `1 / 2` for `N ≥ 1`. -/
theorem sqProductOverlap_ghzState_ket0 {N : ℕ} (hN : 1 ≤ N) :
    sqProductOverlap (ghzState N) (fun _ ↦ qubitKet0) = 1 / 2 := by
  rw [sqProductOverlap_eq_sq_productOverlap, productOverlap_ghzState_ket0 hN, inv_pow,
    Real.sq_sqrt (by positivity), one_div]

/-- Overlap of `ghzState N` with `|1⟩^{⊗ N}` equals `(Real.sqrt 2)⁻¹` for `N ≥ 1`. -/
theorem productOverlap_ghzState_ket1 {N : ℕ} (hN : 1 ≤ N) :
    productOverlap (ghzState N) (fun _ ↦ qubitKet1) = (Real.sqrt 2)⁻¹ := by
  rw [productOverlap_apply, ghzState_def, inner_smul_right, inner_add_right]
  have h10 : ⟪(⨂ₜ[ℂ] _ : Fin N, qubitKet1), (⨂ₜ[ℂ] _ : Fin N, qubitKet0)⟫_ℂ = 0 := by
    rw [PiTensorProduct.inner_tprod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hN⟩) inner_qubitKet1_qubitKet0
  have h11 : ⟪(⨂ₜ[ℂ] _ : Fin N, qubitKet1), (⨂ₜ[ℂ] _ : Fin N, qubitKet1)⟫_ℂ = 1 := by
    rw [PiTensorProduct.inner_tprod]
    exact Finset.prod_eq_one fun _ _ ↦ inner_qubitKet1_self
  rw [h10, h11, zero_add, mul_one, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- Squared overlap of `ghzState N` with `|1⟩^{⊗ N}` equals `1 / 2` for `N ≥ 1`. -/
theorem sqProductOverlap_ghzState_ket1 {N : ℕ} (hN : 1 ≤ N) :
    sqProductOverlap (ghzState N) (fun _ ↦ qubitKet1) = 1 / 2 := by
  rw [sqProductOverlap_eq_sq_productOverlap, productOverlap_ghzState_ket1 hN, inv_pow,
    Real.sq_sqrt (by positivity), one_div]

private theorem prod_le_one_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ j ∈ s, 0 ≤ f j) (h1 : ∀ j ∈ s, f j ≤ 1) : (∏ j ∈ s, f j) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hkt ih =>
    rw [Finset.prod_insert hkt]
    have ht0 := Finset.prod_nonneg fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj)
    have ht1 := ih (fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ h1 j (Finset.mem_insert_of_mem hj))
    nlinarith [h0 k (Finset.mem_insert_self k t), h1 k (Finset.mem_insert_self k t)]

/-- Global upper bound `productOverlap (ghzState N) φ ≤ (Real.sqrt 2)⁻¹` over all unit-norm
product tuples `φ` when `N ≥ 2`. -/
theorem productOverlap_ghzState_le {N : ℕ} (hN : 2 ≤ N) {φ : Fin N → SingleQubit}
    (hφ : IsUnitFactorTuple φ) :
    productOverlap (ghzState N) φ ≤ (Real.sqrt 2)⁻¹ := by
  rw [productOverlap_apply, ghzState_def, inner_smul_right, inner_add_right,
    PiTensorProduct.inner_tprod, PiTensorProduct.inner_tprod, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  let a : Fin N → ℝ := fun i ↦ ‖⟪φ i, qubitKet0⟫_ℂ‖
  let b : Fin N → ℝ := fun i ↦ ‖⟪φ i, qubitKet1⟫_ℂ‖
  have hab_sq : ∀ i : Fin N, a i ^ 2 + b i ^ 2 = 1 := fun i ↦ by
    dsimp only [a, b]
    rw [norm_inner_qubitKet0_sq_add_qubitKet1_sq (φ i),
      (isNormalizedState_of_unitFactor hφ i).norm_sq_eq_one]
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hi₁₀ : i₁ ∈ (Finset.univ : Finset (Fin N)).erase i₀ :=
    Finset.mem_erase.mpr ⟨fun h ↦ by have hv : (1 : ℕ) = 0 := congrArg Fin.val h; omega,
      Finset.mem_univ _⟩
  have hprod_a : (∏ i : Fin N, a i) ≤ a i₀ * a i₁ := by
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) a hi₁₀, ← mul_assoc]
    have hrest := prod_le_one_real ((Finset.univ.erase i₀).erase i₁) (f := a)
      (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ by nlinarith [hab_sq j, sq_nonneg (b j)])
    nlinarith [mul_nonneg (norm_nonneg (⟪φ i₀, qubitKet0⟫_ℂ)) (norm_nonneg (⟪φ i₁, qubitKet0⟫_ℂ))]
  have hprod_b : (∏ i : Fin N, b i) ≤ b i₀ * b i₁ := by
    rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) b hi₁₀, ← mul_assoc]
    have hrest := prod_le_one_real ((Finset.univ.erase i₀).erase i₁) (f := b)
      (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ by nlinarith [hab_sq j, sq_nonneg (a j)])
    nlinarith [mul_nonneg (norm_nonneg (⟪φ i₀, qubitKet1⟫_ℂ)) (norm_nonneg (⟪φ i₁, qubitKet1⟫_ℂ))]
  have hcs : a i₀ * a i₁ + b i₀ * b i₁ ≤ 1 := by
    have hnn : 0 ≤ a i₀ * a i₁ + b i₀ * b i₁ :=
      add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [hab_sq i₀, hab_sq i₁, sq_nonneg (a i₀ * b i₁ - b i₀ * a i₁)]
  have htri : ‖(∏ i : Fin N, ⟪φ i, qubitKet0⟫_ℂ) + ∏ i : Fin N, ⟪φ i, qubitKet1⟫_ℂ‖ ≤ 1 :=
    (norm_add_le _ _).trans <| by
      rw [norm_prod, norm_prod]
      exact (add_le_add hprod_a hprod_b).trans hcs
  exact mul_le_of_le_one_right (by positivity) htri

/-- Global upper bound `sqProductOverlap (ghzState N) φ ≤ 1 / 2` over all unit-norm product tuples
`φ` when `N ≥ 2`. -/
theorem sqProductOverlap_ghzState_le {N : ℕ} (hN : 2 ≤ N) {φ : Fin N → SingleQubit}
    (hφ : IsUnitFactorTuple φ) :
    sqProductOverlap (ghzState N) φ ≤ 1 / 2 := by
  rw [sqProductOverlap_eq_sq_productOverlap]
  have hle := productOverlap_ghzState_le hN hφ
  have hnn := productOverlap_nonneg (ghzState N) φ
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
  nlinarith

/-- Exact maximum product overlap `maxProductOverlap (ghzState N) = (Real.sqrt 2)⁻¹` for `N ≥ 2`. -/
theorem maxProductOverlap_ghzState {N : ℕ} (hN : 2 ≤ N) :
    maxProductOverlap (ghzState N) = (Real.sqrt 2)⁻¹ :=
  maxProductOverlap_eq_of_isUnitFactorTuple (ket0Tuple_isUnitFactorTuple N)
    (productOverlap_ghzState_ket0 (by omega)) (fun _ hφ ↦ productOverlap_ghzState_le hN hφ)

/-- Exact squared maximum overlap `maxProductOverlap (ghzState N) ^ 2 = 1 / 2` for `N ≥ 2`. -/
theorem sq_maxProductOverlap_ghzState {N : ℕ} (hN : 2 ≤ N) :
    maxProductOverlap (ghzState N) ^ 2 = 1 / 2 := by
  rw [maxProductOverlap_ghzState hN, inv_pow, Real.sq_sqrt (by positivity), one_div]

/-- Exact geometric measure of entanglement `geometricEntanglement (ghzState N) = 1 / 2` for
`N ≥ 2`. -/
theorem geometricEntanglement_ghzState {N : ℕ} (hN : 2 ≤ N) :
    geometricEntanglement (ghzState N) = 1 / 2 := by
  rw [geometricEntanglement_eq, sq_maxProductOverlap_ghzState hN]
  norm_num

/-- `|0⟩^{⊗ N}` is a closest separable product state to `ghzState N` for `N ≥ 2`. -/
theorem ket0Tuple_isClosestProductState_ghzState {N : ℕ} (hN : 2 ≤ N) :
    IsClosestProductState (ghzState N) (fun _ ↦ qubitKet0) := by
  rw [isClosestProductState_iff, maxProductOverlap_ghzState hN]
  exact ⟨ket0Tuple_isUnitFactorTuple N, productOverlap_ghzState_ket0 (by omega)⟩

/-- `|1⟩^{⊗ N}` is a closest separable product state to `ghzState N` for `N ≥ 2`. -/
theorem ket1Tuple_isClosestProductState_ghzState {N : ℕ} (hN : 2 ≤ N) :
    IsClosestProductState (ghzState N) (fun _ ↦ qubitKet1) := by
  rw [isClosestProductState_iff, maxProductOverlap_ghzState hN]
  exact ⟨ket1Tuple_isUnitFactorTuple N, productOverlap_ghzState_ket1 (by omega)⟩

private theorem exists_ne_fin {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : ∃ j : Fin N, j ≠ i := by
  by_cases hi : i.1 = 0
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
    have hv : (1 : ℕ) = i.1 := congrArg Fin.val h
    omega
  · exact ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h).symm⟩

private theorem partialContraction_ghzState_ket0Tuple {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    partialContraction (ghzState N) i (fun _ ↦ qubitKet0) =
      ((Real.sqrt 2)⁻¹ : ℂ) • qubitKet0 := by
  obtain ⟨j, hji⟩ := exists_ne_fin hN i
  refine ext_singleQubit_of_inner ?_ ?_
  · rw [inner_partialContraction (H := fun _ ↦ SingleQubit), ghzState_def, inner_smul_right,
      inner_add_right, PiTensorProduct.inner_tprod, PiTensorProduct.inner_tprod, inner_smul_right,
      inner_qubitKet0_self, mul_one, Function.update_eq_self]
    have hp0 : (∏ _ : Fin N, ⟪qubitKet0, qubitKet0⟫_ℂ) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ inner_qubitKet0_self
    have hp1 : (∏ _ : Fin N, ⟪qubitKet0, qubitKet1⟫_ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) inner_qubitKet0_qubitKet1
    rw [hp0, hp1, add_zero, mul_one]
  · rw [inner_partialContraction (H := fun _ ↦ SingleQubit), ghzState_def, inner_smul_right,
      inner_add_right, PiTensorProduct.inner_tprod, PiTensorProduct.inner_tprod, inner_smul_right,
      inner_qubitKet1_qubitKet0, mul_zero]
    have hp0 : (∏ k : Fin N, ⟪Function.update (fun _ : Fin N ↦ qubitKet0) i qubitKet1 k,
        qubitKet0⟫_ℂ) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hp1 : (∏ k : Fin N, ⟪Function.update (fun _ : Fin N ↦ qubitKet0) i qubitKet1 k,
        qubitKet1⟫_ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Function.update_of_ne hji])
    rw [hp0, hp1, add_zero, mul_zero]

private theorem partialContraction_ghzState_ket1Tuple {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    partialContraction (ghzState N) i (fun _ ↦ qubitKet1) =
      ((Real.sqrt 2)⁻¹ : ℂ) • qubitKet1 := by
  obtain ⟨j, hji⟩ := exists_ne_fin hN i
  refine ext_singleQubit_of_inner ?_ ?_
  · rw [inner_partialContraction (H := fun _ ↦ SingleQubit), ghzState_def, inner_smul_right,
      inner_add_right, PiTensorProduct.inner_tprod, PiTensorProduct.inner_tprod, inner_smul_right,
      inner_qubitKet0_qubitKet1, mul_zero]
    have hp0 : (∏ k : Fin N, ⟪Function.update (fun _ : Fin N ↦ qubitKet1) i qubitKet0 k,
        qubitKet0⟫_ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Function.update_of_ne hji])
    have hp1 : (∏ k : Fin N, ⟪Function.update (fun _ : Fin N ↦ qubitKet1) i qubitKet0 k,
        qubitKet1⟫_ℂ) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hp0, hp1, add_zero, mul_zero]
  · rw [inner_partialContraction (H := fun _ ↦ SingleQubit), ghzState_def, inner_smul_right,
      inner_add_right, PiTensorProduct.inner_tprod, PiTensorProduct.inner_tprod, inner_smul_right,
      inner_qubitKet1_self, mul_one, Function.update_eq_self]
    have hp0 : (∏ _ : Fin N, ⟪qubitKet1, qubitKet0⟫_ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) inner_qubitKet1_qubitKet0
    have hp1 : (∏ _ : Fin N, ⟪qubitKet1, qubitKet1⟫_ℂ) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ inner_qubitKet1_self
    rw [hp0, hp1, zero_add, mul_one]

/-- `|0⟩^{⊗ N}` is a stationary product state of the coupled nonlinear eigenvalue system for
`ghzState N` (`N ≥ 2`). -/
theorem ket0Tuple_isStationaryProductState_ghzState {N : ℕ} (hN : 2 ≤ N) :
    IsStationaryProductState (ghzState N) (fun _ ↦ qubitKet0) := by
  rw [isStationaryProductState_iff]
  refine ⟨ket0Tuple_isUnitFactorTuple N, fun i ↦ ?_⟩
  rw [reducedOp_apply, partialContraction_ghzState_ket0Tuple hN i,
    sqProductOverlap_ghzState_ket0 (by omega), inner_smul_left, inner_qubitKet0_self, mul_one,
    map_inv₀, Complex.conj_ofReal, smul_smul]
  congr 1
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← sq, inv_pow, Real.sq_sqrt (by positivity), one_div]
  exact_mod_cast hsq

/-- `|1⟩^{⊗ N}` is a stationary product state of the coupled nonlinear eigenvalue system for
`ghzState N` (`N ≥ 2`). -/
theorem ket1Tuple_isStationaryProductState_ghzState {N : ℕ} (hN : 2 ≤ N) :
    IsStationaryProductState (ghzState N) (fun _ ↦ qubitKet1) := by
  rw [isStationaryProductState_iff]
  refine ⟨ket1Tuple_isUnitFactorTuple N, fun i ↦ ?_⟩
  rw [reducedOp_apply, partialContraction_ghzState_ket1Tuple hN i,
    sqProductOverlap_ghzState_ket1 (by omega), inner_smul_left, inner_qubitKet1_self, mul_one,
    map_inv₀, Complex.conj_ofReal, smul_smul]
  congr 1
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← sq, inv_pow, Real.sq_sqrt (by positivity), one_div]
  exact_mod_cast hsq

/-- `|0⟩^{⊗ N}` is a fixed point of `fixedPointMap (ghzState N)` for `N ≥ 2`. -/
theorem fixedPointMap_ghzState_ket0Tuple {N : ℕ} (hN : 2 ≤ N) :
    fixedPointMap (ghzState N) (fun _ ↦ qubitKet0) = fun _ ↦ qubitKet0 :=
  fixedPointMap_eq_self_of_stationary_pos (ket0Tuple_isStationaryProductState_ghzState hN)
    (by rw [sqProductOverlap_ghzState_ket0 (by omega)]; norm_num)

/-- `|1⟩^{⊗ N}` is a fixed point of `fixedPointMap (ghzState N)` for `N ≥ 2`. -/
theorem fixedPointMap_ghzState_ket1Tuple {N : ℕ} (hN : 2 ≤ N) :
    fixedPointMap (ghzState N) (fun _ ↦ qubitKet1) = fun _ ↦ qubitKet1 :=
  fixedPointMap_eq_self_of_stationary_pos (ket1Tuple_isStationaryProductState_ghzState hN)
    (by rw [sqProductOverlap_ghzState_ket1 (by omega)]; norm_num)

/-- Specialization to three qubits: `maxProductOverlap ghz3State ^ 2 = 1 / 2`. -/
theorem sq_maxProductOverlap_ghz3State : maxProductOverlap ghz3State ^ 2 = 1 / 2 :=
  sq_maxProductOverlap_ghzState (by decide)

/-- Specialization to three qubits: `geometricEntanglement ghz3State = 1 / 2`. -/
theorem geometricEntanglement_ghz3State : geometricEntanglement ghz3State = 1 / 2 :=
  geometricEntanglement_ghzState (by decide)

end GHZBenchmark

/-! ### Three-qubit W state and entanglement comparison with GHZ₃ -/

section W3Benchmark

private theorem cons_three_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c :=
  rfl

/-- Three-qubit `W` state `|W_3⟩ = (1 / √3) (|100⟩ + |010⟩ + |001⟩)`. -/
def w3State : ⨂[ℂ] _ : Fin 3, SingleQubit :=
  ((Real.sqrt 3)⁻¹ : ℂ) •
    ((⨂ₜ[ℂ] i : Fin 3, ![qubitKet1, qubitKet0, qubitKet0] i) +
      (⨂ₜ[ℂ] i : Fin 3, ![qubitKet0, qubitKet1, qubitKet0] i) +
      (⨂ₜ[ℂ] i : Fin 3, ![qubitKet0, qubitKet0, qubitKet1] i))

theorem w3State_def :
    w3State =
      ((Real.sqrt 3)⁻¹ : ℂ) •
        ((⨂ₜ[ℂ] i : Fin 3, ![qubitKet1, qubitKet0, qubitKet0] i) +
          (⨂ₜ[ℂ] i : Fin 3, ![qubitKet0, qubitKet1, qubitKet0] i) +
          (⨂ₜ[ℂ] i : Fin 3, ![qubitKet0, qubitKet0, qubitKet1] i)) := by
  rfl

/-- `w3State` is normalized (`‖w3State‖ = 1`). -/
theorem w3State_isNormalizedState : IsNormalizedState w3State := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), w3State_def, inner_smul_left,
    inner_smul_right, map_inv₀, Complex.conj_ofReal]
  simp only [inner_add_left, inner_add_right, PiTensorProduct.inner_tprod, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, cons_three_two, inner_qubitKet0_self,
    inner_qubitKet1_self, inner_qubitKet0_qubitKet1, inner_qubitKet1_qubitKet0, mul_zero,
    mul_one, add_zero, zero_add]
  have hsq : (Real.sqrt 3)⁻¹ * ((Real.sqrt 3)⁻¹ * (1 + 1 + 1)) = 1 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp; linarith
  exact_mod_cast hsq

/-- Optimal single-qubit factor `√(2/3) |0⟩ + √(1/3) |1⟩` maximizing product overlap with
`w3State`. -/
def w3OptFactor : SingleQubit :=
  (Real.sqrt (2 / 3) : ℂ) • qubitKet0 + (Real.sqrt (1 / 3) : ℂ) • qubitKet1

theorem w3OptFactor_def :
    w3OptFactor = (Real.sqrt (2 / 3) : ℂ) • qubitKet0 + (Real.sqrt (1 / 3) : ℂ) • qubitKet1 := by
  rfl

/-- Symmetric three-qubit optimal product tuple `fun _ ↦ w3OptFactor` for `w3State`. -/
def w3OptTuple : Fin 3 → SingleQubit := fun _ ↦ w3OptFactor

theorem w3OptTuple_def : w3OptTuple = fun _ : Fin 3 ↦ w3OptFactor := by rfl

@[simp]
theorem w3OptTuple_apply (i : Fin 3) : w3OptTuple i = w3OptFactor := by rfl

private theorem inner_w3OptFactor_qubitKet0 :
    ⟪w3OptFactor, qubitKet0⟫_ℂ = (Real.sqrt (2 / 3) : ℂ) := by
  rw [w3OptFactor_def, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
    Complex.conj_ofReal, inner_qubitKet0_self, inner_qubitKet1_qubitKet0, mul_one, mul_zero,
    add_zero]

private theorem inner_w3OptFactor_qubitKet1 :
    ⟪w3OptFactor, qubitKet1⟫_ℂ = (Real.sqrt (1 / 3) : ℂ) := by
  rw [w3OptFactor_def, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
    Complex.conj_ofReal, inner_qubitKet0_qubitKet1, inner_qubitKet1_self, mul_zero, mul_one,
    zero_add]

/-- `w3OptFactor` is a normalized single-qubit state. -/
theorem w3OptFactor_isNormalizedState : IsNormalizedState w3OptFactor := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), w3OptFactor_def, inner_add_right,
    inner_smul_right, inner_smul_right, ← w3OptFactor_def, inner_w3OptFactor_qubitKet0,
    inner_w3OptFactor_qubitKet1]
  have h : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) + Real.sqrt (1 / 3) * Real.sqrt (1 / 3) = 1 := by
    rw [← sq, ← sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; norm_num
  exact_mod_cast h

/-- `w3OptTuple` is a unit-norm product factor tuple. -/
theorem w3OptTuple_isUnitFactorTuple : IsUnitFactorTuple w3OptTuple := by
  rw [isUnitFactorTuple_def]; exact fun _ ↦ w3OptFactor_isNormalizedState

private theorem sqrt_one_div_three_mul_inv_sqrt_three :
    Real.sqrt (1 / 3) * (Real.sqrt 3)⁻¹ = 1 / 3 := by
  rw [Real.sqrt_div (by positivity), Real.sqrt_one, one_div, ← sq, inv_pow,
    Real.sq_sqrt (by positivity), ← one_div]

/-- Exact product overlap `productOverlap w3State w3OptTuple = 2 / 3`. -/
theorem productOverlap_w3State_w3OptTuple :
    productOverlap w3State w3OptTuple = 2 / 3 := by
  rw [productOverlap_apply, w3State_def, inner_smul_right, inner_add_right, inner_add_right]
  simp only [PiTensorProduct.inner_tprod, Fin.prod_univ_three, w3OptTuple_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, cons_three_two, inner_w3OptFactor_qubitKet0,
    inner_w3OptFactor_qubitKet1]
  have hval : (Real.sqrt 3)⁻¹ *
      (Real.sqrt (1 / 3) * Real.sqrt (2 / 3) * Real.sqrt (2 / 3) +
        Real.sqrt (2 / 3) * Real.sqrt (1 / 3) * Real.sqrt (2 / 3) +
        Real.sqrt (2 / 3) * Real.sqrt (2 / 3) * Real.sqrt (1 / 3)) = 2 / 3 := by
    have h23 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := by
      rw [← sq, Real.sq_sqrt (by positivity)]
    calc
      _ = 3 * (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) *
            (Real.sqrt (1 / 3) * (Real.sqrt 3)⁻¹) := by ring
      _ = 3 * (2 / 3) * (1 / 3) := by rw [h23, sqrt_one_div_three_mul_inv_sqrt_three]
      _ = 2 / 3 := by norm_num
  have hcast : ((Real.sqrt 3)⁻¹ : ℂ) *
      ((Real.sqrt (1 / 3) : ℂ) * (Real.sqrt (2 / 3) : ℂ) * (Real.sqrt (2 / 3) : ℂ) +
        (Real.sqrt (2 / 3) : ℂ) * (Real.sqrt (1 / 3) : ℂ) * (Real.sqrt (2 / 3) : ℂ) +
        (Real.sqrt (2 / 3) : ℂ) * (Real.sqrt (2 / 3) : ℂ) * (Real.sqrt (1 / 3) : ℂ)) =
      ((2 / 3 : ℝ) : ℂ) := by exact_mod_cast hval
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Exact squared product overlap `sqProductOverlap w3State w3OptTuple = 4 / 9`. -/
theorem sqProductOverlap_w3State_w3OptTuple :
    sqProductOverlap w3State w3OptTuple = 4 / 9 := by
  rw [sqProductOverlap_eq_sq_productOverlap, productOverlap_w3State_w3OptTuple]; norm_num

/-- Global upper bound `sqProductOverlap w3State φ ≤ 4 / 9` over all unit-norm three-qubit
product tuples `φ`. -/
theorem sqProductOverlap_w3State_le {φ : Fin 3 → SingleQubit} (hφ : IsUnitFactorTuple φ) :
    sqProductOverlap w3State φ ≤ 4 / 9 := by
  have hab : ∀ k : Fin 3, ‖⟪φ k, qubitKet0⟫_ℂ‖ ^ 2 + ‖⟪φ k, qubitKet1⟫_ℂ‖ ^ 2 = 1 := fun k ↦ by
    rw [norm_inner_qubitKet0_sq_add_qubitKet1_sq (φ k),
      (isNormalizedState_of_unitFactor hφ k).norm_sq_eq_one]
  let a₀ : ℝ := ‖⟪φ 0, qubitKet0⟫_ℂ‖; let b₀ : ℝ := ‖⟪φ 0, qubitKet1⟫_ℂ‖
  let a₁ : ℝ := ‖⟪φ 1, qubitKet0⟫_ℂ‖; let b₁ : ℝ := ‖⟪φ 1, qubitKet1⟫_ℂ‖
  let a₂ : ℝ := ‖⟪φ 2, qubitKet0⟫_ℂ‖; let b₂ : ℝ := ‖⟪φ 2, qubitKet1⟫_ℂ‖
  have h0 : a₀ ^ 2 + b₀ ^ 2 = 1 := hab 0
  have h1 : a₁ ^ 2 + b₁ ^ 2 = 1 := hab 1
  have h2 : a₂ ^ 2 + b₂ ^ 2 = 1 := hab 2
  let S : ℝ := b₀ * a₁ * a₂ + a₀ * b₁ * a₂ + a₀ * a₁ * b₂
  have hS_nn : 0 ≤ S := by dsimp only [S, a₀, b₀, a₁, b₁, a₂, b₂]; positivity
  have hprod_le : productOverlap w3State φ ≤ (Real.sqrt 3)⁻¹ * S := by
    rw [productOverlap_apply, w3State_def, inner_smul_right, inner_add_right, inner_add_right]
    simp only [PiTensorProduct.inner_tprod, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, cons_three_two]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    calc
      ‖⟪φ 0, qubitKet1⟫_ℂ * ⟪φ 1, qubitKet0⟫_ℂ * ⟪φ 2, qubitKet0⟫_ℂ +
          ⟪φ 0, qubitKet0⟫_ℂ * ⟪φ 1, qubitKet1⟫_ℂ * ⟪φ 2, qubitKet0⟫_ℂ +
          ⟪φ 0, qubitKet0⟫_ℂ * ⟪φ 1, qubitKet0⟫_ℂ * ⟪φ 2, qubitKet1⟫_ℂ‖
        ≤ ‖⟪φ 0, qubitKet1⟫_ℂ * ⟪φ 1, qubitKet0⟫_ℂ * ⟪φ 2, qubitKet0⟫_ℂ +
            ⟪φ 0, qubitKet0⟫_ℂ * ⟪φ 1, qubitKet1⟫_ℂ * ⟪φ 2, qubitKet0⟫_ℂ‖ +
          ‖⟪φ 0, qubitKet0⟫_ℂ * ⟪φ 1, qubitKet0⟫_ℂ * ⟪φ 2, qubitKet1⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖⟪φ 0, qubitKet1⟫_ℂ * ⟪φ 1, qubitKet0⟫_ℂ * ⟪φ 2, qubitKet0⟫_ℂ‖ +
            ‖⟪φ 0, qubitKet0⟫_ℂ * ⟪φ 1, qubitKet1⟫_ℂ * ⟪φ 2, qubitKet0⟫_ℂ‖ +
          ‖⟪φ 0, qubitKet0⟫_ℂ * ⟪φ 1, qubitKet0⟫_ℂ * ⟪φ 2, qubitKet1⟫_ℂ‖ := by
        gcongr; exact norm_add_le _ _
      _ = S := by dsimp only [S, a₀, b₀, a₁, b₁, a₂, b₂]; simp only [norm_mul]
  let s₁ : ℝ := a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2
  let s₂ : ℝ := a₁ ^ 2 * a₂ ^ 2 + a₀ ^ 2 * a₂ ^ 2 + a₀ ^ 2 * a₁ ^ 2
  have hs₁_nn : 0 ≤ s₁ := by positivity
  have hb_sum : b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = 3 - s₁ := by dsimp only [s₁]; linarith
  have hs₁_le_three : s₁ ≤ 3 := by nlinarith [hb_sum, sq_nonneg b₀, sq_nonneg b₁, sq_nonneg b₂]
  have hcs : S ^ 2 ≤ (3 - s₁) * s₂ := by
    have hid : (b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2) * s₂ - S ^ 2 =
        (b₀ * a₀ * a₂ - b₁ * a₁ * a₂) ^ 2 + (b₀ * a₀ * a₁ - b₂ * a₁ * a₂) ^ 2 +
          (b₁ * a₀ * a₁ - b₂ * a₀ * a₂) ^ 2 := by dsimp only [S, s₂]; ring
    rw [hb_sum] at hid
    linarith [sq_nonneg (b₀ * a₀ * a₂ - b₁ * a₁ * a₂), sq_nonneg (b₀ * a₀ * a₁ - b₂ * a₁ * a₂),
      sq_nonneg (b₁ * a₀ * a₁ - b₂ * a₀ * a₂)]
  have hnewton : 3 * s₂ ≤ s₁ ^ 2 := by
    have hid : s₁ ^ 2 - 3 * s₂ =
        ((a₀ ^ 2 - a₁ ^ 2) ^ 2 + (a₁ ^ 2 - a₂ ^ 2) ^ 2 + (a₂ ^ 2 - a₀ ^ 2) ^ 2) / 2 := by
      dsimp only [s₁, s₂]; ring
    linarith [sq_nonneg (a₀ ^ 2 - a₁ ^ 2), sq_nonneg (a₁ ^ 2 - a₂ ^ 2), sq_nonneg (a₂ ^ 2 - a₀ ^ 2)]
  have hcubic : (3 - s₁) * s₁ ^ 2 ≤ 4 := by
    have hid : 4 - (3 - s₁) * s₁ ^ 2 = (s₁ - 2) ^ 2 * (s₁ + 1) := by ring
    linarith [mul_nonneg (sq_nonneg (s₁ - 2)) (show 0 ≤ s₁ + 1 by linarith)]
  have h3S : 3 * S ^ 2 ≤ 4 := by
    calc
      3 * S ^ 2 ≤ 3 * ((3 - s₁) * s₂) := by linarith
      _ = (3 - s₁) * (3 * s₂) := by ring
      _ ≤ (3 - s₁) * s₁ ^ 2 := by nlinarith
      _ ≤ 4 := hcubic
  rw [sqProductOverlap_eq_sq_productOverlap]
  have hsq_le : productOverlap w3State φ ^ 2 ≤ ((Real.sqrt 3)⁻¹ * S) ^ 2 := by
    nlinarith [productOverlap_nonneg w3State φ]
  have h3_inv : ((Real.sqrt 3)⁻¹) ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
  calc
    productOverlap w3State φ ^ 2
      ≤ ((Real.sqrt 3)⁻¹) ^ 2 * S ^ 2 := by linarith [mul_pow ((Real.sqrt 3)⁻¹) S 2]
    _ = (1 / 3) * S ^ 2 := by rw [h3_inv]
    _ ≤ 4 / 9 := by linarith

/-- Global upper bound `productOverlap w3State φ ≤ 2 / 3` over all unit-norm three-qubit product
tuples `φ`. -/
theorem productOverlap_w3State_le {φ : Fin 3 → SingleQubit} (hφ : IsUnitFactorTuple φ) :
    productOverlap w3State φ ≤ 2 / 3 := by
  have hsq := sqProductOverlap_w3State_le hφ
  rw [sqProductOverlap_eq_sq_productOverlap] at hsq
  nlinarith [productOverlap_nonneg w3State φ]

/-- Exact maximum product overlap `maxProductOverlap w3State = 2 / 3`. -/
theorem maxProductOverlap_w3State : maxProductOverlap w3State = 2 / 3 :=
  maxProductOverlap_eq_of_isUnitFactorTuple w3OptTuple_isUnitFactorTuple
    productOverlap_w3State_w3OptTuple (fun _ hφ ↦ productOverlap_w3State_le hφ)

/-- Exact squared maximum overlap `maxProductOverlap w3State ^ 2 = 4 / 9`. -/
theorem sq_maxProductOverlap_w3State : maxProductOverlap w3State ^ 2 = 4 / 9 := by
  rw [maxProductOverlap_w3State]; norm_num

/-- Exact geometric measure of entanglement `geometricEntanglement w3State = 5 / 9`. -/
theorem geometricEntanglement_w3State : geometricEntanglement w3State = 5 / 9 := by
  rw [geometricEntanglement_eq, sq_maxProductOverlap_w3State]; norm_num

/-- `w3OptTuple` is a closest separable product state to `w3State`. -/
theorem w3OptTuple_isClosestProductState : IsClosestProductState w3State w3OptTuple := by
  rw [isClosestProductState_iff, maxProductOverlap_w3State]
  exact ⟨w3OptTuple_isUnitFactorTuple, productOverlap_w3State_w3OptTuple⟩

private theorem partialContraction_w3State_w3OptTuple (i : Fin 3) :
    partialContraction w3State i w3OptTuple = ((2 / 3 : ℝ) : ℂ) • w3OptFactor := by
  have h0_rhs : ⟪qubitKet0, ((2 / 3 : ℝ) : ℂ) • w3OptFactor⟫_ℂ =
      (((2 / 3) * Real.sqrt (2 / 3) : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm qubitKet0 w3OptFactor, inner_w3OptFactor_qubitKet0,
      Complex.conj_ofReal]
    norm_cast
  have h1_rhs : ⟪qubitKet1, ((2 / 3 : ℝ) : ℂ) • w3OptFactor⟫_ℂ =
      (((2 / 3) * Real.sqrt (1 / 3) : ℝ) : ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm qubitKet1 w3OptFactor, inner_w3OptFactor_qubitKet1,
      Complex.conj_ofReal]
    norm_cast
  have hscalar0 : ((Real.sqrt 3)⁻¹ : ℂ) * ((Real.sqrt (1 / 3) : ℂ) * (Real.sqrt (2 / 3) : ℂ) +
      (Real.sqrt (2 / 3) : ℂ) * (Real.sqrt (1 / 3) : ℂ)) =
      (((2 / 3) * Real.sqrt (2 / 3) : ℝ) : ℂ) := by
    have hr : (Real.sqrt 3)⁻¹ * (Real.sqrt (1 / 3) * Real.sqrt (2 / 3) +
        Real.sqrt (2 / 3) * Real.sqrt (1 / 3)) = (2 / 3) * Real.sqrt (2 / 3) := by
      calc
        _ = 2 * (Real.sqrt (1 / 3) * (Real.sqrt 3)⁻¹) * Real.sqrt (2 / 3) := by ring
        _ = 2 * (1 / 3) * Real.sqrt (2 / 3) := by rw [sqrt_one_div_three_mul_inv_sqrt_three]
        _ = (2 / 3) * Real.sqrt (2 / 3) := by ring
    exact_mod_cast hr
  have hscalar1 : ((Real.sqrt 3)⁻¹ : ℂ) * ((Real.sqrt (2 / 3) : ℂ) * (Real.sqrt (2 / 3) : ℂ)) =
      (((2 / 3) * Real.sqrt (1 / 3) : ℝ) : ℂ) := by
    have hr : (Real.sqrt 3)⁻¹ * (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) =
        (2 / 3) * Real.sqrt (1 / 3) := by
      rw [← sq, Real.sq_sqrt (by positivity), Real.sqrt_div (by positivity), Real.sqrt_one,
        one_div, mul_comm]
    exact_mod_cast hr
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  refine ext_singleQubit_of_inner ?_ ?_
  · rw [inner_partialContraction (H := fun _ ↦ SingleQubit), h0_rhs, w3State_def,
      inner_smul_right, inner_add_right, inner_add_right]
    rcases hi with rfl | rfl | rfl <;>
    · simp only [PiTensorProduct.inner_tprod, Fin.prod_univ_three, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
        w3OptTuple_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cons_three_two,
        inner_qubitKet0_self, inner_qubitKet0_qubitKet1, inner_w3OptFactor_qubitKet0,
        inner_w3OptFactor_qubitKet1, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add]
      rw [← hscalar0]
  · rw [inner_partialContraction (H := fun _ ↦ SingleQubit), h1_rhs, w3State_def,
      inner_smul_right, inner_add_right, inner_add_right]
    rcases hi with rfl | rfl | rfl <;>
    · simp only [PiTensorProduct.inner_tprod, Fin.prod_univ_three, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
        w3OptTuple_apply, Matrix.cons_val_zero, Matrix.cons_val_one, cons_three_two,
        inner_qubitKet1_self, inner_qubitKet1_qubitKet0, inner_w3OptFactor_qubitKet0,
        inner_w3OptFactor_qubitKet1, mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add]
      rw [← hscalar1]

/-- `w3OptTuple` is a stationary product state of the coupled nonlinear eigenvalue system for
`w3State` with common eigenvalue `4 / 9`. -/
theorem w3OptTuple_isStationaryProductState :
    IsStationaryProductState w3State w3OptTuple := by
  rw [isStationaryProductState_iff]
  refine ⟨w3OptTuple_isUnitFactorTuple, fun i ↦ ?_⟩
  rw [reducedOp_apply, partialContraction_w3State_w3OptTuple i,
    sqProductOverlap_w3State_w3OptTuple, w3OptTuple_apply, inner_smul_left,
    w3OptFactor_isNormalizedState.inner_self_eq_one, mul_one, Complex.conj_ofReal, smul_smul]
  norm_num

/-- `w3OptTuple` is an exact fixed point of `fixedPointMap w3State`. -/
theorem fixedPointMap_w3State_w3OptTuple :
    fixedPointMap w3State w3OptTuple = w3OptTuple :=
  fixedPointMap_eq_self_of_stationary_pos w3OptTuple_isStationaryProductState
    (by rw [sqProductOverlap_w3State_w3OptTuple]; norm_num)

/-- Strict entanglement comparison:
`geometricEntanglement ghz3State < geometricEntanglement w3State` (`1 / 2 < 5 / 9`). -/
theorem geometricEntanglement_ghz3State_lt_w3State :
    geometricEntanglement ghz3State < geometricEntanglement w3State := by
  rw [geometricEntanglement_ghz3State, geometricEntanglement_w3State]; norm_num

/-- Strict maximum-overlap comparison:
`maxProductOverlap w3State ^ 2 < maxProductOverlap ghz3State ^ 2` (`4 / 9 < 1 / 2`). -/
theorem sq_maxProductOverlap_w3State_lt_ghz3State :
    maxProductOverlap w3State ^ 2 < maxProductOverlap ghz3State ^ 2 := by
  rw [sq_maxProductOverlap_w3State, sq_maxProductOverlap_ghz3State]; norm_num

end W3Benchmark

end Papers.arxiv_2511_11300
