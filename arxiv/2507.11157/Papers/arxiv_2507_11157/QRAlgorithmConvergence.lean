module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Sonnentag, "Finding the Smallest
   Possible Exact Aggregation of a Markov Chain", arXiv:2507.11157v1,
   https://arxiv.org/abs/2507.11157v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11157.QRDecompSchur

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Unshifted QR Algorithm Convergence and Counterexamples

Formalization of the convergence analysis for the unshifted QR algorithm (Algorithm 4.1 and
Theorem 4.1.9 on lines 1264–1266) in Section 4.1.3 of Patrick Sonnentag,
*"Finding the Smallest Possible Exact Aggregation of a Markov Chain"* (`arXiv:2507.11157v1`):

- **Counterexamples to literal distinct-eigenvalue convergence**:
  - `erratum_qr_equal_modulus_no_convergence`: `[[0, 1], [1, 0]]` has `2` distinct eigenvalues
    `{1, -1}` of equal modulus `1`, yet `‖M_k(1, 0)‖ = 1` for all `k` under every QR choice.
  - `erratum_qr_distinct_moduli_oscillates`: `[[-2, 1], [0, 1]]` has strictly separated nonzero
    eigenvalues `|-2| > |1| > 0` and upper-triangular `X⁻¹`, yet its unique positive-diagonal QR
    iterates oscillate (`M_k(0, 1) = (-1)^k`, `U_k(0, 0) = (-1)^k`).
- **Sharp repaired QR convergence theorem (`qr_algorithm_convergence_repaired`)**: under strict
  eigenvalue modulus ordering `|λ₀| > |λ₁| > ⋯ > |λ_{n-1}| > 0` and invertible `LU` pivot-free
  factorization `X⁻¹ = L * U_L`, strictly lower-triangular entries converge to `0`, diagonal entries
  converge to `λ`, explicit unitary diagonal phase matrices `D_k` stabilize convergence to Schur
  form `(Q_X, T_X)`, and positive real eigenvalues yield direct global convergence of `(M_k, U_k)`.

## Main declarations

- `erratum_qr_equal_modulus_no_convergence`, `erratum_qr_distinct_moduli_oscillates`,
  `qr_algorithm_convergence_repaired`, `erratum_qr_alg_schur_orientation`.

## Source correspondence

- `main.tex` (`arXiv:2507.11157v1`), `subsec:determining-convergence`
  (§4.1.3: Algorithm 4.1 (`alg:qralgorithm`) and Theorem 4.1.9 on lines 1264–1266).

## Formalization notes

See `Papers/arxiv-2507.11157/README.md` (`## Formalization Notes`) for the counterexamples showing
distinct eigenvalues alone do not imply QR convergence (`erratum_qr_equal_modulus_no_convergence`,
`erratum_qr_distinct_moduli_oscillates`) and for the Schur-limit orientation discrepancy
(`erratum_qr_alg_schur_orientation`), together with the repaired theorem
`qr_algorithm_convergence_repaired`.
-/

@[expose] public section

namespace Papers.arxiv_2507_11157

open Filter Matrix
open scoped BigOperators ComplexOrder Matrix Topology

section EntrywiseLimits

private lemma tendsto_matrix_iff {m n : ℕ} {l : Filter ℕ}
    {F : ℕ → Matrix (Fin m) (Fin n) ℂ} {A : Matrix (Fin m) (Fin n) ℂ} :
    Tendsto F l (𝓝 A) ↔ ∀ i j, Tendsto (fun k ↦ F k i j) l (𝓝 (A i j)) := by
  constructor
  · intro h i j
    exact (continuous_id.matrix_elem i j).continuousAt.tendsto.comp h
  · intro h
    have h' : Tendsto (fun k ↦ Matrix.of.symm (F k)) l (𝓝 (Matrix.of.symm A)) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j
    exact (Continuous.matrixOf continuous_id).continuousAt.tendsto.comp h'

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {a : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_matrix_mul {m n p : ℕ} {l : Filter ℕ}
    {F : ℕ → Matrix (Fin m) (Fin n) ℂ} {G : ℕ → Matrix (Fin n) (Fin p) ℂ}
    {A : Matrix (Fin m) (Fin n) ℂ} {B : Matrix (Fin n) (Fin p) ℂ}
    (hF : Tendsto F l (𝓝 A)) (hG : Tendsto G l (𝓝 B)) :
    Tendsto (fun k ↦ F k * G k) l (𝓝 (A * B)) := by
  rw [tendsto_matrix_iff] at hF hG ⊢
  intro i j
  simpa only [Matrix.mul_apply] using
    tendsto_finset_sum' Finset.univ fun r _ ↦ (hF i r).mul (hG r j)

private lemma tendsto_matrix_conjTranspose {m n : ℕ} {l : Filter ℕ}
    {F : ℕ → Matrix (Fin m) (Fin n) ℂ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hF : Tendsto F l (𝓝 A)) :
    Tendsto (fun k ↦ (F k)ᴴ) l (𝓝 Aᴴ) := by
  rw [tendsto_matrix_iff] at hF ⊢
  intro i j
  exact Complex.continuous_conj.continuousAt.tendsto.comp (hF j i)

end EntrywiseLimits

/-! ### 1. Counterexamples for Literal Distinct-Eigenvalue QR Convergence (Theorem 4.1.9) -/

section QRAlgorithmCounterexamples

/-- Equal-modulus counterexample for Theorem 4.1.9: `M = [[0, 1], [1, 0]]` has `2` distinct
eigenvalues `1, -1` of equal modulus `1`, yet for EVERY QR algorithm sequence `(Q, R, Mseq, Useq)`
(any phase choice), `‖Mseq k 1 0‖ = 1` for all `k`, so `Mseq` never converges to an upper-triangular
matrix. -/
theorem erratum_qr_equal_modulus_no_convergence :
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    M.charpoly.roots = {1, -1} ∧
      ∀ Q R Mseq Useq : ℕ → Matrix (Fin 2) (Fin 2) ℂ,
        IsQRAlgSequence M Q R Mseq Useq →
        (∀ k : ℕ, ‖Mseq k 1 0‖ = 1) ∧
          ¬ ∃ T : Matrix (Fin 2) (Fin 2) ℂ,
            T.IsUpperTriangular ∧ Tendsto Mseq atTop (𝓝 T) := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  have hM_unit : M ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hroots : M.charpoly.roots = {1, -1} := by
    let U : Matrix (Fin 2) (Fin 2) ℂ :=
      ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of ![![1, 1], ![1, -1]]
    have hs2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := fun h ↦ by
      rw [h, zero_pow (by norm_num)] at hs2_sq
      norm_num at hs2_sq
    have hs2_conj : (starRingEnd ℂ) (Real.sqrt 2 : ℂ) = Real.sqrt 2 := Complex.conj_ofReal _
    have hU : U ∈ unitaryGroup (Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two, hs2_conj] <;>
        field_simp [hs2_ne] <;> linear_combination -hs2_sq
    have hT : (star U * M * U).IsUpperTriangular := by
      intro i j hji
      fin_cases i <;> fin_cases j <;> try exact absurd hji (by decide)
      simp [U, M, Matrix.mul_apply, Fin.sum_univ_two, hs2_conj]
    have hdiag0 : (star U * M * U) 0 0 = 1 := by
      simp [U, M, Matrix.mul_apply, Fin.sum_univ_two, hs2_conj]
      field_simp [hs2_ne]
      linear_combination -hs2_sq
    have hdiag1 : (star U * M * U) 1 1 = -1 := by
      simp [U, M, Matrix.mul_apply, Fin.sum_univ_two, hs2_conj]
      field_simp [hs2_ne]
      linear_combination hs2_sq
    rw [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT]
    have hu : (Finset.univ : Finset (Fin 2)).val = (0 : Fin 2) ::ₘ {1} := rfl
    rw [hu, Multiset.map_cons, Multiset.map_singleton, hdiag0, hdiag1]
    rfl
  refine ⟨hroots, fun Q R Mseq Useq hseq ↦ ?_⟩
  have hnorm : ∀ k : ℕ, ‖Mseq k 1 0‖ = 1 := by
    intro k
    induction k with
    | zero => rw [hseq.1]; norm_num
    | succ k ih =>
      rcases hseq.2.2 k with ⟨hQk, hRk_tri, hMk, hMk1, -⟩
      have hUk : Useq k ∈ unitaryGroup (Fin 2) ℂ := hseq.useq_mem_unitaryGroup k
      have hUk_star : (Useq k)ᴴ ∈ unitaryGroup (Fin 2) ℂ := by
        have hUk' := mem_unitaryGroup_iff'.mp hUk
        rw [mem_unitaryGroup_iff, ← star_eq_conjTranspose, star_star]
        exact hUk'
      have hMk_unit : Mseq k ∈ unitaryGroup (Fin 2) ℂ := by
        rw [hseq.mseq_eq_conj k]
        exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hUk_star hM_unit) hUk
      have hQk_star : (Q k)ᴴ ∈ unitaryGroup (Fin 2) ℂ := by
        have hQk' := mem_unitaryGroup_iff'.mp hQk
        rw [mem_unitaryGroup_iff, ← star_eq_conjTranspose, star_star]
        exact hQk'
      have hRk_unit : R k ∈ unitaryGroup (Fin 2) ℂ := by
        have hRQ : R k = (Q k)ᴴ * Mseq k := by
          rw [hMk, ← Matrix.mul_assoc, show (Q k)ᴴ * Q k = 1 from by
            simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQk, Matrix.one_mul]
        rw [hRQ]
        exact Submonoid.mul_mem _ hQk_star hMk_unit
      have hRk_diag_norm : ∀ i : Fin 2, ‖R k i i‖ = 1 := by
        have hRR' := mem_unitaryGroup_iff.mp hRk_unit
        have hRk_star_tri : (star (R k)).IsUpperTriangular := by
          let _ : Invertible (R k) := invertibleOfRightInverse (R k) (star (R k)) hRR'
          rw [← inv_eq_right_inv hRR']
          exact blockTriangular_inv_of_blockTriangular hRk_tri
        intro i
        have hi := congr_fun (congr_fun hRR' i) i
        rw [mul_apply_diag_of_isUpperTriangular hRk_tri hRk_star_tri i, Matrix.one_apply_eq,
          star_apply, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
          ← RCLike.ofReal_one (K := ℂ)] at hi
        have hsq : ‖R k i i‖ ^ 2 = 1 := RCLike.ofReal_injective hi
        nlinarith [norm_nonneg (R k i i)]
      have hRk_off : R k 0 1 = 0 := by
        have hRR' := mem_unitaryGroup_iff.mp hRk_unit
        have h00 := congr_fun (congr_fun hRR' 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, star_apply, RCLike.star_def,
          RCLike.mul_conj, Matrix.one_apply_eq] at h00
        rw [← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_add,
          ← RCLike.ofReal_one (K := ℂ)] at h00
        have h00' : ‖R k 0 0‖ ^ 2 + ‖R k 0 1‖ ^ 2 = 1 := RCLike.ofReal_injective h00
        have hn0 : ‖R k 0 0‖ ^ 2 = 1 := by rw [hRk_diag_norm 0, one_pow]
        have hn1 : ‖R k 0 1‖ ^ 2 = 0 := by linarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn1)
      have hRk10 : R k 1 0 = 0 := hRk_tri (by decide : (0 : Fin 2) < 1)
      have hQ_eq : Q k = Mseq k * (R k)ᴴ := by
        have hRR' : R k * (R k)ᴴ = 1 := by
          simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hRk_unit
        calc
          Q k = Q k * (R k * (R k)ᴴ) := by rw [hRR', Matrix.mul_one]
          _ = Mseq k * (R k)ᴴ := by rw [← Matrix.mul_assoc, ← hMk]
      have hentry : Mseq (k + 1) 1 0 = R k 1 1 * Mseq k 1 0 * star (R k 0 0) := by
        rw [hMk1, hQ_eq, Matrix.mul_apply, Fin.sum_univ_two, hRk10, zero_mul, zero_add]
        simp [Matrix.mul_apply, Fin.sum_univ_two, hRk_off]
        ring
      rw [hentry, norm_mul, norm_mul, norm_star, hRk_diag_norm 1, hRk_diag_norm 0,
        one_mul, mul_one, ih]
  refine ⟨hnorm, ?_⟩
  rintro ⟨T, hT_tri, hlim⟩
  have h10_lim : Tendsto (fun k ↦ Mseq k 1 0) atTop (𝓝 (T 1 0)) :=
    (tendsto_matrix_iff.mp hlim) 1 0
  have hnorm_lim : Tendsto (fun k ↦ ‖Mseq k 1 0‖) atTop (𝓝 ‖T 1 0‖) :=
    continuous_norm.continuousAt.tendsto.comp h10_lim
  have hzero : T 1 0 = 0 := hT_tri (by decide : (0 : Fin 2) < 1)
  have h01 : (1 : ℝ) = ‖T 1 0‖ := tendsto_nhds_unique (by simp [hnorm]) hnorm_lim
  rw [hzero, norm_zero] at h01
  exact one_ne_zero h01

/-- Distinct-moduli oscillation counterexample for Theorem 4.1.9: `M = [[-2, 1], [0, 1]]` has
strictly separated nonzero eigenvalues `|-2| > |1| > 0` and upper-triangular eigenvector inverse
`X⁻¹`, yet its unique canonical positive-diagonal QR iterates oscillate as
`M_k = [[-2, (-1)^k], [0, 1]]` and `U_k = [[(-1)^k, 0], [0, 1]]`, so neither `Mseq` nor `Useq`
converges. -/
theorem erratum_qr_distinct_moduli_oscillates :
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-2, 1], ![0, 1]]
    M.charpoly.roots = {-2, 1} ∧
      ∀ Q R Mseq Useq : ℕ → Matrix (Fin 2) (Fin 2) ℂ,
        IsPosQRAlgSequence M Q R Mseq Useq →
        (∀ k : ℕ, Mseq k 0 1 = (-1 : ℂ) ^ k ∧ Useq k 0 0 = (-1 : ℂ) ^ k) ∧
          (¬ ∃ T : Matrix (Fin 2) (Fin 2) ℂ, Tendsto Mseq atTop (𝓝 T)) ∧
          (¬ ∃ U : Matrix (Fin 2) (Fin 2) ℂ, Tendsto Useq atTop (𝓝 U)) := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![-2, 1], ![0, 1]]
  have hM_tri : M.IsUpperTriangular := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> try exact absurd hji (by decide)
    simp [M]
  have hroots : M.charpoly.roots = {-2, 1} := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ := Submonoid.one_mem _
    have hT : (star (1 : Matrix (Fin 2) (Fin 2) ℂ) * M * 1).IsUpperTriangular := by
      simpa using hM_tri
    rw [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular h1 hT]
    have hu : (Finset.univ : Finset (Fin 2)).val = (0 : Fin 2) ::ₘ {1} := rfl
    rw [hu, Multiset.map_cons, Multiset.map_singleton]
    simp [M]
  let Q₀ : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.of ![![-1, 0], ![0, 1]]
  let R₀ : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ Matrix.of ![![2, (-1 : ℂ) ^ (k + 1)], ![0, 1]]
  let M₀ : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ Matrix.of ![![-2, (-1 : ℂ) ^ k], ![0, 1]]
  let U₀ : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ Matrix.of ![![(-1 : ℂ) ^ k, 0], ![0, 1]]
  have hseq₀ : IsPosQRAlgSequence M Q₀ R₀ M₀ U₀ := by
    refine ⟨⟨by simp [M, M₀], by ext i j; fin_cases i <;> fin_cases j <;> simp [U₀],
      fun k ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩, fun k i ↦ ?_⟩
    · rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q₀, Matrix.mul_apply, Fin.sum_univ_two]
    · intro i j hji; fin_cases i <;> fin_cases j <;> try exact absurd hji (by decide)
      simp [R₀]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M₀, Q₀, R₀, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M₀, Q₀, R₀, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [U₀, Q₀, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    · fin_cases i <;> [simp [R₀]; simp [R₀]]
  refine ⟨hroots, fun Q R Mseq Useq hseq ↦ ?_⟩
  have huniq := IsPosQRAlgSequence.unique hseq hseq₀
  have hentry : ∀ k : ℕ, Mseq k 0 1 = (-1 : ℂ) ^ k ∧ Useq k 0 0 = (-1 : ℂ) ^ k := fun k ↦ by
    rcases huniq k with ⟨hM, hU, -, -⟩
    rw [hM, hU]
    simp [M₀, U₀]
  have hno_osc : ¬ ∃ z : ℂ, Tendsto (fun k : ℕ ↦ (-1 : ℂ) ^ k) atTop (𝓝 z) := by
    rintro ⟨z, hz⟩
    have hev : Tendsto (fun k : ℕ ↦ (-1 : ℂ) ^ (2 * k)) atTop (𝓝 z) :=
      hz.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
    have hodd : Tendsto (fun k : ℕ ↦ (-1 : ℂ) ^ (2 * k + 1)) atTop (𝓝 z) :=
      hz.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
    have h1 : (1 : ℂ) = z := tendsto_nhds_unique (by simp [pow_mul]) hev
    have hm1 : (-1 : ℂ) = z := tendsto_nhds_unique (by simp [pow_add, pow_mul]) hodd
    norm_num [← h1] at hm1
  refine ⟨hentry, ?_, ?_⟩
  · rintro ⟨T, hT⟩
    apply hno_osc
    refine ⟨T 0 1, ?_⟩
    exact ((tendsto_matrix_iff.mp hT) 0 1).congr fun k ↦ (hentry k).1
  · rintro ⟨U, hU⟩
    apply hno_osc
    refine ⟨U 0 0, ?_⟩
    exact ((tendsto_matrix_iff.mp hU) 0 0).congr fun k ↦ (hentry k).2

end QRAlgorithmCounterexamples

/-! ### 2. Sharp Repaired QR Algorithm Convergence Theorem -/

section SharpQRConvergence

private lemma unitaryGroup_isCompact (n : ℕ) :
    IsCompact (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hclosed : IsClosed (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    have heq : (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        ⋂ i : Fin n, ⋂ j : Fin n,
          {Q : Matrix (Fin n) (Fin n) ℂ | (Qᴴ * Q) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j} := by
      ext Q
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      exact ⟨fun h i j ↦ congr_fun (congr_fun h i) j, fun h ↦ Matrix.ext fun i j ↦ h i j⟩
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const
    simp only [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def]
    refine continuous_finset_sum' Finset.univ fun r _ ↦ ?_
    exact (Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply r))).mul
      ((continuous_apply j).comp (continuous_apply r))
  have hsub : (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ⊆
      Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦
        Metric.closedBall (0 : ℂ) 1 := by
    intro Q hQ i _ j _
    have hQQ : (Qᴴ * Q) j j = 1 := by
      have h := congr_fun (congr_fun (mem_unitaryGroup_iff'.mp hQ) j) j
      simpa [star_eq_conjTranspose] using h
    have hsum : ∑ r : Fin n, ‖Q r j‖ ^ 2 = 1 := by
      have hQQ' : ((∑ r : Fin n, ‖Q r j‖ ^ 2 : ℝ) : ℂ) = 1 := by
        push_cast
        simpa [Matrix.mul_apply, conjTranspose_apply, RCLike.star_def, RCLike.conj_mul] using hQQ
      exact Complex.ofReal_injective hQQ'
    have hle : ‖Q i j‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖Q r j‖) (Finset.mem_univ i)
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg (Q i j)]
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n ↦ Set.pi Set.univ fun _ : Fin n ↦
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  exact hbox.of_isClosed_subset hclosed hsub

private lemma tendsto_perturbed_qr_to_one {n : ℕ} {E Q R : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hE : Tendsto E atTop (𝓝 0))
    (hQ : ∀ k, Q k ∈ unitaryGroup (Fin n) ℂ)
    (hR_tri : ∀ k, (R k).IsUpperTriangular)
    (hR_pos : ∀ k i, 0 < R k i i)
    (hQR : ∀ k, 1 + E k = Q k * R k) :
    Tendsto Q atTop (𝓝 1) := by
  refine (unitaryGroup_isCompact n).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall hQ) fun Q_lim hQ_lim hclus ↦ ?_
  rw [mapClusterPt_iff_ultrafilter] at hclus
  obtain ⟨U, hU_le, hU_lim⟩ := hclus
  have hE_U : Tendsto E U (𝓝 0) := hE.mono_left hU_le
  have hR_eq : ∀ k, R k = (Q k)ᴴ * (1 + E k) := fun k ↦ by
    have hQ' : (Q k)ᴴ * Q k = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (hQ k)
    rw [hQR k, ← Matrix.mul_assoc, hQ', Matrix.one_mul]
  have hR_lim : Tendsto R U (𝓝 Q_limᴴ) := by
    have h1 : Tendsto (fun k ↦ (Q k)ᴴ * (1 + E k)) U (𝓝 (Q_limᴴ * (1 + 0))) :=
      tendsto_matrix_mul (tendsto_matrix_conjTranspose hU_lim) (tendsto_const_nhds.add hE_U)
    rw [add_zero, Matrix.mul_one] at h1
    exact h1.congr fun k ↦ (hR_eq k).symm
  have hQ_lim_star : Q_limᴴ ∈ unitaryGroup (Fin n) ℂ := by
    have hQ_lim' := mem_unitaryGroup_iff'.mp hQ_lim
    rw [mem_unitaryGroup_iff, ← star_eq_conjTranspose, star_star]
    exact hQ_lim'
  have hR_lim_tri : Q_limᴴ.IsUpperTriangular := by
    intro i j hji
    have hlim_ij := (tendsto_matrix_iff.mp hR_lim) i j
    exact tendsto_nhds_unique (hlim_ij.congr fun k ↦ hR_tri k hji) tendsto_const_nhds
  have hdet_ne : Q_limᴴ.det ≠ 0 := by
    have h1 : Q_limᴴ * Q_lim = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ_lim
    intro h0
    have hdet1 := congrArg Matrix.det h1
    rw [det_mul, h0, zero_mul, det_one] at hdet1
    exact zero_ne_one hdet1
  have hR_lim_pos : ∀ i : Fin n, 0 < Q_limᴴ i i := by
    intro i
    have hdiag_set : ∀ k, (R k i i).im = 0 ∧ 0 ≤ (R k i i).re := fun k ↦ by
      obtain ⟨r, hr, hreq⟩ := RCLike.pos_iff_exists_ofReal.mp (hR_pos k i)
      rw [← hreq]
      exact ⟨Complex.ofReal_im r, by simpa using hr.le⟩
    have hR_ii : Tendsto (fun k ↦ R k i i) U (𝓝 (Q_limᴴ i i)) :=
      (tendsto_matrix_iff.mp hR_lim) i i
    have him : (Q_limᴴ i i).im = 0 := by
      have hci : Tendsto (fun k ↦ (R k i i).im) U (𝓝 (Q_limᴴ i i).im) :=
        Complex.continuous_im.continuousAt.tendsto.comp hR_ii
      exact tendsto_nhds_unique hci (by simp [fun k ↦ (hdiag_set k).1])
    have hre : 0 ≤ (Q_limᴴ i i).re := by
      have hcr : Tendsto (fun k ↦ (R k i i).re) U (𝓝 (Q_limᴴ i i).re) :=
        Complex.continuous_re.continuousAt.tendsto.comp hR_ii
      exact isClosed_Ici.mem_of_tendsto hcr (Eventually.of_forall fun k ↦ (hdiag_set k).2)
    have hne : Q_limᴴ i i ≠ 0 := by
      rw [det_of_isUpperTriangular hR_lim_tri] at hdet_ne
      exact Finset.prod_ne_zero_iff.mp hdet_ne i (Finset.mem_univ i)
    have hre_pos : 0 < (Q_limᴴ i i).re := by
      refine lt_of_le_of_ne hre (fun h0 ↦ hne ?_)
      exact Complex.ext h0.symm him
    rw [RCLike.pos_iff_exists_ofReal]
    exact ⟨(Q_limᴴ i i).re, hre_pos, Complex.ext (Complex.ofReal_re _)
      ((Complex.ofReal_im _).trans him.symm)⟩
  have hQ_star_one : Q_limᴴ = 1 :=
    hR_lim_tri.eq_one_of_mem_unitaryGroup hQ_lim_star hR_lim_pos
  have hconj := congrArg Matrix.conjTranspose hQ_star_one
  simpa using hconj

/-- **Sharp repaired QR algorithm convergence theorem** (`alg:qralgorithm` / Theorem line 1264):
if `M = X * diagonal lam * X⁻¹` with `X` invertible, strict eigenvalue modulus ordering
`|λ₀| > |λ₁| > ⋯ > |λ_{n-1}| > 0`, and `X⁻¹ = L * U_L` with `L` lower unitriangular and `U_L`
upper triangular, then for the canonical positive-diagonal QR sequence `(Q, R, Mseq, Useq)` and
positive-diagonal QR factorization `X = Q_X * R_X`:
1. `(Q_X, T_X)` with `T_X = Q_Xᴴ * M * Q_X = R_X * diagonal lam * R_X⁻¹` is an upper-triangular
   Schur decomposition of `M` having `lam` on the diagonal;
2. Strictly lower-triangular entries of `Mseq k` converge to `0` (`∀ i j, j < i → Mseq k i j → 0`);
3. Diagonal entries of `Mseq k` converge to `lam` (`∀ i, Mseq k i i → lam i`);
4. With explicit unitary diagonal phase matrices `D k`, `D k * Mseq k * (D k)ᴴ → T_X` and
   `Useq k * (D k)ᴴ → Q_X` globally;
5. Positive real eigenvalues (`∀ i, 0 < lam i`) yield direct convergence of `(Mseq k, Useq k)`
   to an upper-triangular Schur decomposition `(T_∞, U_∞)`. -/
theorem qr_algorithm_convergence_repaired {n : ℕ}
    {M X L U_L : Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℂ}
    (hX : IsUnit X)
    (hM_eq : M = X * diagonal lam * X⁻¹)
    (hlam_sep : ∀ i j : Fin n, i < j → ‖lam j‖ < ‖lam i‖)
    (hlam_ne : ∀ i : Fin n, lam i ≠ 0)
    (hLU : X⁻¹ = L * U_L)
    (hL_tri : L.IsLowerTriangular)
    (hL_diag : ∀ i : Fin n, L i i = 1)
    (hUL_tri : U_L.IsUpperTriangular)
    {Q R Mseq Useq : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hseq : IsPosQRAlgSequence M Q R Mseq Useq) :
    ∃ (Q_X R_X T_X : Matrix (Fin n) (Fin n) ℂ) (D : ℕ → Matrix (Fin n) (Fin n) ℂ),
      IsPosThinQRDecomp X Q_X R_X ∧
      IsSchurDecomp M Q_X T_X ∧
      (∀ i : Fin n, T_X i i = lam i) ∧
      (∀ k : ℕ, D k ∈ unitaryGroup (Fin n) ℂ ∧ ∃ u : Fin n → ℂ, D k = diagonal u) ∧
      (∀ i j : Fin n, j < i → Tendsto (fun k ↦ Mseq k i j) atTop (𝓝 0)) ∧
      (∀ i : Fin n, Tendsto (fun k ↦ Mseq k i i) atTop (𝓝 (lam i))) ∧
      Tendsto (fun k ↦ D k * Mseq k * (D k)ᴴ) atTop (𝓝 T_X) ∧
      Tendsto (fun k ↦ Useq k * (D k)ᴴ) atTop (𝓝 Q_X) ∧
      ((∀ i : Fin n, 0 < lam i) →
        let D₀ : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ U_L i i / (‖U_L i i‖ : ℂ))
        D₀ ∈ unitaryGroup (Fin n) ℂ ∧
          IsSchurDecomp M (Q_X * D₀) (D₀ᴴ * T_X * D₀) ∧
          Tendsto Mseq atTop (𝓝 (D₀ᴴ * T_X * D₀)) ∧
          Tendsto Useq atTop (𝓝 (Q_X * D₀))) := by
  have hX_rank : X.rank = n :=
    (Matrix.mulVec_surjective_iff_rank_eq_card.mp
      (Matrix.mulVec_surjective_iff_isUnit.mpr hX)).trans (Fintype.card_fin n)
  obtain ⟨Q_X, R_X, hQ_X_cols, hR_X_tri, _, hX_qr, hR_X_pos_fn⟩ :=
    Matrix.exists_thin_qr_factorization (le_refl n) X
  have hR_X_pos : ∀ i : Fin n, 0 < R_X i i := hR_X_pos_fn hX_rank
  have hQ_X_left : Q_Xᴴ * Q_X = 1 := Matrix.isUnitaryCols_iff.mp hQ_X_cols
  have hQ_X : Q_X ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    exact hQ_X_left
  have hQ_X_right : Q_X * Q_Xᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ_X
  have hR_X_det : IsUnit R_X.det := by
    rw [det_of_isUpperTriangular hR_X_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hR_X_pos i).ne'
  let _ : Invertible R_X := invertibleOfIsUnitDet R_X hR_X_det
  have hR_X_inv_tri : R_X⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hR_X_tri
  let T_X : Matrix (Fin n) (Fin n) ℂ := Q_Xᴴ * M * Q_X
  have hT_X_eq : T_X = R_X * diagonal lam * R_X⁻¹ := by
    have hX_inv : X⁻¹ = R_X⁻¹ * Q_Xᴴ := by
      apply Matrix.inv_eq_right_inv
      calc
        X * (R_X⁻¹ * Q_Xᴴ) = (Q_X * R_X) * (R_X⁻¹ * Q_Xᴴ) := by rw [hX_qr]
        _ = Q_X * (R_X * R_X⁻¹) * Q_Xᴴ := by simp only [Matrix.mul_assoc]
        _ = Q_X * Q_Xᴴ := by rw [mul_nonsing_inv R_X hR_X_det, Matrix.mul_one]
        _ = 1 := hQ_X_right
    calc
      T_X = Q_Xᴴ * (X * diagonal lam * X⁻¹) * Q_X := by simp only [T_X, hM_eq]
      _ = Q_Xᴴ * (Q_X * R_X * diagonal lam * (R_X⁻¹ * Q_Xᴴ)) * Q_X := by
        rw [hX_inv, hX_qr]
      _ = (Q_Xᴴ * Q_X) * R_X * diagonal lam * R_X⁻¹ * (Q_Xᴴ * Q_X) := by
        simp only [Matrix.mul_assoc]
      _ = R_X * diagonal lam * R_X⁻¹ := by rw [hQ_X_left, Matrix.one_mul, Matrix.mul_one]
  have hT_X_tri : T_X.IsUpperTriangular := by
    rw [hT_X_eq]
    exact (hR_X_tri.mul (Matrix.blockTriangular_diagonal lam)).mul hR_X_inv_tri
  have hT_X_diag : ∀ i : Fin n, T_X i i = lam i := by
    intro i
    rw [hT_X_eq,
      mul_apply_diag_of_isUpperTriangular (hR_X_tri.mul (Matrix.blockTriangular_diagonal lam))
        hR_X_inv_tri i,
      mul_apply_diag_of_isUpperTriangular hR_X_tri (Matrix.blockTriangular_diagonal lam) i,
      diagonal_apply_eq]
    have hinv := inv_apply_diag_mul_of_isUpperTriangular hR_X_tri i
    calc
      R_X i i * lam i * R_X⁻¹ i i = lam i * (R_X⁻¹ i i * R_X i i) := by ring
      _ = lam i := by rw [hinv, mul_one]
  have hUL_det : IsUnit U_L.det := by
    have hLdet : L.det = 1 := by
      rw [det_of_isLowerTriangular L hL_tri]
      exact Finset.prod_eq_one fun i _ ↦ hL_diag i
    have hXinv_det : IsUnit X⁻¹.det := by
      have h1 : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X ((isUnit_iff_isUnit_det X).mp hX)
      have hd := congrArg Matrix.det h1
      rw [det_mul, det_one] at hd
      exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hd)
    rw [hLU, det_mul, hLdet, one_mul] at hXinv_det
    exact hXinv_det
  have hUL_diag_ne : ∀ i : Fin n, U_L i i ≠ 0 := by
    rw [det_of_isUpperTriangular hUL_tri, isUnit_iff_ne_zero] at hUL_det
    exact fun i ↦ Finset.prod_ne_zero_iff.mp hUL_det i (Finset.mem_univ i)
  let Lk : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦
    diagonal (fun i ↦ lam i ^ k) * L * diagonal (fun i ↦ (lam i)⁻¹ ^ k)
  let Ek : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ R_X * (Lk k - 1) * R_X⁻¹
  have hEk_lim : Tendsto Ek atTop (𝓝 0) := by
    have hLk_lim : Tendsto Lk atTop (𝓝 1) := by
      rw [tendsto_matrix_iff]
      intro i j
      have hentry : ∀ k : ℕ, Lk k i j = (lam i / lam j) ^ k * L i j := fun k ↦ by
        simp [Lk, Matrix.mul_apply, diagonal_apply, div_pow]
        ring
      simp_rw [hentry]
      rcases lt_trichotomy i j with hij | rfl | hji
      · have h0 : L i j = 0 := hL_tri hij
        simp [h0, Matrix.one_apply_ne hij.ne]
      · have hconst : ∀ k : ℕ, (lam i / lam i) ^ k * L i i = 1 := fun k ↦ by
          rw [div_self (hlam_ne i), one_pow, hL_diag i, one_mul]
        simp_rw [hconst, Matrix.one_apply_eq]
        exact tendsto_const_nhds
      · rw [Matrix.one_apply_ne hji.ne']
        have hlt : ‖lam i / lam j‖ < 1 := by
          rw [norm_div, div_lt_one (norm_pos_iff.mpr (hlam_ne j))]
          exact hlam_sep j i hji
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).mul_const (L i j)
    have hsub : Tendsto (fun k ↦ Lk k - 1) atTop (𝓝 (1 - 1)) := hLk_lim.sub tendsto_const_nhds
    rw [sub_self] at hsub
    have hmult : Tendsto (fun k ↦ R_X * (Lk k - 1) * R_X⁻¹) atTop (𝓝 (R_X * 0 * R_X⁻¹)) :=
      tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hsub) tendsto_const_nhds
    simpa [Ek] using hmult
  have hQR_per : ∀ k : ℕ, ∃ QR : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
      QR.1 ∈ unitaryGroup (Fin n) ℂ ∧ QR.2.IsUpperTriangular ∧
      (∀ i : Fin n, 0 < QR.2 i i) ∧ 1 + Ek k = QR.1 * QR.2 := by
    intro k
    have h1Ek_eq : 1 + Ek k = R_X * Lk k * R_X⁻¹ := by
      simp only [Ek, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      rw [Matrix.mul_nonsing_inv R_X hR_X_det]
      abel
    have hLk_det : IsUnit (Lk k).det := by
      have hLdet : L.det = 1 := by
        rw [det_of_isLowerTriangular L hL_tri]
        exact Finset.prod_eq_one fun i _ ↦ hL_diag i
      rw [det_mul, det_mul, hLdet, mul_one, det_diagonal, det_diagonal, isUnit_iff_ne_zero]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hlam_ne i))
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (inv_ne_zero (hlam_ne i)))
    have hRinv_det : IsUnit R_X⁻¹.det := by
      have h1 := congrArg Matrix.det (Matrix.mul_nonsing_inv R_X hR_X_det)
      rw [det_mul, det_one] at h1
      exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h1)
    have h1Ek_unit : IsUnit (1 + Ek k) := by
      rw [isUnit_iff_isUnit_det, h1Ek_eq, det_mul, det_mul]
      exact (hR_X_det.mul hLk_det).mul hRinv_det
    have hrank : (1 + Ek k).rank = n :=
      (Matrix.mulVec_surjective_iff_rank_eq_card.mp
        (Matrix.mulVec_surjective_iff_isUnit.mpr h1Ek_unit)).trans (Fintype.card_fin n)
    obtain ⟨Qtilde, Rtilde, hQtilde_cols, hRtilde_tri, _, h1Ek_qr, hRtilde_pos⟩ :=
      Matrix.exists_thin_qr_factorization (le_refl n) (1 + Ek k)
    have hQtilde : Qtilde ∈ unitaryGroup (Fin n) ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      exact Matrix.isUnitaryCols_iff.mp hQtilde_cols
    exact ⟨(Qtilde, Rtilde), hQtilde, hRtilde_tri, hRtilde_pos hrank, h1Ek_qr⟩
  choose f_per hf_per using hQR_per
  let Qtildek : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (f_per k).1
  let Rtildek : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ (f_per k).2
  have hQtilde_lim : Tendsto Qtildek atTop (𝓝 1) :=
    tendsto_perturbed_qr_to_one hEk_lim (fun k ↦ (hf_per k).1) (fun k ↦ (hf_per k).2.1)
      (fun k ↦ (hf_per k).2.2.1) (fun k ↦ (hf_per k).2.2.2)
  let u : ℕ → Fin n → ℂ := fun k i ↦
    (lam i ^ k * U_L i i) / (‖lam i ^ k * U_L i i‖ : ℂ)
  let D : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ diagonal (u k)
  have hu_ne : ∀ k i, lam i ^ k * U_L i i ≠ 0 := fun k i ↦
    mul_ne_zero (pow_ne_zero _ (hlam_ne i)) (hUL_diag_ne i)
  have hu_norm : ∀ k i, ‖u k i‖ = 1 := fun k i ↦ by
    have hpos : 0 < ‖lam i ^ k * U_L i i‖ := norm_pos_iff.mpr (hu_ne k i)
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  have hD_unit : ∀ k, D k ∈ unitaryGroup (Fin n) ℂ := fun k ↦ by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    convert diagonal_one (n := Fin n) (α := ℂ) with i
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, hu_norm k i]
    norm_num
  have hUseq_eq : ∀ k : ℕ, Useq k = Q_X * Qtildek k * D k := by
    intro k
    have hpow : M ^ k = X * diagonal lam ^ k * X⁻¹ := by
      induction k with
      | zero => simp [Matrix.mul_nonsing_inv X ((isUnit_iff_isUnit_det X).mp hX)]
      | succ m ih =>
        have hXX : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X ((isUnit_iff_isUnit_det X).mp hX)
        calc
          M ^ (m + 1) = M ^ m * M := pow_succ M m
          _ = (X * diagonal lam ^ m * X⁻¹) * (X * diagonal lam * X⁻¹) := by rw [ih, hM_eq]
          _ = X * diagonal lam ^ m * (X⁻¹ * X) * diagonal lam * X⁻¹ := by
            simp only [Matrix.mul_assoc]
          _ = X * diagonal lam ^ (m + 1) * X⁻¹ := by
            rw [hXX, Matrix.mul_one, pow_succ]
            simp only [Matrix.mul_assoc]
    have hDpow : diagonal lam ^ k = diagonal (fun i ↦ lam i ^ k) := diagonal_pow lam k
    have h1Ek_R : (1 + Ek k) * R_X = R_X * Lk k := by
      simp only [Ek, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul R_X hR_X_det, Matrix.mul_one]
      simp [Matrix.mul_sub]
    have hMk_pow1 : M ^ k = X * diagonal (fun i ↦ lam i ^ k) * L * U_L := by
      rw [hpow, hDpow, hLU]
      simp only [Matrix.mul_assoc]
    have hMk_pow2 : M ^ k = (Q_X * Qtildek k * D k) *
        ((D k)ᴴ * Rtildek k * R_X * diagonal (fun i ↦ lam i ^ k) * U_L) := by
      have hDD : D k * (D k)ᴴ = 1 := by
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp (hD_unit k)
      calc
        M ^ k = (Q_X * R_X) * diagonal (fun i ↦ lam i ^ k) * L * U_L := by
          rw [hMk_pow1, hX_qr]
        _ = Q_X * R_X * (diagonal (fun i ↦ lam i ^ k) * L * diagonal (fun i ↦ (lam i)⁻¹ ^ k)) *
            diagonal (fun i ↦ lam i ^ k) * U_L := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (diagonal (fun i ↦ (lam i)⁻¹ ^ k)),
            show diagonal (fun i ↦ (lam i)⁻¹ ^ k) * diagonal (fun i ↦ lam i ^ k) = 1 from by
              rw [diagonal_mul_diagonal]
              convert diagonal_one (n := Fin n) (α := ℂ) with i
              rw [← mul_pow, inv_mul_cancel₀ (hlam_ne i), one_pow],
            Matrix.one_mul]
        _ = Q_X * (R_X * Lk k) * diagonal (fun i ↦ lam i ^ k) * U_L := by
          simp only [Lk, Matrix.mul_assoc]
        _ = Q_X * ((1 + Ek k) * R_X) * diagonal (fun i ↦ lam i ^ k) * U_L := by rw [← h1Ek_R]
        _ = Q_X * (Qtildek k * Rtildek k) * R_X * diagonal (fun i ↦ lam i ^ k) * U_L := by
          dsimp only [Qtildek, Rtildek]
          rw [← (hf_per k).2.2.2]
          simp only [Matrix.mul_assoc]
        _ = (Q_X * Qtildek k * D k) *
            ((D k)ᴴ * Rtildek k * R_X * diagonal (fun i ↦ lam i ^ k) * U_L) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (D k), hDD, Matrix.one_mul]
    let Q_right : Matrix (Fin n) (Fin n) ℂ := Q_X * Qtildek k * D k
    let R_right : Matrix (Fin n) (Fin n) ℂ :=
      (D k)ᴴ * Rtildek k * R_X * diagonal (fun i ↦ lam i ^ k) * U_L
    have hQ_right : Q_right.IsUnitaryCols :=
      Matrix.IsUnitaryCols.of_mem_unitaryGroup
        (Submonoid.mul_mem _ (Submonoid.mul_mem _ hQ_X (hf_per k).1) (hD_unit k))
    have hD_star_tri : (D k)ᴴ.IsUpperTriangular := by
      simp only [D, diagonal_conjTranspose]
      exact Matrix.blockTriangular_diagonal _
    have hR_right_tri : R_right.IsUpperTriangular :=
      (((hD_star_tri.mul (hf_per k).2.1).mul hR_X_tri).mul
        (Matrix.blockTriangular_diagonal _)).mul hUL_tri
    have hR_right_pos : ∀ i : Fin n, 0 < R_right i i := fun i ↦ by
      have h1 : (D k)ᴴ i i * (lam i ^ k * U_L i i) = (‖lam i ^ k * U_L i i‖ : ℂ) := by
        set z := lam i ^ k * U_L i i
        have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr (hu_ne k i)
        have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        have hconj : star (‖z‖ : ℂ) = (‖z‖ : ℂ) := Complex.conj_ofReal _
        simp only [D, diagonal_conjTranspose, diagonal_apply_eq, Pi.star_apply, u]
        change star (z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ)
        rw [star_div₀, hconj, div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul,
          div_eq_iff hnorm_ne, sq]
        rfl
      have hdiag : R_right i i =
          Rtildek k i i * R_X i i * (‖lam i ^ k * U_L i i‖ : ℂ) := by
        rw [show R_right =
            (D k)ᴴ * Rtildek k * R_X * diagonal (fun j ↦ lam j ^ k) * U_L from rfl]
        rw [mul_apply_diag_of_isUpperTriangular
            (((hD_star_tri.mul (hf_per k).2.1).mul hR_X_tri).mul
              (Matrix.blockTriangular_diagonal _))
            hUL_tri i,
          mul_apply_diag_of_isUpperTriangular ((hD_star_tri.mul (hf_per k).2.1).mul hR_X_tri)
            (Matrix.blockTriangular_diagonal _) i,
          mul_apply_diag_of_isUpperTriangular (hD_star_tri.mul (hf_per k).2.1) hR_X_tri i,
          mul_apply_diag_of_isUpperTriangular hD_star_tri (hf_per k).2.1 i,
          diagonal_apply_eq]
        have h1' : star (u k i) * (lam i ^ k * U_L i i) = (‖lam i ^ k * U_L i i‖ : ℂ) := by
          simpa [D] using h1
        calc
          (D k)ᴴ i i * Rtildek k i i * R_X i i * lam i ^ k * U_L i i
              = Rtildek k i i * R_X i i * (star (u k i) * (lam i ^ k * U_L i i)) := by
                simp [D]; ring
          _ = Rtildek k i i * R_X i i * (‖lam i ^ k * U_L i i‖ : ℂ) := by rw [h1']
      rw [hdiag]
      obtain ⟨r₁, hr₁, hr₁_eq⟩ :=
        RCLike.pos_iff_exists_ofReal.mp (show 0 < Rtildek k i i from (hf_per k).2.2.1 i)
      obtain ⟨r₂, hr₂, hr₂_eq⟩ := RCLike.pos_iff_exists_ofReal.mp (hR_X_pos i)
      have h_re : ((r₁ * r₂ * ‖lam i ^ k * U_L i i‖ : ℝ) : ℂ) =
          Rtildek k i i * R_X i i * (‖lam i ^ k * U_L i i‖ : ℂ) := by
        rw [← hr₁_eq, ← hr₂_eq]
        push_cast; rfl
      rw [← h_re]
      exact RCLike.ofReal_pos.mpr (mul_pos (mul_pos hr₁ hr₂) (norm_pos_iff.mpr (hu_ne k i)))
    exact (Matrix.thin_qr_unique
      (Matrix.IsUnitaryCols.of_mem_unitaryGroup (hseq.1.useq_mem_unitaryGroup k))
      (hseq.accumR_isUpperTriangular k) (hseq.accumR_diag_pos k)
      (hseq.1.pow_eq_useq_mul_accumR k) hQ_right hR_right_tri hR_right_pos hMk_pow2).1
  have hD_conj_lim : Tendsto (fun k ↦ D k * Mseq k * (D k)ᴴ) atTop (𝓝 T_X) := by
    have heq : ∀ k : ℕ, D k * Mseq k * (D k)ᴴ = (Qtildek k)ᴴ * T_X * Qtildek k := fun k ↦ by
      have hDD : D k * (D k)ᴴ = 1 := by
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp (hD_unit k)
      calc
        D k * Mseq k * (D k)ᴴ
            = D k * ((Useq k)ᴴ * M * Useq k) * (D k)ᴴ := by rw [hseq.1.mseq_eq_conj k]
        _ = D k * (((D k)ᴴ * (Qtildek k)ᴴ * Q_Xᴴ) * M * (Q_X * Qtildek k * D k)) * (D k)ᴴ := by
          rw [hUseq_eq k, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        _ = (D k * (D k)ᴴ) * (Qtildek k)ᴴ * (Q_Xᴴ * M * Q_X) * Qtildek k * (D k * (D k)ᴴ) := by
          simp only [Matrix.mul_assoc]
        _ = (Qtildek k)ᴴ * T_X * Qtildek k := by rw [hDD, Matrix.one_mul, Matrix.mul_one]
    have hlim : Tendsto (fun k ↦ (Qtildek k)ᴴ * T_X * Qtildek k) atTop
        (𝓝 ((1 : Matrix (Fin n) (Fin n) ℂ)ᴴ * T_X * 1)) :=
      tendsto_matrix_mul (tendsto_matrix_mul (tendsto_matrix_conjTranspose hQtilde_lim)
        tendsto_const_nhds) hQtilde_lim
    rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hlim
    exact hlim.congr fun k ↦ (heq k).symm
  have hUD_lim : Tendsto (fun k ↦ Useq k * (D k)ᴴ) atTop (𝓝 Q_X) := by
    have heq : ∀ k : ℕ, Useq k * (D k)ᴴ = Q_X * Qtildek k := fun k ↦ by
      have hDD : D k * (D k)ᴴ = 1 := by
        simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp (hD_unit k)
      rw [hUseq_eq k, Matrix.mul_assoc, hDD, Matrix.mul_one]
    have hlim : Tendsto (fun k ↦ Q_X * Qtildek k) atTop (𝓝 (Q_X * 1)) :=
      tendsto_matrix_mul tendsto_const_nhds hQtilde_lim
    rw [Matrix.mul_one] at hlim
    exact hlim.congr fun k ↦ (heq k).symm
  have hentry_conj : ∀ k i j, (D k * Mseq k * (D k)ᴴ) i j = u k i * Mseq k i j * star (u k j) := by
    intro k i j
    simp [D, diagonal_mul, diagonal_conjTranspose, mul_diagonal, mul_assoc]
  have hsubdiag_lim : ∀ i j : Fin n, j < i → Tendsto (fun k ↦ Mseq k i j) atTop (𝓝 0) := by
    intro i j hji
    have h0 : T_X i j = 0 := hT_X_tri hji
    have hconj_ij := (tendsto_matrix_iff.mp hD_conj_lim) i j
    rw [h0] at hconj_ij
    have hnorm_lim : Tendsto (fun k ↦ ‖Mseq k i j‖) atTop (𝓝 0) := by
      have hn := continuous_norm.continuousAt.tendsto.comp hconj_ij
      rw [norm_zero] at hn
      refine hn.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hentry_conj k i j, norm_mul, norm_mul, norm_star, hu_norm k i, hu_norm k j, one_mul,
        mul_one]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
  have hdiag_lim : ∀ i : Fin n, Tendsto (fun k ↦ Mseq k i i) atTop (𝓝 (lam i)) := by
    intro i
    have hconj_ii := (tendsto_matrix_iff.mp hD_conj_lim) i i
    rw [hT_X_diag i] at hconj_ii
    refine hconj_ii.congr fun k ↦ ?_
    rw [hentry_conj k i i, mul_right_comm, RCLike.star_def, RCLike.mul_conj, hu_norm k i]
    norm_num
  refine ⟨Q_X, R_X, T_X, D, ⟨⟨hQ_X_cols, hR_X_tri, hX_qr⟩, hR_X_pos⟩,
    ⟨hQ_X, hT_X_tri, rfl⟩, hT_X_diag,
    fun k ↦ ⟨hD_unit k, u k, rfl⟩, hsubdiag_lim, hdiag_lim, hD_conj_lim, hUD_lim, ?_⟩
  intro hpos
  let u₀ : Fin n → ℂ := fun i ↦ U_L i i / (‖U_L i i‖ : ℂ)
  let D₀ : Matrix (Fin n) (Fin n) ℂ := diagonal u₀
  have hD_const : ∀ k : ℕ, D k = D₀ := fun k ↦ by
    ext i j
    by_cases hij : i = j
    · subst hij
      obtain ⟨r, hr, hreq⟩ := RCLike.pos_iff_exists_ofReal.mp (hpos i)
      have hrk : lam i ^ k = ((r ^ k : ℝ) : ℂ) := by
        rw [← hreq]
        norm_cast
      have hrk_pos : 0 < r ^ k := pow_pos hr k
      have hnorm : ‖lam i ^ k * U_L i i‖ = r ^ k * ‖U_L i i‖ := by
        rw [norm_mul, hrk, Complex.norm_real, Real.norm_of_nonneg hrk_pos.le]
      simp only [D, D₀, diagonal_apply_eq, u, u₀]
      rw [hnorm, hrk]
      have hmul : ((r ^ k * ‖U_L i i‖ : ℝ) : ℂ) = ((r ^ k : ℝ) : ℂ) * (‖U_L i i‖ : ℂ) := by
        push_cast; rfl
      rw [hmul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hrk_pos.ne')]
    · simp [D, D₀, hij]
  have hD₀_unit : D₀ ∈ unitaryGroup (Fin n) ℂ := hD_const 0 ▸ hD_unit 0
  have hD₀_tri : D₀.IsUpperTriangular := Matrix.blockTriangular_diagonal u₀
  have hD₀_star_tri : D₀ᴴ.IsUpperTriangular := by
    simp only [D₀, diagonal_conjTranspose]
    exact Matrix.blockTriangular_diagonal _
  dsimp only
  refine ⟨hD₀_unit, ⟨Submonoid.mul_mem _ hQ_X hD₀_unit,
    (hD₀_star_tri.mul hT_X_tri).mul hD₀_tri, ?_⟩, ?_, ?_⟩
  · simp only [T_X, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · have hlim : Tendsto (fun k ↦ D₀ᴴ * (D k * Mseq k * (D k)ᴴ) * D₀) atTop
        (𝓝 (D₀ᴴ * T_X * D₀)) :=
      tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hD_conj_lim) tendsto_const_nhds
    refine hlim.congr fun k ↦ ?_
    have hDD' : D₀ᴴ * D₀ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hD₀_unit
    calc
      D₀ᴴ * (D k * Mseq k * (D k)ᴴ) * D₀
          = (D₀ᴴ * D₀) * Mseq k * (D₀ᴴ * D₀) := by
        rw [hD_const k]
        simp only [Matrix.mul_assoc]
      _ = Mseq k := by rw [hDD', Matrix.one_mul, Matrix.mul_one]
  · have hlim : Tendsto (fun k ↦ (Useq k * (D k)ᴴ) * D₀) atTop (𝓝 (Q_X * D₀)) :=
      tendsto_matrix_mul hUD_lim tendsto_const_nhds
    refine hlim.congr fun k ↦ ?_
    have hDD' : D₀ᴴ * D₀ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hD₀_unit
    rw [hD_const k, Matrix.mul_assoc, hDD', Matrix.mul_one]

/-- QR-limit Schur-orientation counterexample comparing Algorithm 4.1 (`alg:qralgorithm`) and
Definition 4.1.8 (`def:schurdecomp`): for `M = [[4, 0], [3, 1]]` (`charpoly.roots = {4, 1}`), every
canonical positive-diagonal QR algorithm sequence `(Q, R, Mseq, Useq)` converges to `(T, U)`
satisfying `T = Uᴴ * M * U` (`IsSchurDecomp M U T`), yet fails the literal Definition 4.1.8
orientation `T = U * M * Uᴴ` (`¬ IsSchurDecompPaper M U T`). -/
theorem erratum_qr_alg_schur_orientation :
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![4, 0], ![3, 1]]
    M.charpoly.roots = {4, 1} ∧
      ∃ Q R Mseq Useq : ℕ → Matrix (Fin 2) (Fin 2) ℂ,
        IsPosQRAlgSequence M Q R Mseq Useq ∧
      ∀ Q R Mseq Useq : ℕ → Matrix (Fin 2) (Fin 2) ℂ,
        IsPosQRAlgSequence M Q R Mseq Useq →
        ∃ T U : Matrix (Fin 2) (Fin 2) ℂ,
          Tendsto Mseq atTop (𝓝 T) ∧ Tendsto Useq atTop (𝓝 U) ∧
            IsSchurDecomp M U T ∧ ¬ IsSchurDecompPaper M U T := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![4, 0], ![3, 1]]
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![1, 1]]
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![-1, 1]]
  let lam : Fin 2 → ℂ := ![4, 1]
  have hM_tri : M.IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    simp [M]
  have hroots : M.charpoly.roots = {4, 1} := by
    have hcp : M.charpoly = (Polynomial.X - Polynomial.C 4) * (Polynomial.X - Polynomial.C 1) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp [Matrix.charmatrix, M]
    rw [hcp]
    simp only [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C]
    rfl
  have hXL : X * L = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, L, Matrix.mul_apply, Fin.sum_univ_two]
  have hLX : L * X = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, L, Matrix.mul_apply, Fin.sum_univ_two]
  have hX_unit : IsUnit X := ⟨⟨X, L, hXL, hLX⟩, rfl⟩
  have hX_inv : X⁻¹ = L := Matrix.inv_eq_right_inv hXL
  have hM_eq : M = X * diagonal lam * X⁻¹ := by
    rw [hX_inv, Matrix.mul_assoc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, X, L, lam, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hM_unit : IsUnit M := by
    rw [hM_eq]
    have hdiag : IsUnit (diagonal lam) := by
      rw [Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
      simp [lam, Fin.prod_univ_two]
    exact (hX_unit.mul hdiag).mul (by rw [hX_inv]; exact ⟨⟨L, X, hLX, hXL⟩, rfl⟩)
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    simp [L]
  have hL_diag : ∀ i : Fin 2, L i i = 1 := fun i ↦ by fin_cases i <;> simp [L]
  have hlam_sep : ∀ i j : Fin 2, i < j → ‖lam j‖ < ‖lam i‖ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    norm_num [lam]
  have hlam_ne : ∀ i : Fin 2, lam i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hpos : ∀ i : Fin 2, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  obtain ⟨Q₀, R₀, M₀, U₀, hseq₀⟩ := exists_posQRAlgSequence hM_unit
  refine ⟨hroots, Q₀, R₀, M₀, U₀, hseq₀, fun Q R Mseq Useq hseq ↦ ?_⟩
  obtain ⟨Q_X, R_X, T_X, _, hX_qr, hSchur_X, -, -, -, -, -, -, hlim⟩ :=
    qr_algorithm_convergence_repaired hX_unit hM_eq hlam_sep hlam_ne
      (show X⁻¹ = L * 1 by rw [hX_inv, Matrix.mul_one])
      hL_tri hL_diag Matrix.blockTriangular_one hseq
  obtain ⟨-, hSchur_lim, hM_lim, hU_lim⟩ := hlim hpos
  let U_ex : Matrix (Fin 2) (Fin 2) ℂ :=
    ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of ![![1, -1], ![1, 1]]
  let R_ex : Matrix (Fin 2) (Fin 2) ℂ :=
    ((Real.sqrt 2 : ℂ)⁻¹) • Matrix.of ![![2, 1], ![0, 1]]
  have hs2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by norm_num)] at hs2_sq
    norm_num at hs2_sq
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_conj : (starRingEnd ℂ) (Real.sqrt 2 : ℂ) = Real.sqrt 2 := Complex.conj_ofReal _
  have hU_cols : U_ex.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U_ex, Matrix.mul_apply, Fin.sum_univ_two, hs2_conj] <;>
      field_simp [hs2_ne] <;> linear_combination -hs2_sq
  have hR_tri : R_ex.IsUpperTriangular := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> try exact absurd hji (by decide)
    simp [R_ex]
  have hR_pos : ∀ i : Fin 2, 0 < R_ex i i := by
    have hinv_pos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr hs2_pos
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have hval : R_ex 0 0 = (((Real.sqrt 2)⁻¹ * 2 : ℝ) : ℂ) := by
        simp [R_ex]
      rw [hval]
      exact RCLike.ofReal_pos.mpr (mul_pos hinv_pos (by norm_num))
    · have hval : R_ex 1 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        simp [R_ex]
      rw [hval]
      exact RCLike.ofReal_pos.mpr hinv_pos
  have hXR_ex : X = U_ex * R_ex := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, U_ex, R_ex, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hs2_ne] <;> linear_combination hs2_sq
  have hQX_eq : Q_X = U_ex := (Matrix.thin_qr_unique hX_qr.1.1 hX_qr.1.2.1 hX_qr.2 hX_qr.1.2.2
    hU_cols hR_tri hR_pos hXR_ex).1
  have hD₀_eq : diagonal (fun i : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) i i /
      (‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i i‖ : ℂ)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hD₀_eq] at hSchur_lim hM_lim hU_lim
  rw [hQX_eq] at hSchur_lim hU_lim hSchur_X
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at hSchur_lim hM_lim hU_lim
  refine ⟨T_X, U_ex, hM_lim, hU_lim, hSchur_X, fun hbad ↦ ?_⟩
  have hnot := (erratum_schur_conjugation_order).2.2
  change ¬ (U_ex * M * U_exᴴ).IsUpperTriangular at hnot
  exact hnot (hbad.2.2 ▸ hbad.2.1)

end SharpQRConvergence

end Papers.arxiv_2507_11157
