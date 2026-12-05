module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aishwarya Majumdar, Bojko N. Bakalov, Dror
   Baron, Yuan Liu, "Implementing Finite Impulse Response Filters on Quantum Computers",
   arXiv:2501.10166 (v1), https://arxiv.org/abs/2501.10166v1, DOI:
   https://doi.org/10.1109/ICASSP49660.2025.10887919. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2501_10166.SignalEncoding

/-!
# Single-Stage Quantum Finite Impulse Response (FIR) Filter Design

Formalizes Section II.B.1 (`\label{ssec:quantum-filter}`, "Filter Design, but Quantumly",
`\eqref{filter-CD-difference-eqn}`–`\eqref{qf-input-output-U}`, `FIR_on_QC.tex:182–257`) of
*Implementing Finite Impulse Response Filters on Quantum Computers* (`arXiv:2501.10166v1`).

## Main declarations

- `Papers.arxiv_2501_10166.classicalFirOutput`: discrete-time $d$-tap FIR filter convolution
  $y[n] = \sum_{i=0}^{d-1} p_i x[n-i]$ (`\eqref{filter-CD-difference-eqn}`).
- `Papers.arxiv_2501_10166.filterNorm`, `filterNorm_pos`, `filterNorm_pos_of_isFilterUnitary`,
  `filterNorm_ofReal`, `singleFilter_complex_norm_counterexample`: Euclidean $\ell^2$-norm
  $\sqrt{\sum_{i=0}^{d-1}\|p_i\|^2}$ of the tap vector, coincidence with $\sqrt{\sum p_i^2}$ on
  real taps, non-unitarity counterexample for complex taps under the un-conjugated formula, and
  strict positivity from unitarity.
- `Papers.arxiv_2501_10166.normalizedFilterRow`: normalized reversed tap row vector in
  $\mathbb{C}^{2^m}$ placing $p_{d-1-j} / \|p\|_2$ in coordinates $0 \le j < d$ and $0$ elsewhere.
- `Papers.arxiv_2501_10166.IsFilterUnitary`: specification of a $2^m \times 2^m$ unitary matrix
  $U \in U(2^m)$ whose $d$-th row (0-based index $d - 1$) equals `normalizedFilterRow` and whose
  last row and column equal the final standard basis vector.
- `Papers.arxiv_2501_10166.exists_isFilterUnitary`: constructive existence of a unitary filter
  realization $U \in U(2^m)$ for any nonzero $d$-tap vector $p$ and $2^m \ge d + 1$.
- `Papers.arxiv_2501_10166.quantumFilterOutputState`: unitary state evolution
  $|Y_n\rangle = U |X_n\rangle$ (`\eqref{qf-input-output-U}`) and unit-norm preservation
  (`isNormalizedState_quantumFilterOutputState`).
- `Papers.arxiv_2501_10166.quantumFilterOutputState_tap_entry`: extraction of the uniformly
  scaled FIR output $\frac{1}{\|p\|_2} \sum_{i=0}^{d-1} p_i x_{n-i}$ at the $d$-th coordinate of
  $|Y_n\rangle$.
- `Papers.arxiv_2501_10166.quantumFilterQubitOutputState`,
  `isNormalizedState_quantumFilterQubitOutputState`, `quantumFilterQubitOutputState_tap_entry`:
  multi-qubit register (`QuantumInformation.QubitSpace m`) bridge for unitary state evolution and
  tap extraction.
- `Papers.arxiv_2501_10166.basisProjector`, `expectationValue_basisProjector`,
  `measurementExpectation_quantumFilterOutputState`, `measurementExpectation_invariant`:
  projective measurement $\Pi_k = |k\rangle\langle k|$ on any finite index type, expectation value
  $\langle Y_n | \Pi_d | Y_n \rangle = \|\frac{1}{\|p\|_2} \sum_{i=0}^{d-1} p_i x_{n-i}\|^2$, and
  invariance under the choice of unitary completion.
- `Papers.arxiv_2501_10166.singleFilter_nonvacuity_witness`: unconditional non-degenerate
  joint-hypothesis witness.

## Source correspondence

- `FIR_on_QC.tex` (`arXiv:2501.10166v1`):
  - Multi-qubit register identification (lines 146, 215–245): `quantumFilterQubitOutputState`,
    `isNormalizedState_quantumFilterQubitOutputState`, `quantumFilterQubitOutputState_tap_entry`
  - Equation `\eqref{filter-CD-difference-eqn}` (lines 185–189): `classicalFirOutput`
  - Unitary Design (lines 196–212): `filterNorm`, `filterNorm_ofReal`,
    `singleFilter_complex_norm_counterexample`, `normalizedFilterRow`, `IsFilterUnitary`,
    `filterNorm_pos_of_isFilterUnitary`, `exists_isFilterUnitary`
  - Output State `\eqref{qf-input-output-U}` (lines 214–231): `quantumFilterOutputState`,
    `isNormalizedState_quantumFilterOutputState`, `quantumFilterOutputState_tap_entry`
  - Measurement $\Pi_d = |d\rangle\langle d|$ (lines 232–245): `basisProjector`,
    `expectationValue_basisProjector`, `measurementExpectation_quantumFilterOutputState`,
    `measurementExpectation_invariant`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_10166

open scoped BigOperators InnerProductSpace Matrix

/-- Classical $d$-tap finite impulse response (FIR) filter difference equation
$y[n] = \sum_{i=0}^{d-1} p_i x[n-i]$ (`\eqref{filter-CD-difference-eqn}`). -/
def classicalFirOutput (p x : ℕ → ℂ) (d n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range d, p i * x (n - i)

/-- Definitional unfolding of `classicalFirOutput`. -/
lemma classicalFirOutput_def (p x : ℕ → ℂ) (d n : ℕ) :
    classicalFirOutput p x d n = ∑ i ∈ Finset.range d, p i * x (n - i) :=
  rfl

/-- Euclidean $\ell^2$-norm $\sqrt{\sum_{i=0}^{d-1} \|p_i\|^2}$ of a $d$-tap filter vector. -/
noncomputable def filterNorm (p : ℕ → ℂ) (d : ℕ) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.range d, ‖p i‖ ^ 2)

/-- Definitional unfolding of `filterNorm`. -/
lemma filterNorm_def (p : ℕ → ℂ) (d : ℕ) :
    filterNorm p d = Real.sqrt (∑ i ∈ Finset.range d, ‖p i‖ ^ 2) :=
  rfl

/-- `filterNorm` is always nonnegative. -/
lemma filterNorm_nonneg (p : ℕ → ℂ) (d : ℕ) : 0 ≤ filterNorm p d :=
  Real.sqrt_nonneg _

/-- If at least one tap $p_i$ ($i < d$) is nonzero, then `filterNorm p d` is strictly positive. -/
lemma filterNorm_pos {p : ℕ → ℂ} {d : ℕ} (hp : ∃ i < d, p i ≠ 0) :
    0 < filterNorm p d := by
  obtain ⟨i, hi, hpi⟩ := hp
  rw [filterNorm_def, Real.sqrt_pos]
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_range.mpr hi, ?_⟩
  exact sq_pos_of_pos (norm_pos_iff.mpr hpi)

/-- For real-valued filter taps, `filterNorm` agrees with the Euclidean formula
$\sqrt{\sum_{i=0}^{d-1} p_i^2}$ written in `FIR_on_QC.tex:202`. -/
theorem filterNorm_ofReal (p : ℕ → ℝ) (d : ℕ) :
    filterNorm (fun i ↦ (p i : ℂ)) d = Real.sqrt (∑ i ∈ Finset.range d, p i ^ 2) := by
  rw [filterNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Counterexample for complex taps under the un-conjugated normalization formula
$\sqrt{\sum_{i=0}^{d-1} p_i^2}$ (`FIR_on_QC.tex:202`): for $p_0 = 2, p_1 = i$, one has
$\sum_{i=0}^{1} p_i^2 = 3$, while normalizing the reversed tap row by $\sqrt{3}$ gives squared
$\ell^2$-norm $5/3 \ne 1$ and therefore cannot extend to a unitary matrix, whereas `filterNorm`
yields unit norm via `exists_isFilterUnitary`. -/
theorem singleFilter_complex_norm_counterexample :
    let p : ℕ → ℂ := fun i ↦ if i = 0 then 2 else if i = 1 then Complex.I else 0
    (∑ i ∈ Finset.range 2, p i ^ 2) = 3 ∧
      ∑ j : Fin 4,
        ‖if j.1 < 2 then p (1 - j.1) / ((Real.sqrt 3 : ℝ) : ℂ) else 0‖ ^ 2 = 5 / 3 := by
  intro p
  constructor
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [p, ↓reduceIte, one_ne_zero, Complex.I_sq]
    norm_num
  · rw [Fin.sum_univ_four]
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h3 : (0 : ℝ) ≤ 3 := by norm_num
    simp only [p, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
      show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega,
      show ¬ (2 : ℕ) < 2 by omega, show ¬ (3 : ℕ) < 2 by omega, ↓reduceIte,
      Nat.sub_zero, Nat.sub_self, one_ne_zero, norm_zero, zero_pow two_ne_zero, add_zero,
      norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hsqrt_pos.le, div_pow, one_pow, Real.sq_sqrt h3]
    norm_num

/-- Normalized $d$-tap filter row vector in $\mathbb{C}^{2^m}$ (`FIR_on_QC.tex:196–208`),
containing $p_{d-1-j} / \|p\|_2$ in coordinates $0 \le j < d$ and $0$ in coordinates $j \ge d$. -/
noncomputable def normalizedFilterRow (p : ℕ → ℂ) (d m : ℕ) : Fin (2 ^ m) → ℂ :=
  fun j ↦ if j.1 < d then p (d - 1 - j.1) / ((filterNorm p d : ℝ) : ℂ) else 0

/-- Coordinate evaluation of `normalizedFilterRow` for $j < d$. -/
@[simp]
lemma normalizedFilterRow_apply_tap (p : ℕ → ℂ) (d m : ℕ) {j : Fin (2 ^ m)} (hj : j.1 < d) :
    normalizedFilterRow p d m j = p (d - 1 - j.1) / ((filterNorm p d : ℝ) : ℂ) := by
  simp [normalizedFilterRow, hj]

/-- Coordinate evaluation of `normalizedFilterRow` for $j \ge d$. -/
@[simp]
lemma normalizedFilterRow_apply_tail (p : ℕ → ℂ) (d m : ℕ) {j : Fin (2 ^ m)} (hj : d ≤ j.1) :
    normalizedFilterRow p d m j = 0 := by
  have hnot : ¬ j.1 < d := Nat.not_lt.mpr hj
  simp [normalizedFilterRow, hnot]

/-- A unitary matrix $U \in U(2^m)$ realizes the $d$-tap FIR filter $p$ if its $d$-th row
(0-based index $d - 1$) equals `normalizedFilterRow p d m` and its final row and column equal the
last standard basis vector (`FIR_on_QC.tex:199–208`). -/
def IsFilterUnitary (p : ℕ → ℂ) {d m : ℕ} (hd : 1 ≤ d) (hm : d + 1 ≤ 2 ^ m)
    (U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ) : Prop :=
  let rowIdx : Fin (2 ^ m) := ⟨d - 1, by omega⟩
  let lastIdx : Fin (2 ^ m) := ⟨2 ^ m - 1, by omega⟩
  (∀ j : Fin (2 ^ m), (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) rowIdx j =
      normalizedFilterRow p d m j) ∧
  (∀ j : Fin (2 ^ m), (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) lastIdx j =
      if j = lastIdx then 1 else 0) ∧
  (∀ i : Fin (2 ^ m), (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) i lastIdx =
      if i = lastIdx then 1 else 0)

/-- Any filter realizing a unitary $U \in U(2^m)$ via `IsFilterUnitary` must have at least one
nonzero tap and hence strictly positive $\ell^2$-norm. -/
theorem filterNorm_pos_of_isFilterUnitary {p : ℕ → ℂ} {d m : ℕ} {hd : 1 ≤ d}
    {hm : d + 1 ≤ 2 ^ m} {U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ}
    (hU : IsFilterUnitary p hd hm U) :
    (∃ i < d, p i ≠ 0) ∧ 0 < filterNorm p d := by
  have hp : ∃ i < d, p i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hrow_zero : ∀ j : Fin (2 ^ m), normalizedFilterRow p d m j = 0 := by
      intro j
      by_cases hj : j.1 < d
      · rw [normalizedFilterRow_apply_tap p d m hj, hzero (d - 1 - j.1) (by omega), zero_div]
      · exact normalizedFilterRow_apply_tail p d m (Nat.not_lt.mp hj)
    let rowIdx : Fin (2 ^ m) := ⟨d - 1, by omega⟩
    have hunit := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) rowIdx) rowIdx
    simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte] at hunit
    have hsum_zero :
        ∑ j : Fin (2 ^ m), (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) rowIdx j *
            (star (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) j rowIdx = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hU.1 j, hrow_zero j, zero_mul]
    rw [hsum_zero] at hunit
    exact zero_ne_one hunit
  exact ⟨hp, filterNorm_pos hp⟩

/-- Constructive existence (`FIR_on_QC.tex:196–211`): for any $d \ge 1$, $2^m \ge d + 1$, and
nonzero $d$-tap filter $p$, there exists a unitary matrix $U \in U(2^m)$ realizing $p$. -/
theorem exists_isFilterUnitary {p : ℕ → ℂ} {d m : ℕ} (hd : 1 ≤ d) (hm : d + 1 ≤ 2 ^ m)
    (hp : ∃ i < d, p i ≠ 0) :
    ∃ U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ, IsFilterUnitary p hd hm U := by
  classical
  have hnorm_pos : 0 < filterNorm p d := filterNorm_pos hp
  let rowIdx : Fin (2 ^ m) := ⟨d - 1, by omega⟩
  let lastIdx : Fin (2 ^ m) := ⟨2 ^ m - 1, by omega⟩
  have hne_idx : rowIdx ≠ lastIdx := by
    intro h
    have : d - 1 = 2 ^ m - 1 := congrArg Fin.val h
    omega
  let u₁ : EuclideanSpace ℂ (Fin (2 ^ m)) :=
    WithLp.toLp 2 fun j ↦ star (normalizedFilterRow p d m j)
  let u₂ : EuclideanSpace ℂ (Fin (2 ^ m)) :=
    EuclideanSpace.single lastIdx 1
  have hu₁_last : u₁.ofLp lastIdx = 0 := by
    have hge : d ≤ lastIdx.1 := by dsimp [lastIdx]; omega
    simp [u₁, normalizedFilterRow_apply_tail p d m hge]
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin (2 ^ m), ‖u₁.ofLp j‖ ^ 2 = 1 := by
      have hsplit : ∑ j : Fin (2 ^ m), ‖u₁.ofLp j‖ ^ 2 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m) ↦ j.1 < d), ‖u₁.ofLp j‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 ^ m) ↦ j.1 < d)]
        suffices hzero :
            ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m) ↦ ¬ j.1 < d), ‖u₁.ofLp j‖ ^ 2 = 0 by
          rw [hzero, add_zero]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        simp [u₁, normalizedFilterRow_apply_tail p d m hj]
      rw [hsplit]
      have htap : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m) ↦ j.1 < d), ‖u₁.ofLp j‖ ^ 2) =
          (∑ i ∈ Finset.range d, ‖p i‖ ^ 2) / filterNorm p d ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_nbij' (fun j : Fin (2 ^ m) ↦ d - 1 - j.1)
          (fun i : ℕ ↦ ⟨d - 1 - i, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (by omega)
        · intro i hi
          rw [Finset.mem_range] at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          ext; dsimp; omega
        · intro i hi
          rw [Finset.mem_range] at hi
          dsimp; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [u₁, normalizedFilterRow_apply_tap p d m hj, norm_star, norm_div,
            Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_pow]
      rw [htap, filterNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact div_self (by
        have hsq : 0 < filterNorm p d ^ 2 := sq_pos_of_pos hnorm_pos
        rw [filterNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
        exact hsq.ne')
    rw [hsum, Real.sqrt_one]
  have horth_12 : inner ℂ u₁ u₂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u₂, dotProduct, hu₁_last]
  let seed : Fin (2 ^ m) → EuclideanSpace ℂ (Fin (2 ^ m)) :=
    fun i ↦ if i = rowIdx then u₁ else if i = lastIdx then u₂ else 0
  let s : Set (Fin (2 ^ m)) := {rowIdx, lastIdx}
  have horth_seed : Orthonormal ℂ (s.domRestrict seed) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp [seed, hu₁_norm]
    · simp [seed, hne_idx, hne_idx.symm, horth_12]
    · have horth_21 : inner ℂ u₂ u₁ = 0 := by
        rw [← inner_conj_symm, horth_12, map_zero]
      simp [seed, hne_idx.symm, horth_21]
    · simp [seed, hne_idx.symm, u₂]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin (2 ^ m))) =
      Fintype.card (Fin (2 ^ m)) := by
    simp
  obtain ⟨b, hb⟩ := horth_seed.exists_orthonormalBasis_extension_of_card_eq hcard
  let Umat : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
    Matrix.of fun i j ↦ star ((b i).ofLp j)
  have hU_unitary : Umat ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i k
    simp only [Umat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hinner : inner ℂ (b i) (b k) = if i = k then 1 else 0 := by
      have ho := b.orthonormal
      rw [orthonormal_iff_ite] at ho
      exact ho i k
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
    simpa [Matrix.conjTranspose_apply, star_star, mul_comm] using hinner
  have hrow_eq : ∀ j : Fin (2 ^ m), Umat rowIdx j = normalizedFilterRow p d m j := by
    intro j
    have hb1 : b rowIdx = u₁ := by
      simpa [seed] using hb rowIdx (by simp [s])
    simp [Umat, hb1, u₁]
  have hlast_row : ∀ j : Fin (2 ^ m), Umat lastIdx j = if j = lastIdx then 1 else 0 := by
    intro j
    have hb2 : b lastIdx = u₂ := by
      simpa [seed, hne_idx.symm] using hb lastIdx (by simp [s])
    simp only [Umat, Matrix.of_apply, hb2, u₂]
    by_cases hj : j = lastIdx
    · subst hj
      simp
    · simp [hj]
  have hlast_col : ∀ i : Fin (2 ^ m), Umat i lastIdx = if i = lastIdx then 1 else 0 := by
    intro i
    by_cases hi : i = lastIdx
    · subst hi
      simpa using hlast_row lastIdx
    · simp only [hi, ↓reduceIte]
      have hcol_norm : ∑ r : Fin (2 ^ m), ‖Umat r lastIdx‖ ^ 2 = 1 := by
        have hmul :=
          congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU_unitary) lastIdx) lastIdx
        simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte] at hmul
        have hre := congrArg Complex.re hmul
        rw [Complex.re_sum, Complex.one_re] at hre
        have hsq : ∀ r : Fin (2 ^ m),
            ((star Umat) lastIdx r * Umat r lastIdx).re = ‖Umat r lastIdx‖ ^ 2 := by
          intro r
          have hc : star Umat lastIdx r = star (Umat r lastIdx) := rfl
          rw [hc, Complex.star_def, Complex.conj_mul']
          simp only [← Complex.ofReal_pow, Complex.ofReal_re]
        simp_rw [hsq] at hre
        exact hre
      have hsplit_col : ∑ r : Fin (2 ^ m), ‖Umat r lastIdx‖ ^ 2 =
          ‖Umat lastIdx lastIdx‖ ^ 2 +
            ∑ r ∈ Finset.univ.erase lastIdx, ‖Umat r lastIdx‖ ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastIdx)]
      have hlast_one : ‖Umat lastIdx lastIdx‖ ^ 2 = 1 := by
        rw [hlast_row lastIdx]
        simp
      have herase_zero : ∑ r ∈ Finset.univ.erase lastIdx, ‖Umat r lastIdx‖ ^ 2 = 0 := by
        linarith
      have hi_mem : i ∈ Finset.univ.erase lastIdx := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hterm_zero : ‖Umat i lastIdx‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp herase_zero i hi_mem
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm_zero)
  exact ⟨⟨Umat, hU_unitary⟩, hrow_eq, hlast_row, hlast_col⟩

/-- Quantum output state $|Y_n\rangle = U |X_n\rangle \in \mathbb{C}^{2^m}$ obtained by applying
a filter unitary $U \in U(2^m)$ to the encoded input state $|X_n\rangle$
(`\eqref{qf-input-output-U}`). -/
noncomputable def quantumFilterOutputState {m : ℕ} (U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ m))) : EuclideanSpace ℂ (Fin (2 ^ m)) :=
  WithLp.toLp 2 ((U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ).mulVec ψ.ofLp)

/-- Coordinate evaluation of `quantumFilterOutputState`. -/
@[simp]
lemma quantumFilterOutputState_apply {m : ℕ} (U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ)
    (ψ : EuclideanSpace ℂ (Fin (2 ^ m))) (i : Fin (2 ^ m)) :
    (quantumFilterOutputState U ψ).ofLp i =
      ∑ j : Fin (2 ^ m), (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) i j * ψ.ofLp j :=
  rfl

/-- Applying a unitary filter matrix $U \in U(2^m)$ preserves state normalization: if
$|X_n\rangle$ is a normalized state, then $|Y_n\rangle = U |X_n\rangle$ is also normalized. -/
theorem isNormalizedState_quantumFilterOutputState {m : ℕ}
    (U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ)
    {ψ : EuclideanSpace ℂ (Fin (2 ^ m))} (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.IsNormalizedState (quantumFilterOutputState U ψ) :=
  isNormalizedState_unitary_mulVec U hψ

/-- Main output-amplitude theorem (`FIR_on_QC.tex:220–231`): for a causal window ($n \ge d - 1$)
with squared $\ell^2$-energy $\le 1$ and any unitary $U$ satisfying `IsFilterUnitary p hd hm U`, the
output state $|Y_n\rangle = U |X_n\rangle$ is normalized, all tap offsets $i < d$ are causal
($i \le n$), and the $d$-th entry (0-based index $d - 1$) equals the uniformly scaled FIR filter
output $\frac{1}{\|p\|_2} \sum_{i=0}^{d-1} p_i x_{n-i}$. -/
theorem quantumFilterOutputState_tap_entry {p x : ℕ → ℂ} {d m n : ℕ}
    (hd : 1 ≤ d) (hm : d + 1 ≤ 2 ^ m) (hnorm : signalWindowNormSq x d n ≤ 1) (hn : d - 1 ≤ n)
    {U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ} (hU : IsFilterUnitary p hd hm U) :
    QuantumInformation.IsNormalizedState (quantumFilterOutputState U (encodeSignalState x d m n)) ∧
      (∀ i < d, i ≤ n) ∧
      (quantumFilterOutputState U (encodeSignalState x d m n)).ofLp ⟨d - 1, by omega⟩ =
        classicalFirOutput p x d n / ((filterNorm p d : ℝ) : ℂ) := by
  refine ⟨isNormalizedState_quantumFilterOutputState U
    (isNormalizedState_encodeSignalState hm hnorm), fun i hi ↦ by omega, ?_⟩
  rw [quantumFilterOutputState_apply]
  have hrow : ∀ j : Fin (2 ^ m),
      (U : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) ⟨d - 1, by omega⟩ j =
        normalizedFilterRow p d m j :=
    hU.1
  simp_rw [hrow]
  have hsplit : ∑ j : Fin (2 ^ m),
      normalizedFilterRow p d m j * (encodeSignalState x d m n).ofLp j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m) ↦ j.1 < d),
        normalizedFilterRow p d m j * (encodeSignalState x d m n).ofLp j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 ^ m) ↦ j.1 < d)]
    suffices hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m) ↦ ¬ j.1 < d),
        normalizedFilterRow p d m j * (encodeSignalState x d m n).ofLp j = 0 by
      rw [hzero, add_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    simp [normalizedFilterRow_apply_tail p d m hj]
  rw [hsplit, classicalFirOutput_def, Finset.sum_div]
  refine Finset.sum_nbij' (fun j : Fin (2 ^ m) ↦ d - 1 - j.1)
    (fun i : ℕ ↦ ⟨d - 1 - i, by omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_range.mpr (by omega)
  · intro i hi
    rw [Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    ext; dsimp; omega
  · intro i hi
    rw [Finset.mem_range] at hi
    dsimp; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [normalizedFilterRow_apply_tap p d m hj, encodeSignalState_apply_tap x d m n hj,
      div_mul_eq_mul_div]

/-- Multi-qubit register output state in `QuantumInformation.QubitSpace m` obtained by transporting
`quantumFilterOutputState` across `qubitSpaceEquiv m` (`FIR_on_QC.tex:146, 215–245`). -/
noncomputable def quantumFilterQubitOutputState {m : ℕ}
    (U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ) (ψ : QuantumInformation.QubitSpace m) :
    QuantumInformation.QubitSpace m :=
  (qubitSpaceEquiv m).symm (quantumFilterOutputState U (qubitSpaceEquiv m ψ))

/-- Definitional unfolding of `quantumFilterQubitOutputState`. -/
lemma quantumFilterQubitOutputState_def {m : ℕ} (U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ)
    (ψ : QuantumInformation.QubitSpace m) :
    quantumFilterQubitOutputState U ψ =
      (qubitSpaceEquiv m).symm (quantumFilterOutputState U (qubitSpaceEquiv m ψ)) :=
  rfl

/-- Applying `quantumFilterQubitOutputState U` preserves normalized states in
`QuantumInformation.QubitSpace m`. -/
theorem isNormalizedState_quantumFilterQubitOutputState {m : ℕ}
    (U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ) {ψ : QuantumInformation.QubitSpace m}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.IsNormalizedState (quantumFilterQubitOutputState U ψ) :=
  (isNormalizedState_quantumFilterOutputState U
    (hψ.map_linearIsometryEquiv (qubitSpaceEquiv m))).map_linearIsometryEquiv
      (qubitSpaceEquiv m).symm

/-- Multi-qubit register output-amplitude theorem (`FIR_on_QC.tex:146, 215–245`): on
`QuantumInformation.QubitSpace m`, applying a filter unitary $U$ to `encodeQubitState x d m n`
preserves normalization and produces the scaled FIR output at computational-basis index $d - 1$. -/
theorem quantumFilterQubitOutputState_tap_entry {p x : ℕ → ℂ} {d m n : ℕ}
    (hd : 1 ≤ d) (hm : d + 1 ≤ 2 ^ m) (hnorm : signalWindowNormSq x d n ≤ 1) (hn : d - 1 ≤ n)
    {U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ} (hU : IsFilterUnitary p hd hm U) :
    QuantumInformation.IsNormalizedState
        (quantumFilterQubitOutputState U (encodeQubitState x d m n)) ∧
      (qubitSpaceEquiv m (quantumFilterQubitOutputState U (encodeQubitState x d m n))).ofLp
          ⟨d - 1, by omega⟩ =
        classicalFirOutput p x d n / ((filterNorm p d : ℝ) : ℂ) := by
  refine ⟨isNormalizedState_quantumFilterQubitOutputState U
    (isNormalizedState_encodeQubitState hm hnorm), ?_⟩
  rw [quantumFilterQubitOutputState_def, encodeQubitState_def,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  exact (quantumFilterOutputState_tap_entry hd hm hnorm hn hU).2.2

/-- Computational-basis rank-one projector $\Pi_k = |k\rangle\langle k|$
(`FIR_on_QC.tex:233–242`). -/
def basisProjector {ι : Type*} [DecidableEq ι] (k : ι) : Matrix ι ι ℂ :=
  Matrix.single k k 1

/-- Definitional unfolding of `basisProjector`. -/
lemma basisProjector_def {ι : Type*} [DecidableEq ι] (k : ι) :
    basisProjector k = Matrix.single k k 1 :=
  rfl

/-- Entrywise evaluation of `basisProjector`. -/
@[simp]
lemma basisProjector_apply {ι : Type*} [DecidableEq ι] (k i j : ι) :
    basisProjector k i j = if i = k ∧ j = k then 1 else 0 := by
  simp [basisProjector_def, Matrix.single_apply, eq_comm]

/-- Expectation value of the rank-one basis projector $\Pi_k = |k\rangle\langle k|$ on any state
vector $\psi \in \mathbb{C}^{\iota}$: $\langle \psi | \Pi_k | \psi \rangle = \|\psi_k\|^2$. -/
theorem expectationValue_basisProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (ψ : EuclideanSpace ℂ ι) :
    QuantumInformation.expectationValue (Matrix.toEuclideanLin (basisProjector k)) ψ =
      ‖ψ.ofLp k‖ ^ 2 := by
  rw [QuantumInformation.expectationValue_apply, EuclideanSpace.inner_eq_star_dotProduct]
  have hmul : (Matrix.toEuclideanLin (basisProjector k) ψ).ofLp = Pi.single k (ψ.ofLp k) := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      basisProjector_apply]
    by_cases hi : i = k <;> simp [hi]
  rw [hmul, single_dotProduct]
  change (ψ.ofLp k * star (ψ.ofLp k)).re = _
  rw [Complex.star_def, Complex.mul_conj']
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Projective measurement expectation (`FIR_on_QC.tex:243–245`): for a normalized causal input
state ($n \ge d - 1$, energy $\le 1$), measuring $|Y_n\rangle = U |X_n\rangle$ with
$\Pi_d = |d\rangle\langle d|$ (0-based index $d - 1$) yields
$\langle Y_n | \Pi_d | Y_n \rangle = \|\frac{1}{\|p\|_2} \sum_{i=0}^{d-1} p_i x_{n-i}\|^2$. -/
theorem measurementExpectation_quantumFilterOutputState {p x : ℕ → ℂ} {d m n : ℕ}
    (hd : 1 ≤ d) (hm : d + 1 ≤ 2 ^ m) (hnorm : signalWindowNormSq x d n ≤ 1) (hn : d - 1 ≤ n)
    {U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ} (hU : IsFilterUnitary p hd hm U) :
    QuantumInformation.expectationValue
        (Matrix.toEuclideanLin (basisProjector (⟨d - 1, by omega⟩ : Fin (2 ^ m))))
        (quantumFilterOutputState U (encodeSignalState x d m n)) =
      ‖classicalFirOutput p x d n / ((filterNorm p d : ℝ) : ℂ)‖ ^ 2 := by
  rw [expectationValue_basisProjector,
    (quantumFilterOutputState_tap_entry hd hm hnorm hn hU).2.2]

/-- Invariance of the measurement outcome across unitary completions (`FIR_on_QC.tex:210–212`):
any two unitaries $U, V \in U(2^m)$ sharing the $d$-th normalized filter row produce identical
$\Pi_d$-measurement expectations on a normalized causal state $|X_n\rangle$. -/
theorem measurementExpectation_invariant {p x : ℕ → ℂ} {d m n : ℕ}
    (hd : 1 ≤ d) (hm : d + 1 ≤ 2 ^ m) (hnorm : signalWindowNormSq x d n ≤ 1) (hn : d - 1 ≤ n)
    {U V : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ}
    (hU : IsFilterUnitary p hd hm U) (hV : IsFilterUnitary p hd hm V) :
    let rowIdx : Fin (2 ^ m) := ⟨d - 1, by omega⟩
    QuantumInformation.expectationValue (Matrix.toEuclideanLin (basisProjector rowIdx))
        (quantumFilterOutputState U (encodeSignalState x d m n)) =
      QuantumInformation.expectationValue (Matrix.toEuclideanLin (basisProjector rowIdx))
        (quantumFilterOutputState V (encodeSignalState x d m n)) := by
  dsimp only
  rw [measurementExpectation_quantumFilterOutputState hd hm hnorm hn hU,
    measurementExpectation_quantumFilterOutputState hd hm hnorm hn hV]

/-- Unconditional non-degenerate joint-hypothesis witness: for complex taps $p_0 = 1 + i$,
$p_1 = 1 - i$, complex signal $x_3 = 1/2$, $x_2 = i/2$, $d = 2$, $m = 2$, and $n = 3$, there
exists a realizing filter unitary $U \in U(4)$ with normalized output state, strictly nonzero
target tap amplitude, and strictly positive projective measurement expectation. -/
theorem singleFilter_nonvacuity_witness :
    let d : ℕ := 2
    let m : ℕ := 2
    let n : ℕ := 3
    let p : ℕ → ℂ := fun i ↦
      if i = 0 then (1 : ℂ) + Complex.I else if i = 1 then (1 : ℂ) - Complex.I else 0
    let x : ℕ → ℂ := fun k ↦
      if k = 3 then (1 / 2 : ℂ) else if k = 2 then (1 / 2 : ℂ) * Complex.I else 0
    ∃ (hd : 1 ≤ d) (hm : d + 1 ≤ 2 ^ m) (U : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ),
      0 < filterNorm p d ∧
        signalWindowNormSq x d n ≤ 1 ∧
        d - 1 ≤ n ∧
        IsFilterUnitary p hd hm U ∧
        QuantumInformation.IsNormalizedState
          (quantumFilterOutputState U (encodeSignalState x d m n)) ∧
        (quantumFilterOutputState U (encodeSignalState x d m n)).ofLp ⟨d - 1, by omega⟩ ≠ 0 ∧
        0 < QuantumInformation.expectationValue
          (Matrix.toEuclideanLin (basisProjector (⟨d - 1, by omega⟩ : Fin (2 ^ m))))
          (quantumFilterOutputState U (encodeSignalState x d m n)) := by
  intro d m n p x
  have hd : 1 ≤ d := by omega
  have hm : d + 1 ≤ 2 ^ m := by norm_num [d, m]
  have hn : d - 1 ≤ n := by omega
  have hp0 : p 0 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [p] at hre
  have hp : ∃ i < d, p i ≠ 0 := ⟨0, by omega, hp0⟩
  have hfn_pos : 0 < filterNorm p d := filterNorm_pos hp
  have hnorm : signalWindowNormSq x d n ≤ 1 := by
    rw [signalWindowNormSq_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [x, n, Nat.sub_zero, show (3 : ℕ) - 1 = 2 by omega, ↓reduceIte,
      show (2 : ℕ) ≠ 3 by omega, norm_mul, Complex.norm_I, mul_one, norm_div, norm_one,
      Complex.norm_ofNat]
    norm_num
  obtain ⟨U, hU⟩ := exists_isFilterUnitary hd hm hp
  have htap := quantumFilterOutputState_tap_entry hd hm hnorm hn hU
  have hfir_ne : classicalFirOutput p x d n ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    rw [classicalFirOutput_def, Finset.sum_range_succ, Finset.sum_range_one] at hre
    simp only [p, x, n, Nat.sub_zero, show (3 : ℕ) - 1 = 2 by omega, ↓reduceIte,
      one_ne_zero, show (2 : ℕ) ≠ 3 by omega, Complex.add_re, Complex.mul_re,
      Complex.sub_re, Complex.one_re, Complex.I_re, Complex.one_im, Complex.I_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_im, Complex.add_im,
      Complex.zero_re] at hre
    norm_num at hre
  have hamp_ne :
      (quantumFilterOutputState U (encodeSignalState x d m n)).ofLp ⟨d - 1, by omega⟩ ≠ 0 := by
    rw [htap.2.2]
    exact div_ne_zero hfir_ne (Complex.ofReal_ne_zero.mpr hfn_pos.ne')
  have hexp_pos :
      0 < QuantumInformation.expectationValue
        (Matrix.toEuclideanLin (basisProjector (⟨d - 1, by omega⟩ : Fin (2 ^ m))))
        (quantumFilterOutputState U (encodeSignalState x d m n)) := by
    rw [expectationValue_basisProjector]
    exact sq_pos_of_pos (norm_pos_iff.mpr hamp_ne)
  exact ⟨hd, hm, U, hfn_pos, hnorm, hn, hU, htap.1, hamp_ne, hexp_pos⟩

end Papers.arxiv_2501_10166
