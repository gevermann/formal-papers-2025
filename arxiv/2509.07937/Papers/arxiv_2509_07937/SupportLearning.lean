module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Savar D. Sinha, Yu Tong, "Improved
   Hamiltonian learning and sparsity testing through Bell sampling", arXiv:2509.07937,
   https://arxiv.org/abs/2509.07937. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07937.CoeffLearning
public import Papers.arxiv_2509_07937.EmptinessTesting
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Support Learning (`Section 4`: Lemma 1 and Algorithm 3)

This module formalizes the support-learning half of Section 4 of S. D. Sinha and Y. Tong,
*Improved Hamiltonian learning and sparsity testing through Bell sampling* (`arXiv:2509.07937`,
`main.tex:439-464, 535-559`), together with the orthogonal-projection Bell amplitude perturbation
bound shared with Section 5 (`main.tex:641-645`).

## Main definitions

* `Papers.arxiv_2509_07937.sparseLearnRounds`, `supportLearnTime`, `supportLearnTrotterSteps`,
  `sparseLearnSamplesPerRound`, `sparseLearnNonIdCap`: parameter schedules for Algorithm 3
  (`alg:intol_sparse_learn_i`) and Algorithm 5 (`alg:intol_sparse_learn`).
* `Papers.arxiv_2509_07937.supportLearnPMF`: Algorithm 3 (`𝒜^I`, `alg:intol_sparse_learn_i`),
  discovering Pauli support terms in bucket `𝔖_j` via Bell sampling on a Trotterized residual
  evolution.

## Main results

* `Papers.arxiv_2509_07937.abs_sqrt_nonId_sub_le_normFrob`: orthogonal-projection amplitude
  perturbation bound `|√(1 - Pr_{U'}[I]) - √(1 - Pr_U[I])| ≤ ‖U' - U‖_F`.
* `Papers.arxiv_2509_07937.sparse_norm_bounds`: simultaneous `‖·‖_F`, `‖·‖_{P,1}`, `‖·‖_{P,∞}`,
  and `‖·‖₂` bounds for `M`-sparse operators.
* `Papers.arxiv_2509_07937.lem_learning_sample`: Lemma 1 (`lem:learning_sample`,
  `main.tex:535-559`), multiplicative Chernoff bound on non-identity Bell samples per round.
* `Papers.arxiv_2509_07937.supportLearnPMF_correct`: joint failure-probability bound on support
  discovery and non-identity sample count cap for Algorithm 3.
-/

public section

namespace Papers.arxiv_2509_07937

open Matrix Finset Real Set

/-! ### Orthogonal-projection amplitude perturbation bound (Sections 4 & 5) -/

/-- Orthogonal-projection amplitude perturbation bound (`main.tex:641-645`):
for any two `n`-qubit unitaries `U, U'`, the square root of the non-identity Bell-sampling
probability changes by at most `‖U' - U‖_F`. -/
theorem abs_sqrt_nonId_sub_le_normFrob {n : ℕ}
    {U U' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU' : U' ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    |Real.sqrt (1 - (bellSamplingPMF U' hU' 0).toReal) -
      Real.sqrt (1 - (bellSamplingPMF U hU 0).toReal)| ≤ normFrob (U' - U) := by
  let vec (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : EuclideanSpace ℂ (PauliIdx n) :=
    WithLp.toLp 2 fun x : PauliIdx n ↦ if x = 0 then (0 : ℂ) else pauliCoeff W x
  have hnorm_vec (W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      (hW : W ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      ‖vec W‖ = Real.sqrt (1 - (bellSamplingPMF W hW 0).toReal) := by
    have hsq : ‖vec W‖ ^ 2 = 1 - (bellSamplingPMF W hW 0).toReal := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum1 : ∑ x : PauliIdx n, ‖pauliCoeff W x‖ ^ 2 = 1 := by
        rw [← normFrob_sq_eq_sum_pauliCoeff, normFrob_of_unitary hW, one_pow]
      have h0 : (bellSamplingPMF W hW 0).toReal = ‖pauliCoeff W 0‖ ^ 2 :=
        bellSamplingPMF_toReal W hW 0
      have hadd := Finset.add_sum_erase Finset.univ (fun x : PauliIdx n ↦ ‖pauliCoeff W x‖ ^ 2)
        (Finset.mem_univ (0 : PauliIdx n))
      have hvec_add := Finset.add_sum_erase Finset.univ
        (fun x : PauliIdx n ↦ ‖(vec W).ofLp x‖ ^ 2) (Finset.mem_univ (0 : PauliIdx n))
      have hvec0 : ‖(vec W).ofLp 0‖ ^ 2 = 0 := by simp [vec]
      have hvecerase : ∑ x ∈ Finset.univ.erase (0 : PauliIdx n), ‖(vec W).ofLp x‖ ^ 2 =
          ∑ x ∈ Finset.univ.erase (0 : PauliIdx n), ‖pauliCoeff W x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ 0 := (Finset.mem_erase.mp hx).1
        simp [vec, hne]
      rw [h0]
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (vec W)), hsq]
  have hdiff : ‖vec U' - vec U‖ ≤ normFrob (U' - U) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, normFrob_eq_sqrt_sum_pauliCoeff]
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x = 0
    · subst hx; simp [vec]
    · simp only [vec, WithLp.ofLp_sub, Pi.sub_apply, hx, ↓reduceIte, ← pauliCoeff_sub]
      exact le_rfl
  rw [← hnorm_vec U' hU', ← hnorm_vec U hU]
  exact (abs_norm_sub_norm_le (vec U') (vec U)).trans hdiff

/-- Single-index Pauli amplitude perturbation bound:
`|‖(U')_x‖ - ‖U_x‖| ≤ ‖U' - U‖_F`. -/
theorem abs_norm_pauliCoeff_sub_le_normFrob {n : ℕ}
    (U U' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : PauliIdx n) :
    |‖pauliCoeff U' x‖ - ‖pauliCoeff U x‖| ≤ normFrob (U' - U) := by
  calc |‖pauliCoeff U' x‖ - ‖pauliCoeff U x‖|
      ≤ ‖pauliCoeff U' x - pauliCoeff U x‖ := abs_norm_sub_norm_le _ _
    _ = ‖pauliCoeff (U' - U) x‖ := by rw [← pauliCoeff_sub]
    _ ≤ normFrob (U' - U) := norm_pauliCoeff_le_normFrob (U' - U) x

/-! ### Sparse norm bounds and Lemma 1 (`lem:learning_sample`, `main.tex:535-559`) -/

/-- If `A` has support of size `≤ M` and all Pauli coefficients bounded in norm by `B ≥ 0`, then
`‖A‖_F ≤ √M · B`, `‖A‖_{P,1} ≤ M · B`, `‖A‖_{P,∞} ≤ B`, and `‖A‖₂ ≤ M · B`. -/
theorem sparse_norm_bounds {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} {M : ℕ}
    (hSp : IsMSparse M A) {B : ℝ} (hB : 0 ≤ B) (hcoeff : ∀ x : PauliIdx n, ‖pauliCoeff A x‖ ≤ B) :
    normFrob A ≤ Real.sqrt (M : ℝ) * B ∧
      pauliL1Norm A ≤ (M : ℝ) * B ∧
      pauliLInfNorm A ≤ B ∧
      specNorm A ≤ (M : ℝ) * B := by
  have hcard : ((pauliSupport A).card : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (isMSparse_iff.mp hSp)
  have hL1 : pauliL1Norm A ≤ (M : ℝ) * B := by
    rw [pauliL1Norm_eq_sum]
    have hsplit : ∑ x : PauliIdx n, ‖pauliCoeff A x‖ =
        ∑ x ∈ pauliSupport A, ‖pauliCoeff A x‖ := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
      rw [mem_pauliSupport_iff, not_not] at hx
      simp [hx]
    rw [hsplit]
    calc ∑ x ∈ pauliSupport A, ‖pauliCoeff A x‖
        ≤ ∑ _x ∈ pauliSupport A, B := Finset.sum_le_sum fun x _ ↦ hcoeff x
      _ = ((pauliSupport A).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * B := mul_le_mul_of_nonneg_right hcard hB
  have hFrob : normFrob A ≤ Real.sqrt (M : ℝ) * B := by
    rw [normFrob_eq_sqrt_sum_pauliCoeff]
    have hsplit : ∑ x : PauliIdx n, ‖pauliCoeff A x‖ ^ 2 =
        ∑ x ∈ pauliSupport A, ‖pauliCoeff A x‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
      rw [mem_pauliSupport_iff, not_not] at hx
      simp [hx]
    rw [hsplit]
    have hsum_le : ∑ x ∈ pauliSupport A, ‖pauliCoeff A x‖ ^ 2 ≤ (M : ℝ) * B ^ 2 := by
      calc ∑ x ∈ pauliSupport A, ‖pauliCoeff A x‖ ^ 2
          ≤ ∑ _x ∈ pauliSupport A, B ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoeff x) 2
        _ = ((pauliSupport A).card : ℝ) * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * B ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg B)
    calc Real.sqrt (∑ x ∈ pauliSupport A, ‖pauliCoeff A x‖ ^ 2)
        ≤ Real.sqrt ((M : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt (M : ℝ) * Real.sqrt (B ^ 2) := Real.sqrt_mul (Nat.cast_nonneg M) _
      _ = Real.sqrt (M : ℝ) * B := by rw [Real.sqrt_sq hB]
  have hInf : pauliLInfNorm A ≤ B := pauliLInfNorm_le hcoeff
  have hSpec : specNorm A ≤ (M : ℝ) * B := by
    rw [pauliL1Norm_eq_sum] at hL1
    exact (specNorm_le_sum_norm_pauliCoeff A).trans hL1
  exact ⟨hFrob, hL1, hInf, hSpec⟩

/-- **Lemma 1 (Non-Identity Sampling Complexity)** (`lem:learning_sample`, `main.tex:535-559`):
for a traceless Hermitian residual Hamiltonian `H̃_j = 2^j (H - Ĥ_j)` with `‖H̃_j‖_F ≤ √M`
(in particular whenever `H` is `M`-sparse, `supp Ĥ_j ⊆ supp H`, all coefficients above `2^{-j}`
are learned within `ε ≤ 2^{-j}`, and all others have `|μ_x - μ̂_x| ≤ 2^{-j}`), performing `N`
independent Bell samples on `exp(-i H̃_j t)` at `t = c_t / M` yields at least
`α · N · c_t² / M` non-identity outcomes with probability at most
`exp(-(α - 1)² (N c_t² / M) / (1 + α))` for every `α > 1`. -/
theorem lem_learning_sample {n : ℕ}
    {Htilde : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : Htilde.IsHermitian) (hTr : Htilde.trace = 0)
    {M N : ℕ} (hM : 0 < M) (hFrob : normFrob Htilde ≤ Real.sqrt (M : ℝ))
    (c_t : ℝ) {α : ℝ} (hα : 1 < α) :
    let t := c_t / (M : ℝ)
    let U := timeEvol Htilde t
    let hU := timeEvol_mem_unitaryGroup hH t
    let μ := (N : ℝ) * (c_t ^ 2 / (M : ℝ))
    ((Cslib.Probability.PMF.pi (fun _ : Fin N ↦ bellSamplingPMF U hU)).toOuterMeasure
      {ω : Fin N → PauliIdx n |
        α * μ ≤ ∑ i : Fin N, if decide (ω i ≠ 0) then (1 : ℝ) else 0}).toReal ≤
      Real.exp (-((α - 1) ^ 2 * μ / (1 + α))) := by
  intro t U hU μ
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlow := (thm_identity_bounds_lower hH hTr t).2
  have hnonId : 1 - (bellSamplingPMF U hU 0).toReal ≤ c_t ^ 2 / (M : ℝ) := by
    have hsq : normFrob Htilde ^ 2 ≤ (M : ℝ) := by
      have h1 := pow_le_pow_left₀ (normFrob_nonneg Htilde) hFrob 2
      rwa [Real.sq_sqrt hMpos.le] at h1
    have hmul : normFrob Htilde ^ 2 * t ^ 2 ≤ (M : ℝ) * t ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
    have ht_eq : (M : ℝ) * t ^ 2 = c_t ^ 2 / (M : ℝ) := by
      dsimp only [t]; field_simp [hMpos.ne']
    linarith
  let score : Fin N → PauliIdx n → ℝ := fun _ x ↦ if decide (x ≠ 0) then (1 : ℝ) else 0
  have hscore : ∀ (i : Fin N) (x : PauliIdx n),
      x ∈ (bellSamplingPMF U hU).support → score i x ∈ Set.Icc (0 : ℝ) 1 := fun _ x _ ↦ by
    dsimp only [score]; split_ifs <;> constructor <;> norm_num
  have hmean : ∑ i : Fin N, ∑ x : PauliIdx n, (bellSamplingPMF U hU x).toReal * score i x ≤ μ := by
    have h1 : ∀ i : Fin N,
        ∑ x : PauliIdx n, (bellSamplingPMF U hU x).toReal * score i x =
          1 - (bellSamplingPMF U hU 0).toReal := fun _ ↦
      sum_bellSampling_nonId_indicator U hU
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hnonId (Nat.cast_nonneg N)
  have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
    (fun _ : Fin N ↦ bellSamplingPMF U hU) score hscore hmean (δ := α - 1) (by linarith)
  have h1 : 1 + (α - 1) = α := by ring
  have h2 : 2 + (α - 1) = 1 + α := by ring
  rw [h1, h2] at hch
  exact hch

/-! ### Algorithm 3 (`alg:intol_sparse_learn_i`, `𝒜^I`) and its probabilistic bounds -/

/-- Number of hierarchical bucket rounds `J = ⌈log₂(1/ε)⌉` for `ε < 1`, and `0` for `ε ≥ 1`. -/
noncomputable def sparseLearnRounds (ε : ℝ) : ℕ :=
  if ε < 1 then Nat.ceil (Real.log (1 / ε) / Real.log 2) else 0

theorem sparseLearnRounds_eq_of_lt {ε : ℝ} (hε : ε < 1) :
    sparseLearnRounds ε = Nat.ceil (Real.log (1 / ε) / Real.log 2) := by
  simp [sparseLearnRounds, hε]

theorem sparseLearnRounds_eq_zero_of_ge {ε : ℝ} (hε : ¬ ε < 1) :
    sparseLearnRounds ε = 0 := by
  simp [sparseLearnRounds, hε]

/-- Per-round evolution time `τ_j = 2^j / (4 M)` for Algorithm 3 (`main.tex:454`). -/
noncomputable def supportLearnTime (M j : ℕ) : ℝ :=
  (2 : ℝ) ^ j / (4 * (M : ℝ))

theorem supportLearnTime_eq (M j : ℕ) :
    supportLearnTime M j = (2 : ℝ) ^ j / (4 * (M : ℝ)) := by
  rw [supportLearnTime]

/-- Trotter steps `r₁ = max 1 ⌈32 · 2^{2j} M²⌉` for Algorithm 3 (`main.tex:455`). -/
noncomputable def supportLearnTrotterSteps (M j : ℕ) : ℕ :=
  max 1 (Nat.ceil (32 * (2 : ℝ) ^ (2 * j) * (M : ℝ) ^ 2))

/-- Bell-sampling measurement count `𝔪 = max 1 ⌈1024 M² log(4 M J / δ)⌉` per round
(`main.tex:456`). -/
noncomputable def sparseLearnSamplesPerRound (M : ℕ) (ε δ : ℝ) : ℕ :=
  let J := max 1 (sparseLearnRounds ε)
  max 1 (Nat.ceil (1024 * (M : ℝ) ^ 2 * Real.log (4 * (M : ℝ) * (J : ℝ) / δ)))

theorem sparseLearnSamplesPerRound_eq (M : ℕ) (ε δ : ℝ) :
    sparseLearnSamplesPerRound M ε δ =
      max 1 (Nat.ceil (1024 * (M : ℝ) ^ 2 *
        Real.log (4 * (M : ℝ) * max 1 (sparseLearnRounds ε : ℝ) / δ))) := by
  simp [sparseLearnSamplesPerRound, Nat.cast_max]

/-- Cap `B_cap = ⌈𝔪 / (6 M)⌉` on the number of non-identity Pauli operators processed per round. -/
noncomputable def sparseLearnNonIdCap (M : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil ((sparseLearnSamplesPerRound M ε δ : ℝ) / (6 * (M : ℝ)))

theorem sparseLearnNonIdCap_eq (M : ℕ) (ε δ : ℝ) :
    sparseLearnNonIdCap M ε δ =
      Nat.ceil ((sparseLearnSamplesPerRound M ε δ : ℝ) / (6 * (M : ℝ))) := by
  rw [sparseLearnNonIdCap]

/-- **Algorithm 3 (`alg:intol_sparse_learn_i`, `𝒜^I`, `main.tex:449-464`)**: performs `mSamp`
independent Bell samples on the Trotterized residual unitary
`(exp(i Ĥ τ_j / r₁) exp(-i H τ_j / r₁))^{r₁}` and returns the `Finset` of distinct non-identity
Pauli indices observed. -/
noncomputable def supportLearnPMF {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hH : H.IsHermitian)
    (c : PauliIdx n → ℝ) (j M mSamp : ℕ) : PMF (Finset (PauliIdx n)) :=
  let Hhat := ofRealPauli c
  let hHhat := ofRealPauli_isHermitian c
  let τ := supportLearnTime M j
  let r₁ := supportLearnTrotterSteps M j
  let V := trotterStep H Hhat (τ / r₁) ^ r₁
  let hV : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    (Matrix.unitaryGroup _ ℂ).pow_mem (trotterStep_mem_unitaryGroup hH hHhat (τ / r₁)) r₁
  (Cslib.Probability.PMF.pi (fun _ : Fin mSamp ↦ bellSamplingPMF V hV)).map fun ω ↦
    (Finset.univ.image ω).erase 0

/-- Finite union bound for an `OuterMeasure` indexed by a `Finset`. -/
private theorem outerMeasure_biUnion_finset_le {α ι : Type*}
    (m : MeasureTheory.OuterMeasure α) (s : Finset ι) (f : ι → Set α) :
    m (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hEq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext x; simp [Finset.mem_insert]
    rw [hEq]
    exact (MeasureTheory.measure_union_le (μ := m) (f a) _).trans (add_le_add_right ih (m (f a)))

/-- Helper: under the round-`j` residual bound, the Trotterized unitary `V₁` in Algorithm 3
assigns probability `≥ 1 / (1024 M²)` to every undiscovered bucket-`j` Pauli index `x` and
total non-identity probability `≤ 1 / (12 M)`. -/
private theorem supportLearn_unitary_bounds {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {c : PauliIdx n → ℝ} {j M : ℕ} (hM : 0 < M)
    (hSpH : IsMSparse M H) (hHcoeff : ∀ x : PauliIdx n, ‖pauliCoeff H x‖ ≤ 1)
    (hc0 : c 0 = 0) (hc_bound : ∀ x : PauliIdx n, |c x| ≤ 1)
    (hc_supp : ∀ x : PauliIdx n, c x ≠ 0 → x ∈ pauliSupport H)
    (hres : ∀ x : PauliIdx n, ‖pauliCoeff (H - ofRealPauli c) x‖ ≤ (2 : ℝ)⁻¹ ^ j) :
    let Hhat := ofRealPauli c
    let hHhat := ofRealPauli_isHermitian c
    let τ := supportLearnTime M j
    let r₁ := supportLearnTrotterSteps M j
    let V := trotterStep H Hhat (τ / r₁) ^ r₁
    let hV : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
      (Matrix.unitaryGroup _ ℂ).pow_mem (trotterStep_mem_unitaryGroup hH hHhat (τ / r₁)) r₁
    (∀ x : PauliIdx n, x ≠ 0 → (2 : ℝ)⁻¹ ^ (j + 1) < ‖pauliCoeff (H - Hhat) x‖ →
        1 / (1024 * (M : ℝ) ^ 2) ≤ (bellSamplingPMF V hV x).toReal) ∧
      1 - (bellSamplingPMF V hV 0).toReal ≤ 1 / (12 * (M : ℝ)) := by
  intro Hhat hHhat τ r₁ V hV
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hr₁pos : 0 < r₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hτ0 : 0 ≤ τ := by dsimp only [τ, supportLearnTime]; positivity
  -- Bounds on `H`, `Hhat`, and `H̃ = 2^j (H - Hhat)`.
  have hH_spec : specNorm H ≤ (M : ℝ) := by
    have hb := (sparse_norm_bounds hSpH zero_le_one hHcoeff).2.2.2
    rwa [mul_one] at hb
  have hHhat_sp : IsMSparse M Hhat := by
    rw [isMSparse_iff]
    have hsub : pauliSupport Hhat ⊆ pauliSupport H := by
      intro x hx
      rw [mem_pauliSupport_iff, pauliCoeff_ofRealPauli, Complex.ofReal_ne_zero] at hx
      exact hc_supp x hx
    exact (Finset.card_le_card hsub).trans (isMSparse_iff.mp hSpH)
  have hHhat_frob : normFrob Hhat ≤ (M : ℝ) := by
    have hb := (sparse_norm_bounds hHhat_sp zero_le_one fun x ↦ by
      rw [pauliCoeff_ofRealPauli, Complex.norm_real]; exact hc_bound x).1
    rw [mul_one] at hb
    exact hb.trans (by
      calc Real.sqrt (M : ℝ) ≤ Real.sqrt ((M : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = (M : ℝ) := Real.sqrt_sq hMpos.le)
  -- Trotter error bound `‖V - timeEvol (H - Hhat) τ‖_F ≤ 1 / (32 M)`.
  have htrot : normFrob (V - timeEvol (H - Hhat) τ) ≤ 1 / (32 * (M : ℝ)) := by
    have hlem := lem_trotter hH hHhat hr₁pos τ
    rw [fact_bell_norm, mul_div_cancel₀ _ (Nat.cast_pos.mpr hr₁pos).ne'] at hlem
    have hr₁_ge : 32 * (2 : ℝ) ^ (2 * j) * (M : ℝ) ^ 2 ≤ (r₁ : ℝ) := by
      calc 32 * (2 : ℝ) ^ (2 * j) * (M : ℝ) ^ 2
          ≤ (Nat.ceil (32 * (2 : ℝ) ^ (2 * j) * (M : ℝ) ^ 2) : ℝ) := Nat.le_ceil _
        _ ≤ (r₁ : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
    have hnum : τ ^ 2 * normFrob Hhat * specNorm H ≤ (2 : ℝ) ^ (2 * j) / 16 := by
      have hτ2 : τ ^ 2 = (2 : ℝ) ^ (2 * j) / (16 * (M : ℝ) ^ 2) := by
        dsimp only [τ, supportLearnTime]
        rw [div_pow, mul_pow, ← pow_mul, mul_comm j 2]
        ring
      have hprod : normFrob Hhat * specNorm H ≤ (M : ℝ) ^ 2 := by
        rw [sq]
        exact mul_le_mul hHhat_frob hH_spec (specNorm_nonneg H) hMpos.le
      calc τ ^ 2 * normFrob Hhat * specNorm H
          = τ ^ 2 * (normFrob Hhat * specNorm H) := by ring
        _ ≤ ((2 : ℝ) ^ (2 * j) / (16 * (M : ℝ) ^ 2)) * (M : ℝ) ^ 2 := by
            rw [hτ2]; exact mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (2 : ℝ) ^ (2 * j) / 16 := by field_simp [hMpos.ne']
    have hdiv : τ ^ 2 * normFrob Hhat * specNorm H / (r₁ : ℝ) ≤ 1 / (512 * (M : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hr₁pos) (by positivity)]
      have h1 : τ ^ 2 * normFrob Hhat * specNorm H * (512 * (M : ℝ) ^ 2) ≤
          ((2 : ℝ) ^ (2 * j) / 16) * (512 * (M : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      have h2 : ((2 : ℝ) ^ (2 * j) / 16) * (512 * (M : ℝ) ^ 2) =
          32 * (2 : ℝ) ^ (2 * j) * (M : ℝ) ^ 2 := by ring
      linarith
    have h512 : 1 / (512 * (M : ℝ) ^ 2) ≤ 1 / (32 * (M : ℝ)) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      nlinarith
    exact hlem.trans (hdiv.trans h512)
  -- Rescaled residual `Htilde = 2^j (H - Hhat)` evolved for `t = 1 / (4 M)`.
  let Htilde : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    (((2 : ℝ) ^ j : ℝ) : ℂ) • (H - Hhat)
  set t := (1 : ℝ) / (4 * (M : ℝ)) with ht_def
  have hHt_herm : Htilde.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp only [Htilde]
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hH.sub hHhat).eq]
  have hHt_tr : Htilde.trace = 0 := by
    dsimp only [Htilde]
    rw [trace_smul, trace_sub, hTr, trace_ofRealPauli, hc0]
    simp
  have hHt_sp : IsMSparse M Htilde := by
    rw [isMSparse_iff]
    have hsub : pauliSupport Htilde ⊆ pauliSupport H := by
      intro x hx
      rw [mem_pauliSupport_iff] at hx
      dsimp only [Htilde] at hx
      rw [pauliCoeff_smul, pauliCoeff_sub, pauliCoeff_ofRealPauli] at hx
      by_contra hnot
      have hc0x : c x = 0 := by
        by_contra hcx
        exact hnot (hc_supp x hcx)
      rw [mem_pauliSupport_iff, not_not] at hnot
      simp [hnot, hc0x] at hx
    exact (Finset.card_le_card hsub).trans (isMSparse_iff.mp hSpH)
  have hHt_coeff : ∀ x : PauliIdx n, ‖pauliCoeff Htilde x‖ ≤ 1 := by
    intro x
    dsimp only [Htilde]
    rw [pauliCoeff_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle := mul_le_mul_of_nonneg_left (hres x) (show (0 : ℝ) ≤ (2 : ℝ) ^ j by positivity)
    rwa [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow] at hle
  obtain ⟨hHt_frob, hHt_L1, hHt_LInf, _⟩ := sparse_norm_bounds hHt_sp zero_le_one hHt_coeff
  rw [mul_one] at hHt_frob hHt_L1
  have hU_eq : timeEvol (H - Hhat) τ = timeEvol Htilde t := by
    rw [timeEvol_eq_exp, timeEvol_eq_exp]
    dsimp only [Htilde, τ, supportLearnTime]
    rw [smul_smul]
    congr 2
    rw [ht_def]
    push_cast
    field_simp [hMpos.ne']
  have hU_mem := timeEvol_mem_unitaryGroup hHt_herm t
  constructor
  · -- Part 1: lower bound on `(bellSamplingPMF V hV x).toReal`
    intro x hx0 hgt
    have htL1 : t * pauliL1Norm Htilde ≤ 1 := by
      calc t * pauliL1Norm Htilde ≤ (1 / (4 * (M : ℝ))) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hHt_L1 (by positivity)
        _ = 1 / 4 := by field_simp [hMpos.ne']
        _ ≤ 1 := by norm_num
    have htay := norm_pauliCoeff_timeEvol_sub_firstOrder_le Htilde (by positivity) htL1 x
    have hrem : ‖pauliCoeff (timeEvol Htilde t - 1 - ((-Complex.I * (t : ℂ)) • Htilde)) x‖ ≤
        1 / (16 * (M : ℝ)) := by
      refine htay.trans ?_
      have h1 : t ^ 2 * pauliL1Norm Htilde * pauliLInfNorm Htilde ≤
          (1 / (4 * (M : ℝ))) ^ 2 * (M : ℝ) * 1 := by
        have hm1 := mul_le_mul_of_nonneg_left hHt_L1 (sq_nonneg t)
        have hm2 := mul_le_mul hm1 hHt_LInf (pauliLInfNorm_nonneg Htilde) (by positivity)
        simpa [ht_def] using hm2
      refine h1.trans_eq ?_
      field_simp [hMpos.ne']; ring
    have h1_zero : pauliCoeff (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x = 0 := by
      rw [← pauliOp_zero, pauliCoeff_pauliOp, ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
    have hHt_gt : (1 / 2 : ℝ) < ‖pauliCoeff Htilde x‖ := by
      dsimp only [Htilde]
      rw [pauliCoeff_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hm := mul_lt_mul_of_pos_left hgt (show (0 : ℝ) < (2 : ℝ) ^ j by positivity)
      have hsimp : (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ (j + 1) = 1 / 2 := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
        norm_num
      linarith
    have hlin_gt : 1 / (8 * (M : ℝ)) < ‖pauliCoeff ((-Complex.I * (t : ℂ)) • Htilde) x‖ := by
      rw [pauliCoeff_smul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hm := mul_lt_mul_of_pos_left hHt_gt (show 0 < t by positivity)
      have hsimp : t * (1 / 2 : ℝ) = 1 / (8 * (M : ℝ)) := by rw [ht_def]; ring
      linarith
    have hideal_gt : 1 / (16 * (M : ℝ)) < ‖pauliCoeff (timeEvol (H - Hhat) τ) x‖ := by
      rw [hU_eq]
      have hdiff : pauliCoeff (timeEvol Htilde t - 1 - ((-Complex.I * (t : ℂ)) • Htilde)) x =
          pauliCoeff (timeEvol Htilde t) x - pauliCoeff ((-Complex.I * (t : ℂ)) • Htilde) x := by
        rw [pauliCoeff_sub, pauliCoeff_sub, h1_zero, sub_zero]
      rw [hdiff] at hrem
      have hrev := abs_norm_sub_norm_le (pauliCoeff (timeEvol Htilde t) x)
        (pauliCoeff ((-Complex.I * (t : ℂ)) • Htilde) x)
      have hab := (abs_le.mp (hrev.trans hrem)).1
      have h816 : 1 / (8 * (M : ℝ)) - 1 / (16 * (M : ℝ)) = 1 / (16 * (M : ℝ)) := by
        field_simp [hMpos.ne']; ring
      linarith
    have hV_gt : 1 / (32 * (M : ℝ)) < ‖pauliCoeff V x‖ := by
      have hpert := abs_norm_pauliCoeff_sub_le_normFrob (timeEvol (H - Hhat) τ) V x
      have hab := (abs_le.mp (hpert.trans htrot)).1
      have h1632 : 1 / (16 * (M : ℝ)) - 1 / (32 * (M : ℝ)) = 1 / (32 * (M : ℝ)) := by
        field_simp [hMpos.ne']; ring
      linarith
    rw [bellSamplingPMF_toReal]
    have hsq := pow_le_pow_left₀ (by positivity) hV_gt.le 2
    refine le_trans ?_ hsq
    rw [div_pow, one_pow, mul_pow]
    norm_num
  · -- Part 2: upper bound on `1 - (bellSamplingPMF V hV 0).toReal ≤ 1 / (12 M)`.
    have hlow := (thm_identity_bounds_lower hHt_herm hHt_tr t).2
    have hideal_nonId : 1 - (bellSamplingPMF (timeEvol Htilde t) hU_mem 0).toReal ≤
        1 / (16 * (M : ℝ)) := by
      have hsq : normFrob Htilde ^ 2 ≤ (M : ℝ) := by
        have h1 := pow_le_pow_left₀ (normFrob_nonneg Htilde) hHt_frob 2
        rwa [Real.sq_sqrt hMpos.le] at h1
      have hmul : normFrob Htilde ^ 2 * t ^ 2 ≤ (M : ℝ) * (1 / (4 * (M : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg t)
      have hsimp : (M : ℝ) * (1 / (4 * (M : ℝ))) ^ 2 = 1 / (16 * (M : ℝ)) := by
        field_simp [hMpos.ne']; ring
      linarith
    have hsqrt_ideal :
        Real.sqrt (1 - (bellSamplingPMF (timeEvol Htilde t) hU_mem 0).toReal) ≤
          1 / (4 * Real.sqrt (M : ℝ)) := by
      calc Real.sqrt (1 - (bellSamplingPMF (timeEvol Htilde t) hU_mem 0).toReal)
          ≤ Real.sqrt (1 / (16 * (M : ℝ))) := Real.sqrt_le_sqrt hideal_nonId
        _ = 1 / (4 * Real.sqrt (M : ℝ)) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num),
              show Real.sqrt (16 : ℝ) = 4 by
                rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hUτ_mem := timeEvol_mem_unitaryGroup (hH.sub hHhat) τ
    have hpert := abs_sqrt_nonId_sub_le_normFrob hUτ_mem hV
    have hbell_eq : (bellSamplingPMF (timeEvol (H - Hhat) τ) hUτ_mem 0).toReal =
        (bellSamplingPMF (timeEvol Htilde t) hU_mem 0).toReal := by
      simp only [bellSamplingPMF_toReal, hU_eq]
    rw [hbell_eq] at hpert
    have hab := (abs_le.mp (hpert.trans htrot)).2
    have hM_sqrt : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
      calc Real.sqrt (M : ℝ) ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (M : ℝ) := Real.sqrt_sq hMpos.le
    have hinv_le : 1 / (32 * (M : ℝ)) ≤ 1 / (32 * Real.sqrt (M : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hsqrt_V :
        Real.sqrt (1 - (bellSamplingPMF V hV 0).toReal) ≤ 9 / (32 * Real.sqrt (M : ℝ)) := by
      have hsum : 1 / (4 * Real.sqrt (M : ℝ)) + 1 / (32 * Real.sqrt (M : ℝ)) =
          9 / (32 * Real.sqrt (M : ℝ)) := by
        have hsqpos : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
        field_simp [hsqpos]; ring
      linarith
    have hnonId_nn : 0 ≤ 1 - (bellSamplingPMF V hV 0).toReal := by
      have h1 : (bellSamplingPMF V hV 0).toReal ≤ 1 := by
        have hs := Cslib.Probability.PMF.sum_toReal (bellSamplingPMF V hV)
        have hle := Finset.single_le_sum (f := fun x : PauliIdx n ↦ (bellSamplingPMF V hV x).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ (0 : PauliIdx n))
        linarith
      linarith
    calc 1 - (bellSamplingPMF V hV 0).toReal
        = (Real.sqrt (1 - (bellSamplingPMF V hV 0).toReal)) ^ 2 := (Real.sq_sqrt hnonId_nn).symm
      _ ≤ (9 / (32 * Real.sqrt (M : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_V 2
      _ = 81 / (1024 * (M : ℝ)) := by
          rw [div_pow, mul_pow, Real.sq_sqrt hMpos.le]; ring
      _ ≤ 1 / (12 * (M : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith

/-- Failure bound for Algorithm 3 (`supportLearnPMF`) in round `j`:
with failure probability at most `δ / (2 J_eff)`, the returned support set `ℬ` has size
`≤ B_cap` and contains every undiscovered Pauli index `x` with `‖(H - Ĥ)_x‖ > 2^{-(j+1)}`. -/
theorem supportLearnPMF_correct {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (hTr : H.trace = 0)
    {c : PauliIdx n → ℝ} {j M : ℕ} (hM : 0 < M)
    (hSpH : IsMSparse M H) (hHcoeff : ∀ x : PauliIdx n, ‖pauliCoeff H x‖ ≤ 1)
    (hc0 : c 0 = 0) (hc_bound : ∀ x : PauliIdx n, |c x| ≤ 1)
    (hc_supp : ∀ x : PauliIdx n, c x ≠ 0 → x ∈ pauliSupport H)
    (hres : ∀ x : PauliIdx n, ‖pauliCoeff (H - ofRealPauli c) x‖ ≤ (2 : ℝ)⁻¹ ^ j)
    {ε δ : ℝ} (hδ0 : 0 < δ) :
    let J_eff := max 1 (sparseLearnRounds ε)
    let mSamp := sparseLearnSamplesPerRound M ε δ
    let B_cap := sparseLearnNonIdCap M ε δ
    ((supportLearnPMF H hH c j M mSamp).toOuterMeasure
      {B : Finset (PauliIdx n) | ¬ (B.card ≤ B_cap ∧
        ∀ x : PauliIdx n, x ≠ 0 → (2 : ℝ)⁻¹ ^ (j + 1) < ‖pauliCoeff (H - ofRealPauli c) x‖ →
          x ∈ B)}).toReal ≤ δ / (2 * (J_eff : ℝ)) := by
  intro J_eff mSamp B_cap
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hJpos : (0 : ℝ) < (J_eff : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  set Hhat := ofRealPauli c
  have hHhat := ofRealPauli_isHermitian c
  set τ := supportLearnTime M j
  set r₁ := supportLearnTrotterSteps M j
  set V := trotterStep H Hhat (τ / r₁) ^ r₁
  have hV : V ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    (Matrix.unitaryGroup _ ℂ).pow_mem (trotterStep_mem_unitaryGroup hH hHhat (τ / r₁)) r₁
  obtain ⟨hdisc, hnonId⟩ :=
    supportLearn_unitary_bounds hH hTr hM hSpH hHcoeff hc0 hc_bound hc_supp hres
  let μ := Cslib.Probability.PMF.pi (fun _ : Fin mSamp ↦ bellSamplingPMF V hV)
  have hmSamp_ge :
      1024 * (M : ℝ) ^ 2 * Real.log (4 * (M : ℝ) * (J_eff : ℝ) / δ) ≤ (mSamp : ℝ) := by
    calc 1024 * (M : ℝ) ^ 2 * Real.log (4 * (M : ℝ) * (J_eff : ℝ) / δ)
        ≤ (Nat.ceil (1024 * (M : ℝ) ^ 2 * Real.log (4 * (M : ℝ) * (J_eff : ℝ) / δ)) : ℝ) :=
          Nat.le_ceil _
      _ ≤ (mSamp : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
  -- Failure event 1: `B_cap < card ((univ.image ω).erase 0)`.
  let E_cap : Set (Fin mSamp → PauliIdx n) :=
    {ω | B_cap < ((Finset.univ.image ω).erase 0).card}
  have hE_cap : (μ.toOuterMeasure E_cap).toReal ≤ δ / (4 * (J_eff : ℝ)) := by
    let score : Fin mSamp → PauliIdx n → ℝ := fun _ x ↦ if decide (x ≠ 0) then (1 : ℝ) else 0
    have hscore : ∀ (i : Fin mSamp) (x : PauliIdx n),
        x ∈ (bellSamplingPMF V hV).support → score i x ∈ Set.Icc (0 : ℝ) 1 := fun _ x _ ↦ by
      dsimp only [score]; split_ifs <;> constructor <;> norm_num
    set meanHi := (mSamp : ℝ) / (12 * (M : ℝ)) with hmeanHi_def
    have hmean : ∑ i : Fin mSamp, ∑ x : PauliIdx n,
        (bellSamplingPMF V hV x).toReal * score i x ≤ meanHi := by
      have h1 : ∀ i : Fin mSamp,
          ∑ x : PauliIdx n, (bellSamplingPMF V hV x).toReal * score i x =
            1 - (bellSamplingPMF V hV 0).toReal := fun _ ↦
        sum_bellSampling_nonId_indicator V hV
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (mSamp : ℝ) * (1 - (bellSamplingPMF V hV 0).toReal)
          ≤ (mSamp : ℝ) * (1 / (12 * (M : ℝ))) :=
            mul_le_mul_of_nonneg_left hnonId (Nat.cast_nonneg mSamp)
        _ = meanHi := by rw [hmeanHi_def]; ring
    have hsub : E_cap ⊆ {ω | (1 + (1 : ℝ)) * meanHi ≤ ∑ i : Fin mSamp, score i (ω i)} := by
      intro ω hω
      simp only [E_cap, Set.mem_ofPred_eq] at hω ⊢
      have hcard_le : (((Finset.univ.image ω).erase 0).card : ℝ) ≤
          ∑ i : Fin mSamp, score i (ω i) := by
        have hsub_img : (Finset.univ.image ω).erase 0 ⊆
            (Finset.univ.filter fun i : Fin mSamp ↦ ω i ≠ 0).image ω := by
          intro x hx
          rw [Finset.mem_erase, Finset.mem_image] at hx
          obtain ⟨hx0, i, _, rfl⟩ := hx
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx0⟩, rfl⟩
        have hcle : ((Finset.univ.image ω).erase 0).card ≤
            (Finset.univ.filter fun i : Fin mSamp ↦ ω i ≠ 0).card :=
          (Finset.card_le_card hsub_img).trans Finset.card_image_le
        have hsum_eq : ∑ i : Fin mSamp, score i (ω i) =
            ((Finset.univ.filter fun i : Fin mSamp ↦ ω i ≠ 0).card : ℝ) := by
          simp only [score, decide_eq_true_eq, Finset.sum_boole]
        rw [hsum_eq]
        exact Nat.cast_le.mpr hcle
      have hB_ge : (1 + (1 : ℝ)) * meanHi ≤ (B_cap : ℝ) := by
        have hEq : (1 + (1 : ℝ)) * meanHi = (mSamp : ℝ) / (6 * (M : ℝ)) := by
          rw [hmeanHi_def]; ring
        rw [hEq]
        exact Nat.le_ceil _
      have hlt : (B_cap : ℝ) < (((Finset.univ.image ω).erase 0).card : ℝ) := Nat.cast_lt.mpr hω
      linarith
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
      (fun _ : Fin mSamp ↦ bellSamplingPMF V hV) score hscore hmean (δ := 1) zero_le_one
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (μ.toOuterMeasure.mono hsub)).trans (hch.trans ?_)
    have hlog_le : Real.log (4 * (J_eff : ℝ) / δ) ≤
        (1 : ℝ) ^ 2 * meanHi / (2 + 1) := by
      have harg_le : 4 * (J_eff : ℝ) / δ ≤ 4 * (M : ℝ) * (J_eff : ℝ) / δ := by
        apply div_le_div_of_nonneg_right _ hδ0.le
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        nlinarith
      have hlog1 : Real.log (4 * (J_eff : ℝ) / δ) ≤ Real.log (4 * (M : ℝ) * (J_eff : ℝ) / δ) :=
        Real.log_le_log (by positivity) harg_le
      have h2 : (1 : ℝ) ^ 2 * meanHi / (2 + 1) = (mSamp : ℝ) / (36 * (M : ℝ)) := by
        rw [hmeanHi_def]; ring
      rw [h2]
      by_cases h1 : 1 ≤ 4 * (M : ℝ) * (J_eff : ℝ) / δ
      · have hlog_nn : 0 ≤ Real.log (4 * (M : ℝ) * (J_eff : ℝ) / δ) := Real.log_nonneg h1
        have h3 : 1024 * (M : ℝ) ^ 2 * Real.log (4 * (M : ℝ) * (J_eff : ℝ) / δ) / (36 * (M : ℝ)) ≤
            (mSamp : ℝ) / (36 * (M : ℝ)) :=
          div_le_div_of_nonneg_right hmSamp_ge (by positivity)
        have h4 : 1024 * (M : ℝ) ^ 2 * Real.log (4 * (M : ℝ) * (J_eff : ℝ) / δ) / (36 * (M : ℝ)) =
            (256 / 9) * (M : ℝ) * Real.log (4 * (M : ℝ) * (J_eff : ℝ) / δ) := by
          field_simp [hMpos.ne']; ring
        rw [h4] at h3
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        nlinarith
      · push Not at h1
        have hlog_neg : Real.log (4 * (M : ℝ) * (J_eff : ℝ) / δ) ≤ 0 :=
          Real.log_nonpos (by positivity) h1.le
        have hnn : 0 ≤ (mSamp : ℝ) / (36 * (M : ℝ)) := by positivity
        linarith
    calc Real.exp (-((1 : ℝ) ^ 2 * meanHi / (2 + 1)))
        ≤ Real.exp (-Real.log (4 * (J_eff : ℝ) / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (4 * (J_eff : ℝ) / δ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / (4 * (J_eff : ℝ)) := by field_simp [hδ0.ne', hJpos.ne']
  -- Failure event 2: missing some `x ∈ S_need` where `S_need ⊆ pauliSupport H`.
  let S_need : Finset (PauliIdx n) :=
    (pauliSupport H).filter fun x ↦
      x ≠ 0 ∧ (2 : ℝ)⁻¹ ^ (j + 1) < ‖pauliCoeff (H - Hhat) x‖
  let E_miss (x : PauliIdx n) : Set (Fin mSamp → PauliIdx n) :=
    {ω | x ∉ (Finset.univ.image ω).erase 0}
  have hE_miss (x : PauliIdx n) (hx : x ∈ S_need) :
      (μ.toOuterMeasure (E_miss x)).toReal ≤ δ / (4 * (M : ℝ) * (J_eff : ℝ)) := by
    rw [Finset.mem_filter] at hx
    obtain ⟨_, hx0, hgt⟩ := hx
    have hpx : 1 / (1024 * (M : ℝ) ^ 2) ≤ (bellSamplingPMF V hV x).toReal := hdisc x hx0 hgt
    have hsub : E_miss x ⊆ {ω : Fin mSamp → PauliIdx n | ∀ i : Fin mSamp, ω i ≠ x} := by
      intro ω hω i hi
      apply hω
      exact Finset.mem_erase.mpr ⟨hx0, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩⟩
    have hprod_eq :
        (μ.toOuterMeasure {ω : Fin mSamp → PauliIdx n | ∀ i : Fin mSamp, ω i ≠ x}).toReal =
          (1 - (bellSamplingPMF V hV x).toReal) ^ mSamp := by
      let S : Set (PauliIdx n) := {y | y ≠ x}
      have hset : {ω : Fin mSamp → PauliIdx n | ∀ i : Fin mSamp, ω i ≠ x} =
          {ω : Fin mSamp → PauliIdx n | ∀ i : Fin mSamp, ω i ∈ S} := rfl
      rw [hset, Cslib.Probability.PMF.toOuterMeasure_pi_forall]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
      congr 1
      have hcomp : S = ({x} : Set (PauliIdx n))ᶜ := by ext y; simp [S]
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (bellSamplingPMF V hV) ({x} : Set (PauliIdx n))
      rw [PMF.toOuterMeasure_apply_singleton] at hadd
      rw [hcomp]
      linarith
    have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (μ.toOuterMeasure.mono hsub)
    rw [hprod_eq] at hmono
    refine hmono.trans ?_
    have h1px_nn : 0 ≤ 1 - (bellSamplingPMF V hV x).toReal := by
      have hs := Cslib.Probability.PMF.sum_toReal (bellSamplingPMF V hV)
      have hle := Finset.single_le_sum (f := fun y : PauliIdx n ↦ (bellSamplingPMF V hV y).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
      linarith
    have hexp1 : 1 - (bellSamplingPMF V hV x).toReal ≤
        Real.exp (-(1 / (1024 * (M : ℝ) ^ 2))) := by
      have := Real.add_one_le_exp (-(1 / (1024 * (M : ℝ) ^ 2)))
      linarith
    calc (1 - (bellSamplingPMF V hV x).toReal) ^ mSamp
        ≤ (Real.exp (-(1 / (1024 * (M : ℝ) ^ 2)))) ^ mSamp :=
          pow_le_pow_left₀ h1px_nn hexp1 mSamp
      _ = Real.exp (-((mSamp : ℝ) / (1024 * (M : ℝ) ^ 2))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (4 * (M : ℝ) * (J_eff : ℝ) / δ)) := by
          apply Real.exp_le_exp.mpr
          have hdiv : Real.log (4 * (M : ℝ) * (J_eff : ℝ) / δ) ≤
              (mSamp : ℝ) / (1024 * (M : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          linarith
      _ = (4 * (M : ℝ) * (J_eff : ℝ) / δ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / (4 * (M : ℝ) * (J_eff : ℝ)) := by field_simp [hδ0.ne', hMpos.ne', hJpos.ne']
  -- Combine `E_cap` and `⋃ x ∈ S_need, E_miss x` by union bound.
  have hS_sub : S_need ⊆ pauliSupport H := Finset.filter_subset _ _
  have hS_card : (S_need.card : ℝ) ≤ (M : ℝ) :=
    Nat.cast_le.mpr ((Finset.card_le_card hS_sub).trans (isMSparse_iff.mp hSpH))
  let E_all : Set (Fin mSamp → PauliIdx n) :=
    E_cap ∪ ⋃ x ∈ S_need, E_miss x
  have hpre :
      (fun ω : Fin mSamp → PauliIdx n ↦ (Finset.univ.image ω).erase 0) ⁻¹'
        {B : Finset (PauliIdx n) | ¬ (B.card ≤ B_cap ∧
          ∀ x : PauliIdx n, x ≠ 0 → (2 : ℝ)⁻¹ ^ (j + 1) < ‖pauliCoeff (H - Hhat) x‖ → x ∈ B)} ⊆
        E_all := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_and_or, not_le, not_forall] at hω
    rcases hω with hgt | ⟨x, hx0, hcoeff, hnotmem⟩
    · exact Or.inl hgt
    · right
      refine Set.mem_iUnion₂.mpr ⟨x, ?_, hnotmem⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hx0, hcoeff⟩
      by_contra hnotH
      have hc0x : c x = 0 := by by_contra hcx; exact hnotH (hc_supp x hcx)
      rw [mem_pauliSupport_iff, not_not] at hnotH
      have hz : ‖pauliCoeff (H - Hhat) x‖ = 0 := by
        simp [Hhat, pauliCoeff_sub, pauliCoeff_ofRealPauli, hnotH, hc0x]
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (j + 1) := by positivity
      linarith
  have hunion : (μ.toOuterMeasure E_all).toReal ≤
      (μ.toOuterMeasure E_cap).toReal +
        ∑ x ∈ S_need, (μ.toOuterMeasure (E_miss x)).toReal := by
    have h1 : μ.toOuterMeasure E_all ≤
        μ.toOuterMeasure E_cap + ∑ x ∈ S_need, μ.toOuterMeasure (E_miss x) :=
      (MeasureTheory.measure_union_le (μ := μ.toOuterMeasure) E_cap _).trans
        (add_le_add_right (outerMeasure_biUnion_finset_le μ.toOuterMeasure S_need E_miss) _)
    have hne : μ.toOuterMeasure E_cap + ∑ x ∈ S_need, μ.toOuterMeasure (E_miss x) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
        ENNReal.sum_ne_top.mpr fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩
    have h2 := ENNReal.toReal_mono hne h1
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
      ENNReal.toReal_sum fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _] at h2
    exact h2
  have hsum_miss : ∑ x ∈ S_need, (μ.toOuterMeasure (E_miss x)).toReal ≤
      δ / (4 * (J_eff : ℝ)) := by
    calc ∑ x ∈ S_need, (μ.toOuterMeasure (E_miss x)).toReal
        ≤ ∑ _x ∈ S_need, (δ / (4 * (M : ℝ) * (J_eff : ℝ))) :=
          Finset.sum_le_sum fun x hx ↦ hE_miss x hx
      _ = (S_need.card : ℝ) * (δ / (4 * (M : ℝ) * (J_eff : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (δ / (4 * (M : ℝ) * (J_eff : ℝ))) :=
          mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ = δ / (4 * (J_eff : ℝ)) := by field_simp [hMpos.ne', hJpos.ne']
  rw [supportLearnPMF, PMF.toOuterMeasure_map_apply]
  have hfin : (μ.toOuterMeasure
      ((fun ω : Fin mSamp → PauliIdx n ↦ (Finset.univ.image ω).erase 0) ⁻¹'
        {B : Finset (PauliIdx n) | ¬ (B.card ≤ B_cap ∧
          ∀ x : PauliIdx n, x ≠ 0 → (2 : ℝ)⁻¹ ^ (j + 1) < ‖pauliCoeff (H - Hhat) x‖ →
            x ∈ B)})).toReal ≤
      (μ.toOuterMeasure E_cap).toReal +
        ∑ x ∈ S_need, (μ.toOuterMeasure (E_miss x)).toReal :=
    (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (μ.toOuterMeasure.mono hpre)).trans hunion
  have hsum2 : δ / (4 * (J_eff : ℝ)) + δ / (4 * (J_eff : ℝ)) = δ / (2 * (J_eff : ℝ)) := by
    field_simp [hJpos.ne']; ring
  exact hfin.trans (by linarith)

end Papers.arxiv_2509_07937
