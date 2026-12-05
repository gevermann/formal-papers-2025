module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr V. Ivanov, "An etude on a
   renormalization", arXiv:2504.12818, https://arxiv.org/abs/2504.12818, DOI:
   https://doi.org/10.1142/S0219025725500092. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.PSeries

/-!
# Foundations for "An etude on a renormalization"

Core definitions and API lemmas for sequence projections, spectral classes `B_k`, finite and
limiting phase integrals `Φ_n`, `Φ`, regularizing functions, renormalizability, and quartic
partition functions `Z_n`, `Z` from Aleksandr V. Ivanov's *An etude on a renormalization*
(`arXiv:2504.12818`).

## Main declarations

- `Papers.arxiv_2504_12818.seqProj`: finite-rank coordinate projection `p_n`.
- `Papers.arxiv_2504_12818.InBClass`, `bSum`, `specMin`: spectral classes `B_k`, inverse
  power sums `b_k(β)`, and spectral minimum `μ(β)`.
- `Papers.arxiv_2504_12818.harmonicSpectrum`, `pSpectrum`: concrete auxiliary spectra in
  `B_2 \ B_1`.
- `Papers.arxiv_2504_12818.actionQuad`, `actionNormSq`, `gaussianProductMeasure`: quadratic
  forms `S_0`, `S_1` and the infinite Gaussian product measure.
- `Papers.arxiv_2504_12818.phiFin`, `phiFinC`, `fFin`, `gFin`, `phiLim`, `fLim`, `gLim`:
  finite-dimensional and limiting phase observables, plus inverse-spectrum versions `phiInvLim`,
  `fInvLim`, `gInvLim`.
- `Papers.arxiv_2504_12818.RegularizingData`, `invRegBeta`, `regBeta`,
  `IsAdmissibleRenormShift`, `IsRenormalizablePhi`: regularization and renormalizability.
- `Papers.arxiv_2504_12818.zFin`, `zFinC`, `zLim`, `zLimC`: quartic partition functions.

## Source correspondence

- `34_eng.tex:94-111` (Definitions 1–2, Remark 1): `seqProj`, `InBClass`, `bSum`,
  `specMin`, `InBClass.mono`.
- `34_eng.tex:112-122` (Definition 3, Remark 2): `phiFin`, `phiFinC`.
- `34_eng.tex:156-158,192-194` (Lemma 1 setup, Definition 4): `actionQuad`, `actionNormSq`,
  `phiLim`, `fLim`, `gLim`.
- `34_eng.tex:235-262` (Definitions 5–7): `RegularizingData`,
  `IsAdmissibleRenormShift`, `IsRenormalizablePhi`.
- `34_eng.tex:309-317` (Definition 8): `zFin`, `zFinC`, `zLim`, `zLimC`.
-/

public section

namespace Papers.arxiv_2504_12818

open MeasureTheory Filter Topology Real Complex
open scoped NNReal

/-! ## Sequence projections and spectral classes -/

/-- Finite-dimensional coordinate projection `p_n(a)` keeping the first `n` entries of `a`. -/
def seqProj (n : ℕ) (a : ℕ → ℝ) : ℕ → ℝ :=
  fun j ↦ if j < n then a j else 0

lemma seqProj_def (n : ℕ) (a : ℕ → ℝ) :
    seqProj n a = fun j ↦ if j < n then a j else 0 := by rfl

@[simp]
lemma seqProj_apply (n : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    seqProj n a j = if j < n then a j else 0 := by rfl

lemma seqProj_of_lt {n j : ℕ} (h : j < n) (a : ℕ → ℝ) : seqProj n a j = a j := by
  simp [h]

lemma seqProj_of_le {n j : ℕ} (h : n ≤ j) (a : ℕ → ℝ) : seqProj n a j = 0 := by
  simp [not_lt.mpr h]

@[simp]
lemma seqProj_zero (a : ℕ → ℝ) : seqProj 0 a = 0 := by
  ext j; simp

@[simp]
lemma seqProj_seqProj_min (m n : ℕ) (a : ℕ → ℝ) :
    seqProj m (seqProj n a) = seqProj (min m n) a := by
  ext j
  by_cases hm : j < m <;> by_cases hn : j < n <;> simp [hm, hn, lt_min_iff]

/-- Inverse `k`-th power spectral sum `b_k(β) = ∑' j, (β j)⁻¹ ^ k`. -/
noncomputable def bSum (k : ℕ) (β : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, (β j)⁻¹ ^ k

lemma bSum_def (k : ℕ) (β : ℕ → ℝ) : bSum k β = ∑' j : ℕ, (β j)⁻¹ ^ k := by rfl

/-- Spectral class `B_k`: strictly positive sequences with summable inverse `k`-th powers. -/
def InBClass (k : ℕ) (β : ℕ → ℝ) : Prop :=
  (∀ j : ℕ, 0 < β j) ∧ Summable (fun j : ℕ ↦ (β j)⁻¹ ^ k)

@[simp]
lemma inBClass_iff (k : ℕ) (β : ℕ → ℝ) :
    InBClass k β ↔ (∀ j : ℕ, 0 < β j) ∧ Summable (fun j : ℕ ↦ (β j)⁻¹ ^ k) := by
  exact Iff.rfl

lemma InBClass.pos {k : ℕ} {β : ℕ → ℝ} (h : InBClass k β) (j : ℕ) : 0 < β j :=
  h.1 j

lemma InBClass.summable {k : ℕ} {β : ℕ → ℝ} (h : InBClass k β) :
    Summable (fun j : ℕ ↦ (β j)⁻¹ ^ k) :=
  h.2

lemma bSum_nonneg {k : ℕ} {β : ℕ → ℝ} (hβ : ∀ j, 0 < β j) : 0 ≤ bSum k β := by
  rw [bSum_def]
  exact tsum_nonneg fun j ↦ pow_nonneg (inv_nonneg.mpr (hβ j).le) k

lemma bSum_pos {k : ℕ} {β : ℕ → ℝ} (h : InBClass k β) : 0 < bSum k β := by
  rw [bSum_def]
  exact h.summable.tsum_pos (fun j ↦ pow_nonneg (inv_nonneg.mpr (h.pos j).le) k)
    0 (pow_pos (inv_pos.mpr (h.pos 0)) k)

/-- Minimum spectral element `μ(β) = ⨅ j, β j`. -/
noncomputable def specMin (β : ℕ → ℝ) : ℝ :=
  ⨅ j : ℕ, β j

lemma specMin_def (β : ℕ → ℝ) : specMin β = ⨅ j : ℕ, β j := by rfl

/-- For `β ∈ B_k`, `β j → +∞` as `j → +∞`. -/
theorem InBClass.tendsto_atTop_atTop {k : ℕ} {β : ℕ → ℝ} (h : InBClass k β) :
    Tendsto β atTop atTop := by
  have hpow : Tendsto (fun j ↦ (β j)⁻¹ ^ k) atTop (𝓝 0) :=
    h.summable.tendsto_atTop_zero
  have hinv : Tendsto (fun j ↦ (β j)⁻¹) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hpow ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hpow (ε ^ k) (pow_pos hε k)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : (β n)⁻¹ ^ k < ε ^ k := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (h.pos n).le) k)]
        at this
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (h.pos n).le)]
    exact lt_of_pow_lt_pow_left₀ k hε.le hlt
  have hinv' : Tendsto (fun j ↦ (β j)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv
      (Eventually.of_forall fun j ↦ inv_pos.mpr (h.pos j))
  simpa only [Function.comp_def, inv_inv] using tendsto_inv_nhdsGT_zero.comp hinv'

/-- For `β ∈ B_k`, the spectral minimum `specMin β` is attained and positive. -/
theorem exists_isLeast_specMin {k : ℕ} {β : ℕ → ℝ} (h : InBClass k β) :
    ∃ j₀ : ℕ, IsLeast (Set.range β) (β j₀) ∧ specMin β = β j₀ := by
  have hlim := h.tendsto_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim (Ici_mem_atTop (β 0)))
  let s : Finset ℕ := Finset.range (N + 1)
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := s.exists_min_image β hs_ne
  have hle_all : ∀ j : ℕ, β j₀ ≤ β j := by
    intro j
    by_cases hj : j ≤ N
    · exact hj₀_min j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    · have hjN : N ≤ j := le_of_not_ge hj
      exact (hj₀_min 0 (Finset.mem_range.mpr (Nat.zero_lt_succ N))).trans (hN j hjN)
  have hleast : IsLeast (Set.range β) (β j₀) := by
    refine ⟨⟨j₀, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hle_all j
  have hbdd : BddBelow (Set.range β) := ⟨β j₀, hleast.2⟩
  refine ⟨j₀, hleast, ?_⟩
  rw [specMin_def]
  exact le_antisymm (ciInf_le hbdd j₀) (le_ciInf hle_all)

theorem specMin_pos {k : ℕ} {β : ℕ → ℝ} (h : InBClass k β) :
    0 < specMin β := by
  obtain ⟨j₀, _, heq⟩ := exists_isLeast_specMin h
  rw [heq]
  exact h.pos j₀

theorem specMin_le {k : ℕ} {β : ℕ → ℝ} (h : InBClass k β) (j : ℕ) :
    specMin β ≤ β j := by
  obtain ⟨_, hleast, heq⟩ := exists_isLeast_specMin h
  rw [heq]
  exact hleast.2 ⟨j, rfl⟩

/-- Spectral class inclusion `B_k ⊆ B_m` for `k ≤ m`. -/
theorem InBClass.mono {k m : ℕ} (hkm : k ≤ m) {β : ℕ → ℝ}
    (h : InBClass k β) : InBClass m β := by
  refine ⟨h.pos, ?_⟩
  have hμ : 0 < specMin β := specMin_pos h
  have hbd : ∀ j : ℕ, (β j)⁻¹ ^ m ≤ (specMin β)⁻¹ ^ (m - k) * (β j)⁻¹ ^ k := by
    intro j
    have h1 : (β j)⁻¹ ≤ (specMin β)⁻¹ := inv_anti₀ hμ (specMin_le h j)
    have h2 : (β j)⁻¹ ^ (m - k) ≤ (specMin β)⁻¹ ^ (m - k) :=
      pow_le_pow_left₀ (inv_nonneg.mpr (h.pos j).le) h1 (m - k)
    have hpow : (β j)⁻¹ ^ m = (β j)⁻¹ ^ (m - k) * (β j)⁻¹ ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (inv_nonneg.mpr (h.pos j).le) k)
  exact Summable.of_nonneg_of_le (fun j ↦ pow_nonneg (inv_nonneg.mpr (h.pos j).le) m)
    hbd (h.summable.mul_left _)

/-! ## Concrete spectra in `B_2 \ B_1` -/

/-- The linear spectrum `j ↦ j + 1`, a concrete test sequence in `B_2 \ B_1`. -/
def harmonicSpectrum (j : ℕ) : ℝ := (j : ℝ) + 1

lemma harmonicSpectrum_def : harmonicSpectrum = fun j : ℕ ↦ (j : ℝ) + 1 := by rfl

@[simp]
lemma harmonicSpectrum_apply (j : ℕ) : harmonicSpectrum j = (j : ℝ) + 1 := by rfl

theorem harmonicSpectrum_inB2 : InBClass 2 harmonicSpectrum := by
  refine ⟨fun j ↦ add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) zero_lt_one, ?_⟩
  have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  have hs : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2) := by
    refine h.congr fun n ↦ ?_
    rw [inv_pow, ← Real.rpow_natCast]
    norm_num
  have hs1 : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ)⁻¹ ^ 2) :=
    (summable_nat_add_iff 1).mpr hs
  simpa [harmonicSpectrum_apply, Nat.cast_add, Nat.cast_one] using hs1

theorem harmonicSpectrum_not_inB1 : ¬ InBClass 1 harmonicSpectrum := by
  rintro ⟨_, hs⟩
  have hs' : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa [harmonicSpectrum_apply, pow_one, Nat.cast_add, Nat.cast_one] using hs
  exact Real.not_summable_natCast_inv hs'

/-- Power-law test spectrum `j ↦ (j + 1) ^ p`. -/
noncomputable def pSpectrum (p : ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 1) ^ p

lemma pSpectrum_def (p : ℝ) : pSpectrum p = fun j : ℕ ↦ ((j : ℝ) + 1) ^ p := by rfl

@[simp]
lemma pSpectrum_apply (p : ℝ) (j : ℕ) : pSpectrum p j = ((j : ℝ) + 1) ^ p := by rfl

theorem pSpectrum_inBClass {p : ℝ} {k : ℕ} (hpk : 1 < p * (k : ℝ)) :
    InBClass k (pSpectrum p) := by
  refine ⟨fun j ↦ Real.rpow_pos_of_pos
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) zero_lt_one) p, ?_⟩
  have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (p * (k : ℝ)))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hpk
  have h2 : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ (p * (k : ℝ)))⁻¹) :=
    (summable_nat_add_iff 1).mpr h1
  refine h2.congr fun j ↦ ?_
  rw [pSpectrum_apply, Nat.cast_add, Nat.cast_one, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]

theorem pSpectrum_not_inBClass {p : ℝ} {k : ℕ} (hpk : p * (k : ℝ) ≤ 1) :
    ¬ InBClass k (pSpectrum p) := by
  rintro ⟨_, hs⟩
  have h2 : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ (p * (k : ℝ)))⁻¹) := by
    refine hs.congr fun j ↦ ?_
    rw [pSpectrum_apply, Nat.cast_add, Nat.cast_one, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
  have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (p * (k : ℝ)))⁻¹) :=
    (summable_nat_add_iff 1).mp h2
  rw [Real.summable_nat_rpow_inv] at h1
  linarith

theorem pSpectrum_inB2_diff_B1 {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p ≤ 1) :
    InBClass 2 (pSpectrum p) ∧ ¬ InBClass 1 (pSpectrum p) :=
  ⟨pSpectrum_inBClass (by norm_num; linarith),
    pSpectrum_not_inBClass (by norm_num; exact hp2)⟩

/-! ## Action functionals and infinite Gaussian product measure -/

/-- Free quadratic action `S_0[a, β] = ∑' j, β j * (a j) ^ 2`. -/
noncomputable def actionQuad (a β : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, β j * (a j) ^ 2

lemma actionQuad_def (a β : ℕ → ℝ) : actionQuad a β = ∑' j : ℕ, β j * (a j) ^ 2 := by rfl

lemma actionQuad_seqProj (n : ℕ) (a β : ℕ → ℝ) :
    actionQuad (seqProj n a) β = ∑ j ∈ Finset.range n, β j * (a j) ^ 2 := by
  rw [actionQuad_def, tsum_eq_sum (s := Finset.range n)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [seqProj_of_lt (Finset.mem_range.mp hj) a]
  · intro j hj
    rw [seqProj_of_le (not_lt.mp (Finset.mem_range.not.mp hj)) a]
    ring

/-- Quartic/interaction quadratic form `S_1[a] = ∑' j, (a j) ^ 2`. -/
noncomputable def actionNormSq (a : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, (a j) ^ 2

lemma actionNormSq_def (a : ℕ → ℝ) : actionNormSq a = ∑' j : ℕ, (a j) ^ 2 := by rfl

lemma actionNormSq_seqProj (n : ℕ) (a : ℕ → ℝ) :
    actionNormSq (seqProj n a) = ∑ j ∈ Finset.range n, (a j) ^ 2 := by
  rw [actionNormSq_def, tsum_eq_sum (s := Finset.range n)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [seqProj_of_lt (Finset.mem_range.mp hj) a]
  · intro j hj
    rw [seqProj_of_le (not_lt.mp (Finset.mem_range.not.mp hj)) a]
    ring

/-- Centered 1D Gaussian probability measure with variance `(2 * βj)⁻¹`, having density
`(√(π / βj))⁻¹ * exp (-βj * x^2)` for `βj > 0`. -/
noncomputable def gaussianCoordMeasure (βj : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (Real.toNNReal (2 * βj)⁻¹)

lemma gaussianCoordMeasure_def (βj : ℝ) :
    gaussianCoordMeasure βj = ProbabilityTheory.gaussianReal 0 (Real.toNNReal (2 * βj)⁻¹) := by
  rfl

instance instIsProbabilityMeasureGaussianCoord (βj : ℝ) :
    IsProbabilityMeasure (gaussianCoordMeasure βj) := by
  rw [gaussianCoordMeasure_def]
  infer_instance

/-- Infinite product Gaussian probability measure on `ℕ → ℝ` corresponding to spectrum `β`. -/
noncomputable def gaussianProductMeasure (β : ℕ → ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun j ↦ gaussianCoordMeasure (β j))

lemma gaussianProductMeasure_def (β : ℕ → ℝ) :
    gaussianProductMeasure β = Measure.infinitePi (fun j ↦ gaussianCoordMeasure (β j)) := by
  rfl

instance instIsProbabilityMeasureGaussianProduct (β : ℕ → ℝ) :
    IsProbabilityMeasure (gaussianProductMeasure β) := by
  rw [gaussianProductMeasure_def]
  infer_instance

/-! ## Finite-dimensional and limiting phase observables -/

/-- Complex-parameter finite-dimensional oscillatory Gaussian product `Φ_n(s, β)` for `s : ℂ`. -/
noncomputable def phiFinC (n : ℕ) (s : ℂ) (β : ℕ → ℝ) : ℂ :=
  ∏ j ∈ Finset.range n,
    ∫ a : ℝ, ((Real.sqrt (Real.pi / β j) : ℝ) : ℂ)⁻¹ *
      Complex.exp (-(β j : ℂ) * (a : ℂ) ^ 2 + Complex.I * s * (a : ℂ) ^ 2)

lemma phiFinC_def (n : ℕ) (s : ℂ) (β : ℕ → ℝ) :
    phiFinC n s β = ∏ j ∈ Finset.range n,
      ∫ a : ℝ, ((Real.sqrt (Real.pi / β j) : ℝ) : ℂ)⁻¹ *
        Complex.exp (-(β j : ℂ) * (a : ℂ) ^ 2 + Complex.I * s * (a : ℂ) ^ 2) := by
  rfl

@[simp]
lemma phiFinC_zero (s : ℂ) (β : ℕ → ℝ) : phiFinC 0 s β = 1 := by
  simp [phiFinC_def]

/-- Finite-dimensional phase-integral observable `Φ_n(s, β)` for `s : ℝ`. -/
noncomputable def phiFin (n : ℕ) (s : ℝ) (β : ℕ → ℝ) : ℂ :=
  phiFinC n (s : ℂ) β

lemma phiFin_def (n : ℕ) (s : ℝ) (β : ℕ → ℝ) : phiFin n s β = phiFinC n (s : ℂ) β := by rfl

@[simp]
lemma phiFin_zero (s : ℝ) (β : ℕ → ℝ) : phiFin 0 s β = 1 := by
  simp [phiFin_def]

/-- Finite-dimensional modulus factor `f_n(s, β) = ∏ j ∈ range n, (1 + s^2 / (β j)^2) ^ (-1/4)`. -/
noncomputable def fFin (n : ℕ) (s : ℝ) (β : ℕ → ℝ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 + s ^ 2 / (β j) ^ 2) ^ (-(1 : ℝ) / 4)

lemma fFin_def (n : ℕ) (s : ℝ) (β : ℕ → ℝ) :
    fFin n s β = ∏ j ∈ Finset.range n, (1 + s ^ 2 / (β j) ^ 2) ^ (-(1 : ℝ) / 4) := by rfl

@[simp]
lemma fFin_zero (s : ℝ) (β : ℕ → ℝ) : fFin 0 s β = 1 := by
  simp [fFin_def]

@[simp]
lemma fFin_at_zero (n : ℕ) (β : ℕ → ℝ) : fFin n 0 β = 1 := by
  simp [fFin_def]

@[simp]
lemma fFin_neg (n : ℕ) (s : ℝ) (β : ℕ → ℝ) : fFin n (-s) β = fFin n s β := by
  simp [fFin_def]

lemma fFin_succ (n : ℕ) (s : ℝ) (β : ℕ → ℝ) :
    fFin (n + 1) s β = fFin n s β * (1 + s ^ 2 / (β n) ^ 2) ^ (-(1 : ℝ) / 4) := by
  simp [fFin_def, Finset.prod_range_succ]

lemma fFin_pos (n : ℕ) (s : ℝ) (β : ℕ → ℝ) : 0 < fFin n s β := by
  rw [fFin_def]
  exact Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (by positivity) _

/-- Finite-dimensional phase sum `g_n(s, β) = ∑ j ∈ range n, arctan (s / β j)`. -/
noncomputable def gFin (n : ℕ) (s : ℝ) (β : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, Real.arctan (s / β j)

lemma gFin_def (n : ℕ) (s : ℝ) (β : ℕ → ℝ) :
    gFin n s β = ∑ j ∈ Finset.range n, Real.arctan (s / β j) := by rfl

@[simp]
lemma gFin_zero (s : ℝ) (β : ℕ → ℝ) : gFin 0 s β = 0 := by
  simp [gFin_def]

@[simp]
lemma gFin_at_zero (n : ℕ) (β : ℕ → ℝ) : gFin n 0 β = 0 := by
  simp [gFin_def]

@[simp]
lemma gFin_neg (n : ℕ) (s : ℝ) (β : ℕ → ℝ) : gFin n (-s) β = -gFin n s β := by
  simp [gFin_def, neg_div, Real.arctan_neg, Finset.sum_neg_distrib]

lemma gFin_succ (n : ℕ) (s : ℝ) (β : ℕ → ℝ) :
    gFin (n + 1) s β = gFin n s β + Real.arctan (s / β n) := by
  simp [gFin_def, Finset.sum_range_succ]

/-- Inverse-spectrum modulus `f_∞(s, u) = ∏' j, (1 + s^2 * (u j)^2) ^ (-1/4)`. -/
noncomputable def fInvLim (s : ℝ) (u : ℕ → ℝ) : ℝ :=
  ∏' j : ℕ, (1 + s ^ 2 * (u j) ^ 2) ^ (-(1 : ℝ) / 4)

lemma fInvLim_def (s : ℝ) (u : ℕ → ℝ) :
    fInvLim s u = ∏' j : ℕ, (1 + s ^ 2 * (u j) ^ 2) ^ (-(1 : ℝ) / 4) := by rfl

@[simp]
lemma fInvLim_at_zero (u : ℕ → ℝ) : fInvLim 0 u = 1 := by
  simp [fInvLim_def]

@[simp]
lemma fInvLim_neg (s : ℝ) (u : ℕ → ℝ) : fInvLim (-s) u = fInvLim s u := by
  simp [fInvLim_def]

/-- Inverse-spectrum phase `g_∞(s, u) = ∑' j, arctan (s * u j)`. -/
noncomputable def gInvLim (s : ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, Real.arctan (s * u j)

lemma gInvLim_def (s : ℝ) (u : ℕ → ℝ) :
    gInvLim s u = ∑' j : ℕ, Real.arctan (s * u j) := by rfl

@[simp]
lemma gInvLim_at_zero (u : ℕ → ℝ) : gInvLim 0 u = 0 := by
  simp [gInvLim_def]

@[simp]
lemma gInvLim_neg (s : ℝ) (u : ℕ → ℝ) : gInvLim (-s) u = -gInvLim s u := by
  simp [gInvLim_def, Real.arctan_neg, tsum_neg]

/-- Inverse-spectrum limiting functional `Φ(s, u) = fInvLim s u * exp (i * gInvLim s u / 2)`. -/
noncomputable def phiInvLim (s : ℝ) (u : ℕ → ℝ) : ℂ :=
  (fInvLim s u : ℂ) * Complex.exp (Complex.I * (gInvLim s u : ℂ) / 2)

lemma phiInvLim_def (s : ℝ) (u : ℕ → ℝ) :
    phiInvLim s u = (fInvLim s u : ℂ) * Complex.exp (Complex.I * (gInvLim s u : ℂ) / 2) := by rfl

@[simp]
lemma phiInvLim_at_zero (u : ℕ → ℝ) : phiInvLim 0 u = 1 := by
  simp [phiInvLim_def]

/-- Limiting modulus `f(s, β) = ∏' j, (1 + s^2 / (β j)^2) ^ (-1/4)`. -/
noncomputable def fLim (s : ℝ) (β : ℕ → ℝ) : ℝ :=
  fInvLim s (fun j ↦ (β j)⁻¹)

lemma fLim_def (s : ℝ) (β : ℕ → ℝ) :
    fLim s β = ∏' j : ℕ, (1 + s ^ 2 / (β j) ^ 2) ^ (-(1 : ℝ) / 4) := by
  simp [fLim, fInvLim_def, div_eq_mul_inv, inv_pow]

lemma fLim_eq_fInvLim (s : ℝ) (β : ℕ → ℝ) : fLim s β = fInvLim s (fun j ↦ (β j)⁻¹) := by rfl

@[simp]
lemma fLim_at_zero (β : ℕ → ℝ) : fLim 0 β = 1 := by
  simp [fLim_eq_fInvLim]

@[simp]
lemma fLim_neg (s : ℝ) (β : ℕ → ℝ) : fLim (-s) β = fLim s β := by
  simp [fLim_eq_fInvLim]

/-- Limiting phase `g(s, β) = ∑' j, arctan (s / β j)` (convergent when `β ∈ B_1`). -/
noncomputable def gLim (s : ℝ) (β : ℕ → ℝ) : ℝ :=
  gInvLim s (fun j ↦ (β j)⁻¹)

lemma gLim_def (s : ℝ) (β : ℕ → ℝ) :
    gLim s β = ∑' j : ℕ, Real.arctan (s / β j) := by
  simp [gLim, gInvLim_def, div_eq_mul_inv]

lemma gLim_eq_gInvLim (s : ℝ) (β : ℕ → ℝ) : gLim s β = gInvLim s (fun j ↦ (β j)⁻¹) := by rfl

@[simp]
lemma gLim_at_zero (β : ℕ → ℝ) : gLim 0 β = 0 := by
  simp [gLim_eq_gInvLim]

@[simp]
lemma gLim_neg (s : ℝ) (β : ℕ → ℝ) : gLim (-s) β = -gLim s β := by
  simp [gLim_eq_gInvLim]

/-- Limiting functional `Φ(s, β)` (limit of `Φ_n(s, β)` when `β ∈ B_1` or `s = 0`). -/
noncomputable def phiLim (s : ℝ) (β : ℕ → ℝ) : ℂ :=
  phiInvLim s (fun j ↦ (β j)⁻¹)

lemma phiLim_def (s : ℝ) (β : ℕ → ℝ) :
    phiLim s β = (fLim s β : ℂ) * Complex.exp (Complex.I * (gLim s β : ℂ) / 2) := by
  rw [phiLim, phiInvLim_def, fLim_eq_fInvLim, gLim_eq_gInvLim]

lemma phiLim_eq_phiInvLim (s : ℝ) (β : ℕ → ℝ) :
    phiLim s β = phiInvLim s (fun j ↦ (β j)⁻¹) := by rfl

@[simp]
lemma phiLim_at_zero (β : ℕ → ℝ) : phiLim 0 β = 1 := by
  simp [phiLim_eq_phiInvLim]

/-! ## Regularizing functions and renormalizability -/

/-- Inverse regularized spectral element `β_j(Λ)⁻¹ = ρ(√(β_j / Λ)) / β_j`. -/
noncomputable def invRegBeta (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) (j : ℕ) : ℝ :=
  ρ (Real.sqrt (β j / Λ)) / β j

lemma invRegBeta_def (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) (j : ℕ) :
    invRegBeta β ρ Λ j = ρ (Real.sqrt (β j / Λ)) / β j := by rfl

/-- Regularized spectral element `β_j(Λ) = β_j / ρ(√(β_j / Λ))`. -/
noncomputable def regBeta (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) (j : ℕ) : ℝ :=
  β j / ρ (Real.sqrt (β j / Λ))

lemma regBeta_def (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) (j : ℕ) :
    regBeta β ρ Λ j = β j / ρ (Real.sqrt (β j / Λ)) := by rfl

lemma regBeta_inv_eq (β : ℕ → ℝ) (ρ : ℝ → ℝ) (Λ : ℝ) (j : ℕ) :
    (regBeta β ρ Λ j)⁻¹ = invRegBeta β ρ Λ j := by
  rw [regBeta_def, invRegBeta_def, inv_div]

lemma regBeta_mul_invRegBeta {β : ℕ → ℝ} {ρ : ℝ → ℝ} {Λ : ℝ} {j : ℕ}
    (hβ : β j ≠ 0) (hρ : ρ (Real.sqrt (β j / Λ)) ≠ 0) :
    regBeta β ρ Λ j * invRegBeta β ρ Λ j = 1 := by
  rw [regBeta_def, invRegBeta_def]
  field_simp [hβ, hρ]

lemma regBeta_pos {β : ℕ → ℝ} {ρ : ℝ → ℝ} {Λ : ℝ} {j : ℕ}
    (hβ : 0 < β j) (hρ : 0 < ρ (Real.sqrt (β j / Λ))) :
    0 < regBeta β ρ Λ j := by
  rw [regBeta_def]
  exact div_pos hβ hρ

/-- Regularizing function `ρ ∈ C(ℝ_+, [0, 1])` with `ρ(0) = 1`, singular component `r(Λ) → +∞`,
and finite constant `κ` satisfying `∑_j 1 / β_j(Λ) = r(Λ) + κ + o(1)` as `Λ → +∞`. -/
@[ext]
structure RegularizingData (β : ℕ → ℝ) where
  /-- Regularizing profile `ρ : ℝ → ℝ`. -/
  ρ : ℝ → ℝ
  /-- Divergent counterterm `r(Λ)`. -/
  r : ℝ → ℝ
  /-- Finite asymptotic constant `κ`. -/
  κ : ℝ
  /-- Continuity of `ρ` on `[0, ∞)`. -/
  continuousOn_ρ : ContinuousOn ρ (Set.Ici 0)
  /-- Normalization `ρ(0) = 1`. -/
  ρ_zero : ρ 0 = 1
  /-- Nonnegativity `0 ≤ ρ(x)` on `[0, ∞)`. -/
  ρ_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ ρ x
  /-- Upper bound `ρ(x) ≤ 1` on `[0, ∞)`. -/
  ρ_le_one : ∀ x : ℝ, 0 ≤ x → ρ x ≤ 1
  /-- Summability of `1 / β_j(Λ)` for sufficiently large `Λ`. -/
  summable_invRegBeta : ∀ᶠ Λ in Filter.atTop, Summable (invRegBeta β ρ Λ)
  /-- Asymptotic decomposition `∑_j 1 / β_j(Λ) - r(Λ) → κ` as `Λ → +∞`. -/
  tendsto_asymptotic :
    Filter.Tendsto (fun Λ ↦ (∑' j : ℕ, invRegBeta β ρ Λ j) - r Λ) Filter.atTop (𝓝 κ)
  /-- Divergence `r(Λ) → +∞` as `Λ → +∞`. -/
  tendsto_r_atTop : Filter.Tendsto r Filter.atTop Filter.atTop

lemma RegularizingData.invRegBeta_nonneg {β : ℕ → ℝ} (R : RegularizingData β)
    (hβ : ∀ j, 0 < β j) (Λ : ℝ) (j : ℕ) : 0 ≤ invRegBeta β R.ρ Λ j := by
  rw [invRegBeta_def]
  exact div_nonneg (R.ρ_nonneg _ (Real.sqrt_nonneg _)) (hβ j).le

lemma RegularizingData.invRegBeta_le {β : ℕ → ℝ} (R : RegularizingData β)
    (hβ : ∀ j, 0 < β j) (Λ : ℝ) (j : ℕ) : invRegBeta β R.ρ Λ j ≤ (β j)⁻¹ := by
  rw [invRegBeta_def, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (hβ j).le)
    (R.ρ_le_one _ (Real.sqrt_nonneg _))

/-- Admissibility condition on a real counterterm/shift `h(Λ, s)`: either identically zero,
or divergent as `Λ → +∞` for every fixed `s ≠ 0` while vanishing as `s → 0` for fixed `Λ`. -/
def IsAdmissibleRenormShift (h : ℝ → ℝ → ℝ) : Prop :=
  (∀ Λ s : ℝ, h Λ s = 0) ∨
    ((∀ s : ℝ, s ≠ 0 → Filter.Tendsto (fun Λ ↦ |h Λ s|) Filter.atTop Filter.atTop) ∧
      (∀ Λ : ℝ, Filter.Tendsto (fun s ↦ h Λ s) (𝓝 0) (𝓝 0)))

lemma isAdmissibleRenormShift_def (h : ℝ → ℝ → ℝ) :
    IsAdmissibleRenormShift h =
      ((∀ Λ s : ℝ, h Λ s = 0) ∨
        ((∀ s : ℝ, s ≠ 0 → Filter.Tendsto (fun Λ ↦ |h Λ s|) Filter.atTop Filter.atTop) ∧
          (∀ Λ : ℝ, Filter.Tendsto (fun s ↦ h Λ s) (𝓝 0) (𝓝 0)))) := by rfl

lemma isAdmissibleRenormShift_zero : IsAdmissibleRenormShift (fun _ _ ↦ 0) :=
  Or.inl fun _ _ ↦ rfl

/-- Renormalizability of the regularized family `Φ(s, β(Λ))` under admissible shifts. -/
def IsRenormalizablePhi (β : ℕ → ℝ) (R : RegularizingData β) : Prop :=
  ∃ (h₁ h₂ h₃ : ℝ → ℝ → ℝ) (hTail : ℕ → ℝ → ℝ → ℝ),
    IsAdmissibleRenormShift h₁ ∧
    IsAdmissibleRenormShift h₂ ∧
    IsAdmissibleRenormShift h₃ ∧
    (∀ j : ℕ, IsAdmissibleRenormShift (hTail j)) ∧
    ∀ s : ℝ, ∃ L : ℂ, Filter.Tendsto
      (fun Λ ↦ Complex.exp ((h₁ Λ s : ℂ) + Complex.I * (h₂ Λ s : ℂ)) *
        phiInvLim (s + h₃ Λ s)
          (fun j ↦ if hTail j Λ s = 0 then invRegBeta β R.ρ Λ j
            else (regBeta β R.ρ Λ j + hTail j Λ s)⁻¹))
      Filter.atTop (𝓝 L)

lemma isRenormalizablePhi_def (β : ℕ → ℝ) (R : RegularizingData β) :
    IsRenormalizablePhi β R =
      (∃ (h₁ h₂ h₃ : ℝ → ℝ → ℝ) (hTail : ℕ → ℝ → ℝ → ℝ),
        IsAdmissibleRenormShift h₁ ∧
        IsAdmissibleRenormShift h₂ ∧
        IsAdmissibleRenormShift h₃ ∧
        (∀ j : ℕ, IsAdmissibleRenormShift (hTail j)) ∧
        ∀ s : ℝ, ∃ L : ℂ, Filter.Tendsto
          (fun Λ ↦ Complex.exp ((h₁ Λ s : ℂ) + Complex.I * (h₂ Λ s : ℂ)) *
            phiInvLim (s + h₃ Λ s)
              (fun j ↦ if hTail j Λ s = 0 then invRegBeta β R.ρ Λ j
                else (regBeta β R.ρ Λ j + hTail j Λ s)⁻¹))
          Filter.atTop (𝓝 L)) := by rfl

/-! ## Quartic partition functions `Z_n` and `Z` -/

/-- Finite-dimensional quartic integral `Z_n(λ, β)` over `ℝ^n`. -/
noncomputable def zFin (n : ℕ) (lam : ℝ) (β : ℕ → ℝ) : ℝ :=
  ∫ a : Fin n → ℝ,
    (∏ j : Fin n, (Real.sqrt (Real.pi / β j.1))⁻¹) *
      Real.exp (-∑ j : Fin n, β j.1 * (a j) ^ 2 - lam * (∑ j : Fin n, (a j) ^ 2) ^ 2)

lemma zFin_def (n : ℕ) (lam : ℝ) (β : ℕ → ℝ) :
    zFin n lam β = ∫ a : Fin n → ℝ,
      (∏ j : Fin n, (Real.sqrt (Real.pi / β j.1))⁻¹) *
        Real.exp (-∑ j : Fin n, β j.1 * (a j) ^ 2 - lam * (∑ j : Fin n, (a j) ^ 2) ^ 2) := by
  rfl

@[simp]
lemma zFin_zero_dim (lam : ℝ) (β : ℕ → ℝ) : zFin 0 lam β = 1 := by
  simp [zFin_def, volume_pi, Measure.real_def]

/-- Complex-valued finite-dimensional quartic integral `Z_n(λ, β)` permitting shifted/negative
spectral modes `β_r(Λ)`. -/
noncomputable def zFinC (n : ℕ) (lam : ℝ) (β : ℕ → ℝ) : ℂ :=
  ∫ a : Fin n → ℝ,
    (∏ j : Fin n, (((Real.pi : ℂ) / (β j.1 : ℂ)) ^ ((1 : ℂ) / 2))⁻¹) *
      Complex.exp (-∑ j : Fin n, (β j.1 : ℂ) * (a j : ℂ) ^ 2 -
        (lam : ℂ) * (∑ j : Fin n, (a j : ℂ) ^ 2) ^ 2)

lemma zFinC_def (n : ℕ) (lam : ℝ) (β : ℕ → ℝ) :
    zFinC n lam β = ∫ a : Fin n → ℝ,
      (∏ j : Fin n, (((Real.pi : ℂ) / (β j.1 : ℂ)) ^ ((1 : ℂ) / 2))⁻¹) *
        Complex.exp (-∑ j : Fin n, (β j.1 : ℂ) * (a j : ℂ) ^ 2 -
          (lam : ℂ) * (∑ j : Fin n, (a j : ℂ) ^ 2) ^ 2) := by rfl

@[simp]
lemma zFinC_zero_dim (lam : ℝ) (β : ℕ → ℝ) : zFinC 0 lam β = 1 := by
  simp [zFinC_def, volume_pi, Measure.real_def]

/-- Limiting quartic partition function `Z(λ, β) = lim_{n → ∞} Z_n(λ, β)` when it exists. -/
noncomputable def zLim (lam : ℝ) (β : ℕ → ℝ) : ℝ :=
  limUnder Filter.atTop (fun n ↦ zFin n lam β)

lemma zLim_def (lam : ℝ) (β : ℕ → ℝ) :
    zLim lam β = limUnder Filter.atTop (fun n ↦ zFin n lam β) := by rfl

/-- Complex limiting quartic partition function `Z(λ, β) = lim_{n → ∞} Z_n(λ, β)`. -/
noncomputable def zLimC (lam : ℝ) (β : ℕ → ℝ) : ℂ :=
  limUnder Filter.atTop (fun n ↦ zFinC n lam β)

lemma zLimC_def (lam : ℝ) (β : ℕ → ℝ) :
    zLimC lam β = limUnder Filter.atTop (fun n ↦ zFinC n lam β) := by rfl

end Papers.arxiv_2504_12818
