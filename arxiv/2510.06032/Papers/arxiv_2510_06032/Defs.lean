module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "A Generalisation on Erdős
   Distinct Subset Sums Problem", arXiv:2510.06032, https://arxiv.org/abs/2510.06032. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Definitions, Lattice Conversion, and $\ell^p$-Ball Geometry

This module formalizes the foundational definitions and geometric volume/surface formulas from
Zijie Gu's "A Generalisation on Erdős Distinct Subset Sums Problem" (`arXiv:2510.06032`):

## Main declarations

* `IsBoundedDistinctSubsetSum`: an $M$-bounded sequence $(a_1, \dots, a_n)$ in $\mathbb{Z}^k$
  whose $2^n$ subset sums are pairwise distinct.
* `minDistinctSubsetSumBound`: the minimum integer $M$ admitting an $M$-bounded distinct subset sum
  sequence of length $n$ in $\mathbb{Z}^k$.
* `uniformSignMeasure`, `subsetSumShiftVec`, `injective_subsetSumShiftVec`: the centered
  $\pm \frac{1}{2}$ random vector $X = \sum_{i=1}^n \epsilon_i a_i$ and its shift bijection with
  subset sums on the shifted integer lattice $\mathbb{Z}^k - \frac{1}{2}\sum_i a_i$.
* `pNormSpace`, `pNormBall`, `pNormBallVolume`, `volume_pNormBall`: the $k$-dimensional
  $p$-normed space $(\mathbb{R}^k, \|\cdot\|_p)$ and exact ball volume formula.
* `pNormSurfaceArea`, `hasDerivAt_pNormBallVolume`, `pNormSurface_euclidean_counterexample`:
  the $p$-norm Minkowski boundary area $\frac{d}{dR} V_{k,p}(R)$ together with a counterexample
  showing it differs from Euclidean $1$-dimensional Hausdorff measure on the $2$-dimensional
  $\ell^1$ unit sphere.

## Source correspondence

* `main.tex:48-56` (Definition 1.1): `IsBoundedDistinctSubsetSum`, `minDistinctSubsetSumBound`.
* `main.tex:84-95` (Section 2): `uniformSignMeasure`, `subsetSumShiftVec`.
* `main.tex:108-117` (Definition 3.1): `pNormSpace`, `pNormBall`.
* `main.tex:119-129` (Proposition `\ref{thm:pnorm-volume}`): `volume_pNormBall`.
* `main.tex:131-136` (Proposition `\ref{thm:pnorm-surface}`): `hasDerivAt_pNormBallVolume`,
  `pNormSurface_euclidean_counterexample`.

## Formalization Notes

* Proposition `\ref{thm:pnorm-surface}` (`main.tex:131-136`) identifies the surface area of the
  $p$-norm sphere with $\frac{d}{dR} V_{k,p}(R)$. This equals the $p$-norm Minkowski boundary
  content (used in radial integration), whereas the Euclidean $(k-1)$-dimensional Hausdorff
  measure $\mathcal{H}^{k-1}$ of $\partial B_{k,p}(R)$ differs for $k \ge 2$ and $p \neq 2$
  (for $k=2, p=1, R=1$, $\mathcal{H}^1(\partial B_{2,1}(1)) = 4\sqrt{2} > 4$).
-/

public section

namespace Papers.arxiv_2510_06032

open MeasureTheory Real ENNReal

/-! ### Bounded Distinct Subset Sum Sequences -/

/-- A sequence `a : Fin n → Fin k → ℤ` is an `M`-bounded distinct subset sum sequence in `ℤ^k` if
every coordinate lies in `[0, M]` and all `2^n` subset sums are pairwise distinct. -/
@[expose]
def IsBoundedDistinctSubsetSum {n k : ℕ} (M : ℕ) (a : Fin n → Fin k → ℤ) : Prop :=
  (∀ i j, 0 ≤ a i j ∧ a i j ≤ (M : ℤ)) ∧
    Function.Injective (fun A : Finset (Fin n) ↦ ∑ i ∈ A, a i)

theorem isBoundedDistinctSubsetSum_def {n k : ℕ} (M : ℕ) (a : Fin n → Fin k → ℤ) :
    IsBoundedDistinctSubsetSum M a ↔
      (∀ i j, 0 ≤ a i j ∧ a i j ≤ (M : ℤ)) ∧
        Function.Injective (fun A : Finset (Fin n) ↦ ∑ i ∈ A, a i) :=
  Iff.rfl

/-- Coordinatewise monotonicity of `IsBoundedDistinctSubsetSum` in the bound `M`. -/
theorem IsBoundedDistinctSubsetSum.mono {n k M₁ M₂ : ℕ} {a : Fin n → Fin k → ℤ}
    (h : IsBoundedDistinctSubsetSum M₁ a) (hM : M₁ ≤ M₂) :
    IsBoundedDistinctSubsetSum M₂ a :=
  ⟨fun i j ↦ ⟨(h.1 i j).1, (h.1 i j).2.trans (Int.ofNat_le.mpr hM)⟩, h.2⟩

private lemma sum_two_pow_lt {s : Finset ℕ} {m : ℕ} (hm : ∀ x ∈ s, x < m) :
    ∑ x ∈ s, 2 ^ x < 2 ^ m := by
  induction m generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ Nat.not_lt_zero _ (hm x hx)
    simp [hs]
  | succ m ih =>
    by_cases hmem : m ∈ s
    · have hs' : ∀ x ∈ s.erase m, x < m := fun x hx ↦
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hm x (Finset.mem_of_mem_erase hx)))
          (Finset.ne_of_mem_erase hx)
      have hsub := ih hs'
      have hsum : ∑ x ∈ s, 2 ^ x = 2 ^ m + ∑ x ∈ s.erase m, 2 ^ x := by
        rw [← Finset.add_sum_erase s _ hmem]
      omega
    · have hs' : ∀ x ∈ s, x < m := fun x hx ↦
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hm x hx)) fun hxm ↦ hmem (hxm ▸ hx)
      exact (ih hs').trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))

private lemma finset_sum_two_pow_lt_of_max {n : ℕ} {A B : Finset (Fin n)} {m : Fin n}
    (hmA : m ∈ A) (hmB : m ∉ B) (hgt : ∀ i : Fin n, m < i → (i ∈ A ↔ i ∈ B)) :
    ∑ i ∈ B, (2 : ℕ) ^ (i : ℕ) < ∑ i ∈ A, (2 : ℕ) ^ (i : ℕ) := by
  classical
  have hsplitA :
      ∑ i ∈ A, 2 ^ (i : ℕ) =
        ∑ i ∈ A with m < i, 2 ^ (i : ℕ) + 2 ^ (m : ℕ) + ∑ i ∈ A with i < m, 2 ^ (i : ℕ) := by
    have h1 := Finset.sum_filter_add_sum_filter_not A (fun i ↦ m < i) (fun i ↦ 2 ^ (i : ℕ))
    have hflt : A.filter (fun i ↦ ¬m < i) = insert m (A.filter (fun i ↦ i < m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert, not_lt]
      constructor
      · rintro ⟨hi, him⟩
        rcases eq_or_lt_of_le him with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hi, hlt⟩
      · rintro (rfl | ⟨hi, hlt⟩)
        · exact ⟨hmA, le_rfl⟩
        · exact ⟨hi, hlt.le⟩
    rw [hflt, Finset.sum_insert (by simp)] at h1
    omega
  have hsplitB :
      ∑ i ∈ B, 2 ^ (i : ℕ) =
        ∑ i ∈ B with m < i, 2 ^ (i : ℕ) + ∑ i ∈ B with i < m, 2 ^ (i : ℕ) := by
    have h1 := Finset.sum_filter_add_sum_filter_not B (fun i ↦ m < i) (fun i ↦ 2 ^ (i : ℕ))
    have hflt : B.filter (fun i ↦ ¬m < i) = B.filter (fun i ↦ i < m) := by
      ext i
      simp only [Finset.mem_filter, not_lt]
      exact ⟨fun ⟨hi, him⟩ ↦ ⟨hi, lt_of_le_of_ne him fun h ↦ hmB (h ▸ hi)⟩,
        fun ⟨hi, hlt⟩ ↦ ⟨hi, hlt.le⟩⟩
    rw [hflt] at h1
    exact h1.symm
  have hfilter : A.filter (fun i ↦ m < i) = B.filter (fun i ↦ m < i) := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hiA, him⟩ ↦ ⟨(hgt i him).mp hiA, him⟩,
      fun ⟨hiB, him⟩ ↦ ⟨(hgt i him).mpr hiB, him⟩⟩
  have hltB : ∑ i ∈ B with i < m, 2 ^ (i : ℕ) < 2 ^ (m : ℕ) := by
    let s := (B.filter (fun i ↦ i < m)).image Fin.val
    have hsum_eq : ∑ i ∈ B with i < m, 2 ^ (i : ℕ) = ∑ x ∈ s, 2 ^ x := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      exact Fin.ext hxy
    rw [hsum_eq]
    apply sum_two_pow_lt
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2
  rw [hsplitA, hsplitB, hfilter]
  omega

private lemma finset_sum_two_pow_inj (n : ℕ) :
    Function.Injective (fun A : Finset (Fin n) ↦ ∑ i ∈ A, (2 : ℕ) ^ (i : ℕ)) := by
  classical
  intro A B hAB
  by_contra hne
  let diff : Finset (Fin n) := (A \ B) ∪ (B \ A)
  have hdiff_ne : diff.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext i
    have hnot : i ∉ diff := by simp [hemp]
    simp only [diff, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hnot
    exact ⟨hnot.1, hnot.2⟩
  let m := diff.max' hdiff_ne
  have hm_mem : m ∈ diff := Finset.max'_mem diff hdiff_ne
  have hgt_eq : ∀ i : Fin n, m < i → (i ∈ A ↔ i ∈ B) := by
    intro i him
    have hnot : i ∉ diff := fun hi ↦ not_le_of_gt him (Finset.le_max' diff i hi)
    simp only [diff, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hnot
    exact ⟨hnot.1, hnot.2⟩
  rcases Finset.mem_union.mp hm_mem with h1 | h2
  · have hm' := Finset.mem_sdiff.mp h1
    exact absurd hAB (ne_of_gt (finset_sum_two_pow_lt_of_max hm'.1 hm'.2 hgt_eq))
  · have hm' := Finset.mem_sdiff.mp h2
    have hgt_eq' : ∀ i : Fin n, m < i → (i ∈ B ↔ i ∈ A) := fun i hi ↦ (hgt_eq i hi).symm
    exact absurd hAB (ne_of_lt (finset_sum_two_pow_lt_of_max hm'.1 hm'.2 hgt_eq'))

/-- For every `n` and every dimension `k > 0`, there exists a `2^n`-bounded distinct subset sum
sequence in `ℤ^k` (namely `a_i = (2^i, 0, ..., 0)`). -/
theorem exists_isBoundedDistinctSubsetSum (n : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ a : Fin n → Fin k → ℤ, IsBoundedDistinctSubsetSum (2 ^ n) a := by
  let j0 : Fin k := ⟨0, hk⟩
  refine ⟨fun i j ↦ if j = j0 then (2 ^ (i : ℕ) : ℤ) else 0, ?_, ?_⟩
  · intro i j
    dsimp only
    split_ifs with h
    · refine ⟨by positivity, ?_⟩
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt i.isLt))
    · simp
  · intro A B hAB
    have hj0 := congr_fun hAB j0
    simp only [Finset.sum_apply, ↓reduceIte] at hj0
    have hnat : ∑ i ∈ A, (2 : ℕ) ^ (i : ℕ) = ∑ i ∈ B, (2 : ℕ) ^ (i : ℕ) := by exact_mod_cast hj0
    exact finset_sum_two_pow_inj n hnat

/-- The minimum integer `M` admitting an `M`-bounded distinct subset sum sequence of length `n`
in `ℤ^k`. -/
@[expose]
noncomputable def minDistinctSubsetSumBound (n k : ℕ) : ℕ :=
  sInf {M : ℕ | ∃ a : Fin n → Fin k → ℤ, IsBoundedDistinctSubsetSum M a}

theorem minDistinctSubsetSumBound_def (n k : ℕ) :
    minDistinctSubsetSumBound n k =
      sInf {M : ℕ | ∃ a : Fin n → Fin k → ℤ, IsBoundedDistinctSubsetSum M a} :=
  rfl

/-- For `k > 0`, `minDistinctSubsetSumBound n k` admits an `M`-bounded distinct subset sum
sequence. -/
theorem minDistinctSubsetSumBound_spec (n : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ a : Fin n → Fin k → ℤ, IsBoundedDistinctSubsetSum (minDistinctSubsetSumBound n k) a :=
  Nat.sInf_mem (s := {M : ℕ | ∃ a : Fin n → Fin k → ℤ, IsBoundedDistinctSubsetSum M a})
    ⟨2 ^ n, exists_isBoundedDistinctSubsetSum n hk⟩

/-- Any `M` admitting a bounded distinct subset sum sequence is at least
`minDistinctSubsetSumBound n k`. -/
theorem minDistinctSubsetSumBound_le {n k M : ℕ} {a : Fin n → Fin k → ℤ}
    (ha : IsBoundedDistinctSubsetSum M a) :
    minDistinctSubsetSumBound n k ≤ M :=
  Nat.sInf_le ⟨a, ha⟩

/-! ### Centered $\pm 1/2$ Conversion and Shifted Lattice -/

/-- Sample space of `n` independent `±1/2` signs (`true` encodes `+1/2`, `false` encodes `-1/2`). -/
abbrev signSampleSpace (n : ℕ) : Type := Fin n → Bool

/-- The centered `±1/2` weight attached to a boolean sign. -/
@[expose]
noncomputable def signWeight (b : Bool) : ℝ := if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

@[simp]
theorem signWeight_true : signWeight true = (1 / 2 : ℝ) := rfl

@[simp]
theorem signWeight_false : signWeight false = -(1 / 2 : ℝ) := rfl

/-- Absolute value of `signWeight b` is always `1 / 2`. -/
theorem abs_signWeight (b : Bool) : |signWeight b| = 1 / 2 := by
  cases b <;> norm_num

/-- Square of `signWeight b` is always `1 / 4`. -/
theorem signWeight_sq (b : Bool) : signWeight b ^ 2 = 1 / 4 := by
  cases b <;> norm_num

/-- Uniform probability mass function on `Fin n → Bool`. -/
@[expose]
noncomputable def uniformSignPMF (n : ℕ) : PMF (signSampleSpace n) :=
  PMF.ofFintype (fun _ ↦ (2 : ℝ≥0∞)⁻¹ ^ n) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, ← ENNReal.inv_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by positivity) (by simp))

@[simp]
theorem uniformSignPMF_apply (n : ℕ) (ω : signSampleSpace n) :
    uniformSignPMF n ω = (2 : ℝ≥0∞)⁻¹ ^ n :=
  rfl

/-- Uniform probability measure on `Fin n → Bool` (`±1/2` i.i.d. signs). -/
noncomputable def uniformSignMeasure (n : ℕ) : Measure (signSampleSpace n) :=
  (uniformSignPMF n).toMeasure

/-- Probability measure instance for `uniformSignMeasure n`. -/
instance instIsProbabilityMeasureUniformSign (n : ℕ) :
    IsProbabilityMeasure (uniformSignMeasure n) :=
  PMF.toMeasure.isProbabilityMeasure (uniformSignPMF n)

/-- Integration against `uniformSignMeasure n` equals `2^(-n)` times the finite sum over all
sign configurations. -/
theorem integral_uniformSignMeasure {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : signSampleSpace n → E) :
    ∫ ω, f ω ∂(uniformSignMeasure n) = (2 : ℝ)⁻¹ ^ n • ∑ ω, f ω := by
  rw [uniformSignMeasure, PMF.integral_eq_sum]
  simp only [uniformSignPMF_apply, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [← Finset.smul_sum]

/-- Real-valued expectation formula under `uniformSignMeasure n`. -/
theorem integral_uniformSignMeasure_real {n : ℕ} (f : signSampleSpace n → ℝ) :
    ∫ ω, f ω ∂(uniformSignMeasure n) = (2 : ℝ)⁻¹ ^ n * ∑ ω, f ω :=
  integral_uniformSignMeasure f

/-- Centered random vector $X(\omega) = \sum_{i=1}^n \epsilon_i(\omega) a_i \in \mathbb{R}^k$. -/
@[expose]
noncomputable def subsetSumShiftVec {n k : ℕ} (a : Fin n → Fin k → ℤ) (ω : signSampleSpace n) :
    Fin k → ℝ :=
  fun j ↦ ∑ i : Fin n, signWeight (ω i) * (a i j : ℝ)

theorem subsetSumShiftVec_apply {n k : ℕ} (a : Fin n → Fin k → ℤ) (ω : signSampleSpace n)
    (j : Fin k) :
    subsetSumShiftVec a ω j = ∑ i : Fin n, signWeight (ω i) * (a i j : ℝ) :=
  rfl

/-- Canonical equivalence between subsets of `Fin n` and sign configurations `Fin n → Bool`. -/
@[expose]
def subsetEquivSign (n : ℕ) : Finset (Fin n) ≃ signSampleSpace n where
  toFun A i := decide (i ∈ A)
  invFun ω := Finset.univ.filter (fun i ↦ ω i = true)
  left_inv A := by ext i; simp
  right_inv ω := by ext i; simp

@[simp]
theorem subsetEquivSign_apply {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    subsetEquivSign n A i = decide (i ∈ A) :=
  rfl

@[simp]
theorem subsetEquivSign_symm_apply {n : ℕ} (ω : signSampleSpace n) :
    (subsetEquivSign n).symm ω = Finset.univ.filter (fun i ↦ ω i = true) :=
  rfl

/-- Exact conversion identity:
$\sum_{i=1}^n \epsilon_i a_i = \sum_{i \in A} a_i - \frac{1}{2} \sum_{i=1}^n a_i$. -/
theorem subsetSumShiftVec_eq_sub_half_sum {n k : ℕ} (a : Fin n → Fin k → ℤ)
    (A : Finset (Fin n)) (j : Fin k) :
    subsetSumShiftVec a (subsetEquivSign n A) j =
      ((∑ i ∈ A, a i j : ℤ) : ℝ) - (∑ i : Fin n, (a i j : ℝ)) / 2 := by
  rw [subsetSumShiftVec_apply]
  have hsum :
      ∑ i : Fin n, signWeight (subsetEquivSign n A i) * (a i j : ℝ) =
        ∑ i : Fin n, ((if i ∈ A then (a i j : ℝ) else 0) - (a i j : ℝ) / 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ A <;> simp [hi, signWeight] <;> ring
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
  push_cast
  rfl

/-- For a distinct subset sum sequence `a`, `subsetSumShiftVec a` is injective on `Fin n → Bool`. -/
theorem injective_subsetSumShiftVec {n k M : ℕ} {a : Fin n → Fin k → ℤ}
    (ha : IsBoundedDistinctSubsetSum M a) :
    Function.Injective (subsetSumShiftVec a) := by
  intro ω₁ ω₂ hω
  let A₁ := (subsetEquivSign n).symm ω₁
  let A₂ := (subsetEquivSign n).symm ω₂
  have hA : A₁ = A₂ := by
    apply ha.2
    ext j
    have hj := congr_fun hω j
    have h1 := subsetSumShiftVec_eq_sub_half_sum a A₁ j
    have h2 := subsetSumShiftVec_eq_sub_half_sum a A₂ j
    rw [Equiv.apply_symm_apply] at h1 h2
    rw [h1, h2] at hj
    have hint : ((∑ i ∈ A₁, a i j : ℤ) : ℝ) = ((∑ i ∈ A₂, a i j : ℤ) : ℝ) := by linarith
    have hint' : ∑ i ∈ A₁, a i j = ∑ i ∈ A₂, a i j := Int.cast_injective hint
    simpa [Finset.sum_apply] using hint'
  have hω' := congr_arg (subsetEquivSign n) hA
  dsimp only [A₁, A₂] at hω'
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hω'

/-- Every value of `subsetSumShiftVec a` lies in the shifted integer lattice
$\mathbb{Z}^k - \frac{1}{2}\sum_{i=1}^n a_i$. -/
theorem subsetSumShiftVec_mem_shiftedLattice {n k : ℕ} (a : Fin n → Fin k → ℤ)
    (ω : signSampleSpace n) :
    ∃ z : Fin k → ℤ, ∀ j,
      subsetSumShiftVec a ω j = (z j : ℝ) - (∑ i : Fin n, (a i j : ℝ)) / 2 := by
  let A := (subsetEquivSign n).symm ω
  refine ⟨fun j ↦ ∑ i ∈ A, a i j, fun j ↦ ?_⟩
  have h1 := subsetSumShiftVec_eq_sub_half_sum a A j
  dsimp only [A] at h1
  rwa [Equiv.apply_symm_apply] at h1

/-! ### $p$-Normed Spaces, Ball Volume, and Minkowski Surface Content -/

/-- Canonical $k$-dimensional $p$-normed space $(\mathbb{R}^k, \|\cdot\|_p)$ via `PiLp`. -/
abbrev pNormSpace (k : ℕ) (p : ℝ) : Type :=
  PiLp (ENNReal.ofReal p) (fun _ : Fin k ↦ ℝ)

/-- Embed `subsetSumShiftVec a ω` into `pNormSpace k p`. -/
@[expose]
noncomputable def pNormVec {n k : ℕ} (a : Fin n → Fin k → ℤ) (p : ℝ)
    (ω : signSampleSpace n) : pNormSpace k p :=
  WithLp.toLp (ENNReal.ofReal p) (subsetSumShiftVec a ω)

@[simp]
theorem pNormVec_apply {n k : ℕ} (a : Fin n → Fin k → ℤ) (p : ℝ)
    (ω : signSampleSpace n) (j : Fin k) :
    pNormVec a p ω j = subsetSumShiftVec a ω j :=
  rfl

theorem pNormVec_def {n k : ℕ} (a : Fin n → Fin k → ℤ) (p : ℝ)
    (ω : signSampleSpace n) :
    pNormVec a p ω = WithLp.toLp (ENNReal.ofReal p) (subsetSumShiftVec a ω) :=
  rfl

/-- Norm of `pNormVec a p ω` expressed via `WithLp.toLp` on `subsetSumShiftVec a ω`. -/
theorem norm_pNormVec_eq {n k : ℕ} (a : Fin n → Fin k → ℤ) (p : ℝ)
    (ω : signSampleSpace n) :
    ‖pNormVec a p ω‖ = ‖WithLp.toLp (ENNReal.ofReal p) (subsetSumShiftVec a ω)‖ :=
  rfl

/-- Explicit formula for the `p`-norm of `WithLp.toLp (ENNReal.ofReal p) x` when `0 < p`. -/
theorem norm_pNormSpace_eq {k : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin k → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ = (∑ j : Fin k, |x j| ^ p) ^ (1 / p) := by
  have hp_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [PiLp.norm_eq_sum (hp_real.symm ▸ hp)]
  simp [hp_real, Real.norm_eq_abs]

/-- Exact `p`-th power of the `p`-norm of `WithLp.toLp (ENNReal.ofReal p) x` when `0 < p`. -/
theorem norm_rpow_pNormSpace_eq {k : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin k → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) x‖ ^ p = ∑ j : Fin k, |x j| ^ p := by
  rw [norm_pNormSpace_eq hp x, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- The $k$-dimensional $p$-norm ball $B_{k,p}(R) \subseteq \mathbb{R}^k$ of radius $R$. -/
@[expose]
noncomputable def pNormBall (k : ℕ) (p R : ℝ) : Set (Fin k → ℝ) :=
  {x : Fin k → ℝ | ‖WithLp.toLp (ENNReal.ofReal p) x‖ ≤ R}

theorem mem_pNormBall_norm_iff {k : ℕ} {p R : ℝ} (x : Fin k → ℝ) :
    x ∈ pNormBall k p R ↔ ‖WithLp.toLp (ENNReal.ofReal p) x‖ ≤ R :=
  Iff.rfl

theorem mem_pNormBall_iff {k : ℕ} {p R : ℝ} (hp : 0 < p) (x : Fin k → ℝ) :
    x ∈ pNormBall k p R ↔ (∑ j : Fin k, |x j| ^ p) ^ (1 / p) ≤ R := by
  rw [pNormBall, Set.mem_ofPred_eq, norm_pNormSpace_eq hp x]

theorem mem_pNormBall_iff_closedBall {k : ℕ} (p R : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : Fin k → ℝ) :
    x ∈ pNormBall k p R ↔
      WithLp.toLp (ENNReal.ofReal p) x ∈ Metric.closedBall (0 : pNormSpace k p) R := by
  simp [pNormBall, Metric.mem_closedBall, dist_zero_right]

/-- Unit-ball volume constant $C_{k,p} = \frac{(2\Gamma(1+1/p))^k}{\Gamma(1+k/p)}$. -/
@[expose]
noncomputable def pNormBallUnitCoeff (k : ℕ) (p : ℝ) : ℝ :=
  (2 * Real.Gamma (1 + 1 / p)) ^ k / Real.Gamma (1 + (k : ℝ) / p)

theorem pNormBallUnitCoeff_def (k : ℕ) (p : ℝ) :
    pNormBallUnitCoeff k p =
      (2 * Real.Gamma (1 + 1 / p)) ^ k / Real.Gamma (1 + (k : ℝ) / p) :=
  rfl

/-- Closed-form volume $V_{k,p}(R) = C_{k,p} R^k$ of the $k$-dimensional $p$-norm ball. -/
@[expose]
noncomputable def pNormBallVolume (k : ℕ) (p R : ℝ) : ℝ :=
  pNormBallUnitCoeff k p * R ^ k

theorem pNormBallVolume_def (k : ℕ) (p R : ℝ) :
    pNormBallVolume k p R = pNormBallUnitCoeff k p * R ^ k :=
  rfl

/-- Positivity of `pNormBallUnitCoeff k p` for `0 < p`. -/
theorem pNormBallUnitCoeff_pos {k : ℕ} {p : ℝ} (hp : 0 < p) :
    0 < pNormBallUnitCoeff k p := by
  unfold pNormBallUnitCoeff
  have h1 : 0 < 1 + 1 / p := by positivity
  have h2 : 0 < 1 + (k : ℝ) / p := by positivity
  have hg1 : 0 < Real.Gamma (1 + 1 / p) := Real.Gamma_pos_of_pos h1
  have hg2 : 0 < Real.Gamma (1 + (k : ℝ) / p) := Real.Gamma_pos_of_pos h2
  positivity

/-- Nonnegativity of `pNormBallVolume k p R` for `0 < p` and `0 ≤ R`. -/
theorem pNormBallVolume_nonneg {k : ℕ} {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    0 ≤ pNormBallVolume k p R :=
  mul_nonneg (pNormBallUnitCoeff_pos hp).le (pow_nonneg hR k)

/-- Exact Lebesgue volume of the $k$-dimensional $p$-norm ball of radius $R$ for $k > 0$,
$p \ge 1$, and $R \ge 0$. -/
theorem volume_pNormBall {k : ℕ} (hk : 0 < k) {p R : ℝ} (hp : 1 ≤ p) (hR : 0 ≤ R) :
    volume (pNormBall k p R) = ENNReal.ofReal (pNormBallVolume k p R) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hp0 : 0 < p := by linarith
  have heq : pNormBall k p R = {x : Fin k → ℝ | (∑ j : Fin k, |x j| ^ p) ^ (1 / p) ≤ R} := by
    ext x
    exact mem_pNormBall_iff hp0 x
  rw [heq, MeasureTheory.volume_sum_rpow_le (Fin k) hp R, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (pow_nonneg hR k)]
  simp only [pNormBallVolume, pNormBallUnitCoeff]
  ring_nf

/-- Radial surface area (Minkowski boundary content) $S_{k,p}(R) = \frac{d}{dR} V_{k,p}(R)$. -/
@[expose]
noncomputable def pNormSurfaceArea (k : ℕ) (p R : ℝ) : ℝ :=
  (k : ℝ) * pNormBallUnitCoeff k p * R ^ (k - 1)

theorem pNormSurfaceArea_def (k : ℕ) (p R : ℝ) :
    pNormSurfaceArea k p R = (k : ℝ) * pNormBallUnitCoeff k p * R ^ (k - 1) :=
  rfl

/-- The radial derivative of `pNormBallVolume k p` at `R` equals `pNormSurfaceArea k p R`. -/
theorem hasDerivAt_pNormBallVolume (k : ℕ) (p R : ℝ) :
    HasDerivAt (pNormBallVolume k p) (pNormSurfaceArea k p R) R := by
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ k) ((k : ℝ) * R ^ (k - 1)) R := by
    simpa using hasDerivAt_pow k R
  have heq1 : pNormBallVolume k p = fun r : ℝ ↦ pNormBallUnitCoeff k p * r ^ k := rfl
  have heq2 : pNormSurfaceArea k p R = pNormBallUnitCoeff k p * ((k : ℝ) * R ^ (k - 1)) := by
    simp only [pNormSurfaceArea]
    ring
  rw [heq1, heq2]
  exact hpow.const_mul (pNormBallUnitCoeff k p)

/-- Minkowski boundary content formulation of radial ball volume differentiation:
$\lim_{h \to 0^+} \frac{V_{k,p}(R+h) - V_{k,p}(R)}{h} = S_{k,p}(R)$. -/
theorem tendsto_pNormBallVolume_minkowski (k : ℕ) (p R : ℝ) :
    Filter.Tendsto (fun h : ℝ ↦ (pNormBallVolume k p (R + h) - pNormBallVolume k p R) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (pNormSurfaceArea k p R)) := by
  have hd := (hasDerivAt_pNormBallVolume k p R).tendsto_slope_zero_right
  simpa [slope_def_field, div_eq_inv_mul] using hd

/-- Under Euclidean $1$-dimensional Hausdorff measure on $\mathbb{R}^2$, the unit $\ell^1$-sphere
has measure strictly unequal to `pNormSurfaceArea 2 1 1 = 4` (namely $\ge 4\sqrt{2}$). -/
theorem pNormSurface_euclidean_counterexample :
    MeasureTheory.Measure.hausdorffMeasure 1
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| + |x 1| = 1} ≠
        ENNReal.ofReal (pNormSurfaceArea 2 1 1) := by
  let v0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let v1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let v2 : EuclideanSpace ℝ (Fin 2) := -v0
  let v3 : EuclideanSpace ℝ (Fin 2) := -v1
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| + |x 1| = 1}
  let s01 : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ v0 v1 \ {v0, v1}
  let s12 : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ v1 v2 \ {v1, v2}
  let s23 : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ v2 v3 \ {v2, v3}
  let s30 : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ v3 v0 \ {v3, v0}
  have hv0 : v0 0 = 1 ∧ v0 1 = 0 := by simp [v0]
  have hv1 : v1 0 = 0 ∧ v1 1 = 1 := by simp [v1]
  have hv2 : v2 0 = -1 ∧ v2 1 = 0 := by simp [v2, v0]
  have hv3 : v3 0 = 0 ∧ v3 1 = -1 := by simp [v3, v1]
  have hmem_seg : ∀ (u w x : EuclideanSpace ℝ (Fin 2)),
      x ∈ segment ℝ u w → ∃ t ∈ Set.Icc (0 : ℝ) 1,
        x 0 = (1 - t) * u 0 + t * w 0 ∧ x 1 = (1 - t) * u 1 + t * w 1 := by
    intro u w x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_, ?_⟩ <;> simp [smul_eq_mul]
  have hsub01 : s01 ⊆ S := by
    rintro x ⟨hx, _⟩
    rcases hmem_seg v0 v1 x hx with ⟨t, ⟨ht0, ht1⟩, hx0, hx1⟩
    dsimp only [S]
    rw [Set.mem_ofPred_eq, hx0, hx1, hv0.1, hv0.2, hv1.1, hv1.2]
    have h0 : (1 - t) * 1 + t * 0 = 1 - t := by ring
    have h1 : (1 - t) * 0 + t * 1 = t := by ring
    rw [h0, h1, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
    ring
  have hsub12 : s12 ⊆ S := by
    rintro x ⟨hx, _⟩
    rcases hmem_seg v1 v2 x hx with ⟨t, ⟨ht0, ht1⟩, hx0, hx1⟩
    dsimp only [S]
    rw [Set.mem_ofPred_eq, hx0, hx1, hv1.1, hv1.2, hv2.1, hv2.2]
    have h0 : (1 - t) * 0 + t * -1 = -t := by ring
    have h1 : (1 - t) * 1 + t * 0 = 1 - t := by ring
    rw [h0, h1, abs_neg, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
    ring
  have hsub23 : s23 ⊆ S := by
    rintro x ⟨hx, _⟩
    rcases hmem_seg v2 v3 x hx with ⟨t, ⟨ht0, ht1⟩, hx0, hx1⟩
    dsimp only [S]
    rw [Set.mem_ofPred_eq, hx0, hx1, hv2.1, hv2.2, hv3.1, hv3.2]
    have h0 : (1 - t) * -1 + t * 0 = -(1 - t) := by ring
    have h1 : (1 - t) * 0 + t * -1 = -t := by ring
    rw [h0, h1, abs_neg, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
    ring
  have hsub30 : s30 ⊆ S := by
    rintro x ⟨hx, _⟩
    rcases hmem_seg v3 v0 x hx with ⟨t, ⟨ht0, ht1⟩, hx0, hx1⟩
    dsimp only [S]
    rw [Set.mem_ofPred_eq, hx0, hx1, hv3.1, hv3.2, hv0.1, hv0.2]
    have h0 : (1 - t) * 0 + t * 1 = t := by ring
    have h1 : (1 - t) * -1 + t * 0 = -(1 - t) := by ring
    rw [h0, h1, abs_neg, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1)]
    ring
  have hpt_eq : ∀ (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
      x 0 = a → x 1 = b → ∀ (u : EuclideanSpace ℝ (Fin 2)), u 0 = a → u 1 = b → x = u := by
    intro x a b hx0 hx1 u hu0 hu1
    ext j
    fin_cases j <;> simp [hx0, hx1, hu0, hu1]
  have hs01_sign : ∀ x ∈ s01, 0 < x 0 ∧ 0 < x 1 := by
    rintro x ⟨hx, hxne⟩
    rcases hmem_seg v0 v1 x hx with ⟨t, ⟨ht0, ht1⟩, hx0, hx1⟩
    have hx0' : x 0 = 1 - t := by rw [hx0, hv0.1, hv1.1]; ring
    have hx1' : x 1 = t := by rw [hx1, hv0.2, hv1.2]; ring
    have ht0' : 0 < t := lt_of_le_of_ne ht0 fun h ↦
      hxne (Or.inl (hpt_eq x 1 0 (by linarith) (by linarith) v0 hv0.1 hv0.2))
    have ht1' : t < 1 := lt_of_le_of_ne ht1 fun h ↦
      hxne (Or.inr (hpt_eq x 0 1 (by linarith) (by linarith) v1 hv1.1 hv1.2))
    exact ⟨by linarith, by linarith⟩
  have hs12_sign : ∀ x ∈ s12, x 0 < 0 ∧ 0 < x 1 := by
    rintro x ⟨hx, hxne⟩
    rcases hmem_seg v1 v2 x hx with ⟨t, ⟨ht0, ht1⟩, hx0, hx1⟩
    have hx0' : x 0 = -t := by rw [hx0, hv1.1, hv2.1]; ring
    have hx1' : x 1 = 1 - t := by rw [hx1, hv1.2, hv2.2]; ring
    have ht0' : 0 < t := lt_of_le_of_ne ht0 fun h ↦
      hxne (Or.inl (hpt_eq x 0 1 (by linarith) (by linarith) v1 hv1.1 hv1.2))
    have ht1' : t < 1 := lt_of_le_of_ne ht1 fun h ↦
      hxne (Or.inr (hpt_eq x (-1) 0 (by linarith) (by linarith) v2 hv2.1 hv2.2))
    exact ⟨by linarith, by linarith⟩
  have hs23_sign : ∀ x ∈ s23, x 0 < 0 ∧ x 1 < 0 := by
    rintro x ⟨hx, hxne⟩
    rcases hmem_seg v2 v3 x hx with ⟨t, ⟨ht0, ht1⟩, hx0, hx1⟩
    have hx0' : x 0 = -(1 - t) := by rw [hx0, hv2.1, hv3.1]; ring
    have hx1' : x 1 = -t := by rw [hx1, hv2.2, hv3.2]; ring
    have ht0' : 0 < t := lt_of_le_of_ne ht0 fun h ↦
      hxne (Or.inl (hpt_eq x (-1) 0 (by linarith) (by linarith) v2 hv2.1 hv2.2))
    have ht1' : t < 1 := lt_of_le_of_ne ht1 fun h ↦
      hxne (Or.inr (hpt_eq x 0 (-1) (by linarith) (by linarith) v3 hv3.1 hv3.2))
    exact ⟨by linarith, by linarith⟩
  have hs30_sign : ∀ x ∈ s30, 0 < x 0 ∧ x 1 < 0 := by
    rintro x ⟨hx, hxne⟩
    rcases hmem_seg v3 v0 x hx with ⟨t, ⟨ht0, ht1⟩, hx0, hx1⟩
    have hx0' : x 0 = t := by rw [hx0, hv3.1, hv0.1]; ring
    have hx1' : x 1 = -(1 - t) := by rw [hx1, hv3.2, hv0.2]; ring
    have ht0' : 0 < t := lt_of_le_of_ne ht0 fun h ↦
      hxne (Or.inl (hpt_eq x 0 (-1) (by linarith) (by linarith) v3 hv3.1 hv3.2))
    have ht1' : t < 1 := lt_of_le_of_ne ht1 fun h ↦
      hxne (Or.inr (hpt_eq x 1 0 (by linarith) (by linarith) v0 hv0.1 hv0.2))
    exact ⟨by linarith, by linarith⟩
  have hμ_pt : ∀ p : EuclideanSpace ℝ (Fin 2), μH[1] ({p} : Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
    fun p ↦ by
      have h0 : μH[(0 : ℝ)] ({p} : Set (EuclideanSpace ℝ (Fin 2))) = 1 :=
        MeasureTheory.Measure.hausdorffMeasure_zero_singleton p
      rcases MeasureTheory.Measure.hausdorffMeasure_zero_or_top zero_lt_one {p} with h1 | h1
      · exact h1
      · rw [h1] at h0; exact absurd h0 (by simp)
  have hμ_pair : ∀ p q : EuclideanSpace ℝ (Fin 2), μH[1] ({p, q} : Set _) = 0 := fun p q ↦ by
    rw [Set.insert_eq, measure_union_null (hμ_pt p) (hμ_pt q)]
  have hseg_meas : ∀ p q : EuclideanSpace ℝ (Fin 2),
      μH[1] (segment ℝ p q \ {p, q}) = edist p q := fun p q ↦ by
    rw [measure_sdiff_null (hμ_pair p q), ← affineSegment_eq_segment,
      MeasureTheory.hausdorffMeasure_affineSegment]
  have hed : ∀ p q : EuclideanSpace ℝ (Fin 2),
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 2 → edist p q = ENNReal.ofReal √2 := by
    intro p q hpq
    rw [edist_dist, dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hpq]
  have h01 : μH[1] s01 = ENNReal.ofReal √2 := by
    rw [hseg_meas, hed v0 v1 (by rw [hv0.1, hv0.2, hv1.1, hv1.2]; norm_num)]
  have h12 : μH[1] s12 = ENNReal.ofReal √2 := by
    rw [hseg_meas, hed v1 v2 (by rw [hv1.1, hv1.2, hv2.1, hv2.2]; norm_num)]
  have h23 : μH[1] s23 = ENNReal.ofReal √2 := by
    rw [hseg_meas, hed v2 v3 (by rw [hv2.1, hv2.2, hv3.1, hv3.2]; norm_num)]
  have h30 : μH[1] s30 = ENNReal.ofReal √2 := by
    rw [hseg_meas, hed v3 v0 (by rw [hv3.1, hv3.2, hv0.1, hv0.2]; norm_num)]
  have hseg_measSet : ∀ p q : EuclideanSpace ℝ (Fin 2),
      MeasurableSet (segment ℝ p q \ {p, q}) := fun p q ↦ by
    have hclosed : IsClosed (segment ℝ p q) := by
      rw [segment_eq_image]
      have hcont : Continuous (fun θ : ℝ ↦ (1 - θ) • p + θ • q) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      exact (isCompact_Icc.image hcont).isClosed
    exact hclosed.measurableSet.diff (Set.toFinite ({p, q} : Set _)).measurableSet
  have hm12 : MeasurableSet s12 := hseg_measSet v1 v2
  have hm23 : MeasurableSet s23 := hseg_measSet v2 v3
  have hm30 : MeasurableSet s30 := hseg_measSet v3 v0
  have hdisj01_12 : Disjoint s01 s12 := Set.disjoint_left.mpr fun x hx1 hx2 ↦
    not_lt_of_gt (hs01_sign x hx1).1 (hs12_sign x hx2).1
  have hdisj23_30 : Disjoint s23 s30 := Set.disjoint_left.mpr fun x hx1 hx2 ↦
    not_lt_of_gt (hs30_sign x hx2).1 (hs23_sign x hx1).1
  have hdisj_left_right : Disjoint (s01 ∪ s12) (s23 ∪ s30) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have hy1 : 0 < x 1 := by
        rcases hx1 with hx | hx
        · exact (hs01_sign x hx).2
        · exact (hs12_sign x hx).2
      have hy2 : x 1 < 0 := by
        rcases hx2 with hx | hx
        · exact (hs23_sign x hx).2
        · exact (hs30_sign x hx).2
      exact not_lt_of_gt hy1 hy2
  have hle : 4 * ENNReal.ofReal √2 ≤ μH[1] S := by
    calc 4 * ENNReal.ofReal √2
        = (μH[1] s01 + μH[1] s12) + (μH[1] s23 + μH[1] s30) := by
          rw [h01, h12, h23, h30]; ring
      _ = μH[1] (s01 ∪ s12) + μH[1] (s23 ∪ s30) := by
          rw [measure_union hdisj01_12 hm12, measure_union hdisj23_30 hm30]
      _ = μH[1] ((s01 ∪ s12) ∪ (s23 ∪ s30)) := by
          rw [measure_union hdisj_left_right (hm23.union hm30)]
      _ ≤ μH[1] S := measure_mono (Set.union_subset (Set.union_subset hsub01 hsub12)
          (Set.union_subset hsub23 hsub30))
  have hs_val : pNormSurfaceArea 2 1 1 = 4 := by
    simp only [pNormSurfaceArea, pNormBallUnitCoeff, Nat.cast_ofNat, one_div, inv_one, one_pow,
      mul_one]
    norm_num [Real.Gamma_nat_eq_factorial]
  rw [hs_val]
  intro heq
  rw [heq] at hle
  have h4 : (4 : ENNReal) * ENNReal.ofReal √2 = ENNReal.ofReal (4 * √2) := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  rw [h4, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  have hsq : √2 ≤ 1 := by linarith
  have : (2 : ℝ) ≤ 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  norm_num at this

end Papers.arxiv_2510_06032
