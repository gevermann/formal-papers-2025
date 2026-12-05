module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kengo Suzuki and Takeshi Iwashita, "A Nested Krylov Method Using Half-Precision Arithmetic",
arXiv:2505.20719 (2025-05-27), https://arxiv.org/abs/2505.20719v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See README.md. -/

public import Papers.arxiv_2505_20719.RichardsonAdaptive

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Algorithm 1: Adaptive Weight-Updating Richardson

Formalization of Algorithm 1, its cumulative-average weight
invariant, Rayleigh-quotient spectral enclosure, adaptive contraction stability, and multi-level
weight separation from Suzuki and Iwashita, *A Nested Krylov Method Using Half-Precision
Arithmetic* (`arXiv:2505.20719v1`).

## Main declarations

- `Papers.arxiv_2505_20719.AdaptiveWeights`, `Papers.arxiv_2505_20719.adaptiveRichardsonInner`,
  `Papers.arxiv_2505_20719.adaptiveRichardsonCall`,
  `Papers.arxiv_2505_20719.adaptiveRichardsonRun`,
  `Papers.arxiv_2505_20719.adaptiveRichardsonRun_callCount_and_weights`,
  `Papers.arxiv_2505_20719.localOptimalWeight_mem_Icc_of_posDef`,
  `Papers.arxiv_2505_20719.adaptiveRichardsonRun_l2_opNorm_lt_one`,
  `Papers.arxiv_2505_20719.adaptiveRichardsonRun_residual_contraction`,
  `Papers.arxiv_2505_20719.exists_precond_weight_separation_fin_two`,
  `Papers.arxiv_2505_20719.exists_adaptive_weight_exceeds_two_div_max_fin_two`.

## Source correspondence

- `fxr.tex`, Section 4.3, Algorithm 1 (`\label{alg:richardson}`,
  `fxr.tex:271-293, 321-337`): cumulative-average weight update, Rayleigh-quotient enclosure,
  and multi-level weight separation.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2505_20719

/-! ### 3. Algorithm 1: Adaptive Weight-Updating Richardson -/

/-- State for Algorithm 1: current step weights `ω_0, …, ω_{m₄ - 1}`
and invocation counter `callCount`. -/
@[ext]
structure AdaptiveWeights (m₄ : ℕ) where
  /-- Current Richardson weights `ω_0, …, ω_{m₄ - 1}`. -/
  weights : Fin m₄ → ℝ
  /-- Invocation counter (`c_ntr` in Algorithm 1). -/
  callCount : ℕ

namespace AdaptiveWeights

/-- Initial state before the first call of Algorithm 1: all weights `1` and `callCount = 1`. -/
def init (m₄ : ℕ) : AdaptiveWeights m₄ where
  weights := fun _ ↦ 1
  callCount := 1

@[simp, grind =]
theorem init_weights (m₄ : ℕ) : (init m₄).weights = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem init_callCount (m₄ : ℕ) : (init m₄).callCount = 1 := rfl

end AdaptiveWeights

section AdaptiveAlgorithm

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Inner loop of Algorithm 1 (`\label{alg:richardson}`, lines 282–291) after `k` steps starting
from `z₀ = 0` and initial weight vector `ω`. -/
noncomputable def adaptiveRichardsonInner {m₄ : ℕ} (A M : Matrix I I ℝ) (c callCount : ℕ)
    (v : EuclideanSpace ℝ I) (ω : Fin m₄ → ℝ) :
    ℕ → EuclideanSpace ℝ I × (Fin m₄ → ℝ)
  | 0 => (0, ω)
  | k + 1 =>
    let prev := adaptiveRichardsonInner A M c callCount v ω k
    if hk : k < m₄ then
      let r := v - A.toEuclideanLin prev.1
      let idx : Fin m₄ := ⟨k, hk⟩
      if callCount % c = 0 then
        let ω' := localOptimalWeight A M r
        let l : ℝ := ((callCount / c : ℕ) : ℝ)
        (precondRichardsonLinStep A M ω' v prev.1,
          Function.update prev.2 idx ((l * prev.2 idx + ω') / (l + 1)))
      else
        (precondRichardsonLinStep A M (prev.2 idx) v prev.1, prev.2)
    else prev

@[simp, grind =]
theorem adaptiveRichardsonInner_zero {m₄ : ℕ} (A M : Matrix I I ℝ) (c callCount : ℕ)
    (v : EuclideanSpace ℝ I) (ω : Fin m₄ → ℝ) :
    adaptiveRichardsonInner A M c callCount v ω 0 = (0, ω) := rfl

/-- Definitional step expansion of `Papers.arxiv_2505_20719.adaptiveRichardsonInner`. -/
theorem adaptiveRichardsonInner_succ {m₄ : ℕ} (A M : Matrix I I ℝ) (c callCount : ℕ)
    (v : EuclideanSpace ℝ I) (ω : Fin m₄ → ℝ) (k : ℕ) :
    adaptiveRichardsonInner A M c callCount v ω (k + 1) =
      let prev := adaptiveRichardsonInner A M c callCount v ω k
      if hk : k < m₄ then
        let r := v - A.toEuclideanLin prev.1
        let idx : Fin m₄ := ⟨k, hk⟩
        if callCount % c = 0 then
          let ω' := localOptimalWeight A M r
          let l : ℝ := ((callCount / c : ℕ) : ℝ)
          (precondRichardsonLinStep A M ω' v prev.1,
            Function.update prev.2 idx ((l * prev.2 idx + ω') / (l + 1)))
        else
          (precondRichardsonLinStep A M (prev.2 idx) v prev.1, prev.2)
      else prev := rfl

private lemma adaptiveRichardsonInner_snd_of_le {m₄ : ℕ} (A M : Matrix I I ℝ) (c callCount : ℕ)
    (v : EuclideanSpace ℝ I) (ω : Fin m₄ → ℝ) {k : ℕ} (j : Fin m₄) (hkj : k ≤ j.1) :
    (adaptiveRichardsonInner A M c callCount v ω k).2 j = ω j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adaptiveRichardsonInner_succ]
    dsimp only
    split_ifs with hk hmod
    · dsimp only
      have hlt : (⟨k, hk⟩ : Fin m₄) < j := by
        simp [Fin.lt_def]
        omega
      rw [Function.update_of_ne (Fin.ne_of_gt hlt)]
      exact ih (Nat.le_of_succ_le hkj)
    · exact ih (Nat.le_of_succ_le hkj)
    · exact ih (Nat.le_of_succ_le hkj)

private lemma adaptiveRichardsonInner_snd_of_lt {m₄ : ℕ} (A M : Matrix I I ℝ) (c callCount : ℕ)
    (v : EuclideanSpace ℝ I) (ω : Fin m₄ → ℝ) {k : ℕ} (j : Fin m₄) (hjk : j.1 < k) :
    (adaptiveRichardsonInner A M c callCount v ω k).2 j =
      if callCount % c = 0 then
        let l : ℝ := ((callCount / c : ℕ) : ℝ)
        let r := v - A.toEuclideanLin (adaptiveRichardsonInner A M c callCount v ω j.1).1
        (l * ω j + localOptimalWeight A M r) / (l + 1)
      else ω j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [adaptiveRichardsonInner_succ]
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
    · by_cases hk : k < m₄
      · simp only [hk, ↓reduceDIte]
        by_cases hmod : callCount % c = 0
        · simp only [hmod, ↓reduceIte]
          have hne : j ≠ ⟨k, hk⟩ := Fin.ne_of_lt hlt
          rw [Function.update_of_ne hne, ih hlt]
          simp only [hmod, ↓reduceIte]
        · simp only [hmod, ↓reduceIte]
          rw [ih hlt]
          simp only [hmod, ↓reduceIte]
      · simp only [hk, ↓reduceDIte]
        exact ih hlt
    · have hk : k < m₄ := heq ▸ j.isLt
      have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
      simp only [hk, ↓reduceDIte]
      by_cases hmod : callCount % c = 0
      · simp only [hmod, ↓reduceIte]
        have hprev := adaptiveRichardsonInner_snd_of_le A M c callCount v ω (k := k) j (by omega)
        rw [← hj_eq, Function.update_self, hprev]
        simp only [← heq]
      · simp only [hmod, ↓reduceIte]
        exact adaptiveRichardsonInner_snd_of_le A M c callCount v ω (k := k) j (by omega)

/-- Exact weight formula after completing the `m₄`-step inner loop of Algorithm 1. -/
theorem adaptiveRichardsonInner_weights_eq {m₄ : ℕ} (A M : Matrix I I ℝ) (c callCount : ℕ)
    (v : EuclideanSpace ℝ I) (ω : Fin m₄ → ℝ) (j : Fin m₄) :
    (adaptiveRichardsonInner A M c callCount v ω m₄).2 j =
      if callCount % c = 0 then
        let l : ℝ := ((callCount / c : ℕ) : ℝ)
        let r := v - A.toEuclideanLin (adaptiveRichardsonInner A M c callCount v ω j.1).1
        (l * ω j + localOptimalWeight A M r) / (l + 1)
      else ω j :=
  adaptiveRichardsonInner_snd_of_lt A M c callCount v ω j j.isLt

/-- On non-update calls (`callCount % c ≠ 0`), `adaptiveRichardsonInner` agrees with
`precondRichardsonLinSeq` using the fixed weights `ω`. -/
theorem adaptiveRichardsonInner_fst_of_mod_ne {m₄ : ℕ} (A M : Matrix I I ℝ) {c callCount : ℕ}
    (hmod : callCount % c ≠ 0) (v : EuclideanSpace ℝ I) (ω : Fin m₄ → ℝ) {k : ℕ} (hk : k ≤ m₄) :
    (adaptiveRichardsonInner A M c callCount v ω k).1 =
      precondRichardsonLinSeq A M (fun i ↦ if hi : i < m₄ then ω ⟨i, hi⟩ else 0) v 0 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < m₄ := hk
    rw [adaptiveRichardsonInner_succ, precondRichardsonLinSeq_succ]
    simp only [hlt, ↓reduceDIte, hmod, ↓reduceIte, ih hlt.le,
      adaptiveRichardsonInner_snd_of_le A M c callCount v ω ⟨k, hlt⟩ le_rfl]

/-- Complete single call of Algorithm 1 (`\label{alg:richardson}`, lines 278–292). -/
noncomputable def adaptiveRichardsonCall {m₄ : ℕ} (A M : Matrix I I ℝ) (c : ℕ)
    (v : EuclideanSpace ℝ I) (st : AdaptiveWeights m₄) :
    EuclideanSpace ℝ I × AdaptiveWeights m₄ :=
  let ω₀ : Fin m₄ → ℝ := if st.callCount = 1 then fun _ ↦ 1 else st.weights
  let res := adaptiveRichardsonInner A M c st.callCount v ω₀ m₄
  (res.1, ⟨res.2, st.callCount + 1⟩)

/-- Definitional expansion of `Papers.arxiv_2505_20719.adaptiveRichardsonCall`. -/
theorem adaptiveRichardsonCall_def {m₄ : ℕ} (A M : Matrix I I ℝ) (c : ℕ)
    (v : EuclideanSpace ℝ I) (st : AdaptiveWeights m₄) :
    adaptiveRichardsonCall A M c v st =
      let ω₀ : Fin m₄ → ℝ := if st.callCount = 1 then fun _ ↦ 1 else st.weights
      let res := adaptiveRichardsonInner A M c st.callCount v ω₀ m₄
      (res.1, ⟨res.2, st.callCount + 1⟩) := rfl

/-- Iterated execution of Algorithm 1 across right-hand sides `v : ℕ → EuclideanSpace ℝ I`
starting from `AdaptiveWeights.init m₄` (`callCount = 1`). Returns the `AdaptiveWeights` state
after `t` calls. -/
noncomputable def adaptiveRichardsonRun (m₄ : ℕ) (A M : Matrix I I ℝ) (c : ℕ)
    (v : ℕ → EuclideanSpace ℝ I) : ℕ → AdaptiveWeights m₄
  | 0 => AdaptiveWeights.init m₄
  | t + 1 => (adaptiveRichardsonCall A M c (v t) (adaptiveRichardsonRun m₄ A M c v t)).2

@[simp, grind =]
theorem adaptiveRichardsonRun_zero (m₄ : ℕ) (A M : Matrix I I ℝ) (c : ℕ)
    (v : ℕ → EuclideanSpace ℝ I) :
    adaptiveRichardsonRun m₄ A M c v 0 = AdaptiveWeights.init m₄ := rfl

@[simp, grind =]
theorem adaptiveRichardsonRun_succ (m₄ : ℕ) (A M : Matrix I I ℝ) (c : ℕ)
    (v : ℕ → EuclideanSpace ℝ I) (t : ℕ) :
    adaptiveRichardsonRun m₄ A M c v (t + 1) =
      (adaptiveRichardsonCall A M c (v t) (adaptiveRichardsonRun m₄ A M c v t)).2 := rfl

/-- Inner residual vector `v t - A z_k` at step `k : Fin m₄` of call `t` along
`adaptiveRichardsonRun`. -/
noncomputable def adaptiveRichardsonRunResidual {m₄ : ℕ} (A M : Matrix I I ℝ) (c : ℕ)
    (v : ℕ → EuclideanSpace ℝ I) (t : ℕ) (k : Fin m₄) : EuclideanSpace ℝ I :=
  let st := adaptiveRichardsonRun m₄ A M c v t
  let z := (adaptiveRichardsonInner A M c st.callCount (v t) st.weights k.1).1
  v t - A.toEuclideanLin z

/-- Definitional expansion of `Papers.arxiv_2505_20719.adaptiveRichardsonRunResidual`. -/
theorem adaptiveRichardsonRunResidual_def {m₄ : ℕ} (A M : Matrix I I ℝ) (c : ℕ)
    (v : ℕ → EuclideanSpace ℝ I) (t : ℕ) (k : Fin m₄) :
    adaptiveRichardsonRunResidual A M c v t k =
      let st := adaptiveRichardsonRun m₄ A M c v t
      let z := (adaptiveRichardsonInner A M c st.callCount (v t) st.weights k.1).1
      v t - A.toEuclideanLin z := rfl

/-- Locally optimal weight $\omega'^{(j)}_k$ observed at the `j`-th update call (call index
`(j + 1) * c - 1`) for inner step `k : Fin m₄`. -/
noncomputable def adaptiveObservedWeight {m₄ : ℕ} (A M : Matrix I I ℝ) (c : ℕ)
    (v : ℕ → EuclideanSpace ℝ I) (j : ℕ) (k : Fin m₄) : ℝ :=
  localOptimalWeight A M (adaptiveRichardsonRunResidual A M c v ((j + 1) * c - 1) k)

/-- Definitional expansion of `Papers.arxiv_2505_20719.adaptiveObservedWeight`. -/
theorem adaptiveObservedWeight_def {m₄ : ℕ} (A M : Matrix I I ℝ) (c : ℕ)
    (v : ℕ → EuclideanSpace ℝ I) (j : ℕ) (k : Fin m₄) :
    adaptiveObservedWeight A M c v j k =
      localOptimalWeight A M (adaptiveRichardsonRunResidual A M c v ((j + 1) * c - 1) k) := rfl

private lemma adaptiveRichardsonRun_callCount (m₄ : ℕ) (A M : Matrix I I ℝ) (c : ℕ)
    (v : ℕ → EuclideanSpace ℝ I) (t : ℕ) :
    (adaptiveRichardsonRun m₄ A M c v t).callCount = t + 1 := by
  induction t with
  | zero => simp
  | succ t ih => simp [adaptiveRichardsonCall_def, ih]

/-- **Cumulative-average invariant of Algorithm 1 (`fxr.tex:325`)**: for every update period
`c ≥ 1` and every step `t : ℕ`, after `t` calls from `callCount = 1`, `callCount = t + 1`, the
update count is `l = t / c`, and each weight `ω_k` equals the exact arithmetic mean of the initial
weight `1` and the `l` observed local minimizers:
$$\omega_k = \frac{1 + \sum_{j = 0}^{l - 1} \omega'^{(j)}_k}{l + 1}.$$ -/
theorem adaptiveRichardsonRun_callCount_and_weights (m₄ : ℕ) (A M : Matrix I I ℝ) {c : ℕ}
    (hc : 1 ≤ c) (v : ℕ → EuclideanSpace ℝ I) (t : ℕ) :
    (adaptiveRichardsonRun m₄ A M c v t).callCount = t + 1 ∧
      ∀ k : Fin m₄, (adaptiveRichardsonRun m₄ A M c v t).weights k =
        (1 + ∑ j ∈ Finset.range (t / c), adaptiveObservedWeight A M c v j k) /
          (((t / c : ℕ) : ℝ) + 1) := by
  refine ⟨adaptiveRichardsonRun_callCount m₄ A M c v t, ?_⟩
  induction t with
  | zero =>
    intro k
    have hc0 : 0 / c = 0 := Nat.zero_div c
    simp [hc0]
  | succ t ih =>
    intro k
    have hcnt : (adaptiveRichardsonRun m₄ A M c v t).callCount = t + 1 :=
      adaptiveRichardsonRun_callCount m₄ A M c v t
    have hinit :
        (if (adaptiveRichardsonRun m₄ A M c v t).callCount = 1 then fun _ : Fin m₄ ↦ (1 : ℝ)
          else (adaptiveRichardsonRun m₄ A M c v t).weights) =
          (adaptiveRichardsonRun m₄ A M c v t).weights := by
      rw [hcnt]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · simp [ht0]
    rw [adaptiveRichardsonRun_succ, adaptiveRichardsonCall_def]
    dsimp only
    rw [hinit, adaptiveRichardsonInner_weights_eq, hcnt]
    by_cases hmod : (t + 1) % c = 0
    · simp only [hmod, ↓reduceIte]
      have hdvd : c ∣ t + 1 := Nat.dvd_of_mod_eq_zero hmod
      let m : ℕ := (t + 1) / c
      have hm_eq : m * c = t + 1 := Nat.div_mul_cancel hdvd
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos t) hdvd) hc
      let j₀ : ℕ := m - 1
      have hj₀_succ : j₀ + 1 = m := Nat.sub_add_cancel hm_pos
      have ht_eq : t = (j₀ + 1) * c - 1 := by
        have hmc : (j₀ + 1) * c = t + 1 := by rw [hj₀_succ, hm_eq]
        omega
      have ht_div : t / c = j₀ := by
        rw [ht_eq]
        have hlt : j₀ * c ≤ (j₀ + 1) * c - 1 := by
          rw [Nat.add_mul, one_mul]
          omega
        have hup : (j₀ + 1) * c - 1 < (j₀ + 1) * c := by
          rw [Nat.add_mul, one_mul]
          omega
        have h1 : j₀ ≤ ((j₀ + 1) * c - 1) / c :=
          (Nat.le_div_iff_mul_le hc).mpr hlt
        have h2 : ((j₀ + 1) * c - 1) / c < j₀ + 1 := (Nat.div_lt_iff_lt_mul hc).mpr hup
        omega
      have hih_k := ih k
      rw [ht_div] at hih_k
      have hm_ne : ((j₀ : ℝ) + 1) ≠ 0 := by positivity
      have hobs :
          localOptimalWeight A M
              (v t - A.toEuclideanLin (adaptiveRichardsonInner A M c (t + 1) (v t)
                (adaptiveRichardsonRun m₄ A M c v t).weights k.1).1) =
            adaptiveObservedWeight A M c v j₀ k := by
        rw [adaptiveObservedWeight_def, adaptiveRichardsonRunResidual_def]
        dsimp only
        have hcnt' :
            (adaptiveRichardsonRun m₄ A M c v ((j₀ + 1) * c - 1)).callCount = t + 1 := by
          rw [adaptiveRichardsonRun_callCount, ← ht_eq]
        rw [hcnt']
        simp only [← ht_eq]
      have ht1_div : (t + 1) / c = j₀ + 1 := hj₀_succ.symm
      change (((m : ℕ) : ℝ) * (adaptiveRichardsonRun m₄ A M c v t).weights k + _) /
          (((m : ℕ) : ℝ) + 1) = _
      rw [← hj₀_succ, hih_k, hobs, ht1_div]
      push_cast
      rw [mul_div_cancel₀ _ hm_ne, add_assoc, ← Finset.sum_range_succ]
    · simp only [hmod, ↓reduceIte]
      have hnot : ¬ c ∣ t + 1 := fun hd ↦ hmod (Nat.mod_eq_zero_of_dvd hd)
      have hdiv_eq : (t + 1) / c = t / c := by
        simpa [hnot] using Nat.succ_div (a := t) (b := c)
      rw [hdiv_eq]
      exact ih k

end AdaptiveAlgorithm

section SpectralEnclosure

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma inner_and_norm_sq_eq_sum_eigenvalues {B : Matrix I I ℝ} (hB : B.IsHermitian)
    (r : EuclideanSpace ℝ I) :
    let b := hB.eigenvectorBasis
    ⟪r, B.toEuclideanLin r⟫_ℝ = ∑ j : I, hB.eigenvalues j * (b.repr r j) ^ 2 ∧
      ‖B.toEuclideanLin r‖ ^ 2 = ∑ j : I, (hB.eigenvalues j) ^ 2 * (b.repr r j) ^ 2 := by
  dsimp only
  set b := hB.eigenvectorBasis
  let c : I → ℝ := fun j ↦ b.repr r j
  have hr_repr : ∑ j : I, c j • b j = r := by
    simp_rw [c, b.repr_apply_apply]
    exact b.sum_repr' r
  have h1 : ⟪r, B.toEuclideanLin r⟫_ℝ = ∑ j : I, hB.eigenvalues j * (c j) ^ 2 := by
    conv_lhs => rw [← hr_repr]
    simpa [b, Real.norm_eq_abs, sq_abs] using
      hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  have hBr : B.toEuclideanLin r = ∑ j : I, (c j * hB.eigenvalues j) • b j := by
    conv_lhs => rw [← hr_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, show B.toEuclideanLin (b j) = hB.eigenvalues j • b j from
      by simp [b], smul_smul, mul_comm]
  have h2 : ‖B.toEuclideanLin r‖ ^ 2 = ∑ j : I, (hB.eigenvalues j) ^ 2 * (c j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hBr, b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [starRingEnd_apply, star_trivial]
    ring
  exact ⟨h1, h2⟩

/-- **Rayleigh-quotient enclosure (`fxr.tex:328`)**: if `(A * M).PosDef` over `ℝ` with real
spectrum contained in `Set.Icc μ L` (`0 < μ ≤ L`), then every nonzero residual `r ≠ 0` satisfies
$1 / L \le \mathrm{localOptimalWeight}\; A\; M\; r \le 1 / \mu$. -/
theorem localOptimalWeight_mem_Icc_of_posDef {A M : Matrix I I ℝ} (hAM : (A * M).PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hspec : spectrum ℝ (A * M) ⊆ Set.Icc μ L)
    {r : EuclideanSpace ℝ I} (hr : r ≠ 0) :
    localOptimalWeight A M r ∈ Set.Icc (1 / L) (1 / μ) := by
  let B := A * M
  have hB : B.PosDef := hAM
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hμL
  have hAB_r : A.toEuclideanLin (M.toEuclideanLin r) = B.toEuclideanLin r := by
    simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hBr_ne : B.toEuclideanLin r ≠ 0 := by
    intro h0
    have hmul : B *ᵥ r.ofLp = 0 := by
      simpa [Matrix.toLpLin_apply] using congr_arg WithLp.ofLp h0
    have hr0 : r.ofLp = 0 :=
      Matrix.mulVec_injective_iff_isUnit.mpr hB.isUnit (hmul.trans (Matrix.mulVec_zero _).symm)
    exact hr (WithLp.ofLp_injective 2 hr0)
  have hnorm_pos : 0 < ‖B.toEuclideanLin r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hBr_ne)
  obtain ⟨hinner, hnorm⟩ := inner_and_norm_sq_eq_sum_eigenvalues hB.isHermitian r
  let b := hB.isHermitian.eigenvectorBasis
  have heig_bounds : ∀ j : I, μ ≤ hB.isHermitian.eigenvalues j ∧
      hB.isHermitian.eigenvalues j ≤ L := fun j ↦
    hspec (hB.isHermitian.eigenvalues_mem_spectrum_real j)
  have hlow_sum : ‖B.toEuclideanLin r‖ ^ 2 ≤ L * ⟪r, B.toEuclideanLin r⟫_ℝ := by
    rw [hnorm, hinner, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_pos : 0 < hB.isHermitian.eigenvalues j := hB.eigenvalues_pos j
    have hj_le : hB.isHermitian.eigenvalues j ≤ L := (heig_bounds j).2
    have hsq : hB.isHermitian.eigenvalues j ^ 2 ≤ L * hB.isHermitian.eigenvalues j := by nlinarith
    calc hB.isHermitian.eigenvalues j ^ 2 * (b.repr r j) ^ 2
        ≤ (L * hB.isHermitian.eigenvalues j) * (b.repr r j) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = L * (hB.isHermitian.eigenvalues j * (b.repr r j) ^ 2) := by ring
  have hup_sum : μ * ⟪r, B.toEuclideanLin r⟫_ℝ ≤ ‖B.toEuclideanLin r‖ ^ 2 := by
    rw [hnorm, hinner, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_pos : 0 < hB.isHermitian.eigenvalues j := hB.eigenvalues_pos j
    have hj_ge : μ ≤ hB.isHermitian.eigenvalues j := (heig_bounds j).1
    have hsq : μ * hB.isHermitian.eigenvalues j ≤ hB.isHermitian.eigenvalues j ^ 2 := by nlinarith
    calc μ * (hB.isHermitian.eigenvalues j * (b.repr r j) ^ 2)
        = (μ * hB.isHermitian.eigenvalues j) * (b.repr r j) ^ 2 := by ring
      _ ≤ hB.isHermitian.eigenvalues j ^ 2 * (b.repr r j) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  rw [Set.mem_Icc, localOptimalWeight_real_eq, hAB_r, real_inner_self_eq_norm_sq]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hL_pos hnorm_pos]
    linarith
  · rw [div_le_div_iff₀ hnorm_pos hμ]
    linarith

/-- **Adaptive weight enclosure (`fxr.tex:328`)**: along any Algorithm 1 trajectory where the
observed residuals at update calls are nonzero, every weight
`(adaptiveRichardsonRun m₄ A M c v t).weights k` stays inside
`Set.Icc (min 1 (1 / L)) (max 1 (1 / μ))` (and hence is strictly positive). -/
theorem adaptiveRichardsonRun_weights_mem_Icc (m₄ : ℕ) {A M : Matrix I I ℝ} (hAM : (A * M).PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hspec : spectrum ℝ (A * M) ⊆ Set.Icc μ L)
    {c : ℕ} (hc : 1 ≤ c) (v : ℕ → EuclideanSpace ℝ I) (t : ℕ) (k : Fin m₄)
    (hres : ∀ j ∈ Finset.range (t / c),
      adaptiveRichardsonRunResidual A M c v ((j + 1) * c - 1) k ≠ 0) :
    (adaptiveRichardsonRun m₄ A M c v t).weights k ∈ Set.Icc (min 1 (1 / L)) (max 1 (1 / μ)) ∧
      0 < (adaptiveRichardsonRun m₄ A M c v t).weights k := by
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hμL
  have hmin_pos : 0 < min (1 : ℝ) (1 / L) := lt_min zero_lt_one (one_div_pos.mpr hL_pos)
  obtain ⟨-, hweights⟩ := adaptiveRichardsonRun_callCount_and_weights m₄ A M hc v t
  rw [hweights k]
  let l : ℕ := t / c
  have hden_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hobs_mem : ∀ j ∈ Finset.range l,
      adaptiveObservedWeight A M c v j k ∈ Set.Icc (min 1 (1 / L)) (max 1 (1 / μ)) := by
    intro j hj
    have hmem := localOptimalWeight_mem_Icc_of_posDef hAM hμ hμL hspec (hres j hj)
    rw [← adaptiveObservedWeight_def] at hmem
    exact ⟨le_trans (min_le_right _ _) hmem.1, le_trans hmem.2 (le_max_right _ _)⟩
  have hsum_lo : (l : ℝ) * min 1 (1 / L) ≤
      ∑ j ∈ Finset.range l, adaptiveObservedWeight A M c v j k := by
    calc (l : ℝ) * min 1 (1 / L)
        = ∑ _j ∈ Finset.range l, min (1 : ℝ) (1 / L) := by simp
      _ ≤ ∑ j ∈ Finset.range l, adaptiveObservedWeight A M c v j k :=
          Finset.sum_le_sum fun j hj ↦ (hobs_mem j hj).1
  have hsum_hi : ∑ j ∈ Finset.range l, adaptiveObservedWeight A M c v j k ≤
      (l : ℝ) * max 1 (1 / μ) := by
    calc ∑ j ∈ Finset.range l, adaptiveObservedWeight A M c v j k
        ≤ ∑ _j ∈ Finset.range l, max (1 : ℝ) (1 / μ) :=
          Finset.sum_le_sum fun j hj ↦ (hobs_mem j hj).2
      _ = (l : ℝ) * max 1 (1 / μ) := by simp
  have hlo : min 1 (1 / L) ≤
      (1 + ∑ j ∈ Finset.range l, adaptiveObservedWeight A M c v j k) / ((l : ℝ) + 1) := by
    rw [le_div_iff₀ hden_pos]
    have h1 : min (1 : ℝ) (1 / L) ≤ 1 := min_le_left _ _
    linarith
  have hhi : (1 + ∑ j ∈ Finset.range l, adaptiveObservedWeight A M c v j k) / ((l : ℝ) + 1) ≤
      max 1 (1 / μ) := by
    rw [div_le_iff₀ hden_pos]
    have h1 : (1 : ℝ) ≤ max 1 (1 / μ) := le_max_left _ _
    linarith
  exact ⟨⟨hlo, hhi⟩, lt_of_lt_of_le hmin_pos hlo⟩

/-- **Adaptive strict operator contraction (`fxr.tex:328`)**: if `(A * M).PosDef` with eigenvalues
in `Set.Icc μ L`, `1 < 2 / L`, and `1 / μ < 2 / L` (equivalently `max 1 (1 / μ) < 2 / L`), then
every adaptive weight satisfies `ω_k ∈ Set.Ioo 0 (2 / L)` and strict `ℓ₂` operator contraction
`‖1 - ω_k • (A * M)‖ < 1` holds for all `t`. -/
theorem adaptiveRichardsonRun_l2_opNorm_lt_one (m₄ : ℕ) {A M : Matrix I I ℝ}
    (hAM : (A * M).PosDef) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hspec : spectrum ℝ (A * M) ⊆ Set.Icc μ L) (hL2 : 1 < 2 / L) (hμL2 : 1 / μ < 2 / L)
    {c : ℕ} (hc : 1 ≤ c) (v : ℕ → EuclideanSpace ℝ I) (t : ℕ) (k : Fin m₄)
    (hres : ∀ j ∈ Finset.range (t / c),
      adaptiveRichardsonRunResidual A M c v ((j + 1) * c - 1) k ≠ 0) :
    (adaptiveRichardsonRun m₄ A M c v t).weights k ∈ Set.Ioo 0 (2 / L) ∧
      ‖(1 : Matrix I I ℝ) - (adaptiveRichardsonRun m₄ A M c v t).weights k • (A * M)‖ < 1 := by
  obtain ⟨⟨_, hhi⟩, hpos⟩ :=
    adaptiveRichardsonRun_weights_mem_Icc m₄ hAM hμ hμL hspec hc v t k hres
  have hmem : (adaptiveRichardsonRun m₄ A M c v t).weights k ∈ Set.Ioo 0 (2 / L) :=
    ⟨hpos, lt_of_le_of_lt hhi (max_lt hL2 hμL2)⟩
  exact ⟨hmem, (Matrix.PosDef.l2_opNorm_one_sub_smul_lt_one hAM hμ hμL hspec hmem).2.2⟩

/-- **Strict residual contraction at every non-update step**: under the adaptive contraction
hypotheses, at every non-update call `(t + 1) % c ≠ 0`, each inner step `k : Fin m₄` with nonzero
residual `r_k ≠ 0` strictly reduces `‖r_{k+1}‖ < ‖r_k‖`. -/
theorem adaptiveRichardsonRun_residual_contraction (m₄ : ℕ) {A M : Matrix I I ℝ}
    (hAM : (A * M).PosDef) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hspec : spectrum ℝ (A * M) ⊆ Set.Icc μ L) (hL2 : 1 < 2 / L) (hμL2 : 1 / μ < 2 / L)
    {c : ℕ} (hc : 1 ≤ c) (v : ℕ → EuclideanSpace ℝ I) {t : ℕ} (hmod : (t + 1) % c ≠ 0)
    (k : Fin m₄)
    (hres : ∀ j ∈ Finset.range (t / c),
      adaptiveRichardsonRunResidual A M c v ((j + 1) * c - 1) k ≠ 0)
    (hrk : adaptiveRichardsonRunResidual A M c v t k ≠ 0) :
    let st := adaptiveRichardsonRun m₄ A M c v t
    let z_next := (adaptiveRichardsonInner A M c st.callCount (v t) st.weights (k.1 + 1)).1
    ‖v t - A.toEuclideanLin z_next‖ < ‖adaptiveRichardsonRunResidual A M c v t k‖ := by
  dsimp only
  have hcnt : (adaptiveRichardsonRun m₄ A M c v t).callCount = t + 1 :=
    adaptiveRichardsonRun_callCount m₄ A M c v t
  have hmod' : (adaptiveRichardsonRun m₄ A M c v t).callCount % c ≠ 0 := by rwa [hcnt]
  have hnorm_lt :=
    (adaptiveRichardsonRun_l2_opNorm_lt_one m₄ hAM hμ hμL hspec hL2 hμL2 hc v t k hres).2
  let st := adaptiveRichardsonRun m₄ A M c v t
  have hmod'' : st.callCount % c ≠ 0 := hmod'
  let zk := (adaptiveRichardsonInner A M c st.callCount (v t) st.weights k.1).1
  let rk := adaptiveRichardsonRunResidual A M c v t k
  have hz_next :
      (adaptiveRichardsonInner A M c st.callCount (v t) st.weights (k.1 + 1)).1 =
        precondRichardsonLinStep A M (st.weights k) (v t) zk := by
    rw [adaptiveRichardsonInner_succ]
    simp only [k.isLt, ↓reduceDIte, hmod'', ↓reduceIte,
      adaptiveRichardsonInner_snd_of_le A M c st.callCount (v t) st.weights k le_rfl]
    rfl
  have hres_next : v t - A.toEuclideanLin
      (adaptiveRichardsonInner A M c st.callCount (v t) st.weights (k.1 + 1)).1 =
      (1 - st.weights k • (A * M)).toEuclideanLin rk := by
    rw [hz_next, precondRichardsonLinStep_def, map_add, map_smul, sub_add_eq_sub_sub]
    have hrk_eq : v t - A.toEuclideanLin zk = rk := by
      simp [rk, adaptiveRichardsonRunResidual_def, st, zk]
    rw [hrk_eq, map_sub, map_smul]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one, Matrix.toLpLin_mul_same]
  rw [hres_next]
  have hrk_pos : 0 < ‖rk‖ := norm_pos_iff.mpr hrk
  calc ‖(1 - st.weights k • (A * M)).toEuclideanLin rk‖
      ≤ ‖(1 : Matrix I I ℝ) - st.weights k • (A * M)‖ * ‖rk‖ :=
        ((1 : Matrix I I ℝ) - st.weights k • (A * M)).l2_opNorm_mulVec rk
    _ < 1 * ‖rk‖ := mul_lt_mul_of_pos_right hnorm_lt hrk_pos
    _ = ‖rk‖ := one_mul _

/-- Specialization of `adaptiveRichardsonRun_l2_opNorm_lt_one` when `1 ≤ μ` and `1 < 2 / L`
(equivalently `1 ≤ μ ≤ L < 2`), where `1 / μ ≤ 1 < 2 / L` holds automatically. -/
theorem adaptiveRichardsonRun_l2_opNorm_lt_one_of_one_le (m₄ : ℕ) {A M : Matrix I I ℝ}
    (hAM : (A * M).PosDef) {μ L : ℝ} (hμ1 : 1 ≤ μ) (hμL : μ ≤ L)
    (hspec : spectrum ℝ (A * M) ⊆ Set.Icc μ L) (hL2 : 1 < 2 / L) {c : ℕ} (hc : 1 ≤ c)
    (v : ℕ → EuclideanSpace ℝ I) (t : ℕ) (k : Fin m₄)
    (hres : ∀ j ∈ Finset.range (t / c),
      adaptiveRichardsonRunResidual A M c v ((j + 1) * c - 1) k ≠ 0) :
    (adaptiveRichardsonRun m₄ A M c v t).weights k ∈ Set.Ioo 0 (2 / L) ∧
      ‖(1 : Matrix I I ℝ) - (adaptiveRichardsonRun m₄ A M c v t).weights k • (A * M)‖ < 1 :=
  adaptiveRichardsonRun_l2_opNorm_lt_one m₄ hAM (lt_of_lt_of_le zero_lt_one hμ1) hμL hspec hL2
    ((div_le_one (lt_of_lt_of_le zero_lt_one hμ1)).mpr hμ1 |>.trans_lt hL2) hc v t k hres

end SpectralEnclosure

section Witnesses

/-- **Multi-level weight separation witness (`fxr.tex:335-337`)**: on `Fin 2`, two distinct
positive-definite preconditioners `P₁ ≠ P₂` yield distinct locally optimal Richardson weights and
distinct Algorithm 1 adaptive weights after one update cycle. -/
theorem exists_precond_weight_separation_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
    let r : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    P₁ ≠ P₂ ∧
      localOptimalWeight A P₁ r ≠ localOptimalWeight A P₂ r ∧
      (adaptiveRichardsonRun 2 A P₁ 1 (fun _ ↦ r) 1).weights 0 ≠
        (adaptiveRichardsonRun 2 A P₂ 1 (fun _ ↦ r) 1).weights 0 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
  set P₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  set P₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
  set r : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hP_ne : P₁ ≠ P₂ := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [P₁, P₂] at h00
  have hAP₁ : A.toEuclideanLin (P₁.toEuclideanLin r) = (2 : ℝ) • r := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, P₁, r, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hAP₂ : A.toEuclideanLin (P₂.toEuclideanLin r) = (4 : ℝ) • r := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, P₂, r, Matrix.toLpLin_apply, EuclideanSpace.single] ; norm_num
  have hr_norm : ‖r‖ = 1 := by simp [r]
  have hw₁ : localOptimalWeight A P₁ r = 1 / 2 := by
    rw [localOptimalWeight_real_eq, hAP₁, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hr_norm]
    norm_num
  have hw₂ : localOptimalWeight A P₂ r = 1 / 4 := by
    rw [localOptimalWeight_real_eq, hAP₂, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hr_norm]
    norm_num
  have hloc_ne : localOptimalWeight A P₁ r ≠ localOptimalWeight A P₂ r := by
    rw [hw₁, hw₂]
    norm_num
  have hrun₁ : (adaptiveRichardsonRun 2 A P₁ 1 (fun _ ↦ r) 1).weights 0 = 3 / 4 := by
    rw [adaptiveRichardsonRun_succ, adaptiveRichardsonCall_def]
    dsimp only
    rw [adaptiveRichardsonRun_zero, AdaptiveWeights.init_callCount, AdaptiveWeights.init_weights]
    simp only [↓reduceIte, adaptiveRichardsonInner_weights_eq, Nat.mod_one, Nat.div_one,
      Nat.cast_one, Fin.val_zero, adaptiveRichardsonInner_zero, map_zero, sub_zero, one_mul, hw₁]
    norm_num
  have hrun₂ : (adaptiveRichardsonRun 2 A P₂ 1 (fun _ ↦ r) 1).weights 0 = 5 / 8 := by
    rw [adaptiveRichardsonRun_succ, adaptiveRichardsonCall_def]
    dsimp only
    rw [adaptiveRichardsonRun_zero, AdaptiveWeights.init_callCount, AdaptiveWeights.init_weights]
    simp only [↓reduceIte, adaptiveRichardsonInner_weights_eq, Nat.mod_one, Nat.div_one,
      Nat.cast_one, Fin.val_zero, adaptiveRichardsonInner_zero, map_zero, sub_zero, one_mul, hw₂]
    norm_num
  refine ⟨hP_ne, hloc_ne, ?_⟩
  rw [hrun₁, hrun₂]
  norm_num

/-- **Sharpness counterexample for adaptive stability**: when `1 < 2 / L` (`L = 3 / 2 < 2`) holds
without `1 / μ < 2 / L` (`μ = 1 / 10`), Algorithm 1 starting along the slow eigenvector `e₀` can
produce `ω₀ > 2 / L` and a non-contractive operator `1 < ‖1 - ω₀ • (A * 1)‖`. -/
theorem exists_adaptive_weight_exceeds_two_div_max_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 3 / 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let r : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (A * M).PosDef ∧
      spectrum ℝ (A * M) ⊆ Set.Icc (1 / 10 : ℝ) (3 / 2) ∧
      (1 : ℝ) < 2 / (3 / 2) ∧
      2 / (3 / 2 : ℝ) < (adaptiveRichardsonRun 1 A M 1 (fun _ ↦ r) 1).weights 0 ∧
      1 < ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (adaptiveRichardsonRun 1 A M 1 (fun _ ↦ r) 1).weights 0 • (A * M)‖ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 3 / 2]
  set M : Matrix (Fin 2) (Fin 2) ℝ := 1
  set r : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hAM_eq : A * M = A := Matrix.mul_one A
  have hPD : (A * M).PosDef := by
    rw [hAM_eq]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hspec : spectrum ℝ (A * M) ⊆ Set.Icc (1 / 10 : ℝ) (3 / 2) := by
    intro x hx
    rw [hAM_eq, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det] at hx
    have hdet : (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).det = 0 := by
      by_contra hne
      exact hx (isUnit_iff_ne_zero.mpr hne)
    have hdiag : (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) =
        Matrix.diagonal (fun j : Fin 2 ↦ x - ![1 / 10, 3 / 2] j) := by
      ext a b
      by_cases hab : a = b <;> simp [A, hab]
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two, mul_eq_zero] at hdet
    rcases hdet with h0 | h1
    · rw [sub_eq_zero.mp h0]
      norm_num
    · rw [sub_eq_zero.mp h1]
      norm_num
  have hAr : A.toEuclideanLin (M.toEuclideanLin r) = (1 / 10 : ℝ) • r := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, M, r, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hr_norm : ‖r‖ = 1 := by simp [r]
  have hw : localOptimalWeight A M r = 10 := by
    rw [localOptimalWeight_real_eq, hAr, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hr_norm]
    norm_num
  have hrun : (adaptiveRichardsonRun 1 A M 1 (fun _ ↦ r) 1).weights 0 = 11 / 2 := by
    rw [adaptiveRichardsonRun_succ, adaptiveRichardsonCall_def]
    dsimp only
    rw [adaptiveRichardsonRun_zero, AdaptiveWeights.init_callCount, AdaptiveWeights.init_weights]
    simp only [↓reduceIte, adaptiveRichardsonInner_weights_eq, Nat.mod_one, Nat.div_one,
      Nat.cast_one, Fin.val_zero, adaptiveRichardsonInner_zero, map_zero, sub_zero, one_mul, hw]
    norm_num
  have hnorm_gt : 1 < ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - (11 / 2 : ℝ) • (A * M)‖ := by
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    have hact : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (11 / 2 : ℝ) • (A * M)).toEuclideanLin e₁ =
        (-29 / 4 : ℝ) • e₁ := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [A, M, e₁, Matrix.toLpLin_apply, EuclideanSpace.single] ; norm_num
    have hle := ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (11 / 2 : ℝ) • (A * M)).l2_opNorm_mulVec e₁
    rw [show (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (((1 : Matrix (Fin 2) (Fin 2) ℝ) - (11 / 2 : ℝ) • (A * M)) *ᵥ e₁.ofLp) =
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (11 / 2 : ℝ) • (A * M)).toEuclideanLin e₁ from rfl,
      hact, norm_smul, he₁_norm, Real.norm_eq_abs] at hle
    norm_num at hle
    rw [hAM_eq]
    linarith
  refine ⟨hPD, hspec, by norm_num, ?_, ?_⟩
  · rw [hrun]
    norm_num
  · rwa [hrun]

end Witnesses


end Papers.arxiv_2505_20719
