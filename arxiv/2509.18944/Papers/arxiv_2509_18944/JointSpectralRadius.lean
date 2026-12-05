module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nadya Nabahi, Vladimir Shpilrain, "Easy estimates of Lyapunov exponents for random products of
matrices", arXiv:2509.18944v5 (2026-07-28), https://arxiv.org/abs/2509.18944. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
public import Papers.arxiv_2509_18944.Theorem2

/-!
# Joint Spectral Radius and Comparison Hierarchy (`arXiv:2509.18944v5`)

This module formalizes the worst-case entrywise growth `G(n)` and relates its `n`-th root limit
`lim_{n → ∞} |G(n)| ^ (1 / n)` to the canonical joint spectral radius
`Matrix.jointSpectralRadius` (`PaperLib.LinearAlgebra.Matrix.JointSpectralRadius`) for a finite
collection of square real matrices (and pairs `{A, B}`) from Section 1 of Nabahi and Shpilrain
(`arXiv:2509.18944v5`), establishing the comparison hierarchy with both the maximal Lyapunov
exponent and the Perron–Frobenius root of the expectation matrix:

1. **Worst-case entry growth and `n`-th root convergence**:
   `jointMaxEntry mats n` defines `sup_ω matrixMaxNorm (randMatProd mats n ω)` (`G(n)`).
   `tendsto_jointMaxEntry_rpow_inv` proves `(jointMaxEntry mats n) ^ (1 / n)` converges as `n → ∞`
   to `Matrix.jointSpectralRadius (Set.range mats)`.
2. **Comparison hierarchy and Corollary 1**:
   * `lyapunovExponent_le_erealLog_jointSpectralRadius`:
     `lyapunovExponent mats ν ≤ erealLog (Matrix.jointSpectralRadius (Set.range mats))`.
   * `perronRoot_le_jointSpectralRadius` and `le_jointSpectralRadius_of_isLargestPosEigenvalue`:
     `Matrix.perronRoot (expectationMatrix mats ν) ≤ Matrix.jointSpectralRadius (Set.range mats)`
     and `μ ≤ Matrix.jointSpectralRadius (Set.range mats)`.
   * Binary specializations `perronRoot_binaryExpectation_le_jointSpectralRadius`,
     `le_binaryJointSpectralRadius_of_isLargestPosEigenvalue`, and
     `binaryLyapunovExponent_le_erealLog_jointSpectralRadius` on `{A, B}`.

## Main declarations

* `Papers.arxiv_2509_18944.jointMaxEntry`,
  `Papers.arxiv_2509_18944.jointMaxEntry_def`,
  `Papers.arxiv_2509_18944.jointMaxEntry_nonneg`,
  `Papers.arxiv_2509_18944.matrixMaxNorm_randMatProd_le_jointMaxEntry`,
  `Papers.arxiv_2509_18944.scaledMaxNorm_randMatProd_le_mul_jointMaxEntry`
* `Papers.arxiv_2509_18944.tendsto_jointMaxEntry_rpow_inv`
* `Papers.arxiv_2509_18944.lyapunovExponent_le_erealLog_jointSpectralRadius`,
  `Papers.arxiv_2509_18944.perronRoot_le_jointSpectralRadius`,
  `Papers.arxiv_2509_18944.le_jointSpectralRadius_of_isLargestPosEigenvalue`
* `Papers.arxiv_2509_18944.range_boolMatChoice`,
  `Papers.arxiv_2509_18944.perronRoot_binaryExpectation_le_jointSpectralRadius`,
  `Papers.arxiv_2509_18944.le_binaryJointSpectralRadius_of_isLargestPosEigenvalue`,
  `Papers.arxiv_2509_18944.binaryLyapunovExponent_le_erealLog_jointSpectralRadius`

## Source correspondence

* `Lyapunov_exp.tex` (`arXiv:2509.18944v5`, 2026-07-28):
  * `Section 1` (Introduction, L119-130): maximum possible entry `G(n)` in a length-`n` product,
    joint spectral radius `lim_{n → ∞} |G(n)| ^ (1 / n)` (`jointMaxEntry`,
    `tendsto_jointMaxEntry_rpow_inv`), and comparison with the Lyapunov exponent and expectation
    spectral radius (`lyapunovExponent_le_erealLog_jointSpectralRadius`,
    `perronRoot_le_jointSpectralRadius`,
    `perronRoot_binaryExpectation_le_jointSpectralRadius`,
    `binaryLyapunovExponent_le_erealLog_jointSpectralRadius`).
  * `Corollary 1` (`\label{spectral}`, L123-128; finite-collection remark at L130): lower bound
    `μ ≤ ρ(A, B)` (and `μ ≤ ρ(A_1, …, A_k)`) by the largest positive eigenvalue `μ` of the
    expectation matrix (`le_binaryJointSpectralRadius_of_isLargestPosEigenvalue`,
    `le_jointSpectralRadius_of_isLargestPosEigenvalue`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology Papers.arxiv_2509_18944

namespace Papers.arxiv_2509_18944

section Algebraic

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Maximum possible entrywise absolute value `G(n) = sup_ω matrixMaxNorm (randMatProd mats n ω)`
over all length-`n` matrix products drawn from a finite family `mats : κ → Matrix ι ι ℝ`. -/
noncomputable def jointMaxEntry (mats : κ → Matrix ι ι ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range fun ω : ℕ → κ ↦ matrixMaxNorm (randMatProd mats n ω))

/-- Explicit unfolding of `jointMaxEntry`. -/
theorem jointMaxEntry_def (mats : κ → Matrix ι ι ℝ) (n : ℕ) :
    jointMaxEntry mats n =
      sSup (Set.range fun ω : ℕ → κ ↦ matrixMaxNorm (randMatProd mats n ω)) := by
  rfl

private lemma bddAbove_range_matrixMaxNorm_randMatProd [Finite κ]
    (mats : κ → Matrix ι ι ℝ) (n : ℕ) :
    BddAbove (Set.range fun ω : ℕ → κ ↦ matrixMaxNorm (randMatProd mats n ω)) := by
  cases nonempty_fintype κ
  refine ⟨(1 + ∑ c : κ, scaledMaxNorm (mats c)) ^ n, ?_⟩
  rintro _ ⟨ω, rfl⟩
  exact matrixMaxNorm_randMatProd_le mats n ω

/-- `jointMaxEntry mats n` is always nonnegative. -/
@[simp]
theorem jointMaxEntry_nonneg [Finite κ] (mats : κ → Matrix ι ι ℝ) (n : ℕ) :
    0 ≤ jointMaxEntry mats n := by
  rcases isEmpty_or_nonempty κ with hemp | hne
  · let _ : IsEmpty (ℕ → κ) := ⟨fun ω ↦ hemp.false (ω 0)⟩
    have hempty : (Set.range fun ω : ℕ → κ ↦ matrixMaxNorm (randMatProd mats n ω)) = ∅ :=
      Set.range_eq_empty _
    rw [jointMaxEntry_def, hempty, Real.sSup_empty]
  · obtain ⟨c₀⟩ := hne
    exact (matrixMaxNorm_nonneg (randMatProd mats n (fun _ ↦ c₀))).trans
      (le_csSup (bddAbove_range_matrixMaxNorm_randMatProd mats n) ⟨fun _ ↦ c₀, rfl⟩)

/-- Every length-`n` product has `matrixMaxNorm` at most `jointMaxEntry mats n`. -/
theorem matrixMaxNorm_randMatProd_le_jointMaxEntry [Finite κ]
    (mats : κ → Matrix ι ι ℝ) (n : ℕ) (ω : ℕ → κ) :
    matrixMaxNorm (randMatProd mats n ω) ≤ jointMaxEntry mats n :=
  le_csSup (bddAbove_range_matrixMaxNorm_randMatProd mats n) ⟨ω, rfl⟩

/-- Every length-`n` product has `scaledMaxNorm` at most `|ι| * jointMaxEntry mats n`. -/
theorem scaledMaxNorm_randMatProd_le_mul_jointMaxEntry [Finite κ]
    (mats : κ → Matrix ι ι ℝ) (n : ℕ) (ω : ℕ → κ) :
    scaledMaxNorm (randMatProd mats n ω) ≤ (Fintype.card ι : ℝ) * jointMaxEntry mats n := by
  rw [scaledMaxNorm_def]
  exact mul_le_mul_of_nonneg_left (matrixMaxNorm_randMatProd_le_jointMaxEntry mats n ω)
    (Nat.cast_nonneg _)

private lemma list_ofFn_prod_eq_randMatProd (mats : κ → Matrix ι ι ℝ) (n : ℕ) (ω : ℕ → κ) :
    (List.ofFn fun r : Fin n ↦ mats (ω r.1)).prod = randMatProd mats n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      randMatProd_succ, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih]

private lemma word_set_matrixMaxNorm_eq_range_randMatProd [Nonempty κ]
    (mats : κ → Matrix ι ι ℝ) (n : ℕ) :
    {x : ℝ | ∃ f : Fin n → Matrix ι ι ℝ,
      (∀ r, f r ∈ Set.range mats) ∧ x = matrixMaxNorm (List.ofFn f).prod} =
      Set.range fun ω : ℕ → κ ↦ matrixMaxNorm (randMatProd mats n ω) := by
  ext x
  constructor
  · rintro ⟨f, hf, rfl⟩
    choose c hc using hf
    let ω : ℕ → κ := fun k ↦ if hk : k < n then c ⟨k, hk⟩ else Classical.arbitrary κ
    have hfun : f = fun r : Fin n ↦ mats (ω r.1) := by
      funext r
      simp [ω, r.2, hc r]
    refine ⟨ω, ?_⟩
    dsimp only
    rw [hfun, list_ofFn_prod_eq_randMatProd]
  · rintro ⟨ω, rfl⟩
    exact ⟨fun r : Fin n ↦ mats (ω r.1), fun r ↦ ⟨ω r.1, rfl⟩,
      congrArg matrixMaxNorm (list_ofFn_prod_eq_randMatProd mats n ω).symm⟩

section EquivNorm

open scoped Matrix.Norms.Operator

/-- **Asymptotic `n`-th root characterization of the joint spectral radius** (`Section 1`):
`(jointMaxEntry mats n) ^ (1 / n)` converges to `Matrix.jointSpectralRadius (Set.range mats)` as
`n → ∞`. -/
theorem tendsto_jointMaxEntry_rpow_inv [Finite κ] (mats : κ → Matrix ι ι ℝ) :
    Tendsto (fun n : ℕ ↦ (jointMaxEntry mats n) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (Matrix.jointSpectralRadius (Set.range mats))) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hzero : ∀ n : ℕ, jointMaxEntry mats n = 0 := fun n ↦ by
      rcases isEmpty_or_nonempty κ with hemp | hne
      · let _ : IsEmpty (ℕ → κ) := ⟨fun ω ↦ hemp.false (ω 0)⟩
        have hempty :
            (Set.range fun ω : ℕ → κ ↦ matrixMaxNorm (randMatProd mats n ω)) = ∅ :=
          Set.range_eq_empty _
        rw [jointMaxEntry_def, hempty, Real.sSup_empty]
      · obtain ⟨c₀⟩ := hne
        refine le_antisymm ?_ (jointMaxEntry_nonneg mats n)
        refine csSup_le ⟨matrixMaxNorm (randMatProd mats n (fun _ ↦ c₀)),
          ⟨fun _ ↦ c₀, rfl⟩⟩ ?_
        rintro _ ⟨ω, rfl⟩
        change matrixMaxNorm (randMatProd mats n ω) ≤ 0
        rw [Subsingleton.elim (randMatProd mats n ω) 0, matrixMaxNorm_zero]
    rw [Matrix.jointSpectralRadius_of_isEmpty]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [hzero n, Real.zero_rpow hn0]
  · rcases isEmpty_or_nonempty κ with hemp | hne
    · have hrange : Set.range mats = ∅ := Set.range_eq_empty _
      let _ : IsEmpty (ℕ → κ) := ⟨fun ω ↦ hemp.false (ω 0)⟩
      have hzero : ∀ n : ℕ, jointMaxEntry mats n = 0 := fun n ↦ by
        have hempty :
            (Set.range fun ω : ℕ → κ ↦ matrixMaxNorm (randMatProd mats n ω)) = ∅ :=
          Set.range_eq_empty _
        rw [jointMaxEntry_def, hempty, Real.sSup_empty]
      rw [hrange, Matrix.jointSpectralRadius_empty]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      rw [hzero n, Real.zero_rpow hn0]
    · have hd : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have ht := Matrix.tendsto_jointSpectralRadius_of_equiv_norm
        (Set.range_nonempty mats) (Set.finite_range mats).isBounded matrixMaxNorm
        (inv_pos.mpr hd) zero_lt_one fun M ↦
          ⟨(inv_mul_le_iff₀ hd).mpr (linftyOpNorm_le_card_mul_matrixMaxNorm M),
            by simpa only [one_mul] using matrixMaxNorm_le_linftyOpNorm M⟩
      refine ht.congr fun n ↦ ?_
      rw [word_set_matrixMaxNorm_eq_range_randMatProd, ← jointMaxEntry_def]

end EquivNorm

end Algebraic

section MeasureBounds

variable {κ ι : Type*} [MeasurableSpace κ] [Finite κ] [DiscreteMeasurableSpace κ]
  [Fintype ι] [DecidableEq ι]

/-- **Lyapunov exponent vs. joint spectral radius**: for any probability measure `ν` on a finite
discrete alphabet `κ`,
`lyapunovExponent mats ν ≤ erealLog (Matrix.jointSpectralRadius (Set.range mats))`. -/
theorem lyapunovExponent_le_erealLog_jointSpectralRadius
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] :
    lyapunovExponent mats ν ≤
      MeasureTheory.erealLog (Matrix.jointSpectralRadius (Set.range mats)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hbot : lyapunovExponent mats ν = ⊥ := by
      obtain ⟨ω, ht⟩ := (ae_tendsto_erealLog_scaledMaxNorm_div_lyapunovExponent mats ν).exists
      have hconst : (fun n : ℕ ↦
          MeasureTheory.erealLog (scaledMaxNorm (randMatProd mats n ω)) / (n : EReal)) =ᶠ[atTop]
          fun _ ↦ (⊥ : EReal) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hzero : scaledMaxNorm (randMatProd mats n ω) = 0 := by
          rw [scaledMaxNorm_def, Fintype.card_eq_zero]
          simp
        have hn_pos : (0 : EReal) < (n : EReal) := by
          rw [← EReal.coe_natCast, EReal.coe_pos]
          exact Nat.cast_pos.mpr hn
        rw [hzero, MeasureTheory.erealLog_zero,
          EReal.bot_div_of_pos_ne_top hn_pos (EReal.coe_ne_top n)]
      exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hconst.symm)
    rw [hbot]
    exact bot_le
  · obtain ⟨ω, ht⟩ := (ae_tendsto_rpow_inv_matrixMaxNorm_lyapunovExponent mats ν).exists
    have hle : (if lyapunovExponent mats ν = ⊥ then 0
        else Real.exp (lyapunovExponent mats ν).toReal) ≤
        Matrix.jointSpectralRadius (Set.range mats) :=
      le_of_tendsto_of_tendsto ht (tendsto_jointMaxEntry_rpow_inv mats)
        (Eventually.of_forall fun n ↦
          Real.rpow_le_rpow (matrixMaxNorm_nonneg _)
            (matrixMaxNorm_randMatProd_le_jointMaxEntry mats n ω)
            (inv_nonneg.mpr (Nat.cast_nonneg n)))
    rw [← erealLog_ite_exp_lyapunovExponent mats ν]
    exact MeasureTheory.erealLog_mono hle

private lemma map_ofReal_pow_eq (M : Matrix ι ι ℝ) (n : ℕ) :
    (M.map Complex.ofReal) ^ n = (M ^ n).map Complex.ofReal := by
  induction n with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

section OperatorNorm

open scoped Matrix.Norms.Operator

/-- **Expectation Perron root vs. joint spectral radius**: for any family `mats : κ → Matrix ι ι ℝ`
and probability measure `ν` on a finite discrete alphabet `κ`,
`Matrix.perronRoot (expectationMatrix mats ν) ≤ Matrix.jointSpectralRadius (Set.range mats)`. -/
theorem perronRoot_le_jointSpectralRadius
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν] :
    Matrix.perronRoot (expectationMatrix mats ν) ≤
      Matrix.jointSpectralRadius (Set.range mats) := by
  rw [Matrix.perronRoot_eq_gelfandRadius (expectationMatrix mats ν)]
  have hpow_le : ∀ n : ℕ, ‖((expectationMatrix mats ν).map Complex.ofReal) ^ n‖ ≤
      (Fintype.card ι : ℝ) * jointMaxEntry mats n := by
    intro n
    have hentry : ∀ i j : ι, |((expectationMatrix mats ν) ^ n) i j| ≤ jointMaxEntry mats n := by
      intro i j
      rw [← integral_randMatProd_apply_eq_pow mats ν n i j]
      calc
        |∫ ω, (randMatProd mats n ω) i j ∂(prodLaw ν)|
          ≤ ∫ ω, |(randMatProd mats n ω) i j| ∂(prodLaw ν) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℕ → κ, jointMaxEntry mats n ∂(prodLaw ν) :=
            integral_mono (integrable_randMatProd_apply mats ν n i j).abs
              (integrable_const _)
              fun ω ↦ (abs_apply_le_matrixMaxNorm _ i j).trans
                (matrixMaxNorm_randMatProd_le_jointMaxEntry mats n ω)
        _ = jointMaxEntry mats n := by simp
    rw [map_ofReal_pow_eq, Matrix.linfty_opNorm_def]
    let B : ℝ≥0 := ⟨(Fintype.card ι : ℝ) * jointMaxEntry mats n,
      mul_nonneg (Nat.cast_nonneg _) (jointMaxEntry_nonneg mats n)⟩
    change (((Finset.univ : Finset ι).sup fun i : ι ↦
      ∑ j : ι, ‖(((expectationMatrix mats ν) ^ n).map Complex.ofReal) i j‖₊ : ℝ≥0) : ℝ) ≤ (B : ℝ)
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    calc
      ∑ j : ι, (‖(((expectationMatrix mats ν) ^ n).map Complex.ofReal) i j‖₊ : ℝ)
        = ∑ j : ι, |((expectationMatrix mats ν) ^ n) i j| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [coe_nnNorm, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ _j : ι, jointMaxEntry mats n :=
            Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (B : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rfl
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ ((Fintype.card ι : ℝ) * jointMaxEntry mats n) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 (Matrix.jointSpectralRadius (Set.range mats))) := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · have h0 : ∀ n : ℕ, (Fintype.card ι : ℝ) * jointMaxEntry mats n = 0 := fun n ↦ by
        rw [Fintype.card_eq_zero]
        simp
      have hjsr0 : Matrix.jointSpectralRadius (Set.range mats) = 0 :=
        Matrix.jointSpectralRadius_of_isEmpty _
      rw [hjsr0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      rw [h0 n, Real.zero_rpow hn0]
    · have hd : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hd_lim : Tendsto (fun n : ℕ ↦ (Fintype.card ι : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hcomp := ((Real.continuous_const_rpow hd.ne').tendsto 0).comp h0
        simpa only [Function.comp_def, Real.rpow_zero] using hcomp
      have hprod := hd_lim.mul (tendsto_jointMaxEntry_rpow_inv mats)
      rw [one_mul] at hprod
      refine hprod.congr fun n ↦ ?_
      rw [Real.mul_rpow hd.le (jointMaxEntry_nonneg mats n)]
  exact le_of_tendsto_of_tendsto
    (tendsto_gelfandRadius ((expectationMatrix mats ν).map Complex.ofReal))
    hlim_rhs
    (Eventually.of_forall fun n ↦
      Real.rpow_le_rpow (norm_nonneg _) (hpow_le n) (inv_nonneg.mpr (Nat.cast_nonneg n)))

end OperatorNorm

/-- **Largest positive eigenvalue of the expectation matrix vs. joint spectral radius**: if `μ` is
the largest positive eigenvalue of `expectationMatrix mats ν`, then
`μ ≤ Matrix.jointSpectralRadius (Set.range mats)`. -/
theorem le_jointSpectralRadius_of_isLargestPosEigenvalue
    (mats : κ → Matrix ι ι ℝ) (ν : Measure κ) [IsProbabilityMeasure ν]
    {μ : ℝ} (hμ : IsLargestPosEigenvalue (expectationMatrix mats ν) μ) :
    μ ≤ Matrix.jointSpectralRadius (Set.range mats) := by
  obtain ⟨hμ_pos, hμ_root, -⟩ := isLargestPosEigenvalue_iff.mp hμ
  have hdet0 : (Matrix.scalar ι μ - expectationMatrix mats ν).det = 0 := by
    rwa [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hμ_root
  obtain ⟨v, hv0, hsubv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hMv : expectationMatrix mats ν *ᵥ v = μ • v := by
    have h1 : (Matrix.scalar ι μ - expectationMatrix mats ν) *ᵥ v =
        μ • v - expectationMatrix mats ν *ᵥ v := by
      ext i
      simp [Matrix.sub_mulVec]
    rw [h1, sub_eq_zero, eq_comm] at hsubv
    exact hsubv
  let z : ι → ℂ := fun i ↦ (v i : ℂ)
  have hz : z ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    exact fun h ↦ hi (Complex.ofReal_eq_zero.mp (congrFun h i))
  have hMz : (expectationMatrix mats ν).map Complex.ofReal *ᵥ z = (μ : ℂ) • z := by
    ext i
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hMv i)
  have hspec : (μ : ℂ) ∈ spectrum ℂ ((expectationMatrix mats ν).map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hMz⟩
  have hle_rad : (‖(μ : ℂ)‖₊ : ℝ≥0∞) ≤
      spectralRadius ℂ ((expectationMatrix mats ν).map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le (μ : ℂ) hspec le_rfl
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, ← ENNReal.ofReal_coe_nnreal,
    coe_nnNorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ_pos] at hle_rad
  exact ((ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg _)).mp hle_rad).trans
    (perronRoot_le_jointSpectralRadius mats ν)

end MeasureBounds

section BinaryJointSpectralRadius

/-- The image of `boolMatChoice A B` is the pair `{A, B}`. -/
theorem range_boolMatChoice {ι : Type*} (A B : Matrix ι ι ℝ) :
    Set.range (boolMatChoice A B) = ({A, B} : Set (Matrix ι ι ℝ)) := by
  ext M
  simp only [Set.mem_range, Bool.exists_bool, boolMatChoice_false, boolMatChoice_true,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Matrix.perronRoot (binaryExpectation p A B) ≤ Matrix.jointSpectralRadius {A, B}` for every
`p ∈ [0, 1]`. -/
theorem perronRoot_binaryExpectation_le_jointSpectralRadius
    (A B : Matrix ι ι ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Matrix.perronRoot (binaryExpectation p A B) ≤
      Matrix.jointSpectralRadius ({A, B} : Set (Matrix ι ι ℝ)) := by
  rw [← expectationMatrix_boolMatChoice_binaryLaw A B hp0 hp1, ← range_boolMatChoice A B]
  exact perronRoot_le_jointSpectralRadius (boolMatChoice A B) (binaryLaw p hp0 hp1)

/-- **Binary expectation eigenvalue vs. joint spectral radius**: if `μ` is
the largest positive eigenvalue of `binaryExpectation p A B = p • A + (1 - p) • B` for
`p ∈ [0, 1]`, then `μ ≤ Matrix.jointSpectralRadius {A, B}`. -/
theorem le_binaryJointSpectralRadius_of_isLargestPosEigenvalue
    (A B : Matrix ι ι ℝ) {p μ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ : IsLargestPosEigenvalue (binaryExpectation p A B) μ) :
    μ ≤ Matrix.jointSpectralRadius ({A, B} : Set (Matrix ι ι ℝ)) := by
  rw [← expectationMatrix_boolMatChoice_binaryLaw A B hp0 hp1] at hμ
  rw [← range_boolMatChoice A B]
  exact le_jointSpectralRadius_of_isLargestPosEigenvalue (boolMatChoice A B)
    (binaryLaw p hp0 hp1) hμ

/-- `binaryLyapunovExponent A B p hp0 hp1 ≤ erealLog (Matrix.jointSpectralRadius {A, B})` for
every `p ∈ [0, 1]`. -/
theorem binaryLyapunovExponent_le_erealLog_jointSpectralRadius
    (A B : Matrix ι ι ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryLyapunovExponent A B p hp0 hp1 ≤
      MeasureTheory.erealLog (Matrix.jointSpectralRadius ({A, B} : Set (Matrix ι ι ℝ))) := by
  rw [binaryLyapunovExponent_def, ← range_boolMatChoice A B]
  exact lyapunovExponent_le_erealLog_jointSpectralRadius (boolMatChoice A B)
    (binaryLaw p hp0 hp1)

end BinaryJointSpectralRadius

end Papers.arxiv_2509_18944
