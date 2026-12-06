module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Sho Matsumoto, "Weingarten
   Calculus with Virtual Isometries", arXiv:2510.21186v4, https://arxiv.org/abs/2510.21186, DOI:
   https://doi.org/10.3842/SIGMA.2026.077. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21186.HaarFromReflections

/-!
# Section 2.5 (Example 2.16): High-Degree Haar Moments on $\mathrm{U}(2)$ (`arXiv:2510.21186v4`)

This module formalizes **Example 2.16** (`sigma26-077.tex:861-879`)
of Benoît Collins and Sho Matsumoto, *"Weingarten Calculus with Virtual Isometries"*
(`arXiv:2510.21186v4`, *SIGMA* 22 (2026), 077), under standard Lean axioms:
- `rankOneDiffMatrix_u2_topLeft_pow_moment`: Theorem 2.4 applied to $P_2 = (p_{ij})$ at $(1, 1)$
  with $a$ unstarred and $b$ starred factors, giving
  $\mathbb{E}[(p_{11})^a (\overline{p_{11}})^b] = \frac{(a + b)!}{2^{\uparrow a}\, 2^{\uparrow b}}
  = \frac{(a + b)!}{(a + 1)!\,(b + 1)!}$;
- `haar_u2_topLeft_norm_pow_moment_via_reflections`: for every positive integer $k \ge 1$
  (including degree $2k > 2$),
  $\mathbb{E}_{\mathrm{U}(2)}[|u_{11}|^{2k}] = \mathbb{E}[|1 - p_{11}|^{2k}] =
  \sum_{a,b=0}^k (-1)^{a+b} \binom{k}{a}\binom{k}{b} \mathbb{E}[(p_{11})^a (\overline{p_{11}})^b]
  = \sum_{a,b=0}^k (-1)^{a+b} \binom{k}{a}\binom{k}{b} \frac{(a+b)!}{(a+1)!\,(b+1)!}
  = \frac{1}{k+1}$.

## Main declarations

- `rankOneDiffMatrix_u2_topLeft_pow_moment`: closed form for
  $\mathbb{E}[(p_{11})^a (\overline{p_{11}})^b]$ on $S^3 \subset \mathbb{C}^2$.
- `haar_u2_topLeft_norm_pow_moment_via_reflections`: full equality chain of Example 2.16.

## Source correspondence

- `sigma26-077.tex:861-879` (`Example 2.16`):
  `rankOneDiffMatrix_u2_topLeft_pow_moment`, `haar_u2_topLeft_norm_pow_moment_via_reflections`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21186

open MeasureTheory Metric ProbabilityTheory Weingarten TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

private lemma risingFactorial_two_eq_factorial (m : ℕ) :
    risingFactorial (2 : ℂ) m = ((m + 1).factorial : ℂ) := by
  have h := risingFactorial_succ_left (1 : ℂ) m
  have h12 : (1 : ℂ) + 1 = 2 := by norm_num
  rw [one_mul, h12] at h
  rw [← h, risingFactorial_one_left]

private lemma integrable_finsetSum_sphere2 {ι : Type*} (s : Finset ι)
    (f : ι → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) (uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)))) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) (uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum_sphere2 {ι : Type*} (s : Finset ι)
    (f : ι → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) (uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)))) :
    ∫ x, ∑ i ∈ s, f i x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)) =
      ∑ i ∈ s, ∫ x, f i x ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum_sphere2 s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_rankOneDiff_zero_zero_pow (a b : ℕ) :
    Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0) ^ a *
          (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0)) ^ b)
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))) := by
  have hmeas : Measurable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
      (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0) ^ a *
        (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0)) ^ b) := by
    have hr : Measurable (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0) :=
      ((measurable_pi_apply (0 : Fin 2)).comp
        ((measurable_pi_apply (0 : Fin 2)).comp measurable_rankOneDiffMatrix)).comp
        measurable_subtype_coe
    exact (hr.pow_const a).mul ((Complex.continuous_conj.measurable.comp hr).pow_const b)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((2 : ℝ) ^ (a + b))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hle : ‖rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0‖ ≤ 2 :=
    norm_rankOneDiffMatrix_apply_le_two 0 0
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hle a)
    (pow_le_pow_left₀ (norm_nonneg _) hle b) (by positivity) (by positivity)

/-- **Example 2.16, rank-one power moment** (`sigma26-077.tex:869-872`): on $S^3 \subset
\mathbb{C}^2$, Theorem 2.4 applied with
$\bm{i} = \bm{j} = (1, \dots, 1)$ ($a$ times) and $\bm{i}' = \bm{j}' = (1, \dots, 1)$ ($b$ times)
gives $\mathbb{E}[(p_{11})^a (\overline{p_{11}})^b] = \frac{(a + b)!}{2^{\uparrow a}\,
2^{\uparrow b}} = \frac{(a + b)!}{(a + 1)!\,(b + 1)!}$. -/
theorem rankOneDiffMatrix_u2_topLeft_pow_moment (a b : ℕ) :
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0) ^ a *
          (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0)) ^ b
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)) =
      ((a + b).factorial : ℂ) / (risingFactorial (2 : ℂ) a * risingFactorial (2 : ℂ) b)) ∧
    (∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0) ^ a *
          (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0)) ^ b
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)) =
      ((a + b).factorial : ℂ) /
        (((a + 1).factorial : ℂ) * ((b + 1).factorial : ℂ))) := by
  have hmom := rankOneDiffMatrix_moment (by decide : 1 ≤ 2)
    (fun _ : Fin a ↦ (0 : Fin 2)) (fun _ : Fin a ↦ (0 : Fin 2))
    (fun _ : Fin b ↦ (0 : Fin 2)) (fun _ : Fin b ↦ (0 : Fin 2))
  have hperm : IsSeqPerm
      (Fin.append (fun _ : Fin a ↦ (0 : Fin 2)) (fun _ : Fin b ↦ (0 : Fin 2)))
      (Fin.append (fun _ : Fin a ↦ (0 : Fin 2)) (fun _ : Fin b ↦ (0 : Fin 2))) :=
    isSeqPerm_refl _
  rw [ite_eq_left hperm] at hmom
  have hprod : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      (∏ _r : Fin a, rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0) *
        (∏ _r : Fin b, starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0)) =
      (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0) ^ a *
        (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0)) ^ b := by
    intro x; simp [Finset.prod_const]
  simp_rw [hprod] at hmom
  have hlast1 : lastIndex (by decide : 1 ≤ 2) = (1 : Fin 2) := lastIndex_succ 1
  have hflt : Finset.univ.filter (· < lastIndex (by decide : 1 ≤ 2)) = ({0} : Finset (Fin 2)) := by
    rw [hlast1]; decide
  have hseq0 : seqMult (0 : Fin 2)
      (Fin.append (fun _ : Fin a ↦ (0 : Fin 2)) (fun _ : Fin b ↦ (0 : Fin 2))) = a + b := by
    rw [seqMult_append, seqMult_def, seqMult_def]
    simp
  have hseq1 : seqMult (lastIndex (by decide : 1 ≤ 2))
      (Fin.append (fun _ : Fin a ↦ (0 : Fin 2)) (fun _ : Fin b ↦ (0 : Fin 2))) = 0 := by
    rw [hlast1, seqMult_append, seqMult_def, seqMult_def]
    simp
  rw [hflt, Finset.prod_singleton, hseq0, hseq1, risingFactorial_zero, Nat.cast_ofNat] at hmom
  have hfirst :
      ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0) ^ a *
            (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0)) ^ b
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)) =
        ((a + b).factorial : ℂ) / (risingFactorial (2 : ℂ) a * risingFactorial (2 : ℂ) b) := by
    rw [hmom]; ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst, risingFactorial_two_eq_factorial, risingFactorial_two_eq_factorial]

private lemma norm_reflectionMat_u2_zero_zero_sq
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin 2)) 0 0‖ ^ 2 =
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 := by
  have hx : ‖(x : EuclideanSpace ℂ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hunit : Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin 2)) ∈
      Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.reflectionMat_mem_unitaryGroup hx
  have hrow := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
    (Matrix.mem_unitaryGroup_iff.mp hunit)
  simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.one_apply,
    ↓reduceIte] at hrow
  rw [Fin.sum_univ_two] at hrow
  have hlast : Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin 2)) 0 1 =
      (x : EuclideanSpace ℂ (Fin 2)) 0 := by
    simpa [lastIndex_succ] using reflectionMatrix_apply_last (by decide : 1 ≤ 2) hx (0 : Fin 2)
  have hxnorm : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 +
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 = 1 := by
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hx
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hnorm_row :
      ‖Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin 2)) 0 0‖ ^ 2 +
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hrow
    rw [hlast] at hre
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.add_re,
      Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  linarith

/-- **Example 2.16** (`sigma26-077.tex:861-879`): for $n = 2$ and every positive integer
$k \ge 1$ (including $2k > 2$ when $k \ge 2$), the Haar expectation
$\mathbb{E}_{\mathrm{U}(2)}[|u_{11}|^{2k}]$ equals $\mathbb{E}[|1 - p_{11}|^{2k}]$, expands via
the binomial theorem and Theorem 2.4 into the closed double sum
$\sum_{a,b=0}^k (-1)^{a+b} \binom{k}{a} \binom{k}{b} \frac{(a+b)!}{(a+1)!\,(b+1)!}$, and
evaluates to $\frac{1}{k+1}$. -/
theorem haar_u2_topLeft_norm_pow_moment_via_reflections {k : ℕ} (_hk : 1 ≤ k) :
    let I : ℂ := ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
      ((‖U.1 0 0‖ : ℂ) ^ (2 * k)) ∂haarProb (Matrix.unitaryGroup (Fin 2) ℂ)
    (I = ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ((‖1 - rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0‖ : ℂ) ^ (2 * k))
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))) ∧
    (I = ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
      (-1 : ℂ) ^ (a + b) * (Nat.choose k a : ℂ) * (Nat.choose k b : ℂ) *
        ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0) ^ a *
            (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0)) ^ b
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin 2))) ∧
    (I = ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
      (-1 : ℂ) ^ (a + b) * (Nat.choose k a : ℂ) * (Nat.choose k b : ℂ) *
        (((a + b).factorial : ℂ) / (((a + 1).factorial : ℂ) * ((b + 1).factorial : ℂ)))) ∧
    (I = 1 / ((k : ℂ) + 1)) := by
  intro I
  let F : Matrix.unitaryGroup (Fin 2) ℂ → ℂ := fun U ↦ ((‖U.1 0 0‖ : ℂ) ^ (2 * k))
  have hF_int : Integrable F (haarProb (Matrix.unitaryGroup (Fin 2) ℂ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have h00 : Continuous (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ U.1 0 0) :=
      (continuous_apply (0 : Fin 2)).comp
        ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)
    exact (Complex.continuous_ofReal.comp (continuous_norm.comp h00)).pow (2 * k)
  have hstep1 : I = ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ((‖1 - rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0‖ : ℂ) ^ (2 * k))
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)) := by
    dsimp only [I]
    change (∫ U, F U ∂haarProb (Matrix.unitaryGroup (Fin 2) ℂ)) = _
    rw [integral_unitaryGroup_haarProb_eq_integral_integral hF_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hconst : ∀ V : Matrix.unitaryGroup (Fin 1) ℂ,
        F (Matrix.reflectionUnitary x * Matrix.unitaryBlockDiagOne V) =
          ((‖1 - rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0‖ : ℂ) ^ (2 * k)) := by
      intro V
      have hent : (Matrix.reflectionUnitary x * Matrix.unitaryBlockDiagOne V).1 0 0 =
          Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin 2)) 0 0 * V.1 0 0 := by
        change (Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin 2)) *
          (Matrix.unitaryBlockDiagOne V : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = _
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        have h10 : (Matrix.unitaryBlockDiagOne V : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
          simpa using Matrix.unitaryBlockDiagOne_apply_last_castSucc V 0
        have h00 : (Matrix.unitaryBlockDiagOne V : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = V.1 0 0 := by
          simpa using Matrix.unitaryBlockDiagOne_apply_castSucc_castSucc V 0 0
        rw [h10, h00, mul_zero, add_zero]
      have hVnorm : ‖V.1 0 0‖ = 1 := by
        have hV := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0)
          (Matrix.mem_unitaryGroup_iff.mp V.2)
        simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, Matrix.one_apply,
          Fin.sum_univ_one, ↓reduceIte] at hV
        have hre := congrArg Complex.re hV
        rw [Complex.mul_conj] at hre
        simp only [Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at hre
        nlinarith [norm_nonneg (V.1 0 0)]
      have hrefl : Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin 2)) 0 0 =
          1 - rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0 := by
        rw [← reflectionMatrix_succ, reflectionMatrix_apply_eq_one_sub]; simp
      dsimp only [F]
      rw [hent, norm_mul, hVnorm, mul_one, hrefl]
    simp_rw [hconst]
    rw [integral_const, probReal_univ, one_smul]
  have hstep2 : I = ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
      (-1 : ℂ) ^ (a + b) * (Nat.choose k a : ℂ) * (Nat.choose k b : ℂ) *
        ∫ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
          (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0) ^ a *
            (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0)) ^ b
          ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin 2)) := by
    rw [hstep1]
    have hbinom : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        ((‖1 - rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0‖ : ℂ) ^ (2 * k)) =
          ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ (a + b) * (Nat.choose k a : ℂ) * (Nat.choose k b : ℂ)) *
              ((rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0) ^ a *
                (starRingEnd ℂ (rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0)) ^ b) := by
      intro x
      set p : ℂ := rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0
      have hsq : ((‖1 - p‖ : ℂ) ^ (2 * k)) = (1 - p) ^ k * (1 - starRingEnd ℂ p) ^ k := by
        rw [pow_mul, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
          mul_pow, map_sub, map_one]
      have hpow1 : (1 - p) ^ k = ∑ a ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ a * (Nat.choose k a : ℂ) * p ^ a := by
        rw [sub_eq_add_neg, add_comm (1 : ℂ) (-p), add_pow]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [neg_pow, one_pow, mul_one]; ring
      have hpow2 : (1 - starRingEnd ℂ p) ^ k = ∑ b ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ b * (Nat.choose k b : ℂ) * (starRingEnd ℂ p) ^ b := by
        rw [sub_eq_add_neg, add_comm (1 : ℂ) (-starRingEnd ℂ p), add_pow]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [neg_pow, one_pow, mul_one]; ring
      rw [hsq, hpow1, hpow2, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [pow_add]; ring
    simp_rw [hbinom]
    rw [integral_finsetSum_sphere2 _ _ fun a _ ↦ integrable_finsetSum_sphere2 _ _ fun b _ ↦
      (integrable_rankOneDiff_zero_zero_pow a b).const_mul _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum_sphere2 _ _ fun b _ ↦
      (integrable_rankOneDiff_zero_zero_pow a b).const_mul _]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul]
  have hstep3 : I = ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
      (-1 : ℂ) ^ (a + b) * (Nat.choose k a : ℂ) * (Nat.choose k b : ℂ) *
        (((a + b).factorial : ℂ) / (((a + 1).factorial : ℂ) * ((b + 1).factorial : ℂ))) := by
    rw [hstep2]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [(rankOneDiffMatrix_u2_topLeft_pow_moment a b).2]
  have hstep4 : I = 1 / ((k : ℂ) + 1) := by
    rw [hstep1]
    have heq_sphere : ∀ x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        ((‖1 - rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0‖ : ℂ) ^ (2 * k)) =
          ∏ j : Fin 2, ((‖(x : EuclideanSpace ℂ (Fin 2)) j‖ : ℂ) ^ (2 * (![0, k] j))) := by
      intro x
      have hsub : 1 - rankOneDiffMatrix (x : EuclideanSpace ℂ (Fin 2)) 0 0 =
          Matrix.reflectionMat (x : EuclideanSpace ℂ (Fin 2)) 0 0 := by
        rw [← reflectionMatrix_succ, reflectionMatrix_apply_eq_one_sub]
        simp only [↓reduceIte]
      rw [hsub, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, pow_zero, one_mul]
      rw [pow_mul, pow_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        norm_reflectionMat_u2_zero_zero_sq x]
      push_cast; rfl
    simp_rw [heq_sphere]
    rw [sphere_monomial_norm_sq_moment (by decide : 1 ≤ 2) ![0, k]]
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add,
      Nat.cast_ofNat]
    rw [risingFactorial_two_eq_factorial, Nat.factorial_succ]
    push_cast
    have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    field_simp [hfac_ne, hk1_ne]
  exact ⟨hstep1, hstep2, hstep3, hstep4⟩

end Papers.arxiv_2510_21186

end
