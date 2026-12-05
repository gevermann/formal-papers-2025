module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Wang, Guanghui Wang, Zhaojun Wang,
   Changliang Zou, "Power Enhancement of Permutation-Augmented Partial-Correlation Tests via
   Fixed-Row Permutations", arXiv:2506.02906 (v1), https://arxiv.org/abs/2506.02906. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02906.Validity

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight $\alpha$-Level Bound under Invariant Nuisance Covariates (Remark 1 & Appendix A.2)

Formalization of Remark 1 (`rmk:tight`) and Appendix A.2 (`sec:specific_case`) of
`arXiv:2506.02906v1` under standard Lean axioms:

- `Papers.«arxiv-2506.02906».remark1_counterexample_with_ties`: Counterexample showing that
  Remark 1's $\alpha$-level bound $\Pr(p_{\mathrm{val}} \le \alpha \mid \mathcal{H}_0) \le \alpha$
  fails for Eq. (2)'s half-tie `conformalPValue` when ties $T_{i,0} = T_{0,i}$ occur with
  positive probability under $\mathcal{H}_0$.
- `Papers.«arxiv-2506.02906».tieInclusiveConformalPValue` and
  `Papers.«arxiv-2506.02906».remark1_tight_bound_tieInclusive`: Sharp repair 1 — replacing the
  half-tie weight $1/2$ by tie-inclusive weight $1$ ($p_{\mathrm{val}}^{\ge}$) yields
  $\Pr(p_{\mathrm{val}}^{\ge} \le \alpha \mid \mathcal{H}_0) \le \alpha$ unconditionally for all
  $\alpha \ge 0$ and arbitrary exchangeable noise when $P_{\pi \mid \mathcal{R}} Z = Z$.
- `Papers.«arxiv-2506.02906».DistinctNonIdDraws` and
  `Papers.«arxiv-2506.02906».remark1_tight_bound_of_no_ties`: Sharp repair 2 — keeping Eq. (2)'s
  exact half-tie `conformalPValue` when $B$ distinct non-identity permutations are drawn uniformly
  from $\mathcal{S}_{n \mid \mathcal{R}} \setminus \{1\}$ and distinct group elements yield
  almost surely distinct null residual norms $\|(I - H_{X,Z}) P_g^{-1} \epsilon\|_2^2$.
- `Papers.«arxiv-2506.02906».remark1_no_ties_nonvacuity`: Unconditional non-vacuity witness
  verifying that all joint hypotheses of `remark1_tight_bound_of_no_ties` hold simultaneously on a
  non-trivial design and exchangeable noise distribution.

## Source correspondence

- Section 2.2 (`rmk:tight`, `main.tex:245-248`).
- Appendix A.2 (`sec:specific_case`, `main.tex:413-433`).

## Formalization notes

- **Remark 1 (`rmk:tight`, `main.tex:245-248`) and Appendix A.2 (`sec:specific_case`,
  `main.tex:413-433`)**: Stated for Eq. (2)'s half-tie conformal p-value
  $p_{\mathrm{val}} = \frac{1}{B+1}\left[1 + \sum_{i=1}^B \mathbb{I}(T_{i,0} > T_{0,i}) +
  \frac{1}{2}\mathbb{I}(T_{i,0} = T_{0,i})\right]$.
  When ties $T_{i,0} = T_{0,i}$ occur with positive probability under $\mathcal{H}_0$ (e.g.
  the Example 1 paired design with $n = 4 > 2p$, $p = 1$, $B = 1$, target row set
  $\mathcal{R} = \{1, 2\}$, $X = (1, 0, 1, 0)^\top$, $Z = (0, 1, 1, 0)^\top$, and centered
  exchangeable noise
  $P = \frac{1}{2}\delta_{(1,1,1,1)^\top} + \frac{1}{2}\delta_{-(1,1,1,1)^\top}$),
  $p_{\mathrm{val}} = 3/4$ almost surely, so $\Pr(p_{\mathrm{val}} \le 3/4 \mid \mathcal{H}_0) = 1 >
  3/4$. Refuted in `remark1_counterexample_with_ties` and repaired in
  `remark1_tight_bound_tieInclusive` and `remark1_tight_bound_of_no_ties`.
-/

namespace Papers.arxiv_2506_02906

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[instance_reducible]
private noncomputable def fixedRowRightAction {n : ℕ} (R : Finset (Fin n)) :
    MulAction (fixedRowSubgroup R) (EuclideanSpace ℝ (Fin n)) where
  smul g x := permVec g.1⁻¹ x
  one_smul x := by
    change permVec (1 : fixedRowSubgroup R).1⁻¹ x = x
    simp
  mul_smul g h x := by
    change permVec (g.1 * h.1)⁻¹ x = permVec g.1⁻¹ (permVec h.1⁻¹ x)
    rw [mul_inv_rev, permVec_mul]

private lemma uniformFixedRowLaw_eq_uniformOn {n : ℕ} (R : Finset (Fin n)) :
    uniformFixedRowLaw R = uniformOn (Set.univ : Set (fixedRowSubgroup R)) := by
  refine Measure.ext_of_singleton fun π ↦ ?_
  simp [uniformFixedRowLaw_def, uniformOn, cond_apply]

public section

/-- Tie-inclusive conformal p-value
$p_{\mathrm{val}}^{\ge} = \frac{1}{B+1}\left[1 + \sum_{i=1}^B \mathbb{I}(T_{i,0} \ge
T_{0,i})\right]$ (weighting ties $T_{i,0} = T_{0,i}$ by $1$ rather than $1/2$). -/
noncomputable def tieInclusiveConformalPValue {B : ℕ} (T_left T_right : Fin B → ℝ) : ℝ :=
  by
    classical
    exact ((1 + (Finset.univ.filter fun i : Fin B ↦ T_right i ≤ T_left i).card : ℕ) : ℝ) /
      ((B + 1 : ℕ) : ℝ)

theorem tieInclusiveConformalPValue_def {B : ℕ} (T_left T_right : Fin B → ℝ) :
    tieInclusiveConformalPValue T_left T_right =
      by
        classical
        exact ((1 + (Finset.univ.filter fun i : Fin B ↦
            T_right i ≤ T_left i).card : ℕ) : ℝ) /
          ((B + 1 : ℕ) : ℝ) := by
  simp only [tieInclusiveConformalPValue]

theorem tieInclusiveConformalPValue_pos {B : ℕ} (T_left T_right : Fin B → ℝ) :
    0 < tieInclusiveConformalPValue T_left T_right := by
  classical
  rw [tieInclusiveConformalPValue_def]
  positivity

/-- **Remark 1 / Appendix A.2 (tie-inclusive p-value)**: when $P_\pi Z = Z$ for all
$\pi \in \mathcal{S}_{n \mid \mathcal{R}}$, the null statistics under $Y = Z\theta + \epsilon$
reduce to $T_{i,0} = \|(I - H_{X,Z})\epsilon\|_2^2$ and
$T_{0,i} = \|(I - H_{X,Z}) P_{\pi_i}^{-1}\epsilon\|_2^2$, and the tie-inclusive conformal p-value
$p_{\mathrm{val}}^{\ge} = \frac{1}{B+1}\left[1 + \sum_{i=1}^B \mathbb{I}(T_{i,0} \ge
T_{0,i})\right]$
satisfies $\Pr(p_{\mathrm{val}}^{\ge} \le \alpha \mid \mathcal{H}_0) \le \alpha$ for all
$\alpha \ge 0$ and arbitrary exchangeable noise. -/
theorem remark1_tight_bound_tieInclusive {n p B : ℕ}
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (θ : Fin p → ℝ)
    (R : Finset (Fin n)) (hZ : ∀ π ∈ fixedRowSubgroup R, permRows π Z = Z)
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    (hP : IsExchangeableNoise P) {α : ℝ} (hα : 0 ≤ α) :
    (jointTestLaw P R B).real
      {q | tieInclusiveConformalPValue
             (fun i ↦ pairedFStatLeft (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1))
             (fun i ↦ pairedFStatRight (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1)) ≤
           α} ≤ α := by
  classical
  let _ : MulAction (fixedRowSubgroup R) (EuclideanSpace ℝ (Fin n)) := fixedRowRightAction R
  have _ : MeasurableConstSMul (fixedRowSubgroup R) (EuclideanSpace ℝ (Fin n)) :=
    { measurable_const_smul := fun g ↦ measurable_permVec g.1⁻¹ }
  have hP_inv : IsGroupInvariantLaw (fixedRowSubgroup R) P := fun g ↦
    (isExchangeableNoise_iff.mp hP) g.1⁻¹
  have hU_meas : Measurable fun ε : EuclideanSpace ℝ (Fin n) ↦
      -residNormSq ((ℝ ∙ X) ⊔ colSpace Z) ε := by
    simp_rw [residNormSq_def, residProj_def]
    exact (((ℝ ∙ X) ⊔ colSpace Z)ᗮ.starProjection.continuous.norm.pow 2).neg.measurable
  have hset :
      {q : EuclideanSpace ℝ (Fin n) × (Fin B → fixedRowSubgroup R) |
        tieInclusiveConformalPValue
          (fun i ↦ pairedFStatLeft (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1))
          (fun i ↦ pairedFStatRight (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1)) ≤ α} =
      {q | monteCarloPValue
             (fun ε ↦ -residNormSq ((ℝ ∙ X) ⊔ colSpace Z) ε) q.1 q.2 ≤ α} := by
    ext q
    simp only [Set.mem_ofPred_eq, tieInclusiveConformalPValue_def, monteCarloPValue_def]
    have hcard :
        (Finset.univ.filter fun i : Fin B ↦
            pairedFStatRight (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1) ≤
              pairedFStatLeft (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1)).card =
        (Finset.univ.filter fun b : Fin B ↦
            -residNormSq ((ℝ ∙ X) ⊔ colSpace Z) q.1 ≤
              -residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (q.2 b • q.1)).card := by
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨hL, hR⟩ := pairedFStat_eq_nullResid_of_permRows_eq X Z θ R hZ (q.2 i) q.1
      rw [hL, hR]
      exact (neg_le_neg_iff (α := ℝ)).symm
    rw [hcard]
  rw [hset, jointTestLaw_def]
  simp_rw [uniformFixedRowLaw_eq_uniformOn R]
  exact measureReal_prod_monteCarloPValue_le hP_inv hU_meas hα

/-- Subtype of $B$-tuples of pairwise distinct non-identity permutations in
$\mathcal{S}_{n \mid \mathcal{R}} \setminus \{1\}$, matching permutation resampling without
replacement and excluding the observed identity permutation. -/
abbrev DistinctNonIdDraws {n : ℕ} (R : Finset (Fin n)) (B : ℕ) :=
  {π : Fin B → fixedRowSubgroup R // Function.Injective π ∧ ∀ i : Fin B, π i ≠ 1}

private def swapDistinctNonId {n B : ℕ} {R : Finset (Fin n)} (b₀ : Fin B)
    (π : DistinctNonIdDraws R B) : DistinctNonIdDraws R B :=
  ⟨fun b ↦ if b = b₀ then (π.1 b₀)⁻¹ else π.1 b * (π.1 b₀)⁻¹, by
    refine ⟨fun b₁ b₂ h ↦ ?_, fun b ↦ ?_⟩
    · by_cases h₁ : b₁ = b₀ <;> by_cases h₂ : b₂ = b₀
      · exact h₁.trans h₂.symm
      · simp only [h₁, ↓reduceIte, h₂] at h
        have hone : π.1 b₂ = 1 :=
          mul_right_cancel (b := (π.1 b₀)⁻¹) (by simpa using h.symm)
        exact absurd hone (π.2.2 b₂)
      · simp only [h₁, ↓reduceIte, h₂] at h
        have hone : π.1 b₁ = 1 :=
          mul_right_cancel (b := (π.1 b₀)⁻¹) (by simpa using h)
        exact absurd hone (π.2.2 b₁)
      · simp only [h₁, ↓reduceIte, h₂] at h
        exact π.2.1 (mul_right_cancel h)
    · by_cases hb : b = b₀
      · simp only [hb, ↓reduceIte]
        intro hone
        exact π.2.2 b₀ (Subtype.ext (inv_eq_one.mp (congrArg Subtype.val hone)))
      · simp only [hb, ↓reduceIte]
        intro hone
        have heq : π.1 b = π.1 b₀ :=
          mul_right_cancel (b := (π.1 b₀)⁻¹) (by simpa [inv_mul_cancel] using hone)
        exact hb (π.2.1 heq)⟩

private def swapDistinctNonIdEquiv {n B : ℕ} (R : Finset (Fin n)) (b₀ : Fin B) :
    Equiv.Perm (DistinctNonIdDraws R B) where
  toFun := swapDistinctNonId b₀
  invFun := swapDistinctNonId b₀
  left_inv π := by
    ext b
    by_cases hb : b = b₀ <;> simp [swapDistinctNonId, hb]
  right_inv π := by
    ext b
    by_cases hb : b = b₀ <;> simp [swapDistinctNonId, hb]

private lemma card_self_rank_le_aux {m : ℕ} (f : Fin m → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ((Finset.univ.filter fun j : Fin m ↦
        ((Finset.univ.filter fun k : Fin m ↦ f j ≤ f k).card : ℝ) ≤ c).card : ℝ) ≤ c := by
  classical
  let I := Finset.univ.filter fun j : Fin m ↦
    ((Finset.univ.filter fun k : Fin m ↦ f j ≤ f k).card : ℝ) ≤ c
  rcases I.eq_empty_or_nonempty with hemp | hne
  · simp [I, hemp, hc]
  · obtain ⟨j₀, hj₀I, hj₀min⟩ := Finset.exists_min_image I f hne
    have hsub : I ⊆ Finset.univ.filter fun k : Fin m ↦ f j₀ ≤ f k := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hj₀min k hk⟩
    have hj₀_bound : ((Finset.univ.filter fun k : Fin m ↦ f j₀ ≤ f k).card : ℝ) ≤ c :=
      (Finset.mem_filter.mp hj₀I).2
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hj₀_bound

private lemma measureReal_le_of_orbit_bound_aux {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Φ : Fin m → Ω → Ω}
    (hΦ_meas : ∀ j : Fin m, Measurable (Φ j))
    (hΦ_pres : ∀ j : Fin m, μ.map (Φ j) = μ)
    {C : Set Ω} (hC : MeasurableSet C) {K : ℝ} (hK : 0 ≤ K)
    (hpt : ∀ ω : Ω,
      ((@Finset.filter (Fin m) (fun j : Fin m ↦ Φ j ω ∈ C) (Classical.decPred _)
        Finset.univ).card : ℝ) ≤ K) :
    (m : ℝ) * μ.real C ≤ K := by
  classical
  have hlint_j : ∀ j : Fin m,
      ∫⁻ ω, (Φ j ⁻¹' C).indicator 1 ω ∂μ = μ C := fun j ↦ by
    rw [lintegral_indicator_one ((hΦ_meas j) hC), ← Measure.map_apply (hΦ_meas j) hC, hΦ_pres j]
  have hlint_sum : ∀ s : Finset (Fin m),
      ∫⁻ ω, (∑ j ∈ s, (Φ j ⁻¹' C).indicator 1 ω) ∂μ = ∑ j ∈ s, μ C := fun s ↦ by
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (measurable_const.indicator ((hΦ_meas a) hC) :
      Measurable ((Φ a ⁻¹' C).indicator 1)), hlint_j a, ih]
  have hlint_le :
      ∫⁻ ω, (∑ j : Fin m, (Φ j ⁻¹' C).indicator 1 ω) ∂μ ≤ ∫⁻ _ : Ω, ENNReal.ofReal K ∂μ := by
    refine lintegral_mono fun ω ↦ ?_
    have hsum_eq : (∑ j : Fin m, (Φ j ⁻¹' C).indicator 1 ω) =
        ((@Finset.filter (Fin m) (fun j : Fin m ↦ Φ j ω ∈ C) (Classical.decPred _)
          Finset.univ).card : ℝ≥0∞) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hmem : ω ∈ Φ j ⁻¹' C
      · have hmem' : Φ j ω ∈ C := hmem
        simp [hmem, hmem']
      · have hmem' : Φ j ω ∉ C := hmem
        simp [hmem, hmem']
    rw [hsum_eq, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hpt ω)
  rw [hlint_sum Finset.univ, lintegral_const, measure_univ, mul_one] at hlint_le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlint_le
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hK] at htoReal
  exact htoReal

/-- **Remark 1 / Appendix A.2 (no-ties regime)**: when $P_\pi Z = Z$ for all
$\pi \in \mathcal{S}_{n \mid \mathcal{R}}$, distinct elements of
$\mathcal{S}_{n \mid \mathcal{R}}$ produce almost surely distinct null residual norms
$\|(I - H_{X,Z}) P_g^{-1} \epsilon\|_2^2$ (as holds for continuous noise laws when
$X \notin \mathcal{C}(Z)$), and $B$ distinct non-identity permutations are drawn uniformly from
$\mathcal{S}_{n \mid \mathcal{R}} \setminus \{1\}$, Eq. (2)'s half-tie `conformalPValue`
satisfies $\Pr(p_{\mathrm{val}} \le \alpha \mid \mathcal{H}_0) \le \alpha$ for all
$\alpha \ge 0$. -/
theorem remark1_tight_bound_of_no_ties {n p B : ℕ}
    (X : EuclideanSpace ℝ (Fin n)) (Z : Matrix (Fin n) (Fin p) ℝ) (θ : Fin p → ℝ)
    (R : Finset (Fin n)) (hZ : ∀ π ∈ fixedRowSubgroup R, permRows π Z = Z)
    [Nonempty (DistinctNonIdDraws R B)]
    {P : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure P]
    (hP : IsExchangeableNoise P)
    (hno_orbit_ties : ∀ᵐ ε ∂P, ∀ g h : fixedRowSubgroup R, g ≠ h →
      residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec g.1⁻¹ ε) ≠
        residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec h.1⁻¹ ε))
    {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (uniformOn (Set.univ : Set (DistinctNonIdDraws R B)))).real
      {q | conformalPValue
             (fun i ↦ pairedFStatLeft (q.2.1 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1))
             (fun i ↦ pairedFStatRight (q.2.1 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1)) ≤ α} ≤
      α := by
  classical
  let Q : Measure (DistinctNonIdDraws R B) := uniformOn Set.univ
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let Ω := EuclideanSpace ℝ (Fin n) × DistinctNonIdDraws R B
  let U : EuclideanSpace ℝ (Fin n) → ℝ := fun ε ↦ -residNormSq ((ℝ ∙ X) ⊔ colSpace Z) ε
  let extTuple (π : DistinctNonIdDraws R B) : Fin (B + 1) → fixedRowSubgroup R :=
    Fin.cons (α := fun _ ↦ fixedRowSubgroup R) 1 π.1
  let rankCount (q : Ω) (j : Fin (B + 1)) : ℕ :=
    (Finset.univ.filter fun k : Fin (B + 1) ↦
      U (permVec (extTuple q.2 j).1⁻¹ q.1) ≤ U (permVec (extTuple q.2 k).1⁻¹ q.1)).card
  let C : Set Ω := {q | (rankCount q 0 : ℝ) / ((B + 1 : ℕ) : ℝ) ≤ α}
  let A : Set Ω :=
    {q | conformalPValue
           (fun i ↦ pairedFStatLeft (q.2.1 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1))
           (fun i ↦ pairedFStatRight (q.2.1 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1)) ≤ α}
  have hae_sub : A ≤ᵐ[P.prod Q] C := by
    have hfst : ∀ᵐ q : Ω ∂(P.prod Q), ∀ g h : fixedRowSubgroup R, g ≠ h →
        residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec g.1⁻¹ q.1) ≠
          residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec h.1⁻¹ q.1) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hno_orbit_ties
    filter_upwards [hfst] with q hq hqA
    change conformalPValue _ _ ≤ α at hqA
    change (rankCount q 0 : ℝ) / ((B + 1 : ℕ) : ℝ) ≤ α
    rw [conformalPValue_def] at hqA
    have hsum_eq :
        (∑ i : Fin B,
          ((if pairedFStatRight (q.2.1 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1) <
                pairedFStatLeft (q.2.1 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1) then (1 : ℝ)
              else 0) +
            (if pairedFStatLeft (q.2.1 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1) =
                pairedFStatRight (q.2.1 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1) then (1 / 2 : ℝ)
              else 0))) + 1 =
        (rankCount q 0 : ℝ) := by
      have hcard : rankCount q 0 =
          1 + (Finset.univ.filter fun i : Fin B ↦
            U q.1 ≤ U (permVec (q.2.1 i).1⁻¹ q.1)).card := by
        simp only [rankCount, Finset.card_filter, Fin.sum_univ_succ, extTuple, Fin.cons_zero,
          Fin.cons_succ, OneMemClass.coe_one, inv_one, permVec_one, le_refl, ↓reduceIte]
      rw [hcard, Nat.cast_add, Nat.cast_one, Finset.card_filter, Nat.cast_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨hL, hR⟩ := pairedFStat_eq_nullResid_of_permRows_eq X Z θ R hZ (q.2.1 i) q.1
      have hne : residNormSq ((ℝ ∙ X) ⊔ colSpace Z) q.1 ≠
          residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec (q.2.1 i).1⁻¹ q.1) := by
        simpa using hq 1 (q.2.1 i) (q.2.2.2 i).symm
      have hne_stat :
          pairedFStatLeft (q.2.1 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1) ≠
            pairedFStatRight (q.2.1 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1) := by
        rw [hL, hR]
        exact hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_stat, add_zero]
      change (if pairedFStatRight (q.2.1 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1) <
            pairedFStatLeft (q.2.1 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1) then (1 : ℝ)
          else 0) =
        ((if U q.1 ≤ U (permVec (q.2.1 i).1⁻¹ q.1) then 1 else 0 : ℕ) : ℝ)
      rw [hL, hR]
      dsimp only [U]
      by_cases hlt : residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec (q.2.1 i).1⁻¹ q.1) <
          residNormSq ((ℝ ∙ X) ⊔ colSpace Z) q.1
      · have hle : -residNormSq ((ℝ ∙ X) ⊔ colSpace Z) q.1 ≤
            -residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec (q.2.1 i).1⁻¹ q.1) :=
          neg_le_neg hlt.le
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
          ite_eq_left_iff.mpr fun h ↦ absurd hle h, Nat.cast_one]
      · have hnotle : ¬ -residNormSq ((ℝ ∙ X) ⊔ colSpace Z) q.1 ≤
            -residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec (q.2.1 i).1⁻¹ q.1) := by
          intro hle
          have hle' : residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec (q.2.1 i).1⁻¹ q.1) ≤
              residNormSq ((ℝ ∙ X) ⊔ colSpace Z) q.1 := neg_le_neg_iff.mp hle
          exact hlt (lt_of_le_of_ne hle' hne.symm)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnotle, Nat.cast_zero]
    rw [add_comm (1 : ℝ), hsum_eq] at hqA
    simpa [Nat.cast_add, Nat.cast_one] using hqA
  let Φ : Fin (B + 1) → Ω → Ω :=
    Fin.cases id fun b₀ q ↦ (permVec (q.2.1 b₀).1⁻¹ q.1, swapDistinctNonIdEquiv R b₀ q.2)
  have hΦ_meas : ∀ j : Fin (B + 1), Measurable (Φ j) :=
    Fin.cases measurable_id fun b₀ ↦
      Measurable.prodMk
        (measurable_from_prod_countable_left fun π : DistinctNonIdDraws R B ↦
          measurable_permVec (π.1 b₀).1⁻¹)
        ((Measurable.of_discrete (f := swapDistinctNonIdEquiv R b₀)).comp measurable_snd)
  have hΦ_pres : ∀ j : Fin (B + 1), (P.prod Q).map (Φ j) = P.prod Q :=
    Fin.cases Measure.map_id fun b₀ ↦ by
      have hψ := hΦ_meas b₀.succ
      ext s hs
      rw [Measure.map_apply hψ hs, Measure.prod_apply_symm (hψ hs), Measure.prod_apply_symm hs]
      have hmapQ : Q.map (swapDistinctNonIdEquiv R b₀) = Q := by
        refine Measure.ext_of_singleton fun π ↦ ?_
        rw [Measure.map_apply .of_discrete (measurableSet_singleton π)]
        have hpre :
            (swapDistinctNonIdEquiv R b₀) ⁻¹' {π} = {(swapDistinctNonIdEquiv R b₀).symm π} := by
          ext x
          simp [Equiv.eq_symm_apply]
        rw [hpre]
        simp [Q, uniformOn_univ]
      conv_rhs => rw [← hmapQ]
      rw [lintegral_map (measurable_measure_prodMk_right hs) .of_discrete]
      refine lintegral_congr fun π ↦ ?_
      have hmeas_pre : MeasurableSet ((fun ε ↦ (ε, swapDistinctNonIdEquiv R b₀ π)) ⁻¹' s) :=
        hs.preimage (measurable_id.prodMk measurable_const)
      change P ((permVec (π.1 b₀).1⁻¹) ⁻¹'
        ((fun ε ↦ (ε, swapDistinctNonIdEquiv R b₀ π)) ⁻¹' s)) = _
      rw [← Measure.map_apply (measurable_permVec (π.1 b₀).1⁻¹) hmeas_pre,
        (isExchangeableNoise_iff.mp hP) (π.1 b₀).1⁻¹]
  have hU_meas : Measurable U := by
    simp only [U, residNormSq_def, residProj_def]
    exact (((ℝ ∙ X) ⊔ colSpace Z)ᗮ.starProjection.continuous.norm.pow 2).neg.measurable
  have hC_meas : MeasurableSet C := by
    have hrc : Measurable fun q : Ω ↦ (rankCount q 0 : ℝ) := by
      refine measurable_from_prod_countable_left fun π : DistinctNonIdDraws R B ↦ ?_
      have hfun : (fun ε : EuclideanSpace ℝ (Fin n) ↦ (rankCount (ε, π) 0 : ℝ)) =
          fun ε ↦ ∑ k : Fin (B + 1),
            if U (permVec (extTuple π 0).1⁻¹ ε) ≤ U (permVec (extTuple π k).1⁻¹ ε) then (1 : ℝ)
            else 0 := by
        ext ε
        simp only [rankCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero]
      rw [hfun]
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      exact Measurable.ite
        (measurableSet_le (hU_meas.comp (measurable_permVec (extTuple π 0).1⁻¹))
          (hU_meas.comp (measurable_permVec (extTuple π k).1⁻¹)))
        measurable_const measurable_const
    exact measurableSet_le (hrc.div_const _) measurable_const
  have hpt : ∀ q : Ω,
      ((Finset.univ.filter fun j : Fin (B + 1) ↦ Φ j q ∈ C).card : ℝ) ≤
        (⌊α * ((B + 1 : ℕ) : ℝ)⌋₊ : ℝ) := fun q ↦ by
    have hpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
    have hmem : ∀ j : Fin (B + 1), Φ j q ∈ C ↔
        (rankCount q j : ℝ) / ((B + 1 : ℕ) : ℝ) ≤ α :=
      Fin.cases (by simp [Φ, C]) fun b₀ ↦ by
        simp only [Φ, C, Fin.cases_succ, Set.mem_ofPred_eq]
        let σ : Equiv.Perm (Fin (B + 1)) := Equiv.swap 0 b₀.succ
        have htuple : ∀ k : Fin (B + 1),
            permVec (extTuple (swapDistinctNonIdEquiv R b₀ q.2) k).1⁻¹
              (permVec (q.2.1 b₀).1⁻¹ q.1) =
            permVec (extTuple q.2 (σ k)).1⁻¹ q.1 :=
          Fin.cases (by simp [extTuple, σ, ← permVec_mul]) fun b ↦ by
            by_cases hb : b = b₀
            · subst hb
              simp [extTuple, swapDistinctNonIdEquiv, swapDistinctNonId, σ, ← permVec_mul]
            · have hne0 : b.succ ≠ 0 := Fin.succ_ne_zero b
              have hneb0 : b.succ ≠ b₀.succ := (Fin.succ_injective B).ne hb
              simp only [extTuple, Fin.cons_succ, swapDistinctNonIdEquiv, Equiv.coe_fn_mk,
                swapDistinctNonId, hb, ↓reduceIte, Subgroup.coe_mul, InvMemClass.coe_inv,
                mul_inv_rev, σ, Equiv.swap_apply_of_ne_of_ne hne0 hneb0, ← permVec_mul]
              rw [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul]
        have h0 :
            permVec (extTuple (swapDistinctNonIdEquiv R b₀ q.2) 0).1⁻¹
              (permVec (q.2.1 b₀).1⁻¹ q.1) =
            permVec (extTuple q.2 b₀.succ).1⁻¹ q.1 := by
          simpa [σ] using htuple 0
        simp only [rankCount, Finset.card_filter, h0, htuple]
        rw [Fintype.sum_equiv σ _
          (fun i ↦ if U (permVec (extTuple q.2 b₀.succ).1⁻¹ q.1) ≤
            U (permVec (extTuple q.2 i).1⁻¹ q.1) then 1 else 0)
          fun _ ↦ rfl]
    simp_rw [hmem, div_le_iff₀ hpos]
    exact_mod_cast Nat.le_floor
      (card_self_rank_le_aux (fun j : Fin (B + 1) ↦ U (permVec (extTuple q.2 j).1⁻¹ q.1))
        (mul_nonneg hα hpos.le))
  have hC_le : (P.prod Q).real C ≤ α := by
    have hpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
    have hfloor := measureReal_le_of_orbit_bound_aux hΦ_meas hΦ_pres hC_meas
      (Nat.cast_nonneg _) hpt
    nlinarith [hfloor.trans (Nat.floor_le (mul_nonneg hα hpos.le))]
  have hA_le : (P.prod Q).real A ≤ (P.prod Q).real C := by
    rw [Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  exact hA_le.trans hC_le

/-- **Non-vacuity witness for `remark1_tight_bound_of_no_ties`**: with $n = 3$, $p = 1$, $B = 1$,
$\mathcal{R} = \{2\}$, $X = (1, 0, 0)^\top \notin \mathcal{C}(Z)$, $Z = (0, 0, 1)^\top$, and
exchangeable noise $P = \frac{1}{6}\sum_{\sigma \in \mathcal{S}_3} \delta_{P_\sigma (1, 2,
3)^\top}$,
every $\pi \in \mathcal{S}_{3 \mid \{2\}}$ fixes $Z$, `DistinctNonIdDraws R 1` is nonempty, and
distinct group elements yield almost surely distinct null residual norms
$\|(I - H_{X,Z}) P_g^{-1} \epsilon\|_2^2$. -/
theorem remark1_no_ties_nonvacuity :
    let X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let Z : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
    let R : Finset (Fin 3) := {2}
    let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 3]
    let P : Measure (EuclideanSpace ℝ (Fin 3)) :=
      ((6 : ℝ≥0∞)⁻¹) • ∑ σ : Equiv.Perm (Fin 3), Measure.dirac (permVec σ v₀)
    X ∉ colSpace Z ∧
      (∀ π ∈ fixedRowSubgroup R, permRows π Z = Z) ∧
      Nonempty (DistinctNonIdDraws R 1) ∧
      IsProbabilityMeasure P ∧
      IsExchangeableNoise P ∧
      (∀ᵐ ε ∂P, ∀ g h : fixedRowSubgroup R, g ≠ h →
        residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec g.1⁻¹ ε) ≠
          residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec h.1⁻¹ ε)) := by
  classical
  dsimp only
  let X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let Z : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
  let R : Finset (Fin 3) := {2}
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 3]
  let P : Measure (EuclideanSpace ℝ (Fin 3)) :=
    ((6 : ℝ≥0∞)⁻¹) • ∑ σ : Equiv.Perm (Fin 3), Measure.dirac (permVec σ v₀)
  have hcard3 : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ≥0∞) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    norm_num
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, smul_apply, hcard3,
      ENNReal.inv_mul_cancel (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num)]
  have hZ : ∀ π ∈ fixedRowSubgroup R, permRows π Z = Z := by
    intro π hπ
    rw [mem_fixedRowSubgroup_iff] at hπ
    have h2 : π 2 = 2 := hπ 2 (Finset.mem_singleton_self 2)
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [permRows_apply, Z, Matrix.of_apply, Matrix.cons_val']
      have h0 : π 0 = 0 ∨ π 0 = 1 := by
        have hne2 : π 0 ≠ 2 := fun h ↦ absurd (π.injective (h.trans h2.symm)) (by decide)
        omega
      rcases h0 with h0 | h0 <;> simp [h0]
    · simp only [permRows_apply, Z, Matrix.of_apply, Matrix.cons_val']
      have h1 : π 1 = 0 ∨ π 1 = 1 := by
        have hne2 : π 1 ≠ 2 := fun h ↦ absurd (π.injective (h.trans h2.symm)) (by decide)
        omega
      rcases h1 with h1 | h1 <;> simp [h1]
    · simp [permRows_apply, h2, Z]
  refine ⟨?_, hZ, ?_, hP_prob, ?_, ?_⟩
  · intro hmem
    rw [colSpace_def] at hmem
    have h0 : ∀ w ∈ Submodule.span ℝ (Set.range (matrixCol Z)), w 0 = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨j, rfl⟩
        fin_cases j
        simp [Z]
      | zero => simp
      | add _ _ _ _ ha hb =>
        simp only [PiLp.add_apply]
        rw [ha, hb, add_zero]
      | smul c _ _ ha =>
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [ha, mul_zero]
    have hX0 := h0 X hmem
    simp [X] at hX0
  · let sw : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hsw_mem : sw ∈ fixedRowSubgroup R := by
      rw [mem_fixedRowSubgroup_iff]
      intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      decide
    have hsw_ne : (⟨sw, hsw_mem⟩ : fixedRowSubgroup R) ≠ 1 := by
      intro h1
      have : sw 0 = (1 : Equiv.Perm (Fin 3)) 0 := congrArg (fun g ↦ g.1 0) h1
      revert this
      decide
    exact ⟨⟨fun _ ↦ ⟨sw, hsw_mem⟩, fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ hsw_ne⟩⟩
  · rw [isExchangeableNoise_iff]
    intro τ
    ext S hS
    rw [Measure.map_apply (measurable_permVec τ) hS, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]
    congr 1
    have hpre_sum : ∀ s : Finset (Equiv.Perm (Fin 3)),
        (∑ σ ∈ s, Measure.dirac (permVec σ v₀)) (permVec τ ⁻¹' S) =
          ∑ σ ∈ s, Measure.dirac (permVec (σ * τ) v₀) S := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih,
          Measure.dirac_apply' (permVec a v₀) ((measurable_permVec τ) hS),
          Measure.dirac_apply' (permVec (a * τ) v₀) hS]
        simp [permVec_mul, Set.indicator_apply]
    have hsum_apply : ∀ (s : Finset (Equiv.Perm (Fin 3)))
        (m : Equiv.Perm (Fin 3) → Measure (EuclideanSpace ℝ (Fin 3))),
        (∑ σ ∈ s, m σ) S = ∑ σ ∈ s, m σ S := by
      intro s m
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    rw [hpre_sum Finset.univ, hsum_apply Finset.univ (fun σ ↦ Measure.dirac (permVec σ v₀))]
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ ↦ rfl
  · rw [ae_iff]
    let Bad : Set (EuclideanSpace ℝ (Fin 3)) :=
      {ε | ¬ ∀ g h : fixedRowSubgroup R, g ≠ h →
        residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec g.1⁻¹ ε) ≠
          residNormSq ((ℝ ∙ X) ⊔ colSpace Z) (permVec h.1⁻¹ ε)}
    have hBad_disj : ∀ σ : Equiv.Perm (Fin 3), permVec σ v₀ ∉ Bad := by
      intro σ hbad
      simp only [Bad, Set.mem_ofPred_eq, not_forall, not_ne_iff] at hbad
      obtain ⟨g, h, hne, heq⟩ := hbad
      let K := (ℝ ∙ X) ⊔ colSpace Z
      have hz1 : ∀ z ∈ colSpace Z, z 1 = 0 := by
        intro z hz
        rw [colSpace_def] at hz
        induction hz using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨j, rfl⟩
          fin_cases j
          simp [Z]
        | zero => simp
        | add _ _ _ _ ha hb =>
          simp only [PiLp.add_apply]
          rw [ha, hb, add_zero]
        | smul c _ _ ha =>
          simp only [PiLp.smul_apply, smul_eq_mul]
          rw [ha, mul_zero]
      have hproj : ∀ w : EuclideanSpace ℝ (Fin 3),
          residNormSq K w = (w 1) ^ 2 := by
        intro w
        let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![w 0, 0, w 2]
        have hpK : p ∈ K := by
          have hp_eq : p = w 0 • X + w 2 • matrixCol Z 0 := by
            ext i
            fin_cases i <;> simp [p, X, Z]
          rw [hp_eq]
          refine Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left
              (Submodule.mem_span_singleton_self X)))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_right ?_))
          rw [colSpace_def]
          exact Submodule.subset_span (Set.mem_range_self 0)
        have horth : ∀ k ∈ K, inner ℝ (w - p) k = 0 := by
          intro k hk
          rcases Submodule.mem_sup.mp hk with ⟨u, hu, z, hz, rfl⟩
          rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
          have hz_eval : z 1 = 0 := hz1 z hz
          simp [PiLp.inner_apply, Fin.sum_univ_three, p, X, hz_eval]
        have hstar : K.starProjection w = p :=
          Submodule.eq_starProjection_of_mem_of_inner_eq_zero hpK horth
        rw [residNormSq_def, residProj_def, Submodule.starProjection_orthogonal,
          sub_apply, ContinuousLinearMap.id_apply, hstar, ← real_inner_self_eq_norm_sq,
          PiLp.inner_apply, Fin.sum_univ_three]
        simp [p, sq]
      rw [hproj, hproj] at heq
      simp only [permVec_apply] at heq
      have hg2 : g.1⁻¹ 2 = 2 := by
        have := mem_fixedRowSubgroup_iff.mp (inv_mem g.2) 2 (Finset.mem_singleton_self 2)
        simpa using this
      have hh2 : h.1⁻¹ 2 = 2 := by
        have := mem_fixedRowSubgroup_iff.mp (inv_mem h.2) 2 (Finset.mem_singleton_self 2)
        simpa using this
      have hdistinct : ∀ (a b : Fin 3), a ≠ b → (v₀ a) ^ 2 ≠ (v₀ b) ^ 2 := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [v₀] <;> norm_num
      have hidx_eq : σ (g.1⁻¹ 1) = σ (h.1⁻¹ 1) := by
        by_contra hidx_ne
        exact hdistinct _ _ hidx_ne heq
      have h1_eq : g.1⁻¹ 1 = h.1⁻¹ 1 := σ.injective hidx_eq
      have hg1_ne2 : g.1⁻¹ 1 ≠ 2 :=
        fun h' ↦ absurd (g.1⁻¹.injective (h'.trans hg2.symm)) (by decide)
      have hh1_ne2 : h.1⁻¹ 1 ≠ 2 :=
        fun h' ↦ absurd (h.1⁻¹.injective (h'.trans hh2.symm)) (by decide)
      have hg0_ne1 : g.1⁻¹ 0 ≠ g.1⁻¹ 1 := fun h' ↦ absurd (g.1⁻¹.injective h') (by decide)
      have hg0_ne2 : g.1⁻¹ 0 ≠ 2 :=
        fun h' ↦ absurd (g.1⁻¹.injective (h'.trans hg2.symm)) (by decide)
      have hh0_ne1 : h.1⁻¹ 0 ≠ h.1⁻¹ 1 := fun h' ↦ absurd (h.1⁻¹.injective h') (by decide)
      have hh0_ne2 : h.1⁻¹ 0 ≠ 2 :=
        fun h' ↦ absurd (h.1⁻¹.injective (h'.trans hh2.symm)) (by decide)
      have h0_eq : g.1⁻¹ 0 = h.1⁻¹ 0 := by omega
      have hinv_eq : g.1⁻¹ = h.1⁻¹ := by
        ext i
        fin_cases i
        · exact congrArg Fin.val h0_eq
        · exact congrArg Fin.val h1_eq
        · exact congrArg Fin.val (hg2.trans hh2.symm)
      exact hne (Subtype.ext (inv_injective hinv_eq))
    have hPBad : P Bad = 0 := by
      have hsum_zero : ∀ s : Finset (Equiv.Perm (Fin 3)),
          (∑ σ ∈ s, Measure.dirac (permVec σ v₀)) Bad = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, add_apply, ih, add_zero,
            Measure.dirac_apply (permVec a v₀) Bad, Set.indicator_of_notMem (hBad_disj a)]
      rw [smul_apply, smul_eq_mul, hsum_zero Finset.univ, mul_zero]
    exact hPBad

/-- **Counterexample to unqualified Remark 1 (`rmk:tight`) with ties**: in the Example 1 paired
design with $n = 4 > 2p$, $p = 1$, $B = 1$, target row set $\mathcal{R} = \{1, 2\}$ ($1$-indexed
$\{2, 3\}$), $X = (1, 0, 1, 0)^\top \notin \mathcal{C}(Z)$, $Z = (0, 1, 1, 0)^\top$, arbitrary
nuisance parameter $\theta$, $\alpha = 3/4 \in (0, 1)$, and centered non-zero exchangeable noise
$P = \frac{1}{2}\delta_{(1,1,1,1)^\top} + \frac{1}{2}\delta_{-(1,1,1,1)^\top}$, we have
$P_\pi Z = Z$ for all $\pi \in \mathcal{S}_{4 \mid \{1, 2\}}$ and
$|\mathcal{S}_{4 \mid \{1, 2\}}| = 2$, yet $T_{1,0} = T_{0,1}$ and $p_{\mathrm{val}} = 3/4$
almost surely, so $\Pr(p_{\mathrm{val}} \le \alpha \mid \mathcal{H}_0) = 1 > 3/4 = \alpha$. -/
theorem remark1_counterexample_with_ties :
    let X : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 1, 0]
    let Z : Matrix (Fin 4) (Fin 1) ℝ := !![0; 1; 1; 0]
    let R : Finset (Fin 4) := {1, 2}
    let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
    let P : Measure (EuclideanSpace ℝ (Fin 4)) :=
      ((2 : ℝ≥0∞)⁻¹) • (Measure.dirac v + Measure.dirac (-v))
    X ∉ colSpace Z ∧
      (∀ π ∈ fixedRowSubgroup R, permRows π Z = Z) ∧
      Fintype.card (fixedRowSubgroup R) = 2 ∧
      IsExchangeableNoise P ∧
      IsProbabilityMeasure P ∧
      (0 : ℝ) < (3 / 4 : ℝ) ∧
      ∀ θ : Fin 1 → ℝ,
        (3 / 4 : ℝ) <
          (jointTestLaw P R 1).real
            {q | conformalPValue
                   (fun i ↦ pairedFStatLeft (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1))
                   (fun i ↦ pairedFStatRight (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1)) ≤
                 (3 / 4 : ℝ)} := by
  classical
  dsimp only
  let X : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 1, 0]
  let Z : Matrix (Fin 4) (Fin 1) ℝ := !![0; 1; 1; 0]
  let R : Finset (Fin 4) := {1, 2}
  let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
  let P : Measure (EuclideanSpace ℝ (Fin 4)) :=
    ((2 : ℝ≥0∞)⁻¹) • (Measure.dirac v + Measure.dirac (-v))
  have hv_apply : ∀ i : Fin 4, v i = 1 := fun i ↦ by fin_cases i <;> rfl
  have hperm_v : ∀ σ : Equiv.Perm (Fin 4), permVec σ v = v := fun σ ↦ by
    ext i
    simp [permVec_apply, hv_apply]
  have hperm_neg_v : ∀ σ : Equiv.Perm (Fin 4), permVec σ (-v) = -v := fun σ ↦ by
    ext i
    simp [permVec_apply, hv_apply]
  have hZ : ∀ π ∈ fixedRowSubgroup R, permRows π Z = Z := by
    intro π hπ
    rw [mem_fixedRowSubgroup_iff] at hπ
    have h1 : π 1 = 1 := hπ 1 (by simp [R])
    have h2 : π 2 = 2 := hπ 2 (by simp [R])
    ext i j
    fin_cases j
    fin_cases i
    · have hne1 : π 0 ≠ 1 := fun h ↦ absurd (π.injective (h.trans h1.symm)) (by decide)
      have hne2 : π 0 ≠ 2 := fun h ↦ absurd (π.injective (h.trans h2.symm)) (by decide)
      have h0 : π 0 = 0 ∨ π 0 = 3 := by omega
      rcases h0 with h0 | h0 <;> simp [permRows_apply, h0, Z]
    · simp [permRows_apply, h1, Z]
    · simp [permRows_apply, h2, Z]
    · have hne1 : π 3 ≠ 1 := fun h ↦ absurd (π.injective (h.trans h1.symm)) (by decide)
      have hne2 : π 3 ≠ 2 := fun h ↦ absurd (π.injective (h.trans h2.symm)) (by decide)
      have h3 : π 3 = 0 ∨ π 3 = 3 := by omega
      rcases h3 with h3 | h3 <;> simp [permRows_apply, h3, Z]
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  refine ⟨?_, hZ, ?_, ?_, hP_prob, by norm_num, ?_⟩
  · intro hmem
    rw [colSpace_def] at hmem
    have h0 : ∀ w ∈ Submodule.span ℝ (Set.range (matrixCol Z)), w 0 = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨j, rfl⟩
        fin_cases j
        simp [Z]
      | zero => simp
      | add _ _ _ _ ha hb =>
        simp only [PiLp.add_apply]
        rw [ha, hb, add_zero]
      | smul c _ _ ha =>
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [ha, mul_zero]
    have hX0 := h0 X hmem
    simp [X] at hX0
  · rw [card_fixedRowSubgroup]
    have hRcard : R.card = 2 := by decide
    rw [hRcard]
    norm_num
  · rw [isExchangeableNoise_iff]
    intro σ
    rw [Measure.map_smul _ (measurable_permVec σ).aemeasurable,
      Measure.map_add _ _ (measurable_permVec σ),
      Measure.map_dirac' (measurable_permVec σ), Measure.map_dirac' (measurable_permVec σ),
      hperm_v σ, hperm_neg_v σ]
  · intro θ
    let S : Set (EuclideanSpace ℝ (Fin 4) × (Fin 1 → fixedRowSubgroup R)) :=
      {q | conformalPValue
             (fun i ↦ pairedFStatLeft (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1))
             (fun i ↦ pairedFStatRight (q.2 i).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + q.1)) ≤
           (3 / 4 : ℝ)}
    have hsub : ({v, -v} ×ˢ Set.univ) ⊆ S := by
      rintro ⟨ε, π⟩ ⟨hε, _⟩
      simp only [S, Set.mem_ofPred_eq, conformalPValue_def]
      obtain ⟨hL, hR⟩ := pairedFStat_eq_nullResid_of_permRows_eq X Z θ R hZ (π 0) ε
      have hfix : permVec (π 0).1⁻¹ ε = ε := by
        rcases hε with rfl | rfl
        · exact hperm_v _
        · exact hperm_neg_v _
      have heq :
          pairedFStatLeft (π 0).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + ε) =
            pairedFStatRight (π 0).1 X Z (WithLp.toLp 2 (Z.mulVec θ) + ε) := by
        rw [hL, hR, hfix]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, heq,
        lt_self_iff_false,
        ↓reduceIte]
      norm_num
    have hprob : IsProbabilityMeasure (jointTestLaw P R 1) := by
      rw [jointTestLaw_def]
      infer_instance
    have hbox : (jointTestLaw P R 1).real ({v, -v} ×ˢ Set.univ) = 1 := by
      rw [jointTestLaw_def, Measure.real, Measure.prod_prod, measure_univ, mul_one]
      have hPset : P {v, -v} = 1 := by
        simp only [P, smul_apply, add_apply, smul_eq_mul,
          Measure.dirac_apply_of_mem (Set.mem_insert v {-v}),
          Measure.dirac_apply_of_mem (Set.mem_insert_of_mem v (Set.mem_singleton (-v)))]
        rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      rw [hPset, ENNReal.toReal_one]
    have hmass : (1 : ℝ) ≤ (jointTestLaw P R 1).real S := by
      have hle := measureReal_mono (μ := jointTestLaw P R 1) hsub
      linarith
    linarith

end

end Papers.arxiv_2506_02906
