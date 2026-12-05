module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Haim Permuter, Flavio P. Calmon, "Optimized Couplings for Watermarking
   Large Language Models", arXiv:2505.08878 (v1), https://arxiv.org/abs/2505.08878. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08878.CorrelatedChannel

/-!
# Partition Symmetry, Minimax Duality, and Adversarial Vertex Reduction

Formalizes randomized partition expectations, worst-case and max-min correlated-channel (CC)
detection objectives, coordinate and alphabet permutation invariance, orbit symmetrization, and
the Robin Hood extreme-point reduction to the canonical adversarial token distribution under
standard Lean axioms.

## Main declarations and source correspondence (`arXiv:2505.08878v1`)

- §3.3 (`\label{sec:bm_design}`, `\label{eq:maxmin}`) & Appendix (`\label{eq:rdstar}`):
  `expectedCCDetection`, `expectedPartitionL1Dev`,
  `expectedCCDetection_eq_sub_expectedPartitionL1Dev`, `worstCaseDetection`, `worstCaseL1Dev`,
  `minimaxDetection`, `worstCaseDetection_eq_sub_worstCaseL1Dev`, `minimaxDetection_congr_equiv`.
- §3.3 (`\label{lem:permutation_invariance}`) & Appendix (`appendix.tex` lines 453–494):
  `worstCaseDetection_comp_coordPerm`, `worstCaseL1Dev_comp_coordPerm`,
  `worstCaseDetection_comp_alphabetPerm`, `IsCoordPermInvariant`, `symmetrizePartitionDist`,
  `isProbDist_symmetrizePartitionDist`, `isCoordPermInvariant_symmetrizePartitionDist`,
  `worstCaseDetection_le_symmetrizePartitionDist`, `worstCaseL1Dev_symmetrizePartitionDist_le`,
  `counterexample_lem_permutation_invariance_general_bijection`.
- Appendix (`appendix.tex` lines 499–512):
  `adversarialDist`, `isBoundedInfDist_adversarialDist`, `adversarialDist_eq_zero_of_ceil_le`,
  `expectedPartitionL1Dev_le_adversarialDist`,
  `worstCaseL1Dev_eq_expectedPartitionL1Dev_adversarialDist`,
  `worstCaseDetection_eq_expectedCCDetection_adversarialDist`.

## Formalization notes

In `\label{lem:permutation_invariance}` (`arXiv:2505.08878v1`, `main_arxiv.tex` lines 424–427 and
`appendix.tex` lines 482–485), the text writes an arbitrary bijection
$\phi : \mathcal{S}^m \to \mathcal{S}^m$, whereas the proof step
$\mathbb{E}_{P^\star}[g(\mathbf{q}, B^m)] =
\mathbb{E}_{\tilde{P}_\pi}[g(\pi \circ \mathbf{q}, B^m)]$
and orbit reduction (`appendix.tex` lines 489–498) use coordinate permutations
$\sigma \in \mathfrak{S}_m$ acting via $b \mapsto b \circ \sigma$ (proved in
`worstCaseDetection_comp_coordPerm`, together with alphabet permutations $b \mapsto \tau \circ b$
in `worstCaseDetection_comp_alphabetPerm`). Under an unrestricted bijection on $\mathcal{S}^m$,
invariance fails even at the maximizer $P^\star_{B^m}$: for $m = k = 2$ and $\lambda = 1 / 2$,
swapping balanced and constant partitions drops worst-case detection from $3 / 4$ to $1 / 2$
(`counterexample_lem_permutation_invariance_general_bijection`).
-/

public section

namespace Papers.arxiv_2505_08878

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Finset

section MinimaxObjectives
variable {X S : Type*}

/-- Expected correlated-channel detection probability $\mathbb{E}_{B \sim P_B}[R_d(Q_X, B)]$ under
token distribution $Q_X$ and partition law $P_B$. -/
noncomputable def expectedCCDetection [Fintype X] [DecidableEq X] [Fintype S]
    (QX : X → ℝ) (PB : (X → S) → ℝ) : ℝ :=
  ∑ b : X → S, PB b * ccDetectionProb QX b

lemma expectedCCDetection_def [Fintype X] [DecidableEq X] [Fintype S]
    (QX : X → ℝ) (PB : (X → S) → ℝ) :
    expectedCCDetection QX PB = ∑ b : X → S, PB b * ccDetectionProb QX b := by rfl

@[simp, grind =] lemma expectedCCDetection_apply [Fintype X] [DecidableEq X] [Fintype S]
    (QX : X → ℝ) (PB : (X → S) → ℝ) :
    expectedCCDetection QX PB = ∑ b : X → S, PB b * ccDetectionProb QX b := by rfl

/-- Expected partition $\ell^1$ deviation $\mathbb{E}_{B \sim P_B}[g(Q_X, B)]$ under token
distribution $Q_X$ and partition law $P_B$. -/
noncomputable def expectedPartitionL1Dev [Fintype X] [DecidableEq X] [Fintype S]
    (QX : X → ℝ) (PB : (X → S) → ℝ) : ℝ :=
  ∑ b : X → S, PB b * partitionL1Dev QX b

lemma expectedPartitionL1Dev_def [Fintype X] [DecidableEq X] [Fintype S]
    (QX : X → ℝ) (PB : (X → S) → ℝ) :
    expectedPartitionL1Dev QX PB = ∑ b : X → S, PB b * partitionL1Dev QX b := by rfl

@[simp, grind =] lemma expectedPartitionL1Dev_apply [Fintype X] [DecidableEq X] [Fintype S]
    (QX : X → ℝ) (PB : (X → S) → ℝ) :
    expectedPartitionL1Dev QX PB = ∑ b : X → S, PB b * partitionL1Dev QX b := by rfl

/-- Affine-linear relation between `expectedCCDetection` and `expectedPartitionL1Dev` for valid
probability distributions $Q_X$ and $P_B$. -/
theorem expectedCCDetection_eq_sub_expectedPartitionL1Dev
    [Fintype X] [DecidableEq X] [Fintype S] [Nonempty S]
    {QX : X → ℝ} (hQX : IsProbDist QX) {PB : (X → S) → ℝ} (hPB : IsProbDist PB) :
    expectedCCDetection QX PB =
      1 - 1 / (2 * (Fintype.card S : ℝ)) - (1 / 4 : ℝ) * expectedPartitionL1Dev QX PB := by
  rw [expectedCCDetection_apply, expectedPartitionL1Dev_apply]
  have hpt (b : X → S) : PB b * ccDetectionProb QX b =
      PB b * (1 - 1 / (2 * (Fintype.card S : ℝ))) -
        (1 / 4 : ℝ) * (PB b * partitionL1Dev QX b) := by
    rw [ccDetectionProb_eq_partitionL1Dev hQX b]; ring
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hPB.sum_eq_one, one_mul]

/-- Worst-case expected correlated-channel detection probability
$F(P_B) = \inf_{\|Q_X\|_\infty \le \lambda} \mathbb{E}_{P_B}[R_d(Q_X, B)]$. -/
noncomputable def worstCaseDetection [Fintype X] [DecidableEq X] [Fintype S]
    (lam : ℝ) (PB : (X → S) → ℝ) : ℝ :=
  sInf ((fun QX : X → ℝ ↦ expectedCCDetection QX PB) '' {QX | IsBoundedInfDist lam QX})

lemma worstCaseDetection_def [Fintype X] [DecidableEq X] [Fintype S]
    (lam : ℝ) (PB : (X → S) → ℝ) :
    worstCaseDetection lam PB =
      sInf ((fun QX : X → ℝ ↦ expectedCCDetection QX PB) '' {QX | IsBoundedInfDist lam QX}) := by
  rfl

/-- Worst-case expected partition $\ell^1$ deviation
$H(P_B) = \sup_{\|Q_X\|_\infty \le \lambda} \mathbb{E}_{P_B}[g(Q_X, B)]$. -/
noncomputable def worstCaseL1Dev [Fintype X] [DecidableEq X] [Fintype S]
    (lam : ℝ) (PB : (X → S) → ℝ) : ℝ :=
  sSup ((fun QX : X → ℝ ↦ expectedPartitionL1Dev QX PB) '' {QX | IsBoundedInfDist lam QX})

lemma worstCaseL1Dev_def [Fintype X] [DecidableEq X] [Fintype S]
    (lam : ℝ) (PB : (X → S) → ℝ) :
    worstCaseL1Dev lam PB =
      sSup ((fun QX : X → ℝ ↦ expectedPartitionL1Dev QX PB) '' {QX | IsBoundedInfDist lam QX}) := by
  rfl

/-- Max-min correlated-channel detection probability
$R_d^\star(\lambda) = \sup_{P_B} \inf_{\|Q_X\|_\infty \le \lambda}
\mathbb{E}_{P_B}[R_d(Q_X, B)]$. -/
noncomputable def minimaxDetection (X S : Type*) [Fintype X] [DecidableEq X] [Fintype S]
    (lam : ℝ) : ℝ :=
  sSup (worstCaseDetection (X := X) (S := S) lam '' {PB | IsProbDist PB})

lemma minimaxDetection_def (X S : Type*) [Fintype X] [DecidableEq X] [Fintype S] (lam : ℝ) :
    minimaxDetection X S lam =
      sSup (worstCaseDetection (X := X) (S := S) lam '' {PB | IsProbDist PB}) := by rfl

/-- For any probability distribution $Q_X$ and nonempty alphabet $S$, `partitionL1Dev QX b` lies in
$[0, 2]$. -/
theorem partitionL1Dev_le_two [Fintype X] [Fintype S] [Nonempty S]
    {QX : X → ℝ} (hQX : IsProbDist QX) (b : X → S) :
    0 ≤ partitionL1Dev QX b ∧ partitionL1Dev QX b ≤ 2 := by
  have hPY := isProbDist_partitionDist hQX b
  have hPS := isProbDist_unifProbDist (S := S)
  refine ⟨by rw [partitionL1Dev_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  rw [partitionL1Dev_apply]
  calc
    ∑ s : S, |partitionDist QX b s - unifProbDist S s|
      ≤ ∑ s : S, (partitionDist QX b s + unifProbDist S s) := by
        refine Finset.sum_le_sum fun s _ ↦ (abs_sub _ _).trans_eq ?_
        rw [abs_of_nonneg (hPY.nonneg s), abs_of_nonneg (hPS.nonneg s)]
    _ = 2 := by rw [Finset.sum_add_distrib, hPY.sum_eq_one, hPS.sum_eq_one]; norm_num

private lemma ccDetectionProb_bounds [Fintype X] [Fintype S] [Nonempty S]
    {QX : X → ℝ} (hQX : IsProbDist QX) (b : X → S) :
    0 ≤ ccDetectionProb QX b ∧ ccDetectionProb QX b ≤ 1 := by
  obtain ⟨h0, h2⟩ := partitionL1Dev_le_two hQX b
  have hS : (1 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hinv_nn : 0 ≤ 1 / (2 * (Fintype.card S : ℝ)) := by positivity
  have hinv_le : 1 / (2 * (Fintype.card S : ℝ)) ≤ 1 / 2 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  rw [ccDetectionProb_eq_partitionL1Dev hQX b]
  exact ⟨by linarith, by linarith⟩

/-- When $P_B \ge 0$ and $S$ is nonempty, `expectedCCDetection · PB` is bounded below on the
$\lambda$-bounded simplex. -/
lemma bddBelow_image_expectedCCDetection [Fintype X] [DecidableEq X] [Fintype S] [Nonempty S]
    (lam : ℝ) {PB : (X → S) → ℝ} (hPB : ∀ b, 0 ≤ PB b) :
    BddBelow ((fun QX : X → ℝ ↦ expectedCCDetection QX PB) '' {QX | IsBoundedInfDist lam QX}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨QX, hQX, rfl⟩; dsimp only
  rw [expectedCCDetection_apply]
  exact Finset.sum_nonneg fun b _ ↦
    mul_nonneg (hPB b) (ccDetectionProb_bounds hQX.isProbDist b).1

/-- When $P_B \ge 0$ and $S$ is nonempty, `expectedPartitionL1Dev · PB` is bounded above on the
$\lambda$-bounded simplex. -/
lemma bddAbove_image_expectedPartitionL1Dev [Fintype X] [DecidableEq X] [Fintype S] [Nonempty S]
    (lam : ℝ) {PB : (X → S) → ℝ} (hPB : ∀ b, 0 ≤ PB b) :
    BddAbove
      ((fun QX : X → ℝ ↦ expectedPartitionL1Dev QX PB) '' {QX | IsBoundedInfDist lam QX}) := by
  refine ⟨∑ b : X → S, PB b * 2, ?_⟩
  rintro _ ⟨QX, hQX, rfl⟩; dsimp only
  rw [expectedPartitionL1Dev_apply]
  exact Finset.sum_le_sum fun b _ ↦
    mul_le_mul_of_nonneg_left (partitionL1Dev_le_two hQX.isProbDist b).2 (hPB b)

/-- Worst-case detection lower-bounds `expectedCCDetection QX PB` at every feasible $Q_X$. -/
lemma worstCaseDetection_le_expectedCCDetection
    [Fintype X] [DecidableEq X] [Fintype S] [Nonempty S]
    {lam : ℝ} {QX : X → ℝ} (hQX : IsBoundedInfDist lam QX)
    {PB : (X → S) → ℝ} (hPB : IsProbDist PB) :
    worstCaseDetection lam PB ≤ expectedCCDetection QX PB := by
  rw [worstCaseDetection_def]
  exact csInf_le (bddBelow_image_expectedCCDetection lam hPB.nonneg) ⟨QX, hQX, rfl⟩

/-- Greatest-lower-bound characterization of `worstCaseDetection` when $|X|^{-1} \le \lambda$. -/
lemma le_worstCaseDetection_iff
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype S] [Nonempty S]
    {lam : ℝ} (hlam : (Fintype.card X : ℝ)⁻¹ ≤ lam)
    {PB : (X → S) → ℝ} (hPB : IsProbDist PB) {c : ℝ} :
    c ≤ worstCaseDetection lam PB ↔
      ∀ QX : X → ℝ, IsBoundedInfDist lam QX → c ≤ expectedCCDetection QX PB := by
  have hne : ({QX : X → ℝ | IsBoundedInfDist lam QX}).Nonempty :=
    exists_isBoundedInfDist_iff.mpr hlam
  rw [worstCaseDetection_def,
    le_csInf_iff (bddBelow_image_expectedCCDetection lam hPB.nonneg) (hne.image _)]
  exact ⟨fun h QX hQX ↦ h _ ⟨QX, hQX, rfl⟩, by rintro h _ ⟨QX, hQX, rfl⟩; exact h QX hQX⟩

/-- Minimax duality relating `worstCaseDetection` and `worstCaseL1Dev` when
$|X|^{-1} \le \lambda$. -/
theorem worstCaseDetection_eq_sub_worstCaseL1Dev
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype S] [Nonempty S]
    {lam : ℝ} (hlam : (Fintype.card X : ℝ)⁻¹ ≤ lam)
    {PB : (X → S) → ℝ} (hPB : IsProbDist PB) :
    worstCaseDetection lam PB =
      1 - 1 / (2 * (Fintype.card S : ℝ)) - (1 / 4 : ℝ) * worstCaseL1Dev lam PB := by
  set C : ℝ := 1 - 1 / (2 * (Fintype.card S : ℝ))
  have hne : ({QX : X → ℝ | IsBoundedInfDist lam QX}).Nonempty :=
    exists_isBoundedInfDist_iff.mpr hlam
  apply le_antisymm
  · have hsup : worstCaseL1Dev lam PB ≤ 4 * (C - worstCaseDetection lam PB) := by
      rw [worstCaseL1Dev_def]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨QX, hQX, rfl⟩
      have hle := worstCaseDetection_le_expectedCCDetection hQX hPB
      rw [expectedCCDetection_eq_sub_expectedPartitionL1Dev hQX.isProbDist hPB] at hle
      linarith
    linarith
  · rw [le_worstCaseDetection_iff hlam hPB]
    intro QX hQX
    have hle : expectedPartitionL1Dev QX PB ≤ worstCaseL1Dev lam PB := by
      rw [worstCaseL1Dev_def]
      exact le_csSup (bddAbove_image_expectedPartitionL1Dev lam hPB.nonneg) ⟨QX, hQX, rfl⟩
    rw [expectedCCDetection_eq_sub_expectedPartitionL1Dev hQX.isProbDist hPB]
    linarith

/-- On nonempty $X$ and $S$ with $|X|^{-1} \le \lambda$, `worstCaseDetection lam` is bounded above
on the simplex of partition distributions. -/
lemma bddAbove_image_worstCaseDetection
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype S] [Nonempty S]
    {lam : ℝ} (hlam : (Fintype.card X : ℝ)⁻¹ ≤ lam) :
    BddAbove (worstCaseDetection (X := X) (S := S) lam '' {PB | IsProbDist PB}) := by
  obtain ⟨QX₀, hQX₀⟩ := exists_isBoundedInfDist_iff.mpr hlam
  refine ⟨1, ?_⟩
  rintro _ ⟨PB, hPB, rfl⟩
  refine (worstCaseDetection_le_expectedCCDetection hQX₀ hPB).trans ?_
  rw [expectedCCDetection_apply]
  calc
    ∑ b : X → S, PB b * ccDetectionProb QX₀ b ≤ ∑ b : X → S, PB b * 1 :=
      Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (ccDetectionProb_bounds hQX₀.isProbDist b).2 (hPB.nonneg b)
    _ = 1 := by simp [hPB.sum_eq_one]

/-- Every partition distribution $P_B$ achieves at most `minimaxDetection X S lam`. -/
lemma worstCaseDetection_le_minimaxDetection
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype S] [Nonempty S]
    {lam : ℝ} (hlam : (Fintype.card X : ℝ)⁻¹ ≤ lam)
    {PB : (X → S) → ℝ} (hPB : IsProbDist PB) :
    worstCaseDetection lam PB ≤ minimaxDetection X S lam := by
  rw [minimaxDetection_def]
  exact le_csSup (bddAbove_image_worstCaseDetection hlam) ⟨PB, hPB, rfl⟩

private lemma partitionDist_congr_equiv {X' S' : Type*} [Fintype X] [Fintype X']
    (eX : X ≃ X') (eS : S ≃ S') (QX : X → ℝ) (b : X → S) (s : S) :
    partitionDist (QX ∘ eX.symm) (Equiv.arrowCongr eX eS b) (eS s) = partitionDist QX b s := by
  rw [partitionDist_apply, partitionDist_apply, ← Equiv.sum_comp eX]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have heq : (Equiv.arrowCongr eX eS b (eX x) = eS s) ↔ (b x = s) := by
    simp [Equiv.arrowCongr_apply, eS.injective.eq_iff]
  by_cases h : b x = s
  · rw [Set.indicator_of_mem (heq.mpr h), Set.indicator_of_mem h]; simp
  · rw [Set.indicator_of_notMem (mt heq.mp h), Set.indicator_of_notMem h]

private lemma partitionL1Dev_congr_equiv {X' S' : Type*}
    [Fintype X] [Fintype X'] [Fintype S] [Fintype S']
    (eX : X ≃ X') (eS : S ≃ S') (QX : X → ℝ) (b : X → S) :
    partitionL1Dev (QX ∘ eX.symm) (Equiv.arrowCongr eX eS b) = partitionL1Dev QX b := by
  rw [partitionL1Dev_apply, partitionL1Dev_apply, ← Equiv.sum_comp eS]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [partitionDist_congr_equiv eX eS QX b s, unifProbDist_apply, unifProbDist_apply,
    Fintype.card_congr eS]

private lemma ccDetectionProb_congr_equiv {X' S' : Type*}
    [Fintype X] [Fintype X'] [Fintype S] [Fintype S']
    (eX : X ≃ X') (eS : S ≃ S') {QX : X → ℝ} (hQX : IsProbDist QX) (b : X → S) :
    ccDetectionProb (QX ∘ eX.symm) (Equiv.arrowCongr eX eS b) = ccDetectionProb QX b := by
  by_cases hS : Nonempty S
  · have hS' : Nonempty S' := hS.map eS
    rw [ccDetectionProb_eq_partitionL1Dev (hQX.comp_equiv eX.symm) _,
      ccDetectionProb_eq_partitionL1Dev hQX b, partitionL1Dev_congr_equiv eX eS QX b,
      Fintype.card_congr eS]
  · have hES : IsEmpty S := not_nonempty_iff.mp hS
    have hES' : IsEmpty S' := eS.symm.isEmpty
    simp [ccDetectionProb_apply, detectionProb_apply]

private lemma isBoundedInfDist_comp_equiv {X' : Type*} [Fintype X] [Fintype X']
    (eX : X ≃ X') {lam : ℝ} {QX : X' → ℝ} :
    IsBoundedInfDist lam (QX ∘ eX) ↔ IsBoundedInfDist lam QX := by
  refine ⟨fun ⟨hP, hle⟩ ↦ ⟨?_, fun x' ↦ ?_⟩,
    fun ⟨hP, hle⟩ ↦ ⟨hP.comp_equiv eX, fun x ↦ hle (eX x)⟩⟩
  · convert hP.comp_equiv eX.symm; ext x'; simp
  · simpa using hle (eX.symm x')

private lemma worstCaseDetection_congr_equiv {X' S' : Type*}
    [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype S] [Fintype S']
    (eX : X ≃ X') (eS : S ≃ S') (lam : ℝ) (PB : (X' → S') → ℝ) :
    worstCaseDetection lam (PB ∘ Equiv.arrowCongr eX eS) = worstCaseDetection lam PB := by
  rw [worstCaseDetection_def, worstCaseDetection_def]; congr 1; ext r; constructor
  · rintro ⟨QX, hQX, rfl⟩
    refine ⟨QX ∘ eX.symm, (isBoundedInfDist_comp_equiv eX.symm).mpr hQX, ?_⟩; dsimp only
    rw [expectedCCDetection_apply, expectedCCDetection_apply,
      ← Equiv.sum_comp (Equiv.arrowCongr eX eS)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Function.comp_apply, ccDetectionProb_congr_equiv eX eS hQX.isProbDist b]
  · rintro ⟨QX', hQX', rfl⟩
    refine ⟨QX' ∘ eX, (isBoundedInfDist_comp_equiv eX).mpr hQX', ?_⟩; dsimp only
    rw [expectedCCDetection_apply, expectedCCDetection_apply,
      ← Equiv.sum_comp (Equiv.arrowCongr eX eS)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hQX_eq : (QX' ∘ eX) ∘ eX.symm = QX' := by ext x'; simp
    rw [Function.comp_apply,
      ← ccDetectionProb_congr_equiv eX eS ((isBoundedInfDist_comp_equiv eX).mpr hQX').isProbDist b,
      hQX_eq]

private lemma worstCaseL1Dev_congr_equiv {X' S' : Type*}
    [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype S] [Fintype S']
    (eX : X ≃ X') (eS : S ≃ S') (lam : ℝ) (PB : (X' → S') → ℝ) :
    worstCaseL1Dev lam (PB ∘ Equiv.arrowCongr eX eS) = worstCaseL1Dev lam PB := by
  rw [worstCaseL1Dev_def, worstCaseL1Dev_def]; congr 1; ext r; constructor
  · rintro ⟨QX, hQX, rfl⟩
    refine ⟨QX ∘ eX.symm, (isBoundedInfDist_comp_equiv eX.symm).mpr hQX, ?_⟩; dsimp only
    rw [expectedPartitionL1Dev_apply, expectedPartitionL1Dev_apply,
      ← Equiv.sum_comp (Equiv.arrowCongr eX eS)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Function.comp_apply, partitionL1Dev_congr_equiv eX eS QX b]
  · rintro ⟨QX', hQX', rfl⟩
    refine ⟨QX' ∘ eX, (isBoundedInfDist_comp_equiv eX).mpr hQX', ?_⟩; dsimp only
    rw [expectedPartitionL1Dev_apply, expectedPartitionL1Dev_apply,
      ← Equiv.sum_comp (Equiv.arrowCongr eX eS)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hQX_eq : (QX' ∘ eX) ∘ eX.symm = QX' := by ext x'; simp
    rw [Function.comp_apply, ← partitionL1Dev_congr_equiv eX eS (QX' ∘ eX) b, hQX_eq]

/-- Invariance of `minimaxDetection X S lam` under vocabulary and side-information bijections
$X \simeq X'$ and $S \simeq S'$. -/
theorem minimaxDetection_congr_equiv {X X' S S' : Type*}
    [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype S] [Fintype S']
    (eX : X ≃ X') (eS : S ≃ S') (lam : ℝ) :
    minimaxDetection X S lam = minimaxDetection X' S' lam := by
  let eB : (X → S) ≃ (X' → S') := Equiv.arrowCongr eX eS
  rw [minimaxDetection_def, minimaxDetection_def]; congr 1; ext r; constructor
  · rintro ⟨PB, hPB, rfl⟩
    refine ⟨PB ∘ eB.symm, hPB.comp_equiv eB.symm, ?_⟩
    have hcomp : (PB ∘ eB.symm) ∘ Equiv.arrowCongr eX eS = PB := by
      ext b; exact congrArg PB (eB.symm_apply_apply b)
    exact (worstCaseDetection_congr_equiv eX eS lam (PB ∘ eB.symm)).symm.trans
      (congrArg (worstCaseDetection lam) hcomp)
  · rintro ⟨PB', hPB', rfl⟩
    exact ⟨PB' ∘ eB, hPB'.comp_equiv eB, worstCaseDetection_congr_equiv eX eS lam PB'⟩

end MinimaxObjectives

section PermutationSymmetry
variable {X S : Type*}

/-- Coordinate-permutation invariance of `worstCaseDetection`: permuting vocabulary coordinates via
$b \mapsto b \circ \sigma$ preserves $F(P_B)$. -/
theorem worstCaseDetection_comp_coordPerm [Fintype X] [DecidableEq X] [Fintype S]
    (lam : ℝ) (PB : (X → S) → ℝ) (σ : Equiv.Perm X) :
    worstCaseDetection lam (fun b ↦ PB (b ∘ σ)) = worstCaseDetection lam PB := by
  have h : (fun b : X → S ↦ PB (b ∘ σ)) = PB ∘ Equiv.arrowCongr σ.symm (Equiv.refl S) := by
    ext b; rfl
  rw [h, worstCaseDetection_congr_equiv σ.symm (Equiv.refl S) lam PB]

/-- Coordinate-permutation invariance of `worstCaseL1Dev`: permuting vocabulary coordinates via
$b \mapsto b \circ \sigma$ preserves $H(P_B)$. -/
theorem worstCaseL1Dev_comp_coordPerm [Fintype X] [DecidableEq X] [Fintype S]
    (lam : ℝ) (PB : (X → S) → ℝ) (σ : Equiv.Perm X) :
    worstCaseL1Dev lam (fun b ↦ PB (b ∘ σ)) = worstCaseL1Dev lam PB := by
  have h : (fun b : X → S ↦ PB (b ∘ σ)) = PB ∘ Equiv.arrowCongr σ.symm (Equiv.refl S) := by
    ext b; rfl
  rw [h, worstCaseL1Dev_congr_equiv σ.symm (Equiv.refl S) lam PB]

/-- Alphabet-permutation invariance of `worstCaseDetection`: permuting side-information labels via
$b \mapsto \tau \circ b$ preserves $F(P_B)$. -/
theorem worstCaseDetection_comp_alphabetPerm [Fintype X] [DecidableEq X] [Fintype S]
    (lam : ℝ) (PB : (X → S) → ℝ) (τ : Equiv.Perm S) :
    worstCaseDetection lam (fun b ↦ PB (τ ∘ b)) = worstCaseDetection lam PB := by
  have h : (fun b : X → S ↦ PB (τ ∘ b)) = PB ∘ Equiv.arrowCongr (Equiv.refl X) τ := by
    ext b; rfl
  rw [h, worstCaseDetection_congr_equiv (Equiv.refl X) τ lam PB]

/-- Predicate asserting that a partition distribution $P_B : (X \to S) \to \mathbb{R}$ is invariant
under all vocabulary permutations $\sigma \in \mathrm{Perm}(X)$. -/
def IsCoordPermInvariant (PB : (X → S) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm X) (b : X → S), PB (b ∘ σ) = PB b

lemma isCoordPermInvariant_def (PB : (X → S) → ℝ) :
    IsCoordPermInvariant PB = (∀ (σ : Equiv.Perm X) (b : X → S), PB (b ∘ σ) = PB b) := by rfl

@[simp, grind =] lemma isCoordPermInvariant_iff {PB : (X → S) → ℝ} :
    IsCoordPermInvariant PB ↔ ∀ (σ : Equiv.Perm X) (b : X → S), PB (b ∘ σ) = PB b := by rfl

/-- Reynolds orbit-averaging operator
$(\mathrm{sym}\, P_B)(b) = \frac{1}{|\mathrm{Perm}(X)|} \sum_{\sigma \in \mathrm{Perm}(X)}
P_B(b \circ \sigma)$. -/
noncomputable def symmetrizePartitionDist [Fintype X] [DecidableEq X]
    (PB : (X → S) → ℝ) (b : X → S) : ℝ :=
  (Fintype.card (Equiv.Perm X) : ℝ)⁻¹ * ∑ σ : Equiv.Perm X, PB (b ∘ σ)

lemma symmetrizePartitionDist_def [Fintype X] [DecidableEq X] (PB : (X → S) → ℝ) :
    symmetrizePartitionDist PB =
      fun b ↦ (Fintype.card (Equiv.Perm X) : ℝ)⁻¹ * ∑ σ : Equiv.Perm X, PB (b ∘ σ) := by rfl

@[simp, grind =] lemma symmetrizePartitionDist_apply [Fintype X] [DecidableEq X]
    (PB : (X → S) → ℝ) (b : X → S) :
    symmetrizePartitionDist PB b =
      (Fintype.card (Equiv.Perm X) : ℝ)⁻¹ * ∑ σ : Equiv.Perm X, PB (b ∘ σ) := by rfl

/-- Orbit symmetrization preserves probability distributions on $X \to S$. -/
lemma isProbDist_symmetrizePartitionDist [Fintype X] [DecidableEq X] [Fintype S]
    {PB : (X → S) → ℝ} (hPB : IsProbDist PB) :
    IsProbDist (symmetrizePartitionDist PB) := by
  have hC : (0 : ℝ) < (Fintype.card (Equiv.Perm X) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine isProbDist_iff.mpr ⟨fun b ↦ ?_, ?_⟩
  · rw [symmetrizePartitionDist_apply]
    exact mul_nonneg (inv_nonneg.mpr hC.le) (Finset.sum_nonneg fun σ _ ↦ hPB.nonneg (b ∘ σ))
  · simp_rw [symmetrizePartitionDist_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hperm (σ : Equiv.Perm X) : ∑ b : X → S, PB (b ∘ σ) = 1 :=
      (hPB.comp_equiv (Equiv.arrowCongr σ.symm (Equiv.refl S))).sum_eq_one
    simp_rw [hperm]; simp [hC.ne']

/-- Orbit symmetrization yields a coordinate-permutation-invariant partition function. -/
lemma isCoordPermInvariant_symmetrizePartitionDist [Fintype X] [DecidableEq X]
    (PB : (X → S) → ℝ) : IsCoordPermInvariant (symmetrizePartitionDist PB) := by
  intro τ b
  rw [symmetrizePartitionDist_apply, symmetrizePartitionDist_apply]; congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
  exact Finset.sum_congr rfl fun σ _ ↦ by congr 1; ext x; simp

/-- Symmetrizing $P_B$ across coordinate permutations weakly improves `worstCaseDetection`. -/
theorem worstCaseDetection_le_symmetrizePartitionDist
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype S] [Nonempty S]
    {lam : ℝ} (hlam : (Fintype.card X : ℝ)⁻¹ ≤ lam)
    {PB : (X → S) → ℝ} (hPB : IsProbDist PB) :
    worstCaseDetection lam PB ≤ worstCaseDetection lam (symmetrizePartitionDist PB) := by
  have hC : (0 : ℝ) < (Fintype.card (Equiv.Perm X) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_worstCaseDetection_iff hlam (isProbDist_symmetrizePartitionDist hPB)]
  intro QX hQX
  have hrew : expectedCCDetection QX (symmetrizePartitionDist PB) =
      (Fintype.card (Equiv.Perm X) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm X, expectedCCDetection QX (fun b ↦ PB (b ∘ σ)) := by
    rw [expectedCCDetection_apply]
    simp_rw [symmetrizePartitionDist_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]; rfl
  rw [hrew]
  calc
    worstCaseDetection lam PB
      = (Fintype.card (Equiv.Perm X) : ℝ)⁻¹ *
          ∑ _ : Equiv.Perm X, worstCaseDetection lam PB := by simp [hC.ne']
    _ ≤ (Fintype.card (Equiv.Perm X) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm X, expectedCCDetection QX (fun b ↦ PB (b ∘ σ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) (inv_nonneg.mpr hC.le)
        rw [← worstCaseDetection_comp_coordPerm lam PB σ]
        exact worstCaseDetection_le_expectedCCDetection hQX
          (hPB.comp_equiv (Equiv.arrowCongr σ.symm (Equiv.refl S)))

/-- Symmetrizing $P_B$ across coordinate permutations weakly decreases `worstCaseL1Dev`. -/
theorem worstCaseL1Dev_symmetrizePartitionDist_le
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype S] [Nonempty S]
    {lam : ℝ} (hlam : (Fintype.card X : ℝ)⁻¹ ≤ lam)
    {PB : (X → S) → ℝ} (hPB : IsProbDist PB) :
    worstCaseL1Dev lam (symmetrizePartitionDist PB) ≤ worstCaseL1Dev lam PB := by
  have hle := worstCaseDetection_le_symmetrizePartitionDist hlam hPB
  rw [worstCaseDetection_eq_sub_worstCaseL1Dev hlam hPB,
    worstCaseDetection_eq_sub_worstCaseL1Dev hlam (isProbDist_symmetrizePartitionDist hPB)] at hle
  linarith

/-- Uniform distribution over the two balanced partitions $b : \mathrm{Fin}\,2 \to \mathrm{Fin}\,2$
satisfying $b(0) \ne b(1)$. -/
noncomputable def balancedDistFinTwo : (Fin 2 → Fin 2) → ℝ :=
  fun b ↦ if b 0 ≠ b 1 then 1 / 2 else 0

lemma balancedDistFinTwo_def :
    balancedDistFinTwo = fun b ↦ if b 0 ≠ b 1 then 1 / 2 else 0 := by rfl

@[simp, grind =] lemma balancedDistFinTwo_apply (b : Fin 2 → Fin 2) :
    balancedDistFinTwo b = if b 0 ≠ b 1 then 1 / 2 else 0 := by rfl

/-- Involution on $\mathrm{Fin}\,2 \to \mathrm{Fin}\,2$ flipping the second coordinate, which swaps
the balanced partitions $\{[0, 1], [1, 0]\}$ with the constant partitions $\{[0, 0], [1, 1]\}$. -/
def swapBalancedConstEquiv : Equiv.Perm (Fin 2 → Fin 2) where
  toFun b i := if i = 0 then b 0 else b 1 + 1
  invFun b i := if i = 0 then b 0 else b 1 + 1
  left_inv b := by ext i; fin_cases i <;> [rfl; (dsimp; generalize b 1 = s; fin_cases s <;> rfl)]
  right_inv b := by ext i; fin_cases i <;> [rfl; (dsimp; generalize b 1 = s; fin_cases s <;> rfl)]

lemma swapBalancedConstEquiv_def :
    (swapBalancedConstEquiv : (Fin 2 → Fin 2) → Fin 2 → Fin 2) =
      fun b i ↦ if i = 0 then b 0 else b 1 + 1 := by rfl

@[simp, grind =] lemma swapBalancedConstEquiv_apply (b : Fin 2 → Fin 2) (i : Fin 2) :
    swapBalancedConstEquiv b i = if i = 0 then b 0 else b 1 + 1 := by rfl

private lemma worstCaseDetection_half_fin_two (PB : (Fin 2 → Fin 2) → ℝ) :
    worstCaseDetection (1 / 2) PB = expectedCCDetection (unifProbDist (Fin 2)) PB := by
  have hset : {QX : Fin 2 → ℝ | IsBoundedInfDist (1 / 2) QX} = {unifProbDist (Fin 2)} := by
    ext QX; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
    · rintro ⟨hQX, hle⟩
      have hsum := hQX.sum_eq_one; rw [Fin.sum_univ_two] at hsum
      have h0 := hle 0; have h1 := hle 1
      ext i; fin_cases i <;> (rw [unifProbDist_apply]; norm_num; linarith)
    · rintro rfl
      exact ⟨isProbDist_unifProbDist, fun i ↦ by rw [unifProbDist_apply]; norm_num⟩
  rw [worstCaseDetection_def, hset, Set.image_singleton, csInf_singleton]

/-- Counterexample showing that unrestricted bijections $\phi : S^X \to S^X$ do not preserve
`worstCaseDetection`, even at the optimal partition distribution `balancedDistFinTwo`. -/
theorem counterexample_lem_permutation_invariance_general_bijection :
    IsProbDist balancedDistFinTwo ∧
      (∀ PB : (Fin 2 → Fin 2) → ℝ, IsProbDist PB →
        worstCaseDetection (1 / 2) PB ≤ worstCaseDetection (1 / 2) balancedDistFinTwo) ∧
      worstCaseDetection (1 / 2) balancedDistFinTwo = 3 / 4 ∧
      worstCaseDetection (1 / 2) (balancedDistFinTwo ∘ swapBalancedConstEquiv) = 1 / 2 ∧
      worstCaseDetection (1 / 2) (balancedDistFinTwo ∘ swapBalancedConstEquiv) ≠
        worstCaseDetection (1 / 2) balancedDistFinTwo := by
  let e2 : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun b ↦ (b 0, b 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun b ↦ by ext i; fin_cases i <;> rfl }
  have hbal : IsProbDist balancedDistFinTwo := by
    refine isProbDist_iff.mpr ⟨fun b ↦ by rw [balancedDistFinTwo_apply]; split_ifs <;> norm_num, ?_⟩
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num [e2]
  have hdet (b : Fin 2 → Fin 2) :
      ccDetectionProb (unifProbDist (Fin 2)) b = if b 0 ≠ b 1 then 3 / 4 else 1 / 2 := by
    rw [ccDetectionProb_fin_two_eq_min isProbDist_unifProbDist b]
    have hp (s : Fin 2) : partitionDist (unifProbDist (Fin 2)) b s =
        (if b 0 = s then (1 / 2 : ℝ) else 0) + (if b 1 = s then (1 / 2 : ℝ) else 0) := by
      rw [partitionDist_apply, Fin.sum_univ_two]; congr 1
      · by_cases h : b 0 = s <;> simp [h]
      · by_cases h : b 1 = s <;> simp [h]
    rw [hp 0, hp 1]
    generalize b 0 = s0; generalize b 1 = s1
    fin_cases s0 <;> fin_cases s1 <;> norm_num
  have hopt_val : worstCaseDetection (1 / 2) balancedDistFinTwo = 3 / 4 := by
    rw [worstCaseDetection_half_fin_two, expectedCCDetection_apply]
    simp_rw [hdet, balancedDistFinTwo_apply]
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num [e2]
  have hswap_val : worstCaseDetection (1 / 2) (balancedDistFinTwo ∘ swapBalancedConstEquiv) =
      1 / 2 := by
    rw [worstCaseDetection_half_fin_two, expectedCCDetection_apply]
    simp_rw [hdet, Function.comp_apply, balancedDistFinTwo_apply]
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    norm_num [e2]
  have hmax (PB : (Fin 2 → Fin 2) → ℝ) (hPB : IsProbDist PB) :
      worstCaseDetection (1 / 2) PB ≤ worstCaseDetection (1 / 2) balancedDistFinTwo := by
    rw [hopt_val, worstCaseDetection_half_fin_two, expectedCCDetection_apply]
    calc
      ∑ b : Fin 2 → Fin 2, PB b * ccDetectionProb (unifProbDist (Fin 2)) b
        ≤ ∑ b : Fin 2 → Fin 2, PB b * (3 / 4) :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
            (ccDetectionProb_fin_two_le_three_quarters isProbDist_unifProbDist b) (hPB.nonneg b)
      _ = 3 / 4 := by rw [← Finset.sum_mul, hPB.sum_eq_one, one_mul]
  exact ⟨hbal, hmax, hopt_val, hswap_val, by rw [hswap_val, hopt_val]; norm_num⟩

end PermutationSymmetry

section AdversarialVertexReduction
variable {S : Type*}

/-- Canonical extreme-point adversarial token distribution
$q^\star_\lambda = (\lambda, \dots, \lambda, 1 - t\lambda, 0, \dots, 0)$ on $\mathrm{Fin}\,m$ with
$t = \lfloor 1 / \lambda \rfloor$. -/
noncomputable def adversarialDist (m : ℕ) (lam : ℝ) (i : Fin m) : ℝ :=
  let t := ⌊1 / lam⌋₊
  if i.1 < t then lam else if i.1 = t then 1 - (t : ℝ) * lam else 0

lemma adversarialDist_def (m : ℕ) (lam : ℝ) :
    adversarialDist m lam = fun i : Fin m ↦
      let t := ⌊1 / lam⌋₊
      if i.1 < t then lam else if i.1 = t then 1 - (t : ℝ) * lam else 0 := by rfl

@[simp, grind =] lemma adversarialDist_apply (m : ℕ) (lam : ℝ) (i : Fin m) :
    adversarialDist m lam i =
      if i.1 < ⌊1 / lam⌋₊ then lam
      else if i.1 = ⌊1 / lam⌋₊ then 1 - (⌊1 / lam⌋₊ : ℝ) * lam else 0 := by rfl

private lemma card_filter_val_lt {m t : ℕ} (htm : t ≤ m) :
    #(Finset.univ.filter fun i : Fin m ↦ i.1 < t) = t := by
  trans #(Finset.univ : Finset (Fin t))
  · refine Finset.card_bij
      (fun (i : Fin m) hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin t)) ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin t → ℕ) h)
    · intro j _
      exact ⟨⟨j.1, j.2.trans_le htm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  · simp

/-- For $1 \le m$ and $m^{-1} \le \lambda \le 1$, `adversarialDist m lam` belongs to the
$\lambda$-bounded probability simplex on $\mathrm{Fin}\,m$. -/
theorem isBoundedInfDist_adversarialDist {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1) :
    IsBoundedInfDist lam (adversarialDist m lam) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpos : 0 < lam := lt_of_lt_of_le (inv_pos.mpr hm_pos) hlo
  have h1div : 1 ≤ 1 / lam := (one_le_div hpos).mpr hhi
  set t := ⌊1 / lam⌋₊
  have ht_le : (t : ℝ) ≤ 1 / lam := Nat.floor_le (zero_le_one.trans h1div)
  have ht_mul_le : (t : ℝ) * lam ≤ 1 := (le_div_iff₀ hpos).mp ht_le
  have ht_lt : 1 / lam < (t : ℝ) + 1 := Nat.lt_floor_add_one (1 / lam)
  have hrem_lt : 1 - (t : ℝ) * lam < lam := by
    have h1 : 1 < ((t : ℝ) + 1) * lam := (div_lt_iff₀ hpos).mp ht_lt
    linarith
  have hdiv_m : 1 / lam ≤ (m : ℝ) := by
    rw [div_le_iff₀ hpos]
    calc (1 : ℝ) = (m : ℝ) * (m : ℝ)⁻¹ := (mul_inv_cancel₀ hm_pos.ne').symm
      _ ≤ (m : ℝ) * lam := mul_le_mul_of_nonneg_left hlo hm_pos.le
  have htm : t ≤ m := Nat.cast_le.mp (ht_le.trans hdiv_m)
  refine ⟨isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · rw [adversarialDist_apply]; split_ifs <;> linarith
  · have hsplit (i : Fin m) : adversarialDist m lam i =
        (if i.1 < t then lam else 0) + (if i.1 = t then 1 - (t : ℝ) * lam else 0) := by
      rw [adversarialDist_apply]; dsimp only [t]
      split_ifs with h1 h2 <;> [exact absurd h2 h1.ne; ring; ring; ring]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, card_filter_val_lt htm,
      nsmul_eq_mul]
    rcases htm.eq_or_lt with rfl | ht_lt_m
    · have hmlam : (t : ℝ) * lam = 1 :=
        le_antisymm ht_mul_le ((div_le_iff₀ hpos).mp hdiv_m)
      have hzero : (∑ x : Fin t, if x.1 = t then 1 - (t : ℝ) * lam else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hx ↦ absurd hx x.2.ne
      rw [hzero]; simp [hmlam]
    · have hpt (x : Fin m) : (if x.1 = t then 1 - (t : ℝ) * lam else 0) =
          if x = ⟨t, ht_lt_m⟩ then 1 - (t : ℝ) * lam else 0 := by
        by_cases hx : x = ⟨t, ht_lt_m⟩
        · subst hx; simp only [↓reduceIte]
        · have hne : x.1 ≠ t := fun h ↦ hx (Fin.ext h)
          simp only [hne, hx, ↓reduceIte]
      simp_rw [hpt]; simp
  · rw [adversarialDist_apply]; split_ifs <;> linarith

/-- Every coordinate at or beyond $\lceil 1 / \lambda \rceil$ of `adversarialDist m lam` is zero. -/
lemma adversarialDist_eq_zero_of_ceil_le {m : ℕ} {lam : ℝ} (hpos : 0 < lam)
    {i : Fin m} (hi : ⌈1 / lam⌉₊ ≤ i.1) :
    adversarialDist m lam i = 0 := by
  have hfc : ⌊1 / lam⌋₊ ≤ ⌈1 / lam⌉₊ := Nat.floor_le_ceil (1 / lam)
  have hnlt : ¬ i.1 < ⌊1 / lam⌋₊ := not_lt.mpr (hfc.trans hi)
  rw [adversarialDist_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnlt]
  split_ifs with heq
  · have htc : ⌊1 / lam⌋₊ = ⌈1 / lam⌉₊ := le_antisymm hfc (heq ▸ hi)
    have hfl : (⌊1 / lam⌋₊ : ℝ) ≤ 1 / lam := Nat.floor_le (by positivity)
    have hcl : 1 / lam ≤ (⌊1 / lam⌋₊ : ℝ) := htc ▸ Nat.le_ceil (1 / lam)
    have hval : (⌊1 / lam⌋₊ : ℝ) = 1 / lam := le_antisymm hfl hcl
    rw [hval, one_div_mul_cancel hpos.ne', sub_self]
  · rfl

private lemma expectedPartitionL1Dev_convex [Fintype S] {m : ℕ}
    {PB : (Fin m → S) → ℝ} (hPB_nn : ∀ b, 0 ≤ PB b) (Q₁ Q₂ : Fin m → ℝ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    expectedPartitionL1Dev (fun x ↦ θ * Q₁ x + (1 - θ) * Q₂ x) PB ≤
      θ * expectedPartitionL1Dev Q₁ PB + (1 - θ) * expectedPartitionL1Dev Q₂ PB := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  rw [expectedPartitionL1Dev_apply, expectedPartitionL1Dev_apply, expectedPartitionL1Dev_apply,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hl1 : partitionL1Dev (fun x ↦ θ * Q₁ x + (1 - θ) * Q₂ x) b ≤
      θ * partitionL1Dev Q₁ b + (1 - θ) * partitionL1Dev Q₂ b := by
    rw [partitionL1Dev_apply, partitionL1Dev_apply, partitionL1Dev_apply,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hp : partitionDist (fun x ↦ θ * Q₁ x + (1 - θ) * Q₂ x) b s =
        θ * partitionDist Q₁ b s + (1 - θ) * partitionDist Q₂ b s := by
      rw [partitionDist_apply, partitionDist_apply, partitionDist_apply,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : b x = s <;> simp [hx]
    rw [hp, show θ * partitionDist Q₁ b s + (1 - θ) * partitionDist Q₂ b s - unifProbDist S s =
      θ * (partitionDist Q₁ b s - unifProbDist S s) +
        (1 - θ) * (partitionDist Q₂ b s - unifProbDist S s) by ring]
    exact (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg h1θ])
  exact (mul_le_mul_of_nonneg_left hl1 (hPB_nn b)).trans_eq (by ring)

private lemma expectedPartitionL1Dev_comp_perm [Fintype S] {m : ℕ}
    {PB : (Fin m → S) → ℝ} (hsym : IsCoordPermInvariant PB)
    (Q : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    expectedPartitionL1Dev (Q ∘ σ) PB = expectedPartitionL1Dev Q PB := by
  rw [expectedPartitionL1Dev_apply, expectedPartitionL1Dev_apply,
    ← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl S))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hb : Equiv.arrowCongr σ.symm (Equiv.refl S) b = b ∘ σ := rfl
  have hl1 : partitionL1Dev (Q ∘ σ) (Equiv.arrowCongr σ.symm (Equiv.refl S) b) =
      partitionL1Dev Q b := partitionL1Dev_congr_equiv σ.symm (Equiv.refl S) Q b
  rw [hl1, hb, hsym σ b]

private lemma sum_eq_of_eq_off_pair {m : ℕ} {f g : Fin m → ℝ} {i j : Fin m} (hij : i ≠ j)
    (hpair : f i + f j = g i + g j) (hoff : ∀ x, x ≠ i → x ≠ j → f x = g x) :
    ∑ x : Fin m, f x = ∑ x : Fin m, g x := by
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem,
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) g hj_mem]
  have hrest : ∑ x ∈ (Finset.univ.erase i).erase j, f x =
      ∑ x ∈ (Finset.univ.erase i).erase j, g x :=
    Finset.sum_congr rfl fun x hx ↦
      hoff x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
  linarith

private lemma robinHood_step [Fintype S] {m : ℕ} {lam : ℝ}
    {PB : (Fin m → S) → ℝ} (hPB_nn : ∀ b, 0 ≤ PB b) (hsym : IsCoordPermInvariant PB)
    {QX : Fin m → ℝ} (hQX : IsBoundedInfDist lam QX)
    (hcard : 2 ≤ #(Finset.univ.filter fun x : Fin m ↦ 0 < QX x ∧ QX x < lam)) :
    ∃ Q' : Fin m → ℝ, IsBoundedInfDist lam Q' ∧
      #(Finset.univ.filter fun x : Fin m ↦ 0 < Q' x ∧ Q' x < lam) <
        #(Finset.univ.filter fun x : Fin m ↦ 0 < QX x ∧ QX x < lam) ∧
      expectedPartitionL1Dev QX PB ≤ expectedPartitionL1Dev Q' PB := by
  set I := Finset.univ.filter fun x : Fin m ↦ 0 < QX x ∧ QX x < lam
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #I)
  obtain ⟨i, j, hi, hj, hij, hij_le⟩ :
      ∃ i j : Fin m, i ∈ I ∧ j ∈ I ∧ i ≠ j ∧ QX i ≤ QX j :=
    if hle : QX a ≤ QX b then ⟨a, b, ha, hb, hab, hle⟩
    else ⟨b, a, hb, ha, hab.symm, le_of_not_ge hle⟩
  obtain ⟨hi0, hilam⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨hj0, hjlam⟩ := (Finset.mem_filter.mp hj).2
  set s := QX i + QX j
  set M := min lam s
  set m₀ := s - M
  let Q' : Fin m → ℝ := Function.update (Function.update QX i m₀) j M
  have hQ'j : Q' j = M := by simp only [Q', Function.update_self]
  have hQ'i : Q' i = m₀ := by
    simp only [Q', Function.update_of_ne hij, Function.update_self]
  have hQ'o (x : Fin m) (hxi : x ≠ i) (hxj : x ≠ j) : Q' x = QX x := by
    simp only [Q', Function.update_of_ne hxj, Function.update_of_ne hxi]
  have hj_lt_M : QX j < M := lt_min hjlam (by dsimp [s]; linarith)
  have hm₀_lt_i : m₀ < QX i := by dsimp [m₀, s]; linarith
  have hm₀_nn : 0 ≤ m₀ := sub_nonneg.mpr (min_le_right lam s)
  have hM_le : M ≤ lam := min_le_left lam s
  have hQ'_bnd : IsBoundedInfDist lam Q' := by
    refine ⟨isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩, fun x ↦ ?_⟩
    · by_cases hxj : x = j
      · rw [hxj, hQ'j]; linarith
      · by_cases hxi : x = i
        · rw [hxi, hQ'i]; exact hm₀_nn
        · rw [hQ'o x hxi hxj]; exact hQX.isProbDist.nonneg x
    · rw [sum_eq_of_eq_off_pair hij (by rw [hQ'i, hQ'j]; dsimp [m₀, s]; ring) hQ'o,
        hQX.isProbDist.sum_eq_one]
    · by_cases hxj : x = j
      · rw [hxj, hQ'j]; exact hM_le
      · by_cases hxi : x = i
        · rw [hxi, hQ'i]; linarith
        · rw [hQ'o x hxi hxj]; exact hQX.le x
  set I' := Finset.univ.filter fun x : Fin m ↦ 0 < Q' x ∧ Q' x < lam
  have hsub : I' ⊆ I := fun x hx ↦ by
    by_cases hxj : x = j
    · exact hxj ▸ hj
    · by_cases hxi : x = i
      · exact hxi ▸ hi
      · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
        rw [hQ'o x hxi hxj] at h1 h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1, h2⟩
  have hnot_sub : ¬ I ⊆ I' := by
    rcases le_total lam s with hls | hsl
    · intro h
      have hj' := (Finset.mem_filter.mp (h hj)).2.2
      rw [hQ'j] at hj'; dsimp [M] at hj'
      rw [min_eq_left hls] at hj'; exact lt_irrefl _ hj'
    · intro h
      have hi' := (Finset.mem_filter.mp (h hi)).2.1
      rw [hQ'i] at hi'; dsimp [m₀, M] at hi'
      rw [min_eq_right hsl, sub_self] at hi'; exact lt_irrefl _ hi'
  have hcard_lt : #I' < #I :=
    Finset.card_lt_card (lt_of_le_of_ne hsub fun heq ↦ hnot_sub (heq ▸ Finset.Subset.refl _))
  set θ := (QX j - m₀) / (M - m₀)
  have hdenom : 0 < M - m₀ := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hdenom.le
  have hθ1 : θ ≤ 1 := (div_le_one hdenom).mpr (by linarith)
  have hcomb : QX = fun x ↦ θ * Q' x + (1 - θ) * (Q' ∘ Equiv.swap i j) x := by
    ext x
    by_cases hxj : x = j
    · rw [hxj, Function.comp_apply, Equiv.swap_apply_right, hQ'j, hQ'i]
      dsimp [θ]; field_simp [hdenom.ne']; ring
    · by_cases hxi : x = i
      · rw [hxi, Function.comp_apply, Equiv.swap_apply_left, hQ'i, hQ'j]
        have hs_eq : QX i = M + m₀ - QX j := by dsimp [m₀, s]; ring
        rw [hs_eq]; dsimp [θ]; field_simp [hdenom.ne']; ring
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hxi hxj, hQ'o x hxi hxj]; ring
  have hG : expectedPartitionL1Dev QX PB ≤ expectedPartitionL1Dev Q' PB := by
    conv_lhs => rw [hcomb]
    calc
      expectedPartitionL1Dev (fun x ↦ θ * Q' x + (1 - θ) * (Q' ∘ Equiv.swap i j) x) PB
        ≤ θ * expectedPartitionL1Dev Q' PB +
            (1 - θ) * expectedPartitionL1Dev (Q' ∘ Equiv.swap i j) PB :=
          expectedPartitionL1Dev_convex hPB_nn Q' (Q' ∘ Equiv.swap i j) hθ0 hθ1
      _ = expectedPartitionL1Dev Q' PB := by
          rw [expectedPartitionL1Dev_comp_perm hsym Q' (Equiv.swap i j)]; ring
  exact ⟨Q', hQ'_bnd, hcard_lt, hG⟩

private lemma exists_perm_eq_adversarialDist {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1) {QX : Fin m → ℝ} (hQX : IsBoundedInfDist lam QX)
    (hcard : #(Finset.univ.filter fun x : Fin m ↦ 0 < QX x ∧ QX x < lam) ≤ 1) :
    ∃ σ : Equiv.Perm (Fin m), QX ∘ σ = adversarialDist m lam := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpos : 0 < lam := lt_of_lt_of_le (inv_pos.mpr hm_pos) hlo
  set L := Finset.univ.filter fun x : Fin m ↦ QX x = lam
  set I := Finset.univ.filter fun x : Fin m ↦ 0 < QX x ∧ QX x < lam
  have hdisj : Disjoint L I := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2.ne h1
  have hzero (x : Fin m) (hxL : x ∉ L) (hxI : x ∉ I) : QX x = 0 := by
    have hnn := hQX.isProbDist.nonneg x
    have hle := hQX.le x
    have hne_lam : QX x ≠ lam := fun h ↦ hxL (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
    have hlt_lam : QX x < lam := lt_of_le_of_ne hle hne_lam
    rcases hnn.eq_or_lt with heq | hgt
    · exact heq.symm
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgt, hlt_lam⟩) hxI
  have hsum_LI : ∑ x : Fin m, QX x = (#L : ℝ) * lam + ∑ x ∈ I, QX x := by
    rw [← Finset.sum_subset (Finset.subset_univ (L ∪ I)) fun x _ hx ↦ by
      rw [Finset.mem_union, not_or] at hx; exact hzero x hx.1 hx.2]
    rw [Finset.sum_union hdisj]
    have hsumL : ∑ x ∈ L, QX x = (#L : ℝ) * lam := by
      have hcongr : ∑ x ∈ L, QX x = ∑ _ ∈ L, lam :=
        Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
      rw [hcongr]; simp
    rw [hsumL]
  have hr_nn : 0 ≤ ∑ x ∈ I, QX x := Finset.sum_nonneg fun x _ ↦ hQX.isProbDist.nonneg x
  have hr_lt : ∑ x ∈ I, QX x < lam := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; exact hpos
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
      have hu_mem : u ∈ I := hu ▸ Finset.mem_singleton_self u
      rw [hu, Finset.sum_singleton]; exact (Finset.mem_filter.mp hu_mem).2.2
  have ht_eq : ⌊1 / lam⌋₊ = #L := by
    rw [Nat.floor_eq_iff (by positivity)]
    rw [hQX.isProbDist.sum_eq_one] at hsum_LI
    refine ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_lt_iff₀ hpos).mpr (by linarith)⟩
  set t := ⌊1 / lam⌋₊
  have hLm : #L ≤ m := by simpa using Finset.card_le_univ L
  have htm : t ≤ m := ht_eq ▸ hLm
  rcases htm.eq_or_lt with hteq | ht_lt_m
  · refine ⟨1, ?_⟩
    have hL_univ : L = Finset.univ :=
      Finset.eq_univ_of_card L ((ht_eq ▸ hteq).trans (Fintype.card_fin m).symm)
    ext i
    have hiL : i ∈ L := hL_univ ▸ Finset.mem_univ i
    have hilt : i.1 < ⌊1 / lam⌋₊ := hteq.symm ▸ i.2
    rw [Function.comp_apply, Equiv.Perm.coe_one, id_eq, (Finset.mem_filter.mp hiL).2,
      adversarialDist_apply, ite_eq_left_iff.mpr fun h ↦ absurd hilt h]
  · obtain ⟨u, huL, hu_zero⟩ : ∃ u : Fin m, u ∉ L ∧ ∀ x, x ∉ insert u L → QX x = 0 := by
      rcases Finset.eq_empty_or_nonempty I with hI0 | hIne
      · obtain ⟨u, -, huL⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by simpa [ht_eq.symm] using ht_lt_m : #L < #(Finset.univ : Finset (Fin m)))
        refine ⟨u, huL, fun x hx ↦ hzero x (fun h ↦ hx (Finset.mem_insert_of_mem h)) ?_⟩
        rw [hI0]; exact Finset.notMem_empty x
      · obtain ⟨u, huI⟩ := hIne
        have hI_eq : I = {u} := Finset.eq_singleton_iff_unique_mem.mpr ⟨huI, fun y hy ↦ by
          by_contra hne
          have h2 : 2 ≤ #I := Finset.one_lt_card.mpr ⟨y, hy, u, huI, hne⟩
          omega⟩
        refine ⟨u, Finset.disjoint_right.mp hdisj huI, fun x hx ↦ hzero x
          (fun h ↦ hx (Finset.mem_insert_of_mem h)) ?_⟩
        rw [hI_eq, Finset.mem_singleton]
        exact fun hxu ↦ hx (hxu ▸ Finset.mem_insert_self u L)
    set T := Finset.univ.filter fun i : Fin m ↦ i.1 < t
    let v : Fin m := ⟨t, ht_lt_m⟩
    have hvT : v ∉ T := fun h ↦ (Finset.mem_filter.mp h).2.ne rfl
    have hcard_TL : Fintype.card T = Fintype.card L := by
      rw [Fintype.card_coe, Fintype.card_coe, card_filter_val_lt htm, ht_eq]
    let e₁ : T ≃ L := Fintype.equivOfCardEq hcard_TL
    have hcard_compl : Fintype.card ((insert v T)ᶜ : Finset (Fin m)) =
        Fintype.card ((insert u L)ᶜ : Finset (Fin m)) := by
      rw [Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Finset.card_compl,
        Finset.card_insert_of_notMem hvT, Finset.card_insert_of_notMem huL,
        card_filter_val_lt htm, ht_eq]
    let e₂ : ((insert v T)ᶜ : Finset (Fin m)) ≃ ((insert u L)ᶜ : Finset (Fin m)) :=
      Fintype.equivOfCardEq hcard_compl
    have hmem_cT {i : Fin m} (hiT : i ∉ T) (hiv : i ≠ v) : i ∈ (insert v T)ᶜ :=
      Finset.mem_compl.mpr fun h ↦ (Finset.mem_insert.mp h).elim hiv hiT
    have hmem_cL {y : Fin m} (hyL : y ∉ L) (hyu : y ≠ u) : y ∈ (insert u L)ᶜ :=
      Finset.mem_compl.mpr fun h ↦ (Finset.mem_insert.mp h).elim hyu hyL
    let σ : Equiv.Perm (Fin m) :=
      { toFun := fun i ↦
          if hiT : i ∈ T then (e₁ ⟨i, hiT⟩).1
          else if hiv : i = v then u
          else (e₂ ⟨i, hmem_cT hiT hiv⟩).1
        invFun := fun y ↦
          if hyL : y ∈ L then (e₁.symm ⟨y, hyL⟩).1
          else if hyu : y = u then v
          else (e₂.symm ⟨y, hmem_cL hyL hyu⟩).1
        left_inv := fun i ↦ by
          by_cases hiT : i ∈ T
          · simp only [hiT, ↓reduceDIte, (e₁ ⟨i, hiT⟩).2]
            exact congrArg Subtype.val (e₁.symm_apply_apply ⟨i, hiT⟩)
          · by_cases hiv : i = v
            · subst hiv; simp only [hiT, ↓reduceDIte, huL]
            · have hc' := Finset.mem_compl.mp (e₂ ⟨i, hmem_cT hiT hiv⟩).2
              have hnL : (e₂ ⟨i, hmem_cT hiT hiv⟩).1 ∉ L :=
                fun h ↦ hc' (Finset.mem_insert_of_mem h)
              have hnu : (e₂ ⟨i, hmem_cT hiT hiv⟩).1 ≠ u :=
                fun h ↦ hc' (by rw [h]; exact Finset.mem_insert_self u L)
              simp only [hiT, hiv, ↓reduceDIte, hnL, hnu]
              exact congrArg Subtype.val (e₂.symm_apply_apply ⟨i, hmem_cT hiT hiv⟩)
        right_inv := fun y ↦ by
          by_cases hyL : y ∈ L
          · simp only [hyL, ↓reduceDIte, (e₁.symm ⟨y, hyL⟩).2]
            exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hyL⟩)
          · by_cases hyu : y = u
            · subst hyu; simp only [hyL, ↓reduceDIte, hvT]
            · have hc' := Finset.mem_compl.mp (e₂.symm ⟨y, hmem_cL hyL hyu⟩).2
              have hnT : (e₂.symm ⟨y, hmem_cL hyL hyu⟩).1 ∉ T :=
                fun h ↦ hc' (Finset.mem_insert_of_mem h)
              have hnv : (e₂.symm ⟨y, hmem_cL hyL hyu⟩).1 ≠ v :=
                fun h ↦ hc' (by rw [h]; exact Finset.mem_insert_self v T)
              simp only [hyL, hyu, ↓reduceDIte, hnT, hnv]
              exact congrArg Subtype.val (e₂.apply_symm_apply ⟨y, hmem_cL hyL hyu⟩) }
    refine ⟨σ, ?_⟩
    have hoff (i : Fin m) (hiv : i ≠ v) : (QX ∘ σ) i = adversarialDist m lam i := by
      by_cases hiT : i ∈ T
      · have hilt : i.1 < ⌊1 / lam⌋₊ := (Finset.mem_filter.mp hiT).2
        have hσi : σ i = (e₁ ⟨i, hiT⟩).1 := by
          change (if h : i ∈ T then _ else _) = _
          simp only [hiT, ↓reduceDIte]
        rw [Function.comp_apply, hσi, (Finset.mem_filter.mp (e₁ ⟨i, hiT⟩).2).2,
          adversarialDist_apply, ite_eq_left_iff.mpr fun h ↦ absurd hilt h]
      · have hilt : ¬ i.1 < ⌊1 / lam⌋₊ :=
          fun h ↦ hiT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hine : i.1 ≠ ⌊1 / lam⌋₊ := fun h ↦ hiv (Fin.ext h)
        have hσi : σ i = (e₂ ⟨i, hmem_cT hiT hiv⟩).1 := by
          change (if h : i ∈ T then _ else if h' : i = v then _ else _) = _
          simp only [hiT, hiv, ↓reduceDIte]
        have hnot_ins : σ i ∉ insert u L := by
          rw [hσi]; exact Finset.mem_compl.mp (e₂ ⟨i, hmem_cT hiT hiv⟩).2
        rw [Function.comp_apply, hu_zero (σ i) hnot_ins, adversarialDist_apply]
        simp only [hilt, hine, ↓reduceIte]
    have hsum1 := (hQX.isProbDist.comp_equiv σ).sum_eq_one
    have hsum2 := (isBoundedInfDist_adversarialDist hm hlo hhi).isProbDist.sum_eq_one
    rw [← Finset.add_sum_erase Finset.univ (QX ∘ σ) (Finset.mem_univ v)] at hsum1
    rw [← Finset.add_sum_erase Finset.univ (adversarialDist m lam) (Finset.mem_univ v)] at hsum2
    have herase : ∑ i ∈ Finset.univ.erase v, (QX ∘ σ) i =
        ∑ i ∈ Finset.univ.erase v, adversarialDist m lam i :=
      Finset.sum_congr rfl fun i hi ↦ hoff i (Finset.mem_erase.mp hi).1
    ext i
    by_cases hiv : i = v
    · rw [hiv]; linarith
    · exact hoff i hiv

/-- Under any nonnegative coordinate-permutation-invariant partition law $P_B$, the expected
partition $\ell^1$ deviation over $\|Q_X\|_\infty \le \lambda$ is maximized at
`adversarialDist m lam`. -/
theorem expectedPartitionL1Dev_le_adversarialDist [Fintype S] {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1)
    {PB : (Fin m → S) → ℝ} (hPB_nn : ∀ b, 0 ≤ PB b) (hsym : IsCoordPermInvariant PB)
    {QX : Fin m → ℝ} (hQX : IsBoundedInfDist lam QX) :
    expectedPartitionL1Dev QX PB ≤ expectedPartitionL1Dev (adversarialDist m lam) PB := by
  suffices ∀ n : ℕ, ∀ Q : Fin m → ℝ, IsBoundedInfDist lam Q →
      #(Finset.univ.filter fun x : Fin m ↦ 0 < Q x ∧ Q x < lam) = n →
      expectedPartitionL1Dev Q PB ≤ expectedPartitionL1Dev (adversarialDist m lam) PB from
    this _ QX hQX rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hQ hn
    by_cases h2 : 2 ≤ n
    · obtain ⟨Q', hQ', hlt, hle⟩ := robinHood_step hPB_nn hsym hQ (hn ▸ h2)
      exact hle.trans (ih _ (hn ▸ hlt) Q' hQ' rfl)
    · obtain ⟨σ, hσ⟩ := exists_perm_eq_adversarialDist hm hlo hhi hQ (by omega)
      have hQ_eq : Q = adversarialDist m lam ∘ σ.symm := by
        rw [← hσ]; ext x; simp
      rw [hQ_eq, expectedPartitionL1Dev_comp_perm hsym]

/-- Under a coordinate-permutation-invariant partition probability distribution $P_B$,
`worstCaseL1Dev lam PB` is attained at `adversarialDist m lam`. -/
theorem worstCaseL1Dev_eq_expectedPartitionL1Dev_adversarialDist
    [Fintype S] [Nonempty S] {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1)
    {PB : (Fin m → S) → ℝ} (hPB : IsProbDist PB) (hsym : IsCoordPermInvariant PB) :
    worstCaseL1Dev lam PB = expectedPartitionL1Dev (adversarialDist m lam) PB := by
  have hq := isBoundedInfDist_adversarialDist hm hlo hhi
  rw [worstCaseL1Dev_def]
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨adversarialDist m lam, hq, rfl⟩⟩ ?_
    rintro _ ⟨QX, hQX, rfl⟩
    exact expectedPartitionL1Dev_le_adversarialDist hm hlo hhi hPB.nonneg hsym hQX
  · exact le_csSup (bddAbove_image_expectedPartitionL1Dev lam hPB.nonneg)
      ⟨adversarialDist m lam, hq, rfl⟩

/-- Under a coordinate-permutation-invariant partition probability distribution $P_B$,
`worstCaseDetection lam PB` is attained at `adversarialDist m lam`. -/
theorem worstCaseDetection_eq_expectedCCDetection_adversarialDist
    [Fintype S] [Nonempty S] {m : ℕ} (hm : 1 ≤ m)
    {lam : ℝ} (hlo : (m : ℝ)⁻¹ ≤ lam) (hhi : lam ≤ 1)
    {PB : (Fin m → S) → ℝ} (hPB : IsProbDist PB) (hsym : IsCoordPermInvariant PB) :
    worstCaseDetection lam PB = expectedCCDetection (adversarialDist m lam) PB := by
  have hneX : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hlo' : (Fintype.card (Fin m) : ℝ)⁻¹ ≤ lam := by simpa using hlo
  rw [worstCaseDetection_eq_sub_worstCaseL1Dev hlo' hPB,
    worstCaseL1Dev_eq_expectedPartitionL1Dev_adversarialDist hm hlo hhi hPB hsym,
    expectedCCDetection_eq_sub_expectedPartitionL1Dev
      (isBoundedInfDist_adversarialDist hm hlo hhi).isProbDist hPB]

end AdversarialVertexReduction

end Papers.arxiv_2505_08878
