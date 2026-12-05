module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.LiminfLimsup

/-!
# Foundational Definitions for Discrete Distribution Estimation under ULDP

This module formalizes the foundational probability-simplex, privacy-mechanism, estimation-error,
and utility-optimized local differential privacy (ULDP) definitions and basic properties from
Sections I-C, II, and Appendix F of Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun Nam, and Si-Hyeon
Lee, *"Fundamental Limit of Discrete Distribution Estimation under Utility-Optimized Local
Differential Privacy"* (`arXiv:2509.24173v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_24173.probSimplex`, `Papers.arxiv_2509_24173.probSimplexInterior`,
  `Papers.arxiv_2509_24173.pointMass`, `Papers.arxiv_2509_24173.sensitiveSet`,
  `Papers.arxiv_2509_24173.nonSensitiveSet`, `Papers.arxiv_2509_24173.sensitiveMass`,
  `Papers.arxiv_2509_24173.nonSensitiveMass`, `Papers.arxiv_2509_24173.distPAlpha`:
  probability simplex $\Delta_w$ (`{P | ProbabilityTheory.IsProbDist P}`), relative interior
  $\Delta_w^\circ$, point masses $\delta^{(x; w)}$, sensitive/non-sensitive domain partition
  $\mathcal{X}_{\mathrm{S}} \sqcup \mathcal{X}_{\mathrm{N}}$, and two-block mixture distribution
  $P^{(\alpha)}$.
- `Papers.arxiv_2509_24173.IsMechanism`, `Papers.arxiv_2509_24173.mechSupport`,
  `Papers.arxiv_2509_24173.outputMarginal`, `Papers.arxiv_2509_24173.sampleProb`,
  `Papers.arxiv_2509_24173.mseAt`, `Papers.arxiv_2509_24173.worstCaseMSE`,
  `Papers.arxiv_2509_24173.asymptoticError`, `Papers.arxiv_2509_24173.IsUnbiasedEstimator1`,
  `Papers.arxiv_2509_24173.empAvgEstimator`, `Papers.arxiv_2509_24173.empiricalFreq`,
  `Papers.arxiv_2509_24173.freqMSEAt`,
  `Papers.arxiv_2509_24173.mseAt_eq_expect_freqMSEAt_add`:
  privacy mechanisms (`InformationTheory.IsDiscreteMarkovKernel`), output marginals, $n$-sample
  product laws, distribution and frequency estimation MSE, empirical average estimators, and the
  variance decomposition connecting frequency estimation MSE and distribution estimation MSE.
- `Papers.arxiv_2509_24173.IsULDPMechanismWith`, `Papers.arxiv_2509_24173.IsULDPMechanism`,
  `Papers.arxiv_2509_24173.IsLDPMechanism`, `Papers.arxiv_2509_24173.optPUTFinite`,
  `Papers.arxiv_2509_24173.optPUT`, `Papers.arxiv_2509_24173.IsAsymptoticallyOptimal`,
  `Papers.arxiv_2509_24173.optPUTFinite_ge_ldp_sensitive`,
  `Papers.arxiv_2509_24173.optPUT_ge_ldp_sensitive`:
  utility-optimized local differential privacy (ULDP), equivalence with $\epsilon$-LDP
  (`InformationTheory.IsPureDP`) when $v = w$, finite-sample and asymptotic optimal
  privacy-utility tradeoff (PUT) $M^*_n(w, v, \epsilon)$ and $M^*(w, v, \epsilon)$, and the
  sensitive-domain LDP converse lower bound.

## Source correspondence

- Section I-C & Section V-C:
  `probSimplex`, `probSimplexInterior`, `pointMass`, `sensitiveSet`, `nonSensitiveSet`,
  `sensitiveMass`, `nonSensitiveMass`, `distPAlpha`.
- Section II, Definition 1, Remark 1, and Appendix F Remark 8:
  `IsMechanism`, `mechSupport`, `outputMarginal`, `sampleProb`, `mseAt`, `worstCaseMSE`,
  `asymptoticError`, `IsUnbiasedEstimator1`, `empAvgEstimator`, `empiricalFreq`, `freqMSEAt`,
  `mseAt_eq_expect_freqMSEAt_add`, `IsULDPMechanismWith`, `IsULDPMechanism`, `IsLDPMechanism`,
  `optPUTFinite`, `optPUT`, `IsAsymptoticallyOptimal`, `optPUTFinite_ge_ldp_sensitive`,
  `optPUT_ge_ldp_sensitive`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2509_24173

/-! ### Section 1: Simplex, Interior, Point Mass, and Sensitive/Non-Sensitive Partition -/

/-- The probability simplex $\Delta_w = \{P \in \mathbb{R}^w : (\forall x, 0 \le P_x) \land
\sum_{x=1}^w P_x = 1\}$, realized canonically via `ProbabilityTheory.IsProbDist`. -/
abbrev probSimplex (w : ℕ) : Set (Fin w → ℝ) :=
  {P | ProbabilityTheory.IsProbDist P}

/-- Definitional unfolding of `probSimplex`. -/
lemma probSimplex_def (w : ℕ) :
    probSimplex w = {P | ProbabilityTheory.IsProbDist P} := by rfl

/-- Membership in `probSimplex w` means nonnegative coordinates summing to `1`. -/
lemma mem_probSimplex_iff {w : ℕ} {P : Fin w → ℝ} :
    P ∈ probSimplex w ↔ (∀ x : Fin w, 0 ≤ P x) ∧ ∑ x : Fin w, P x = 1 :=
  ProbabilityTheory.isProbDist_iff

/-- Coordinate upper bound $P_x \le 1$ for $P \in \Delta_w$. -/
lemma le_one_of_mem_probSimplex {w : ℕ} {P : Fin w → ℝ} (hP : P ∈ probSimplex w) (x : Fin w) :
    P x ≤ 1 :=
  ProbabilityTheory.IsProbDist.le_one hP x

/-- The relative interior $\Delta_w^\circ = \{P \in \Delta_w : \forall x, P_x > 0\}$ of the
probability simplex. -/
def probSimplexInterior (w : ℕ) : Set (Fin w → ℝ) :=
  {P ∈ probSimplex w | ∀ x : Fin w, 0 < P x}

/-- Definitional unfolding of `probSimplexInterior`. -/
lemma probSimplexInterior_def (w : ℕ) :
    probSimplexInterior w = {P ∈ probSimplex w | ∀ x : Fin w, 0 < P x} := by rfl

/-- Membership characterization for `probSimplexInterior`. -/
@[simp, grind =]
lemma mem_probSimplexInterior_iff {w : ℕ} {P : Fin w → ℝ} :
    P ∈ probSimplexInterior w ↔ P ∈ probSimplex w ∧ ∀ x : Fin w, 0 < P x := by rfl

/-- Every element of `probSimplexInterior w` belongs to `probSimplex w`. -/
lemma probSimplexInterior_subset_probSimplex {w : ℕ} :
    probSimplexInterior w ⊆ probSimplex w :=
  fun _ hP ↦ hP.1

/-- Point mass distribution $\delta^{(x; w)} \in \Delta_w$ concentrated at $x \in [w]$. -/
def pointMass (w : ℕ) (x : Fin w) : Fin w → ℝ :=
  fun x' ↦ if x = x' then 1 else 0

/-- Definitional unfolding of `pointMass`. -/
lemma pointMass_def (w : ℕ) (x : Fin w) :
    pointMass w x = fun x' ↦ if x = x' then 1 else 0 := by rfl

/-- Evaluation of `pointMass w x` at `x'`. -/
@[simp, grind =]
lemma pointMass_apply (w : ℕ) (x x' : Fin w) :
    pointMass w x x' = if x = x' then 1 else 0 := by rfl

/-- Evaluation of `pointMass w x` at `x` itself is `1`. -/
@[grind =]
lemma pointMass_self (w : ℕ) (x : Fin w) : pointMass w x x = 1 := by
  simp [pointMass]

/-- Evaluation of `pointMass w x` at `x' ≠ x` is `0`. -/
lemma pointMass_of_ne (w : ℕ) {x x' : Fin w} (h : x ≠ x') : pointMass w x x' = 0 := by
  simp [pointMass, h]

/-- Every point mass $\delta^{(x; w)}$ belongs to the probability simplex $\Delta_w$. -/
theorem pointMass_mem_stdSimplex {w : ℕ} (x : Fin w) :
    pointMass w x ∈ probSimplex w := by
  rw [mem_probSimplex_iff]
  refine ⟨fun x' ↦ by simp only [pointMass_apply]; split_ifs <;> norm_num, ?_⟩
  simp [pointMass]

/-- The set of sensitive elements $\mathcal{X}_{\mathrm{S}} = \{x \in \mathrm{Fin}\,w \mid
x.1 < v\}$. -/
def sensitiveSet (w v : ℕ) : Finset (Fin w) :=
  Finset.univ.filter (fun x : Fin w ↦ x.1 < v)

/-- Definitional unfolding of `sensitiveSet`. -/
lemma sensitiveSet_def (w v : ℕ) :
    sensitiveSet w v = Finset.univ.filter (fun x : Fin w ↦ x.1 < v) := by rfl

/-- Membership in `sensitiveSet w v` is equivalent to `x.1 < v`. -/
@[simp, grind =]
lemma mem_sensitiveSet_iff {w v : ℕ} {x : Fin w} :
    x ∈ sensitiveSet w v ↔ x.1 < v := by
  simp [sensitiveSet]

/-- The set of non-sensitive elements $\mathcal{X}_{\mathrm{N}} = \{x \in \mathrm{Fin}\,w \mid
v \le x.1\}$. -/
def nonSensitiveSet (w v : ℕ) : Finset (Fin w) :=
  Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1)

/-- Definitional unfolding of `nonSensitiveSet`. -/
lemma nonSensitiveSet_def (w v : ℕ) :
    nonSensitiveSet w v = Finset.univ.filter (fun x : Fin w ↦ v ≤ x.1) := by rfl

/-- Membership in `nonSensitiveSet w v` is equivalent to `v ≤ x.1`. -/
@[simp, grind =]
lemma mem_nonSensitiveSet_iff {w v : ℕ} {x : Fin w} :
    x ∈ nonSensitiveSet w v ↔ v ≤ x.1 := by
  simp [nonSensitiveSet]

/-- `sensitiveSet w v` and `nonSensitiveSet w v` are disjoint. -/
lemma disjoint_sensitiveSet_nonSensitiveSet (w v : ℕ) :
    Disjoint (sensitiveSet w v) (nonSensitiveSet w v) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_sensitiveSet_iff] at hx1
  rw [mem_nonSensitiveSet_iff] at hx2
  omega

/-- `sensitiveSet w v` and `nonSensitiveSet w v` partition `Finset.univ`. -/
@[simp, grind =]
lemma sensitiveSet_union_nonSensitiveSet (w v : ℕ) :
    sensitiveSet w v ∪ nonSensitiveSet w v = Finset.univ := by
  ext x
  simp only [Finset.mem_union, mem_sensitiveSet_iff, mem_nonSensitiveSet_iff, Finset.mem_univ,
    iff_true]
  omega

/-- When $v \le w$, `#(sensitiveSet w v) = v`. -/
@[simp, grind =]
lemma card_sensitiveSet {w v : ℕ} (hvw : v ≤ w) :
    #(sensitiveSet w v) = v := by
  have heq : sensitiveSet w v = Finset.map (Fin.castLEEmb hvw) Finset.univ := by
    ext x
    simp only [mem_sensitiveSet_iff, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact y.2
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- When $v \le w$, `#(nonSensitiveSet w v) = w - v`. -/
@[simp, grind =]
lemma card_nonSensitiveSet {w v : ℕ} (hvw : v ≤ w) :
    #(nonSensitiveSet w v) = w - v := by
  have hunion := Finset.card_union_of_disjoint (disjoint_sensitiveSet_nonSensitiveSet w v)
  rw [sensitiveSet_union_nonSensitiveSet, Finset.card_univ, Fintype.card_fin,
    card_sensitiveSet hvw] at hunion
  omega

/-- Total probability mass $P(\mathcal{X}_{\mathrm{S}}) = \sum_{x \in \mathcal{X}_{\mathrm{S}}}
P_x$ on the sensitive domain. -/
def sensitiveMass (w v : ℕ) (P : Fin w → ℝ) : ℝ :=
  ∑ x ∈ sensitiveSet w v, P x

/-- Definitional unfolding of `sensitiveMass`. -/
lemma sensitiveMass_def (w v : ℕ) (P : Fin w → ℝ) :
    sensitiveMass w v P = ∑ x ∈ sensitiveSet w v, P x := by rfl

/-- Total probability mass $P(\mathcal{X}_{\mathrm{N}}) = \sum_{x \in \mathcal{X}_{\mathrm{N}}}
P_x$ on the non-sensitive domain. -/
def nonSensitiveMass (w v : ℕ) (P : Fin w → ℝ) : ℝ :=
  ∑ x ∈ nonSensitiveSet w v, P x

/-- Definitional unfolding of `nonSensitiveMass`. -/
lemma nonSensitiveMass_def (w v : ℕ) (P : Fin w → ℝ) :
    nonSensitiveMass w v P = ∑ x ∈ nonSensitiveSet w v, P x := by rfl

/-- For any vector $P : \mathrm{Fin}\,w \to \mathbb{R}$, the sensitive and non-sensitive masses sum
to the total sum $\sum_x P_x$. -/
theorem sensitiveMass_add_nonSensitiveMass (w v : ℕ) (P : Fin w → ℝ) :
    sensitiveMass w v P + nonSensitiveMass w v P = ∑ x : Fin w, P x := by
  rw [sensitiveMass_def, nonSensitiveMass_def, ← Finset.sum_union
    (disjoint_sensitiveSet_nonSensitiveSet w v), sensitiveSet_union_nonSensitiveSet]

/-- For $P \in \Delta_w$, $P(\mathcal{X}_{\mathrm{S}}) + P(\mathcal{X}_{\mathrm{N}}) = 1$. -/
theorem sensitiveMass_add_nonSensitiveMass_eq_one {w v : ℕ} {P : Fin w → ℝ}
    (hP : P ∈ probSimplex w) :
    sensitiveMass w v P + nonSensitiveMass w v P = 1 := by
  rw [sensitiveMass_add_nonSensitiveMass, hP.sum_eq_one]

/-- For $P \in \Delta_w$, $0 \le P(\mathcal{X}_{\mathrm{S}})$. -/
lemma sensitiveMass_nonneg {w v : ℕ} {P : Fin w → ℝ} (hP : P ∈ probSimplex w) :
    0 ≤ sensitiveMass w v P :=
  Finset.sum_nonneg (fun x _ ↦ hP.nonneg x)

/-- For $P \in \Delta_w$, $0 \le P(\mathcal{X}_{\mathrm{N}})$. -/
lemma nonSensitiveMass_nonneg {w v : ℕ} {P : Fin w → ℝ} (hP : P ∈ probSimplex w) :
    0 ≤ nonSensitiveMass w v P :=
  Finset.sum_nonneg (fun x _ ↦ hP.nonneg x)

/-- For $P \in \Delta_w$, $P(\mathcal{X}_{\mathrm{S}}) \le 1$. -/
lemma sensitiveMass_le_one {w v : ℕ} {P : Fin w → ℝ} (hP : P ∈ probSimplex w) :
    sensitiveMass w v P ≤ 1 := by
  have hsum := sensitiveMass_add_nonSensitiveMass_eq_one (v := v) hP
  have hnonneg := nonSensitiveMass_nonneg (v := v) hP
  linarith

/-- The two-block uniform mixture distribution $P^{(\alpha)} \in \Delta_w$ assigning weight
$\alpha / v$ to each sensitive element and $(1 - \alpha) / (w - v)$ to each non-sensitive
element. -/
noncomputable def distPAlpha (w v : ℕ) (α : ℝ) (x : Fin w) : ℝ :=
  if x.1 < v then α / (v : ℝ) else (1 - α) / ((w : ℝ) - (v : ℝ))

/-- Definitional unfolding of `distPAlpha`. -/
theorem distPAlpha_def (w v : ℕ) (α : ℝ) (x : Fin w) :
    distPAlpha w v α x =
      if x.1 < v then α / (v : ℝ) else (1 - α) / ((w : ℝ) - (v : ℝ)) := by rfl

/-- Evaluation of `distPAlpha` at `x`. -/
@[simp, grind =]
lemma distPAlpha_apply (w v : ℕ) (α : ℝ) (x : Fin w) :
    distPAlpha w v α x = if x.1 < v then α / (v : ℝ) else (1 - α) / ((w : ℝ) - (v : ℝ)) := by rfl

/-- Value of $P^{(\alpha)}_x$ on the sensitive domain $x.1 < v$. -/
lemma distPAlpha_of_lt {w v : ℕ} (α : ℝ) {x : Fin w} (hx : x.1 < v) :
    distPAlpha w v α x = α / (v : ℝ) := by
  simp [distPAlpha, hx]

/-- Value of $P^{(\alpha)}_x$ on the non-sensitive domain $v \le x.1$. -/
lemma distPAlpha_of_le {w v : ℕ} (α : ℝ) {x : Fin w} (hx : v ≤ x.1) :
    distPAlpha w v α x = (1 - α) / ((w : ℝ) - (v : ℝ)) := by
  have hnot : ¬ x.1 < v := by omega
  simp [distPAlpha, hnot]

/-- The sensitive mass of $P^{(\alpha)}$ is $\alpha$ whenever $1 \le v \le w$. -/
@[simp, grind =]
theorem sensitiveMass_distPAlpha {w v : ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (α : ℝ) :
    sensitiveMass w v (distPAlpha w v α) = α := by
  rw [sensitiveMass_def]
  have hcongr : ∑ x ∈ sensitiveSet w v, distPAlpha w v α x =
      ∑ _x ∈ sensitiveSet w v, (α / (v : ℝ)) := by
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    rw [mem_sensitiveSet_iff] at hx
    exact distPAlpha_of_lt α hx
  rw [hcongr, Finset.sum_const, card_sensitiveSet hvw, nsmul_eq_mul]
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_cancel₀ α hv0

/-- The non-sensitive mass of $P^{(\alpha)}$ is $1 - \alpha$ whenever $v < w$. -/
@[simp, grind =]
theorem nonSensitiveMass_distPAlpha {w v : ℕ} (hvw : v < w) (α : ℝ) :
    nonSensitiveMass w v (distPAlpha w v α) = 1 - α := by
  rw [nonSensitiveMass_def]
  have hcongr : ∑ x ∈ nonSensitiveSet w v, distPAlpha w v α x =
      ∑ _x ∈ nonSensitiveSet w v, ((1 - α) / ((w : ℝ) - (v : ℝ))) := by
    refine Finset.sum_congr rfl (fun x hx ↦ ?_)
    rw [mem_nonSensitiveSet_iff] at hx
    exact distPAlpha_of_le α hx
  rw [hcongr, Finset.sum_const, card_nonSensitiveSet (le_of_lt hvw), nsmul_eq_mul,
    Nat.cast_sub (le_of_lt hvw)]
  have hsub : (w : ℝ) - (v : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.cast_lt.mpr hvw))
  exact mul_div_cancel₀ (1 - α) hsub

/-- For $1 \le v < w$ and $\alpha \in [0, 1]$, $P^{(\alpha)} \in \Delta_w$. -/
theorem distPAlpha_mem_stdSimplex {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    distPAlpha w v α ∈ probSimplex w := by
  rw [mem_probSimplex_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · simp only [distPAlpha_apply]
    split_ifs
    · exact div_nonneg hα0 (Nat.cast_nonneg v)
    · have hsub : 0 ≤ (w : ℝ) - (v : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt hvw))
      exact div_nonneg (by linarith) hsub
  · rw [← sensitiveMass_add_nonSensitiveMass w v, sensitiveMass_distPAlpha hv (le_of_lt hvw),
      nonSensitiveMass_distPAlpha hvw, add_sub_cancel]

/-- For $1 \le v < w$ and $\alpha \in (0, 1)$, $P^{(\alpha)} \in \Delta_w^\circ$. -/
theorem distPAlpha_mem_probSimplexInterior {w v : ℕ} (hv : 1 ≤ v) (hvw : v < w) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    distPAlpha w v α ∈ probSimplexInterior w := by
  refine ⟨distPAlpha_mem_stdSimplex hv hvw (le_of_lt hα0) (le_of_lt hα1), fun x ↦ ?_⟩
  simp only [distPAlpha_apply]
  split_ifs
  · exact div_pos hα0 (Nat.cast_pos.mpr (by omega))
  · have hsub : 0 < (w : ℝ) - (v : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hvw)
    exact div_pos (by linarith) hsub

/-! ### Section 2: Privacy Mechanisms, Marginals, Estimators, MSE, and Remark 8 -/

/-- A row-stochastic matrix $Q : \mathrm{Fin}\,w \to Y \to \mathbb{R}$ is a privacy mechanism if
all entries are nonnegative and each row sums to $1$, realized canonically as
`InformationTheory.IsDiscreteMarkovKernel Q`. -/
abbrev IsMechanism {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ) : Prop :=
  InformationTheory.IsDiscreteMarkovKernel Q

/-- Definitional unfolding of `IsMechanism`. -/
lemma isMechanism_def {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ) :
    IsMechanism Q = InformationTheory.IsDiscreteMarkovKernel Q := by rfl

/-- Characterization of `IsMechanism` by nonnegativity and row normalization. -/
lemma isMechanism_iff {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ} :
    IsMechanism Q ↔ (∀ x y, 0 ≤ Q x y) ∧ ∀ x, ∑ y : Y, Q x y = 1 :=
  InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one

/-- Support $\mathrm{supp}(Q) = \{y \in Y \mid \exists x, 0 < Q(y \mid x)\}$ of a mechanism $Q$. -/
def mechSupport {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) : Set Y :=
  {y : Y | ∃ x : Fin w, 0 < Q x y}

/-- Definitional unfolding of `mechSupport`. -/
lemma mechSupport_def {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) :
    mechSupport Q = {y : Y | ∃ x : Fin w, 0 < Q x y} := by rfl

/-- Membership in `mechSupport Q`. -/
@[simp, grind =]
lemma mem_mechSupport_iff {w : ℕ} {Y : Type*} {Q : Fin w → Y → ℝ} {y : Y} :
    y ∈ mechSupport Q ↔ ∃ x : Fin w, 0 < Q x y := by rfl

/-- If $y \notin \mathrm{supp}(Q)$ and $Q$ has nonnegative entries, then $Q(y \mid x) = 0$ for all
$x$. -/
lemma eq_zero_of_notMem_mechSupport {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {y : Y} (hy : y ∉ mechSupport Q) (x : Fin w) :
    Q x y = 0 := by
  rw [mem_mechSupport_iff] at hy
  push Not at hy
  exact le_antisymm (hy x) (hQ.nonneg x y)

/-- Output marginal distribution $Q_P(y) = \sum_{x : \mathrm{Fin}\,w} P_x Q(y \mid x)$. -/
def outputMarginal {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P : Fin w → ℝ) (y : Y) : ℝ :=
  ∑ x : Fin w, P x * Q x y

/-- Definitional unfolding of `outputMarginal`. -/
lemma outputMarginal_def {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P : Fin w → ℝ) (y : Y) :
    outputMarginal Q P y = ∑ x : Fin w, P x * Q x y := by rfl

/-- Evaluation of `outputMarginal`. -/
@[simp, grind =]
lemma outputMarginal_apply {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P : Fin w → ℝ) (y : Y) :
    outputMarginal Q P y = ∑ x : Fin w, P x * Q x y := by rfl

/-- At a point mass $\delta^{(x; w)}$, the output marginal equals the $x$-th row of $Q$. -/
@[grind =]
lemma outputMarginal_pointMass {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (x : Fin w) (y : Y) :
    outputMarginal Q (pointMass w x) y = Q x y := by
  simp [outputMarginal, pointMass]

/-- The output marginal $Q_P(y)$ is nonnegative for any mechanism $Q$ and $P \in \Delta_w$. -/
lemma outputMarginal_nonneg {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplex w) (y : Y) :
    0 ≤ outputMarginal Q P y :=
  Finset.sum_nonneg (fun x _ ↦ mul_nonneg (hP.nonneg x) (hQ.nonneg x y))

/-- The output marginal $Q_P$ sums to $1$ over $Y$ when $Q$ is a mechanism and $P \in \Delta_w$. -/
lemma sum_outputMarginal_eq_one {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplex w) :
    ∑ y : Y, outputMarginal Q P y = 1 := by
  calc
    ∑ y : Y, outputMarginal Q P y
      = ∑ y : Y, ∑ x : Fin w, P x * Q x y := by rfl
    _ = ∑ x : Fin w, ∑ y : Y, P x * Q x y := Finset.sum_comm
    _ = ∑ x : Fin w, P x * ∑ y : Y, Q x y := by
          refine Finset.sum_congr rfl (fun x _ ↦ (Finset.mul_sum _ _ _).symm)
    _ = ∑ x : Fin w, P x := by simp [hQ.sum_eq_one]
    _ = 1 := hP.sum_eq_one

/-- When $Q$ is a mechanism and $P \in \Delta_w$, the output marginal $Q_P$ is a valid probability
distribution on $Y$. -/
theorem outputMarginal_isProbDist {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplex w) :
    ProbabilityTheory.IsProbDist (outputMarginal Q P) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨outputMarginal_nonneg hQ hP, sum_outputMarginal_eq_one hQ hP⟩

/-- For $P \in \Delta_w^\circ$ and $y \in \mathrm{supp}(Q)$, $Q_P(y) > 0$. -/
lemma outputMarginal_pos_of_mem_mechSupport {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w) {y : Y}
    (hy : y ∈ mechSupport Q) :
    0 < outputMarginal Q P y := by
  rcases hy with ⟨x₀, hx₀⟩
  exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hP.1.nonneg x) (hQ.nonneg x y))
    ⟨x₀, Finset.mem_univ x₀, mul_pos (hP.2 x₀) hx₀⟩

/-- For $y \notin \mathrm{supp}(Q)$, $Q_P(y) = 0$. -/
lemma outputMarginal_eq_zero_of_notMem_mechSupport {w : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) (P : Fin w → ℝ) {y : Y}
    (hy : y ∉ mechSupport Q) :
    outputMarginal Q P y = 0 := by
  refine Finset.sum_eq_zero (fun x _ ↦ ?_)
  rw [eq_zero_of_notMem_mechSupport hQ hy x, mul_zero]

/-- Product probability $Q_P^n(y^n) = \prod_{i=1}^n Q_P(y_i)$ of an $n$-sample output
$y^n \in Y^n$ under input distribution $P$. -/
def sampleProb {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P : Fin w → ℝ) (n : ℕ)
    (yn : Fin n → Y) : ℝ :=
  ∏ i : Fin n, outputMarginal Q P (yn i)

/-- Definitional unfolding of `sampleProb`. -/
lemma sampleProb_def {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P : Fin w → ℝ) (n : ℕ)
    (yn : Fin n → Y) :
    sampleProb Q P n yn = ∏ i : Fin n, outputMarginal Q P (yn i) := by rfl

/-- Evaluation of `sampleProb`. -/
@[simp, grind =]
lemma sampleProb_apply {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (P : Fin w → ℝ) (n : ℕ)
    (yn : Fin n → Y) :
    sampleProb Q P n yn = ∏ i : Fin n, outputMarginal Q P (yn i) := by rfl

/-- $Q_P^n(y^n) \ge 0$ when $Q$ is a mechanism and $P \in \Delta_w$. -/
lemma sampleProb_nonneg {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplex w) (n : ℕ) (yn : Fin n → Y) :
    0 ≤ sampleProb Q P n yn :=
  Finset.prod_nonneg (fun i _ ↦ outputMarginal_nonneg hQ hP (yn i))

/-- $\sum_{y^n \in Y^n} Q_P^n(y^n) = 1$ when $Q$ is a mechanism and $P \in \Delta_w$. -/
lemma sum_sampleProb_eq_one {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplex w) (n : ℕ) :
    ∑ yn : Fin n → Y, sampleProb Q P n yn = 1 := by
  change ∑ yn : Fin n → Y, ∏ i : Fin n, outputMarginal Q P (yn i) = 1
  rw [← Fintype.prod_sum (fun (_ : Fin n) (y : Y) ↦ outputMarginal Q P y)]
  simp_rw [sum_outputMarginal_eq_one hQ hP, Finset.prod_const_one]

/-- $Q_P^n(y^n) \le 1$ when $Q$ is a mechanism and $P \in \Delta_w$. -/
lemma sampleProb_le_one {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplex w) (n : ℕ) (yn : Fin n → Y) :
    sampleProb Q P n yn ≤ 1 := by
  rw [← sum_sampleProb_eq_one hQ hP n]
  exact Finset.single_le_sum (fun yn' _ ↦ sampleProb_nonneg hQ hP n yn') (Finset.mem_univ yn)

/-- Pointwise mean squared error
$R_n(Q, \hat{P}_n; P) = \mathbb{E}_{Y^n \sim Q_P^n}[\|\hat{P}_n(Y^n) - P\|_2^2]$ at input
distribution $P$. -/
def mseAt {w n : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (Phat_n : (Fin n → Y) → Fin w → ℝ) (P : Fin w → ℝ) : ℝ :=
  ∑ yn : Fin n → Y, sampleProb Q P n yn * ∑ x : Fin w, (Phat_n yn x - P x) ^ 2

/-- Definitional unfolding of `mseAt`. -/
lemma mseAt_def {w n : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (Phat_n : (Fin n → Y) → Fin w → ℝ) (P : Fin w → ℝ) :
    mseAt Q Phat_n P =
      ∑ yn : Fin n → Y, sampleProb Q P n yn * ∑ x : Fin w, (Phat_n yn x - P x) ^ 2 := by rfl

/-- Pointwise MSE is nonnegative when $Q$ is a mechanism and $P \in \Delta_w$. -/
lemma mseAt_nonneg {w n : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) (Phat_n : (Fin n → Y) → Fin w → ℝ) {P : Fin w → ℝ}
    (hP : P ∈ probSimplex w) :
    0 ≤ mseAt Q Phat_n P :=
  Finset.sum_nonneg (fun yn _ ↦ mul_nonneg (sampleProb_nonneg hQ hP n yn)
    (Finset.sum_nonneg (fun x _ ↦ sq_nonneg (Phat_n yn x - P x))))

/-- The image of `probSimplex w` under `mseAt Q Phat_n` is bounded above whenever $Q$ is a
mechanism. -/
lemma bddAbove_mseAt_image {w n : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) (Phat_n : (Fin n → Y) → Fin w → ℝ) :
    BddAbove ((fun P ↦ mseAt Q Phat_n P) '' probSimplex w) := by
  refine ⟨∑ yn : Fin n → Y, ∑ x : Fin w, (|Phat_n yn x| + 1) ^ 2, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  refine Finset.sum_le_sum (fun yn _ ↦ ?_)
  calc
    sampleProb Q P n yn * ∑ x : Fin w, (Phat_n yn x - P x) ^ 2
      ≤ 1 * ∑ x : Fin w, (Phat_n yn x - P x) ^ 2 :=
        mul_le_mul_of_nonneg_right (sampleProb_le_one hQ hP n yn)
          (Finset.sum_nonneg (fun x _ ↦ sq_nonneg _))
    _ = ∑ x : Fin w, (Phat_n yn x - P x) ^ 2 := one_mul _
    _ ≤ ∑ x : Fin w, (|Phat_n yn x| + 1) ^ 2 := by
        refine Finset.sum_le_sum (fun x _ ↦ ?_)
        rw [← sq_abs (Phat_n yn x - P x)]
        have habs : |Phat_n yn x - P x| ≤ |Phat_n yn x| + 1 := by
          calc
            |Phat_n yn x - P x| ≤ |Phat_n yn x| + |P x| := abs_sub _ _
            _ ≤ |Phat_n yn x| + 1 := by
                rw [abs_of_nonneg (hP.nonneg x)]
                linarith [le_one_of_mem_probSimplex hP x]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Worst-case mean squared error
$R_n(Q, \hat{P}_n) = \sup_{P \in \Delta_w} R_n(Q, \hat{P}_n; P)$. -/
noncomputable def worstCaseMSE {w n : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (Phat_n : (Fin n → Y) → Fin w → ℝ) : ℝ :=
  sSup ((fun P ↦ mseAt Q Phat_n P) '' probSimplex w)

/-- Definitional unfolding of `worstCaseMSE`. -/
lemma worstCaseMSE_def {w n : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (Phat_n : (Fin n → Y) → Fin w → ℝ) :
    worstCaseMSE Q Phat_n = sSup ((fun P ↦ mseAt Q Phat_n P) '' probSimplex w) := by rfl

/-- For any mechanism $Q$ and $P \in \Delta_w$, $R_n(Q, \hat{P}_n; P) \le R_n(Q, \hat{P}_n)$. -/
theorem le_worstCaseMSE {w n : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) (Phat_n : (Fin n → Y) → Fin w → ℝ) {P : Fin w → ℝ}
    (hP : P ∈ probSimplex w) :
    mseAt Q Phat_n P ≤ worstCaseMSE Q Phat_n :=
  le_csSup (bddAbove_mseAt_image hQ Phat_n) ⟨P, hP, rfl⟩

/-- Asymptotic estimation error $R(Q, \hat{P}) = \limsup_{n \to \infty} n \cdot R_n(Q, \hat{P}_n)$
valued in $\mathbb{R}_{\ge 0}\infty$. -/
noncomputable def asymptoticError {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (Phat : (n : ℕ) → (Fin n → Y) → Fin w → ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * worstCaseMSE Q (Phat n))) Filter.atTop

/-- Definitional unfolding of `asymptoticError`. -/
lemma asymptoticError_def {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (Phat : (n : ℕ) → (Fin n → Y) → Fin w → ℝ) :
    asymptoticError Q Phat =
      Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * worstCaseMSE Q (Phat n)))
        Filter.atTop := by rfl

/-- A $1$-sample estimator $\hat{P}_1 : Y \to \mathrm{Fin}\,w \to \mathbb{R}$ is unbiased for
mechanism $Q$ if $\mathbb{E}_{Y \sim Q_P}[\hat{P}_1(Y)_x] = P_x$ for all $P \in \Delta_w$ and
$x \in [w]$. -/
def IsUnbiasedEstimator1 {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (Phat1 : Y → Fin w → ℝ) : Prop :=
  ∀ P ∈ probSimplex w, ∀ x : Fin w, ∑ y : Y, outputMarginal Q P y * Phat1 y x = P x

/-- Definitional unfolding of `IsUnbiasedEstimator1`. -/
lemma isUnbiasedEstimator1_def {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (Phat1 : Y → Fin w → ℝ) :
    IsUnbiasedEstimator1 Q Phat1 =
      (∀ P ∈ probSimplex w, ∀ x : Fin w, ∑ y : Y, outputMarginal Q P y * Phat1 y x = P x) := by rfl

/-- Characterization of `IsUnbiasedEstimator1`. -/
@[simp, grind =]
lemma isUnbiasedEstimator1_iff {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    {Phat1 : Y → Fin w → ℝ} :
    IsUnbiasedEstimator1 Q Phat1 ↔
      ∀ P ∈ probSimplex w, ∀ x : Fin w, ∑ y : Y, outputMarginal Q P y * Phat1 y x = P x := by rfl

/-- For an unbiased $1$-sample estimator $\hat{P}_1$, $\sum_y Q(y \mid x') \hat{P}_1(y)_x =
\delta^{(x'; w)}_x$. -/
lemma IsUnbiasedEstimator1.sum_mul_eq_pointMass {w : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} {Phat1 : Y → Fin w → ℝ} (hunb : IsUnbiasedEstimator1 Q Phat1)
    (x' x : Fin w) :
    ∑ y : Y, Q x' y * Phat1 y x = pointMass w x' x := by
  simpa only [outputMarginal_pointMass] using hunb (pointMass w x') (pointMass_mem_stdSimplex x') x

/-- Empirical average $n$-sample estimator $\hat{P}_n(y^n)_x = \frac{1}{n} \sum_{j=1}^n
\hat{P}_1(y_j)_x$ formed from a $1$-sample estimator $\hat{P}_1$. -/
noncomputable def empAvgEstimator {w : ℕ} {Y : Type*} (Phat1 : Y → Fin w → ℝ)
    (n : ℕ) (yn : Fin n → Y) (x : Fin w) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, Phat1 (yn j) x

/-- Definitional unfolding of `empAvgEstimator`. -/
lemma empAvgEstimator_def {w : ℕ} {Y : Type*} (Phat1 : Y → Fin w → ℝ)
    (n : ℕ) (yn : Fin n → Y) (x : Fin w) :
    empAvgEstimator Phat1 n yn x = (n : ℝ)⁻¹ * ∑ j : Fin n, Phat1 (yn j) x := by rfl

/-- Evaluation of `empAvgEstimator`. -/
@[simp, grind =]
lemma empAvgEstimator_apply {w : ℕ} {Y : Type*} (Phat1 : Y → Fin w → ℝ)
    (n : ℕ) (yn : Fin n → Y) (x : Fin w) :
    empAvgEstimator Phat1 n yn x = (n : ℝ)⁻¹ * ∑ j : Fin n, Phat1 (yn j) x := by rfl

/-- At $n = 1$, `empAvgEstimator Phat1 1` coincides with $\hat{P}_1(y_0)$. -/
@[grind =]
lemma empAvgEstimator_one {w : ℕ} {Y : Type*} (Phat1 : Y → Fin w → ℝ)
    (yn : Fin 1 → Y) (x : Fin w) :
    empAvgEstimator Phat1 1 yn x = Phat1 (yn 0) x := by
  simp [empAvgEstimator]

/-- The $1$-sample MSE of `empAvgEstimator Phat1 1` equals
$\sum_{y \in Y} Q_P(y) \sum_{x \in [w]} (\hat{P}_1(y)_x - P_x)^2$. -/
lemma mseAt_empAvgEstimator_one {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (Phat1 : Y → Fin w → ℝ) (P : Fin w → ℝ) :
    mseAt Q (empAvgEstimator Phat1 1) P =
      ∑ y : Y, outputMarginal Q P y * ∑ x : Fin w, (Phat1 y x - P x) ^ 2 := by
  rw [mseAt_def]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Y) _ _ (fun yn ↦ ?_)
  simp [sampleProb]

private lemma sum_prod_mul_coord {n : ℕ} {Z : Type*} [Fintype Z] (p : Fin n → Z → ℝ)
    (hp : ∀ i : Fin n, ∑ z : Z, p i z = 1) (f : Z → ℝ) (j : Fin n) :
    ∑ zn : Fin n → Z, (∏ i : Fin n, p i (zn i)) * f (zn j) = ∑ z : Z, p j z * f z := by
  have hterm : ∀ zn : Fin n → Z,
      (∏ i : Fin n, p i (zn i)) * f (zn j) =
        ∏ i : Fin n, (p i (zn i) * if i = j then f (zn i) else 1) := by
    intro zn
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (z : Z) ↦ p i z * if i = j then f z else 1)]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij, hp i]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma sum_prod_mul_coord_ne_eq_zero {n : ℕ} {Z : Type*} [Fintype Z] (p f : Z → ℝ)
    (hf : ∑ z : Z, p z * f z = 0) {j k : Fin n} (hjk : j ≠ k) :
    ∑ zn : Fin n → Z, (∏ i : Fin n, p (zn i)) * (f (zn j) * f (zn k)) = 0 := by
  have hterm : ∀ zn : Fin n → Z,
      (∏ i : Fin n, p (zn i)) * (f (zn j) * f (zn k)) =
        ∏ i : Fin n,
          (p (zn i) * (if i = j then f (zn i) else 1) * (if i = k then f (zn i) else 1)) := by
    intro zn
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp [mul_assoc]
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun (i : Fin n) (z : Z) ↦ p z * (if i = j then f z else 1) * (if i = k then f z else 1))]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp [hjk, hf]

private lemma sum_prod_mul_avg_sq {n : ℕ} {Z : Type*} [Fintype Z] (p f : Z → ℝ)
    (hp : ∑ z : Z, p z = 1) (hf : ∑ z : Z, p z * f z = 0) (hn : 1 ≤ n) :
    ∑ zn : Fin n → Z, (∏ i : Fin n, p (zn i)) * ((n : ℝ)⁻¹ * ∑ j : Fin n, f (zn j)) ^ 2 =
      (∑ z : Z, p z * (f z) ^ 2) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ zn : Fin n → Z,
      (∏ i : Fin n, p (zn i)) * ((n : ℝ)⁻¹ * ∑ j : Fin n, f (zn j)) ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 *
          ∑ j : Fin n, ∑ k : Fin n, (∏ i : Fin n, p (zn i)) * (f (zn j) * f (zn k)) := by
    intro zn
    calc
      (∏ i : Fin n, p (zn i)) * ((n : ℝ)⁻¹ * ∑ j : Fin n, f (zn j)) ^ 2
        = ((n : ℝ)⁻¹) ^ 2 * ((∏ i : Fin n, p (zn i)) *
            ((∑ j : Fin n, f (zn j)) * (∑ k : Fin n, f (zn k)))) := by ring
      _ = ((n : ℝ)⁻¹) ^ 2 *
            ∑ j : Fin n, ∑ k : Fin n, (∏ i : Fin n, p (zn i)) * (f (zn j) * f (zn k)) := by
            congr 1
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ ↦ ?_)
            simp_rw [← mul_assoc]
            exact Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner :
      ∑ x : Fin n, ∑ zn : Fin n → Z, ∑ y : Fin n,
          (∏ i : Fin n, p (zn i)) * (f (zn x) * f (zn y)) =
        ∑ j : Fin n, ∑ z : Z, p z * (f z) ^ 2 := by
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · simp_rw [← sq]
      exact sum_prod_mul_coord (fun _ ↦ p) (fun _ ↦ hp) (fun z ↦ (f z) ^ 2) j
    · intro k _ hkj
      exact sum_prod_mul_coord_ne_eq_zero p f hf hkj.symm
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- For an unbiased $1$-sample estimator $\hat{P}_1$ and $n \ge 1$, the $n$-sample empirical
average estimator $\hat{P}_n$ satisfies $R_n(Q, \hat{P}_n; P) = \frac{1}{n} R_1(Q, \hat{P}_1; P)$
for every $P \in \Delta_w$. -/
theorem mseAt_empAvgEstimator_eq_div {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) {Phat1 : Y → Fin w → ℝ} (hunb : IsUnbiasedEstimator1 Q Phat1)
    {P : Fin w → ℝ} (hP : P ∈ probSimplex w) {n : ℕ} (hn : 1 ≤ n) :
    mseAt Q (empAvgEstimator Phat1 n) P = mseAt Q (empAvgEstimator Phat1 1) P / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mseAt_def, mseAt_empAvgEstimator_one]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Y)), div_eq_mul_inv,
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [← div_eq_mul_inv]
  have hdev : ∀ yn : Fin n → Y,
      empAvgEstimator Phat1 n yn x - P x =
        (n : ℝ)⁻¹ * ∑ j : Fin n, (Phat1 (yn j) x - P x) := by
    intro yn
    rw [empAvgEstimator_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn0]
  simp_rw [hdev]
  refine sum_prod_mul_avg_sq (outputMarginal Q P) (fun y ↦ Phat1 y x - P x)
    (sum_outputMarginal_eq_one hQ hP) ?_ hn
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, hunb P hP x, ← Finset.sum_mul,
    sum_outputMarginal_eq_one hQ hP, one_mul, sub_self]

/-- For an unbiased $1$-sample estimator $\hat{P}_1$ and $n \ge 1$, the worst-case MSE satisfies
$R_n(Q, \hat{P}_n) = \frac{1}{n} R_1(Q, \hat{P}_1)$. -/
theorem worstCaseMSE_empAvgEstimator_eq_div {w : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {Phat1 : Y → Fin w → ℝ}
    (hunb : IsUnbiasedEstimator1 Q Phat1) {n : ℕ} (hn : 1 ≤ n) :
    worstCaseMSE Q (empAvgEstimator Phat1 n) =
      worstCaseMSE Q (empAvgEstimator Phat1 1) / (n : ℝ) := by
  by_cases hw : w = 0
  · subst hw
    have hempty : probSimplex 0 = ∅ := by
      ext P
      simp [probSimplex, ProbabilityTheory.isProbDist_iff]
    simp [worstCaseMSE_def, hempty]
  · have hne_w : 0 < w := Nat.pos_of_ne_zero hw
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne1 : ((fun P ↦ mseAt Q (empAvgEstimator Phat1 1) P) '' probSimplex w).Nonempty :=
      ⟨_, pointMass w ⟨0, hne_w⟩, pointMass_mem_stdSimplex _, rfl⟩
    have hnen : ((fun P ↦ mseAt Q (empAvgEstimator Phat1 n) P) '' probSimplex w).Nonempty :=
      ⟨_, pointMass w ⟨0, hne_w⟩, pointMass_mem_stdSimplex _, rfl⟩
    refine le_antisymm ?_ ?_
    · rw [worstCaseMSE_def]
      refine csSup_le hnen ?_
      rintro _ ⟨P, hP, rfl⟩
      dsimp only
      rw [mseAt_empAvgEstimator_eq_div hQ hunb hP hn]
      exact div_le_div_of_nonneg_right (le_worstCaseMSE hQ _ hP) hn_pos.le
    · rw [div_le_iff₀ hn_pos, worstCaseMSE_def]
      refine csSup_le hne1 ?_
      rintro _ ⟨P, hP, rfl⟩
      dsimp only
      have hle := le_worstCaseMSE hQ (empAvgEstimator Phat1 n) hP
      rw [mseAt_empAvgEstimator_eq_div hQ hunb hP hn, div_le_iff₀ hn_pos] at hle
      exact hle

/-- For an unbiased $1$-sample estimator $\hat{P}_1$, the asymptotic error of the empirical
average estimator sequence equals $R_1(Q, \hat{P}_1)$. -/
theorem asymptoticError_empAvgEstimator_eq {w : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {Phat1 : Y → Fin w → ℝ}
    (hunb : IsUnbiasedEstimator1 Q Phat1) :
    asymptoticError Q (empAvgEstimator Phat1) =
      ENNReal.ofReal (worstCaseMSE Q (empAvgEstimator Phat1 1)) := by
  rw [asymptoticError_def]
  have hev :
      (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * worstCaseMSE Q (empAvgEstimator Phat1 n)))
        =ᶠ[Filter.atTop]
      fun _ : ℕ ↦ ENNReal.ofReal (worstCaseMSE Q (empAvgEstimator Phat1 1)) := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [worstCaseMSE_empAvgEstimator_eq_div hQ hunb hn, mul_div_cancel₀ _ hn0]
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- Empirical frequency $T^{(n)}_x(x^n) = \frac{1}{n} \sum_{i=1}^n \mathbbm{1}(x^n_i = x)$ of an
input sample $x^n \in [w]^n$. -/
noncomputable def empiricalFreq {w n : ℕ} (xn : Fin n → Fin w) (x : Fin w) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if xn i = x then 1 else 0

/-- Definitional unfolding of `empiricalFreq`. -/
lemma empiricalFreq_def {w n : ℕ} (xn : Fin n → Fin w) (x : Fin w) :
    empiricalFreq xn x = (n : ℝ)⁻¹ * ∑ i : Fin n, if xn i = x then 1 else 0 := by rfl

/-- Evaluation of `empiricalFreq`. -/
@[simp, grind =]
lemma empiricalFreq_apply {w n : ℕ} (xn : Fin n → Fin w) (x : Fin w) :
    empiricalFreq xn x = (n : ℝ)⁻¹ * ∑ i : Fin n, if xn i = x then 1 else 0 := by rfl

/-- Conditional frequency-estimation MSE $R_n'(Q, \hat{P}_n; x^n) =
\mathbb{E}_{Y^n \sim \prod_{i=1}^n Q(\cdot \mid x^n_i)}[\|\hat{P}_n(Y^n) - T^{(n)}(x^n)\|_2^2]$
given input sample $x^n \in [w]^n$. -/
noncomputable def freqMSEAt {w n : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (Phat_n : (Fin n → Y) → Fin w → ℝ) (xn : Fin n → Fin w) : ℝ :=
  ∑ yn : Fin n → Y, (∏ i : Fin n, Q (xn i) (yn i)) *
    ∑ x : Fin w, (Phat_n yn x - empiricalFreq xn x) ^ 2

/-- Definitional unfolding of `freqMSEAt`. -/
lemma freqMSEAt_def {w n : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (Phat_n : (Fin n → Y) → Fin w → ℝ) (xn : Fin n → Fin w) :
    freqMSEAt Q Phat_n xn =
      ∑ yn : Fin n → Y, (∏ i : Fin n, Q (xn i) (yn i)) *
        ∑ x : Fin w, (Phat_n yn x - empiricalFreq xn x) ^ 2 := by rfl

/-- An $n$-sample estimator $\hat{P}_n$ is conditionally unbiased for the empirical frequency
$T^{(n)}(x^n)$ under mechanism $Q$ if $\mathbb{E}[\hat{P}_n(Y^n) \mid X^n = x^n] = T^{(n)}(x^n)$
for every $x^n \in [w]^n$. -/
def IsCondUnbiasedFreqEstimator {w n : ℕ} {Y : Type*} [Fintype Y]
    (Q : Fin w → Y → ℝ) (Phat_n : (Fin n → Y) → Fin w → ℝ) : Prop :=
  ∀ (xn : Fin n → Fin w) (x : Fin w),
    ∑ yn : Fin n → Y, (∏ i : Fin n, Q (xn i) (yn i)) * Phat_n yn x = empiricalFreq xn x

/-- Any empirical average estimator `empAvgEstimator Phat1 n` built from an unbiased $1$-sample
estimator $\hat{P}_1$ is conditionally unbiased for the empirical frequency $T^{(n)}(x^n)$. -/
theorem IsUnbiasedEstimator1.isCondUnbiasedFreqEstimator_empAvgEstimator
    {w n : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q)
    {Phat1 : Y → Fin w → ℝ} (hunb : IsUnbiasedEstimator1 Q Phat1) :
    IsCondUnbiasedFreqEstimator Q (empAvgEstimator Phat1 n) := by
  intro xn x
  have hstep : ∀ yn : Fin n → Y,
      (∏ i : Fin n, Q (xn i) (yn i)) * empAvgEstimator Phat1 n yn x =
        (n : ℝ)⁻¹ * ∑ j : Fin n, (∏ i : Fin n, Q (xn i) (yn i)) * Phat1 (yn j) x := by
    intro yn
    rw [empAvgEstimator_apply, ← mul_left_comm, Finset.mul_sum]
  simp_rw [hstep]
  rw [← Finset.mul_sum, Finset.sum_comm, empiricalFreq_apply]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl (fun j _ ↦ ?_))
  rw [sum_prod_mul_coord (fun i y ↦ Q (xn i) y) (fun i ↦ hQ.sum_eq_one (xn i))
    (fun y ↦ Phat1 y x) j, hunb.sum_mul_eq_pointMass, pointMass_apply]

/-- Variance decomposition translating conditional frequency-estimation MSE
$R_n'(Q, \hat{P}_n; X^n)$ into distribution-estimation MSE $R_n(Q, \hat{P}_n; P)$:
$R_n(Q, \hat{P}_n; P) = \mathbb{E}_{X^n \sim P^n}[R_n'(Q, \hat{P}_n; X^n)] +
\frac{1}{n}(1 - \sum_x P_x^2)$. -/
theorem mseAt_eq_expect_freqMSEAt_add {w n : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {Phat_n : (Fin n → Y) → Fin w → ℝ}
    (hcond : IsCondUnbiasedFreqEstimator Q Phat_n) {P : Fin w → ℝ} (hP : P ∈ probSimplex w)
    (hn : 1 ≤ n) :
    mseAt Q Phat_n P =
      (∑ xn : Fin n → Fin w, (∏ i : Fin n, P (xn i)) * freqMSEAt Q Phat_n xn) +
        (1 - ∑ x : Fin w, (P x) ^ 2) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmarg : ∀ yn : Fin n → Y,
      sampleProb Q P n yn =
        ∑ xn : Fin n → Fin w, (∏ i : Fin n, P (xn i)) * (∏ i : Fin n, Q (xn i) (yn i)) := by
    intro yn
    simp_rw [← Finset.prod_mul_distrib]
    exact Fintype.prod_sum (fun (i : Fin n) (x : Fin w) ↦ P x * Q x (yn i))
  have hcond_sum_one : ∀ xn : Fin n → Fin w,
      ∑ yn : Fin n → Y, ∏ i : Fin n, Q (xn i) (yn i) = 1 := by
    intro xn
    rw [← Fintype.prod_sum (fun (i : Fin n) (y : Y) ↦ Q (xn i) y)]
    simp_rw [hQ.sum_eq_one, Finset.prod_const_one]
  have hpoint : ∀ xn : Fin n → Fin w,
      ∑ yn : Fin n → Y, (∏ i : Fin n, Q (xn i) (yn i)) *
          ∑ x : Fin w, (Phat_n yn x - P x) ^ 2 =
        freqMSEAt Q Phat_n xn + ∑ x : Fin w, (empiricalFreq xn x - P x) ^ 2 := by
    intro xn
    rw [freqMSEAt_def]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin n → Y)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    have hsplit : ∀ yn : Fin n → Y,
        (∏ i : Fin n, Q (xn i) (yn i)) * (Phat_n yn x - P x) ^ 2 =
          (∏ i : Fin n, Q (xn i) (yn i)) * (Phat_n yn x - empiricalFreq xn x) ^ 2 +
            2 * (empiricalFreq xn x - P x) *
              ((∏ i : Fin n, Q (xn i) (yn i)) * Phat_n yn x -
                (∏ i : Fin n, Q (xn i) (yn i)) * empiricalFreq xn x) +
            (∏ i : Fin n, Q (xn i) (yn i)) * (empiricalFreq xn x - P x) ^ 2 := by
      intro yn
      ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      hcond xn x, hcond_sum_one xn]
    ring
  have hvar :
      ∑ xn : Fin n → Fin w, (∏ i : Fin n, P (xn i)) *
          ∑ x : Fin w, (empiricalFreq xn x - P x) ^ 2 =
        (1 - ∑ x : Fin w, (P x) ^ 2) / (n : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ x : Fin w,
        ∑ xn : Fin n → Fin w, (∏ i : Fin n, P (xn i)) * (empiricalFreq xn x - P x) ^ 2 =
          (P x - (P x) ^ 2) / (n : ℝ) := by
      intro x
      have hdev : ∀ xn : Fin n → Fin w,
          empiricalFreq xn x - P x =
            (n : ℝ)⁻¹ * ∑ j : Fin n, ((if xn j = x then (1 : ℝ) else 0) - P x) := by
        intro xn
        rw [empiricalFreq_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn0]
      simp_rw [hdev]
      rw [sum_prod_mul_avg_sq P (fun x' : Fin w ↦ (if x' = x then (1 : ℝ) else 0) - P x)
        hP.sum_eq_one ?_ hn]
      · refine congrArg (· / (n : ℝ)) ?_
        have hsq : ∀ x' : Fin w,
            P x' * ((if x' = x then (1 : ℝ) else 0) - P x) ^ 2 =
              (if x' = x then P x else 0) -
                2 * P x * (if x' = x then P x else 0) + P x' * (P x) ^ 2 := by
          intro x'
          split_ifs with h <;> [subst h; skip] <;> ring
        simp_rw [hsq]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          hP.sum_eq_one]
        simp [sq]
        ring
      · simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hP.sum_eq_one]
        simp
    simp_rw [hcoord, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, hP.sum_eq_one]
  calc
    mseAt Q Phat_n P
      = ∑ yn : Fin n → Y,
          (∑ xn : Fin n → Fin w, (∏ i : Fin n, P (xn i)) * (∏ i : Fin n, Q (xn i) (yn i))) *
            ∑ x : Fin w, (Phat_n yn x - P x) ^ 2 := by
          rw [mseAt_def]
          refine Finset.sum_congr rfl (fun yn _ ↦ by rw [hmarg yn])
    _ = ∑ xn : Fin n → Fin w, (∏ i : Fin n, P (xn i)) *
          ∑ yn : Fin n → Y, (∏ i : Fin n, Q (xn i) (yn i)) *
            ∑ x : Fin w, (Phat_n yn x - P x) ^ 2 := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun xn _ ↦ ?_)
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]
    _ = ∑ xn : Fin n → Fin w, (∏ i : Fin n, P (xn i)) *
          (freqMSEAt Q Phat_n xn + ∑ x : Fin w, (empiricalFreq xn x - P x) ^ 2) := by
          refine Finset.sum_congr rfl (fun xn _ ↦ by rw [hpoint xn])
    _ = (∑ xn : Fin n → Fin w, (∏ i : Fin n, P (xn i)) * freqMSEAt Q Phat_n xn) +
          (1 - ∑ x : Fin w, (P x) ^ 2) / (n : ℝ) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, hvar]

/-- Specialization of `mseAt_eq_expect_freqMSEAt_add` to `empAvgEstimator Phat1 n` for any
unbiased $1$-sample estimator $\hat{P}_1$. -/
theorem mseAt_empAvgEstimator_eq_expect_freqMSEAt_add {w n : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {Phat1 : Y → Fin w → ℝ}
    (hunb : IsUnbiasedEstimator1 Q Phat1) {P : Fin w → ℝ} (hP : P ∈ probSimplex w)
    (hn : 1 ≤ n) :
    mseAt Q (empAvgEstimator Phat1 n) P =
      (∑ xn : Fin n → Fin w,
        (∏ i : Fin n, P (xn i)) * freqMSEAt Q (empAvgEstimator Phat1 n) xn) +
        (1 - ∑ x : Fin w, (P x) ^ 2) / (n : ℝ) :=
  mseAt_eq_expect_freqMSEAt_add hQ (hunb.isCondUnbiasedFreqEstimator_empAvgEstimator hQ) hP hn

/-! ### Section 3: ULDP Mechanisms, Optimal PUT, and Remark 1 -/

/-- A privacy mechanism $Q : \mathrm{Fin}\,w \to Y \to \mathbb{R}$ is an
$(\mathcal{X}_{\mathrm{S}}, \epsilon)$-ULDP mechanism with respect to an explicit output partition
$(\mathcal{Y}_{\mathrm{P}}, \mathcal{Y}_{\mathrm{I}})$ if:
1. $Q$ is a valid mechanism and $\mathcal{Y}_{\mathrm{P}} \sqcup \mathcal{Y}_{\mathrm{I}} = Y$,
2. for all $x, x' \in [w]$ and $y \in \mathcal{Y}_{\mathrm{P}}$,
   $Q(y \mid x) \le e^\epsilon Q(y \mid x')$, and
3. for all $y \in \mathcal{Y}_{\mathrm{I}}$, there exists $x \notin \mathcal{X}_{\mathrm{S}}$
   such that $Q(y \mid x) > 0$ and $Q(y \mid x') = 0$ for all $x' \ne x$. -/
def IsULDPMechanismWith {w : ℕ} {Y : Type*} [Fintype Y]
    (XS : Set (Fin w)) (ε : ℝ) (YP YI : Set Y) (Q : Fin w → Y → ℝ) : Prop :=
  IsMechanism Q ∧
  Disjoint YP YI ∧
  YP ∪ YI = Set.univ ∧
  (∀ x x' : Fin w, ∀ y ∈ YP, Q x y ≤ Real.exp ε * Q x' y) ∧
  (∀ y ∈ YI, ∃ x ∉ XS, 0 < Q x y ∧ ∀ x' : Fin w, x' ≠ x → Q x' y = 0)

/-- Definitional unfolding of `IsULDPMechanismWith`. -/
lemma isULDPMechanismWith_def {w : ℕ} {Y : Type*} [Fintype Y]
    (XS : Set (Fin w)) (ε : ℝ) (YP YI : Set Y) (Q : Fin w → Y → ℝ) :
    IsULDPMechanismWith XS ε YP YI Q =
      (IsMechanism Q ∧
        Disjoint YP YI ∧
        YP ∪ YI = Set.univ ∧
        (∀ x x' : Fin w, ∀ y ∈ YP, Q x y ≤ Real.exp ε * Q x' y) ∧
        (∀ y ∈ YI, ∃ x ∉ XS, 0 < Q x y ∧ ∀ x' : Fin w, x' ≠ x → Q x' y = 0)) := by rfl

/-- A privacy mechanism $Q : \mathrm{Fin}\,w \to Y \to \mathbb{R}$ is a $(v, \epsilon)$-ULDP
mechanism ($Q \in \mathcal{Q}_{w, v, \epsilon}$) if there exists a partition
$\{\mathcal{Y}_{\mathrm{P}}, \mathcal{Y}_{\mathrm{I}}\}$ of $Y$ satisfying
`IsULDPMechanismWith {x : Fin w | x.1 < v} ε YP YI Q`. -/
def IsULDPMechanism (w v : ℕ) (ε : ℝ) {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ) : Prop :=
  ∃ YP YI : Set Y, IsULDPMechanismWith {x : Fin w | x.1 < v} ε YP YI Q

/-- Definitional unfolding of `IsULDPMechanism`. -/
lemma isULDPMechanism_def (w v : ℕ) (ε : ℝ) {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ) :
    IsULDPMechanism w v ε Q =
      (∃ YP YI : Set Y, IsULDPMechanismWith {x : Fin w | x.1 < v} ε YP YI Q) := by rfl

/-- Every $(v, \epsilon)$-ULDP mechanism is a valid privacy mechanism. -/
lemma IsULDPMechanism.isMechanism {w v : ℕ} {ε : ℝ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsULDPMechanism w v ε Q) : IsMechanism Q := by
  rcases hQ with ⟨_, _, h, _, _, _, _⟩
  exact h

/-- If $(Y_{\mathrm{P}}, Y_{\mathrm{I}})$ is a partition of $Y$ where $Y_{\mathrm{I}}$ may contain
zero-probability columns outside $\mathrm{supp}(Q)$, moving $Y_{\mathrm{I}} \setminus
\mathrm{supp}(Q)$ into $Y_{\mathrm{P}}$ produces a strict ULDP partition satisfying
`IsULDPMechanismWith`. -/
theorem isULDPMechanism_of_support_partition {w v : ℕ} {ε : ℝ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) (YP YI : Set Y)
    (hdisj : Disjoint YP YI) (hunion : YP ∪ YI = Set.univ)
    (hP : ∀ x x' : Fin w, ∀ y ∈ YP, Q x y ≤ Real.exp ε * Q x' y)
    (hI : ∀ y ∈ YI, y ∈ mechSupport Q →
      ∃ x : Fin w, v ≤ x.1 ∧ 0 < Q x y ∧ ∀ x' : Fin w, x' ≠ x → Q x' y = 0) :
    IsULDPMechanism w v ε Q := by
  refine ⟨YP ∪ (YI \ mechSupport Q), YI ∩ mechSupport Q, hQ, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro y (hyP | ⟨hyI, hynot⟩) ⟨hyI', hysupp⟩
    · exact Set.disjoint_left.mp hdisj hyP hyI'
    · exact hynot hysupp
  · ext y
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_univ, iff_true]
    have hy : y ∈ YP ∪ YI := by rw [hunion]; trivial
    rcases hy with hyP | hyI
    · exact Or.inl (Or.inl hyP)
    · by_cases hs : y ∈ mechSupport Q
      · exact Or.inr ⟨hyI, hs⟩
      · exact Or.inl (Or.inr ⟨hyI, hs⟩)
  · rintro x x' y (hyP | ⟨_, hynot⟩)
    · exact hP x x' y hyP
    · rw [eq_zero_of_notMem_mechSupport hQ hynot x,
        eq_zero_of_notMem_mechSupport hQ hynot x', mul_zero]
  · rintro y ⟨hyI, hysupp⟩
    rcases hI y hyI hysupp with ⟨x, hxv, hpos, hzero⟩
    refine ⟨x, ?_, hpos, hzero⟩
    simp only [Set.mem_ofPred_eq, not_lt]
    exact hxv

/-- Equivalence between `IsULDPMechanism` and existence of a partition whose invertible outputs
satisfy the invertibility condition on $\mathrm{supp}(Q)$. -/
theorem isULDPMechanism_iff_support {w v : ℕ} {ε : ℝ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} :
    IsULDPMechanism w v ε Q ↔
      ∃ YP YI : Set Y,
        IsMechanism Q ∧
        Disjoint YP YI ∧
        YP ∪ YI = Set.univ ∧
        (∀ x x' : Fin w, ∀ y ∈ YP, Q x y ≤ Real.exp ε * Q x' y) ∧
        (∀ y ∈ YI, y ∈ mechSupport Q →
          ∃ x : Fin w, v ≤ x.1 ∧ 0 < Q x y ∧ ∀ x' : Fin w, x' ≠ x → Q x' y = 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨YP, YI, hQ, hdisj, hunion, hP, hI⟩
    refine ⟨YP, YI, hQ, hdisj, hunion, hP, fun y hyI _ ↦ ?_⟩
    rcases hI y hyI with ⟨x, hx, hpos, hzero⟩
    simp only [Set.mem_ofPred_eq, not_lt] at hx
    exact ⟨x, hx, hpos, hzero⟩
  · rintro ⟨YP, YI, hQ, hdisj, hunion, hP, hI⟩
    exact isULDPMechanism_of_support_partition hQ YP YI hdisj hunion hP hI

/-- A privacy mechanism $Q : \mathrm{Fin}\,w \to Y \to \mathbb{R}$ is an $\epsilon$-LDP mechanism
if $Q$ is a discrete Markov kernel satisfying pure $\epsilon$-differential privacy under the
complete adjacency relation (`InformationTheory.IsPureDP`), i.e.,
$Q(y \mid x) \le e^\epsilon Q(y \mid x')$ for all $x, x' \in [w]$ and $y \in Y$. -/
def IsLDPMechanism (w : ℕ) (ε : ℝ) {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ) : Prop :=
  InformationTheory.IsDiscreteMarkovKernel Q ∧
    InformationTheory.IsPureDP (fun _ _ : Fin w ↦ True) Q ε

/-- Definitional unfolding of `IsLDPMechanism`. -/
lemma isLDPMechanism_def (w : ℕ) (ε : ℝ) {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ) :
    IsLDPMechanism w ε Q =
      (InformationTheory.IsDiscreteMarkovKernel Q ∧
        InformationTheory.IsPureDP (fun _ _ : Fin w ↦ True) Q ε) := by rfl

/-- Pointwise characterization of `IsLDPMechanism`. -/
@[simp, grind =]
theorem isLDPMechanism_iff {w : ℕ} {ε : ℝ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ} :
    IsLDPMechanism w ε Q ↔
      IsMechanism Q ∧ ∀ x x' : Fin w, ∀ y : Y, Q x y ≤ Real.exp ε * Q x' y := by
  rw [isLDPMechanism_def, InformationTheory.isPureDP_iff_pointwise]
  exact ⟨fun ⟨hQ, h⟩ ↦ ⟨hQ, fun x x' y ↦ h trivial y⟩,
    fun ⟨hQ, h⟩ ↦ ⟨hQ, fun {_ _} _ y ↦ h _ _ y⟩⟩

/-- When $v = w$, $(w, \epsilon)$-ULDP is equivalent to $\epsilon$-LDP. -/
@[simp, grind =]
theorem isULDPMechanism_self_iff_isLDPMechanism (w : ℕ) (ε : ℝ) {Y : Type*} [Fintype Y]
    (Q : Fin w → Y → ℝ) :
    IsULDPMechanism w w ε Q ↔ IsLDPMechanism w ε Q := by
  rw [isLDPMechanism_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨YP, YI, hQ, _, hunion, hP, hI⟩
    refine ⟨hQ, fun x x' y ↦ ?_⟩
    have hy : y ∈ YP ∪ YI := by rw [hunion]; trivial
    rcases hy with hyP | hyI
    · exact hP x x' y hyP
    · rcases hI y hyI with ⟨x₀, hx₀, _, _⟩
      exact absurd x₀.2 hx₀
  · rintro ⟨hQ, hLDP⟩
    refine ⟨Set.univ, ∅, hQ, Set.disjoint_empty _, Set.union_empty _,
      fun x x' y _ ↦ hLDP x x' y, fun _ hy ↦ False.elim hy⟩

/-- Every $\epsilon$-LDP mechanism is a $(v, \epsilon)$-ULDP mechanism for any $v$. -/
lemma IsLDPMechanism.isULDPMechanism {w : ℕ} (v : ℕ) {ε : ℝ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsLDPMechanism w ε Q) :
    IsULDPMechanism w v ε Q := by
  rw [isLDPMechanism_iff] at hQ
  exact ⟨Set.univ, ∅, hQ.1, Set.disjoint_empty _, Set.union_empty _,
    fun x x' y _ ↦ hQ.2 x x' y, fun _ hy ↦ False.elim hy⟩

/-- Finite-sample optimal privacy-utility tradeoff
$M^*_n(w, v, \epsilon) = \inf_{Q \in \mathcal{Q}_{w, v, \epsilon}} \inf_{\hat{P}_n}
R_n(Q, \hat{P}_n)$. -/
noncomputable def optPUTFinite (w v : ℕ) (ε : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (m : ℕ) (Q : Fin w → Fin m → ℝ) (_ : IsULDPMechanism w v ε Q)
    (Phat_n : (Fin n → Fin m) → Fin w → ℝ),
    ENNReal.ofReal (worstCaseMSE Q Phat_n)

/-- Definitional unfolding of `optPUTFinite`. -/
lemma optPUTFinite_def (w v : ℕ) (ε : ℝ) (n : ℕ) :
    optPUTFinite w v ε n =
      ⨅ (m : ℕ) (Q : Fin w → Fin m → ℝ) (_ : IsULDPMechanism w v ε Q)
        (Phat_n : (Fin n → Fin m) → Fin w → ℝ),
        ENNReal.ofReal (worstCaseMSE Q Phat_n) := by rfl

/-- Asymptotically optimal privacy-utility tradeoff
$M^*(w, v, \epsilon) = \liminf_{n \to \infty} n \cdot M^*_n(w, v, \epsilon)$. -/
noncomputable def optPUT (w v : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * optPUTFinite w v ε n) Filter.atTop

/-- Definitional unfolding of `optPUT`. -/
lemma optPUT_def (w v : ℕ) (ε : ℝ) :
    optPUT w v ε =
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * optPUTFinite w v ε n) Filter.atTop := by rfl

/-- A $(v, \epsilon)$-ULDP scheme $(Q, \hat{P})$ is asymptotically optimal if
$Q \in \mathcal{Q}_{w, v, \epsilon}$ and $R(Q, \hat{P}) = M^*(w, v, \epsilon)$. -/
def IsAsymptoticallyOptimal (w v : ℕ) (ε : ℝ) {Y : Type*} [Fintype Y]
    (Q : Fin w → Y → ℝ) (Phat : (n : ℕ) → (Fin n → Y) → Fin w → ℝ) : Prop :=
  IsULDPMechanism w v ε Q ∧ asymptoticError Q Phat = optPUT w v ε

/-- Definitional unfolding of `IsAsymptoticallyOptimal`. -/
lemma isAsymptoticallyOptimal_def (w v : ℕ) (ε : ℝ) {Y : Type*} [Fintype Y]
    (Q : Fin w → Y → ℝ) (Phat : (n : ℕ) → (Fin n → Y) → Fin w → ℝ) :
    IsAsymptoticallyOptimal w v ε Q Phat =
      (IsULDPMechanism w v ε Q ∧ asymptoticError Q Phat = optPUT w v ε) := by rfl

private lemma isULDPMechanism_reindex {w v : ℕ} {ε : ℝ} {Y Y' : Type*} [Fintype Y] [Fintype Y']
    (e : Y ≃ Y') {Q : Fin w → Y → ℝ} (hQ : IsULDPMechanism w v ε Q) :
    IsULDPMechanism w v ε (fun x y' ↦ Q x (e.symm y')) := by
  rcases hQ with ⟨YP, YI, hmech, hdisj, hunion, hP, hI⟩
  refine ⟨e.symm ⁻¹' YP, e.symm ⁻¹' YI, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isMechanism_iff]
    refine ⟨fun x y' ↦ hmech.nonneg x (e.symm y'), fun x ↦ ?_⟩
    simpa using (Equiv.sum_comp e.symm (fun y ↦ Q x y)).trans (hmech.sum_eq_one x)
  · exact hdisj.preimage e.symm
  · rw [← Set.preimage_union, hunion, Set.preimage_univ]
  · intro x x' y' hy'
    exact hP x x' (e.symm y') hy'
  · intro y' hy'
    exact hI (e.symm y') hy'

private lemma worstCaseMSE_reindex {w n : ℕ} {Y Y' : Type*} [Fintype Y] [Fintype Y']
    (e : Y ≃ Y') (Q : Fin w → Y → ℝ) (Phat_n : (Fin n → Y) → Fin w → ℝ) :
    worstCaseMSE (fun x y' ↦ Q x (e.symm y'))
      (fun yn' ↦ Phat_n (fun i ↦ e.symm (yn' i))) = worstCaseMSE Q Phat_n := by
  have hpt : ∀ P : Fin w → ℝ,
      mseAt (fun x y' ↦ Q x (e.symm y'))
        (fun yn' ↦ Phat_n (fun i ↦ e.symm (yn' i))) P = mseAt Q Phat_n P := by
    intro P
    rw [mseAt_def, mseAt_def]
    refine Fintype.sum_equiv
      (Equiv.arrowCongr (Equiv.refl (Fin n)) e.symm) _ _ (fun yn' ↦ ?_)
    rfl
  simp only [worstCaseMSE_def, hpt]

/-- For any finite output alphabet $Y$, any $(v, \epsilon)$-ULDP mechanism
$Q : \mathrm{Fin}\,w \to Y \to \mathbb{R}$, and any $n$-sample estimator $\hat{P}_n$,
$M^*_n(w, v, \epsilon) \le R_n(Q, \hat{P}_n)$. -/
theorem optPUTFinite_le_of_isULDPMechanism {w v n : ℕ} {ε : ℝ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsULDPMechanism w v ε Q)
    (Phat_n : (Fin n → Y) → Fin w → ℝ) :
    optPUTFinite w v ε n ≤ ENNReal.ofReal (worstCaseMSE Q Phat_n) := by
  let e : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  let Q' : Fin w → Fin (Fintype.card Y) → ℝ := fun x y' ↦ Q x (e.symm y')
  let Phat' : (Fin n → Fin (Fintype.card Y)) → Fin w → ℝ :=
    fun yn' ↦ Phat_n (fun i ↦ e.symm (yn' i))
  have hQ' : IsULDPMechanism w v ε Q' := isULDPMechanism_reindex e hQ
  rw [← worstCaseMSE_reindex e Q Phat_n, optPUTFinite_def]
  refine iInf_le_of_le (Fintype.card Y) ?_
  refine iInf_le_of_le Q' ?_
  refine iInf_le_of_le hQ' ?_
  exact iInf_le (fun Phat_m ↦ ENNReal.ofReal (worstCaseMSE Q' Phat_m)) Phat'

/-- For any finite output alphabet $Y$, any $(v, \epsilon)$-ULDP mechanism
$Q : \mathrm{Fin}\,w \to Y \to \mathbb{R}$, and any estimator sequence $\hat{P}$,
$M^*(w, v, \epsilon) \le R(Q, \hat{P})$. -/
theorem optPUT_le_asymptoticError {w v : ℕ} {ε : ℝ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsULDPMechanism w v ε Q)
    (Phat : (n : ℕ) → (Fin n → Y) → Fin w → ℝ) :
    optPUT w v ε ≤ asymptoticError Q Phat := by
  rw [optPUT_def, asymptoticError_def]
  have hle :
      (fun n : ℕ ↦ (n : ℝ≥0∞) * optPUTFinite w v ε n) ≤ᶠ[Filter.atTop]
      (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * worstCaseMSE Q (Phat n))) := by
    refine Filter.Eventually.of_forall (fun n ↦ ?_)
    calc
      (n : ℝ≥0∞) * optPUTFinite w v ε n
        ≤ (n : ℝ≥0∞) * ENNReal.ofReal (worstCaseMSE Q (Phat n)) :=
          mul_le_mul_right (optPUTFinite_le_of_isULDPMechanism hQ (Phat n)) (n : ℝ≥0∞)
      _ = ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (worstCaseMSE Q (Phat n)) := by
          rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((n : ℝ) * worstCaseMSE Q (Phat n)) :=
          (ENNReal.ofReal_mul (Nat.cast_nonneg n)).symm
  exact le_trans (Filter.liminf_le_liminf hle) (Filter.liminf_le_limsup)

/-- Restricting to the sensitive domain $[v] \subseteq [w]$ yields the finite-sample converse bound
$M^*_n(v, v, \epsilon) \le M^*_n(w, v, \epsilon)$ for $1 \le v \le w$. -/
theorem optPUTFinite_ge_ldp_sensitive {w v n : ℕ} {ε : ℝ} (hv : 1 ≤ v) (hvw : v ≤ w) :
    optPUTFinite v v ε n ≤ optPUTFinite w v ε n := by
  classical
  rw [optPUTFinite_def]
  refine le_iInf (fun m ↦ le_iInf (fun Q ↦ le_iInf (fun hQ ↦ le_iInf (fun Phat_n ↦ ?_))))
  rcases hQ with ⟨YP, YI, hmech, hdisj, hunion, hP, hI⟩
  let YPFin : Finset (Fin m) := Finset.univ.filter (· ∈ YP)
  let YPSub := {y : Fin m // y ∈ YPFin}
  let ι : Fin v → Fin w := Fin.castLE hvw
  have hzero_compl : ∀ (x : Fin v) (y : Fin m), y ∉ YP → Q (ι x) y = 0 := by
    intro x y hyP
    have hy : y ∈ YP ∪ YI := by rw [hunion]; trivial
    rcases hy with hyP' | hyI
    · exact absurd hyP' hyP
    · rcases hI y hyI with ⟨x₀, hx₀, _, hzero⟩
      refine hzero (ι x) (fun h ↦ hx₀ ?_)
      rw [← h]
      exact x.2
  let QS : Fin v → YPSub → ℝ := fun x y ↦ Q (ι x) y.1
  let PhatS : (Fin n → YPSub) → Fin v → ℝ :=
    fun yn x ↦ Phat_n (fun i ↦ (yn i).1) (ι x)
  have hQS_mech : IsMechanism QS := by
    rw [isMechanism_iff]
    refine ⟨fun x y ↦ hmech.nonneg (ι x) y.1, fun x ↦ ?_⟩
    dsimp [QS]
    rw [Finset.sum_coe_sort YPFin (fun y ↦ Q (ι x) y), Finset.sum_filter,
      ← hmech.sum_eq_one (ι x)]
    refine Finset.sum_congr rfl (fun y _ ↦ ?_)
    split_ifs with hy
    · rfl
    · exact (hzero_compl x y hy).symm
  have hQS_uldp : IsULDPMechanism v v ε QS := by
    rw [isULDPMechanism_self_iff_isLDPMechanism, isLDPMechanism_iff]
    exact ⟨hQS_mech, fun x x' y ↦ hP (ι x) (ι x') y.1 (Finset.mem_filter.mp y.2).2⟩
  refine le_trans (optPUTFinite_le_of_isULDPMechanism hQS_uldp PhatS) ?_
  refine ENNReal.ofReal_le_ofReal ?_
  rw [worstCaseMSE_def]
  have hne : ((fun P ↦ mseAt QS PhatS P) '' probSimplex v).Nonempty :=
    ⟨mseAt QS PhatS (pointMass v ⟨0, by omega⟩), pointMass v ⟨0, by omega⟩,
      pointMass_mem_stdSimplex _, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨PS, hPS, rfl⟩
  let P : Fin w → ℝ := fun x ↦ if h : x.1 < v then PS ⟨x.1, h⟩ else 0
  have hP_sum : ∀ f : Fin w → ℝ,
      ∑ x : Fin w, P x * f x = ∑ x : Fin v, PS x * f (ι x) := by
    intro f
    have h1 : sensitiveSet w v = Finset.map (Fin.castLEEmb hvw) Finset.univ := by
      ext x
      simp only [mem_sensitiveSet_iff, Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, ?_⟩
      rintro ⟨y, rfl⟩
      exact y.2
    have h2 : ∑ x ∈ nonSensitiveSet w v, P x * f x = 0 := by
      refine Finset.sum_eq_zero (fun x hx ↦ ?_)
      rw [mem_nonSensitiveSet_iff] at hx
      have hnot : ¬ x.1 < v := by omega
      simp [P, hnot]
    rw [← sensitiveSet_union_nonSensitiveSet w v,
      Finset.sum_union (disjoint_sensitiveSet_nonSensitiveSet w v), h2, add_zero, h1,
      Finset.sum_map]
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    simp [P, ι, x.2]
  have hP_mem : P ∈ probSimplex w := by
    rw [mem_probSimplex_iff]
    refine ⟨fun x ↦ by dsimp [P]; split_ifs with h <;> [exact hPS.nonneg ⟨x.1, h⟩; exact le_rfl],
      ?_⟩
    simpa using (hP_sum (fun _ ↦ 1)).trans (by simpa using hPS.sum_eq_one)
  refine le_trans ?_ (le_worstCaseMSE hmech Phat_n hP_mem)
  change mseAt QS PhatS PS ≤ mseAt Q Phat_n P
  rw [mseAt_def, mseAt_def]
  let emb : (Fin n → YPSub) ↪ (Fin n → Fin m) :=
    ⟨fun yn i ↦ (yn i).1, fun yn₁ yn₂ h ↦ funext (fun i ↦ Subtype.ext (congrFun h i))⟩
  calc
    ∑ yn : Fin n → YPSub, sampleProb QS PS n yn * ∑ x : Fin v, (PhatS yn x - PS x) ^ 2
      ≤ ∑ yn : Fin n → YPSub,
          sampleProb Q P n (emb yn) * ∑ x : Fin w, (Phat_n (emb yn) x - P x) ^ 2 := by
        refine Finset.sum_le_sum (fun yn _ ↦ ?_)
        have hprob : sampleProb QS PS n yn = sampleProb Q P n (emb yn) := by
          simp only [sampleProb, outputMarginal, emb]
          refine Finset.prod_congr rfl (fun i _ ↦ ?_)
          exact (hP_sum (fun x ↦ Q x (yn i).1)).symm
        rw [hprob]
        refine mul_le_mul_of_nonneg_left ?_ (sampleProb_nonneg hmech hP_mem n (emb yn))
        have hinj : ∑ x : Fin v, (PhatS yn x - PS x) ^ 2 =
            ∑ x ∈ Finset.map (Fin.castLEEmb hvw) Finset.univ,
              (Phat_n (emb yn) x - P x) ^ 2 := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl (fun x _ ↦ ?_)
          simp only [PhatS, P, ι, emb, Fin.castLEEmb_apply, Fin.val_castLE, x.2, ↓reduceDIte]
          rfl
        rw [hinj]
        exact Finset.sum_le_univ_sum_of_nonneg (fun x ↦ sq_nonneg _)
    _ = ∑ yn ∈ Finset.map emb Finset.univ,
          sampleProb Q P n yn * ∑ x : Fin w, (Phat_n yn x - P x) ^ 2 :=
        (Finset.sum_map Finset.univ emb
          (fun yn ↦ sampleProb Q P n yn * ∑ x : Fin w, (Phat_n yn x - P x) ^ 2)).symm
    _ ≤ ∑ yn : Fin n → Fin m,
          sampleProb Q P n yn * ∑ x : Fin w, (Phat_n yn x - P x) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun yn ↦
          mul_nonneg (sampleProb_nonneg hmech hP_mem n yn)
            (Finset.sum_nonneg (fun x _ ↦ sq_nonneg _)))

/-- Asymptotic converse bound $M^*(v, v, \epsilon) \le M^*(w, v, \epsilon)$ for $1 \le v \le w$. -/
theorem optPUT_ge_ldp_sensitive {w v : ℕ} {ε : ℝ} (hv : 1 ≤ v) (hvw : v ≤ w) :
    optPUT v v ε ≤ optPUT w v ε := by
  rw [optPUT_def, optPUT_def]
  refine Filter.liminf_le_liminf (Filter.Eventually.of_forall (fun n ↦ ?_))
  exact mul_le_mul_right (optPUTFinite_ge_ldp_sensitive hv hvw) (n : ℝ≥0∞)

end Papers.arxiv_2509_24173
