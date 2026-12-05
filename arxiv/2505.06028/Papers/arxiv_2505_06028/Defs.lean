module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emma Caizergues, François Durand, Marc Noy,
Élie de Panafieu, and Vlady Ravelomanana, "Probability of a Condorcet Winner for Large
Electorates: An Analytic Combinatorics Approach", arXiv:2505.06028 (v1),
https://arxiv.org/abs/2505.06028. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Voting Models, $\bm{\alpha}$-Winners, and Characteristic Polynomials (`arXiv:2505.06028`)

Core combinatorial and probabilistic objects from Sections 2.1, 3.1, 3.2, and 7.1 of
Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, and Vlady Ravelomanana,
*Probability of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*
(`arXiv:2505.06028v1`).

## Main declarations

- `Ranking`, `adversaryCand`, `targetCand`, `prefersAdversary`, `adversariesAbove`: candidate
  indexing, rankings as permutations of `Fin m`, pairwise preference over the target candidate $m$,
  and the subset of adversaries ranked above candidate $m$.
- `Culture`, `Culture.IsGeneric`, `Culture.profileProb`, `Culture.subsetProb`,
  `Culture.subsetProb_pos_of_isGeneric`: General Independent Cultures (GIC), generic positivity,
  $n$-voter profile probabilities, and subset probabilities $p_{\mathcal{X}}$.
- `votersPreferringAdversary`, `votersPreferringTarget`, `complementThreshold`, `winsAgainst`,
  `losesOrTiesAgainst`, `isAlphaWinner`, `Culture.alphaWinnerProb`, `condorcetThreshold`,
  `isCondorcetWinner`, `Culture.condorcetWinnerProb`: pairwise vote tallies,
  $\bm{\alpha}$-victory relations $m \succ_{\bm{\alpha}} j$ and $m \preccurlyeq_{\bm{\alpha}} j$,
  $\bm{\alpha}$-winners, and Condorcet winners.
- `Culture.mixedOutcomeProb`, `Culture.mixedOutcomeProb_eq_sub`: joint pairwise victory/loss
  probabilities $\mathbb{P}(m \succ_{\bm{\alpha}} \mathcal{X} \land
  m \preccurlyeq_{\bm{\alpha}} \mathcal{Y})$ and the complement rule.
- `indicatorExponents`, `Culture.charPoly`, `Culture.charSeries`,
  `Culture.coeff_charPoly_pow_eq_profileProb`, `alphaThresholdIndex`,
  `Culture.alphaWinnerProb_eq_sum_coeff_charPoly_pow`,
  `Culture.alphaWinnerProb_eq_coeff_divProdOneSub`: the characteristic polynomial $P(\bm{x})$
  and symbolic-method coefficient extraction formulas.
- `impartialCulture`, `kendallTauDist`, `mallowsNormConst`, `mallowsCulture`, `reverseRanking`,
  `mallowsLastCulture`, `mallowsFirstCulture`: Impartial Culture and Mallows cultures
  $\mathcal{M}_{m\text{ last}}$ and $\mathcal{M}_{m\text{ first}}$.

## Source correspondence

- `arxiv.tex`:
  - Section 2.1 (`\label{sec_definitions-and-notations}`, lines 263–293): `Ranking`, `Culture`,
    `Culture.IsGeneric`, `winsAgainst`, `losesOrTiesAgainst`, `isAlphaWinner`,
    `Culture.alphaWinnerProb`, `isCondorcetWinner`, `Culture.condorcetWinnerProb`,
    `impartialCulture`, `kendallTauDist`, `mallowsCulture`, `mallowsLastCulture`,
    `mallowsFirstCulture`.
  - Section 3.1 (`\label{sec_symbolic-method}`, Definition `\label{def_def-of-P}`, Equation
    `\label{eq_alpha-winner-coeff-extraction}`, lines 325–572): `Culture.subsetProb`,
    `Culture.charPoly`, `Culture.charSeries`, `Culture.coeff_charPoly_pow_eq_profileProb`,
    `Culture.alphaWinnerProb_eq_sum_coeff_charPoly_pow`.
  - Section 3.2 (Equation `\label{eq_coeff-extraction-lower-than-L}`, lines 575–600):
    `Culture.alphaWinnerProb_eq_coeff_divProdOneSub`.
  - Section 7.1 (`\label{sec_supercritical-theoretical-result}`, Equation
    `\label{eq_complement-rule}`, lines 1312–1338): `Culture.mixedOutcomeProb`,
    `Culture.mixedOutcomeProb_eq_sub`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06028

/-! ### 1. Candidates, Rankings, Profiles, and General Independent Cultures -/

/-- A voter's preference ranking over $m$ candidates, modeled as a permutation of `Fin m` mapping
each candidate $c$ to its $0$-indexed rank position ($r(a) < r(b)$ means candidate $a$ is preferred
to candidate $b$). -/
abbrev Ranking (m : ℕ) : Type :=
  Equiv.Perm (Fin m)

/-- Embedding of the $j$-th adversary ($j \in \{0, \dots, m - 2\}$) into the set of all $m$
candidates `Fin m`. -/
def adversaryCand {m : ℕ} (j : Fin (m - 1)) : Fin m :=
  ⟨j.1, by omega⟩

/-- Unfolding definition of `adversaryCand`. -/
theorem adversaryCand_def {m : ℕ} (j : Fin (m - 1)) :
    adversaryCand j = ⟨j.1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem val_adversaryCand {m : ℕ} (j : Fin (m - 1)) :
    (adversaryCand j).1 = j.1 := by
  rfl

/-- The adversary candidate embedding `adversaryCand` is injective. -/
theorem adversaryCand_injective {m : ℕ} :
    Function.Injective (adversaryCand (m := m)) := by
  intro j₁ j₂ h
  exact Fin.ext (Fin.mk.inj h)

/-- The target candidate $m$ (represented as $m - 1$ in $0$-indexed `Fin m`). -/
def targetCand (m : ℕ) [NeZero m] : Fin m :=
  ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩

/-- Unfolding definition of `targetCand`. -/
theorem targetCand_def (m : ℕ) [NeZero m] :
    targetCand m = ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ := by
  rfl

@[simp, grind =]
theorem val_targetCand (m : ℕ) [NeZero m] :
    (targetCand m).1 = m - 1 := by
  rfl

@[simp]
theorem adversaryCand_ne_targetCand {m : ℕ} [NeZero m] (j : Fin (m - 1)) :
    adversaryCand j ≠ targetCand m := by
  intro h
  have hval : j.1 = m - 1 := congr_arg Fin.val h
  exact Nat.ne_of_lt j.2 hval

/-- Predicate asserting that in ranking $r$, adversary $j$ is preferred to target candidate $m$
(i.e. $j$ has a strictly smaller rank index than $m$). -/
def prefersAdversary {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) (j : Fin (m - 1)) : Prop :=
  r (adversaryCand j) < r (targetCand m)

/-- Unfolding definition of `prefersAdversary`. -/
theorem prefersAdversary_def {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    prefersAdversary r j ↔ r (adversaryCand j) < r (targetCand m) := by
  rfl

@[simp, grind =]
theorem prefersAdversary_iff {m : ℕ} [NeZero m] {r : Equiv.Perm (Fin m)} {j : Fin (m - 1)} :
    prefersAdversary r j ↔ r (adversaryCand j) < r (targetCand m) := by
  rfl

/-- Decidability of `prefersAdversary r j`. -/
instance instDecidablePrefersAdversary {m : ℕ} [NeZero m]
    (r : Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    Decidable (prefersAdversary r j) :=
  inferInstanceAs (Decidable (r (adversaryCand j) < r (targetCand m)))

/-- The finite set of adversaries $\mathcal{X} \subseteq \mathcal{A}$ that a ranking $r$ places
strictly above target candidate $m$. -/
def adversariesAbove {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) : Finset (Fin (m - 1)) :=
  Finset.univ.filter (fun j ↦ r (adversaryCand j) < r (targetCand m))

/-- Unfolding definition of `adversariesAbove`. -/
theorem adversariesAbove_def {m : ℕ} [NeZero m] (r : Equiv.Perm (Fin m)) :
    adversariesAbove r = Finset.univ.filter (fun j ↦ r (adversaryCand j) < r (targetCand m)) := by
  rfl

@[simp, grind =]
theorem mem_adversariesAbove_iff {m : ℕ} [NeZero m]
    {r : Equiv.Perm (Fin m)} {j : Fin (m - 1)} :
    j ∈ adversariesAbove r ↔ prefersAdversary r j := by
  simp [adversariesAbove_def]

/-- For every subset of adversaries $X \subseteq \{1, \dots, m - 1\}$, there exists a preference
ranking $r$ of the $m$ candidates for which the set of adversaries ranked above candidate $m$ is
exactly $X$. -/
theorem exists_ranking_adversariesAbove_eq {m : ℕ} [NeZero m] (X : Finset (Fin (m - 1))) :
    ∃ r : Equiv.Perm (Fin m), adversariesAbove r = X := by
  classical
  let score : Fin m → ℕ := fun c ↦
    if h : c.1 < m - 1 then (if (⟨c.1, h⟩ : Fin (m - 1)) ∈ X then 0 else 2) else 1
  let f : Fin m → ℕ ×ₗ Fin m := fun c ↦ toLex (score c, c)
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ h
    exact (Prod.mk.inj (ofLex_inj.mp h)).2
  let T : Finset (ℕ ×ₗ Fin m) := Finset.univ.image f
  have hcard : T.card = m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  let e₁ : Fin m ≃ T :=
    { toFun := fun c ↦ ⟨f c, Finset.mem_image_of_mem f (Finset.mem_univ c)⟩
      invFun := fun y ↦ (Finset.mem_image.mp y.2).choose
      left_inv := fun c ↦ hf_inj (Finset.mem_image.mp
        (Finset.mem_image_of_mem f (Finset.mem_univ c))).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2 }
  let e₂ : T ≃o Fin m := (T.orderIsoOfFin hcard).symm
  let r : Equiv.Perm (Fin m) := e₁.trans e₂.toEquiv
  refine ⟨r, ?_⟩
  ext j
  rw [mem_adversariesAbove_iff, prefersAdversary_iff]
  have hlt_iff : r (adversaryCand j) < r (targetCand m) ↔
      f (adversaryCand j) < f (targetCand m) := by
    change e₂ (e₁ (adversaryCand j)) < e₂ (e₁ (targetCand m)) ↔ _
    rw [OrderIso.lt_iff_lt]
    rfl
  rw [hlt_iff]
  have hscore_target : score (targetCand m) = 1 := by
    simp [score]
  have hscore_adv : score (adversaryCand j) = if j ∈ X then 0 else 2 := by
    simp [score, j.2]
  constructor
  · intro hlt
    by_contra hj
    have h2 : score (adversaryCand j) = 2 := by
      simp [hscore_adv, hj]
    have hgt : f (targetCand m) < f (adversaryCand j) := by
      dsimp [f]
      rw [hscore_target, h2]
      exact Prod.Lex.left _ _ (by norm_num)
    exact lt_asymm hlt hgt
  · intro hj
    have h0 : score (adversaryCand j) = 0 := by
      simp [hscore_adv, hj]
    dsimp [f]
    rw [h0, hscore_target]
    exact Prod.Lex.left _ _ (by norm_num)

/-- A General Independent Culture (GIC) over $m$ candidates, assigning a non-negative probability
$p_r$ to each preference ranking $r \in S_m$ such that $\sum_r p_r = 1$. -/
@[ext]
structure Culture (m : ℕ) where
  /-- Probability $p_r$ assigned to a single voter having preference ranking $r$. -/
  prob : Equiv.Perm (Fin m) → ℝ
  /-- Every ranking probability is non-negative. -/
  prob_nonneg : ∀ r : Equiv.Perm (Fin m), 0 ≤ prob r
  /-- The probabilities over all $m!$ rankings sum to $1$. -/
  sum_prob : ∑ r : Equiv.Perm (Fin m), prob r = 1

namespace Culture

/-- A culture is generic if every ranking $r$ has strictly positive probability $p_r > 0$. -/
class IsGeneric {m : ℕ} (C : Culture m) : Prop where
  /-- Strictly positive probability for every ranking. -/
  prob_pos : ∀ r : Equiv.Perm (Fin m), 0 < C.prob r

/-- Unfolding characterization of `Culture.IsGeneric`. -/
theorem isGeneric_def {m : ℕ} (C : Culture m) :
    C.IsGeneric ↔ ∀ r : Equiv.Perm (Fin m), 0 < C.prob r :=
  ⟨fun h ↦ h.prob_pos, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isGeneric_iff {m : ℕ} {C : Culture m} :
    C.IsGeneric ↔ ∀ r : Equiv.Perm (Fin m), 0 < C.prob r :=
  isGeneric_def C

/-- Under a General Independent Culture $C$, the probability of an $n$-voter profile
$\pi = (\pi_1, \dots, \pi_n)$ is the product $\prod_{i=1}^n p_{\pi_i}$. -/
def profileProb {m : ℕ} (C : Culture m) (n : ℕ) (π : Fin n → Equiv.Perm (Fin m)) : ℝ :=
  ∏ i : Fin n, C.prob (π i)

/-- Unfolding definition of `Culture.profileProb`. -/
theorem profileProb_def {m : ℕ} (C : Culture m) (n : ℕ) (π : Fin n → Equiv.Perm (Fin m)) :
    C.profileProb n π = ∏ i : Fin n, C.prob (π i) := by
  rfl

/-- Every $n$-voter profile has non-negative probability under $C$. -/
theorem profileProb_nonneg {m : ℕ} (C : Culture m) (n : ℕ) (π : Fin n → Equiv.Perm (Fin m)) :
    0 ≤ C.profileProb n π :=
  Finset.prod_nonneg fun i _ ↦ C.prob_nonneg (π i)

/-- The profile probabilities over all $(m!)^n$ profiles of $n$ voters sum to $1$. -/
theorem sum_profileProb_eq_one {m : ℕ} (C : Culture m) (n : ℕ) :
    (∑ π : Fin n → Equiv.Perm (Fin m), C.profileProb n π) = 1 := by
  simp only [profileProb_def]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (r : Equiv.Perm (Fin m)) ↦ C.prob r)]
  simp [C.sum_prob]

/-- Subset probability $p_{\mathcal{X}}$ that a random voter under culture $C$ places exactly the
subset of adversaries $\mathcal{X} \subseteq \mathcal{A}$ above target candidate $m$. -/
def subsetProb {m : ℕ} [NeZero m] (C : Culture m) (X : Finset (Fin (m - 1))) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r ↦ adversariesAbove r = X), C.prob r

/-- Unfolding definition of `Culture.subsetProb`. -/
theorem subsetProb_def {m : ℕ} [NeZero m] (C : Culture m) (X : Finset (Fin (m - 1))) :
    C.subsetProb X = ∑ r ∈ Finset.univ.filter (fun r ↦ adversariesAbove r = X), C.prob r := by
  rfl

/-- Every subset probability $p_{\mathcal{X}}$ is non-negative. -/
theorem subsetProb_nonneg {m : ℕ} [NeZero m] (C : Culture m) (X : Finset (Fin (m - 1))) :
    0 ≤ C.subsetProb X :=
  Finset.sum_nonneg fun r _ ↦ C.prob_nonneg r

/-- The subset probabilities $p_{\mathcal{X}}$ over all $\mathcal{X} \subseteq \mathcal{A}$ sum to
$1$. -/
theorem sum_subsetProb_eq_one {m : ℕ} [NeZero m] (C : Culture m) :
    (∑ X : Finset (Fin (m - 1)), C.subsetProb X) = 1 := by
  simp only [subsetProb_def]
  rw [Finset.sum_fiberwise Finset.univ adversariesAbove C.prob]
  exact C.sum_prob

/-- In a generic culture, every subset probability $p_{\mathcal{X}}$ is strictly positive. -/
theorem subsetProb_pos_of_isGeneric {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    (X : Finset (Fin (m - 1))) :
    0 < C.subsetProb X := by
  obtain ⟨r₀, hr₀⟩ := exists_ranking_adversariesAbove_eq X
  rw [subsetProb_def]
  have hmem : r₀ ∈ Finset.univ.filter (fun r ↦ adversariesAbove r = X) := by
    simp [hr₀]
  exact lt_of_lt_of_le (IsGeneric.prob_pos r₀)
    (Finset.single_le_sum (fun r _ ↦ C.prob_nonneg r) hmem)

end Culture

export Culture (IsGeneric isGeneric_def isGeneric_iff profileProb profileProb_def
  profileProb_nonneg sum_profileProb_eq_one subsetProb subsetProb_def subsetProb_nonneg
  sum_subsetProb_eq_one subsetProb_pos_of_isGeneric)

/-! ### 2. Pairwise Comparisons, $\bm{\alpha}$-Winners, and Condorcet Winners -/

/-- Number of voters in profile $\pi$ who prefer adversary $j$ to target candidate $m$. -/
def votersPreferringAdversary {m n : ℕ} [NeZero m]
    (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ prefersAdversary (π i) j)).card

/-- Unfolding definition of `votersPreferringAdversary`. -/
theorem votersPreferringAdversary_def {m n : ℕ} [NeZero m]
    (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    votersPreferringAdversary π j =
      (Finset.univ.filter (fun i : Fin n ↦ prefersAdversary (π i) j)).card := by
  rfl

/-- Number of voters in profile $\pi$ who prefer target candidate $m$ to adversary $j$. -/
def votersPreferringTarget {m n : ℕ} [NeZero m]
    (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ ¬ prefersAdversary (π i) j)).card

/-- Unfolding definition of `votersPreferringTarget`. -/
theorem votersPreferringTarget_def {m n : ℕ} [NeZero m]
    (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    votersPreferringTarget π j =
      (Finset.univ.filter (fun i : Fin n ↦ ¬ prefersAdversary (π i) j)).card := by
  rfl

/-- For any profile $\pi$ of $n$ voters and any adversary $j$, the numbers of voters preferring
target candidate $m$ and preferring adversary $j$ sum to $n$. -/
theorem votersPreferringTarget_add_votersPreferringAdversary {m n : ℕ} [NeZero m]
    (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    votersPreferringTarget π j + votersPreferringAdversary π j = n := by
  rw [votersPreferringTarget_def, votersPreferringAdversary_def, add_comm,
    Finset.card_filter_add_card_filter_not, Finset.card_fin]

/-- Complement threshold vector $\bm{\beta} = \bm{1} - \bm{\alpha}$ associated to a victory
threshold vector $\bm{\alpha}$. -/
def complementThreshold {m : ℕ} (α : Fin (m - 1) → ℝ) : Fin (m - 1) → ℝ :=
  fun j ↦ 1 - α j

/-- Unfolding definition of `complementThreshold`. -/
theorem complementThreshold_def {m : ℕ} (α : Fin (m - 1) → ℝ) :
    complementThreshold α = fun j ↦ 1 - α j := by
  rfl

@[simp, grind =]
theorem complementThreshold_apply {m : ℕ} (α : Fin (m - 1) → ℝ) (j : Fin (m - 1)) :
    complementThreshold α j = 1 - α j := by
  rfl

/-- Pairwise $\bm{\alpha}$-victory relation $m \succ_{\bm{\alpha}} j$: target candidate $m$ is
preferred to adversary $j$ by strictly more than $\alpha_j n$ voters in profile $\pi$. -/
def winsAgainst {m : ℕ} [NeZero m] (α : Fin (m - 1) → ℝ) {n : ℕ}
    (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1)) : Prop :=
  α j * (n : ℝ) < (votersPreferringTarget π j : ℝ)

/-- Unfolding definition of `winsAgainst`. -/
theorem winsAgainst_def {m : ℕ} [NeZero m] (α : Fin (m - 1) → ℝ) {n : ℕ}
    (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    winsAgainst α π j ↔ α j * (n : ℝ) < (votersPreferringTarget π j : ℝ) := by
  rfl

@[simp, grind =]
theorem winsAgainst_iff {m : ℕ} [NeZero m] {α : Fin (m - 1) → ℝ} {n : ℕ}
    {π : Fin n → Equiv.Perm (Fin m)} {j : Fin (m - 1)} :
    winsAgainst α π j ↔ α j * (n : ℝ) < (votersPreferringTarget π j : ℝ) := by
  rfl

/-- Classical decidability of `winsAgainst α π j`. -/
noncomputable instance instDecidableWinsAgainst {m : ℕ} [NeZero m]
    (α : Fin (m - 1) → ℝ) {n : ℕ} (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    Decidable (winsAgainst α π j) :=
  Classical.propDecidable _

/-- Pairwise $\bm{\alpha}$-non-victory relation $m \preccurlyeq_{\bm{\alpha}} j$: target candidate
$m$ is preferred to adversary $j$ by at most $\alpha_j n$ voters in profile $\pi$. -/
def losesOrTiesAgainst {m : ℕ} [NeZero m] (α : Fin (m - 1) → ℝ) {n : ℕ}
    (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1)) : Prop :=
  (votersPreferringTarget π j : ℝ) ≤ α j * (n : ℝ)

/-- Unfolding definition of `losesOrTiesAgainst`. -/
theorem losesOrTiesAgainst_def {m : ℕ} [NeZero m] (α : Fin (m - 1) → ℝ) {n : ℕ}
    (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    losesOrTiesAgainst α π j ↔ (votersPreferringTarget π j : ℝ) ≤ α j * (n : ℝ) := by
  rfl

@[simp, grind =]
theorem losesOrTiesAgainst_iff {m : ℕ} [NeZero m] {α : Fin (m - 1) → ℝ} {n : ℕ}
    {π : Fin n → Equiv.Perm (Fin m)} {j : Fin (m - 1)} :
    losesOrTiesAgainst α π j ↔ (votersPreferringTarget π j : ℝ) ≤ α j * (n : ℝ) := by
  rfl

/-- Classical decidability of `losesOrTiesAgainst α π j`. -/
noncomputable instance instDecidableLosesOrTiesAgainst {m : ℕ} [NeZero m]
    (α : Fin (m - 1) → ℝ) {n : ℕ} (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    Decidable (losesOrTiesAgainst α π j) :=
  Classical.propDecidable _

/-- Negation of `winsAgainst` is equivalent to `losesOrTiesAgainst`. -/
theorem not_winsAgainst_iff_losesOrTiesAgainst {m : ℕ} [NeZero m]
    (α : Fin (m - 1) → ℝ) {n : ℕ} (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    ¬ winsAgainst α π j ↔ losesOrTiesAgainst α π j :=
  not_lt

/-- Target candidate $m$ wins against adversary $j$ in the sense of $\bm{\alpha}$ if and only if
strictly fewer than $\beta_j n = (1 - \alpha_j) n$ voters prefer adversary $j$ to candidate $m$. -/
theorem winsAgainst_iff_votersPreferringAdversary_lt {m : ℕ} [NeZero m]
    (α : Fin (m - 1) → ℝ) {n : ℕ} (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1)) :
    winsAgainst α π j ↔
      (votersPreferringAdversary π j : ℝ) < complementThreshold α j * (n : ℝ) := by
  have hsum : (votersPreferringTarget π j : ℝ) + (votersPreferringAdversary π j : ℝ) = (n : ℝ) := by
    exact_mod_cast votersPreferringTarget_add_votersPreferringAdversary π j
  rw [winsAgainst_iff, complementThreshold_apply]
  constructor <;> intro h <;> linarith

/-- When $\beta_j n > 0$, target candidate $m$ wins against adversary $j$ in the sense of
$\bm{\alpha}$ if and only if at most $\lceil \beta_j n \rceil - 1$ voters prefer adversary $j$ to
candidate $m$. -/
theorem winsAgainst_iff_votersPreferringAdversary_le {m : ℕ} [NeZero m]
    (α : Fin (m - 1) → ℝ) {n : ℕ} (π : Fin n → Equiv.Perm (Fin m)) (j : Fin (m - 1))
    (hβ : 0 < complementThreshold α j * (n : ℝ)) :
    winsAgainst α π j ↔
      votersPreferringAdversary π j ≤ Int.toNat (⌈complementThreshold α j * (n : ℝ)⌉ - 1) := by
  rw [winsAgainst_iff_votersPreferringAdversary_lt]
  have hceil_pos : 0 < ⌈complementThreshold α j * (n : ℝ)⌉ := Int.ceil_pos.mpr hβ
  have hnonneg : 0 ≤ ⌈complementThreshold α j * (n : ℝ)⌉ - 1 := by omega
  have hlt_ceil : ((votersPreferringAdversary π j : ℕ) : ℝ) < complementThreshold α j * (n : ℝ) ↔
      (votersPreferringAdversary π j : ℤ) < ⌈complementThreshold α j * (n : ℝ)⌉ := by
    exact_mod_cast Int.lt_ceil.symm
  have hto_nat : ((votersPreferringAdversary π j : ℤ) ≤
      ⌈complementThreshold α j * (n : ℝ)⌉ - 1) ↔
      votersPreferringAdversary π j ≤ Int.toNat (⌈complementThreshold α j * (n : ℝ)⌉ - 1) :=
    (Int.le_toNat hnonneg).symm
  rw [hlt_ceil, ← hto_nat]
  omega

/-- Predicate asserting that target candidate $m$ is an $\bm{\alpha}$-winner in profile $\pi$
($m \succ_{\bm{\alpha}} \mathcal{A}$), winning against every adversary $j \in \mathcal{A}$. -/
def isAlphaWinner {m : ℕ} [NeZero m] (α : Fin (m - 1) → ℝ) {n : ℕ}
    (π : Fin n → Equiv.Perm (Fin m)) : Prop :=
  ∀ j : Fin (m - 1), winsAgainst α π j

/-- Unfolding definition of `isAlphaWinner`. -/
theorem isAlphaWinner_def {m : ℕ} [NeZero m] (α : Fin (m - 1) → ℝ) {n : ℕ}
    (π : Fin n → Equiv.Perm (Fin m)) :
    isAlphaWinner α π ↔ ∀ j : Fin (m - 1), winsAgainst α π j := by
  rfl

@[simp, grind =]
theorem isAlphaWinner_iff {m : ℕ} [NeZero m] {α : Fin (m - 1) → ℝ} {n : ℕ}
    {π : Fin n → Equiv.Perm (Fin m)} :
    isAlphaWinner α π ↔ ∀ j : Fin (m - 1), winsAgainst α π j := by
  rfl

/-- Classical decidability of `isAlphaWinner α π`. -/
noncomputable instance instDecidableIsAlphaWinner {m : ℕ} [NeZero m]
    (α : Fin (m - 1) → ℝ) {n : ℕ} (π : Fin n → Equiv.Perm (Fin m)) :
    Decidable (isAlphaWinner α π) :=
  Classical.propDecidable _

/-- The standard Condorcet majority threshold vector $\bm{\alpha} = (1/2, \dots, 1/2)$. -/
noncomputable def condorcetThreshold (m : ℕ) : Fin (m - 1) → ℝ :=
  fun _ ↦ (1 / 2 : ℝ)

/-- Unfolding definition of `condorcetThreshold`. -/
theorem condorcetThreshold_def (m : ℕ) :
    condorcetThreshold m = fun _ ↦ (1 / 2 : ℝ) := by
  rfl

@[simp, grind =]
theorem condorcetThreshold_apply (m : ℕ) (j : Fin (m - 1)) :
    condorcetThreshold m j = (1 / 2 : ℝ) := by
  rfl

/-- Predicate asserting that target candidate $m$ is the Condorcet winner in profile $\pi$,
defeating every adversary by strictly more than $n / 2$ votes. -/
def isCondorcetWinner {m : ℕ} [NeZero m] {n : ℕ} (π : Fin n → Equiv.Perm (Fin m)) : Prop :=
  isAlphaWinner (condorcetThreshold m) π

/-- Unfolding definition of `isCondorcetWinner`. -/
theorem isCondorcetWinner_def {m : ℕ} [NeZero m] {n : ℕ} (π : Fin n → Equiv.Perm (Fin m)) :
    isCondorcetWinner π ↔ isAlphaWinner (condorcetThreshold m) π := by
  rfl

@[simp, grind =]
theorem isCondorcetWinner_iff {m : ℕ} [NeZero m] {n : ℕ} {π : Fin n → Equiv.Perm (Fin m)} :
    isCondorcetWinner π ↔ isAlphaWinner (condorcetThreshold m) π := by
  rfl

/-- Classical decidability of `isCondorcetWinner π`. -/
noncomputable instance instDecidableIsCondorcetWinner {m : ℕ} [NeZero m] {n : ℕ}
    (π : Fin n → Equiv.Perm (Fin m)) :
    Decidable (isCondorcetWinner π) :=
  Classical.propDecidable _

namespace Culture

/-- Probability $\mathbb{P}(m\text{ is an }\bm{\alpha}\text{-winner})$ that target candidate $m$
is an $\bm{\alpha}$-winner among $n$ independent voters under culture $C$. -/
noncomputable def alphaWinnerProb {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (n : ℕ) : ℝ :=
  ∑ π ∈ Finset.univ.filter (fun π : Fin n → Equiv.Perm (Fin m) ↦ isAlphaWinner α π),
    C.profileProb n π

/-- Unfolding definition of `Culture.alphaWinnerProb`. -/
theorem alphaWinnerProb_def {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (n : ℕ) :
    C.alphaWinnerProb α n =
      ∑ π ∈ Finset.univ.filter (fun π : Fin n → Equiv.Perm (Fin m) ↦ isAlphaWinner α π),
        C.profileProb n π := by
  rfl

/-- Probability $\mathbb{P}(m\text{ is the Condorcet winner})$ that target candidate $m$ is the
Condorcet winner among $n$ independent voters under culture $C$. -/
noncomputable def condorcetWinnerProb {m : ℕ} [NeZero m] (C : Culture m) (n : ℕ) : ℝ :=
  C.alphaWinnerProb (condorcetThreshold m) n

/-- Unfolding definition of `Culture.condorcetWinnerProb`. -/
theorem condorcetWinnerProb_def {m : ℕ} [NeZero m] (C : Culture m) (n : ℕ) :
    C.condorcetWinnerProb n = C.alphaWinnerProb (condorcetThreshold m) n := by
  rfl

/-- Joint probability $\mathbb{P}(m \succ_{\bm{\alpha}} \mathcal{X} \land
m \preccurlyeq_{\bm{\alpha}} \mathcal{Y})$ that target candidate $m$ defeats every adversary in
$\mathcal{X}$ and fails to defeat every adversary in $\mathcal{Y}$ among $n$ voters. -/
noncomputable def mixedOutcomeProb {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (n : ℕ) (X Y : Finset (Fin (m - 1))) : ℝ :=
  ∑ π ∈ Finset.univ.filter (fun π : Fin n → Equiv.Perm (Fin m) ↦
    (∀ j ∈ X, winsAgainst α π j) ∧ (∀ j ∈ Y, losesOrTiesAgainst α π j)), C.profileProb n π

/-- Unfolding definition of `Culture.mixedOutcomeProb`. -/
theorem mixedOutcomeProb_def {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (n : ℕ) (X Y : Finset (Fin (m - 1))) :
    C.mixedOutcomeProb α n X Y =
      ∑ π ∈ Finset.univ.filter (fun π : Fin n → Equiv.Perm (Fin m) ↦
        (∀ j ∈ X, winsAgainst α π j) ∧ (∀ j ∈ Y, losesOrTiesAgainst α π j)),
        C.profileProb n π := by
  rfl

@[simp]
theorem mixedOutcomeProb_univ_empty {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (n : ℕ) :
    C.mixedOutcomeProb α n Finset.univ ∅ = C.alphaWinnerProb α n := by
  rw [mixedOutcomeProb_def, alphaWinnerProb_def]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext π
  simp [isAlphaWinner_iff]

/-- The complement rule: for any adversary $j \in \mathcal{X}$,
$\mathbb{P}(m \succ_{\bm{\alpha}} \mathcal{X} \land m \preccurlyeq_{\bm{\alpha}} \mathcal{Y}) =
\mathbb{P}(m \succ_{\bm{\alpha}} \mathcal{X} \setminus \{j\} \land
m \preccurlyeq_{\bm{\alpha}} \mathcal{Y}) -
\mathbb{P}(m \succ_{\bm{\alpha}} \mathcal{X} \setminus \{j\} \land
m \preccurlyeq_{\bm{\alpha}} \mathcal{Y} \cup \{j\})$. -/
theorem mixedOutcomeProb_eq_sub {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (n : ℕ) {X Y : Finset (Fin (m - 1))} {j : Fin (m - 1)} (hj : j ∈ X) :
    C.mixedOutcomeProb α n X Y =
      C.mixedOutcomeProb α n (X.erase j) Y -
        C.mixedOutcomeProb α n (X.erase j) (insert j Y) := by
  simp only [mixedOutcomeProb_def]
  let S := Finset.univ.filter (fun π : Fin n → Equiv.Perm (Fin m) ↦
    (∀ k ∈ X.erase j, winsAgainst α π k) ∧ (∀ k ∈ Y, losesOrTiesAgainst α π k))
  have hpos : Finset.univ.filter (fun π : Fin n → Equiv.Perm (Fin m) ↦
      (∀ k ∈ X, winsAgainst α π k) ∧ (∀ k ∈ Y, losesOrTiesAgainst α π k)) =
      S.filter (fun π ↦ winsAgainst α π j) := by
    ext π
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Finset.insert_erase hj, Finset.forall_mem_insert, Finset.insert_erase hj]
    tauto
  have hneg : Finset.univ.filter (fun π : Fin n → Equiv.Perm (Fin m) ↦
      (∀ k ∈ X.erase j, winsAgainst α π k) ∧ (∀ k ∈ insert j Y, losesOrTiesAgainst α π k)) =
      S.filter (fun π ↦ ¬ winsAgainst α π j) := by
    ext π
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert,
      not_winsAgainst_iff_losesOrTiesAgainst]
    tauto
  rw [hpos, hneg]
  have hpart := Finset.sum_filter_add_sum_filter_not S (fun π ↦ winsAgainst α π j) (C.profileProb n)
  linarith

end Culture

export Culture (alphaWinnerProb alphaWinnerProb_def condorcetWinnerProb condorcetWinnerProb_def
  mixedOutcomeProb mixedOutcomeProb_def mixedOutcomeProb_univ_empty mixedOutcomeProb_eq_sub)

/-! ### 3. Characteristic Polynomial $P(\bm{x})$ and Symbolic Method -/

/-- The $\{0, 1\}$-exponent multi-index $\bm{1}_{\mathcal{X}} \in \mathbb{N}^{d}$ of a subset
$\mathcal{X} \subseteq \{1, \dots, d\}$. -/
noncomputable def indicatorExponents {d : ℕ} (X : Finset (Fin d)) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j ↦ if j ∈ X then 1 else 0)

/-- Unfolding definition of `indicatorExponents`. -/
theorem indicatorExponents_def {d : ℕ} (X : Finset (Fin d)) :
    indicatorExponents X = Finsupp.equivFunOnFinite.symm (fun j ↦ if j ∈ X then 1 else 0) := by
  rfl

@[simp, grind =]
theorem indicatorExponents_apply {d : ℕ} (X : Finset (Fin d)) (j : Fin d) :
    indicatorExponents X j = if j ∈ X then 1 else 0 := by
  rfl

@[simp]
theorem indicatorExponents_inj {d : ℕ} {X Y : Finset (Fin d)} :
    indicatorExponents X = indicatorExponents Y ↔ X = Y := by
  constructor
  · intro h
    ext j
    have hj := congr_arg (fun f : Fin d →₀ ℕ ↦ f j) h
    simp only [indicatorExponents_apply] at hj
    by_cases hjX : j ∈ X <;> by_cases hjY : j ∈ Y <;> simp_all
  · rintro rfl
    rfl

/-- Multi-index threshold $\lceil \bm{\beta} n \rceil - \bm{1} \in \mathbb{N}^{m-1}$ governing
$\bm{\alpha}$-winner coefficient extraction. -/
noncomputable def alphaThresholdIndex {m : ℕ} (α : Fin (m - 1) → ℝ) (n : ℕ) :
    Fin (m - 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (fun j ↦ Int.toNat (⌈complementThreshold α j * (n : ℝ)⌉ - 1))

/-- Unfolding definition of `alphaThresholdIndex`. -/
theorem alphaThresholdIndex_def {m : ℕ} (α : Fin (m - 1) → ℝ) (n : ℕ) :
    alphaThresholdIndex α n =
      Finsupp.equivFunOnFinite.symm
        (fun j ↦ Int.toNat (⌈complementThreshold α j * (n : ℝ)⌉ - 1)) := by
  rfl

@[simp, grind =]
theorem alphaThresholdIndex_apply {m : ℕ} (α : Fin (m - 1) → ℝ) (n : ℕ) (j : Fin (m - 1)) :
    alphaThresholdIndex α n j = Int.toNat (⌈complementThreshold α j * (n : ℝ)⌉ - 1) := by
  rfl

/-- Finite product of multivariate monomials is the monomial of the sum of exponents and product of
coefficients. -/
private theorem prod_monomial {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (e : ι → (σ →₀ ℕ)) (a : ι → R) :
    (∏ i ∈ s, MvPolynomial.monomial (e i) (a i)) =
      MvPolynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, MvPolynomial.monomial_mul_monomial, Finset.sum_insert hi,
      Finset.prod_insert hi]

/-- Coefficient extraction of a multivariate formal power series multiplied by
$\prod_{j=1}^d (1 - z_j)^{-1}$ equals the cumulative sum of coefficients over the principal lower
set `Finset.Iic L`. -/
theorem coeff_divProdOneSub {d : ℕ} {R : Type*} [CommSemiring R]
    (B : MvPowerSeries (Fin d) R) (L : Fin d →₀ ℕ) :
    MvPowerSeries.coeff L B.divProdOneSub =
      ∑ l ∈ Finset.Iic L, MvPowerSeries.coeff l B := by
  rw [MvPowerSeries.divProdOneSub_def, MvPowerSeries.coeff_mul]
  simp only [MvPowerSeries.coeff_geomProdSeries, mul_one]
  refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [Finset.mem_Iic, ← hp]
    exact le_self_add
  · intro p₁ hp₁ p₂ hp₂ h1
    rw [Finset.mem_antidiagonal] at hp₁ hp₂
    refine Prod.ext h1 ?_
    have h2 : p₁.1 + p₁.2 = p₂.1 + p₂.2 := hp₁.trans hp₂.symm
    rw [h1] at h2
    exact add_left_cancel h2
  · intro l hl
    rw [Finset.mem_Iic] at hl
    refine ⟨(l, L - l), ?_, rfl⟩
    rw [Finset.mem_antidiagonal]
    ext j
    exact Nat.add_sub_of_le (hl j)

namespace Culture

/-- The characteristic polynomial
$P(\bm{x}) = \sum_{\mathcal{X} \subseteq \mathcal{A}} p_{\mathcal{X}} \prod_{j \in \mathcal{X}} x_j$
of a General Independent Culture $C$. -/
noncomputable def charPoly {m : ℕ} [NeZero m] (C : Culture m) :
    MvPolynomial (Fin (m - 1)) ℝ :=
  ∑ X : Finset (Fin (m - 1)), MvPolynomial.monomial (indicatorExponents X) (C.subsetProb X)

/-- Unfolding definition of `Culture.charPoly`. -/
theorem charPoly_def {m : ℕ} [NeZero m] (C : Culture m) :
    C.charPoly =
      ∑ X : Finset (Fin (m - 1)),
        MvPolynomial.monomial (indicatorExponents X) (C.subsetProb X) := by
  rfl

/-- The characteristic polynomial $P(\bm{x})$ viewed as a multivariate formal power series. -/
noncomputable def charSeries {m : ℕ} [NeZero m] (C : Culture m) :
    MvPowerSeries (Fin (m - 1)) ℝ :=
  (C.charPoly : MvPowerSeries (Fin (m - 1)) ℝ)

/-- Unfolding definition of `Culture.charSeries`. -/
theorem charSeries_def {m : ℕ} [NeZero m] (C : Culture m) :
    C.charSeries = (C.charPoly : MvPowerSeries (Fin (m - 1)) ℝ) := by
  rfl

/-- Extracting the coefficient of $\prod_{j \in \mathcal{X}} x_j$ from $P(\bm{x})$ recovers the
subset probability $p_{\mathcal{X}}$. -/
@[simp]
theorem coeff_charPoly_indicatorExponents {m : ℕ} [NeZero m] (C : Culture m)
    (X : Finset (Fin (m - 1))) :
    C.charPoly.coeff (indicatorExponents X) = C.subsetProb X := by
  rw [charPoly_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, indicatorExponents_inj]
  simp

/-- Every coefficient of the characteristic polynomial $P(\bm{x})$ is non-negative. -/
theorem coeff_charPoly_nonneg {m : ℕ} [NeZero m] (C : Culture m)
    (l : Fin (m - 1) →₀ ℕ) :
    0 ≤ C.charPoly.coeff l := by
  rw [charPoly_def, MvPolynomial.coeff_sum]
  refine Finset.sum_nonneg fun X _ ↦ ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact C.subsetProb_nonneg X
  · exact le_rfl

/-- The characteristic formal power series `C.charSeries` has non-negative coefficients. -/
instance instHasNonnegCoeffsCharSeries {m : ℕ} [NeZero m] (C : Culture m) :
    C.charSeries.HasNonnegCoeffs where
  coeff_nonneg l := by
    rw [charSeries_def, MvPolynomial.coeff_coe]
    exact C.coeff_charPoly_nonneg l

/-- Evaluating the characteristic polynomial $P(\bm{x})$ at $\bm{1} = (1, \dots, 1)$ gives
$P(\bm{1}) = 1$. -/
@[simp]
theorem eval_one_charPoly {m : ℕ} [NeZero m] (C : Culture m) :
    MvPolynomial.eval (fun _ ↦ 1) C.charPoly = 1 := by
  rw [charPoly_def, map_sum]
  simp only [MvPolynomial.eval_monomial, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
  exact C.sum_subsetProb_eq_one

/-- Ranking-level expansion of the characteristic polynomial:
$P(\bm{x}) = \sum_{r \in S_m} p_r \prod_{j \in \mathrm{adversariesAbove}(r)} x_j$. -/
theorem charPoly_eq_sum_ranking {m : ℕ} [NeZero m] (C : Culture m) :
    C.charPoly =
      ∑ r : Equiv.Perm (Fin m),
        MvPolynomial.monomial (indicatorExponents (adversariesAbove r)) (C.prob r) := by
  rw [charPoly_def]
  simp only [subsetProb_def, map_sum]
  have hcongr :
      (∑ X : Finset (Fin (m - 1)),
        ∑ r ∈ Finset.univ.filter (fun r ↦ adversariesAbove r = X),
          (MvPolynomial.monomial (indicatorExponents X)) (C.prob r)) =
      ∑ X : Finset (Fin (m - 1)),
        ∑ r ∈ Finset.univ.filter (fun r ↦ adversariesAbove r = X),
          (MvPolynomial.monomial (indicatorExponents (adversariesAbove r))) (C.prob r) := by
    refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_filter] at hr
    rw [hr.2]
  rw [hcongr, Finset.sum_fiberwise Finset.univ adversariesAbove
    (fun r ↦ MvPolynomial.monomial (indicatorExponents (adversariesAbove r)) (C.prob r))]

/-- The coefficient $[\bm{x}^{\bm{\ell}}] P(\bm{x})^n$ equals the total probability of all
$n$-voter profiles in which each adversary $j$ is preferred to target candidate $m$ by
$\ell_j$ voters. -/
theorem coeff_charPoly_pow_eq_profileProb {m : ℕ} [NeZero m] (C : Culture m)
    (n : ℕ) (l : Fin (m - 1) →₀ ℕ) :
    (C.charPoly ^ n).coeff l =
      ∑ π ∈ Finset.univ.filter (fun π : Fin n → Equiv.Perm (Fin m) ↦
        ∀ j : Fin (m - 1), votersPreferringAdversary π j = l j), C.profileProb n π := by
  have hpow : C.charPoly ^ n =
      ∑ π : Fin n → Equiv.Perm (Fin m),
        MvPolynomial.monomial
          (∑ i : Fin n, indicatorExponents (adversariesAbove (π i)))
          (C.profileProb n π) := by
    have hconst : C.charPoly ^ n = ∏ _i : Fin n, C.charPoly := by
      rw [Finset.prod_const, Finset.card_fin]
    rw [hconst]
    simp_rw [C.charPoly_eq_sum_ranking]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    exact prod_monomial Finset.univ
      (fun i : Fin n ↦ indicatorExponents (adversariesAbove (π i)))
      (fun i : Fin n ↦ C.prob (π i))
  rw [hpow, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hexp : ∀ π : Fin n → Equiv.Perm (Fin m),
      (∑ i : Fin n, indicatorExponents (adversariesAbove (π i))) = l ↔
        ∀ j : Fin (m - 1), votersPreferringAdversary π j = l j := by
    intro π
    rw [Finsupp.ext_iff]
    refine forall_congr' fun j ↦ ?_
    simp only [Finset.sum_apply', indicatorExponents_apply, mem_adversariesAbove_iff]
    rw [votersPreferringAdversary_def, Finset.card_filter]
  simp_rw [hexp]
  rw [Finset.sum_filter]

/-- Symbolic-method coefficient extraction for $\bm{\alpha}$-winner probability: for
$\bm{\alpha} \in (0, 1)^{m-1}$ and $n \ge 1$,
$\mathbb{P}(m\text{ is an }\bm{\alpha}\text{-winner}) =
\sum_{\bm{\ell} \le \lceil \bm{\beta} n \rceil - \bm{1}} [\bm{x}^{\bm{\ell}}] P(\bm{x})^n$. -/
theorem alphaWinnerProb_eq_sum_coeff_charPoly_pow {m : ℕ} [NeZero m] (C : Culture m)
    {α : Fin (m - 1) → ℝ} (hα : ∀ j, α j ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    C.alphaWinnerProb α n =
      ∑ l ∈ Finset.Iic (alphaThresholdIndex α n), (C.charPoly ^ n).coeff l := by
  let profExp : (Fin n → Equiv.Perm (Fin m)) → (Fin (m - 1) →₀ ℕ) :=
    fun π ↦ Finsupp.equivFunOnFinite.symm (fun j ↦ votersPreferringAdversary π j)
  have hcoeff : ∀ l : Fin (m - 1) →₀ ℕ,
      (C.charPoly ^ n).coeff l =
        ∑ π ∈ Finset.univ.filter (fun π ↦ profExp π = l), C.profileProb n π := by
    intro l
    rw [C.coeff_charPoly_pow_eq_profileProb]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext π
    simp [profExp, Finsupp.ext_iff]
  simp_rw [hcoeff]
  rw [← Finset.sum_biUnion]
  · rw [alphaWinnerProb_def]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_eq_right', isAlphaWinner_iff, Finsupp.le_def]
    refine forall_congr' fun j ↦ ?_
    have hβ : 0 < complementThreshold α j * (n : ℝ) := by
      rw [complementThreshold_apply]
      have h1 : α j < 1 := (hα j).2
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
      exact mul_pos (sub_pos.mpr h1) hn'
    rw [winsAgainst_iff_votersPreferringAdversary_le α π j hβ]
    rfl
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro π _ h1 h2
    exact hne (h1.symm.trans h2)

/-- Formal power series coefficient extraction for $\bm{\alpha}$-winner probability
(`\label{eq_alpha-winner-coeff-extraction}` and `\label{eq_coeff-extraction-lower-than-L}`):
for $\bm{\alpha} \in (0, 1)^{m-1}$ and $n \ge 1$,
$\mathbb{P}(m\text{ is an }\bm{\alpha}\text{-winner}) =
[\bm{x}^{\lceil \bm{\beta} n \rceil - \bm{1}}] \frac{P(\bm{x})^n}{\prod_{j=1}^{m-1} (1 - x_j)}$. -/
theorem alphaWinnerProb_eq_coeff_divProdOneSub {m : ℕ} [NeZero m] (C : Culture m)
    {α : Fin (m - 1) → ℝ} (hα : ∀ j, α j ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    C.alphaWinnerProb α n =
      MvPowerSeries.coeff (alphaThresholdIndex α n) (C.charSeries ^ n).divProdOneSub := by
  rw [C.alphaWinnerProb_eq_sum_coeff_charPoly_pow hα hn, coeff_divProdOneSub]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [charSeries_def, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]

end Culture

export Culture (charPoly charPoly_def charSeries charSeries_def coeff_charPoly_indicatorExponents
  coeff_charPoly_nonneg instHasNonnegCoeffsCharSeries eval_one_charPoly charPoly_eq_sum_ranking
  coeff_charPoly_pow_eq_profileProb alphaWinnerProb_eq_sum_coeff_charPoly_pow
  alphaWinnerProb_eq_coeff_divProdOneSub)

/-! ### 4. Impartial Culture and Mallows Models $\mathcal{M}_{m\text{ last}}$ and
$\mathcal{M}_{m\text{ first}}$ -/

/-- The Impartial Culture over $m$ candidates, assigning equal probability $1 / m!$ to every
ranking $r \in S_m$. -/
noncomputable def impartialCulture (m : ℕ) : Culture m where
  prob _ := 1 / (Nat.factorial m : ℝ)
  prob_nonneg _ := by positivity
  sum_prob := by
    simp [Fintype.card_perm, Fintype.card_fin, Nat.factorial_ne_zero]

/-- Unfolding definition of `impartialCulture.prob`. -/
@[simp, grind =]
theorem impartialCulture_prob (m : ℕ) (r : Equiv.Perm (Fin m)) :
    (impartialCulture m).prob r = 1 / (Nat.factorial m : ℝ) := by
  rfl

/-- The Impartial Culture is generic ($p_r = 1 / m! > 0$ for every ranking $r$). -/
instance instIsGenericImpartialCulture (m : ℕ) : (impartialCulture m).IsGeneric where
  prob_pos _ := by
    rw [impartialCulture_prob]
    positivity

/-- The Kendall-tau distance $d(r, r_0)$ between two rankings $r, r_0 \in S_m$, defined as the
number of candidate pairs $(a, b)$ with $a < b$ on whose relative order $r$ and $r_0$ disagree. -/
def kendallTauDist {m : ℕ} (r r₀ : Equiv.Perm (Fin m)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ (r p.1 < r p.2 ↔ r₀ p.2 < r₀ p.1))).card

/-- Unfolding definition of `kendallTauDist`. -/
theorem kendallTauDist_def {m : ℕ} (r r₀ : Equiv.Perm (Fin m)) :
    kendallTauDist r r₀ =
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ (r p.1 < r p.2 ↔ r₀ p.2 < r₀ p.1))).card := by
  rfl

@[simp]
theorem kendallTauDist_self {m : ℕ} (r : Equiv.Perm (Fin m)) :
    kendallTauDist r r = 0 := by
  rw [kendallTauDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨hp, hiff⟩
  by_cases hlt : r p.1 < r p.2
  · exact lt_asymm hlt (hiff.mp hlt)
  · have hne : r p.1 ≠ r p.2 := fun h ↦ hp.ne (r.injective h)
    have hgt : r p.2 < r p.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    exact hlt (hiff.mpr hgt)

/-- Normalization constant $\gamma = (\sum_{r \in S_m} e^{-\rho d(r, r_0)})^{-1}$ of the Mallows
model with reference ranking $r_0$ and concentration parameter $\rho$. -/
noncomputable def mallowsNormConst {m : ℕ} (r₀ : Equiv.Perm (Fin m)) (ρ : ℝ) : ℝ :=
  (∑ r : Equiv.Perm (Fin m), Real.exp (-ρ * (kendallTauDist r r₀ : ℝ)))⁻¹

/-- Unfolding definition of `mallowsNormConst`. -/
theorem mallowsNormConst_def {m : ℕ} (r₀ : Equiv.Perm (Fin m)) (ρ : ℝ) :
    mallowsNormConst r₀ ρ =
      (∑ r : Equiv.Perm (Fin m), Real.exp (-ρ * (kendallTauDist r r₀ : ℝ)))⁻¹ := by
  rfl

/-- The Mallows normalization constant $\gamma$ is strictly positive. -/
theorem mallowsNormConst_pos {m : ℕ} (r₀ : Equiv.Perm (Fin m)) (ρ : ℝ) :
    0 < mallowsNormConst r₀ ρ := by
  rw [mallowsNormConst_def, inv_pos]
  exact Finset.sum_pos (fun r _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- The Mallows culture with reference ranking $r_0$ and concentration parameter $\rho$, assigning
probability $p_r = \gamma e^{-\rho d(r, r_0)}$ to each ranking $r \in S_m$. -/
noncomputable def mallowsCulture {m : ℕ} (r₀ : Equiv.Perm (Fin m)) (ρ : ℝ) : Culture m where
  prob r := mallowsNormConst r₀ ρ * Real.exp (-ρ * (kendallTauDist r r₀ : ℝ))
  prob_nonneg _ := mul_nonneg (mallowsNormConst_pos r₀ ρ).le (Real.exp_pos _).le
  sum_prob := by
    rw [← Finset.mul_sum, mallowsNormConst_def,
      inv_mul_cancel₀ (inv_pos.mp (mallowsNormConst_pos r₀ ρ)).ne']

@[simp, grind =]
theorem mallowsCulture_prob {m : ℕ} (r₀ : Equiv.Perm (Fin m)) (ρ : ℝ)
    (r : Equiv.Perm (Fin m)) :
    (mallowsCulture r₀ ρ).prob r =
      mallowsNormConst r₀ ρ * Real.exp (-ρ * (kendallTauDist r r₀ : ℝ)) := by
  rfl

/-- Every Mallows culture is generic ($p_r > 0$ for all rankings $r$). -/
instance instIsGenericMallowsCulture {m : ℕ} (r₀ : Equiv.Perm (Fin m)) (ρ : ℝ) :
    (mallowsCulture r₀ ρ).IsGeneric where
  prob_pos _ := mul_pos (mallowsNormConst_pos r₀ ρ) (Real.exp_pos _)

/-- The order-reversing reference ranking $(m, m - 1, \dots, 1)$ placing candidate $m$ first
(at rank position $0$). -/
def reverseRanking (m : ℕ) : Equiv.Perm (Fin m) :=
  Fin.revPerm

/-- Unfolding definition of `reverseRanking`. -/
theorem reverseRanking_def (m : ℕ) :
    reverseRanking m = Fin.revPerm := by
  rfl

@[simp, grind =]
theorem reverseRanking_apply {m : ℕ} (c : Fin m) :
    reverseRanking m c = Fin.rev c := by
  rfl

/-- The Mallows culture $\mathcal{M}_{m\text{ last}}$ with reference ranking $(1, \dots, m)$
placing target candidate $m$ last. -/
noncomputable def mallowsLastCulture (m : ℕ) (ρ : ℝ) : Culture m :=
  mallowsCulture 1 ρ

/-- Unfolding definition of `mallowsLastCulture`. -/
theorem mallowsLastCulture_def (m : ℕ) (ρ : ℝ) :
    mallowsLastCulture m ρ = mallowsCulture 1 ρ := by
  rfl

/-- The Mallows culture $\mathcal{M}_{m\text{ last}}$ is generic. -/
instance instIsGenericMallowsLastCulture (m : ℕ) (ρ : ℝ) :
    (mallowsLastCulture m ρ).IsGeneric :=
  instIsGenericMallowsCulture 1 ρ

/-- The Mallows culture $\mathcal{M}_{m\text{ first}}$ with reference ranking $(m, \dots, 1)$
placing target candidate $m$ first. -/
noncomputable def mallowsFirstCulture (m : ℕ) (ρ : ℝ) : Culture m :=
  mallowsCulture Fin.revPerm ρ

/-- Unfolding definition of `mallowsFirstCulture`. -/
theorem mallowsFirstCulture_def (m : ℕ) (ρ : ℝ) :
    mallowsFirstCulture m ρ = mallowsCulture Fin.revPerm ρ := by
  rfl

/-- The Mallows culture $\mathcal{M}_{m\text{ first}}$ is generic. -/
instance instIsGenericMallowsFirstCulture (m : ℕ) (ρ : ℝ) :
    (mallowsFirstCulture m ρ).IsGeneric :=
  instIsGenericMallowsCulture Fin.revPerm ρ

end Papers.arxiv_2505_06028

end
