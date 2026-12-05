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
public import PaperLib.Combinatorics.Analytic.Multivariate.GaussianIntegrals
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2505_06028.Defs
public import Papers.arxiv_2505_06028.SaddlePointExistence
public import Papers.arxiv_2505_06028.SaddlePointGIC
public import Papers.arxiv_2505_06028.SingularityLargePowers

import PaperLib.Combinatorics.Analytic.Multivariate.CumulantSmoothness
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.Jacobian
import Papers.arxiv_2505_06028.SingularityContour

/-!
# Asymptotic Probability of $\bm{\alpha}$-Winners under GIC (`arXiv:2505.06028`)

Formalization of Sections 4.1, 5.1, 6.1, and 7.1 and Appendix B.2 of Emma Caizergues,
François Durand, Marc Noy, Élie de Panafieu, and Vlady Ravelomanana, *Probability of a Condorcet
Winner for Large Electorates: An Analytic Combinatorics Approach* (`arXiv:2505.06028v1`):

- Weak $\bm{\alpha}$-winners and weak Condorcet winners (`isWeakAlphaWinner`,
  `weakAlphaWinnerProb`, `weakAlphaWinnerProb_eq_coeff_divProdOneSub`).
- Theorem 6 and Theorem 1: asymptotic
  equivalences for $\mathbb{P}(m\text{ is an }\bm{\alpha}\text{-winner})$ (and weak variants) in
  the mixed ($\zeta_j \le 1$) and subcritical ($\zeta_j < 1$) regimes, together with exponential
  decay to $0$ whenever at least one coordinate is subcritical.
- Theorem 3 and Appendix B.2: limiting
  orthant Gaussian probability when $\bm{\zeta} = \bm{1}$ ($\bm{\tau} = \bm{0}$), the simplified
  Hessian $\mathcal{H}_K(\bm{0})$, and equivalence with the Niemi--Weisberg /
  Krishnamoorthy--Raghavarao pairwise correlation matrix $R_m$.
- Theorem 8 and iterative supercriticality reduction: asymptotic
  equivalence for $\mathbb{P}(m \succ_{\bm{\alpha}} \mathcal{X} \land
  m \preccurlyeq_{\bm{\alpha}} \mathcal{Y})$ via `activeTransformedCharSeries`, and finite
  signed-sum asymptotic decomposition of `alphaWinnerProb` for arbitrary generic cultures.

## Source correspondence

- `arxiv.tex`:
  - Section 3.1 (lines 569–571) & Section 4.2 (lines 979–981): `isWeakAlphaWinner`,
    `weakAlphaThresholdIndex`, `Culture.weakAlphaWinnerProb`,
    `Culture.weakAlphaWinnerProb_eq_coeff_divProdOneSub`.
  - Section 4.1 (`\label{th_subcritical}`, lines 743–750):
    `Culture.alphaWinnerProb_isEquivalent_of_saddlePoint_lt_one`,
    `Culture.evalReal_div_prod_rpow_lt_one_of_saddlePoint_lt_one`,
    `Culture.tendsto_alphaWinnerProb_zero_of_saddlePoint_lt_one`.
  - Section 5.1 (`\label{th_critical}`, lines 1088–1106) & Appendix B.2
    (`\label{sec_link-matrices}`, lines 4481–4527):
    `Culture.alphaWinnerProb_tendsto_of_saddlePoint_eq_one`,
    `Culture.cumulantHessian_eq_of_saddlePoint_eq_one`,
    `Culture.gaussianOrthantIntegral_pairwiseCorrelationMatrix_eq`,
    `Culture.alphaWinnerProb_tendsto_pairwiseCorrelationMatrix_of_saddlePoint_eq_one`.
  - Section 6.1 (`\label{th_mixed-case}`, lines 1193–1210):
    `Culture.alphaWinnerProb_isEquivalent_of_saddlePoint_le_one`,
    `Culture.tendsto_alphaWinnerProb_zero_of_exists_saddlePoint_lt_one`.
  - Section 7.1 (`\label{th_proba-X-Y}`, lines 1375–1393):
    `Culture.mixedOutcomeProb_isEquivalent`, `Culture.mixedOutcomeAsymp`,
    `Culture.exists_subcritical_signed_sum_alphaWinnerProb_isEquivalent`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06028

open Asymptotics Filter MeasureTheory MvPowerSeries
open scoped Matrix Topology

/-! ### 1. Weak $\bm{\alpha}$-Winners, Threshold Indices, and Error Bounds -/

/-- Predicate asserting that target candidate $m$ is a weak $\bm{\alpha}$-winner in profile $\pi$,
preferred to every adversary $j \in \mathcal{A}$ by at least $\alpha_j n$ voters. -/
def isWeakAlphaWinner {m : ℕ} [NeZero m] (α : Fin (m - 1) → ℝ) {n : ℕ}
    (π : Fin n → Equiv.Perm (Fin m)) : Prop :=
  ∀ j : Fin (m - 1), α j * (n : ℝ) ≤ (votersPreferringTarget π j : ℝ)

/-- Unfolding definition of `isWeakAlphaWinner`. -/
theorem isWeakAlphaWinner_def {m : ℕ} [NeZero m] (α : Fin (m - 1) → ℝ) {n : ℕ}
    (π : Fin n → Equiv.Perm (Fin m)) :
    isWeakAlphaWinner α π ↔
      ∀ j : Fin (m - 1), α j * (n : ℝ) ≤ (votersPreferringTarget π j : ℝ) := by
  rfl

@[simp, grind =]
theorem isWeakAlphaWinner_iff {m : ℕ} [NeZero m] {α : Fin (m - 1) → ℝ} {n : ℕ}
    {π : Fin n → Equiv.Perm (Fin m)} :
    isWeakAlphaWinner α π ↔
      ∀ j : Fin (m - 1), α j * (n : ℝ) ≤ (votersPreferringTarget π j : ℝ) := by
  rfl

/-- Classical decidability of `isWeakAlphaWinner α π`. -/
noncomputable instance instDecidableIsWeakAlphaWinner {m : ℕ} [NeZero m]
    (α : Fin (m - 1) → ℝ) {n : ℕ} (π : Fin n → Equiv.Perm (Fin m)) :
    Decidable (isWeakAlphaWinner α π) :=
  Classical.propDecidable _

/-- Predicate asserting that target candidate $m$ is a weak Condorcet winner in profile $\pi$. -/
def isWeakCondorcetWinner {m : ℕ} [NeZero m] {n : ℕ}
    (π : Fin n → Equiv.Perm (Fin m)) : Prop :=
  isWeakAlphaWinner (condorcetThreshold m) π

/-- Unfolding definition of `isWeakCondorcetWinner`. -/
theorem isWeakCondorcetWinner_def {m : ℕ} [NeZero m] {n : ℕ} (π : Fin n → Equiv.Perm (Fin m)) :
    isWeakCondorcetWinner π ↔ isWeakAlphaWinner (condorcetThreshold m) π := by
  rfl

@[simp, grind =]
theorem isWeakCondorcetWinner_iff {m : ℕ} [NeZero m] {n : ℕ} {π : Fin n → Equiv.Perm (Fin m)} :
    isWeakCondorcetWinner π ↔ isWeakAlphaWinner (condorcetThreshold m) π := by
  rfl

/-- Classical decidability of `isWeakCondorcetWinner π`. -/
noncomputable instance instDecidableIsWeakCondorcetWinner {m : ℕ} [NeZero m] {n : ℕ}
    (π : Fin n → Equiv.Perm (Fin m)) :
    Decidable (isWeakCondorcetWinner π) :=
  Classical.propDecidable _

/-- Multi-index threshold $\lfloor \bm{\beta} n \rfloor \in \mathbb{N}^{m-1}$ governing weak
$\bm{\alpha}$-winner coefficient extraction (`arxiv.tex`, lines 569–571). -/
noncomputable def weakAlphaThresholdIndex {m : ℕ} (α : Fin (m - 1) → ℝ) (n : ℕ) :
    Fin (m - 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j ↦ Int.toNat ⌊complementThreshold α j * (n : ℝ)⌋)

/-- Unfolding definition of `weakAlphaThresholdIndex`. -/
theorem weakAlphaThresholdIndex_def {m : ℕ} (α : Fin (m - 1) → ℝ) (n : ℕ) :
    weakAlphaThresholdIndex α n =
      Finsupp.equivFunOnFinite.symm (fun j ↦ Int.toNat ⌊complementThreshold α j * (n : ℝ)⌋) := by
  rfl

@[simp, grind =]
theorem weakAlphaThresholdIndex_apply {m : ℕ} (α : Fin (m - 1) → ℝ) (n : ℕ) (j : Fin (m - 1)) :
    weakAlphaThresholdIndex α n j = Int.toNat ⌊complementThreshold α j * (n : ℝ)⌋ := by
  rfl

/-- Characterization of `isWeakAlphaWinner` via `votersPreferringAdversary` and
`weakAlphaThresholdIndex`. -/
theorem isWeakAlphaWinner_iff_votersPreferringAdversary_le {m : ℕ} [NeZero m]
    {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ≤ 1) {n : ℕ}
    (π : Fin n → Equiv.Perm (Fin m)) :
    isWeakAlphaWinner α π ↔
      ∀ j : Fin (m - 1), votersPreferringAdversary π j ≤ weakAlphaThresholdIndex α n j := by
  rw [isWeakAlphaWinner_iff]
  refine forall_congr' fun j ↦ ?_
  have hsum : (votersPreferringTarget π j : ℝ) + (votersPreferringAdversary π j : ℝ) = (n : ℝ) := by
    exact_mod_cast votersPreferringTarget_add_votersPreferringAdversary π j
  have hle_real : α j * (n : ℝ) ≤ (votersPreferringTarget π j : ℝ) ↔
      ((votersPreferringAdversary π j : ℕ) : ℝ) ≤ complementThreshold α j * (n : ℝ) := by
    rw [complementThreshold_apply]
    constructor <;> intro h <;> linarith
  have hnonneg : 0 ≤ ⌊complementThreshold α j * (n : ℝ)⌋ := by
    rw [complementThreshold_apply]
    exact Int.floor_nonneg.mpr (mul_nonneg (sub_nonneg.mpr (hα j)) (Nat.cast_nonneg n))
  rw [hle_real, weakAlphaThresholdIndex_apply]
  constructor <;> intro h
  · exact (Int.le_toNat hnonneg).mpr (Int.le_floor.mpr (by exact_mod_cast h))
  · exact_mod_cast Int.le_floor.mp ((Int.le_toNat hnonneg).mp h)

namespace Culture

/-- Probability that target candidate $m$ is a weak $\bm{\alpha}$-winner among $n$ independent
voters under culture $C$. -/
noncomputable def weakAlphaWinnerProb {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (n : ℕ) : ℝ :=
  ∑ π ∈ Finset.univ.filter (fun π : Fin n → Equiv.Perm (Fin m) ↦ isWeakAlphaWinner α π),
    C.profileProb n π

/-- Unfolding definition of `Culture.weakAlphaWinnerProb`. -/
theorem weakAlphaWinnerProb_def {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (n : ℕ) :
    C.weakAlphaWinnerProb α n =
      ∑ π ∈ Finset.univ.filter (fun π : Fin n → Equiv.Perm (Fin m) ↦ isWeakAlphaWinner α π),
        C.profileProb n π := by
  rfl

/-- Probability that target candidate $m$ is a weak Condorcet winner among $n$ voters under $C$. -/
noncomputable def weakCondorcetWinnerProb {m : ℕ} [NeZero m] (C : Culture m) (n : ℕ) : ℝ :=
  C.weakAlphaWinnerProb (condorcetThreshold m) n

/-- Unfolding definition of `Culture.weakCondorcetWinnerProb`. -/
theorem weakCondorcetWinnerProb_def {m : ℕ} [NeZero m] (C : Culture m) (n : ℕ) :
    C.weakCondorcetWinnerProb n = C.weakAlphaWinnerProb (condorcetThreshold m) n := by
  rfl

/-- Symbolic-method coefficient sum for weak $\bm{\alpha}$-winner probability (`arxiv.tex`,
lines 569–571). -/
theorem weakAlphaWinnerProb_eq_sum_coeff_charPoly_pow {m : ℕ} [NeZero m] (C : Culture m)
    {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ≤ 1) (n : ℕ) :
    C.weakAlphaWinnerProb α n =
      ∑ l ∈ Finset.Iic (weakAlphaThresholdIndex α n), (C.charPoly ^ n).coeff l := by
  classical
  let profExp : (Fin n → Equiv.Perm (Fin m)) → (Fin (m - 1) →₀ ℕ) :=
    fun π ↦ Finsupp.equivFunOnFinite.symm (fun j ↦ votersPreferringAdversary π j)
  have hcoeff : ∀ l : Fin (m - 1) →₀ ℕ,
      (C.charPoly ^ n).coeff l =
        ∑ π ∈ Finset.univ.filter (fun π ↦ profExp π = l), C.profileProb n π := fun l ↦ by
    rw [C.coeff_charPoly_pow_eq_profileProb]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext π
    simp [profExp, Finsupp.ext_iff]
  simp_rw [hcoeff]
  rw [← Finset.sum_biUnion]
  · rw [weakAlphaWinnerProb_def]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_eq_right', Finsupp.le_def]
    change isWeakAlphaWinner α π ↔
      ∀ j : Fin (m - 1), votersPreferringAdversary π j ≤ weakAlphaThresholdIndex α n j
    exact isWeakAlphaWinner_iff_votersPreferringAdversary_le hα π
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro π _ h1 h2
    exact hne (h1.symm.trans h2)

/-- Formal power series coefficient extraction for weak $\bm{\alpha}$-winner probability
(`arxiv.tex`, lines 569–571): replacing $\lceil \bm{\beta} n \rceil - \bm{1}$ with
$\lfloor \bm{\beta} n \rfloor$. -/
theorem weakAlphaWinnerProb_eq_coeff_divProdOneSub {m : ℕ} [NeZero m] (C : Culture m)
    {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ≤ 1) (n : ℕ) :
    C.weakAlphaWinnerProb α n =
      MvPowerSeries.coeff (weakAlphaThresholdIndex α n) (C.charSeries ^ n).divProdOneSub := by
  rw [C.weakAlphaWinnerProb_eq_sum_coeff_charPoly_pow hα n, coeff_divProdOneSub]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [charSeries_def, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]

end Culture

export Culture (weakAlphaWinnerProb weakAlphaWinnerProb_def weakCondorcetWinnerProb
  weakCondorcetWinnerProb_def weakAlphaWinnerProb_eq_sum_coeff_charPoly_pow
  weakAlphaWinnerProb_eq_coeff_divProdOneSub)

private lemma isBigO_ceil_sub_one_sub {x : ℕ → ℝ} (hx : ∀ᶠ n : ℕ in atTop, 0 < x n) :
    (fun n : ℕ ↦ (Int.toNat (⌈x n⌉ - 1) : ℝ) - x n) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [hx] with n hxn
  have hceil_pos : 0 < ⌈x n⌉ := Int.ceil_pos.mpr hxn
  have hcast : (Int.toNat (⌈x n⌉ - 1) : ℝ) = (⌈x n⌉ : ℝ) - 1 := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hcast, Real.rpow_zero, norm_one, mul_one, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [Int.le_ceil (x n)], by linarith [Int.ceil_lt_add_one (x n)]⟩

private lemma isBigO_floor_sub {x : ℕ → ℝ} (hx : ∀ᶠ n : ℕ in atTop, 0 ≤ x n) :
    (fun n : ℕ ↦ (Int.toNat ⌊x n⌋ : ℝ) - x n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [hx] with n hxn
  have hcast : (Int.toNat ⌊x n⌋ : ℝ) = (⌊x n⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hxn)
  rw [hcast, Real.rpow_zero, norm_one, mul_one, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [Int.lt_floor_add_one (x n)], by linarith [Int.floor_le (x n)]⟩

private lemma isBigO_alphaThresholdIndex {m : ℕ} (α : Fin (m - 1) → ℝ)
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1) (j : Fin (m - 1)) :
    (fun n : ℕ ↦ (alphaThresholdIndex α n j : ℝ) - complementThreshold α j * (n : ℝ))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ)) := by
  simp only [alphaThresholdIndex_apply]
  exact isBigO_ceil_sub_one_sub ((eventually_ge_atTop 1).mono fun n hn ↦
    mul_pos (by rw [complementThreshold_apply]; linarith [(hα j).2]) (by exact_mod_cast hn))

private lemma isBigO_weakAlphaThresholdIndex {m : ℕ} (α : Fin (m - 1) → ℝ)
    (hα : ∀ j : Fin (m - 1), α j ≤ 1) (j : Fin (m - 1)) :
    (fun n : ℕ ↦ (weakAlphaThresholdIndex α n j : ℝ) - complementThreshold α j * (n : ℝ))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ)) := by
  simp only [weakAlphaThresholdIndex_apply]
  exact isBigO_floor_sub (Eventually.of_forall fun n ↦
    mul_nonneg (by rw [complementThreshold_apply]; linarith [hα j]) (Nat.cast_nonneg n))

private lemma isBigO_activeMixedThresholdIndex {m : ℕ} {X Y : Finset (Fin (m - 1))}
    (hXY : Disjoint X Y) {α : Fin (m - 1) → ℝ} (hα : ∀ k, α k ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin (X ∪ Y).card) :
    (fun n : ℕ ↦ (activeMixedThresholdIndex α X Y n i : ℝ) -
      transformedThreshold α X Y (activeCandOrderIso X Y i).1 * (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ)) := by
  set k := activeCandOrderIso X Y i
  rcases Finset.mem_union.mp k.2 with hkX | hkY
  · have hfun : (fun n : ℕ ↦ (activeMixedThresholdIndex α X Y n i : ℝ) -
        transformedThreshold α X Y k.1 * (n : ℝ)) =
        fun n : ℕ ↦ (Int.toNat (⌈complementThreshold α k.1 * (n : ℝ)⌉ - 1) : ℝ) -
          complementThreshold α k.1 * (n : ℝ) := by
      ext n
      simp only [activeMixedThresholdIndex_apply, transformedThreshold_apply,
        show (activeCandOrderIso X Y i).1 ∈ X from hkX, ↓reduceIte, hkX]; rfl
    rw [hfun]
    exact isBigO_ceil_sub_one_sub ((eventually_ge_atTop 1).mono fun n hn ↦
      mul_pos (by rw [complementThreshold_apply]; linarith [(hα k.1).2]) (by exact_mod_cast hn))
  · have hkX : k.1 ∉ X := Finset.disjoint_right.mp hXY hkY
    have hfun : (fun n : ℕ ↦ (activeMixedThresholdIndex α X Y n i : ℝ) -
        transformedThreshold α X Y k.1 * (n : ℝ)) =
        fun n : ℕ ↦ (Int.toNat ⌊α k.1 * (n : ℝ)⌋ : ℝ) - α k.1 * (n : ℝ) := by
      ext n
      simp only [activeMixedThresholdIndex_apply, transformedThreshold_apply,
        show (activeCandOrderIso X Y i).1 ∉ X from hkX, ↓reduceIte, hkX, hkY]; rfl
    rw [hfun]
    exact isBigO_floor_sub (Eventually.of_forall fun n ↦
      mul_nonneg (hα k.1).1.le (Nat.cast_nonneg n))

/-! ### 2. Mixed Case and Subcritical Case (Theorems 6 and 1) -/

namespace Culture

private lemma coeff_divProdOneSub_isEquivalent_of_saddlePoint_le_one {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ∀ j : Fin (m - 1), C.saddlePoint α j ≤ 1)
    {κ : ℕ → Fin (m - 1) →₀ ℕ}
    (hκ : ∀ j : Fin (m - 1),
      (fun n : ℕ ↦ (κ n j : ℝ) - complementThreshold α j * (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ))) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ MvPowerSeries.coeff (κ n) (C.charSeries ^ n).divProdOneSub)
      (fun n : ℕ ↦
        (C.charSeries.evalReal (C.saddlePoint α) ^ n /
          ∏ j ∈ MvPowerSeries.subcriticalSet (C.logSaddlePoint α),
            ((1 - C.saddlePoint α j) * C.saddlePoint α j ^ (κ n j))) *
        (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) *
          (n : ℝ) ^ (MvPowerSeries.subcriticalSet (C.logSaddlePoint α)).card *
          (C.cumulantHessian (C.logSaddlePoint α)).det)) *
        MvPowerSeries.gaussianOrthantIntegral
          (MvPowerSeries.criticalInvSubmatrix (C.cumulantHessian (C.logSaddlePoint α))
            (C.logSaddlePoint α))) := by
  let τ := C.logSaddlePoint α
  let ζ := C.saddlePoint α
  let S := MvPowerSeries.subcriticalSet τ
  let H := C.cumulantHessian τ
  let M := MvPowerSeries.criticalInvSubmatrix H τ
  have hτ_mem : τ ∈ C.charSeries.logConvDomain := by
    rw [C.charSeries_def, MvPowerSeries.logConvDomain_coe_mvPolynomial]
    exact Set.mem_univ _
  have hτ_grad : C.charSeries.cumulantGrad τ = complementThreshold α := by
    rw [← Culture.cumulantGrad_def]
    exact C.cumulantGrad_logSaddlePoint hα
  have hζ_le : ∀ j : Fin (m - 1), Real.exp (τ j) ≤ 1 := fun j ↦ by
    simpa [Culture.saddlePoint_apply] using hle j
  have h1_conv : (1 : MvPowerSeries (Fin (m - 1)) ℝ).OnClosedPolydisc (Real.expVec τ) := by
    rw [← MvPolynomial.coe_one]
    exact MvPowerSeries.onClosedPolydisc_coe_mvPolynomial 1 _
  have h1_eval : (1 : MvPowerSeries (Fin (m - 1)) ℝ).evalReal (Real.expVec τ) = 1 := by
    rw [← MvPolynomial.coe_one, MvPowerSeries.evalReal_coe_mvPolynomial, map_one]
  have heq := isEquivalent_large_powers_singularity (B := C.charSeries) (A := 1)
    C.hasFullRank_charSeries C.isAperiodic_charSeries hτ_mem hτ_grad hζ_le h1_conv
    (by rw [h1_eval]; exact one_ne_zero) (by norm_num : (0 : ℝ) < 1 / 2) hκ
  have hprod_eq : ∀ n : ℕ,
      (∏ j : Fin (m - 1), Real.expVec τ j ^ (κ n j)) = ∏ j ∈ S, ζ j ^ (κ n j) := fun n ↦ by
    dsimp only [τ, ζ]
    rw [← Culture.saddlePoint_def]
    symm
    refine Finset.prod_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
    have hj_not : ¬ Real.exp (C.logSaddlePoint α j) < 1 := by
      simpa [S, τ, MvPowerSeries.mem_subcriticalSet_iff] using hjS
    have hj_eq : C.saddlePoint α j = 1 :=
      le_antisymm (hle j) (not_lt.mp (by simpa [Culture.saddlePoint_apply] using hj_not))
    rw [hj_eq, one_pow]
  refine (heq.congr_left (Eventually.of_forall fun n ↦ by simp)).congr_right
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [hprod_eq n, h1_eval, ← Culture.saddlePoint_def, ← Culture.cumulantHessian_def]
  change (C.charSeries.evalReal ζ ^ n / ∏ j ∈ S, ζ j ^ (κ n j)) *
      (1 / ∏ j ∈ S, (1 - ζ j)) *
      (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * (n : ℝ) ^ S.card * H.det)) *
      MvPowerSeries.gaussianOrthantIntegral M = _
  rw [Finset.prod_mul_distrib]
  ring

private lemma coeff_divProdOneSub_isEquivalent_of_saddlePoint_lt_one {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hsub : ∀ j : Fin (m - 1), C.saddlePoint α j < 1)
    {κ : ℕ → Fin (m - 1) →₀ ℕ}
    (hκ : ∀ j : Fin (m - 1),
      (fun n : ℕ ↦ (κ n j : ℝ) - complementThreshold α j * (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ))) :
    let τ := C.logSaddlePoint α
    let ζ := C.saddlePoint α
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ ↦ MvPowerSeries.coeff (κ n) (C.charSeries ^ n).divProdOneSub)
      (fun n : ℕ ↦
        (C.charSeries.evalReal ζ ^ n / ∏ j : Fin (m - 1), ((1 - ζ j) * ζ j ^ (κ n j))) *
        (1 / Real.sqrt ((2 * Real.pi * (n : ℝ)) ^ (m - 1) * (C.cumulantHessian τ).det))) := by
  intro τ ζ
  have hle : ∀ j, C.saddlePoint α j ≤ 1 := fun j ↦ (hsub j).le
  have hS : MvPowerSeries.subcriticalSet τ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦
    MvPowerSeries.mem_subcriticalSet_iff.mpr (by simpa [Culture.saddlePoint_apply] using hsub j)
  have hC_empty : IsEmpty (MvPowerSeries.criticalSet τ) := ⟨fun j ↦ by
    have hlt := hsub j.1
    rw [Culture.saddlePoint_apply] at hlt
    exact hlt.ne (MvPowerSeries.mem_criticalSet_iff.mp j.2)⟩
  have hG1 : MvPowerSeries.gaussianOrthantIntegral
      (MvPowerSeries.criticalInvSubmatrix (C.cumulantHessian τ) τ) = 1 :=
    MvPowerSeries.gaussianOrthantIntegral_of_isEmpty _
  refine (C.coeff_divProdOneSub_isEquivalent_of_saddlePoint_le_one hα hle hκ).congr_right
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [hS, Finset.card_univ, Fintype.card_fin, hG1, mul_one, ← mul_pow]

/-- Theorem 6 (`\label{th_mixed-case}`, `arxiv.tex` lines 1193–1207): asymptotic behavior of
$\mathbb{P}(m\text{ is an }\bm{\alpha}\text{-winner})$ when all saddle-point coordinates satisfy
$\zeta_j \le 1$, partitioned into subcritical $\mathcal{S} = \{j : \zeta_j < 1\}$ and critical
$\mathcal{C} = \{j : \zeta_j = 1\}$. -/
theorem alphaWinnerProb_isEquivalent_of_saddlePoint_le_one {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ∀ j : Fin (m - 1), C.saddlePoint α j ≤ 1) :
    let τ := C.logSaddlePoint α
    let ζ := C.saddlePoint α
    let S := MvPowerSeries.subcriticalSet τ
    let H := C.cumulantHessian τ
    let M := MvPowerSeries.criticalInvSubmatrix H τ
    Asymptotics.IsEquivalent atTop (C.alphaWinnerProb α)
      (fun n : ℕ ↦
        (C.charSeries.evalReal ζ ^ n /
          ∏ j ∈ S, ((1 - ζ j) *
            ζ j ^ Int.toNat (⌈complementThreshold α j * (n : ℝ)⌉ - 1))) *
        (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * (n : ℝ) ^ S.card * H.det)) *
        MvPowerSeries.gaussianOrthantIntegral M) := by
  intro τ ζ S H M
  have hbase := C.coeff_divProdOneSub_isEquivalent_of_saddlePoint_le_one hα hle
    (isBigO_alphaThresholdIndex α hα)
  exact (hbase.congr_left ((eventually_ge_atTop 1).mono fun n hn ↦
    (C.alphaWinnerProb_eq_coeff_divProdOneSub hα hn).symm)).congr_right
    (Eventually.of_forall fun n ↦ by
      dsimp only [τ, ζ, S, H, M]; simp_rw [alphaThresholdIndex_apply])

/-- Weak $\bm{\alpha}$-winner counterpart of Theorem 6 (`\label{th_mixed-case}`, `arxiv.tex`
lines 569–571 and 1193–1207): $\lceil \beta_j n \rceil - 1$ is replaced by
$\lfloor \beta_j n \rfloor$. -/
theorem weakAlphaWinnerProb_isEquivalent_of_saddlePoint_le_one {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ∀ j : Fin (m - 1), C.saddlePoint α j ≤ 1) :
    let τ := C.logSaddlePoint α
    let ζ := C.saddlePoint α
    let S := MvPowerSeries.subcriticalSet τ
    let H := C.cumulantHessian τ
    let M := MvPowerSeries.criticalInvSubmatrix H τ
    Asymptotics.IsEquivalent atTop (C.weakAlphaWinnerProb α)
      (fun n : ℕ ↦
        (C.charSeries.evalReal ζ ^ n /
          ∏ j ∈ S, ((1 - ζ j) * ζ j ^ Int.toNat ⌊complementThreshold α j * (n : ℝ)⌋)) *
        (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * (n : ℝ) ^ S.card * H.det)) *
        MvPowerSeries.gaussianOrthantIntegral M) := by
  intro τ ζ S H M
  have hbase := C.coeff_divProdOneSub_isEquivalent_of_saddlePoint_le_one hα hle
    (isBigO_weakAlphaThresholdIndex α fun j ↦ (hα j).2.le)
  exact (hbase.congr_left (Eventually.of_forall fun n ↦
    (C.weakAlphaWinnerProb_eq_coeff_divProdOneSub (fun j ↦ (hα j).2.le) n).symm)).congr_right
    (Eventually.of_forall fun n ↦ by
      dsimp only [τ, ζ, S, H, M]; simp_rw [weakAlphaThresholdIndex_apply])

/-- Theorem 1 (`\label{th_subcritical}`, `arxiv.tex` lines 743–748): asymptotic behavior of
$\mathbb{P}(m\text{ is an }\bm{\alpha}\text{-winner})$ when all coordinates of the saddle point
are subcritical ($\zeta_j < 1$). -/
theorem alphaWinnerProb_isEquivalent_of_saddlePoint_lt_one {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hsub : ∀ j : Fin (m - 1), C.saddlePoint α j < 1) :
    let τ := C.logSaddlePoint α
    let ζ := C.saddlePoint α
    Asymptotics.IsEquivalent atTop (C.alphaWinnerProb α)
      (fun n : ℕ ↦
        (C.charSeries.evalReal ζ ^ n /
          ∏ j : Fin (m - 1), ((1 - ζ j) *
            ζ j ^ Int.toNat (⌈complementThreshold α j * (n : ℝ)⌉ - 1))) *
        (1 / Real.sqrt ((2 * Real.pi * (n : ℝ)) ^ (m - 1) * (C.cumulantHessian τ).det))) := by
  intro τ ζ
  have hbase := C.coeff_divProdOneSub_isEquivalent_of_saddlePoint_lt_one hα hsub
    (isBigO_alphaThresholdIndex α hα)
  exact (hbase.congr_left ((eventually_ge_atTop 1).mono fun n hn ↦
    (C.alphaWinnerProb_eq_coeff_divProdOneSub hα hn).symm)).congr_right
    (Eventually.of_forall fun n ↦ by dsimp only [τ, ζ]; simp_rw [alphaThresholdIndex_apply])

/-- Weak $\bm{\alpha}$-winner counterpart of Theorem 1 (`\label{th_subcritical}`, `arxiv.tex`
lines 569–571 and 979–981). -/
theorem weakAlphaWinnerProb_isEquivalent_of_saddlePoint_lt_one {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hsub : ∀ j : Fin (m - 1), C.saddlePoint α j < 1) :
    let τ := C.logSaddlePoint α
    let ζ := C.saddlePoint α
    Asymptotics.IsEquivalent atTop (C.weakAlphaWinnerProb α)
      (fun n : ℕ ↦
        (C.charSeries.evalReal ζ ^ n /
          ∏ j : Fin (m - 1),
            ((1 - ζ j) * ζ j ^ Int.toNat ⌊complementThreshold α j * (n : ℝ)⌋)) *
        (1 / Real.sqrt ((2 * Real.pi * (n : ℝ)) ^ (m - 1) * (C.cumulantHessian τ).det))) := by
  intro τ ζ
  have hbase := C.coeff_divProdOneSub_isEquivalent_of_saddlePoint_lt_one hα hsub
    (isBigO_weakAlphaThresholdIndex α fun j ↦ (hα j).2.le)
  exact (hbase.congr_left (Eventually.of_forall fun n ↦
    (C.weakAlphaWinnerProb_eq_coeff_divProdOneSub (fun j ↦ (hα j).2.le) n).symm)).congr_right
    (Eventually.of_forall fun n ↦ by dsimp only [τ, ζ]; simp_rw [weakAlphaThresholdIndex_apply])

/-- Exponential-decay base strict inequality (`arxiv.tex` line 749): whenever at least one
coordinate satisfies $\zeta_j < 1$, we have $P(\bm{\zeta}) / \prod_j \zeta_j^{\beta_j} < 1$. -/
theorem evalReal_div_prod_rpow_lt_one_of_exists_saddlePoint_lt_one {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hex : ∃ j : Fin (m - 1), C.saddlePoint α j < 1) :
    let ζ := C.saddlePoint α
    C.charSeries.evalReal ζ / ∏ j : Fin (m - 1), ζ j ^ complementThreshold α j < 1 := by
  obtain ⟨j₀, hj₀⟩ := hex
  have hne : Real.expVec (C.logSaddlePoint α) ≠ fun _ ↦ 1 := fun h ↦ by
    have hj := congr_fun h j₀
    rw [← Culture.saddlePoint_def] at hj
    linarith [hj]
  simpa only [← Culture.saddlePoint_def] using
    C.evalReal_div_prod_rpow_lt_one_of_isLogSaddlePoint (C.isLogSaddlePoint_logSaddlePoint hα) hne

/-- Exponential-decay base strict inequality in the subcritical case (`arxiv.tex` line 749) for
$m \ge 2$ candidates. -/
theorem evalReal_div_prod_rpow_lt_one_of_saddlePoint_lt_one {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] (hm : 2 ≤ m) {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hsub : ∀ j : Fin (m - 1), C.saddlePoint α j < 1) :
    let ζ := C.saddlePoint α
    C.charSeries.evalReal ζ / ∏ j : Fin (m - 1), ζ j ^ complementThreshold α j < 1 :=
  C.evalReal_div_prod_rpow_lt_one_of_exists_saddlePoint_lt_one hα ⟨⟨0, by omega⟩, hsub _⟩

private lemma tendsto_coeff_divProdOneSub_zero_of_exists_saddlePoint_lt_one {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ∀ j : Fin (m - 1), C.saddlePoint α j ≤ 1)
    (hex : ∃ j : Fin (m - 1), C.saddlePoint α j < 1)
    {κ : ℕ → Fin (m - 1) →₀ ℕ}
    (hκ : ∀ j : Fin (m - 1),
      (fun n : ℕ ↦ (κ n j : ℝ) - complementThreshold α j * (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ)))
    (hle_κ : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (m - 1),
      (κ n j : ℝ) ≤ complementThreshold α j * (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ MvPowerSeries.coeff (κ n) (C.charSeries ^ n).divProdOneSub)
      atTop (𝓝 0) := by
  let τ := C.logSaddlePoint α
  let ζ := C.saddlePoint α
  let S := MvPowerSeries.subcriticalSet τ
  let H := C.cumulantHessian τ
  let M := MvPowerSeries.criticalInvSubmatrix H τ
  let q : ℝ := C.charSeries.evalReal ζ / ∏ j : Fin (m - 1), ζ j ^ complementThreshold α j
  have hζ_pos : ∀ j, 0 < ζ j := C.saddlePoint_pos α
  have hP_pos : 0 < C.charSeries.evalReal ζ := C.evalReal_charSeries_pos hζ_pos
  have hq_pos : 0 < q :=
    div_pos hP_pos (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hζ_pos j) _)
  have hq_lt : q < 1 := C.evalReal_div_prod_rpow_lt_one_of_exists_saddlePoint_lt_one hα hex
  have hS_lt : ∀ j ∈ S, ζ j < 1 := fun j hj ↦ by
    simpa [ζ, Culture.saddlePoint_apply] using MvPowerSeries.mem_subcriticalSet_iff.mp hj
  have hS_den_pos : 0 < ∏ j ∈ S, (1 - ζ j) :=
    Finset.prod_pos fun j hj ↦ sub_pos.mpr (hS_lt j hj)
  have hsqrt0_pos : 0 < Real.sqrt ((2 * Real.pi) ^ (m - 1) * H.det) :=
    Real.sqrt_pos.mpr (mul_pos (pow_pos (mul_pos zero_lt_two Real.pi_pos) _)
      (C.det_cumulantHessian_pos τ))
  have hM_nn : 0 ≤ MvPowerSeries.gaussianOrthantIntegral M :=
    (gaussianOrthantIntegral_pos (criticalInvSubmatrix_posDef (C.posDef_cumulantHessian τ) τ)).le
  let C₀ : ℝ := (1 / ∏ j ∈ S, (1 - ζ j)) *
    (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * H.det)) * MvPowerSeries.gaussianOrthantIntegral M
  have hzero : Tendsto (fun n : ℕ ↦
      (C.charSeries.evalReal ζ ^ n / ∏ j ∈ S, ((1 - ζ j) * ζ j ^ (κ n j))) *
      (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * (n : ℝ) ^ S.card * H.det)) *
      MvPowerSeries.gaussianOrthantIntegral M) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).const_mul C₀))
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hprod_le : (∏ j : Fin (m - 1), ζ j ^ complementThreshold α j) ^ n ≤
        ∏ j ∈ S, ζ j ^ (κ n j) := by
      have hpow_rpow : (∏ j : Fin (m - 1), ζ j ^ complementThreshold α j) ^ n =
          ∏ j ∈ S, ζ j ^ (complementThreshold α j * (n : ℝ)) := by
        rw [← Finset.prod_pow]
        have h1 : (∏ j : Fin (m - 1), (ζ j ^ complementThreshold α j) ^ n) =
            ∏ j : Fin (m - 1), ζ j ^ (complementThreshold α j * (n : ℝ)) :=
          Finset.prod_congr rfl fun j _ ↦ by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hζ_pos j).le]
        rw [h1]
        symm
        refine Finset.prod_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
        have hj_not : ¬ Real.exp (τ j) < 1 := by
          simpa [S, MvPowerSeries.mem_subcriticalSet_iff] using hjS
        have hj_eq : ζ j = 1 :=
          le_antisymm (hle j) (not_lt.mp (by simpa [ζ, Culture.saddlePoint_apply] using hj_not))
        rw [hj_eq, Real.one_rpow]
      rw [hpow_rpow]
      refine Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (hζ_pos j).le _) fun j _ ↦ ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (hζ_pos j) (hle j) (hle_κ n hn1 j)
    have hratio_le : C.charSeries.evalReal ζ ^ n / ∏ j ∈ S, ζ j ^ (κ n j) ≤ q ^ n := by
      rw [show q ^ n = C.charSeries.evalReal ζ ^ n /
        (∏ j : Fin (m - 1), ζ j ^ complementThreshold α j) ^ n from div_pow _ _ n]
      exact div_le_div_of_nonneg_left (pow_nonneg hP_pos.le n)
        (pow_pos (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hζ_pos j) _) n) hprod_le
    have hsqrt_le : 1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * (n : ℝ) ^ S.card * H.det) ≤
        1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * H.det) := by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ S.card := one_le_pow₀ (by exact_mod_cast hn1)
      have hdet_pos : 0 < H.det := C.det_cumulantHessian_pos τ
      refine one_div_le_one_div_of_le hsqrt0_pos (Real.sqrt_le_sqrt ?_)
      have hmul : (2 * Real.pi) ^ (m - 1) * 1 * H.det ≤
          (2 * Real.pi) ^ (m - 1) * (n : ℝ) ^ S.card * H.det := by gcongr
      simpa only [mul_one] using hmul
    have hprod_pos : 0 < ∏ j ∈ S, ((1 - ζ j) * ζ j ^ (κ n j)) :=
      Finset.prod_pos fun j hj ↦ mul_pos (sub_pos.mpr (hS_lt j hj)) (pow_pos (hζ_pos j) _)
    rw [Real.norm_of_nonneg (by positivity), Finset.prod_mul_distrib]
    have hsplit : C.charSeries.evalReal ζ ^ n /
        ((∏ j ∈ S, (1 - ζ j)) * ∏ j ∈ S, ζ j ^ (κ n j)) =
        (C.charSeries.evalReal ζ ^ n / ∏ j ∈ S, ζ j ^ (κ n j)) * (1 / ∏ j ∈ S, (1 - ζ j)) := by
      ring
    rw [hsplit]
    calc (C.charSeries.evalReal ζ ^ n / ∏ j ∈ S, ζ j ^ (κ n j)) * (1 / ∏ j ∈ S, (1 - ζ j)) *
          (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * (n : ℝ) ^ S.card * H.det)) *
          MvPowerSeries.gaussianOrthantIntegral M
        ≤ q ^ n * (1 / ∏ j ∈ S, (1 - ζ j)) *
            (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * H.det)) *
            MvPowerSeries.gaussianOrthantIntegral M := by gcongr
      _ = C₀ * q ^ n := by dsimp [C₀]; ring
  exact (C.coeff_divProdOneSub_isEquivalent_of_saddlePoint_le_one hα hle hκ).isBigO.trans_tendsto
    hzero

/-- Exponential convergence to $0$ of `C.alphaWinnerProb α` in the mixed/subcritical regime
whenever at least one coordinate satisfies $\zeta_j < 1$ (`arxiv.tex` lines 749–750 and 1210). -/
theorem tendsto_alphaWinnerProb_zero_of_exists_saddlePoint_lt_one {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ∀ j : Fin (m - 1), C.saddlePoint α j ≤ 1)
    (hex : ∃ j : Fin (m - 1), C.saddlePoint α j < 1) :
    Tendsto (C.alphaWinnerProb α) atTop (𝓝 0) := by
  have hκ_le : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (m - 1),
      (alphaThresholdIndex α n j : ℝ) ≤ complementThreshold α j * (n : ℝ) := fun n hn j ↦ by
    have hβ : 0 < complementThreshold α j * (n : ℝ) :=
      mul_pos (by rw [complementThreshold_apply]; linarith [(hα j).2]) (by exact_mod_cast hn)
    have hnn : 0 ≤ ⌈complementThreshold α j * (n : ℝ)⌉ - 1 := by
      have := Int.ceil_pos.mpr hβ; omega
    have hcast : (alphaThresholdIndex α n j : ℝ) =
        (⌈complementThreshold α j * (n : ℝ)⌉ : ℝ) - 1 := by
      simp only [alphaThresholdIndex_apply]
      exact_mod_cast Int.toNat_of_nonneg hnn
    linarith [Int.ceil_lt_add_one (complementThreshold α j * (n : ℝ))]
  exact (C.tendsto_coeff_divProdOneSub_zero_of_exists_saddlePoint_lt_one hα hle hex
    (isBigO_alphaThresholdIndex α hα) hκ_le).congr'
    ((eventually_ge_atTop 1).mono fun n hn ↦ (C.alphaWinnerProb_eq_coeff_divProdOneSub hα hn).symm)

/-- Exponential convergence to $0$ of `C.alphaWinnerProb α` in the subcritical case
(`arxiv.tex` line 750) for $m \ge 2$ candidates. -/
theorem tendsto_alphaWinnerProb_zero_of_saddlePoint_lt_one {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] (hm : 2 ≤ m) {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hsub : ∀ j : Fin (m - 1), C.saddlePoint α j < 1) :
    Tendsto (C.alphaWinnerProb α) atTop (𝓝 0) :=
  C.tendsto_alphaWinnerProb_zero_of_exists_saddlePoint_lt_one hα (fun j ↦ (hsub j).le)
    ⟨⟨0, by omega⟩, hsub _⟩

/-- Exponential convergence to $0$ of `C.weakAlphaWinnerProb α` in the subcritical case for
$m \ge 2$ candidates (`arxiv.tex`, lines 749–750 and 979–981). -/
theorem tendsto_weakAlphaWinnerProb_zero_of_saddlePoint_lt_one {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] (hm : 2 ≤ m) {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hsub : ∀ j : Fin (m - 1), C.saddlePoint α j < 1) :
    Tendsto (C.weakAlphaWinnerProb α) atTop (𝓝 0) := by
  have hκ_le : ∀ n : ℕ, 1 ≤ n → ∀ j : Fin (m - 1),
      (weakAlphaThresholdIndex α n j : ℝ) ≤ complementThreshold α j * (n : ℝ) := fun n hn j ↦ by
    have hnn : 0 ≤ ⌊complementThreshold α j * (n : ℝ)⌋ := Int.floor_nonneg.mpr
      (mul_nonneg (by rw [complementThreshold_apply]; linarith [(hα j).2]) (Nat.cast_nonneg n))
    have hcast : (weakAlphaThresholdIndex α n j : ℝ) =
        (⌊complementThreshold α j * (n : ℝ)⌋ : ℝ) := by
      simp only [weakAlphaThresholdIndex_apply]
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hcast]
    exact Int.floor_le _
  exact (C.tendsto_coeff_divProdOneSub_zero_of_exists_saddlePoint_lt_one hα (fun j ↦ (hsub j).le)
    ⟨⟨0, by omega⟩, hsub _⟩ (isBigO_weakAlphaThresholdIndex α fun j ↦ (hα j).2.le) hκ_le).congr'
    (Eventually.of_forall fun n ↦
      (C.weakAlphaWinnerProb_eq_coeff_divProdOneSub (fun j ↦ (hα j).2.le) n).symm)

end Culture

export Culture (alphaWinnerProb_isEquivalent_of_saddlePoint_le_one
  weakAlphaWinnerProb_isEquivalent_of_saddlePoint_le_one
  alphaWinnerProb_isEquivalent_of_saddlePoint_lt_one
  weakAlphaWinnerProb_isEquivalent_of_saddlePoint_lt_one
  evalReal_div_prod_rpow_lt_one_of_exists_saddlePoint_lt_one
  evalReal_div_prod_rpow_lt_one_of_saddlePoint_lt_one
  tendsto_alphaWinnerProb_zero_of_exists_saddlePoint_lt_one
  tendsto_alphaWinnerProb_zero_of_saddlePoint_lt_one
  tendsto_weakAlphaWinnerProb_zero_of_saddlePoint_lt_one)

/-! ### 3. Critical Case and Correlation Matrix Equivalence (Theorem 3 & Appendix B.2) -/

/-- Invariance of `MvPowerSeries.gaussianOrthantIntegral` under simultaneous permutation/reindexing
of rows and columns by a finite equivalence `e : ι₁ ≃ ι₂`. -/
theorem gaussianOrthantIntegral_submatrix_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (M : Matrix ι₂ ι₂ ℝ) :
    MvPowerSeries.gaussianOrthantIntegral (M.submatrix e e) =
      MvPowerSeries.gaussianOrthantIntegral M := by
  rw [MvPowerSeries.gaussianOrthantIntegral_def, MvPowerSeries.gaussianOrthantIntegral_def]
  let pe : (ι₁ → ℝ) ≃ᵐ (ι₂ → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : ι₂ ↦ ℝ) e
  have hpe : ∀ (u : ι₁ → ℝ) (a : ι₂), pe u a = u (e.symm a) := fun u a ↦ by
    simp [pe, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hmp : MeasurePreserving pe volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι₂ ↦ ℝ) e
  let orth₁ : Set (ι₁ → ℝ) := Set.pi Set.univ fun _ : ι₁ ↦ Set.Ioi (0 : ℝ)
  let orth₂ : Set (ι₂ → ℝ) := Set.pi Set.univ fun _ : ι₂ ↦ Set.Ioi (0 : ℝ)
  have hpre : pe ⁻¹' orth₂ = orth₁ := by
    ext u
    simp only [Set.mem_preimage, orth₁, orth₂, Set.mem_pi, Set.mem_univ, forall_true_left, hpe]
    exact ⟨fun h i ↦ by simpa using h (e i), fun h a ↦ h (e.symm a)⟩
  have hdot : ∀ u : ι₁ → ℝ,
      dotProduct u ((M.submatrix e e).mulVec u) = dotProduct (pe u) (M.mulVec (pe u)) := fun u ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, hpe]
    symm
    rw [← Equiv.sum_comp e (fun a ↦ u (e.symm a) * ∑ b : ι₂, M a b * u (e.symm b))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [e.symm_apply_apply, ← Equiv.sum_comp e (fun b ↦ M (e i) b * u (e.symm b))]
    simp [e.symm_apply_apply]
  rw [← hmp.setIntegral_preimage_emb pe.measurableEmbedding
    (fun y : ι₂ → ℝ ↦ Real.exp (-(dotProduct y (M.mulVec y)) / 2)) orth₂, hpre]
  exact setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun u _ ↦ by
    rw [hdot u]

namespace Culture

/-- When every coordinate of `C.saddlePoint α` equals $1$, the logarithmic saddle point
`C.logSaddlePoint α` vanishes identically. -/
theorem logSaddlePoint_eq_zero_of_saddlePoint_eq_one {m : ℕ} [NeZero m] (C : Culture m)
    {α : Fin (m - 1) → ℝ} (hcrit : ∀ j : Fin (m - 1), C.saddlePoint α j = 1) :
    C.logSaddlePoint α = 0 := by
  ext j
  rw [← C.log_saddlePoint α j, hcrit j, Real.log_one, Pi.zero_apply]

/-- When every coordinate of `C.saddlePoint α` equals $1$, $\bm{\tau} = \bm{0}$ satisfies
`C.IsLogSaddlePoint α 0`. -/
theorem isLogSaddlePoint_zero_of_saddlePoint_eq_one {m : ℕ} [NeZero m] (C : Culture m)
    [C.IsGeneric] {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hcrit : ∀ j : Fin (m - 1), C.saddlePoint α j = 1) :
    C.IsLogSaddlePoint α 0 := by
  rw [← C.logSaddlePoint_eq_zero_of_saddlePoint_eq_one hcrit]
  exact C.isLogSaddlePoint_logSaddlePoint hα

/-- Critical Hessian formula (`arxiv.tex` line 1097): when all saddle-point coordinates equal $1$,
$\mathcal{H}_K(\bm{\tau}) = \mathcal{H}_P(\bm{1}) + \mathrm{diag}(\bm{\beta}) -
\bm{\beta}\bm{\beta}^{\mathsf{T}}$. -/
theorem cumulantHessian_eq_of_saddlePoint_eq_one {m : ℕ} [NeZero m] (C : Culture m)
    [C.IsGeneric] {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hcrit : ∀ j : Fin (m - 1), C.saddlePoint α j = 1) :
    C.cumulantHessian (C.logSaddlePoint α) =
      C.charPolyHessian (fun _ ↦ 1) + Matrix.diagonal (complementThreshold α) -
        Matrix.vecMulVec (complementThreshold α) (complementThreshold α) := by
  rw [C.logSaddlePoint_eq_zero_of_saddlePoint_eq_one hcrit]
  exact C.cumulantHessian_zero_eq_of_isLogSaddlePoint
    (C.isLogSaddlePoint_zero_of_saddlePoint_eq_one hα hcrit)

private lemma tendsto_coeff_divProdOneSub_of_saddlePoint_eq_one {m : ℕ} [NeZero m] (C : Culture m)
    [C.IsGeneric] {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hcrit : ∀ j : Fin (m - 1), C.saddlePoint α j = 1) {κ : ℕ → Fin (m - 1) →₀ ℕ}
    (hκ : ∀ j : Fin (m - 1),
      (fun n : ℕ ↦ (κ n j : ℝ) - complementThreshold α j * (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ))) :
    let τ := C.logSaddlePoint α
    let H := C.cumulantHessian τ
    Tendsto (fun n : ℕ ↦ MvPowerSeries.coeff (κ n) (C.charSeries ^ n).divProdOneSub) atTop
      (𝓝 ((1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * H.det)) *
        MvPowerSeries.gaussianOrthantIntegral H⁻¹)) := by
  intro τ H
  have hS : MvPowerSeries.subcriticalSet τ = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦ by
    have hlt := MvPowerSeries.mem_subcriticalSet_iff.mp hj
    have heq := hcrit j
    rw [Culture.saddlePoint_apply] at heq
    exact hlt.ne heq
  have hC_mem : ∀ j : Fin (m - 1), j ∈ MvPowerSeries.criticalSet τ := fun j ↦
    MvPowerSeries.mem_criticalSet_iff.mpr (by simpa [Culture.saddlePoint_apply] using hcrit j)
  let e : MvPowerSeries.criticalSet τ ≃ Fin (m - 1) :=
    { toFun := Subtype.val
      invFun := fun j ↦ ⟨j, hC_mem j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hM_eq : MvPowerSeries.criticalInvSubmatrix H τ = H⁻¹.submatrix e e := by
    ext i j
    rw [MvPowerSeries.criticalInvSubmatrix_apply]
    rfl
  have hG_eq : MvPowerSeries.gaussianOrthantIntegral (MvPowerSeries.criticalInvSubmatrix H τ) =
      MvPowerSeries.gaussianOrthantIntegral H⁻¹ := by
    rw [hM_eq]
    exact gaussianOrthantIntegral_submatrix_equiv e H⁻¹
  have hP_one : C.charSeries.evalReal (C.saddlePoint α) = 1 := by
    rw [show C.saddlePoint α = fun _ ↦ 1 from funext hcrit, C.evalReal_one_charSeries]
  have heq := C.coeff_divProdOneSub_isEquivalent_of_saddlePoint_le_one hα
    (fun j ↦ (hcrit j).le) hκ
  refine Asymptotics.IsEquivalent.tendsto_const (heq.congr_right (Eventually.of_forall fun n ↦ ?_))
  dsimp only [Function.const]
  rw [hS, Finset.prod_empty, Finset.card_empty, pow_zero, mul_one, hG_eq, hP_one, one_pow,
    div_one, one_mul]

/-- Theorem 3 (`\label{th_critical}`, `arxiv.tex` lines 1088–1096): limiting probability
$\lim_{n \to \infty} \mathbb{P}(m\text{ is an }\bm{\alpha}\text{-winner})$ when all coordinates
of the saddle point are critical ($\zeta_j = 1$). -/
theorem alphaWinnerProb_tendsto_of_saddlePoint_eq_one {m : ℕ} [NeZero m] (C : Culture m)
    [C.IsGeneric] {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hcrit : ∀ j : Fin (m - 1), C.saddlePoint α j = 1) :
    let τ := C.logSaddlePoint α
    let H := C.cumulantHessian τ
    Tendsto (C.alphaWinnerProb α) atTop
      (𝓝 ((1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * H.det)) *
        MvPowerSeries.gaussianOrthantIntegral H⁻¹)) :=
  (C.tendsto_coeff_divProdOneSub_of_saddlePoint_eq_one hα hcrit
    (isBigO_alphaThresholdIndex α hα)).congr' ((eventually_ge_atTop 1).mono fun _ hn ↦
      (C.alphaWinnerProb_eq_coeff_divProdOneSub hα hn).symm)

/-- Weak $\bm{\alpha}$-winner counterpart of Theorem 3 (`\label{th_critical}`, `arxiv.tex`
lines 569–571 and 1088–1096). -/
theorem weakAlphaWinnerProb_tendsto_of_saddlePoint_eq_one {m : ℕ} [NeZero m] (C : Culture m)
    [C.IsGeneric] {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hcrit : ∀ j : Fin (m - 1), C.saddlePoint α j = 1) :
    let τ := C.logSaddlePoint α
    let H := C.cumulantHessian τ
    Tendsto (C.weakAlphaWinnerProb α) atTop
      (𝓝 ((1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * H.det)) *
        MvPowerSeries.gaussianOrthantIntegral H⁻¹)) :=
  (C.tendsto_coeff_divProdOneSub_of_saddlePoint_eq_one hα hcrit
    (isBigO_weakAlphaThresholdIndex α fun j ↦ (hα j).2.le)).congr'
    (Eventually.of_forall fun n ↦
      (C.weakAlphaWinnerProb_eq_coeff_divProdOneSub (fun j ↦ (hα j).2.le) n).symm)

/-- For any generic culture $C$ and tilt vector $\bm{\tau} \in \mathbb{R}^{m-1}$, every coordinate
of the cumulant gradient satisfies $\nabla K(\bm{\tau})_j < 1$. -/
theorem cumulantGrad_lt_one {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    (τ : Fin (m - 1) → ℝ) (j : Fin (m - 1)) :
    C.cumulantGrad τ j < 1 := by
  rw [Culture.cumulantGrad_apply, MvPowerSeries.cumulantGrad_apply,
    C.tsum_boltzmannProb_charSeries_mul]
  refine (div_lt_one (C.evalReal_expVec_charSeries_pos τ)).mpr ?_
  rw [C.evalReal_charSeries_eq_sum_subsetProb]
  have hle : ∀ X ∈ (Finset.univ : Finset (Finset (Fin (m - 1)))),
      C.subsetProb X * (∏ l ∈ X, Real.expVec τ l) * (indicatorExponents X j : ℝ) ≤
        C.subsetProb X * ∏ l ∈ X, Real.expVec τ l := fun X _ ↦ by
    have hnn : 0 ≤ C.subsetProb X * ∏ l ∈ X, Real.expVec τ l :=
      mul_nonneg (C.subsetProb_nonneg X) (Finset.prod_nonneg fun l _ ↦ (Real.expVec_pos τ l).le)
    rw [indicatorExponents_apply]
    split_ifs
    · simp only [Nat.cast_one, mul_one, le_refl]
    · simp only [Nat.cast_zero, mul_zero]; exact hnn
  refine Finset.sum_lt_sum hle ⟨∅, Finset.mem_univ ∅, ?_⟩
  simp only [Finset.prod_empty, mul_one, indicatorExponents_apply, Finset.notMem_empty,
    ↓reduceIte, Nat.cast_zero, mul_zero]
  exact C.subsetProb_pos_of_isGeneric ∅

/-- For any generic culture $C$ and tilt vector $\bm{\tau} \in \mathbb{R}^{m-1}$, every entry of the
diagonal correlation scaling vector `C.correlationScalingVec τ` is strictly positive. -/
theorem correlationScalingVec_pos {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    (τ : Fin (m - 1) → ℝ) (j : Fin (m - 1)) :
    0 < C.correlationScalingVec τ j := by
  rw [correlationScalingVec_def]
  have h1 := C.cumulantGrad_pos τ j
  have h2 := C.cumulantGrad_lt_one τ j
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))

/-- Appendix B.2 correlation-Hessian Gaussian orthant equivalence (`\label{sec_link-matrices}`,
`arxiv.tex` lines 4516–4527): equating the orthant integrals for $R_m$ and
$\mathcal{H}_K(\bm{\tau})$. -/
theorem gaussianOrthantIntegral_pairwiseCorrelationMatrix_eq {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] (τ : Fin (m - 1) → ℝ) :
    (1 / Real.sqrt (C.pairwiseCorrelationMatrix τ).det) *
        MvPowerSeries.gaussianOrthantIntegral (C.pairwiseCorrelationMatrix τ)⁻¹ =
      (1 / Real.sqrt (C.cumulantHessian τ).det) *
        MvPowerSeries.gaussianOrthantIntegral (C.cumulantHessian τ)⁻¹ := by
  let w : Fin (m - 1) → ℝ := fun j ↦ 2 * C.correlationScalingVec τ j
  have hR_eq : C.pairwiseCorrelationMatrix τ =
      Matrix.diagonal w * C.cumulantHessian τ * Matrix.diagonal w := by
    rw [C.pairwiseCorrelationMatrix_eq_four_smul τ, correlationScalingMatrix_def]
    ext j k
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul, w]
    ring
  rw [hR_eq]
  exact MvPowerSeries.gaussianOrthantIntegral_diag_congr (C.posDef_cumulantHessian τ)
    fun j ↦ mul_pos zero_lt_two (C.correlationScalingVec_pos τ j)

/-- Theorem 3 expressed via the Niemi--Weisberg / Krishnamoorthy--Raghavarao pairwise correlation
matrix $R_m$ (`arxiv.tex`, lines 1103–1105 and 4516–4527). -/
theorem alphaWinnerProb_tendsto_pairwiseCorrelationMatrix_of_saddlePoint_eq_one {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    (hcrit : ∀ j : Fin (m - 1), C.saddlePoint α j = 1) :
    let τ := C.logSaddlePoint α
    let R := C.pairwiseCorrelationMatrix τ
    Tendsto (C.alphaWinnerProb α) atTop
      (𝓝 ((1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * R.det)) *
        MvPowerSeries.gaussianOrthantIntegral R⁻¹)) := by
  intro τ R
  have hcongr := C.gaussianOrthantIntegral_pairwiseCorrelationMatrix_eq τ
  have hpi_nn : 0 ≤ (2 * Real.pi) ^ (m - 1) := pow_nonneg (mul_pos zero_lt_two Real.pi_pos).le _
  have heq : (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * R.det)) *
        MvPowerSeries.gaussianOrthantIntegral R⁻¹ =
      (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1) * (C.cumulantHessian τ).det)) *
        MvPowerSeries.gaussianOrthantIntegral (C.cumulantHessian τ)⁻¹ := by
    rw [Real.sqrt_mul hpi_nn, Real.sqrt_mul hpi_nn]
    calc (1 / (Real.sqrt ((2 * Real.pi) ^ (m - 1)) * Real.sqrt R.det)) *
            MvPowerSeries.gaussianOrthantIntegral R⁻¹
        = (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1))) *
            ((1 / Real.sqrt R.det) * MvPowerSeries.gaussianOrthantIntegral R⁻¹) := by ring
      _ = (1 / Real.sqrt ((2 * Real.pi) ^ (m - 1))) *
            ((1 / Real.sqrt (C.cumulantHessian τ).det) *
              MvPowerSeries.gaussianOrthantIntegral (C.cumulantHessian τ)⁻¹) := by rw [hcongr]
      _ = _ := by ring
  rw [heq]
  exact C.alphaWinnerProb_tendsto_of_saddlePoint_eq_one hα hcrit

end Culture

export Culture (logSaddlePoint_eq_zero_of_saddlePoint_eq_one
  isLogSaddlePoint_zero_of_saddlePoint_eq_one cumulantHessian_eq_of_saddlePoint_eq_one
  alphaWinnerProb_tendsto_of_saddlePoint_eq_one weakAlphaWinnerProb_tendsto_of_saddlePoint_eq_one
  cumulantGrad_lt_one correlationScalingVec_pos
  gaussianOrthantIntegral_pairwiseCorrelationMatrix_eq
  alphaWinnerProb_tendsto_pairwiseCorrelationMatrix_of_saddlePoint_eq_one)

/-! ### 4. Mixed-Outcome Asymptotics and Supercriticality Reduction (Theorem 8) -/

namespace Culture

/-- Subcritical subset $\mathcal{S} = \{j \in \mathcal{X} : \tilde{\zeta}_j < 1\}$ associated with
a transformed saddle point on $(\mathcal{X}, \mathcal{Y})$ (`\label{th_proba-X-Y}`, line 1378). -/
noncomputable def transformedSubcriticalX {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (X Y : Finset (Fin (m - 1))) : Finset (Fin (m - 1)) :=
  X.filter (fun j ↦ Real.exp (padActiveZero X Y (C.transformedLogSaddlePoint X Y α) j) < 1)

/-- Unfolding definition of `Culture.transformedSubcriticalX`. -/
theorem transformedSubcriticalX_def {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (X Y : Finset (Fin (m - 1))) :
    C.transformedSubcriticalX α X Y =
      X.filter (fun j ↦
        Real.exp (padActiveZero X Y (C.transformedLogSaddlePoint X Y α) j) < 1) := by
  rfl

@[simp, grind =]
theorem mem_transformedSubcriticalX_iff {m : ℕ} [NeZero m] {C : Culture m}
    {α : Fin (m - 1) → ℝ} {X Y : Finset (Fin (m - 1))} {j : Fin (m - 1)} :
    j ∈ C.transformedSubcriticalX α X Y ↔
      j ∈ X ∧ Real.exp (padActiveZero X Y (C.transformedLogSaddlePoint X Y α) j) < 1 := by
  rw [transformedSubcriticalX_def, Finset.mem_filter]

/-- Critical subset $\mathcal{C} = \{j \in \mathcal{X} : \tilde{\zeta}_j = 1\}$ associated with a
transformed saddle point on $(\mathcal{X}, \mathcal{Y})$ (`\label{th_proba-X-Y}`, line 1378). -/
noncomputable def transformedCriticalX {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (X Y : Finset (Fin (m - 1))) : Finset (Fin (m - 1)) :=
  X.filter (fun j ↦ Real.exp (padActiveZero X Y (C.transformedLogSaddlePoint X Y α) j) = 1)

/-- Unfolding definition of `Culture.transformedCriticalX`. -/
theorem transformedCriticalX_def {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (X Y : Finset (Fin (m - 1))) :
    C.transformedCriticalX α X Y =
      X.filter (fun j ↦
        Real.exp (padActiveZero X Y (C.transformedLogSaddlePoint X Y α) j) = 1) := by
  rfl

@[simp, grind =]
theorem mem_transformedCriticalX_iff {m : ℕ} [NeZero m] {C : Culture m}
    {α : Fin (m - 1) → ℝ} {X Y : Finset (Fin (m - 1))} {j : Fin (m - 1)} :
    j ∈ C.transformedCriticalX α X Y ↔
      j ∈ X ∧ Real.exp (padActiveZero X Y (C.transformedLogSaddlePoint X Y α) j) = 1 := by
  rw [transformedCriticalX_def, Finset.mem_filter]

/-- Active cumulant Hessian matrix $\mathcal{H}_{\tilde{K}}(\bm{t})$ indexed by
`↥(X ∪ Y)` (`\label{th_proba-X-Y}`, line 1384). -/
noncomputable def transformedCumulantHessian {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (τ : ↥(X ∪ Y) → ℝ) : Matrix ↥(X ∪ Y) ↥(X ∪ Y) ℝ :=
  ((C.transformedCharSeries X Y).cumulantHessian (padActiveZero X Y τ)).submatrix
    Subtype.val Subtype.val

/-- Unfolding definition of `Culture.transformedCumulantHessian`. -/
theorem transformedCumulantHessian_def {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (τ : ↥(X ∪ Y) → ℝ) :
    C.transformedCumulantHessian X Y τ =
      ((C.transformedCharSeries X Y).cumulantHessian (padActiveZero X Y τ)).submatrix
        Subtype.val Subtype.val := by
  rfl

@[simp, grind =]
theorem transformedCumulantHessian_apply {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (τ : ↥(X ∪ Y) → ℝ) (a b : ↥(X ∪ Y)) :
    C.transformedCumulantHessian X Y τ a b =
      (C.transformedCharSeries X Y).cumulantHessian (padActiveZero X Y τ) a.1 b.1 := by
  rfl

private lemma tsum_boltzmannProb_activeTransformedCharSeries_mul {m : ℕ} [NeZero m]
    (C : Culture m) (X Y : Finset (Fin (m - 1))) (τ : ↥(X ∪ Y) → ℝ)
    (g : (Fin (X ∪ Y).card →₀ ℕ) → ℝ) :
    (∑' n : Fin (X ∪ Y).card →₀ ℕ,
      (C.activeTransformedCharSeries X Y).boltzmannProb
        (fun i ↦ τ (activeCandOrderIso X Y i)) n * g n) =
      (∑ S : Finset (Fin (m - 1)),
        C.subsetProb S *
          (∏ k : Fin (m - 1),
            Real.expVec (padActiveZero X Y τ) k ^ transformedExponents X Y S k) *
          g (activeTransformedExponents X Y S)) /
        (C.transformedCharSeries X Y).evalReal (Real.expVec (padActiveZero X Y τ)) := by
  classical
  have hrew :
      (fun n ↦ (C.activeTransformedCharSeries X Y).boltzmannProb
          (fun i ↦ τ (activeCandOrderIso X Y i)) n * g n) =
        fun n ↦ (MvPowerSeries.coeff n (C.activeTransformedCharSeries X Y) *
          ((∏ l, Real.exp (τ (activeCandOrderIso X Y l)) ^ n l) * g n)) /
          (C.activeTransformedCharSeries X Y).evalReal
            (Real.expVec fun i ↦ τ (activeCandOrderIso X Y i)) := by
    ext n; rw [MvPowerSeries.boltzmannProb_def, MvPowerSeries.boltzmannWeight_eq_coeff_mul_prod_exp]
    ring
  rw [hrew, tsum_div_const, C.evalReal_activeTransformedCharSeries_expVec]
  congr 1
  rw [tsum_eq_sum (s := Finset.univ.image (activeTransformedExponents X Y))]
  · simp_rw [activeTransformedCharSeries_def, MvPolynomial.coeff_coe,
      activeTransformedCharPoly_def, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_eq_single (activeTransformedExponents X Y S)]
    · simp only [↓reduceIte]
      have hprod : (∏ l : Fin (X ∪ Y).card,
          Real.exp (τ (activeCandOrderIso X Y l)) ^ activeTransformedExponents X Y S l) =
          ∏ k : Fin (m - 1),
            Real.expVec (padActiveZero X Y τ) k ^ transformedExponents X Y S k := by
        have hsplit : (∏ k : Fin (m - 1),
            Real.expVec (padActiveZero X Y τ) k ^ transformedExponents X Y S k) =
            ∏ k ∈ X ∪ Y, Real.expVec (padActiveZero X Y τ) k ^ transformedExponents X Y S k := by
          symm; refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
          rw [Finset.mem_union, not_or] at hk; simp [hk.1, hk.2]
        rw [hsplit, ← Finset.prod_coe_sort (X ∪ Y)]
        have hrhs : (∏ k : ↥(X ∪ Y),
            Real.expVec (padActiveZero X Y τ) k.1 ^ transformedExponents X Y S k.1) =
            ∏ k : ↥(X ∪ Y), Real.exp (τ k) ^ transformedExponents X Y S k.1 :=
          Finset.prod_congr rfl fun k _ ↦ by rw [Real.expVec_apply, padActiveZero_of_mem _ _ _ k.2]
        rw [hrhs]; simp_rw [activeTransformedExponents_apply]
        exact Equiv.prod_comp (activeCandOrderIso X Y).toEquiv fun k : ↥(X ∪ Y) ↦
          Real.exp (τ k) ^ transformedExponents X Y S k.1
      rw [hprod]; ring
    · intro n _ hne; simp [hne.symm]
    · intro hn; exact False.elim (hn (Finset.mem_image_of_mem _ (Finset.mem_univ S)))
  · intro n hn
    have hz : MvPowerSeries.coeff n (C.activeTransformedCharSeries X Y) = 0 := by
      rw [activeTransformedCharSeries_def, MvPolynomial.coeff_coe,
        activeTransformedCharPoly_def, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      exact fun heq ↦ False.elim (hn (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ S)))
    rw [hz, zero_mul]

/-- The cumulant Hessian of `C.activeTransformedCharSeries X Y` coincides with
`C.transformedCumulantHessian X Y τ` conjugated by `activeCandOrderIso X Y`. -/
theorem activeTransformedCharSeries_cumulantHessian_eq {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (τ : ↥(X ∪ Y) → ℝ) :
    (C.activeTransformedCharSeries X Y).cumulantHessian (fun i ↦ τ (activeCandOrderIso X Y i)) =
      (C.transformedCumulantHessian X Y τ).submatrix
        (activeCandOrderIso X Y) (activeCandOrderIso X Y) := by
  ext i₁ i₂
  rw [MvPowerSeries.cumulantHessian_apply, Matrix.submatrix_apply,
    transformedCumulantHessian_apply, MvPowerSeries.cumulantHessian_apply]
  simp_rw [mul_assoc]
  rw [tsum_boltzmannProb_activeTransformedCharSeries_mul,
    C.tsum_boltzmannProb_transformedCharSeries_mul]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [C.cumulantGrad_activeTransformedCharSeries_apply,
    C.cumulantGrad_activeTransformedCharSeries_apply,
    activeTransformedExponents_apply, activeTransformedExponents_apply]

/-- For disjoint $X, Y$ and generic $C$, `C.transformedCumulantHessian X Y τ` is positive
definite. -/
theorem posDef_transformedCumulantHessian {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y) (τ : ↥(X ∪ Y) → ℝ) :
    (C.transformedCumulantHessian X Y τ).PosDef := by
  have hact_posDef : ((C.activeTransformedCharSeries X Y).cumulantHessian
      (fun i ↦ τ (activeCandOrderIso X Y i))).PosDef := by
    have : (C.activeTransformedCharPoly X Y : MvPowerSeries (Fin (X ∪ Y).card) ℝ).HasNonnegCoeffs :=
      C.activeTransformedCharSeries_def X Y ▸
        C.instHasNonnegCoeffsActiveTransformedCharSeries X Y
    have hP : C.activeTransformedCharPoly X Y ≠ 0 := fun h ↦ by
      have h0 := C.coeff_activeTransformedCharPoly_pos hXY ∅
      simp [h] at h0
    have hrank := C.hasFullRank_activeTransformedCharSeries hXY
    rw [C.activeTransformedCharSeries_def] at hrank ⊢
    exact MvPowerSeries.posDef_cumulantHessian_of_hasFullRank hP hrank _
  have hsub : C.transformedCumulantHessian X Y τ =
      ((C.activeTransformedCharSeries X Y).cumulantHessian
        (fun i ↦ τ (activeCandOrderIso X Y i))).submatrix
        (activeCandOrderIso X Y).symm (activeCandOrderIso X Y).symm := by
    rw [C.activeTransformedCharSeries_cumulantHessian_eq]
    ext a b; simp
  rw [hsub]
  exact hact_posDef.submatrix (activeCandOrderIso X Y).symm.injective

/-- Determinant equality between the active and `↥(X ∪ Y)`-indexed cumulant Hessians. -/
theorem det_activeTransformedCharSeries_cumulantHessian_eq {m : ℕ} [NeZero m] (C : Culture m)
    (X Y : Finset (Fin (m - 1))) (τ : ↥(X ∪ Y) → ℝ) :
    ((C.activeTransformedCharSeries X Y).cumulantHessian
      (fun i ↦ τ (activeCandOrderIso X Y i))).det =
      (C.transformedCumulantHessian X Y τ).det := by
  rw [C.activeTransformedCharSeries_cumulantHessian_eq]
  exact Matrix.det_submatrix_equiv_self (activeCandOrderIso X Y).toEquiv _

/-- Principal submatrix $\tilde{M}$ of $\mathcal{H}_{\tilde{K}}(\tilde{\bm{\tau}})^{-1}$ on the
critical coordinates $\mathcal{C} \subseteq \mathcal{X}$ (`\label{th_proba-X-Y}`, line 1390). -/
noncomputable def transformedCriticalInvSubmatrix {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (X Y : Finset (Fin (m - 1))) :
    Matrix (C.transformedCriticalX α X Y) (C.transformedCriticalX α X Y) ℝ :=
  (C.transformedCumulantHessian X Y (C.transformedLogSaddlePoint X Y α))⁻¹.submatrix
    (fun k ↦ ⟨k.1, Finset.mem_union_left Y (mem_transformedCriticalX_iff.mp k.2).1⟩)
    (fun k ↦ ⟨k.1, Finset.mem_union_left Y (mem_transformedCriticalX_iff.mp k.2).1⟩)

/-- Unfolding definition of `Culture.transformedCriticalInvSubmatrix`. -/
theorem transformedCriticalInvSubmatrix_def {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (X Y : Finset (Fin (m - 1))) :
    C.transformedCriticalInvSubmatrix α X Y =
      (C.transformedCumulantHessian X Y (C.transformedLogSaddlePoint X Y α))⁻¹.submatrix
        (fun k ↦ ⟨k.1, Finset.mem_union_left Y (mem_transformedCriticalX_iff.mp k.2).1⟩)
        (fun k ↦ ⟨k.1, Finset.mem_union_left Y (mem_transformedCriticalX_iff.mp k.2).1⟩) := by
  rfl

/-- Positive definiteness of `C.transformedCriticalInvSubmatrix α X Y`. -/
theorem posDef_transformedCriticalInvSubmatrix {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    (α : Fin (m - 1) → ℝ) {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y) :
    (C.transformedCriticalInvSubmatrix α X Y).PosDef := by
  have hH := C.posDef_transformedCumulantHessian hXY (C.transformedLogSaddlePoint X Y α)
  exact hH.inv.submatrix fun k₁ k₂ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- Explicit Theorem 8 asymptotic formula for
$\mathbb{P}(m \succ_{\bm{\alpha}} \mathcal{X} \land m \preccurlyeq_{\bm{\alpha}} \mathcal{Y})$. -/
noncomputable def mixedOutcomeAsymp {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (X Y : Finset (Fin (m - 1))) (n : ℕ) : ℝ :=
  let τ := C.transformedLogSaddlePoint X Y α
  let ζ := Real.expVec (padActiveZero X Y τ)
  let S := C.transformedSubcriticalX α X Y
  let H := C.transformedCumulantHessian X Y τ
  let M := C.transformedCriticalInvSubmatrix α X Y
  ((C.transformedCharSeries X Y).evalReal ζ ^ n /
    ((∏ j ∈ S, ζ j ^ Int.toNat (⌈complementThreshold α j * (n : ℝ)⌉ - 1)) *
     (∏ j ∈ Y, ζ j ^ Int.toNat ⌊α j * (n : ℝ)⌋))) *
  (1 / ∏ j ∈ S ∪ Y, (1 - ζ j)) *
  (1 / Real.sqrt ((2 * Real.pi) ^ (X ∪ Y).card * (n : ℝ) ^ (S ∪ Y).card * H.det)) *
  MvPowerSeries.gaussianOrthantIntegral M

/-- Unfolding definition of `Culture.mixedOutcomeAsymp`. -/
theorem mixedOutcomeAsymp_def {m : ℕ} [NeZero m] (C : Culture m)
    (α : Fin (m - 1) → ℝ) (X Y : Finset (Fin (m - 1))) (n : ℕ) :
    C.mixedOutcomeAsymp α X Y n =
      let τ := C.transformedLogSaddlePoint X Y α
      let ζ := Real.expVec (padActiveZero X Y τ)
      let S := C.transformedSubcriticalX α X Y
      let H := C.transformedCumulantHessian X Y τ
      let M := C.transformedCriticalInvSubmatrix α X Y
      ((C.transformedCharSeries X Y).evalReal ζ ^ n /
        ((∏ j ∈ S, ζ j ^ Int.toNat (⌈complementThreshold α j * (n : ℝ)⌉ - 1)) *
         (∏ j ∈ Y, ζ j ^ Int.toNat ⌊α j * (n : ℝ)⌋))) *
      (1 / ∏ j ∈ S ∪ Y, (1 - ζ j)) *
      (1 / Real.sqrt ((2 * Real.pi) ^ (X ∪ Y).card * (n : ℝ) ^ (S ∪ Y).card * H.det)) *
      MvPowerSeries.gaussianOrthantIntegral M := by
  rfl

/-- Strict positivity of `C.mixedOutcomeAsymp α X Y n` for $n \ge 1$ under the hypotheses of
Theorem 8. -/
theorem mixedOutcomeAsymp_pos {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {α : Fin (m - 1) → ℝ} {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y)
    (hY_lt : ∀ k : ↥(X ∪ Y), k.1 ∈ Y → C.transformedSaddlePoint X Y α k < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < C.mixedOutcomeAsymp α X Y n := by
  rw [mixedOutcomeAsymp_def]
  dsimp only
  set τ := C.transformedLogSaddlePoint X Y α
  set ζ := Real.expVec (padActiveZero X Y τ)
  have hZ_pos : 0 < (C.transformedCharSeries X Y).evalReal ζ := by
    rw [← C.evalReal_activeTransformedCharSeries_expVec]
    have hne : C.activeTransformedCharSeries X Y ≠ 0 := fun h0 ↦ by
      have hpos := C.coeff_activeTransformedCharPoly_pos hXY ∅
      have hzero : (C.activeTransformedCharPoly X Y).coeff (indicatorExponents ∅) = 0 := by
        have hz := congr_arg (MvPowerSeries.coeff 0) h0
        have hz0 : MvPowerSeries.coeff (0 : Fin (X ∪ Y).card →₀ ℕ) 0 = (0 : ℝ) := by simp
        rw [activeTransformedCharSeries_def, MvPolynomial.coeff_coe, hz0] at hz
        rwa [indicatorExponents_empty]
      exact hpos.ne' hzero
    exact MvPowerSeries.evalReal_pos_of_ne_zero hne
      (C.activeTransformedCharSeries_def X Y ▸
        MvPowerSeries.onClosedPolydisc_coe_mvPolynomial _ _) (Real.expVec_pos _)
  have hζ_pos : ∀ j, 0 < ζ j := Real.expVec_pos _
  have hSY_pos : 0 < ∏ j ∈ C.transformedSubcriticalX α X Y ∪ Y, (1 - ζ j) := by
    refine Finset.prod_pos fun j hj ↦ sub_pos.mpr ?_
    rcases Finset.mem_union.mp hj with h1 | h2
    · simpa [ζ, Real.expVec_apply] using (mem_transformedSubcriticalX_iff.mp h1).2
    · have hk : j ∈ X ∪ Y := Finset.mem_union_right X h2
      simpa [ζ, Real.expVec_apply, padActiveZero_of_mem _ _ _ hk, transformedSaddlePoint_apply]
        using hY_lt ⟨j, hk⟩ h2
  have hH_det_pos : 0 < (C.transformedCumulantHessian X Y τ).det :=
    (C.posDef_transformedCumulantHessian hXY τ).det_pos
  have hM_pos :
      0 < MvPowerSeries.gaussianOrthantIntegral (C.transformedCriticalInvSubmatrix α X Y) :=
    gaussianOrthantIntegral_pos (C.posDef_transformedCriticalInvSubmatrix α hXY)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hprodS_pos : 0 < ∏ j ∈ C.transformedSubcriticalX α X Y,
      ζ j ^ Int.toNat (⌈complementThreshold α j * (n : ℝ)⌉ - 1) :=
    Finset.prod_pos fun j _ ↦ pow_pos (hζ_pos j) _
  have hprodY_pos : 0 < ∏ j ∈ Y, ζ j ^ Int.toNat ⌊α j * (n : ℝ)⌋ :=
    Finset.prod_pos fun j _ ↦ pow_pos (hζ_pos j) _
  have hsqrt_pos : 0 < Real.sqrt ((2 * Real.pi) ^ (X ∪ Y).card *
      (n : ℝ) ^ (C.transformedSubcriticalX α X Y ∪ Y).card *
      (C.transformedCumulantHessian X Y τ).det) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (pow_pos (mul_pos zero_lt_two Real.pi_pos) _)
      (pow_pos hn_pos _)) hH_det_pos)
  positivity

/-- Theorem 8 (`\label{th_proba-X-Y}`, `arxiv.tex` lines 1375–1391): asymptotic behavior of
$\mathbb{P}(m \succ_{\bm{\alpha}} \mathcal{X} \land m \preccurlyeq_{\bm{\alpha}} \mathcal{Y})$
when $\mathcal{X}$ and $\mathcal{Y}$ are disjoint, $\tilde{\zeta}_j \le 1$ for $j \in \mathcal{X}$,
and $\tilde{\zeta}_j < 1$ for $j \in \mathcal{Y}$. -/
theorem mixedOutcomeProb_isEquivalent {m : ℕ} [NeZero m] (C : Culture m) [C.IsGeneric]
    {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y)
    (hX_le : ∀ k : ↥(X ∪ Y), k.1 ∈ X → C.transformedSaddlePoint X Y α k ≤ 1)
    (hY_lt : ∀ k : ↥(X ∪ Y), k.1 ∈ Y → C.transformedSaddlePoint X Y α k < 1) :
    let τ := C.transformedLogSaddlePoint X Y α
    let ζ := Real.expVec (padActiveZero X Y τ)
    let S := C.transformedSubcriticalX α X Y
    let H := C.transformedCumulantHessian X Y τ
    let M := C.transformedCriticalInvSubmatrix α X Y
    Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ C.mixedOutcomeProb α n X Y)
      (fun n : ℕ ↦
        ((C.transformedCharSeries X Y).evalReal ζ ^ n /
          ((∏ j ∈ S, ζ j ^ Int.toNat (⌈complementThreshold α j * (n : ℝ)⌉ - 1)) *
           (∏ j ∈ Y, ζ j ^ Int.toNat ⌊α j * (n : ℝ)⌋))) *
        (1 / ∏ j ∈ S ∪ Y, (1 - ζ j)) *
        (1 / Real.sqrt ((2 * Real.pi) ^ (X ∪ Y).card * (n : ℝ) ^ (S ∪ Y).card * H.det)) *
        MvPowerSeries.gaussianOrthantIntegral M) := by
  intro τ ζ S H M
  let τ_act : Fin (X ∪ Y).card → ℝ := fun i ↦ τ (activeCandOrderIso X Y i)
  let lam_act : Fin (X ∪ Y).card → ℝ :=
    fun i ↦ transformedThreshold α X Y (activeCandOrderIso X Y i).1
  have : (C.activeTransformedCharSeries X Y).HasNonnegCoeffs :=
    C.instHasNonnegCoeffsActiveTransformedCharSeries X Y
  have hτ_mem : τ_act ∈ (C.activeTransformedCharSeries X Y).logConvDomain := by
    rw [C.activeTransformedCharSeries_def, MvPowerSeries.logConvDomain_coe_mvPolynomial]
    exact Set.mem_univ _
  have hτ_grad : (C.activeTransformedCharSeries X Y).cumulantGrad τ_act = lam_act :=
    (C.isTransformedLogSaddlePoint_iff_active X Y α τ).mp
      (C.isTransformedLogSaddlePoint_transformedLogSaddlePoint hXY hα)
  have hζ_le : ∀ i : Fin (X ∪ Y).card, Real.exp (τ_act i) ≤ 1 := fun i ↦ by
    rcases Finset.mem_union.mp (activeCandOrderIso X Y i).2 with hX | hY
    · simpa [τ_act, Culture.transformedSaddlePoint_apply] using hX_le _ hX
    · simpa [τ_act, Culture.transformedSaddlePoint_apply] using (hY_lt _ hY).le
  have h1_conv : (1 : MvPowerSeries (Fin (X ∪ Y).card) ℝ).OnClosedPolydisc (Real.expVec τ_act) := by
    rw [← MvPolynomial.coe_one]; exact MvPowerSeries.onClosedPolydisc_coe_mvPolynomial 1 _
  have h1_eval : (1 : MvPowerSeries (Fin (X ∪ Y).card) ℝ).evalReal (Real.expVec τ_act) = 1 := by
    rw [← MvPolynomial.coe_one, MvPowerSeries.evalReal_coe_mvPolynomial, map_one]
  have heq := isEquivalent_large_powers_singularity (B := C.activeTransformedCharSeries X Y)
    (A := 1) (C.hasFullRank_activeTransformedCharSeries hXY)
    (C.isAperiodic_activeTransformedCharSeries hXY) hτ_mem hτ_grad hζ_le h1_conv
    (by rw [h1_eval]; exact one_ne_zero) (by norm_num : (0 : ℝ) < 1 / 2)
    (isBigO_activeMixedThresholdIndex hXY hα)
  have hS_iff : ∀ i : Fin (X ∪ Y).card,
      i ∈ MvPowerSeries.subcriticalSet τ_act ↔ (activeCandOrderIso X Y i).1 ∈ S ∪ Y := fun i ↦ by
    rw [MvPowerSeries.mem_subcriticalSet_iff, Finset.mem_union, mem_transformedSubcriticalX_iff,
      padActiveZero_of_mem _ _ _ (activeCandOrderIso X Y i).2]
    dsimp only [τ_act, τ]
    rcases Finset.mem_union.mp (activeCandOrderIso X Y i).2 with hkX | hkY
    · simp [hkX, Finset.disjoint_left.mp hXY hkX]
    · have hlt : C.transformedLogSaddlePoint X Y α (activeCandOrderIso X Y i) < 0 :=
        Real.exp_lt_one_iff.mp (by
          rw [← Culture.transformedSaddlePoint_apply]
          exact hY_lt (activeCandOrderIso X Y i) hkY)
      simp [Finset.disjoint_right.mp hXY hkY, hkY, hlt]
  let e_S : MvPowerSeries.subcriticalSet τ_act ≃ (S ∪ Y : Finset (Fin (m - 1))) :=
    { toFun := fun i ↦ ⟨(activeCandOrderIso X Y i.1).1, (hS_iff i.1).mp i.2⟩
      invFun := fun j ↦
        ⟨(activeCandOrderIso X Y).symm ⟨j.1, by
            rcases Finset.mem_union.mp j.2 with hjS | hjY
            · exact Finset.mem_union_left Y (mem_transformedSubcriticalX_iff.mp hjS).1
            · exact Finset.mem_union_right X hjY⟩,
          (hS_iff _).mpr (by simp [j.2])⟩
      left_inv := fun i ↦ Subtype.ext (by simp)
      right_inv := fun j ↦ Subtype.ext (by simp) }
  have hS_card : (MvPowerSeries.subcriticalSet τ_act).card = (S ∪ Y).card := by
    rw [← Fintype.card_coe (MvPowerSeries.subcriticalSet τ_act), ← Fintype.card_coe (S ∪ Y)]
    exact Fintype.card_congr e_S
  have hS_prod :
      (∏ i ∈ MvPowerSeries.subcriticalSet τ_act, (1 - Real.expVec τ_act i)) =
        ∏ j ∈ S ∪ Y, (1 - ζ j) := by
    rw [← Finset.prod_coe_sort (MvPowerSeries.subcriticalSet τ_act),
      ← Finset.prod_coe_sort (S ∪ Y)]
    refine (Equiv.prod_comp e_S.symm fun i ↦ 1 - Real.expVec τ_act i.1).symm.trans ?_
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hjU : j.1 ∈ X ∪ Y := by
      rcases Finset.mem_union.mp j.2 with hjS | hjY
      · exact Finset.mem_union_left Y (mem_transformedSubcriticalX_iff.mp hjS).1
      · exact Finset.mem_union_right X hjY
    simp [e_S, τ_act, ζ, Real.expVec_apply, padActiveZero_of_mem _ _ _ hjU]
  have hC_iff : ∀ i : Fin (X ∪ Y).card,
      i ∈ MvPowerSeries.criticalSet τ_act ↔
        (activeCandOrderIso X Y i).1 ∈ C.transformedCriticalX α X Y := fun i ↦ by
    rw [MvPowerSeries.mem_criticalSet_iff, mem_transformedCriticalX_iff,
      padActiveZero_of_mem _ _ _ (activeCandOrderIso X Y i).2]
    dsimp only [τ_act, τ]
    rcases Finset.mem_union.mp (activeCandOrderIso X Y i).2 with hkX | hkY
    · simp [hkX]
    · have hlt : C.transformedLogSaddlePoint X Y α (activeCandOrderIso X Y i) < 0 :=
        Real.exp_lt_one_iff.mp (by
          rw [← Culture.transformedSaddlePoint_apply]
          exact hY_lt (activeCandOrderIso X Y i) hkY)
      simp [Finset.disjoint_right.mp hXY hkY, hlt.ne]
  let e_C : MvPowerSeries.criticalSet τ_act ≃ C.transformedCriticalX α X Y :=
    { toFun := fun i ↦ ⟨(activeCandOrderIso X Y i.1).1, (hC_iff i.1).mp i.2⟩
      invFun := fun j ↦
        ⟨(activeCandOrderIso X Y).symm
            ⟨j.1, Finset.mem_union_left Y (mem_transformedCriticalX_iff.mp j.2).1⟩,
          (hC_iff _).mpr (by simp [j.2])⟩
      left_inv := fun i ↦ Subtype.ext (by simp)
      right_inv := fun j ↦ Subtype.ext (by simp) }
  let H_act := (C.activeTransformedCharSeries X Y).cumulantHessian τ_act
  have hM_eq : MvPowerSeries.criticalInvSubmatrix H_act τ_act = M.submatrix e_C e_C := by
    have hinv_eq : H_act⁻¹ = H⁻¹.submatrix (activeCandOrderIso X Y) (activeCandOrderIso X Y) := by
      rw [show H_act = H.submatrix (activeCandOrderIso X Y) (activeCandOrderIso X Y) from
        C.activeTransformedCharSeries_cumulantHessian_eq X Y τ]
      exact Matrix.inv_submatrix_equiv H (activeCandOrderIso X Y).toEquiv
        (activeCandOrderIso X Y).toEquiv
    ext i₁ i₂
    simp only [MvPowerSeries.criticalInvSubmatrix_apply, hinv_eq, Matrix.submatrix_apply,
      transformedCriticalInvSubmatrix_def, M]
    rfl
  have hG_eq :
      MvPowerSeries.gaussianOrthantIntegral (MvPowerSeries.criticalInvSubmatrix H_act τ_act) =
        MvPowerSeries.gaussianOrthantIntegral M := by
    rw [hM_eq]; exact gaussianOrthantIntegral_submatrix_equiv e_C M
  have hpow_prod : ∀ n : ℕ,
      (∏ i : Fin (X ∪ Y).card, Real.expVec τ_act i ^ (activeMixedThresholdIndex α X Y n i)) =
        (∏ j ∈ S, ζ j ^ Int.toNat (⌈complementThreshold α j * (n : ℝ)⌉ - 1)) *
          (∏ j ∈ Y, ζ j ^ Int.toNat ⌊α j * (n : ℝ)⌋) := fun n ↦ by
    have h1 : (∏ i : Fin (X ∪ Y).card,
        Real.expVec τ_act i ^ (activeMixedThresholdIndex α X Y n i)) =
        ∏ k ∈ X ∪ Y, ζ k ^ (if k ∈ X then
          Int.toNat (⌈complementThreshold α k * (n : ℝ)⌉ - 1) else Int.toNat ⌊α k * (n : ℝ)⌋) := by
      rw [← Finset.prod_coe_sort (X ∪ Y),
        ← Equiv.prod_comp (activeCandOrderIso X Y).toEquiv fun k : ↥(X ∪ Y) ↦
          ζ k.1 ^ (if k.1 ∈ X then
            Int.toNat (⌈complementThreshold α k.1 * (n : ℝ)⌉ - 1) else Int.toNat ⌊α k.1 * (n : ℝ)⌋)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      set k := activeCandOrderIso X Y i
      dsimp only [τ_act, ζ]
      rw [Real.expVec_apply, Real.expVec_apply, OrderIso.coe_toEquiv,
        padActiveZero_of_mem _ _ _ k.2, activeMixedThresholdIndex_apply]
    rw [h1, Finset.prod_union hXY]
    congr 1
    · have hX_eq : (∏ k ∈ X, ζ k ^ (if k ∈ X then
          Int.toNat (⌈complementThreshold α k * (n : ℝ)⌉ - 1) else Int.toNat ⌊α k * (n : ℝ)⌋)) =
          ∏ k ∈ X, ζ k ^ Int.toNat (⌈complementThreshold α k * (n : ℝ)⌉ - 1) :=
        Finset.prod_congr rfl fun k hk ↦ by simp [hk]
      rw [hX_eq]; symm
      refine Finset.prod_subset (Finset.filter_subset _ X) fun k hkX hkS ↦ ?_
      have hkU : k ∈ X ∪ Y := Finset.mem_union_left Y hkX
      have hle' : Real.exp (padActiveZero X Y τ k) ≤ 1 := by
        rw [padActiveZero_of_mem _ _ _ hkU]
        simpa [Culture.transformedSaddlePoint_apply] using hX_le ⟨k, hkU⟩ hkX
      have hnot : ¬ Real.exp (padActiveZero X Y τ k) < 1 := fun hlt ↦
        hkS (mem_transformedSubcriticalX_iff.mpr ⟨hkX, hlt⟩)
      have heq1 : ζ k = 1 := by
        dsimp only [ζ]; rw [Real.expVec_apply]
        exact le_antisymm hle' (not_lt.mp hnot)
      rw [heq1, one_pow]
    · refine Finset.prod_congr rfl fun k hk ↦ by simp [Finset.disjoint_right.mp hXY hk]
  refine (heq.congr_left ((eventually_ge_atTop 1).mono fun n hn ↦ by
    dsimp only; rw [one_mul, ← C.mixedOutcomeProb_eq_coeff_divProdOneSub hXY hα hn])).congr_right
    (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [hpow_prod n, h1_eval, hS_prod, hS_card, C.evalReal_activeTransformedCharSeries_expVec, hG_eq,
    C.det_activeTransformedCharSeries_cumulantHessian_eq]

/-- Compact form of Theorem 8 stated via `C.mixedOutcomeAsymp`. -/
theorem mixedOutcomeProb_isEquivalent_mixedOutcomeAsymp {m : ℕ} [NeZero m] (C : Culture m)
    [C.IsGeneric] {α : Fin (m - 1) → ℝ} (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1)
    {X Y : Finset (Fin (m - 1))} (hXY : Disjoint X Y)
    (hX_le : ∀ k : ↥(X ∪ Y), k.1 ∈ X → C.transformedSaddlePoint X Y α k ≤ 1)
    (hY_lt : ∀ k : ↥(X ∪ Y), k.1 ∈ Y → C.transformedSaddlePoint X Y α k < 1) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ C.mixedOutcomeProb α n X Y)
      (C.mixedOutcomeAsymp α X Y) :=
  C.mixedOutcomeProb_isEquivalent hα hXY hX_le hY_lt

/-- Iterative Supercriticality Reduction Asymptotic Corollary (`arxiv.tex` line 1393):
for any generic culture $C$ and $\bm{\alpha} \in (0, 1)^{m-1}$, `C.alphaWinnerProb α n` equals
an explicit finite signed sum of mixed-outcome terms `(t.1 : ℝ) * C.mixedOutcomeProb α n X Y`
satisfying Theorem 8, with total error relative to the signed sum of
`C.mixedOutcomeAsymp` bounded by `o(∑_{t ∈ L} C.mixedOutcomeAsymp α t.2.1 t.2.2)`. -/
theorem exists_subcritical_signed_sum_alphaWinnerProb_isEquivalent {m : ℕ} [NeZero m]
    (C : Culture m) [C.IsGeneric] {α : Fin (m - 1) → ℝ}
    (hα : ∀ j : Fin (m - 1), α j ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ L : List (ℤ × Finset (Fin (m - 1)) × Finset (Fin (m - 1))),
      (∀ t ∈ L, (t.1 = 1 ∨ t.1 = -1) ∧ Disjoint t.2.1 t.2.2 ∧ ∀ k : ↥(t.2.1 ∪ t.2.2),
        (k.1 ∈ t.2.1 → C.transformedSaddlePoint t.2.1 t.2.2 α k ≤ 1) ∧
          (k.1 ∈ t.2.2 → C.transformedSaddlePoint t.2.1 t.2.2 α k < 1)) ∧
      (∀ n : ℕ, C.alphaWinnerProb α n =
        (L.map fun t ↦ (t.1 : ℝ) * C.mixedOutcomeProb α n t.2.1 t.2.2).sum) ∧
      (∀ t ∈ L, Asymptotics.IsEquivalent atTop
        (fun n ↦ C.mixedOutcomeProb α n t.2.1 t.2.2)
        (C.mixedOutcomeAsymp α t.2.1 t.2.2)) ∧
      ((fun n : ℕ ↦ C.alphaWinnerProb α n -
          (L.map fun t ↦ (t.1 : ℝ) * C.mixedOutcomeAsymp α t.2.1 t.2.2 n).sum) =o[atTop]
        (fun n : ℕ ↦ (L.map fun t ↦ C.mixedOutcomeAsymp α t.2.1 t.2.2 n).sum)) := by
  obtain ⟨L, hL_prop, hL_sum⟩ := C.exists_subcritical_signed_sum_alphaWinnerProb hα
  have hL_equiv : ∀ t ∈ L, Asymptotics.IsEquivalent atTop
      (fun n ↦ C.mixedOutcomeProb α n t.2.1 t.2.2)
      (C.mixedOutcomeAsymp α t.2.1 t.2.2) := fun t ht ↦ by
    obtain ⟨_, hdisj, hbd⟩ := hL_prop t ht
    exact C.mixedOutcomeProb_isEquivalent_mixedOutcomeAsymp hα hdisj
      (fun k hk ↦ (hbd k).1 hk) (fun k hk ↦ (hbd k).2 hk)
  refine ⟨L, hL_prop, hL_sum, hL_equiv, ?_⟩
  have hlo : ∀ (L' : List (ℤ × Finset (Fin (m - 1)) × Finset (Fin (m - 1)))),
      (∀ t ∈ L', (t.1 = 1 ∨ t.1 = -1) ∧ Disjoint t.2.1 t.2.2 ∧ ∀ k : ↥(t.2.1 ∪ t.2.2),
        (k.1 ∈ t.2.1 → C.transformedSaddlePoint t.2.1 t.2.2 α k ≤ 1) ∧
          (k.1 ∈ t.2.2 → C.transformedSaddlePoint t.2.1 t.2.2 α k < 1)) →
      (∀ t ∈ L', Asymptotics.IsEquivalent atTop
        (fun n ↦ C.mixedOutcomeProb α n t.2.1 t.2.2)
        (C.mixedOutcomeAsymp α t.2.1 t.2.2)) →
      (fun n : ℕ ↦ (L'.map fun t ↦ (t.1 : ℝ) * C.mixedOutcomeProb α n t.2.1 t.2.2).sum -
          (L'.map fun t ↦ (t.1 : ℝ) * C.mixedOutcomeAsymp α t.2.1 t.2.2 n).sum) =o[atTop]
        (fun n : ℕ ↦ (L'.map fun t ↦ C.mixedOutcomeAsymp α t.2.1 t.2.2 n).sum) := by
    intro L' hL'p hL'e
    induction L' with
    | nil => simp
    | cons t ts ih =>
      have ht_mem : t ∈ t :: ts := List.mem_cons_self
      obtain ⟨_, hdisj, hbd⟩ := hL'p t ht_mem
      have hts_nn : ∀ᶠ n : ℕ in atTop,
          0 ≤ (ts.map fun u ↦ C.mixedOutcomeAsymp α u.2.1 u.2.2 n).sum := by
        filter_upwards [eventually_ge_atTop 1] with n hn1
        refine List.sum_nonneg fun y hy ↦ ?_
        rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
        obtain ⟨_, hdu, hbu⟩ := hL'p u (List.mem_cons_of_mem t hu)
        exact (C.mixedOutcomeAsymp_pos hdu (fun k hk ↦ (hbu k).2 hk) hn1).le
      have ht_pos : ∀ᶠ n : ℕ in atTop, 0 ≤ C.mixedOutcomeAsymp α t.2.1 t.2.2 n := by
        filter_upwards [eventually_ge_atTop 1] with n hn1
        exact (C.mixedOutcomeAsymp_pos hdisj (fun k hk ↦ (hbd k).2 hk) hn1).le
      let G : ℕ → ℝ := fun n ↦
        ((t :: ts).map fun u ↦ C.mixedOutcomeAsymp α u.2.1 u.2.2 n).sum
      have hG_t : C.mixedOutcomeAsymp α t.2.1 t.2.2 =O[atTop] G := by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [ht_pos, hts_nn] with n htn htsn
        simp only [G, List.map_cons, List.sum_cons, one_mul, Real.norm_eq_abs]
        rw [abs_of_nonneg htn, abs_of_nonneg (add_nonneg htn htsn)]
        linarith
      have hG_ts : (fun n ↦ (ts.map fun u ↦ C.mixedOutcomeAsymp α u.2.1 u.2.2 n).sum)
          =O[atTop] G := by
        refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
        filter_upwards [ht_pos, hts_nn] with n htn htsn
        simp only [G, List.map_cons, List.sum_cons, one_mul, Real.norm_eq_abs]
        rw [abs_of_nonneg htsn, abs_of_nonneg (add_nonneg htn htsn)]
        linarith
      have hhead : (fun n : ℕ ↦ (t.1 : ℝ) * C.mixedOutcomeProb α n t.2.1 t.2.2 -
          (t.1 : ℝ) * C.mixedOutcomeAsymp α t.2.1 t.2.2 n) =o[atTop] G :=
        (((hL'e t ht_mem).isLittleO.const_mul_left (t.1 : ℝ)).trans_isBigO hG_t).congr_left
          fun n ↦ by simp only [Pi.sub_apply]; ring
      have htail : (fun n : ℕ ↦ (ts.map fun u ↦ (u.1 : ℝ) *
            C.mixedOutcomeProb α n u.2.1 u.2.2).sum -
          (ts.map fun u ↦ (u.1 : ℝ) * C.mixedOutcomeAsymp α u.2.1 u.2.2 n).sum) =o[atTop] G :=
        (ih (fun u hu ↦ hL'p u (List.mem_cons_of_mem t hu))
          (fun u hu ↦ hL'e u (List.mem_cons_of_mem t hu))).trans_isBigO hG_ts
      refine (hhead.add htail).congr_left fun n ↦ ?_
      simp only [List.map_cons, List.sum_cons]; ring
  exact (hlo L hL_prop hL_equiv).congr_left fun n ↦ by rw [hL_sum n]

end Culture

export Culture (transformedSubcriticalX transformedSubcriticalX_def mem_transformedSubcriticalX_iff
  transformedCriticalX transformedCriticalX_def mem_transformedCriticalX_iff
  transformedCumulantHessian transformedCumulantHessian_def transformedCumulantHessian_apply
  activeTransformedCharSeries_cumulantHessian_eq posDef_transformedCumulantHessian
  det_activeTransformedCharSeries_cumulantHessian_eq transformedCriticalInvSubmatrix
  transformedCriticalInvSubmatrix_def posDef_transformedCriticalInvSubmatrix
  mixedOutcomeAsymp mixedOutcomeAsymp_def mixedOutcomeAsymp_pos
  mixedOutcomeProb_isEquivalent mixedOutcomeProb_isEquivalent_mixedOutcomeAsymp
  exists_subcritical_signed_sum_alphaWinnerProb_isEquivalent)

end Papers.arxiv_2505_06028

end
