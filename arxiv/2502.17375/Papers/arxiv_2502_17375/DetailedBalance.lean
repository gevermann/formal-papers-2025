module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "The
   adaptation property in non-equilibrium chemical systems", arXiv:2502.17375 (v1),
   https://arxiv.org/abs/2502.17375. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17375.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Detailed Balance Energy Characterization and Stoichiometric Orthogonality

Establishes the energy characterization of detailed-balanced kinetic systems and their positive
steady states (Lemma 2.5 / `\label{lem:db special ss}`), the factored detailed-balance flux
identity (equation `\eqref{flux DB}`), the acyclic detailed-balance criterion used in Section 4.3,
and the counterexample witnessing the omitted orthogonal complement in equation `\eqref{eq:stochio}`
of Franco and Velázquez (`arXiv:2502.17375v1`).

## Main declarations

- `Papers.arxiv_2502_17375.KineticSystem.exists_isEnergy_of_detailedBalance`: every
  detailed-balanced kinetic system admits an energy vector $E \in \mathbb{R}^N$.
- `Papers.arxiv_2502_17375.KineticSystem.isEnergy_sub_mem_conservationSpace`,
  `Papers.arxiv_2502_17375.KineticSystem.isEnergy_add_of_mem_conservationSpace`: energies form
  an affine translate of the conservation space $\mathcal{M}$.
- `Papers.arxiv_2502_17375.KineticSystem.reactionFlux_eq_of_isEnergy`: factored flux identity
  $J_R(n) = \mathcal{K}(R)\alpha_R \bigl(\prod_{i \in I(R)} (n_i e^{E_i})^{-R(i)} -
  \prod_{i \in F(R)} (n_i e^{E_i})^{R(i)}\bigr)$.
- `Papers.arxiv_2502_17375.KineticSystem.isPositiveSteadyState_iff_exists_isEnergy`: Lemma 2.5
  characterizing positive steady states of a detailed-balanced kinetic system as $N^* = e^{-E}$.
- `Papers.arxiv_2502_17375.KineticSystem.detailedBalance_of_linearIndependent_reducedReactions`:
  any bidirectional kinetic system with linearly independent reduced reaction vectors satisfies
  detailed balance for every positive rate function.
- `Papers.arxiv_2502_17375.erratum_eq_stochio_not_orthogonal`: explicit counterexample showing
  that a nonzero reaction vector $R \in \mathrm{span}\,\mathcal{R}$ is not orthogonal to
  $\mathcal{R}$.

## Source correspondence

- `main.tex` (`arXiv:2502.17375v1`):
  - Section 2.1, Eq. `\eqref{eq:stochio}` (lines 340--350): `erratum_eq_stochio_not_orthogonal`.
  - Section 2.2, Lemma `\label{lem:db special ss}` (lines 406--427):
    `exists_isEnergy_of_detailedBalance`, `isEnergy_sub_mem_conservationSpace`,
    `isEnergy_add_of_mem_conservationSpace`, `isPositiveSteadyState_iff_exists_isEnergy`.
  - Section 3.2, Eq. `\eqref{flux DB}` (line 636): `reactionFlux_eq_of_isEnergy`.
  - Section 4.3 (line 1235): `detailedBalance_of_linearIndependent_reducedReactions`.

## Formalization Notes

- Equation `\eqref{eq:stochio}` (line 343) omits the orthogonal complement `^\perp`;
  `erratum_eq_stochio_not_orthogonal` witnesses that a nonzero reaction in
  $\mathrm{span}\,\mathcal{R}$ fails $m^T R = 0$.
-/

public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2502_17375

private lemma sub_mul_log_div_nonpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * Real.log (b / a) ≤ 0 := by
  rcases le_or_gt a b with hab | hba
  · have hlog : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) hlog
  · have hlog : Real.log (b / a) ≤ 0 :=
      Real.log_nonpos (div_pos hb ha).le ((div_le_one ha).mpr hba.le)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hba.le) hlog

private lemma sub_mul_log_div_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * Real.log (b / a) = 0 ↔ a = b := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hsub | hlog
    · exact sub_eq_zero.mp hsub
    · have h1 : b / a = 1 := by
        have hexp := congrArg Real.exp hlog
        rwa [Real.exp_log (div_pos hb ha), Real.exp_zero] at hexp
      exact ((div_eq_one_iff_eq ha.ne').mp h1).symm
  · rintro rfl
    simp

namespace KineticSystem

variable {N : ℕ} (S : KineticSystem N)

/-- If `S` satisfies detailed balance, then `E i := -Real.log (nbar i)` defines an energy vector
of `S` from any detailed-balance equilibrium `nbar`. -/
theorem exists_isEnergy_of_detailedBalance (hdb : S.SatisfiesDetailedBalance) :
    ∃ E : Fin N → ℝ, S.IsEnergy E := by
  rw [satisfiesDetailedBalance_def] at hdb
  rcases hdb with ⟨hbi, nbar, hnbar_pos, hbal⟩
  refine ⟨fun i ↦ -Real.log (nbar i), ?_⟩
  rw [S.isEnergy_iff_rate_eq hbi]
  intro R hR
  have hEexp : (fun i ↦ Real.exp (-(-Real.log (nbar i)))) = nbar := by
    ext i
    rw [neg_neg, Real.exp_log (hnbar_pos i)]
  have hdiv := reactantMonomial_div_productMonomial_exp_neg R (fun i ↦ -Real.log (nbar i))
  rw [hEexp] at hdiv
  rw [← hdiv]
  have hp : 0 < productMonomial R nbar := productMonomial_pos R hnbar_pos
  have hEq := hbal R hR
  field_simp [hp.ne']
  linarith

/-- Any two energies of a kinetic system differ by a conservation law in $\mathcal{M}$. -/
theorem isEnergy_sub_mem_conservationSpace (hbi : S.IsBidirectional) {E₁ E₂ : Fin N → ℝ}
    (h₁ : S.IsEnergy E₁) (h₂ : S.IsEnergy E₂) :
    E₁ - E₂ ∈ S.conservationSpace := by
  rw [mem_conservationSpace_iff]
  intro R hR
  have e1 := S.isEnergy_forall_reactions hbi h₁ hR
  have e2 := S.isEnergy_forall_reactions hbi h₂ hR
  have hdiff : ∑ i : Fin N, (R i : ℝ) * E₁ i - ∑ i : Fin N, (R i : ℝ) * E₂ i = 0 := by
    linarith
  simp only [dotProduct, Pi.sub_apply]
  have hrew : ∑ i : Fin N, (E₁ i - E₂ i) * (R i : ℝ) =
      ∑ i : Fin N, (R i : ℝ) * E₁ i - ∑ i : Fin N, (R i : ℝ) * E₂ i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrew, hdiff]

/-- Adding any conservation law $m \in \mathcal{M}$ to an energy $E$ produces another energy. -/
theorem isEnergy_add_of_mem_conservationSpace {E m : Fin N → ℝ}
    (hE : S.IsEnergy E) (hm : m ∈ S.conservationSpace) :
    S.IsEnergy (E + m) := by
  rw [isEnergy_def] at hE ⊢
  intro R hR
  rw [hE R hR]
  have hmR : ∑ i : Fin N, m i * (R i : ℝ) = 0 :=
    (S.mem_conservationSpace_iff.mp hm) R (S.reducedReactions_subset hR)
  have hrew : ∑ i : Fin N, (R i : ℝ) * (E + m) i =
      ∑ i : Fin N, (R i : ℝ) * E i + ∑ i : Fin N, m i * (R i : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  rw [hrew, hmR, add_zero]

/-- An energy vector `E` yields detailed balance at the positive equilibrium $n_i = e^{-E_i}$. -/
theorem satisfiesDetailedBalance_of_isEnergy (hbi : S.IsBidirectional) {E : Fin N → ℝ}
    (hE : S.IsEnergy E) : S.SatisfiesDetailedBalance := by
  rw [satisfiesDetailedBalance_def]
  refine ⟨hbi, fun i ↦ Real.exp (-E i), fun i ↦ Real.exp_pos _, fun R hR ↦ ?_⟩
  rw [(S.isEnergy_iff_rate_eq hbi E).mp hE R hR]
  have hdiv := reactantMonomial_div_productMonomial_exp_neg R E
  have hp : 0 < productMonomial R (fun i ↦ Real.exp (-E i)) :=
    productMonomial_pos R fun _ ↦ Real.exp_pos _
  rw [← hdiv]
  field_simp [hp.ne']

/-- The reference equilibrium weight $\alpha_R(E) = \prod_{i \in I(R)} e^{E(i) R(i)}$. -/
noncomputable def energyWeight (R : Fin N → ℤ) (E : Fin N → ℝ) : ℝ :=
  reactantMonomial R (fun i ↦ Real.exp (-E i))

theorem energyWeight_def (R : Fin N → ℤ) (E : Fin N → ℝ) :
    energyWeight R E = reactantMonomial R (fun i ↦ Real.exp (-E i)) := by rfl

/-- Exponential sum representation of the equilibrium weight $\alpha_R(E)$. -/
theorem energyWeight_eq_exp (R : Fin N → ℤ) (E : Fin N → ℝ) :
    energyWeight R E = Real.exp (∑ i ∈ initialSet R, (R i : ℝ) * E i) :=
  reactantMonomial_exp_neg R E

/-- Every equilibrium weight $\alpha_R(E)$ is strictly positive. -/
theorem energyWeight_pos (R : Fin N → ℤ) (E : Fin N → ℝ) :
    0 < energyWeight R E :=
  reactantMonomial_pos R fun _ ↦ Real.exp_pos _

/-- Factored detailed-balance reaction flux identity: for any energy `E` of a bidirectional
kinetic system and any $R \in \mathcal{R}_s$,
$J_R(n) = \mathcal{K}(R)\,\alpha_R(E)\bigl(\prod_{i \in I(R)} (n_i e^{E_i})^{-R(i)} -
\prod_{i \in F(R)} (n_i e^{E_i})^{R(i)}\bigr)$. -/
theorem reactionFlux_eq_of_isEnergy (hbi : S.IsBidirectional) {E : Fin N → ℝ}
    (hE : S.IsEnergy E) {R : Fin N → ℤ} (hR : R ∈ S.reducedReactions) (n : Fin N → ℝ) :
    S.reactionFlux R n =
      S.rate R * energyWeight R E *
        (reactantMonomial R (fun i ↦ n i * Real.exp (E i)) -
          productMonomial R (fun i ↦ n i * Real.exp (E i))) := by
  have hrate := (S.isEnergy_iff_rate_eq hbi E).mp hE R hR
  have hsplit : n = fun i ↦ Real.exp (-E i) * (n i * Real.exp (E i)) := by
    ext i
    rw [mul_comm (n i), ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hrec : reactantMonomial R n =
      energyWeight R E * reactantMonomial R (fun i ↦ n i * Real.exp (E i)) := by
    conv_lhs => rw [hsplit]
    rw [reactantMonomial_mul, energyWeight_def]
  have hprod : productMonomial R n =
      productMonomial R (fun i ↦ Real.exp (-E i)) *
        productMonomial R (fun i ↦ n i * Real.exp (E i)) := by
    conv_lhs => rw [hsplit]
    rw [productMonomial_mul]
  have hbal : Real.exp (∑ i : Fin N, (R i : ℝ) * E i) *
      productMonomial R (fun i ↦ Real.exp (-E i)) = energyWeight R E := by
    rw [← reactantMonomial_div_productMonomial_exp_neg R E]
    have hp : 0 < productMonomial R (fun i ↦ Real.exp (-E i)) :=
      productMonomial_pos R fun _ ↦ Real.exp_pos _
    rw [div_mul_cancel₀ _ hp.ne', energyWeight_def]
  rw [reactionFlux_def, hrate, hrec, hprod]
  calc
    S.rate R * (energyWeight R E * reactantMonomial R (fun i ↦ n i * Real.exp (E i))) -
        S.rate R * Real.exp (∑ i : Fin N, (R i : ℝ) * E i) *
          (productMonomial R (fun i ↦ Real.exp (-E i)) *
            productMonomial R (fun i ↦ n i * Real.exp (E i)))
        = S.rate R * energyWeight R E * reactantMonomial R (fun i ↦ n i * Real.exp (E i)) -
            S.rate R * (Real.exp (∑ i : Fin N, (R i : ℝ) * E i) *
              productMonomial R (fun i ↦ Real.exp (-E i))) *
              productMonomial R (fun i ↦ n i * Real.exp (E i)) := by ring
    _ = S.rate R * energyWeight R E *
          (reactantMonomial R (fun i ↦ n i * Real.exp (E i)) -
            productMonomial R (fun i ↦ n i * Real.exp (E i))) := by
          rw [hbal]; ring

/-- At an equilibrium $n = e^{-E}$ where `E` is an energy, every reduced reaction flux vanishes. -/
theorem reactionFlux_exp_neg_eq_zero (hbi : S.IsBidirectional) {E : Fin N → ℝ}
    (hE : S.IsEnergy E) {R : Fin N → ℤ} (hR : R ∈ S.reducedReactions) :
    S.reactionFlux R (fun i ↦ Real.exp (-E i)) = 0 := by
  rw [S.reactionFlux_eq_of_isEnergy hbi hE hR]
  have h1 : (fun i ↦ Real.exp (-E i) * Real.exp (E i)) = fun _ ↦ (1 : ℝ) := by
    ext i
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1]
  simp [reactantMonomial_def, productMonomial_def]

/-- In a kinetic system satisfying detailed balance, a strictly positive vector
$N^* \in \mathbb{R}_+^N$ is a steady state of `S.drift` if and only if $N^*_i = e^{-E(i)}$ for an
energy vector $E \in \mathbb{R}^N$. -/
theorem isPositiveSteadyState_iff_exists_isEnergy (hdb : S.SatisfiesDetailedBalance)
    (nstar : Fin N → ℝ) :
    S.IsPositiveSteadyState nstar ↔
      ∃ E : Fin N → ℝ, S.IsEnergy E ∧ nstar = fun i ↦ Real.exp (-E i) := by
  have hbi := hdb.isBidirectional
  rw [isPositiveSteadyState_def]
  constructor
  · rintro ⟨hpos, hdrift⟩
    obtain ⟨E₀, hE₀⟩ := S.exists_isEnergy_of_detailedBalance hdb
    let u : Fin N → ℝ := fun i ↦ nstar i * Real.exp (E₀ i)
    have hu_pos : ∀ i, 0 < u i := fun i ↦ mul_pos (hpos i) (Real.exp_pos _)
    have hdot : (fun i ↦ Real.log (u i)) ⬝ᵥ S.fluxDrift nstar = 0 := by
      rw [S.fluxDrift_eq_drift hbi, hdrift, dotProduct_zero]
    have hsum : ∑ R ∈ S.reducedReactions,
        S.rate R * energyWeight R E₀ *
          ((reactantMonomial R u - productMonomial R u) *
            Real.log (productMonomial R u / reactantMonomial R u)) = 0 := by
      have hterm : ∀ R ∈ S.reducedReactions,
          (∑ i : Fin N, Real.log (u i) * (R i : ℝ)) * S.reactionFlux R nstar =
            S.rate R * energyWeight R E₀ *
              ((reactantMonomial R u - productMonomial R u) *
                Real.log (productMonomial R u / reactantMonomial R u)) := by
        intro R hR
        have ha : 0 < reactantMonomial R u := reactantMonomial_pos R hu_pos
        have hb : 0 < productMonomial R u := productMonomial_pos R hu_pos
        have hlog : ∑ i : Fin N, Real.log (u i) * (R i : ℝ) =
            Real.log (productMonomial R u / reactantMonomial R u) := by
          have hlog_eq : Real.log (productMonomial R u / reactantMonomial R u) =
              Real.log (productMonomial R u) - Real.log (reactantMonomial R u) :=
            Real.log_div hb.ne' ha.ne'
          rw [hlog_eq, productMonomial_def, reactantMonomial_def,
            Real.log_prod (fun i _ ↦ (pow_pos (hu_pos i) _).ne'),
            Real.log_prod (fun i _ ↦ (pow_pos (hu_pos i) _).ne')]
          have hF : ∑ i ∈ finalSet R, Real.log (u i ^ (R i).toNat) =
              ∑ i ∈ finalSet R, Real.log (u i) * (R i : ℝ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [mem_finalSet] at hi
            rw [Real.log_pow, mul_comm]
            congr 1
            have hc : ((R i).toNat : ℤ) = R i := Int.toNat_of_nonneg (by omega)
            exact_mod_cast hc
          have hI : ∑ i ∈ initialSet R, Real.log (u i ^ (-R i).toNat) =
              -∑ i ∈ initialSet R, Real.log (u i) * (R i : ℝ) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [mem_initialSet] at hi
            rw [Real.log_pow]
            have hc : ((-R i).toNat : ℤ) = -R i := Int.toNat_of_nonneg (by omega)
            have hcr : ((-R i).toNat : ℝ) = -(R i : ℝ) := by exact_mod_cast hc
            rw [hcr]
            ring
          rw [hF, hI, sub_neg_eq_add, add_comm,
            ← Finset.sum_union (disjoint_initialSet_finalSet R), initialSet_union_finalSet]
          refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
          rw [mem_reactionDomain, not_not] at hi
          simp [hi]
        rw [hlog, S.reactionFlux_eq_of_isEnergy hbi hE₀ hR nstar]
        ring
      have hrew : (fun i ↦ Real.log (u i)) ⬝ᵥ S.fluxDrift nstar =
          ∑ R ∈ S.reducedReactions,
            (∑ i : Fin N, Real.log (u i) * (R i : ℝ)) * S.reactionFlux R nstar := by
        simp only [dotProduct, fluxDrift_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hrew] at hdot
      rw [← Finset.sum_congr rfl hterm, hdot]
    have hnonpos : ∀ R ∈ S.reducedReactions,
        S.rate R * energyWeight R E₀ *
          ((reactantMonomial R u - productMonomial R u) *
            Real.log (productMonomial R u / reactantMonomial R u)) ≤ 0 := by
      intro R hR
      have hw : 0 ≤ S.rate R * energyWeight R E₀ :=
        mul_nonneg (S.rate_pos R (S.reducedReactions_subset hR)).le (energyWeight_pos R E₀).le
      exact mul_nonpos_of_nonneg_of_nonpos hw
        (sub_mul_log_div_nonpos (reactantMonomial_pos R hu_pos) (productMonomial_pos R hu_pos))
    have hall_zero : ∀ R ∈ S.reducedReactions,
        S.rate R * energyWeight R E₀ *
          ((reactantMonomial R u - productMonomial R u) *
            Real.log (productMonomial R u / reactantMonomial R u)) = 0 := by
      intro R hR
      have hneg := Finset.sum_eq_zero_iff_of_nonneg (s := S.reducedReactions)
        (f := fun R ↦ -(S.rate R * energyWeight R E₀ *
          ((reactantMonomial R u - productMonomial R u) *
            Real.log (productMonomial R u / reactantMonomial R u))))
        (fun R hR ↦ neg_nonneg.mpr (hnonpos R hR))
      have hsum_neg : ∑ R ∈ S.reducedReactions, -(S.rate R * energyWeight R E₀ *
          ((reactantMonomial R u - productMonomial R u) *
            Real.log (productMonomial R u / reactantMonomial R u))) = 0 := by
        rw [Finset.sum_neg_distrib, hsum, neg_zero]
      exact neg_eq_zero.mp (hneg.mp hsum_neg R hR)
    refine ⟨fun i ↦ -Real.log (nstar i), ?_, ?_⟩
    · rw [S.isEnergy_iff_rate_eq hbi]
      intro R hR
      have hterm0 := hall_zero R hR
      have hwpos : 0 < S.rate R * energyWeight R E₀ :=
        mul_pos (S.rate_pos R (S.reducedReactions_subset hR)) (energyWeight_pos R E₀)
      have hlog0 : (reactantMonomial R u - productMonomial R u) *
          Real.log (productMonomial R u / reactantMonomial R u) = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left hwpos.ne'
      have heq_u : reactantMonomial R u = productMonomial R u :=
        (sub_mul_log_div_eq_zero_iff (reactantMonomial_pos R hu_pos)
          (productMonomial_pos R hu_pos)).mp hlog0
      have hflux0 : S.reactionFlux R nstar = 0 := by
        rw [S.reactionFlux_eq_of_isEnergy hbi hE₀ hR nstar, heq_u, sub_self, mul_zero]
      rw [reactionFlux_def] at hflux0
      have hbal : S.rate R * reactantMonomial R nstar = S.rate (-R) * productMonomial R nstar :=
        sub_eq_zero.mp hflux0
      have hdiv := reactantMonomial_div_productMonomial_exp_neg R (fun i ↦ -Real.log (nstar i))
      have hEexp : (fun i ↦ Real.exp (-(-Real.log (nstar i)))) = nstar := by
        ext i; rw [neg_neg, Real.exp_log (hpos i)]
      rw [hEexp] at hdiv
      rw [← hdiv]
      have hp : 0 < productMonomial R nstar := productMonomial_pos R hpos
      field_simp [hp.ne']
      linarith
    · ext i
      rw [neg_neg, Real.exp_log (hpos i)]
  · rintro ⟨E, hE, rfl⟩
    refine ⟨fun i ↦ Real.exp_pos _, ?_⟩
    rw [← S.fluxDrift_eq_drift hbi]
    ext i
    rw [fluxDrift_apply]
    refine Finset.sum_eq_zero fun R hR ↦ ?_
    rw [S.reactionFlux_exp_neg_eq_zero hbi hE hR, mul_zero]

/-- If a bidirectional kinetic system has linearly independent reduced reaction vectors (i.e. no
cycles), then every positive choice of reaction rates satisfies detailed balance. -/
theorem detailedBalance_of_linearIndependent_reducedReactions (hbi : S.IsBidirectional)
    (hli : LinearIndependent ℝ (fun (R : S.reducedReactions) (i : Fin N) ↦ (R.1 i : ℝ))) :
    S.SatisfiesDetailedBalance := by
  let A : Matrix S.reducedReactions (Fin N) ℝ := Matrix.of fun R i ↦ (R.1 i : ℝ)
  have hker : LinearMap.ker (Matrix.mulVecLin Aᵀ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hcomb : ∑ R : S.reducedReactions, v R • (fun i : Fin N ↦ (R.1 i : ℝ)) = 0 := by
      ext i
      have hvi := congrFun hv i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, A,
        Matrix.of_apply, Pi.zero_apply] at hvi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hvi]
      refine Finset.sum_congr rfl fun R _ ↦ mul_comm _ _
    have hcoeff := Fintype.linearIndependent_iff.mp hli v hcomb
    exact funext hcoeff
  have hsurj : Function.Surjective (Matrix.mulVecLin A) := by
    have hrange : LinearMap.range (Matrix.mulVecLin A) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_pi]
      have hrank : A.rank = Fintype.card S.reducedReactions := by
        rw [← Matrix.rank_transpose]
        have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Aᵀ)
        rw [hker, finrank_bot, add_zero, Module.finrank_pi] at h1
        exact h1
      exact hrank
    exact LinearMap.range_eq_top.mp hrange
  obtain ⟨E, hE⟩ := hsurj (fun R : S.reducedReactions ↦ S.reactionEnergy R.1)
  refine S.satisfiesDetailedBalance_of_isEnergy hbi (E := E) ((S.isEnergy_def E).mpr fun R hR ↦ ?_)
  have hEq := congrFun hE ⟨R, hR⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply] at hEq
  exact hEq.symm

end KineticSystem

/-! ## Stoichiometric Subspace vs. Orthogonal Complement -/

/-- For any kinetic system `S`, any reaction $R \in \mathcal{R}$ belongs to
$\mathrm{span}\,\mathcal{R}$ (`S.stoichiometricSubspace`) yet satisfies $R^T R > 0$, so
`S.stoichiometricSubspace` is not contained in `S.conservationSpace`. -/
theorem erratum_eq_stochio_not_orthogonal {N : ℕ} (S : KineticSystem N) :
    ∃ v : Fin N → ℝ, v ∈ S.stoichiometricSubspace ∧ v ∉ S.conservationSpace := by
  obtain ⟨R, hR⟩ := S.reactions_nonempty
  refine ⟨fun i ↦ (R i : ℝ), ?_, ?_⟩
  · rw [KineticSystem.stoichiometricSubspace_def]
    exact Submodule.subset_span ⟨R, hR, rfl⟩
  · intro hmem
    have hdot : (fun i ↦ (R i : ℝ)) ⬝ᵥ (fun i ↦ (R i : ℝ)) = 0 :=
      (S.mem_conservationSpace_iff.mp hmem) R hR
    obtain ⟨i₀, hi₀⟩ := reactionDomain_nonempty_of_ne_zero (S.ne_zero_of_mem R hR)
    rw [mem_reactionDomain] at hi₀
    have hpos : 0 < (R i₀ : ℝ) * (R i₀ : ℝ) := by
      have hne : (R i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
      exact mul_self_pos.mpr hne
    have hle : (R i₀ : ℝ) * (R i₀ : ℝ) ≤ ∑ i : Fin N, (R i : ℝ) * (R i : ℝ) :=
      Finset.single_le_sum (f := fun i ↦ (R i : ℝ) * (R i : ℝ))
        (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ i₀)
    simp only [dotProduct] at hdot
    linarith

end Papers.arxiv_2502_17375
