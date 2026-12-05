module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas, Sadok
   Kallel, "Constrained polynomial roots and a modulated approach to Schur stability",
   arXiv:2503.11252, https://arxiv.org/abs/2503.11252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2503_11252.Applications

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Delayed Cournot and $N$-Species Ricker Competition Linearizations (`arXiv:2503.11252`, Section 6)

Formalization of the nonlinear delayed-Cournot local stability linearization and Example 6.3
(`$N$-species Ricker competition model`, `\eqref{Eq-CompetitionModel}`, lines 934–1053) of Ziyad
AlSharawi, Jose S. Cánovas, and Sadok
Kallel, *"Constrained polynomial roots and a modulated approach to Schur stability"*
(`arXiv:2503.11252v1`, `RevisedV4.tex`), proved under standard Lean axioms:

1. **Delayed Cournot local asymptotic stability**:
   Fréchet differentiability `hasFDerivAt_cournotDelayedMap` of the uncurried delayed Cournot
   state map at the positive interior equilibrium `cournotEquilibrium N k a b c₀` (`max 0`
   inactive on a neighborhood of the strictly positive interior equilibrium), and local asymptotic
   stability `isDiscreteLocallyAsymptoticallyStable_cournotDelayed_two` and
   `isDiscreteLocallyAsymptoticallyStable_cournotDelayed_three` for $N = 2$ ($\lambda \in (0, 1]$)
   and $N = 3$ ($\lambda \in (0, 1)$).
2. **$N$-species Ricker competition model (`\eqref{Eq-CompetitionModel}`)**:
   the nonlinear exponential competition map `rickerCompetitionMap`, coexistence equilibrium and
   uniqueness for invertible $A$ (`rickerCompetitionMap_coexistence_unique`), Fréchet
   differentiability `hasFDerivAt_rickerCompetitionMap` with exact Jacobian `1 - t • A`,
   eigenvalue `1 - r` for arbitrary $N$ (`rickerJacobian_eigenvector_and_isRoot`), cubic
   characteristic-polynomial factorization for $N = 3$ (`charpoly_rickerJacobian_three`), local
   asymptotic stability (`isDiscreteLocallyAsymptoticallyStable_rickerCompetitionMap_three`) via
   `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable`, and concrete joint
   non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2503_11252.hasFDerivAt_cournotDelayedMap`,
  `Papers.arxiv_2503_11252.isDiscreteLocallyAsymptoticallyStable_cournotDelayed_two`,
  `Papers.arxiv_2503_11252.isDiscreteLocallyAsymptoticallyStable_cournotDelayed_three`
- `Papers.arxiv_2503_11252.rickerCompetitionMap`,
  `Papers.arxiv_2503_11252.rickerCompetitionMap_coexistence_fixedPt`,
  `Papers.arxiv_2503_11252.rickerCompetitionMap_fixedPt_iff_mulVec`,
  `Papers.arxiv_2503_11252.rickerCompetitionMap_coexistence_unique`,
  `Papers.arxiv_2503_11252.hasFDerivAt_rickerCompetitionMap`,
  `Papers.arxiv_2503_11252.rickerJacobian_eigenvector_and_isRoot`,
  `Papers.arxiv_2503_11252.charpoly_rickerJacobian_three`,
  `Papers.arxiv_2503_11252.isDiscreteLocallyAsymptoticallyStable_rickerCompetitionMap_three`

## Source correspondence

Corresponds to `RevisedV4.tex` (`arXiv:2503.11252v1`), Section 6:

- Example 6.2 (`\label{Ex-2}`, `\eqref{Eq-Theocharis}`, lines 934–983): nonlinear Jacobian
  linearization and local asymptotic stability for $N = 2, 3$.
- Example 6.3 (`\eqref{Eq-CompetitionModel}`, lines 987–1053).

## Formalization Notes

Three discrepancies in Example 6.3 of `RevisedV4.tex` (`arXiv:2503.11252v1`) are repaired in the
statements here and documented with counterexamples in `README.md#formalization-notes` and
`Papers/arxiv_2503_11252/Errata.lean`:

1. **Off-diagonal signs of the Ricker Jacobian $J$ (lines 1022–1030)**: the displayed matrix writes
   $+t a_{ji}$ off the diagonal rather than $-t a_{ji}$ as in $J = I - t A$ (used on line 1036).
2. **Linear factor of the cubic characteristic polynomial (line 1041)**: writes $(x - r + 1)$
   with a missing closing parenthesis instead of $(x - (1 - r)) = (x + r - 1)$.
3. **Missing absolute-value delimiter in Proposition `\label{Pr-MathBiologyExample}` (ii)
   (line 1047)**: omits the closing bar after $b t^2$ in
   $|(r + 2 - 3t)^2 - 1 - (a - 3)t - b t^2| + |r + 2 - 3t|\,|1 + (a - 3)t + b t^2| < 1$.
-/

public section

namespace Papers.arxiv_2503_11252

/-! ### 1. Nonlinear Delayed Cournot Linearization and Local Stability -/

/-- Flattened state-space version of `cournotDelayedMap N k a b lam c` on
`Fin (k + 1) × Fin N → ℝ`. -/
noncomputable def cournotStateMap (N k : ℕ) (a b lam : ℝ) (c : Fin N → ℝ)
    (v : Fin (k + 1) × Fin N → ℝ) : Fin (k + 1) × Fin N → ℝ :=
  Function.uncurry (cournotDelayedMap N k a b lam c (Function.curry v))

theorem cournotStateMap_def (N k : ℕ) (a b lam : ℝ) (c : Fin N → ℝ)
    (v : Fin (k + 1) × Fin N → ℝ) :
    cournotStateMap N k a b lam c v =
      Function.uncurry (cournotDelayedMap N k a b lam c (Function.curry v)) := by rfl

/-- Flattened symmetric interior equilibrium `Function.uncurry (cournotEquilibrium N k a b c₀)`
on `Fin (k + 1) × Fin N → ℝ`. -/
noncomputable def cournotStateEquilibrium (N k : ℕ) (a b c₀ : ℝ) :
    Fin (k + 1) × Fin N → ℝ :=
  fun _ ↦ (a - c₀) / (b * ((N : ℝ) + 1))

theorem cournotStateEquilibrium_def (N k : ℕ) (a b c₀ : ℝ) :
    cournotStateEquilibrium N k a b c₀ =
      fun _ ↦ (a - c₀) / (b * ((N : ℝ) + 1)) := by rfl

/-- Under `0 ≤ (a - c₀) / (b * (N + 1))` and `b ≠ 0`, `cournotStateEquilibrium` is a fixed point
of `cournotStateMap`. -/
theorem cournotStateMap_fixedPt {N k : ℕ} {a b lam c₀ : ℝ} (hb : b ≠ 0)
    (hx_nonneg : 0 ≤ (a - c₀) / (b * ((N : ℝ) + 1))) :
    cournotStateMap N k a b lam (fun _ ↦ c₀) (cournotStateEquilibrium N k a b c₀) =
      cournotStateEquilibrium N k a b c₀ := by
  have hcur : Function.curry (cournotStateEquilibrium N k a b c₀) =
      cournotEquilibrium N k a b c₀ := by
    ext m i
    rw [Function.curry_apply, cournotStateEquilibrium_def, cournotEquilibrium_def]
  have hfix := cournotDelayedMap_fixedPt (k := k) (lam := lam) hb hx_nonneg
  ext ⟨m, i⟩
  rw [cournotStateMap_def, Function.uncurry_apply_pair, hcur, hfix, cournotEquilibrium_def,
    cournotStateEquilibrium_def]

/-- Exact Fréchet derivative of `cournotStateMap` at the strictly positive symmetric interior
equilibrium `cournotStateEquilibrium N k a b c₀`: the Jacobian matrix is `cournotJacobian N k lam`.
-/
theorem hasFDerivAt_cournotDelayedMap {N k : ℕ} {a b lam c₀ : ℝ} (hb : b ≠ 0)
    (hx_pos : 0 < (a - c₀) / (b * ((N : ℝ) + 1))) :
    HasFDerivAt (cournotStateMap N k a b lam (fun _ ↦ c₀))
      (Matrix.mulVecLin (cournotJacobian N k lam)).toContinuousLinearMap
      (cournotStateEquilibrium N k a b c₀) := by
  let xstar : Fin (k + 1) × Fin N → ℝ := cournotStateEquilibrium N k a b c₀
  let L : (Fin (k + 1) × Fin N → ℝ) → (Fin (k + 1) × Fin N → ℝ) :=
    fun v r ↦
      if _ : r.1.1 = 0 then
        (1 - lam) * v (0, r.2) +
          lam * ((a - c₀) / (2 * b) -
            (1 / 2) * ∑ j : Fin N, if j = r.2 then 0 else v (⟨k, by omega⟩, j))
      else
        v (⟨r.1.1 - 1, by omega⟩, r.2)
  have hlin_val : ∀ i : Fin N,
      (1 - lam) * xstar (0, i) +
        lam * ((a - c₀) / (2 * b) -
          (1 / 2) * ∑ j : Fin N, if j = i then 0 else xstar (⟨k, by omega⟩, j)) =
      (a - c₀) / (b * ((N : ℝ) + 1)) := by
    intro i
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hsum : (∑ j : Fin N, if j = i then (0 : ℝ) else xstar (⟨k, by omega⟩, j)) =
        ((N : ℝ) - 1) * ((a - c₀) / (b * ((N : ℝ) + 1))) := by
      have hcard : (Finset.univ.erase i : Finset (Fin N)).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hite : (∑ j : Fin N, if j = i then (0 : ℝ) else xstar (⟨k, by omega⟩, j)) =
          ∑ j : Fin N, if j ≠ i then (a - c₀) / (b * ((N : ℝ) + 1)) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : j = i
          · simp [hj]
          · simp [hj, xstar, cournotStateEquilibrium_def]
      rw [hite, ← Finset.sum_filter, Finset.filter_ne', Finset.sum_const, hcard]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact Fin.elim0 i
      · rw [nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
    have hx0 : xstar (0, i) = (a - c₀) / (b * ((N : ℝ) + 1)) := by
      simp [xstar, cournotStateEquilibrium_def]
    rw [hsum, hx0]
    field_simp [hb, hN1]
    ring
  have hcont_row : ∀ i : Fin N, Continuous fun v : Fin (k + 1) × Fin N → ℝ ↦
      (1 - lam) * v (0, i) +
        lam * ((a - c₀) / (2 * b) -
          (1 / 2) * ∑ j : Fin N, if j = i then 0 else v (⟨k, by omega⟩, j)) := by
    intro i
    have hsum_cont : Continuous fun v : Fin (k + 1) × Fin N → ℝ ↦
        ∑ j : Fin N, if j = i then (0 : ℝ) else v (⟨k, by omega⟩, j) := by
      have hsub : ∀ s : Finset (Fin N), Continuous fun v : Fin (k + 1) × Fin N → ℝ ↦
          ∑ j ∈ s, if j = i then (0 : ℝ) else v (⟨k, by omega⟩, j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          by_cases hja : a = i
          · simp only [hja, ↓reduceIte]; exact continuous_const.add ih
          · simp only [hja, ↓reduceIte]; exact (continuous_apply _).add ih
      exact hsub Finset.univ
    exact ((continuous_const.mul (continuous_apply _)).add
      (continuous_const.mul (continuous_const.sub (continuous_const.mul hsum_cont))))
  have hev_all : ∀ᶠ v in nhds xstar, ∀ i : Fin N,
      0 < (1 - lam) * v (0, i) +
        lam * ((a - c₀) / (2 * b) -
          (1 / 2) * ∑ j : Fin N, if j = i then 0 else v (⟨k, by omega⟩, j)) := by
    rw [Filter.eventually_all]
    intro i
    have hopen : IsOpen {v : Fin (k + 1) × Fin N → ℝ |
        0 < (1 - lam) * v (0, i) +
          lam * ((a - c₀) / (2 * b) -
            (1 / 2) * ∑ j : Fin N, if j = i then 0 else v (⟨k, by omega⟩, j))} :=
      isOpen_lt continuous_const (hcont_row i)
    refine hopen.mem_nhds ?_
    change 0 < _
    rw [hlin_val i]
    exact hx_pos
  have hev_eq : cournotStateMap N k a b lam (fun _ ↦ c₀) =ᶠ[nhds xstar] L := by
    filter_upwards [hev_all] with v hv
    ext ⟨m, i⟩
    rw [cournotStateMap_def, Function.uncurry_apply_pair, cournotDelayedMap_def]
    dsimp only [Function.curry_apply, L]
    by_cases hm : m.1 = 0
    · rw [dite_eq_left_iff.mpr (fun h ↦ absurd hm h),
        dite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
      exact max_eq_right (hv i).le
    · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hm),
        dite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
  have hL_fderiv : HasFDerivAt L
      (Matrix.mulVecLin (cournotJacobian N k lam)).toContinuousLinearMap xstar := by
    refine hasFDerivAt_pi'.mpr fun r ↦ ?_
    let proj : (Fin (k + 1) × Fin N) → (Fin (k + 1) × Fin N → ℝ) →L[ℝ] ℝ :=
      fun s ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) s
    have hproj : ∀ s, HasFDerivAt (fun v : Fin (k + 1) × Fin N → ℝ ↦ v s) (proj s) xstar :=
      fun s ↦ (proj s).hasFDerivAt
    by_cases hr0 : r.1.1 = 0
    · have h1 : HasFDerivAt (fun v : Fin (k + 1) × Fin N → ℝ ↦ (1 - lam) * v (0, r.2))
          ((1 - lam) • proj (0, r.2)) xstar :=
        (hproj (0, r.2)).const_mul (1 - lam)
      have hsum_terms : HasFDerivAt
          (fun v : Fin (k + 1) × Fin N → ℝ ↦
            ∑ j : Fin N, if j = r.2 then (0 : ℝ) else v (⟨k, by omega⟩, j))
          (∑ j : Fin N, if j = r.2 then (0 : (Fin (k + 1) × Fin N → ℝ) →L[ℝ] ℝ)
            else proj (⟨k, by omega⟩, j)) xstar := by
        simpa using HasFDerivAt.fun_sum fun j _ ↦ by
          by_cases hj : j = r.2
          · simpa [hj] using hasFDerivAt_const (0 : ℝ) xstar
          · simpa [hj] using hproj (⟨k, by omega⟩, j)
      have h2 : HasFDerivAt
          (fun v : Fin (k + 1) × Fin N → ℝ ↦
            lam * ((a - c₀) / (2 * b) -
              (1 / 2) * ∑ j : Fin N, if j = r.2 then 0 else v (⟨k, by omega⟩, j)))
          (lam • -((1 / 2 : ℝ) •
            ∑ j : Fin N, if j = r.2 then 0 else proj (⟨k, by omega⟩, j))) xstar :=
        ((hsum_terms.const_mul (1 / 2)).const_sub ((a - c₀) / (2 * b))).const_mul lam
      have hrow_fderiv := h1.add h2
      have hfun_eq : (fun v : Fin (k + 1) × Fin N → ℝ ↦ L v r) =
          fun v ↦ (1 - lam) * v (0, r.2) +
            lam * ((a - c₀) / (2 * b) -
              (1 / 2) * ∑ j : Fin N, if j = r.2 then 0 else v (⟨k, by omega⟩, j)) := by
        ext v
        dsimp [L]
        exact dite_eq_left_iff.mpr fun h ↦ absurd hr0 h
      rw [hfun_eq]
      refine hrow_fderiv.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, neg_apply, sum_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, proj, cournotJacobian_def,
        Matrix.of_apply, hr0, ↓reduceIte, smul_eq_mul]
      rw [Fintype.sum_prod_type]
      have hleft : (∑ x : Fin (k + 1), ∑ y : Fin N,
          (if x.1 = 0 ∧ y = r.2 then 1 - lam else 0) * v (x, y)) = (1 - lam) * v (0, r.2) := by
        rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · rw [Finset.sum_eq_single r.2]
          · simp
          · intro y _ hy; simp [hy]
          · intro hy; exact absurd (Finset.mem_univ r.2) hy
        · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by
            have hx0 : x.1 ≠ 0 := fun h ↦ hx (Fin.ext h)
            simp [hx0]
        · intro hx; exact absurd (Finset.mem_univ (0 : Fin (k + 1))) hx
      have hright2 : (∑ x : Fin (k + 1), ∑ y : Fin N,
          (if x.1 = k ∧ y ≠ r.2 then -lam / 2 else 0) * v (x, y)) =
          lam * -(1 / 2 * ∑ j : Fin N, if j = r.2 then 0 else v (⟨k, by omega⟩, j)) := by
        rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (k + 1))]
        · calc
            (∑ y : Fin N, (if (⟨k, by omega⟩ : Fin (k + 1)).1 = k ∧ y ≠ r.2 then
                -lam / 2 else 0) * v (⟨k, by omega⟩, y))
              = ∑ y : Fin N,
                  lam * -((1 / 2 : ℝ) * if y = r.2 then 0 else v (⟨k, by omega⟩, y)) := by
                  refine Finset.sum_congr rfl fun y _ ↦ ?_
                  by_cases hy : y = r.2
                  · simp [hy]
                  · simp only [hy, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
                    ring
            _ = lam * -∑ y : Fin N, (1 / 2 : ℝ) * if y = r.2 then 0 else v (⟨k, by omega⟩, y) := by
                  rw [← Finset.sum_neg_distrib, ← Finset.mul_sum]
            _ = lam * -(1 / 2 * ∑ j : Fin N, if j = r.2 then 0 else v (⟨k, by omega⟩, j)) := by
                  rw [Finset.mul_sum]
        · intro x _ hx
          exact Finset.sum_eq_zero fun j _ ↦ by
            have hxk : x.1 ≠ k := fun h ↦ hx (Fin.ext h)
            simp [hxk]
        · intro hx; exact absurd (Finset.mem_univ (⟨k, by omega⟩ : Fin (k + 1))) hx
      have hsum_split : (∑ x : Fin (k + 1), ∑ y : Fin N,
          ((if x.1 = 0 ∧ y = r.2 then 1 - lam else 0) +
            (if x.1 = k ∧ y ≠ r.2 then -lam / 2 else 0)) * v (x, y)) =
          (∑ x : Fin (k + 1), ∑ y : Fin N,
            (if x.1 = 0 ∧ y = r.2 then 1 - lam else 0) * v (x, y)) +
          (∑ x : Fin (k + 1), ∑ y : Fin N,
            (if x.1 = k ∧ y ≠ r.2 then -lam / 2 else 0) * v (x, y)) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hsum_split, hleft, hright2]
      refine congrArg ((1 - lam) * v (0, r.2) + ·) ?_
      refine congrArg (lam * ·) ?_
      refine congrArg (-·) ?_
      refine congrArg (1 / 2 * ·) ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    · have hfun_eq : (fun v : Fin (k + 1) × Fin N → ℝ ↦ L v r) =
          fun v ↦ v (⟨r.1.1 - 1, by omega⟩, r.2) := by
        ext v
        dsimp [L]
        exact dite_eq_right_iff.mpr fun h ↦ absurd h hr0
      rw [hfun_eq]
      refine (hproj (⟨r.1.1 - 1, by omega⟩, r.2)).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        proj, cournotJacobian_def, Matrix.of_apply, hr0, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      symm
      rw [Finset.sum_eq_single (⟨r.1.1 - 1, by omega⟩ : Fin (k + 1))]
      · rw [Finset.sum_eq_single r.2]
        · simp
        · intro y _ hy; simp [hy]
        · intro hy; exact absurd (Finset.mem_univ r.2) hy
      · intro x _ hx
        exact Finset.sum_eq_zero fun y _ ↦ by
          have hx' : x.1 ≠ r.1.1 - 1 := fun h ↦ hx (Fin.ext h)
          simp [hx']
      · intro hx; exact absurd (Finset.mem_univ (⟨r.1.1 - 1, by omega⟩ : Fin (k + 1))) hx
  exact hL_fderiv.congr_of_eventuallyEq hev_eq

/-- For $N = 2$, $k \ge 0$, $\lambda \in (0, 1]$, and $b \ne 0$ with positive Cournot equilibrium
$(a - c_0) / (3 b) > 0$, the symmetric equilibrium `cournotStateEquilibrium 2 k a b c₀` is
locally asymptotically stable for `cournotStateMap 2 k a b lam (fun _ ↦ c₀)`. -/
theorem isDiscreteLocallyAsymptoticallyStable_cournotDelayed_two (k : ℕ) {a b lam c₀ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hb : b ≠ 0)
    (hx_pos : 0 < (a - c₀) / (b * ((2 : ℕ) + 1))) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (cournotStateMap 2 k a b lam (fun _ ↦ c₀))
      (cournotStateEquilibrium 2 k a b c₀) :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    (cournotStateMap_fixedPt hb hx_pos.le)
    (hasFDerivAt_cournotDelayedMap hb hx_pos)
    (isSchurStable_cournotJacobian_two k hlam0 hlam1)

/-- For $N = 3$, $k \ge 0$, $\lambda \in (0, 1)$, and $b \ne 0$ with positive Cournot equilibrium
$(a - c_0) / (4 b) > 0$, the symmetric equilibrium `cournotStateEquilibrium 3 k a b c₀` is
locally asymptotically stable for `cournotStateMap 3 k a b lam (fun _ ↦ c₀)`. -/
theorem isDiscreteLocallyAsymptoticallyStable_cournotDelayed_three (k : ℕ) {a b lam c₀ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hb : b ≠ 0)
    (hx_pos : 0 < (a - c₀) / (b * ((3 : ℕ) + 1))) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (cournotStateMap 3 k a b lam (fun _ ↦ c₀))
      (cournotStateEquilibrium 3 k a b c₀) :=
  Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    (cournotStateMap_fixedPt hb hx_pos.le)
    (hasFDerivAt_cournotDelayedMap hb hx_pos)
    (isSchurStable_cournotJacobian_three k hlam0 hlam1)

/-! ### 2. Example 6.3: $N$-Species Ricker Competition Model -/

/-- Nonlinear $N$-species discrete-time Ricker competition map
$F_j(x) = x_j \exp(r_j - \sum_{i=0}^{N-1} A_{j i} x_i)$. -/
noncomputable def rickerCompetitionMap {N : ℕ} (r : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ x j * Real.exp (r j - ∑ i : Fin N, A j i * x i)

theorem rickerCompetitionMap_def {N : ℕ} (r : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) :
    rickerCompetitionMap r A x = fun j ↦ x j * Real.exp (r j - ∑ i : Fin N, A j i * x i) := by
  rfl

@[simp, grind =] theorem rickerCompetitionMap_apply {N : ℕ} (r : Fin N → ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) (j : Fin N) :
    rickerCompetitionMap r A x j = x j * Real.exp (r j - ∑ i : Fin N, A j i * x i) := by rfl

/-- If every row of $A$ sums to $a \ne 0$, $r_j = r$, and $t = r / a$, then `(fun _ ↦ t)` is a
coexistence fixed point of `rickerCompetitionMap (fun _ ↦ r) A`. -/
theorem rickerCompetitionMap_coexistence_fixedPt {N : ℕ} {r a : ℝ} (ha : a ≠ 0)
    {A : Matrix (Fin N) (Fin N) ℝ} (hrow : ∀ j : Fin N, ∑ i : Fin N, A j i = a) :
    rickerCompetitionMap (fun _ ↦ r) A (fun _ ↦ r / a) = fun _ ↦ r / a := by
  ext j
  rw [rickerCompetitionMap_apply, ← Finset.sum_mul, hrow j, mul_div_cancel₀ _ ha, sub_self,
    Real.exp_zero, mul_one]

/-- Any nonzero equilibrium $x$ (`∀ j, x j ≠ 0`) of `rickerCompetitionMap (fun _ ↦ r) A`
satisfies the linear system $A x = (r, \dots, r)$ (`\eqref{Eq-CompetitionModel}`). -/
theorem rickerCompetitionMap_fixedPt_iff_mulVec {N : ℕ} {r : ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} {x : Fin N → ℝ} (hx : ∀ j : Fin N, x j ≠ 0) :
    rickerCompetitionMap (fun _ ↦ r) A x = x ↔ A.mulVec x = fun _ ↦ r := by
  constructor
  · intro h
    ext j
    have hj := congrFun h j
    rw [rickerCompetitionMap_apply] at hj
    have hexp : Real.exp (r - ∑ i : Fin N, A j i * x i) = 1 :=
      mul_left_cancel₀ (hx j) (by simpa [mul_one] using hj)
    have hzero : r - ∑ i : Fin N, A j i * x i = 0 :=
      Real.exp_injective (hexp.trans Real.exp_zero.symm)
    rw [Matrix.mulVec, dotProduct]
    linarith
  · intro h
    ext j
    have hj : ∑ i : Fin N, A j i * x i = r := congrFun h j
    rw [rickerCompetitionMap_apply, hj, sub_self, Real.exp_zero, mul_one]

/-- When $A$ is invertible (`A.det ≠ 0`) and every row of $A$ sums to $a \ne 0$, the uniform
state `fun _ ↦ r / a` is the unique nonzero coexistence equilibrium of
`rickerCompetitionMap (fun _ ↦ r) A`. -/
theorem rickerCompetitionMap_coexistence_unique {N : ℕ} {r a : ℝ} (ha : a ≠ 0)
    {A : Matrix (Fin N) (Fin N) ℝ} (hdet : A.det ≠ 0)
    (hrow : ∀ j : Fin N, ∑ i : Fin N, A j i = a) {x : Fin N → ℝ}
    (hx : ∀ j : Fin N, x j ≠ 0) :
    rickerCompetitionMap (fun _ ↦ r) A x = x ↔ x = fun _ ↦ r / a := by
  rw [rickerCompetitionMap_fixedPt_iff_mulVec hx]
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_of_det_ne_zero hdet
  have heq : A.mulVec (fun _ : Fin N ↦ r / a) = fun _ ↦ r := by
    ext j
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_mul, hrow j, mul_div_cancel₀ _ ha]
  exact ⟨fun h ↦ hinj (h.trans heq.symm), fun h ↦ h ▸ heq⟩

/-- Exact Fréchet derivative of `rickerCompetitionMap (fun _ ↦ r) A` at the coexistence
equilibrium `fun _ ↦ t` (when `r = t * a` and each row of `A` sums to `a`): the Jacobian matrix
is `J = 1 - t • A`. -/
theorem hasFDerivAt_rickerCompetitionMap {N : ℕ} {r a t : ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hrow : ∀ j : Fin N, ∑ i : Fin N, A j i = a)
    (hta : t * a = r) :
    HasFDerivAt (rickerCompetitionMap (fun _ ↦ r) A)
      (Matrix.mulVecLin (1 - t • A)).toContinuousLinearMap (fun _ ↦ t) := by
  refine hasFDerivAt_pi'.mpr fun j ↦ ?_
  let proj : Fin N → (Fin N → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i
  have hproj : ∀ i : Fin N, HasFDerivAt (fun x : Fin N → ℝ ↦ x i) (proj i) (fun _ ↦ t) :=
    fun i ↦ (proj i).hasFDerivAt
  have hsum : HasFDerivAt (fun x : Fin N → ℝ ↦ r - ∑ i : Fin N, A j i * x i)
      (-(∑ i : Fin N, A j i • proj i)) (fun _ ↦ t) := by
    have hlin : HasFDerivAt (fun x : Fin N → ℝ ↦ ∑ i : Fin N, A j i * x i)
        (∑ i : Fin N, A j i • proj i) (fun _ ↦ t) := by
      simpa using HasFDerivAt.fun_sum fun i _ ↦ (hproj i).const_mul (A j i)
    exact hlin.const_sub r
  have hexp : HasFDerivAt (fun x : Fin N → ℝ ↦ Real.exp (r - ∑ i : Fin N, A j i * x i))
      (Real.exp (r - ∑ i : Fin N, A j i * t) • (-(∑ i : Fin N, A j i • proj i)))
      (fun _ ↦ t) := hsum.exp
  have hprod := (hproj j).mul hexp
  have hexp0 : Real.exp (r - ∑ i : Fin N, A j i * t) = 1 := by
    rw [← Finset.sum_mul, hrow j, mul_comm a t, hta, sub_self, Real.exp_zero]
  have hcongr : ((1 : ℝ) • proj j + t • ((1 : ℝ) • -(∑ i : Fin N, A j i • proj i))) =
      (ContinuousLinearMap.proj j).comp
        (Matrix.mulVecLin (1 - t • A)).toContinuousLinearMap := by
    ext v
    simp only [add_apply, smul_apply, neg_apply, sum_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_smul, Matrix.mulVec, dotProduct, proj]
    ring
  rw [hexp0] at hprod
  refine hprod.congr_fderiv ?_
  calc
    (fun _ : Fin N ↦ t) j • (1 : ℝ) • -(∑ i : Fin N, A j i • proj i) + (1 : ℝ) • proj j
      = (1 : ℝ) • proj j + t • ((1 : ℝ) • -(∑ i : Fin N, A j i • proj i)) := by
          dsimp only; rw [add_comm]
    _ = (ContinuousLinearMap.proj j).comp
          (Matrix.mulVecLin (1 - t • A)).toContinuousLinearMap := hcongr

/-- Proposition 6.4: whenever every row of $A$ sums to $a$ and
$t \cdot a = r$, the Jacobian matrix $J = 1 - t • A$ at $(t, \dots, t)$ has eigenvector
$V = (1, \dots, 1)$ with eigenvalue $\lambda_1 = 1 - r$, so `1 - r` is a root of `J.charpoly`
whenever $N \ge 1$. -/
theorem rickerJacobian_eigenvector_and_isRoot {N : ℕ} {r a t : ℝ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hrow : ∀ j : Fin N, ∑ i : Fin N, A j i = a)
    (hta : t * a = r) :
    (1 - t • A).mulVec (fun _ : Fin N ↦ (1 : ℝ)) = (1 - r) • (fun _ : Fin N ↦ (1 : ℝ)) ∧
      (1 ≤ N → (1 - t • A).charpoly.IsRoot (1 - r)) := by
  have heig :
      (1 - t • A).mulVec (fun _ : Fin N ↦ (1 : ℝ)) = (1 - r) • (fun _ : Fin N ↦ (1 : ℝ)) := by
    ext j
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, hrow j, hta, Pi.smul_apply]
  refine ⟨heig, fun hN ↦ ?_⟩
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_toLin', Matrix.toLin'_apply']
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let v : Fin N → ℝ := fun _ ↦ 1
  have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congrFun h ⟨0, hN⟩; norm_num [v] at h0
  have heig' : (1 - t • A).mulVecLin v = (1 - r) • v := by exact heig
  have hevec : Module.End.HasEigenvector ((1 - t • A).mulVecLin) (1 - r) v := by
    refine ⟨?_, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    exact heig'
  exact (Module.End.hasEigenvalue_of_hasEigenvector hevec).mem_spectrum

/-- Exact characteristic polynomial of $J = 1 - t • A$ in dimension $N = 3$ for the matrix
$A = \begin{pmatrix} 1 & a_2 & a_3 \\ b_1 & 1 & b_3 \\ c_1 & c_2 & 1 \end{pmatrix}$ with
equal row sums $a = c_1 + c_2 + 1 = b_1 + b_3 + 1 = a_2 + a_3 + 1$, $r = t a$, and
$b = (a_3 - c_1 - 1) b_1 + c_1 a_2 - b_3 + 1$:
$\mathrm{charpoly}(J) = (X - (1 - r))(X^2 - (r + 2 - 3t) X + (1 + (a - 3)t + b t^2))$. -/
theorem charpoly_rickerJacobian_three {a₂ a₃ b₁ b₃ c₁ c₂ t : ℝ}
    (h1 : c₁ + c₂ = b₁ + b₃) (h2 : b₁ + b₃ = a₂ + a₃) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, a₂, a₃], ![b₁, 1, b₃], ![c₁, c₂, 1]]
    let a : ℝ := c₁ + c₂ + 1
    let r : ℝ := t * a
    let b : ℝ := (a₃ - c₁ - 1) * b₁ + c₁ * a₂ - b₃ + 1
    (1 - t • A).charpoly =
      (Polynomial.X - Polynomial.C (1 - r)) *
        (Polynomial.X ^ 2 - Polynomial.C (r + 2 - 3 * t) * Polynomial.X +
          Polynomial.C (1 + (a - 3) * t + b * t ^ 2)) := by
  intro A a r b
  have ha₂ : a₂ = c₁ + c₂ - a₃ := by linarith
  have hb₃ : b₃ = c₁ + c₂ - b₁ := by linarith
  let M : Matrix (Fin 3) (Fin 3) ℝ := 1 - t • A
  have hM_eq : M =
      Matrix.of
        ![![1 - t, -t * a₂, -t * a₃],
          ![-t * b₁, 1 - t, -t * b₃],
          ![-t * c₁, -t * c₂, 1 - t]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, A, neg_mul]
  have hcharM : M.charpoly =
      Polynomial.X ^ 3 - Polynomial.C M.trace * Polynomial.X ^ 2 +
        Polynomial.C ((M 0 0 * M 1 1 - M 0 1 * M 1 0) +
          (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
          (M 1 1 * M 2 2 - M 1 2 * M 2 1)) * Polynomial.X -
        Polynomial.C M.det := by
    rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1),
      map_add, map_sub, map_mul]
    ring
  have htrace : M.trace = (1 - r) + (r + 2 - 3 * t) := by
    rw [hM_eq, Matrix.trace_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hminor :
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
        (M 1 1 * M 2 2 - M 1 2 * M 2 1) =
      (1 - r) * (r + 2 - 3 * t) + (1 + (a - 3) * t + b * t ^ 2) := by
    rw [hM_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [a, r, b]
    rw [ha₂, hb₃]
    ring
  have hdet : M.det = (1 - r) * (1 + (a - 3) * t + b * t ^ 2) := by
    rw [hM_eq, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [a, r, b]
    rw [ha₂, hb₃]
    ring
  change M.charpoly = _
  rw [hcharM, htrace, hminor, hdet]
  simp only [map_add, map_mul, map_sub, map_one]
  ring

/-- Proposition 6.5: for the $3$-species Ricker competition
model with equal carrying capacities $r_1 = r_2 = r_3 = r \in (0, 2)$, normalized intraspecific
coefficients $a_{jj} = 1$, and common row sum
$a = c_1 + c_2 + 1 = b_1 + b_3 + 1 = a_2 + a_3 + 1 > 0$ (so $t = r / a$), if either
(i) $|r + 2 - 3t| + |1 + (a - 3) t + b t^2| < 1$ or
(ii) $|(r + 2 - 3t)^2 - (1 + (a - 3) t + b t^2)| + |r + 2 - 3t| \cdot |1 + (a - 3) t + b t^2| < 1$,
then the coexistence equilibrium $(t, t, t)$ is locally asymptotically stable for
`rickerCompetitionMap`. -/
theorem isDiscreteLocallyAsymptoticallyStable_rickerCompetitionMap_three
    {a₂ a₃ b₁ b₃ c₁ c₂ r : ℝ} (h1 : c₁ + c₂ = b₁ + b₃) (h2 : b₁ + b₃ = a₂ + a₃)
    (ha_pos : 0 < c₁ + c₂ + 1) (hr0 : 0 < r) (hr2 : r < 2)
    (hcond :
      (|r + 2 - 3 * (r / (c₁ + c₂ + 1))| +
          |1 + (c₁ + c₂ + 1 - 3) * (r / (c₁ + c₂ + 1)) +
            ((a₃ - c₁ - 1) * b₁ + c₁ * a₂ - b₃ + 1) * (r / (c₁ + c₂ + 1)) ^ 2| < 1) ∨
      (|(r + 2 - 3 * (r / (c₁ + c₂ + 1))) ^ 2 -
            (1 + (c₁ + c₂ + 1 - 3) * (r / (c₁ + c₂ + 1)) +
              ((a₃ - c₁ - 1) * b₁ + c₁ * a₂ - b₃ + 1) * (r / (c₁ + c₂ + 1)) ^ 2)| +
          |r + 2 - 3 * (r / (c₁ + c₂ + 1))| *
            |1 + (c₁ + c₂ + 1 - 3) * (r / (c₁ + c₂ + 1)) +
              ((a₃ - c₁ - 1) * b₁ + c₁ * a₂ - b₃ + 1) * (r / (c₁ + c₂ + 1)) ^ 2| < 1)) :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, a₂, a₃], ![b₁, 1, b₃], ![c₁, c₂, 1]]
    let t : ℝ := r / (c₁ + c₂ + 1)
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (rickerCompetitionMap (fun _ ↦ r) A)
      (fun _ ↦ t) := by
  intro A t
  let a : ℝ := c₁ + c₂ + 1
  let b : ℝ := (a₃ - c₁ - 1) * b₁ + c₁ * a₂ - b₃ + 1
  let α : ℝ := r + 2 - 3 * t
  let β : ℝ := 1 + (a - 3) * t + b * t ^ 2
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hta : t * a = r := div_mul_cancel₀ r ha_ne
  have hrow : ∀ j : Fin 3, ∑ i : Fin 3, A j i = a := fun j ↦ by
    fin_cases j <;> simp [A, Fin.sum_univ_three, a] <;> linarith
  have hfix : rickerCompetitionMap (fun _ ↦ r) A (fun _ ↦ t) = fun _ ↦ t :=
    rickerCompetitionMap_coexistence_fixedPt ha_ne hrow
  have hf : HasFDerivAt (rickerCompetitionMap (fun _ ↦ r) A)
      (Matrix.mulVecLin (1 - t • A)).toContinuousLinearMap (fun _ ↦ t) :=
    hasFDerivAt_rickerCompetitionMap hrow hta
  have hlin_schur : IsSchurStablePoly (Polynomial.X - Polynomial.C (1 - r)) := by
    rw [isSchurStablePoly_iff]
    intro z hz
    simp only [map_sub, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap, sub_eq_zero] at hz
    have hz' : z = ((1 - r : ℝ) : ℂ) := by push_cast; exact hz
    rw [hz', Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hquad_schur : IsSchurStablePoly (degTwoPoly α β) := by
    rcases hcond with hi | hii
    · exact isSchurStablePoly_degTwoPoly_of_abs_add_lt_one hi
    · refine isSchurStablePoly_degTwoPoly_of_seq_lt_one (j := 1) ?_
      rw [degTwoSeqS_one, degTwoSeqT_one, abs_neg, abs_mul]
      exact hii
  have hchar : (1 - t • A).charpoly =
      (Polynomial.X - Polynomial.C (1 - r)) * degTwoPoly α β := by
    have hc := charpoly_rickerJacobian_three h1 h2 (t := t)
    dsimp only at hc
    rw [hta] at hc
    rw [hc, degTwoPoly_eq]
  have hJ_schur : (1 - t • A).IsSchurStable := by
    rw [isSchurStable_iff_isSchurStablePoly_charpoly, hchar, isSchurStablePoly_mul_iff]
    exact ⟨hlin_schur, hquad_schur⟩
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable hfix hf hJ_schur

/-! ### 3. Concrete Non-Vacuity Witnesses for Section 6 Applications -/

/-- Non-vacuity witness for `isDiscreteLocallyAsymptoticallyStable_cournotDelayed_two`: for
$N = 2$, $k = 1$, $a = 10$, $b = 1$, $c_0 = 2$, $\lambda = 1/2$, all hypotheses hold jointly and
the Cournot equilibrium is locally asymptotically stable. -/
theorem cournotDelayed_two_concrete_stable :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (cournotStateMap 2 1 10 1 (1 / 2) (fun _ ↦ 2))
      (cournotStateEquilibrium 2 1 10 1 2) :=
  isDiscreteLocallyAsymptoticallyStable_cournotDelayed_two 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Non-vacuity witness for `isDiscreteLocallyAsymptoticallyStable_cournotDelayed_three`: for
$N = 3$, $k = 1$, $a = 10$, $b = 1$, $c_0 = 2$, $\lambda = 1/2$, all hypotheses hold jointly and
the Cournot equilibrium is locally asymptotically stable. -/
theorem cournotDelayed_three_concrete_stable :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable
      (cournotStateMap 3 1 10 1 (1 / 2) (fun _ ↦ 2))
      (cournotStateEquilibrium 3 1 10 1 2) :=
  isDiscreteLocallyAsymptoticallyStable_cournotDelayed_three 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Non-vacuity witness for Proposition 6.5 branch (i): for
$a_{ji} = 1/8$ ($j \ne i$), $a_{jj} = 1$, $r = 1$, the matrix $A$ has nonnegative entries and
$\det(A) \ne 0$, condition (i) holds ($69/100 < 1$), and $(4/5, 4/5, 4/5)$ is locally
asymptotically stable. -/
theorem rickerCompetition_three_branch_i_concrete_stable :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 1 / 8, 1 / 8], ![1 / 8, 1, 1 / 8], ![1 / 8, 1 / 8, 1]]
    (∀ i j : Fin 3, 0 ≤ A i j) ∧ A.det ≠ 0 ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (rickerCompetitionMap (fun _ ↦ 1) A) (fun _ ↦ (4 / 5 : ℝ)) := by
  intro A
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A], ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · have hstab := isDiscreteLocallyAsymptoticallyStable_rickerCompetitionMap_three
      (a₂ := 1 / 8) (a₃ := 1 / 8) (b₁ := 1 / 8) (b₃ := 1 / 8) (c₁ := 1 / 8) (c₂ := 1 / 8)
      (r := 1) rfl rfl (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    dsimp only at hstab
    have ht : (1 : ℝ) / ((1 / 8 : ℝ) + 1 / 8 + 1) = 4 / 5 := by norm_num
    rwa [ht] at hstab

/-- Non-vacuity witness for Proposition 6.5 branch (ii): for
$a_{ji} = 1/5$ ($j \ne i$), $a_{jj} = 1$, $r = 1$, condition (i) fails ($51/49 \not< 1$) while
branch (ii) holds ($243/343 < 1$), $\det(A) \ne 0$, and $(5/7, 5/7, 5/7)$ is locally
asymptotically stable. -/
theorem rickerCompetition_three_branch_ii_concrete_stable :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 1 / 5, 1 / 5], ![1 / 5, 1, 1 / 5], ![1 / 5, 1 / 5, 1]]
    (∀ i j : Fin 3, 0 ≤ A i j) ∧ A.det ≠ 0 ∧
      ¬ (|(1 : ℝ) + 2 - 3 * (5 / 7)| +
          |1 + ((7 / 5 : ℝ) - 3) * (5 / 7) + (16 / 25 : ℝ) * (5 / 7) ^ 2| < 1) ∧
      Dynamics.IsDiscreteLocallyAsymptoticallyStable
        (rickerCompetitionMap (fun _ ↦ 1) A) (fun _ ↦ (5 / 7 : ℝ)) := by
  intro A
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A], ?_,
    by norm_num, ?_⟩
  · rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · have hstab := isDiscreteLocallyAsymptoticallyStable_rickerCompetitionMap_three
      (a₂ := 1 / 5) (a₃ := 1 / 5) (b₁ := 1 / 5) (b₃ := 1 / 5) (c₁ := 1 / 5) (c₂ := 1 / 5)
      (r := 1) rfl rfl (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num))
    dsimp only at hstab
    have ht : (1 : ℝ) / ((1 / 5 : ℝ) + 1 / 5 + 1) = 5 / 7 := by norm_num
    rwa [ht] at hstab

end Papers.arxiv_2503_11252
