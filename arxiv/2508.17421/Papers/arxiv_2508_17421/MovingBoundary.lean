module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Colin Rogers and Adriana C. Briozzo,
"Moving boundary problems with Ermakov symmetry reduction: nonlinear superposition principle
and reciprocal transformation applications", arXiv:2508.17421,
https://arxiv.org/abs/2508.17421v2 (DOI: 10.46298/ocnmp.16483). Original paper copyright (c) 2025
Colin Rogers and Adriana C. Briozzo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2508_17421.SymmetryReduction

/-!
# Stefan-Type Moving Boundary Problems and Boundary Exponent Uniqueness

Formalization of the Stefan-type moving boundary problem and similarity boundary-condition
reductions from Section 3 ("A class of Moving Boundary Problems", `lines 234–291`) of Colin Rogers
and Adriana C. Briozzo, *Moving boundary problems with Ermakov symmetry reduction: nonlinear
superposition principle and reciprocal transformation applications* (`arXiv:2508.17421v2`,
`OCNMP__3_.tex`), covering:
* the space-time Stefan interior domain `{(x, t) | 0 < t ∧ 0 < x ∧ x < S(t)}` and classical
  moving-boundary solution predicate for `u_t + u_{xxx} + λ (t + a)^{-2} u^{-4} u_x = 0`;
* the similarity moving boundary `x = S(t) = γ (t + a)^{1/3}` and domain correspondence
  `ξ ∈ (0, γ)`;
* reduction of Boundary Conditions (I), (II), and (III) under the Ermakov similarity ansatz and
  uniqueness of the similarity exponents `i = j = k = -1` and initial interface `S_0 = γ a^{1/3}`.

## Main declarations

* `Papers.arxiv_2508_17421.stefanInteriorDomain`,
  `Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`: Stefan interior domain and classical
  moving-boundary solution predicate with projections.
* `Papers.arxiv_2508_17421.similarityMovingBoundary`,
  `Papers.arxiv_2508_17421.hasDerivAt_similarityMovingBoundary`,
  `Papers.arxiv_2508_17421.deriv_similarityMovingBoundary`,
  `Papers.arxiv_2508_17421.ermakovSimilarityVar_similarityMovingBoundary`,
  `Papers.arxiv_2508_17421.mem_stefanInteriorDomain_similarityMovingBoundary_iff`: similarity
  interface `S(t) = γ (t + a)^{1/3}` and its domain correspondence.
* `Papers.arxiv_2508_17421.boundaryCondI_ermakovSimilarityAnsatz_iff`,
  `Papers.arxiv_2508_17421.eq_neg_one_of_boundaryCondI`,
  `Papers.arxiv_2508_17421.boundaryCondII_ermakovSimilarityAnsatz_iff`,
  `Papers.arxiv_2508_17421.eq_neg_one_of_boundaryCondII`,
  `Papers.arxiv_2508_17421.boundaryCondIII_ermakovSimilarityAnsatz_iff`,
  `Papers.arxiv_2508_17421.eq_neg_one_of_boundaryCondIII`,
  `Papers.arxiv_2508_17421.similarity_exponents_of_isStefanMovingBoundarySol`: reductions of
  Boundary Conditions (I)–(III) and joint parameter determination `S_0 = γ a^{1/3}`,
  `i = j = k = -1`.

## Source correspondence

- `OCNMP__3_.tex`, Section 3 (`lines 234–291`):
  - `\label{ec1}`–`\label{cero}` and `s(0) = S_0` (for `S(0) = S_0`, `lines 237–250`):
    `Papers.arxiv_2508_17421.stefanInteriorDomain`,
    `Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`.
  - Similarity interface `S(t) = γ (t + a)^{1/3}` and `S_0 = γ a^{1/3}` (`line 252`):
    `Papers.arxiv_2508_17421.similarityMovingBoundary`,
    `Papers.arxiv_2508_17421.similarityMovingBoundary_zero`,
    `Papers.arxiv_2508_17421.deriv_similarityMovingBoundary`,
    `Papers.arxiv_2508_17421.ermakovSimilarityVar_similarityMovingBoundary`,
    `Papers.arxiv_2508_17421.mem_stefanInteriorDomain_similarityMovingBoundary_iff`.
  - Boundary Conditions (I)–(III) and exponent uniqueness (`lines 256–290`):
    `Papers.arxiv_2508_17421.boundaryCondI_ermakovSimilarityAnsatz_iff`,
    `Papers.arxiv_2508_17421.eq_neg_one_of_boundaryCondI`,
    `Papers.arxiv_2508_17421.boundaryCondII_ermakovSimilarityAnsatz_iff`,
    `Papers.arxiv_2508_17421.eq_neg_one_of_boundaryCondII`,
    `Papers.arxiv_2508_17421.boundaryCondIII_ermakovSimilarityAnsatz_iff`,
    `Papers.arxiv_2508_17421.eq_neg_one_of_boundaryCondIII`,
    `Papers.arxiv_2508_17421.similarity_exponents_of_isStefanMovingBoundarySol`.
-/

public section

namespace Papers.arxiv_2508_17421

open Set
open scoped ContDiff

/-! ### 1. Stefan-Type Moving Boundary Problem -/

/-- Space-time Stefan interior domain `{(x, t) | 0 < t ∧ 0 < x ∧ x < S(t)}` bounded between the
fixed boundary `x = 0` and the moving interface `x = S(t)` for `t > 0`. -/
def stefanInteriorDomain (S : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ 0 < p.1 ∧ p.1 < S p.2}

/-- Definitional unfolding of `Papers.arxiv_2508_17421.stefanInteriorDomain`. -/
theorem stefanInteriorDomain_def (S : ℝ → ℝ) :
    stefanInteriorDomain S = {p : ℝ × ℝ | 0 < p.2 ∧ 0 < p.1 ∧ p.1 < S p.2} := by rfl

@[simp, grind =] theorem mem_stefanInteriorDomain_iff {S : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ stefanInteriorDomain S ↔ 0 < p.2 ∧ 0 < p.1 ∧ p.1 < S p.2 := by rfl

/-- Classical solution predicate for the Stefan-type moving boundary problem consisting of:
* positive temporal shift `0 < a` and initial interface location `S(0) = S_0`;
* strictly positive differentiable interface `t ↦ S(t)` on `t > 0`;
* the temporally modulated third-order evolution equation
  `u_t + u_{xxx} + λ (t + a)^{-2} u^{-4} u_x = 0` on `0 < x < S(t)`, `t > 0`;
* Moving-interface Stefan flux condition
  `u_{xx}(S(t), t) - (λ / 3) (t + a)^{-2} u(S(t), t)^{-3} = L_m S(t)^i S'(t)` for `t > 0`;
* Moving-interface Dirichlet condition `u(S(t), t) = P_m S(t)^j` for `t > 0`;
* Fixed-boundary flux condition
  `u_{xx}(0, t) - (λ / 3) (t + a)^{-2} u(0, t)^{-3} = H_0 (t + a)^k` at `x = 0` for `t > 0`. -/
def IsStefanMovingBoundarySol (lam a Lm Pm H0 iExp jExp kExp S0 : ℝ)
    (S : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < a ∧
  S 0 = S0 ∧
  (∀ t > 0, 0 < S t ∧ DifferentiableAt ℝ S t) ∧
  IsModulatedThirdOrderPDESolOn lam a (-2) u (stefanInteriorDomain S) ∧
  (∀ t > 0, u (S t) t ≠ 0 ∧ IsSpatiallyC2At u (S t) t ∧
    partialXX u (S t) t - (lam / 3) * (t + a) ^ (-2 : ℝ) * (u (S t) t) ^ (-3 : ℤ) =
      Lm * (S t) ^ iExp * deriv S t) ∧
  (∀ t > 0, u (S t) t = Pm * (S t) ^ jExp) ∧
  (∀ t > 0, u 0 t ≠ 0 ∧ IsSpatiallyC2At u 0 t ∧
    partialXX u 0 t - (lam / 3) * (t + a) ^ (-2 : ℝ) * (u 0 t) ^ (-3 : ℤ) =
      H0 * (t + a) ^ kExp)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem isStefanMovingBoundarySol_def (lam a Lm Pm H0 iExp jExp kExp S0 : ℝ)
    (S : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u =
      (0 < a ∧ S 0 = S0 ∧ (∀ t > 0, 0 < S t ∧ DifferentiableAt ℝ S t) ∧
        IsModulatedThirdOrderPDESolOn lam a (-2) u (stefanInteriorDomain S) ∧
        (∀ t > 0, u (S t) t ≠ 0 ∧ IsSpatiallyC2At u (S t) t ∧
          partialXX u (S t) t - (lam / 3) * (t + a) ^ (-2 : ℝ) * (u (S t) t) ^ (-3 : ℤ) =
            Lm * (S t) ^ iExp * deriv S t) ∧
        (∀ t > 0, u (S t) t = Pm * (S t) ^ jExp) ∧
        (∀ t > 0, u 0 t ≠ 0 ∧ IsSpatiallyC2At u 0 t ∧
          partialXX u 0 t - (lam / 3) * (t + a) ^ (-2 : ℝ) * (u 0 t) ^ (-3 : ℤ) =
            H0 * (t + a) ^ kExp)) := by rfl

@[grind =] theorem isStefanMovingBoundarySol_iff
    {lam a Lm Pm H0 iExp jExp kExp S0 : ℝ} {S : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u ↔
      0 < a ∧ S 0 = S0 ∧ (∀ t > 0, 0 < S t ∧ DifferentiableAt ℝ S t) ∧
      IsModulatedThirdOrderPDESolOn lam a (-2) u (stefanInteriorDomain S) ∧
      (∀ t > 0, u (S t) t ≠ 0 ∧ IsSpatiallyC2At u (S t) t ∧
        partialXX u (S t) t - (lam / 3) * (t + a) ^ (-2 : ℝ) * (u (S t) t) ^ (-3 : ℤ) =
          Lm * (S t) ^ iExp * deriv S t) ∧
      (∀ t > 0, u (S t) t = Pm * (S t) ^ jExp) ∧
      (∀ t > 0, u 0 t ≠ 0 ∧ IsSpatiallyC2At u 0 t ∧
        partialXX u 0 t - (lam / 3) * (t + a) ^ (-2 : ℝ) * (u 0 t) ^ (-3 : ℤ) =
          H0 * (t + a) ^ kExp) := by rfl

section Projections

variable {lam a Lm Pm H0 iExp jExp kExp S0 : ℝ} {S : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

/-- Extracts `0 < a` from `Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem IsStefanMovingBoundarySol.pos_a
    (h : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) : 0 < a :=
  (isStefanMovingBoundarySol_iff.mp h).1

/-- Extracts the initial interface condition `S 0 = S0` from
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem IsStefanMovingBoundarySol.initial_boundary
    (h : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) : S 0 = S0 :=
  (isStefanMovingBoundarySol_iff.mp h).2.1

/-- Extracts `0 < S t` for `t > 0` from `Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem IsStefanMovingBoundarySol.boundary_pos
    (h : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) {t : ℝ} (ht : 0 < t) :
    0 < S t := ((isStefanMovingBoundarySol_iff.mp h).2.2.1 t ht).1

/-- Extracts differentiability of `S` at `t > 0` from
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem IsStefanMovingBoundarySol.differentiableAt_boundary
    (h : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ S t := ((isStefanMovingBoundarySol_iff.mp h).2.2.1 t ht).2

/-- Extracts the interior evolution PDE on `Papers.arxiv_2508_17421.stefanInteriorDomain S` from
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem IsStefanMovingBoundarySol.pde_interior
    (h : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) :
    IsModulatedThirdOrderPDESolOn lam a (-2) u (stefanInteriorDomain S) :=
  (isStefanMovingBoundarySol_iff.mp h).2.2.2.1

/-- Extracts `u (S t) t ≠ 0` for `t > 0` from
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem IsStefanMovingBoundarySol.ne_zero_at_movingBoundary
    (h : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) {t : ℝ} (ht : 0 < t) :
    u (S t) t ≠ 0 := ((isStefanMovingBoundarySol_iff.mp h).2.2.2.2.1 t ht).1

/-- Extracts spatial `C^2` regularity at `(S t, t)` for `t > 0` from
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem IsStefanMovingBoundarySol.isSpatiallyC2At_movingBoundary
    (h : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) {t : ℝ} (ht : 0 < t) :
    IsSpatiallyC2At u (S t) t := ((isStefanMovingBoundarySol_iff.mp h).2.2.2.2.1 t ht).2.1

/-- Extracts Boundary Condition (I) along `x = S(t)` for `t > 0` from
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem IsStefanMovingBoundarySol.boundaryCondI
    (h : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) {t : ℝ} (ht : 0 < t) :
    partialXX u (S t) t - (lam / 3) * (t + a) ^ (-2 : ℝ) * (u (S t) t) ^ (-3 : ℤ) =
      Lm * (S t) ^ iExp * deriv S t :=
  ((isStefanMovingBoundarySol_iff.mp h).2.2.2.2.1 t ht).2.2

/-- Extracts Boundary Condition (II) along `x = S(t)` for `t > 0` from
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem IsStefanMovingBoundarySol.boundaryCondII
    (h : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) {t : ℝ} (ht : 0 < t) :
    u (S t) t = Pm * (S t) ^ jExp := (isStefanMovingBoundarySol_iff.mp h).2.2.2.2.2.1 t ht

/-- Extracts `u 0 t ≠ 0` for `t > 0` from
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem IsStefanMovingBoundarySol.ne_zero_at_zero
    (h : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) {t : ℝ} (ht : 0 < t) :
    u 0 t ≠ 0 := ((isStefanMovingBoundarySol_iff.mp h).2.2.2.2.2.2 t ht).1

/-- Extracts spatial `C^2` regularity at `(0, t)` for `t > 0` from
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem IsStefanMovingBoundarySol.isSpatiallyC2At_zero
    (h : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) {t : ℝ} (ht : 0 < t) :
    IsSpatiallyC2At u 0 t := ((isStefanMovingBoundarySol_iff.mp h).2.2.2.2.2.2 t ht).2.1

/-- Extracts Boundary Condition (III) at `x = 0` for `t > 0` from
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`. -/
theorem IsStefanMovingBoundarySol.boundaryCondIII
    (h : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) {t : ℝ} (ht : 0 < t) :
    partialXX u 0 t - (lam / 3) * (t + a) ^ (-2 : ℝ) * (u 0 t) ^ (-3 : ℤ) =
      H0 * (t + a) ^ kExp :=
  ((isStefanMovingBoundarySol_iff.mp h).2.2.2.2.2.2 t ht).2.2

/-- Nonvanishing of `Pm` for any solution of `Papers.arxiv_2508_17421.IsStefanMovingBoundarySol`,
since `u (S 1) 1 ≠ 0` and `u (S 1) 1 = Pm * (S 1) ^ jExp`. -/
theorem IsStefanMovingBoundarySol.pm_ne_zero
    (h : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0 S u) : Pm ≠ 0 := by
  intro hPm
  have hne := h.ne_zero_at_movingBoundary zero_lt_one
  have heq := h.boundaryCondII zero_lt_one
  rw [hPm, zero_mul] at heq
  exact hne heq

end Projections

/-! ### 2. Similarity Moving Boundary `S(t) = γ (t + a)^{1 / 3}` -/

/-- Similarity moving boundary curve `S(t) = γ (t + a)^{1 / 3}` compatible with the Ermakov
similarity variable `ξ = x / (t + a)^{1 / 3}`. -/
noncomputable def similarityMovingBoundary (gamma a t : ℝ) : ℝ :=
  gamma * (t + a) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2508_17421.similarityMovingBoundary`. -/
theorem similarityMovingBoundary_def (gamma a : ℝ) :
    similarityMovingBoundary gamma a = fun t ↦ gamma * (t + a) ^ (1 / 3 : ℝ) := by rfl

@[simp, grind =] theorem similarityMovingBoundary_apply (gamma a t : ℝ) :
    similarityMovingBoundary gamma a t = gamma * (t + a) ^ (1 / 3 : ℝ) := by rfl

/-- Initial value `S(0) = γ a^{1 / 3}` of `Papers.arxiv_2508_17421.similarityMovingBoundary`. -/
theorem similarityMovingBoundary_zero (gamma a : ℝ) :
    similarityMovingBoundary gamma a 0 = gamma * a ^ (1 / 3 : ℝ) := by
  rw [similarityMovingBoundary_apply, zero_add]

/-- Strict positivity of `Papers.arxiv_2508_17421.similarityMovingBoundary` when `0 < gamma` and
`0 < t + a`. -/
theorem similarityMovingBoundary_pos {gamma a t : ℝ} (hgamma : 0 < gamma) (ht : 0 < t + a) :
    0 < similarityMovingBoundary gamma a t := by
  rw [similarityMovingBoundary_apply]
  exact mul_pos hgamma (Real.rpow_pos_of_pos ht (1 / 3 : ℝ))

/-- Nonvanishing of `Papers.arxiv_2508_17421.similarityMovingBoundary` when `gamma ≠ 0` and
`0 < t + a`. -/
theorem similarityMovingBoundary_ne_zero {gamma a t : ℝ} (hgamma : gamma ≠ 0) (ht : 0 < t + a) :
    similarityMovingBoundary gamma a t ≠ 0 := by
  rw [similarityMovingBoundary_apply]
  exact mul_ne_zero hgamma (Real.rpow_pos_of_pos ht (1 / 3 : ℝ)).ne'

/-- Derivative formula `HasDerivAt` for `Papers.arxiv_2508_17421.similarityMovingBoundary` when
`0 < t + a`. -/
theorem hasDerivAt_similarityMovingBoundary {gamma a t : ℝ} (ht : 0 < t + a) :
    HasDerivAt (similarityMovingBoundary gamma a)
      ((1 / 3) * gamma * (t + a) ^ (-2 / 3 : ℝ)) t := by
  rw [similarityMovingBoundary_def]
  have hshift : HasDerivAt (fun τ : ℝ ↦ τ + a) 1 t := by simpa using (hasDerivAt_id t).add_const a
  refine ((hshift.rpow_const (p := (1 / 3 : ℝ)) (Or.inl ht.ne')).const_mul gamma).congr_deriv ?_
  rw [show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num]; ring

/-- Differentiability of `Papers.arxiv_2508_17421.similarityMovingBoundary` at `t` when
`0 < t + a`. -/
theorem differentiableAt_similarityMovingBoundary {gamma a t : ℝ} (ht : 0 < t + a) :
    DifferentiableAt ℝ (similarityMovingBoundary gamma a) t :=
  (hasDerivAt_similarityMovingBoundary ht).differentiableAt

/-- Explicit derivative `S'(t) = (1 / 3) γ (t + a)^{-2 / 3}` when `0 < t + a`. -/
theorem deriv_similarityMovingBoundary {gamma a t : ℝ} (ht : 0 < t + a) :
    deriv (similarityMovingBoundary gamma a) t = (1 / 3) * gamma * (t + a) ^ (-2 / 3 : ℝ) :=
  (hasDerivAt_similarityMovingBoundary ht).deriv

/-- Strict positivity of the interface speed `S'(t)` when `0 < gamma` and `0 < t + a`. -/
theorem deriv_similarityMovingBoundary_pos {gamma a t : ℝ} (hgamma : 0 < gamma) (ht : 0 < t + a) :
    0 < deriv (similarityMovingBoundary gamma a) t := by
  rw [deriv_similarityMovingBoundary ht]
  exact mul_pos (mul_pos (by norm_num) hgamma) (Real.rpow_pos_of_pos ht (-2 / 3 : ℝ))

/-- Along `x = similarityMovingBoundary gamma a t` with `0 < t + a`, the Ermakov similarity
variable equals `gamma`. -/
@[grind =] theorem ermakovSimilarityVar_similarityMovingBoundary {gamma a t : ℝ}
    (ht : 0 < t + a) :
    ermakovSimilarityVar a (similarityMovingBoundary gamma a t) t = gamma := by
  rw [similarityMovingBoundary_apply]; exact ermakovSimilarityVar_mul_rpow ht

/-- At the fixed boundary `x = 0`, the Ermakov similarity variable vanishes identically. -/
@[grind =] theorem ermakovSimilarityVar_zero_left (a t : ℝ) :
    ermakovSimilarityVar a 0 t = 0 := by rw [ermakovSimilarityVar_apply, zero_div]

/-- For `0 ≤ a`, `(x, t)` belongs to
`Papers.arxiv_2508_17421.stefanInteriorDomain (similarityMovingBoundary gamma a)` if and only if
`0 < t` and `ermakovSimilarityVar a x t ∈ Set.Ioo 0 gamma`. -/
theorem mem_stefanInteriorDomain_similarityMovingBoundary_iff {gamma a x t : ℝ} (ha : 0 ≤ a) :
    (x, t) ∈ stefanInteriorDomain (similarityMovingBoundary gamma a) ↔
      0 < t ∧ ermakovSimilarityVar a x t ∈ Set.Ioo 0 gamma := by
  rw [mem_stefanInteriorDomain_iff, similarityMovingBoundary_apply, ermakovSimilarityVar_apply,
    mem_Ioo]
  refine and_congr_right fun ht ↦ ?_
  have hrpow : 0 < (t + a) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) (1 / 3 : ℝ)
  rw [div_pos_iff_of_pos_right hrpow, div_lt_iff₀ hrpow]

/-- Set-level characterization of
`Papers.arxiv_2508_17421.stefanInteriorDomain (similarityMovingBoundary gamma a)` for `0 ≤ a`. -/
theorem stefanInteriorDomain_similarityMovingBoundary_eq {gamma a : ℝ} (ha : 0 ≤ a) :
    stefanInteriorDomain (similarityMovingBoundary gamma a) =
      {p : ℝ × ℝ | 0 < p.2 ∧ ermakovSimilarityVar a p.1 p.2 ∈ Set.Ioo 0 gamma} := by
  ext ⟨x, t⟩; exact mem_stefanInteriorDomain_similarityMovingBoundary_iff ha

/-! ### 3. Reduction of Boundary Conditions (I), (II), (III) and Exponent Uniqueness -/

/-- If `C * (t + a) ^ r` is equal to a `t`-independent constant `L` for all `t > 0` with `0 ≤ a`
and `C ≠ 0`, then the exponent `r` must vanish. -/
private lemma rpow_exp_eq_zero_of_const_pos_time {a C r L : ℝ} (ha : 0 ≤ a) (hC : C ≠ 0)
    (h : ∀ t : ℝ, 0 < t → L = C * (t + a) ^ r) : r = 0 := by
  have h1 : L = C * (1 + a) ^ r := h 1 zero_lt_one
  have h2 : L = C * (2 + a) ^ r := h 2 zero_lt_two
  have hrpow : (1 + a) ^ r = (2 + a) ^ r := mul_left_cancel₀ hC (h1.symm.trans h2)
  have hlog : Real.log ((1 + a) ^ r) = Real.log ((2 + a) ^ r) := congrArg Real.log hrpow
  rw [Real.log_rpow (by linarith), Real.log_rpow (by linarith)] at hlog
  have hlt : Real.log (1 + a) < Real.log (2 + a) := Real.log_lt_log (by linarith) (by linarith)
  have hdiff : r * (Real.log (2 + a) - Real.log (1 + a)) = 0 := by linear_combination hlog.symm
  exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hlt.ne')

/-! #### Boundary Condition (I): Moving-Interface Flux Law -/

/-- Exact power-law scaling identity for the right-hand side of Boundary Condition (I) multiplied
by `t + a` along `S(t) = γ (t + a)^{1 / 3}`:
`L_m S(t)^i S'(t) (t + a) = (1 / 3) L_m γ^{i + 1} (t + a)^{(i + 1) / 3}`. -/
theorem similarityMovingBoundary_rpow_mul_deriv_mul {Lm gamma a iExp t : ℝ}
    (hgamma : 0 < gamma) (ht : 0 < t + a) :
    Lm * (similarityMovingBoundary gamma a t) ^ iExp *
        deriv (similarityMovingBoundary gamma a) t * (t + a) =
      (1 / 3) * Lm * gamma ^ (iExp + 1) * (t + a) ^ ((iExp + 1) / 3) := by
  rw [deriv_similarityMovingBoundary ht, similarityMovingBoundary_apply,
    Real.mul_rpow hgamma.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
  have hg : gamma ^ iExp * gamma = gamma ^ (iExp + 1) := by
    nth_rw 2 [← Real.rpow_one gamma]; rw [← Real.rpow_add hgamma]
  have hta : (t + a) ^ (1 / 3 * iExp) * (t + a) ^ (-2 / 3 : ℝ) * (t + a) =
      (t + a) ^ ((iExp + 1) / 3) := by
    nth_rw 3 [← Real.rpow_one (t + a)]; rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  calc Lm * (gamma ^ iExp * (t + a) ^ (1 / 3 * iExp)) *
        (1 / 3 * gamma * (t + a) ^ (-2 / 3 : ℝ)) * (t + a)
      = (1 / 3) * Lm * (gamma ^ iExp * gamma) *
          ((t + a) ^ (1 / 3 * iExp) * (t + a) ^ (-2 / 3 : ℝ) * (t + a)) := by ring
    _ = (1 / 3) * Lm * gamma ^ (iExp + 1) * (t + a) ^ ((iExp + 1) / 3) := by rw [hg, hta]

/-- Insertion of `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz` and
`Papers.arxiv_2508_17421.similarityMovingBoundary` into Boundary Condition (I) reduces the
moving-interface flux identity to
`Ψ''(γ) - (λ / 3) Ψ(γ)^{-3} = (1 / 3) L_m γ^{i + 1} (t + a)^{(i + 1) / 3}`. -/
theorem boundaryCondI_ermakovSimilarityAnsatz_iff {lam a gamma Lm iExp t : ℝ} {Ψ : ℝ → ℝ}
    (hgamma : 0 < gamma) (ht : 0 < t + a)
    (hΨ : DifferentiableAt ℝ Ψ gamma) (hΨ' : DifferentiableAt ℝ (deriv Ψ) gamma) :
    partialXX (ermakovSimilarityAnsatz a Ψ) (similarityMovingBoundary gamma a t) t -
        (lam / 3) * (t + a) ^ (-2 : ℝ) *
          (ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t) ^ (-3 : ℤ) =
      Lm * (similarityMovingBoundary gamma a t) ^ iExp *
        deriv (similarityMovingBoundary gamma a) t ↔
    deriv (deriv Ψ) gamma - (lam / 3) * (Ψ gamma) ^ (-3 : ℤ) =
      (1 / 3) * Lm * gamma ^ (iExp + 1) * (t + a) ^ ((iExp + 1) / 3) := by
  have hvar : ermakovSimilarityVar a (similarityMovingBoundary gamma a t) t = gamma :=
    ermakovSimilarityVar_similarityMovingBoundary ht
  have hc2 : IsSpatiallyC2At (ermakovSimilarityAnsatz a Ψ)
      (similarityMovingBoundary gamma a t) t := by
    rw [isSpatiallyC2At_ermakovSimilarityAnsatz_iff ht, hvar]; exact ⟨hΨ, hΨ'⟩
  rw [spatialFlux_ermakovSimilarityAnsatz ht hc2, hvar,
    ← similarityMovingBoundary_rpow_mul_deriv_mul hgamma ht, inv_mul_eq_iff_eq_mul₀ ht.ne']
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- **Exponent uniqueness for Boundary Condition (I).** If
`(1 / 3) L_m γ^{i + 1} (t + a)^{(i + 1) / 3}` equals a time-independent constant `c` for all
`t > 0` with `L_m ≠ 0`, `0 < γ`, and `0 < a`, then `i = -1`. -/
theorem eq_neg_one_of_boundaryCondI {Lm gamma a iExp c : ℝ}
    (hLm : Lm ≠ 0) (hgamma : 0 < gamma) (ha : 0 < a)
    (h : ∀ t : ℝ, 0 < t →
      c = (1 / 3) * Lm * gamma ^ (iExp + 1) * (t + a) ^ ((iExp + 1) / 3)) :
    iExp = -1 := by
  have hC : (1 / 3) * Lm * gamma ^ (iExp + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hLm) (Real.rpow_pos_of_pos hgamma (iExp + 1)).ne'
  have hexp : (iExp + 1) / 3 = 0 := rpow_exp_eq_zero_of_const_pos_time ha.le hC h
  linarith

/-- Specialization of `Papers.arxiv_2508_17421.boundaryCondI_ermakovSimilarityAnsatz_iff` at
the similarity exponent `i = -1`, reducing Boundary Condition (I) to
`Ψ''(γ) - (λ / 3) Ψ(γ)^{-3} = (1 / 3) L_m`. -/
theorem boundaryCondI_ermakovSimilarityAnsatz_neg_one_iff {lam a gamma Lm t : ℝ} {Ψ : ℝ → ℝ}
    (hgamma : 0 < gamma) (ht : 0 < t + a)
    (hΨ : DifferentiableAt ℝ Ψ gamma) (hΨ' : DifferentiableAt ℝ (deriv Ψ) gamma) :
    partialXX (ermakovSimilarityAnsatz a Ψ) (similarityMovingBoundary gamma a t) t -
        (lam / 3) * (t + a) ^ (-2 : ℝ) *
          (ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t) ^ (-3 : ℤ) =
      Lm * (similarityMovingBoundary gamma a t) ^ (-1 : ℝ) *
        deriv (similarityMovingBoundary gamma a) t ↔
    deriv (deriv Ψ) gamma - (lam / 3) * (Ψ gamma) ^ (-3 : ℤ) = (1 / 3) * Lm := by
  rw [boundaryCondI_ermakovSimilarityAnsatz_iff hgamma ht hΨ hΨ',
    show (-1 : ℝ) + 1 = 0 by norm_num, Real.rpow_zero, zero_div, Real.rpow_zero, mul_one, mul_one]

/-- Bundled nonvanishing, spatial `C^2` regularity, and flux equivalence for Boundary Condition (I)
at `i = -1`. -/
theorem fullBoundaryCondI_ermakovSimilarityAnsatz_neg_one_iff {lam a gamma Lm t : ℝ} {Ψ : ℝ → ℝ}
    (hgamma : 0 < gamma) (ht : 0 < t + a) :
    (ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t ≠ 0 ∧
      IsSpatiallyC2At (ermakovSimilarityAnsatz a Ψ) (similarityMovingBoundary gamma a t) t ∧
      partialXX (ermakovSimilarityAnsatz a Ψ) (similarityMovingBoundary gamma a t) t -
        (lam / 3) * (t + a) ^ (-2 : ℝ) *
          (ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t) ^ (-3 : ℤ) =
        Lm * (similarityMovingBoundary gamma a t) ^ (-1 : ℝ) *
          deriv (similarityMovingBoundary gamma a) t) ↔
    (Ψ gamma ≠ 0 ∧ DifferentiableAt ℝ Ψ gamma ∧ DifferentiableAt ℝ (deriv Ψ) gamma ∧
      deriv (deriv Ψ) gamma - (lam / 3) * (Ψ gamma) ^ (-3 : ℤ) = (1 / 3) * Lm) := by
  have hvar : ermakovSimilarityVar a (similarityMovingBoundary gamma a t) t = gamma :=
    ermakovSimilarityVar_similarityMovingBoundary ht
  have hne_iff : ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t ≠ 0 ↔
      Ψ gamma ≠ 0 := by
    rw [ermakovSimilarityAnsatz_apply, hvar,
      mul_ne_zero_iff_left (Real.rpow_pos_of_pos ht (-1 / 3 : ℝ)).ne']
  have hc2_iff : IsSpatiallyC2At (ermakovSimilarityAnsatz a Ψ)
      (similarityMovingBoundary gamma a t) t ↔
      DifferentiableAt ℝ Ψ gamma ∧ DifferentiableAt ℝ (deriv Ψ) gamma := by
    rw [isSpatiallyC2At_ermakovSimilarityAnsatz_iff ht, hvar]
  constructor
  · rintro ⟨hne, hc2, hflux⟩
    obtain ⟨hΨ, hΨ'⟩ := hc2_iff.mp hc2
    exact ⟨hne_iff.mp hne, hΨ, hΨ',
      (boundaryCondI_ermakovSimilarityAnsatz_neg_one_iff hgamma ht hΨ hΨ').mp hflux⟩
  · rintro ⟨hne, hΨ, hΨ', hflux⟩
    exact ⟨hne_iff.mpr hne, hc2_iff.mpr ⟨hΨ, hΨ'⟩,
      (boundaryCondI_ermakovSimilarityAnsatz_neg_one_iff hgamma ht hΨ hΨ').mpr hflux⟩

/-! #### Boundary Condition (II): Moving-Interface Dirichlet Law -/

/-- Insertion of `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz` and
`Papers.arxiv_2508_17421.similarityMovingBoundary` into Boundary Condition (II) yields
`Ψ(γ) (t + a)^{-1 / 3} = P_m γ^j (t + a)^{j / 3}`. -/
theorem boundaryCondII_ermakovSimilarityAnsatz_iff {a gamma Pm jExp t : ℝ} {Ψ : ℝ → ℝ}
    (hgamma : 0 < gamma) (ht : 0 < t + a) :
    ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t =
      Pm * (similarityMovingBoundary gamma a t) ^ jExp ↔
    Ψ gamma * (t + a) ^ (-1 / 3 : ℝ) = Pm * gamma ^ jExp * (t + a) ^ (jExp / 3) := by
  rw [ermakovSimilarityAnsatz_apply, ermakovSimilarityVar_similarityMovingBoundary ht,
    mul_comm ((t + a) ^ (-1 / 3 : ℝ)) (Ψ gamma), similarityMovingBoundary_apply,
    Real.mul_rpow hgamma.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
    show (1 / 3 : ℝ) * jExp = jExp / 3 by ring, mul_assoc]

/-- **Exponent uniqueness for Boundary Condition (II).** If
`c (t + a)^{-1 / 3} = P_m γ^j (t + a)^{j / 3}` holds for all `t > 0` with `P_m ≠ 0`, `0 < γ`, and
`0 < a`, then `j = -1`. -/
theorem eq_neg_one_of_boundaryCondII {Pm gamma a jExp c : ℝ}
    (hPm : Pm ≠ 0) (hgamma : 0 < gamma) (ha : 0 < a)
    (h : ∀ t : ℝ, 0 < t →
      c * (t + a) ^ (-1 / 3 : ℝ) = Pm * gamma ^ jExp * (t + a) ^ (jExp / 3)) :
    jExp = -1 := by
  have hC : Pm * gamma ^ jExp ≠ 0 :=
    mul_ne_zero hPm (Real.rpow_pos_of_pos hgamma jExp).ne'
  have hconst : ∀ t : ℝ, 0 < t → c = Pm * gamma ^ jExp * (t + a) ^ ((jExp + 1) / 3) := by
    intro t ht
    have hta : 0 < t + a := by linarith
    have hm := congrArg (fun r ↦ r * (t + a) ^ (1 / 3 : ℝ)) (h t ht)
    have hlhs : c * (t + a) ^ (-1 / 3 : ℝ) * (t + a) ^ (1 / 3 : ℝ) = c := by
      rw [mul_assoc, ← Real.rpow_add hta, show (-1 / 3 : ℝ) + 1 / 3 = 0 by norm_num,
        Real.rpow_zero, mul_one]
    have hrhs : Pm * gamma ^ jExp * (t + a) ^ (jExp / 3) * (t + a) ^ (1 / 3 : ℝ) =
        Pm * gamma ^ jExp * (t + a) ^ ((jExp + 1) / 3) := by
      rw [mul_assoc, ← Real.rpow_add hta]
      congr 2
      ring
    exact (hlhs.symm.trans hm).trans hrhs
  have hexp : (jExp + 1) / 3 = 0 := rpow_exp_eq_zero_of_const_pos_time ha.le hC hconst
  linarith

/-- Specialization of `Papers.arxiv_2508_17421.boundaryCondII_ermakovSimilarityAnsatz_iff` at
`j = -1`, reducing Boundary Condition (II) to `Ψ(γ) = P_m γ⁻¹`. -/
theorem boundaryCondII_ermakovSimilarityAnsatz_neg_one_iff {a gamma Pm t : ℝ} {Ψ : ℝ → ℝ}
    (hgamma : 0 < gamma) (ht : 0 < t + a) :
    ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t =
      Pm * (similarityMovingBoundary gamma a t) ^ (-1 : ℝ) ↔
    Ψ gamma = Pm * gamma⁻¹ := by
  rw [boundaryCondII_ermakovSimilarityAnsatz_iff hgamma ht,
    show (-1 : ℝ) / 3 = -1 / 3 by norm_num, Real.rpow_neg_one,
    mul_right_cancel_iff_of_pos (Real.rpow_pos_of_pos ht (-1 / 3 : ℝ))]

/-- Power-exponent variant `Ψ(γ) = P_m γ^{-1}` of
`Papers.arxiv_2508_17421.boundaryCondII_ermakovSimilarityAnsatz_neg_one_iff`. -/
theorem boundaryCondII_ermakovSimilarityAnsatz_neg_one_rpow_iff {a gamma Pm t : ℝ} {Ψ : ℝ → ℝ}
    (hgamma : 0 < gamma) (ht : 0 < t + a) :
    ermakovSimilarityAnsatz a Ψ (similarityMovingBoundary gamma a t) t =
      Pm * (similarityMovingBoundary gamma a t) ^ (-1 : ℝ) ↔
    Ψ gamma = Pm * gamma ^ (-1 : ℝ) := by
  rw [boundaryCondII_ermakovSimilarityAnsatz_neg_one_iff hgamma ht, Real.rpow_neg_one]

/-! #### Boundary Condition (III): Fixed-Boundary Flux Law at `x = 0` -/

/-- Insertion of `Papers.arxiv_2508_17421.ermakovSimilarityAnsatz` at `x = 0` into Boundary
Condition (III) reduces the fixed-boundary flux identity to
`Ψ''(0) - (λ / 3) Ψ(0)^{-3} = H_0 (t + a)^{k + 1}`. -/
theorem boundaryCondIII_ermakovSimilarityAnsatz_iff {lam a H0 kExp t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hΨ : DifferentiableAt ℝ Ψ 0) (hΨ' : DifferentiableAt ℝ (deriv Ψ) 0) :
    partialXX (ermakovSimilarityAnsatz a Ψ) 0 t -
        (lam / 3) * (t + a) ^ (-2 : ℝ) * (ermakovSimilarityAnsatz a Ψ 0 t) ^ (-3 : ℤ) =
      H0 * (t + a) ^ kExp ↔
    deriv (deriv Ψ) 0 - (lam / 3) * (Ψ 0) ^ (-3 : ℤ) = H0 * (t + a) ^ (kExp + 1) := by
  have hvar : ermakovSimilarityVar a 0 t = 0 := ermakovSimilarityVar_zero_left a t
  have hc2 : IsSpatiallyC2At (ermakovSimilarityAnsatz a Ψ) 0 t := by
    rw [isSpatiallyC2At_ermakovSimilarityAnsatz_iff ht, hvar]; exact ⟨hΨ, hΨ'⟩
  have hrpow : (t + a) * (H0 * (t + a) ^ kExp) = H0 * (t + a) ^ (kExp + 1) := by
    rw [mul_left_comm]
    nth_rw 1 [← Real.rpow_one (t + a)]
    rw [← Real.rpow_add ht, add_comm 1 kExp]
  rw [spatialFlux_ermakovSimilarityAnsatz ht hc2, hvar, inv_mul_eq_iff_eq_mul₀ ht.ne', hrpow]

/-- **Exponent uniqueness for Boundary Condition (III).** If `H_0 (t + a)^{k + 1}` equals a
time-independent constant `c` for all `t > 0` with `H_0 ≠ 0` and `0 < a`, then `k = -1`. -/
theorem eq_neg_one_of_boundaryCondIII {H0 a kExp c : ℝ}
    (hH0 : H0 ≠ 0) (ha : 0 < a)
    (h : ∀ t : ℝ, 0 < t → c = H0 * (t + a) ^ (kExp + 1)) :
    kExp = -1 := by
  have hexp : kExp + 1 = 0 := rpow_exp_eq_zero_of_const_pos_time ha.le hH0 h
  linarith

/-- Specialization of `Papers.arxiv_2508_17421.boundaryCondIII_ermakovSimilarityAnsatz_iff` at
`k = -1`, reducing Boundary Condition (III) to `Ψ''(0) - (λ / 3) Ψ(0)^{-3} = H_0`. -/
theorem boundaryCondIII_ermakovSimilarityAnsatz_neg_one_iff {lam a H0 t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) (hΨ : DifferentiableAt ℝ Ψ 0) (hΨ' : DifferentiableAt ℝ (deriv Ψ) 0) :
    partialXX (ermakovSimilarityAnsatz a Ψ) 0 t -
        (lam / 3) * (t + a) ^ (-2 : ℝ) * (ermakovSimilarityAnsatz a Ψ 0 t) ^ (-3 : ℤ) =
      H0 * (t + a) ^ (-1 : ℝ) ↔
    deriv (deriv Ψ) 0 - (lam / 3) * (Ψ 0) ^ (-3 : ℤ) = H0 := by
  rw [boundaryCondIII_ermakovSimilarityAnsatz_iff ht hΨ hΨ',
    show (-1 : ℝ) + 1 = 0 by norm_num, Real.rpow_zero, mul_one]

/-- Bundled nonvanishing, spatial `C^2` regularity, and flux equivalence for Boundary Condition
(III) at `k = -1`. -/
theorem fullBoundaryCondIII_ermakovSimilarityAnsatz_neg_one_iff {lam a H0 t : ℝ} {Ψ : ℝ → ℝ}
    (ht : 0 < t + a) :
    (ermakovSimilarityAnsatz a Ψ 0 t ≠ 0 ∧
      IsSpatiallyC2At (ermakovSimilarityAnsatz a Ψ) 0 t ∧
      partialXX (ermakovSimilarityAnsatz a Ψ) 0 t -
        (lam / 3) * (t + a) ^ (-2 : ℝ) * (ermakovSimilarityAnsatz a Ψ 0 t) ^ (-3 : ℤ) =
        H0 * (t + a) ^ (-1 : ℝ)) ↔
    (Ψ 0 ≠ 0 ∧ DifferentiableAt ℝ Ψ 0 ∧ DifferentiableAt ℝ (deriv Ψ) 0 ∧
      deriv (deriv Ψ) 0 - (lam / 3) * (Ψ 0) ^ (-3 : ℤ) = H0) := by
  have hvar : ermakovSimilarityVar a 0 t = 0 := ermakovSimilarityVar_zero_left a t
  have hne_iff : ermakovSimilarityAnsatz a Ψ 0 t ≠ 0 ↔ Ψ 0 ≠ 0 := by
    rw [ermakovSimilarityAnsatz_apply, hvar,
      mul_ne_zero_iff_left (Real.rpow_pos_of_pos ht (-1 / 3 : ℝ)).ne']
  have hc2_iff : IsSpatiallyC2At (ermakovSimilarityAnsatz a Ψ) 0 t ↔
      DifferentiableAt ℝ Ψ 0 ∧ DifferentiableAt ℝ (deriv Ψ) 0 := by
    rw [isSpatiallyC2At_ermakovSimilarityAnsatz_iff ht, hvar]
  constructor
  · rintro ⟨hne, hc2, hflux⟩
    obtain ⟨hΨ, hΨ'⟩ := hc2_iff.mp hc2
    exact ⟨hne_iff.mp hne, hΨ, hΨ',
      (boundaryCondIII_ermakovSimilarityAnsatz_neg_one_iff ht hΨ hΨ').mp hflux⟩
  · rintro ⟨hne, hΨ, hΨ', hflux⟩
    exact ⟨hne_iff.mpr hne, hc2_iff.mpr ⟨hΨ, hΨ'⟩,
      (boundaryCondIII_ermakovSimilarityAnsatz_neg_one_iff ht hΨ hΨ').mpr hflux⟩

/-- **Joint parameter determination for similarity moving boundary solutions.** Whenever
`Papers.arxiv_2508_17421.ermakovSimilarityAnsatz a Ψ` solves
`Papers.arxiv_2508_17421.IsStefanMovingBoundarySol` along
`Papers.arxiv_2508_17421.similarityMovingBoundary gamma a` with `0 < gamma`, `Lm ≠ 0`, and
`H0 ≠ 0`, the initial position and all three boundary exponents are uniquely forced to
`S_0 = γ a^{1 / 3}` and `i = j = k = -1`. -/
theorem similarity_exponents_of_isStefanMovingBoundarySol
    {lam a gamma Lm Pm H0 iExp jExp kExp S0 : ℝ} {Ψ : ℝ → ℝ}
    (hgamma : 0 < gamma) (hLm : Lm ≠ 0) (hH0 : H0 ≠ 0)
    (hsol : IsStefanMovingBoundarySol lam a Lm Pm H0 iExp jExp kExp S0
      (similarityMovingBoundary gamma a) (ermakovSimilarityAnsatz a Ψ)) :
    S0 = gamma * a ^ (1 / 3 : ℝ) ∧ iExp = -1 ∧ jExp = -1 ∧ kExp = -1 := by
  have ha : 0 < a := hsol.pos_a
  have hS0 : S0 = gamma * a ^ (1 / 3 : ℝ) := by
    rw [← hsol.initial_boundary, similarityMovingBoundary_zero]
  have ht1 : 0 < (1 : ℝ) + a := by linarith
  obtain ⟨hΨγ, hΨγ'⟩ : DifferentiableAt ℝ Ψ gamma ∧ DifferentiableAt ℝ (deriv Ψ) gamma := by
    have hc2 := hsol.isSpatiallyC2At_movingBoundary zero_lt_one
    rwa [isSpatiallyC2At_ermakovSimilarityAnsatz_iff ht1,
      ermakovSimilarityVar_similarityMovingBoundary ht1] at hc2
  obtain ⟨hΨ0, hΨ0'⟩ : DifferentiableAt ℝ Ψ 0 ∧ DifferentiableAt ℝ (deriv Ψ) 0 := by
    have hc2 := hsol.isSpatiallyC2At_zero zero_lt_one
    rwa [isSpatiallyC2At_ermakovSimilarityAnsatz_iff ht1, ermakovSimilarityVar_zero_left] at hc2
  have hi : iExp = -1 := eq_neg_one_of_boundaryCondI hLm hgamma ha fun t ht ↦
    (boundaryCondI_ermakovSimilarityAnsatz_iff hgamma (by linarith) hΨγ hΨγ').mp
      (hsol.boundaryCondI ht)
  have hj : jExp = -1 := eq_neg_one_of_boundaryCondII hsol.pm_ne_zero hgamma ha fun t ht ↦
    (boundaryCondII_ermakovSimilarityAnsatz_iff hgamma (by linarith)).mp (hsol.boundaryCondII ht)
  have hk : kExp = -1 := eq_neg_one_of_boundaryCondIII hH0 ha fun t ht ↦
    (boundaryCondIII_ermakovSimilarityAnsatz_iff (by linarith) hΨ0 hΨ0').mp
      (hsol.boundaryCondIII ht)
  exact ⟨hS0, hi, hj, hk⟩

end Papers.arxiv_2508_17421
