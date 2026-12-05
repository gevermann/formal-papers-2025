module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Deplano, Sergio Grammatico, Mauro
   Franceschelli, "Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone
   Dynamical Systems", arXiv:2506.17990 (v1), https://arxiv.org/abs/2506.17990v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2506_17990.NormsAndMajorants
public import Papers.arxiv_2506_17990.RademacherJacobian

import Mathlib.Analysis.Calculus.Rademacher

/-!
# Relationship with Monotone Operators and Monotone Dynamical Systems

This module formalizes Section 2.D (Relationship with monotone operators w.r.t.
$\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$) and Section 2.E (Relationship with monotone
systems w.r.t. $\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$) of Deplano, Grammatico, and
Franceschelli, *Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone
Dynamical Systems* (`arXiv:2506.17990v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Strong monotonicity with respect to diagonally weighted $\ell_\infty$ norms**:
  `IsWeightedInfStronglyMonotone`, `IsWeightedInfMonotone`,
  `def_mono_literal_eq9_counterexample`,
  `isWeightedInfStronglyMonotone_iff_ae_metzlerMajorant`,
  `thm_mono_ene_mp`, `thm_mono_ene_mpr`, `thm_mono_ene_mpr_of_neZero`,
  `thm_mono_ene_nonvacuous_fin_two`.
- **Order-preserving operators, monotone dynamical systems, and strict subhomogeneity**:
  `IsOrderPreserving`, `IsMonotoneSystem`, `isOrderPreserving_iff_ae_jacobianMatrix_nonneg`,
  `IsStrictlySubhomogeneous`, `IsSubhomogeneous`, `IsStrictlyHomogeneous`, `IsHomogeneous`,
  `isStrictlySubhomogeneous_iff_ae_jacobianMatrix_mulVec_le`,
  `isStrictlyHomogeneous_iff_ae_jacobianMatrix_mulVec_eq`,
  `thm_monoKSPC`, `cor_monoKSPC`, `cor_monoKSPC_nonvacuous_fin_two`.

## Source correspondence

- Section 2.D:
  - Definition 4 and Eq. (9):
    `IsWeightedInfStronglyMonotone`, `IsWeightedInfMonotone`,
    `def_mono_literal_eq9_counterexample`
  - Proposition 2 and Eq. (10):
    `isWeightedInfStronglyMonotone_iff_ae_metzlerMajorant`
  - Theorem 2:
    `thm_mono_ene_mp`, `thm_mono_ene_mpr`, `thm_mono_ene_mpr_of_neZero`,
    `thm_mono_ene_nonvacuous_fin_two`
- Section 2.E:
  - Definition 5 and Eq. (11): `IsOrderPreserving`
  - Definition 6: `IsMonotoneSystem`
  - Proposition 3: `isOrderPreserving_iff_ae_jacobianMatrix_nonneg`
  - Definition 7 and Eq. (12):
    `IsStrictlySubhomogeneous`, `IsSubhomogeneous`, `IsStrictlyHomogeneous`, `IsHomogeneous`
  - Proposition 4:
    `isStrictlySubhomogeneous_iff_ae_jacobianMatrix_mulVec_le`,
    `isStrictlyHomogeneous_iff_ae_jacobianMatrix_mulVec_eq`
  - Theorem 3: `thm_monoKSPC`
  - Corollary 3: `cor_monoKSPC`, `cor_monoKSPC_nonvacuous_fin_two`

## Formalization Notes

- In Definition 4, Eq. (9), the printed display wrote the active index set
  $I_\infty([\boldsymbol{\eta}]^{-1}\boldsymbol{y})$ and the right-hand side
  $c\|\boldsymbol{x} - \boldsymbol{y}\|_{\infty, [\boldsymbol{\eta}]^{-1}}$ to the first power,
  whereas the standard Davydov–Proskurnikov–Bullo definition of $c$-strong monotonicity with
  respect to $\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$ uses
  $I_\infty([\boldsymbol{\eta}]^{-1}(\boldsymbol{x} - \boldsymbol{y}))$ and the squared norm
  $c\|\boldsymbol{x} - \boldsymbol{y}\|_{\infty, [\boldsymbol{\eta}]^{-1}}^2$. On $\mathbb{R}^1$
  with $\mathsf{F} = \mathsf{I}$, $\eta_0 = 1$, $c = 1$, $x_0 = 1/2$, and $y_0 = 0$, the literal
  right-hand side $1/2$ strictly exceeds the left-hand side $1/4$
  (`def_mono_literal_eq9_counterexample`).
-/

public section

noncomputable section

open Complementarity Filter Matrix MeasureTheory Metric Set
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2506_17990

/-! ### 1. Monotone Operators with Respect to Weighted $\ell_\infty$ Norms (Section 2.D) -/

/-- An operator $\mathsf{F} : \mathbb{R}^n \to \mathbb{R}^n$ is $c$-strongly monotone with respect
to $\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$ if $c \ge 0$ and for every $\boldsymbol{x},
\boldsymbol{y} \in \mathbb{R}^n$ and every index $i$ attaining the weighted $\ell_\infty$ norm
$|x_i - y_i| / \eta_i = \|\boldsymbol{x} - \boldsymbol{y}\|_{\infty, [\boldsymbol{\eta}]^{-1}}$,
one has $c \|\boldsymbol{x} - \boldsymbol{y}\|_{\infty, [\boldsymbol{\eta}]^{-1}}^2 \le
(\mathsf{F}_i(\boldsymbol{x}) - \mathsf{F}_i(\boldsymbol{y}))(x_i - y_i) / \eta_i^2$. -/
def IsWeightedInfStronglyMonotone {n : Type*} [Fintype n] (η : n → ℝ) (c : ℝ)
    (F : (n → ℝ) → (n → ℝ)) : Prop :=
  0 ≤ c ∧ ∀ x y : n → ℝ, ∀ i : n,
    |x i - y i| / η i = Matrix.weightedInfNorm η (x - y) →
      c * Matrix.weightedInfNorm η (x - y) ^ 2 ≤
        ((F x i - F y i) * (x i - y i)) / (η i) ^ 2

/-- Definitional expansion of `IsWeightedInfStronglyMonotone`. -/
theorem isWeightedInfStronglyMonotone_def {n : Type*} [Fintype n] (η : n → ℝ) (c : ℝ)
    (F : (n → ℝ) → (n → ℝ)) : IsWeightedInfStronglyMonotone η c F ↔
      0 ≤ c ∧ ∀ x y : n → ℝ, ∀ i : n, |x i - y i| / η i = Matrix.weightedInfNorm η (x - y) →
        c * Matrix.weightedInfNorm η (x - y) ^ 2 ≤
          ((F x i - F y i) * (x i - y i)) / (η i) ^ 2 :=
  Iff.rfl

/-- An operator $\mathsf{F} : \mathbb{R}^n \to \mathbb{R}^n$ is monotone with respect to
$\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$ if it is $0$-strongly monotone. -/
def IsWeightedInfMonotone {n : Type*} [Fintype n] (η : n → ℝ) (F : (n → ℝ) → (n → ℝ)) : Prop :=
  IsWeightedInfStronglyMonotone η 0 F

/-- Definitional expansion of `IsWeightedInfMonotone`. -/
theorem isWeightedInfMonotone_def {n : Type*} [Fintype n] (η : n → ℝ) (F : (n → ℝ) → (n → ℝ)) :
    IsWeightedInfMonotone η F ↔ IsWeightedInfStronglyMonotone η 0 F := Iff.rfl

/-- Characterization of `IsWeightedInfMonotone` without the zero scalar product. -/
@[simp, grind =]
theorem isWeightedInfMonotone_iff {n : Type*} [Fintype n] {η : n → ℝ}
    {F : (n → ℝ) → (n → ℝ)} : IsWeightedInfMonotone η F ↔
      ∀ x y : n → ℝ, ∀ i : n, |x i - y i| / η i = Matrix.weightedInfNorm η (x - y) →
        0 ≤ ((F x i - F y i) * (x i - y i)) / (η i) ^ 2 := by
  simp only [isWeightedInfMonotone_def, isWeightedInfStronglyMonotone_def, le_refl, zero_mul,
    true_and]

/-- Every $c$-strongly monotone operator with respect to $\|\cdot\|_{\infty,
[\boldsymbol{\eta}]^{-1}}$ is monotone with respect to $\|\cdot\|_{\infty,
[\boldsymbol{\eta}]^{-1}}$. -/
theorem IsWeightedInfStronglyMonotone.isWeightedInfMonotone {n : Type*} [Fintype n] {η : n → ℝ}
    {c : ℝ} {F : (n → ℝ) → (n → ℝ)} (hF : IsWeightedInfStronglyMonotone η c F) :
    IsWeightedInfMonotone η F := by
  rw [isWeightedInfMonotone_iff]
  intro x y i hi
  exact (mul_nonneg hF.1 (sq_nonneg _)).trans (hF.2 x y i hi)

/-- Counterexample documenting the typographical misprint in Eq. (9), which
wrote $c \|\boldsymbol{x} - \boldsymbol{y}\|_{\infty, [\boldsymbol{\eta}]^{-1}}$ to the first
power instead of $c \|\boldsymbol{x} - \boldsymbol{y}\|_{\infty, [\boldsymbol{\eta}]^{-1}}^2$:
on $\mathbb{R}^1$ with $\mathsf{F} = \mathsf{I}$, $\eta_0 = 1$, $c = 1$, $x_0 = 1/2$, and $y_0 = 0$,
$\mathsf{F}$ is $1$-strongly monotone, yet the literal right-hand side $1/2$ strictly exceeds the
left-hand side $1/4$. -/
theorem def_mono_literal_eq9_counterexample :
    let η : Fin 1 → ℝ := fun _ ↦ 1
    let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := id
    let c : ℝ := 1
    let x : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let y : Fin 1 → ℝ := 0
    IsPositiveVec η ∧ IsWeightedInfStronglyMonotone η c F ∧
      |x 0 - y 0| / η 0 = Matrix.weightedInfNorm η (x - y) ∧
      ((F x 0 - F y 0) * (x 0 - y 0)) / (η 0) ^ 2 = 1 / 4 ∧
      c * Matrix.weightedInfNorm η (x - y) = 1 / 2 ∧
      ((F x 0 - F y 0) * (x 0 - y 0)) / (η 0) ^ 2 < c * Matrix.weightedInfNorm η (x - y) := by
  intro η F c x y
  have hη : IsPositiveVec η := isPositiveVec_iff.mpr fun _ ↦ zero_lt_one
  have hF : IsWeightedInfStronglyMonotone η c F := by
    refine ⟨zero_le_one, fun u v i hi ↦ ?_⟩
    fin_cases i
    rw [← hi]
    simp only [F, id_eq, η, div_one, one_pow, c, one_mul, sq_abs]
    ring_nf; exact le_rfl
  have hnorm : Matrix.weightedInfNorm η (x - y) = 1 / 2 := by
    apply le_antisymm
    · rw [weightedInfNorm_le_iff_mul hη (by norm_num)]
      intro i; fin_cases i
      norm_num [x, y, η]
    · have h := Matrix.abs_div_le_weightedInfNorm η (x - y) 0
      norm_num [x, y, η] at h ⊢
  have hidx : |x 0 - y 0| / η 0 = Matrix.weightedInfNorm η (x - y) := by
    rw [hnorm]; norm_num [x, y, η]
  have hlhs : ((F x 0 - F y 0) * (x 0 - y 0)) / (η 0) ^ 2 = 1 / 4 := by
    norm_num [F, x, y, η]
  have hrhs : c * Matrix.weightedInfNorm η (x - y) = 1 / 2 := by
    rw [hnorm]; norm_num [c]
  refine ⟨hη, hF, hidx, hlhs, hrhs, ?_⟩
  linarith

/-- Forward pointwise implication of **Proposition 2**: if $\mathsf{F} : \mathbb{R}^n \to
\mathbb{R}^n$ is $c$-strongly monotone with respect to $\|\cdot\|_{\infty,
[\boldsymbol{\eta}]^{-1}}$ and differentiable at $\boldsymbol{x}$, then $\lceil
-D\mathsf{F}(\boldsymbol{x}) \rceil_{\mathrm{M}} \boldsymbol{\eta} \le -c \boldsymbol{\eta}$. -/
private theorem metzlerMajorant_neg_jacobianMatrix_mulVec_le_of_stronglyMonotone {n : ℕ}
    {η : Fin n → ℝ} (hη : IsPositiveVec η) {c : ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : IsWeightedInfStronglyMonotone η c F) {x : Fin n → ℝ}
    (hx : DifferentiableAt ℝ F x) :
    metzlerMajorant (-jacobianMatrix F x) *ᵥ η ≤ (-c) • η := by
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  let v : Fin n → ℝ := fun j ↦
    if j = i then η i else if 0 ≤ -jacobianMatrix F x i j then η j else -η j
  have hv_abs : ∀ j : Fin n, |v j| = η j := by
    intro j
    dsimp only [v]
    split_ifs with hji hsign
    · subst hji; exact abs_of_pos (hη.pos j)
    · exact abs_of_pos (hη.pos j)
    · rw [abs_neg, abs_of_pos (hη.pos j)]
  have hv_norm : Matrix.weightedInfNorm η v = 1 := by
    apply le_antisymm
    · rw [weightedInfNorm_le_iff_mul hη zero_le_one]
      intro j; rw [one_mul, hv_abs j]
    · have h := Matrix.abs_div_le_weightedInfNorm η v i
      rwa [abs_div, abs_of_pos (hη.pos i), hv_abs i, div_self (hη.ne_zero i)] at h
  have hv_idx : |v i| / η i = Matrix.weightedInfNorm η v := by
    rw [hv_abs i, div_self (hη.ne_zero i), hv_norm]
  have hv_i : v i = η i := by simp [v]
  have h_fderiv_eq : fderiv ℝ F x v i = -(metzlerMajorant (-jacobianMatrix F x) *ᵥ η) i := by
    rw [← jacobianMatrix_mulVec_apply]
    simp only [mulVec, dotProduct, metzlerMajorant_apply, Matrix.neg_apply, v]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      split_ifs with hsign
      · rw [abs_of_nonneg hsign]; ring
      · push Not at hsign
        rw [abs_of_neg hsign]; ring
  let πi : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hcomp : HasFDerivAt (fun z ↦ F z i) (πi.comp (fderiv ℝ F x)) x :=
    πi.hasFDerivAt.comp x hx.hasFDerivAt
  have h_hasDeriv : HasDerivAt (fun t : ℝ ↦ F (x + t • v) i) (fderiv ℝ F x v i) 0 :=
    hcomp.hasLineDerivAt v
  have h_tendsto : Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • v) i - F x i))
      (𝓝[>] 0) (𝓝 (fderiv ℝ F x v i)) := by
    simpa using h_hasDeriv.tendsto_slope_zero_right
  have h_bound : ∀ᶠ t : ℝ in 𝓝[>] 0, c * η i ≤ t⁻¹ • (F (x + t • v) i - F x i) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hdiff_eq : (x + t • v) - x = t • v := add_sub_cancel_left x (t • v)
    have hnorm_t : Matrix.weightedInfNorm η ((x + t • v) - x) = t := by
      rw [hdiff_eq, Matrix.weightedInfNorm_smul, abs_of_pos ht, hv_norm, mul_one]
    have hidx_t : |(x + t • v) i - x i| / η i = Matrix.weightedInfNorm η ((x + t • v) - x) := by
      have h1 : (x + t • v) i - x i = t * v i := by simp [smul_eq_mul]
      rw [hnorm_t, h1, abs_mul, abs_of_pos ht, mul_div_assoc, hv_idx, hv_norm, mul_one]
    have hmono := hF.2 (x + t • v) x i hidx_t
    rw [hnorm_t] at hmono
    have hxi : (x + t • v) i - x i = t * η i := by simp [hv_i, smul_eq_mul]
    rw [hxi] at hmono
    have hη0 : η i ≠ 0 := hη.ne_zero i
    have ht0 : t ≠ 0 := ht.ne'
    have h_cancel : c * t ^ 2 ≤ ((t⁻¹ * (F (x + t • v) i - F x i)) * (t ^ 2 / η i)) := by
      have h_eq2 : ((F (x + t • v) i - F x i) * (t * η i)) / (η i) ^ 2 =
          (t⁻¹ * (F (x + t • v) i - F x i)) * (t ^ 2 / η i) := by field_simp
      rwa [h_eq2] at hmono
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht
    have h_div : c ≤ (t⁻¹ * (F (x + t • v) i - F x i)) / η i := by
      rw [le_div_iff₀ (hη.pos i)]
      have hmul : (c * t ^ 2) * η i ≤
          ((t⁻¹ * (F (x + t • v) i - F x i)) * (t ^ 2 / η i)) * η i :=
        mul_le_mul_of_nonneg_right h_cancel (hη.nonneg i)
      have h_rhs_eq : ((t⁻¹ * (F (x + t • v) i - F x i)) * (t ^ 2 / η i)) * η i =
          (t⁻¹ * (F (x + t • v) i - F x i)) * t ^ 2 := by field_simp
      rw [h_rhs_eq] at hmul
      nlinarith
    rw [smul_eq_mul]
    exact (le_div_iff₀ (hη.pos i)).mp h_div
  have h_lim : c * η i ≤ fderiv ℝ F x v i := ge_of_tendsto h_tendsto h_bound
  rw [h_fderiv_eq] at h_lim
  linarith

/-- Sufficiency direction of **Proposition 2**: a Lipschitz operator $\mathsf{F} : \mathbb{R}^n
\to \mathbb{R}^n$ satisfying $\lceil -D\mathsf{F}(\boldsymbol{x}) \rceil_{\mathrm{M}}
\boldsymbol{\eta} \le -c \boldsymbol{\eta}$ almost everywhere (with $c \ge 0$ and
$\boldsymbol{\eta} \in \mathbb{R}^n_+$) is $c$-strongly monotone with respect to
$\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$. -/
private theorem isWeightedInfStronglyMonotone_of_ae_metzlerMajorant_le {n : ℕ} {η : Fin n → ℝ}
    (hη : IsPositiveVec η) {c : ℝ} (hc : 0 ≤ c) {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K F)
    (h_ae : ∀ᵐ x ∂MeasureTheory.volume, metzlerMajorant (-jacobianMatrix F x) *ᵥ η ≤ (-c) • η) :
    IsWeightedInfStronglyMonotone η c F := by
  refine ⟨hc, fun x y i hi ↦ ?_⟩
  set v := x - y
  set r := Matrix.weightedInfNorm η v
  have hr_nonneg : 0 ≤ r := Matrix.weightedInfNorm_nonneg η v
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · have hv0 : v = 0 := (Matrix.weightedInfNorm_eq_zero_iff hη.ne_zero).mp hr0.symm
    have hxy : x = y := sub_eq_zero.mp hv0
    subst hxy
    simp [r, v]
  · have hvi_abs : |v i| = r * η i := (div_eq_iff (hη.ne_zero i)).mp hi
    let s : ℝ := if 0 ≤ v i then 1 else -1
    have hs_sq : s ^ 2 = 1 := by
      dsimp only [s]; split_ifs <;> norm_num
    have hs_abs : |s| = 1 := by
      dsimp only [s]; split_ifs <;> norm_num
    have hvi_eq : v i = s * (r * η i) := by
      dsimp only [s]
      split_ifs with hnonneg
      · rw [one_mul, ← hvi_abs, abs_of_nonneg hnonneg]
      · push Not at hnonneg
        rw [← hvi_abs, abs_of_neg hnonneg]; ring
    have hv_le : ∀ j : Fin n, |v j| ≤ r * η j := Matrix.abs_le_weightedInfNorm_mul hη.pos v
    obtain ⟨K, hK⟩ := hLip
    let G : (Fin n → ℝ) → (Fin n → ℝ) := fun z ↦ (-s) • F z
    have hLip_G : ∃ K', LipschitzWith K' G := by
      refine ⟨1 * K, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
      simp only [G, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, hs_abs,
        one_mul]
      exact hK.dist_le_mul a b
    have hG_ae : ∀ᵐ z ∂MeasureTheory.volume, fderiv ℝ G z v i ≤ (-c * r) * η i := by
      filter_upwards [h_ae] with z hz
      have hfderiv_G : fderiv ℝ G z = (-s) • fderiv ℝ F z := by
        change fderiv ℝ ((-s) • F) z = (-s) • fderiv ℝ F z
        by_cases hdiff : DifferentiableAt ℝ F z
        · exact fderiv_const_smul hdiff (-s)
        · have hs_ne : (-s : ℝ) ≠ 0 := by
            dsimp only [s]; split_ifs <;> norm_num
          have hnot : ¬ DifferentiableAt ℝ ((-s) • F) z := by
            intro h
            have h1 := h.const_smul (-s)⁻¹
            rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul] at h1
            exact hdiff h1
          rw [fderiv_zero_of_not_differentiableAt hdiff, fderiv_zero_of_not_differentiableAt hnot,
            smul_zero]
      rw [hfderiv_G, smul_apply, Pi.smul_apply, smul_eq_mul, ← jacobianMatrix_mulVec_apply]
      calc
        (-s) * (jacobianMatrix F z *ᵥ v) i
            = ∑ j : Fin n, (-s * jacobianMatrix F z i j) * v j := by
              simp only [mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j : Fin n, r * (metzlerMajorant (-jacobianMatrix F z) i j * η j) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              by_cases hij : i = j
              · subst hij
                rw [hvi_eq, metzlerMajorant_diag, Matrix.neg_apply]
                have h_alg : (-s * jacobianMatrix F z i i) * (s * (r * η i)) =
                    s ^ 2 * (r * (-jacobianMatrix F z i i * η i)) := by ring
                rw [h_alg, hs_sq, one_mul]
              · rw [metzlerMajorant_offDiag _ hij, Matrix.neg_apply]
                calc
                  (-s * jacobianMatrix F z i j) * v j
                      ≤ |(-s * jacobianMatrix F z i j) * v j| := le_abs_self _
                  _ = |s| * |-jacobianMatrix F z i j| * |v j| := by
                      rw [abs_mul, abs_mul, abs_neg, abs_neg]
                  _ ≤ 1 * |-jacobianMatrix F z i j| * (r * η j) := by
                      rw [hs_abs]
                      exact mul_le_mul_of_nonneg_left (hv_le j) (by positivity)
                  _ = r * (|-jacobianMatrix F z i j| * η j) := by ring
        _ = r * (metzlerMajorant (-jacobianMatrix F z) *ᵥ η) i := by
              simp only [mulVec, dotProduct, Finset.mul_sum]
        _ ≤ r * ((-c) * η i) := mul_le_mul_of_nonneg_left (hz i) hr_pos.le
        _ = (-c * r) * η i := by ring
    have h_step := sub_apply_le_of_ae_fderiv_le hLip_G v i ((-c * r) * η i) hG_ae y
    have hxy : y + v = x := add_sub_cancel y x
    rw [hxy] at h_step
    simp only [G, Pi.smul_apply, smul_eq_mul] at h_step
    have h_mon : c * r * η i ≤ s * (F x i - F y i) := by linarith
    have h_scale_pos : 0 < (r * η i) / (η i) ^ 2 :=
      div_pos (mul_pos hr_pos (hη.pos i)) (sq_pos_of_pos (hη.pos i))
    have h_mul := mul_le_mul_of_nonneg_right h_mon h_scale_pos.le
    have hη0 : η i ≠ 0 := hη.ne_zero i
    have h_lhs : (c * r * η i) * ((r * η i) / (η i) ^ 2) = c * r ^ 2 := by field_simp
    have h_rhs : (s * (F x i - F y i)) * ((r * η i) / (η i) ^ 2) =
        ((F x i - F y i) * (x i - y i)) / (η i) ^ 2 := by
      have hv_sub : x i - y i = v i := rfl
      rw [hv_sub, hvi_eq]
      field_simp
    rwa [h_lhs, h_rhs] at h_mul

/-- **Proposition 2**: for $\boldsymbol{\eta} \in
\mathbb{R}^n_+$ and $c \ge 0$, a Lipschitz operator $\mathsf{F} : \mathbb{R}^n \to \mathbb{R}^n$
is $c$-strongly monotone with respect to $\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$ if and
only if $\lceil -D\mathsf{F}(\boldsymbol{x}) \rceil_{\mathrm{M}} \boldsymbol{\eta} \le -c
\boldsymbol{\eta}$ for almost every $\boldsymbol{x} \in \mathbb{R}^n$. -/
theorem isWeightedInfStronglyMonotone_iff_ae_metzlerMajorant {n : ℕ} {η : Fin n → ℝ}
    (hη : IsPositiveVec η) {c : ℝ} (hc : 0 ≤ c) {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K F) : IsWeightedInfStronglyMonotone η c F ↔
      ∀ᵐ x ∂MeasureTheory.volume, metzlerMajorant (-jacobianMatrix F x) *ᵥ η ≤ (-c) • η := by
  obtain ⟨K, hK⟩ := hLip
  refine ⟨fun hF ↦ ?_, isWeightedInfStronglyMonotone_of_ae_metzlerMajorant_le hη hc ⟨K, hK⟩⟩
  filter_upwards [hK.ae_differentiableAt] with x hx
  exact metzlerMajorant_neg_jacobianMatrix_mulVec_le_of_stronglyMonotone hη hF hx

/-- **Theorem 2**, part `(a)`: if $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is a Lipschitz
$(b, c)$-enriched weakly contractive operator with respect to $\|\cdot\|_{\infty,
[\boldsymbol{\eta}]^{-1}}$ (for any $b \ge 0$), then $\mathsf{F} := \mathsf{I} - \mathsf{T}$ is
$c$-strongly monotone with respect to $\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$. -/
theorem thm_mono_ene_mp {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η) {b c : ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T)
    (hT : IsWeightedInfEnrichedWeaklyContractive η b c T) :
    IsWeightedInfStronglyMonotone η c (fun x ↦ x - T x) := by
  obtain ⟨K, hK⟩ := hLip
  have hTw := (isWeightedInfEnrichedWeaklyContractive_def η b c T).mp hT
  have hLip_F : ∃ K', LipschitzWith K' (fun x : Fin n → ℝ ↦ x - T x) :=
    ⟨1 + K, LipschitzWith.id.sub hK⟩
  rw [isWeightedInfStronglyMonotone_iff_ae_metzlerMajorant hη hTw.2.1.1 hLip_F]
  have h_ae := (thm_inf_coenex hη hTw.1 hTw.2.1 ⟨K, hK⟩).mp hT
  filter_upwards [hK.ae_differentiableAt, h_ae] with x hx h_abs
  have hid : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y) x := differentiableAt_id
  have hjac_F : -jacobianMatrix (fun y : Fin n → ℝ ↦ y - T y) x =
      (b • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) + (-(b + 1)) • 1 := by
    rw [jacobianMatrix_sub hid hx, jacobianMatrix_fun_id]
    ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hjac_F, metzlerMajorant_add_smul_one_right]
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply]
  have h1 : (metzlerMajorant (b • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) *ᵥ η) i ≤
      (b - c + 1) * η i :=
    (metzlerMajorant_mulVec_le_absMajorant_mulVec _ hη.nonneg i).trans (h_abs i)
  linarith

/-- **Theorem 2**, part `(b)`: if $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is Lipschitz,
$\mathsf{F} := \mathsf{I} - \mathsf{T}$ is $c$-strongly monotone with respect to
$\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$, $b \ge \max(0, \mathrm{diagL}(-\mathsf{T}))$,
and $c \le b + 1$, then $\mathsf{T}$ is $(b, c)$-enriched weakly contractive with respect to
$\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$. -/
theorem thm_mono_ene_mpr {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η) {b c : ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T)
    (hF : IsWeightedInfStronglyMonotone η c (fun x ↦ x - T x))
    (hb : max 0 (diagL (fun y ↦ -T y)) ≤ b) (hcb : c ≤ b + 1) :
    IsWeightedInfEnrichedWeaklyContractive η b c T := by
  have hb0 : 0 ≤ b := (le_max_left 0 _).trans hb
  have hc : c ∈ Set.Icc 0 (b + 1) := ⟨hF.1, hcb⟩
  obtain ⟨K, hK⟩ := hLip
  have hLip_F : ∃ K', LipschitzWith K' (fun x : Fin n → ℝ ↦ x - T x) :=
    ⟨1 + K, LipschitzWith.id.sub hK⟩
  have h_ae := (isWeightedInfStronglyMonotone_iff_ae_metzlerMajorant hη hF.1 hLip_F).mp hF
  rw [thm_inf_coenex hη hb0 hc ⟨K, hK⟩]
  filter_upwards [hK.ae_differentiableAt, ae_neg_jacobianMatrix_diag_le_diagL_neg ⟨K, hK⟩,
    h_ae] with x hx hdiag hmetz
  have h_diag_nonneg : ∀ i : Fin n,
      0 ≤ (b • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x) i i := by
    intro i
    have hi : -jacobianMatrix T x i i ≤ b := (hdiag i).trans ((le_max_right 0 _).trans hb)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith
  have hid : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y) x := differentiableAt_id
  have hjac_eq : b • (1 : Matrix (Fin n) (Fin n) ℝ) + jacobianMatrix T x =
      (b + 1) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (-jacobianMatrix (fun y : Fin n → ℝ ↦ y - T y) x) := by
    rw [jacobianMatrix_sub hid hx, jacobianMatrix_fun_id]
    ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [absMajorant_eq_metzlerMajorant_of_diag_nonneg h_diag_nonneg, hjac_eq,
    metzlerMajorant_add_smul_one]
  intro i
  have hmi : (metzlerMajorant (-jacobianMatrix (fun y : Fin n → ℝ ↦ y - T y) x) *ᵥ η) i ≤
      (-c) * η i := hmetz i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply]
  linarith

/-- **Theorem 2**, part `(b)` on positive-dimensional spaces $\mathbb{R}^n$ (`[NeZero n]`): the
upper bound $c \le b + 1$ follows automatically from $c$-strong monotonicity of $\mathsf{I} -
\mathsf{T}$ and $b \ge \max(0, \mathrm{diagL}(-\mathsf{T}))$. -/
theorem thm_mono_ene_mpr_of_neZero {n : ℕ} [NeZero n] {η : Fin n → ℝ} (hη : IsPositiveVec η)
    {b c : ℝ} {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T)
    (hF : IsWeightedInfStronglyMonotone η c (fun x ↦ x - T x))
    (hb : max 0 (diagL (fun y ↦ -T y)) ≤ b) :
    IsWeightedInfEnrichedWeaklyContractive η b c T := by
  obtain ⟨K, hK⟩ := hLip
  have hLip_F : ∃ K', LipschitzWith K' (fun x : Fin n → ℝ ↦ x - T x) :=
    ⟨1 + K, LipschitzWith.id.sub hK⟩
  have h_ae := (isWeightedInfStronglyMonotone_iff_ae_metzlerMajorant hη hF.1 hLip_F).mp hF
  obtain ⟨x, hx, hdiag, hmetz⟩ :=
    (hK.ae_differentiableAt.and
      ((ae_neg_jacobianMatrix_diag_le_diagL_neg ⟨K, hK⟩).and h_ae)).exists
  have h0 : (metzlerMajorant (-jacobianMatrix (fun y : Fin n → ℝ ↦ y - T y) x) *ᵥ η) 0 ≤
      (-c) * η 0 := hmetz 0
  have hid : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y) x := differentiableAt_id
  have h_lower : (jacobianMatrix T x 0 0 - 1) * η 0 ≤
      (metzlerMajorant (-jacobianMatrix (fun y : Fin n → ℝ ↦ y - T y) x) *ᵥ η) 0 := by
    simp only [mulVec, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    have hdiag_term : metzlerMajorant (-jacobianMatrix (fun y : Fin n → ℝ ↦ y - T y) x) 0 0 *
        η 0 = (jacobianMatrix T x 0 0 - 1) * η 0 := by
      rw [metzlerMajorant_diag, jacobianMatrix_sub hid hx, jacobianMatrix_fun_id]
      simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.one_apply_eq]
      ring
    have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin n),
        metzlerMajorant (-jacobianMatrix (fun y : Fin n → ℝ ↦ y - T y) x) 0 j * η j := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hj0 : (0 : Fin n) ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [metzlerMajorant_offDiag _ hj0]
      exact mul_nonneg (abs_nonneg _) (hη.nonneg j)
    linarith
  have h_cancel : jacobianMatrix T x 0 0 - 1 ≤ -c :=
    le_of_mul_le_mul_right (h_lower.trans h0) (hη.pos 0)
  have hdiag0 : -jacobianMatrix T x 0 0 ≤ b :=
    (hdiag 0).trans ((le_max_right 0 _).trans hb)
  have hcb : c ≤ b + 1 := by linarith
  exact thm_mono_ene_mpr hη ⟨K, hK⟩ hF hb hcb

private theorem abs_jacobianMatrix_apply_le {n : ℕ} {K : ℝ≥0} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hK : LipschitzWith K T) (x : Fin n → ℝ) (i j : Fin n) :
    |jacobianMatrix T x i j| ≤ (K : ℝ) := by
  let e_j : Fin n → ℝ := Pi.single j 1
  have h1 : ‖fderiv ℝ T x e_j i‖ ≤ ‖fderiv ℝ T x e_j‖ := norm_le_pi_norm _ i
  have h2 : ‖fderiv ℝ T x e_j‖ ≤ ‖fderiv ℝ T x‖ * ‖e_j‖ :=
    ContinuousLinearMap.le_opNorm (fderiv ℝ T x) e_j
  have h3 : ‖fderiv ℝ T x‖ ≤ (K : ℝ) := norm_fderiv_le_of_lipschitz ℝ hK
  have h4 : ‖e_j‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    by_cases hkj : k = j <;> simp [e_j, hkj]
  rw [jacobianMatrix_apply, ← Real.norm_eq_abs]
  have h34 : ‖fderiv ℝ T x‖ * ‖e_j‖ ≤ (K : ℝ) * 1 :=
    mul_le_mul h3 h4 (norm_nonneg _) K.coe_nonneg
  linarith

private theorem diagL_le_of_ae {n : ℕ} [NeZero n] {S : (Fin n → ℝ) → (Fin n → ℝ)}
    (hLip : ∃ K, LipschitzWith K S) {L : ℝ}
    (hL : ∀ᵐ x ∂MeasureTheory.volume, ∀ i : Fin n, jacobianMatrix S x i i ≤ L) :
    diagL S ≤ L := by
  obtain ⟨K, hK⟩ := hLip
  rw [diagL_def]
  refine csInf_le ⟨-(K : ℝ), ?_⟩ hL
  rintro M (hM : ∀ᵐ x ∂MeasureTheory.volume, ∀ i : Fin n, jacobianMatrix S x i i ≤ M)
  obtain ⟨x, hx⟩ := hM.exists
  have h0 : jacobianMatrix S x 0 0 ≤ M := hx 0
  have habs : |jacobianMatrix S x 0 0| ≤ (K : ℝ) := abs_jacobianMatrix_apply_le hK x 0 0
  linarith [(abs_le.mp habs).1]

/-- Joint non-vacuity witness for **Theorem 2** (`thm_mono_ene_mp` and
`thm_mono_ene_mpr_of_neZero`) on $\mathbb{R}^2$ (`Fin 2`): a genuinely coupled linear operator
$\mathsf{T}(\boldsymbol{x}) = A\boldsymbol{x}$ with non-zero off-diagonal entries, negative
diagonal entry $A_{00} < 0$, positive weight vector $\boldsymbol{\eta} = (1, 2)$, enrichment
parameter $b = 1 \ge \max(0, \mathrm{diagL}(-\mathsf{T}))$, and margin $c = 1/4$ is $(b,
c)$-enriched weakly contractive, and $\mathsf{I} - \mathsf{T}$ is $c$-strongly monotone with
respect to $\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$. -/
theorem thm_mono_ene_nonvacuous_fin_two :
    let η : Fin 2 → ℝ := ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1 / 2, 1 / 2], ![1 / 8, 1 / 4]]
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ A *ᵥ x
    let b : ℝ := 1
    let c : ℝ := 1 / 4
    A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ A 0 0 < 0 ∧ IsPositiveVec η ∧ (∃ K, LipschitzWith K T) ∧
      max 0 (diagL (fun y ↦ -T y)) ≤ b ∧ 0 < c ∧
      IsWeightedInfEnrichedWeaklyContractive η b c T ∧
      IsWeightedInfStronglyMonotone η c (fun x ↦ x - T x) := by
  intro η A T b c
  have hA01 : A 0 1 ≠ 0 := by simp [A]
  have hA10 : A 1 0 ≠ 0 := by simp [A]
  have hA00 : A 0 0 < 0 := by simp [A]; norm_num
  have hη : IsPositiveVec η := isPositiveVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [η]
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hLip : ∃ K, LipschitzWith K T := ⟨‖L‖₊, L.lipschitzWith⟩
  have hDiff : Differentiable ℝ T := L.differentiable
  obtain ⟨K, hK⟩ := hLip
  have hLip_neg : ∃ K', LipschitzWith K' (fun y ↦ -T y) :=
    ⟨K, LipschitzWith.of_dist_le_mul fun x z ↦ by simpa [dist_neg_neg] using hK.dist_le_mul x z⟩
  have h_diagL : diagL (fun y ↦ -T y) ≤ 1 := by
    refine diagL_le_of_ae hLip_neg (Eventually.of_forall fun x i ↦ ?_)
    rw [jacobianMatrix_neg, Matrix.neg_apply, jacobianMatrix_mulVec_const]
    fin_cases i <;> simp [A] <;> norm_num
  have hb_max : max 0 (diagL (fun y ↦ -T y)) ≤ b := max_le (by norm_num [b]) h_diagL
  have hc_pos : 0 < c := by norm_num [c]
  have hEWC : IsWeightedInfEnrichedWeaklyContractive η b c T := by
    rw [thm_inf_coenex_of_differentiable hη (by norm_num [b])
      ⟨by norm_num [c], by norm_num [b, c]⟩ ⟨K, hK⟩ hDiff]
    intro x i
    rw [jacobianMatrix_mulVec_const]
    fin_cases i <;>
      simp [A, η, b, c, mulVec, dotProduct, Fin.sum_univ_two, absMajorant_apply] <;>
      norm_num
  have hMono : IsWeightedInfStronglyMonotone η c (fun x ↦ x - T x) :=
    thm_mono_ene_mp hη ⟨K, hK⟩ hEWC
  exact ⟨hA01, hA10, hA00, hη, ⟨K, hK⟩, hb_max, hc_pos, hEWC, hMono⟩

/-! ### 2. Order-Preserving Operators, Monotone Systems, and Subhomogeneity (Section 2.E) -/

/-- An operator $\mathsf{T} : X \to X$ on a preordered space is order-preserving if $\boldsymbol{x}
\le \boldsymbol{y} \implies \mathsf{T}(\boldsymbol{x}) \le \mathsf{T}(\boldsymbol{y})$. -/
def IsOrderPreserving {X : Type*} [Preorder X] (T : X → X) : Prop := Monotone T

/-- Definitional expansion of `IsOrderPreserving`. -/
theorem isOrderPreserving_def {X : Type*} [Preorder X] (T : X → X) :
    IsOrderPreserving T ↔ Monotone T := Iff.rfl

/-- Elementwise characterization of `IsOrderPreserving`. -/
@[simp, grind =]
theorem isOrderPreserving_iff {X : Type*} [Preorder X] {T : X → X} :
    IsOrderPreserving T ↔ ∀ x y : X, x ≤ y → T x ≤ T y := Iff.rfl

/-- A discrete-time dynamical system $\boldsymbol{x}(k + 1) = \mathsf{T}(\boldsymbol{x}(k))$ is
monotone if its update operator $\mathsf{T}$ is order-preserving. -/
def IsMonotoneSystem {X : Type*} [Preorder X] (T : X → X) : Prop := IsOrderPreserving T

/-- Definitional expansion of `IsMonotoneSystem`. -/
theorem isMonotoneSystem_def {X : Type*} [Preorder X] (T : X → X) :
    IsMonotoneSystem T ↔ IsOrderPreserving T := Iff.rfl

/-- Equivalence between `IsMonotoneSystem` and `IsOrderPreserving`. -/
@[simp, grind =]
theorem isMonotoneSystem_iff {X : Type*} [Preorder X] {T : X → X} :
    IsMonotoneSystem T ↔ IsOrderPreserving T := Iff.rfl

/-- **Proposition 3**: a Lipschitz operator $\mathsf{T} : \mathbb{R}^n \to
\mathbb{R}^n$ is order-preserving if and only if its Jacobian matrix $D\mathsf{T}(\boldsymbol{x})$
is entrywise nonnegative for almost every $\boldsymbol{x} \in \mathbb{R}^n$. -/
theorem isOrderPreserving_iff_ae_jacobianMatrix_nonneg {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T) :
    IsOrderPreserving T ↔
      ∀ᵐ x ∂MeasureTheory.volume, (jacobianMatrix T x).IsEntrywiseNonneg := by
  obtain ⟨K, hK⟩ := hLip
  constructor
  · intro hT
    filter_upwards [hK.ae_differentiableAt] with x hx
    rw [Matrix.isEntrywiseNonneg_iff]
    intro i j
    let e_j : Fin n → ℝ := Pi.single j 1
    let πi : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
    have hcomp : HasFDerivAt (fun z ↦ T z i) (πi.comp (fderiv ℝ T x)) x :=
      πi.hasFDerivAt.comp x hx.hasFDerivAt
    have h_hasDeriv : HasDerivAt (fun t : ℝ ↦ T (x + t • e_j) i) (fderiv ℝ T x e_j i) 0 :=
      hcomp.hasLineDerivAt e_j
    have h_tendsto : Tendsto (fun t : ℝ ↦ t⁻¹ • (T (x + t • e_j) i - T x i))
        (𝓝[>] 0) (𝓝 (fderiv ℝ T x e_j i)) := by
      simpa using h_hasDeriv.tendsto_slope_zero_right
    have h_nonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (T (x + t • e_j) i - T x i) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hle : x ≤ x + t • e_j := by
        intro k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, le_add_iff_nonneg_right]
        refine mul_nonneg ht.le ?_
        by_cases hkj : k = j
        · subst hkj; simp [e_j]
        · simp [e_j, Pi.single_eq_of_ne hkj]
      have hTi : T x i ≤ T (x + t • e_j) i := hT hle i
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hTi)
    rw [jacobianMatrix_apply]
    exact ge_of_tendsto h_tendsto h_nonneg
  · intro h_ae x y hxy i
    set v := y - x
    have hv_nonneg : ∀ j : Fin n, 0 ≤ v j := fun j ↦ sub_nonneg.mpr (hxy j)
    have h_fderiv_nonneg : ∀ᵐ z ∂MeasureTheory.volume, 0 ≤ fderiv ℝ T z v i := by
      filter_upwards [h_ae] with z hz
      rw [← jacobianMatrix_mulVec_apply]
      exact hz.mulVec_nonneg hv_nonneg i
    have h_step := le_sub_apply_of_ae_le_fderiv ⟨K, hK⟩ v i 0 h_fderiv_nonneg x
    have hxy_eq : x + v = y := add_sub_cancel x y
    rw [hxy_eq] at h_step
    linarith

/-- An operator $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is $c$-strictly
$\boldsymbol{\eta}$-subhomogeneous if $c \ge 0$ and $\mathsf{T}(\boldsymbol{x} + \theta
\boldsymbol{\eta}) \le \mathsf{T}(\boldsymbol{x}) + \theta (1 - c) \boldsymbol{\eta}$ for all
$\boldsymbol{x} \in \mathbb{R}^n$ and $\theta > 0$. -/
def IsStrictlySubhomogeneous {n : Type*} (η : n → ℝ) (c : ℝ)
    (T : (n → ℝ) → (n → ℝ)) : Prop :=
  0 ≤ c ∧ ∀ (x : n → ℝ) (θ : ℝ), 0 < θ → T (x + θ • η) ≤ T x + (θ * (1 - c)) • η

/-- Definitional expansion of `IsStrictlySubhomogeneous`. -/
theorem isStrictlySubhomogeneous_def {n : Type*} (η : n → ℝ) (c : ℝ)
    (T : (n → ℝ) → (n → ℝ)) : IsStrictlySubhomogeneous η c T ↔
      0 ≤ c ∧ ∀ (x : n → ℝ) (θ : ℝ), 0 < θ → T (x + θ • η) ≤ T x + (θ * (1 - c)) • η :=
  Iff.rfl

/-- Elementwise characterization of `IsStrictlySubhomogeneous`. -/
@[simp, grind =]
theorem isStrictlySubhomogeneous_iff {n : Type*} {η : n → ℝ} {c : ℝ}
    {T : (n → ℝ) → (n → ℝ)} : IsStrictlySubhomogeneous η c T ↔
      0 ≤ c ∧ ∀ (x : n → ℝ) (θ : ℝ), 0 < θ → ∀ i : n,
        T (x + θ • η) i ≤ T x i + θ * (1 - c) * η i := by
  simp only [IsStrictlySubhomogeneous, Pi.le_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc]

/-- An operator $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is $\boldsymbol{\eta}$-subhomogeneous
if it is $0$-strictly $\boldsymbol{\eta}$-subhomogeneous. -/
def IsSubhomogeneous {n : Type*} (η : n → ℝ) (T : (n → ℝ) → (n → ℝ)) : Prop :=
  IsStrictlySubhomogeneous η 0 T

/-- Definitional expansion of `IsSubhomogeneous`. -/
theorem isSubhomogeneous_def {n : Type*} (η : n → ℝ) (T : (n → ℝ) → (n → ℝ)) :
    IsSubhomogeneous η T ↔ IsStrictlySubhomogeneous η 0 T := Iff.rfl

/-- Characterization of `IsSubhomogeneous`. -/
@[simp, grind =]
theorem isSubhomogeneous_iff {n : Type*} {η : n → ℝ} {T : (n → ℝ) → (n → ℝ)} :
    IsSubhomogeneous η T ↔ ∀ (x : n → ℝ) (θ : ℝ), 0 < θ → T (x + θ • η) ≤ T x + θ • η := by
  simp [IsSubhomogeneous, IsStrictlySubhomogeneous]

/-- An operator $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is $c$-strictly
$\boldsymbol{\eta}$-homogeneous if $c \ge 0$ and $\mathsf{T}(\boldsymbol{x} + \theta
\boldsymbol{\eta}) = \mathsf{T}(\boldsymbol{x}) + \theta (1 - c) \boldsymbol{\eta}$ for all
$\boldsymbol{x} \in \mathbb{R}^n$ and $\theta > 0$. -/
def IsStrictlyHomogeneous {n : Type*} (η : n → ℝ) (c : ℝ)
    (T : (n → ℝ) → (n → ℝ)) : Prop :=
  0 ≤ c ∧ ∀ (x : n → ℝ) (θ : ℝ), 0 < θ → T (x + θ • η) = T x + (θ * (1 - c)) • η

/-- Definitional expansion of `IsStrictlyHomogeneous`. -/
theorem isStrictlyHomogeneous_def {n : Type*} (η : n → ℝ) (c : ℝ)
    (T : (n → ℝ) → (n → ℝ)) : IsStrictlyHomogeneous η c T ↔
      0 ≤ c ∧ ∀ (x : n → ℝ) (θ : ℝ), 0 < θ → T (x + θ • η) = T x + (θ * (1 - c)) • η :=
  Iff.rfl

/-- Characterization of `IsStrictlyHomogeneous`. -/
@[simp, grind =]
theorem isStrictlyHomogeneous_iff {n : Type*} {η : n → ℝ} {c : ℝ}
    {T : (n → ℝ) → (n → ℝ)} : IsStrictlyHomogeneous η c T ↔
      0 ≤ c ∧ ∀ (x : n → ℝ) (θ : ℝ), 0 < θ → T (x + θ • η) = T x + (θ * (1 - c)) • η :=
  Iff.rfl

/-- Every $c$-strictly $\boldsymbol{\eta}$-homogeneous operator is $c$-strictly
$\boldsymbol{\eta}$-subhomogeneous. -/
theorem IsStrictlyHomogeneous.isStrictlySubhomogeneous {n : Type*} {η : n → ℝ} {c : ℝ}
    {T : (n → ℝ) → (n → ℝ)} (hT : IsStrictlyHomogeneous η c T) :
    IsStrictlySubhomogeneous η c T :=
  ⟨hT.1, fun x θ hθ ↦ (hT.2 x θ hθ).le⟩

/-- An operator $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is $\boldsymbol{\eta}$-homogeneous if
it is $0$-strictly $\boldsymbol{\eta}$-homogeneous. -/
def IsHomogeneous {n : Type*} (η : n → ℝ) (T : (n → ℝ) → (n → ℝ)) : Prop :=
  IsStrictlyHomogeneous η 0 T

/-- Definitional expansion of `IsHomogeneous`. -/
theorem isHomogeneous_def {n : Type*} (η : n → ℝ) (T : (n → ℝ) → (n → ℝ)) :
    IsHomogeneous η T ↔ IsStrictlyHomogeneous η 0 T := Iff.rfl

/-- Characterization of `IsHomogeneous`. -/
@[simp, grind =]
theorem isHomogeneous_iff {n : Type*} {η : n → ℝ} {T : (n → ℝ) → (n → ℝ)} :
    IsHomogeneous η T ↔ ∀ (x : n → ℝ) (θ : ℝ), 0 < θ → T (x + θ • η) = T x + θ • η := by
  simp [IsHomogeneous, IsStrictlyHomogeneous]

/-- **Proposition 4** (`\label{prop:sh}`, subhomogeneous part): for $c \ge 0$, a Lipschitz
operator $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is $c$-strictly
$\boldsymbol{\eta}$-subhomogeneous if and only if $D\mathsf{T}(\boldsymbol{x})\boldsymbol{\eta}
\le (1 - c)\boldsymbol{\eta}$ for almost every $\boldsymbol{x} \in \mathbb{R}^n$. -/
theorem isStrictlySubhomogeneous_iff_ae_jacobianMatrix_mulVec_le {n : ℕ} (η : Fin n → ℝ)
    {c : ℝ} (hc : 0 ≤ c) {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T) :
    IsStrictlySubhomogeneous η c T ↔
      ∀ᵐ x ∂MeasureTheory.volume, jacobianMatrix T x *ᵥ η ≤ (1 - c) • η := by
  obtain ⟨K, hK⟩ := hLip
  constructor
  · intro hT
    filter_upwards [hK.ae_differentiableAt] with x hx i
    let πi : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
    have hcomp : HasFDerivAt (fun z ↦ T z i) (πi.comp (fderiv ℝ T x)) x :=
      πi.hasFDerivAt.comp x hx.hasFDerivAt
    have h_hasDeriv : HasDerivAt (fun θ : ℝ ↦ T (x + θ • η) i) (fderiv ℝ T x η i) 0 :=
      hcomp.hasLineDerivAt η
    have h_tendsto : Tendsto (fun θ : ℝ ↦ θ⁻¹ • (T (x + θ • η) i - T x i))
        (𝓝[>] 0) (𝓝 (fderiv ℝ T x η i)) := by
      simpa using h_hasDeriv.tendsto_slope_zero_right
    have h_bound : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ⁻¹ • (T (x + θ • η) i - T x i) ≤ (1 - c) * η i := by
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
      have hsub := hT.2 x θ hθ i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsub
      rw [smul_eq_mul, inv_mul_le_iff₀ hθ]
      linarith
    rw [jacobianMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    exact le_of_tendsto h_tendsto h_bound
  · intro h_ae
    refine ⟨hc, fun x θ hθ i ↦ ?_⟩
    set v := θ • η
    have h_fderiv_le : ∀ᵐ z ∂MeasureTheory.volume, fderiv ℝ T z v i ≤ (θ * (1 - c)) * η i := by
      filter_upwards [h_ae] with z hz
      have hzi : (jacobianMatrix T z *ᵥ η) i ≤ (1 - c) * η i := hz i
      rw [← jacobianMatrix_mulVec_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hzi hθ.le
      linarith
    have h_step := sub_apply_le_of_ae_fderiv_le ⟨K, hK⟩ v i ((θ * (1 - c)) * η i) h_fderiv_le x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith

/-- **Proposition 4** (`\label{prop:sh}`, homogeneous part): for $c \ge 0$, a Lipschitz operator
$\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ is $c$-strictly $\boldsymbol{\eta}$-homogeneous if
and only if $D\mathsf{T}(\boldsymbol{x})\boldsymbol{\eta} = (1 - c)\boldsymbol{\eta}$ for almost
every $\boldsymbol{x} \in \mathbb{R}^n$. -/
theorem isStrictlyHomogeneous_iff_ae_jacobianMatrix_mulVec_eq {n : ℕ} (η : Fin n → ℝ)
    {c : ℝ} (hc : 0 ≤ c) {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T) :
    IsStrictlyHomogeneous η c T ↔
      ∀ᵐ x ∂MeasureTheory.volume, jacobianMatrix T x *ᵥ η = (1 - c) • η := by
  obtain ⟨K, hK⟩ := hLip
  constructor
  · intro hT
    filter_upwards [hK.ae_differentiableAt] with x hx
    ext i
    let πi : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
    have hcomp : HasFDerivAt (fun z ↦ T z i) (πi.comp (fderiv ℝ T x)) x :=
      πi.hasFDerivAt.comp x hx.hasFDerivAt
    have h_hasDeriv : HasDerivAt (fun θ : ℝ ↦ T (x + θ • η) i) (fderiv ℝ T x η i) 0 :=
      hcomp.hasLineDerivAt η
    have h_tendsto : Tendsto (fun θ : ℝ ↦ θ⁻¹ • (T (x + θ • η) i - T x i))
        (𝓝[>] 0) (𝓝 (fderiv ℝ T x η i)) := by
      simpa using h_hasDeriv.tendsto_slope_zero_right
    have h_ev_eq : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ⁻¹ • (T (x + θ • η) i - T x i) = (1 - c) * η i := by
      filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
      have heq := congr_fun (hT.2 x θ hθ) i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq
      rw [smul_eq_mul, heq, add_sub_cancel_left, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ hθ.ne', one_mul]
    have h_tendsto_const : Tendsto (fun θ : ℝ ↦ θ⁻¹ • (T (x + θ • η) i - T x i))
        (𝓝[>] 0) (𝓝 ((1 - c) * η i)) :=
      tendsto_const_nhds.congr' (h_ev_eq.mono fun _ h ↦ h.symm)
    rw [jacobianMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    exact tendsto_nhds_unique h_tendsto h_tendsto_const
  · intro h_ae
    refine ⟨hc, fun x θ hθ ↦ ?_⟩
    ext i
    set v := θ • η
    have h_fderiv_eq : ∀ᵐ z ∂MeasureTheory.volume, fderiv ℝ T z v i = (θ * (1 - c)) * η i := by
      filter_upwards [h_ae] with z hz
      have hzi : (jacobianMatrix T z *ᵥ η) i = (1 - c) * η i := congr_fun hz i
      rw [← jacobianMatrix_mulVec_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hzi]
      ring
    have h_le := sub_apply_le_of_ae_fderiv_le ⟨K, hK⟩ v i ((θ * (1 - c)) * η i)
      (h_fderiv_eq.mono fun _ h ↦ h.le) x
    have h_ge := le_sub_apply_of_ae_le_fderiv ⟨K, hK⟩ v i ((θ * (1 - c)) * η i)
      (h_fderiv_eq.mono fun _ h ↦ h.ge) x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith

private theorem absMajorant_smul_one_add_mulVec_le_iff {n : ℕ} {η : Fin n → ℝ} {b c : ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hMetz : M.IsMetzler) (hDiag : ∀ i : Fin n, -M i i ≤ b) :
    absMajorant (b • (1 : Matrix (Fin n) (Fin n) ℝ) + M) *ᵥ η ≤ (b - c + 1) • η ↔
      M *ᵥ η ≤ (1 - c) • η := by
  have h_nonneg : (b • (1 : Matrix (Fin n) (Fin n) ℝ) + M).IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]
    intro i j
    by_cases hij : i = j
    · subst hij
      have hdi : -M i i ≤ b := hDiag i
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
        mul_zero, zero_add]
      exact hMetz.offDiag hij
  have h_abs_eq : absMajorant (b • (1 : Matrix (Fin n) (Fin n) ℝ) + M) =
      b • (1 : Matrix (Fin n) (Fin n) ℝ) + M := by
    ext i j
    simp only [absMajorant_apply]
    exact abs_of_nonneg (h_nonneg.apply i j)
  rw [h_abs_eq]
  constructor
  · intro h i
    have hi := h i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · intro h i
    have hi := h i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith

/-- **Theorem 3**: on $\mathbb{R}^n$ (`[NeZero n]`), let
$\boldsymbol{\eta} \in \mathbb{R}^n_+$, let $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$ be a
Lipschitz operator whose Jacobian matrix $D\mathsf{T}(\boldsymbol{x})$ is Metzler almost
everywhere, and suppose $b \ge \max(0, \mathrm{diagL}(-\mathsf{T}))$. Then $\mathsf{T}$ is $(b,
c)$-enriched weakly contractive with respect to $\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$ if
and only if $\mathsf{T}$ is $c$-strictly $\boldsymbol{\eta}$-subhomogeneous. -/
theorem thm_monoKSPC {n : ℕ} [NeZero n] {η : Fin n → ℝ} (hη : IsPositiveVec η) {b c : ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hLip : ∃ K, LipschitzWith K T)
    (hMetz : ∀ᵐ x ∂MeasureTheory.volume, (jacobianMatrix T x).IsMetzler)
    (hb : max 0 (diagL (fun y ↦ -T y)) ≤ b) :
    IsWeightedInfEnrichedWeaklyContractive η b c T ↔ IsStrictlySubhomogeneous η c T := by
  have hb0 : 0 ≤ b := (le_max_left 0 _).trans hb
  have h_diag_b : ∀ᵐ x ∂MeasureTheory.volume, ∀ i : Fin n, -jacobianMatrix T x i i ≤ b := by
    filter_upwards [ae_neg_jacobianMatrix_diag_le_diagL_neg hLip] with x hx i
    exact (hx i).trans ((le_max_right 0 _).trans hb)
  constructor
  · intro hT
    have hTw := (isWeightedInfEnrichedWeaklyContractive_def η b c T).mp hT
    have hc : c ∈ Set.Icc 0 (b + 1) := hTw.2.1
    have h_ae := (thm_inf_coenex hη hb0 hc hLip).mp hT
    rw [isStrictlySubhomogeneous_iff_ae_jacobianMatrix_mulVec_le η hc.1 hLip]
    filter_upwards [hMetz, h_diag_b, h_ae] with x hxMetz hxDiag hxAbs
    exact (absMajorant_smul_one_add_mulVec_le_iff hxMetz hxDiag).mp hxAbs
  · intro hSub
    have hc0 : 0 ≤ c := hSub.1
    have h_ae := (isStrictlySubhomogeneous_iff_ae_jacobianMatrix_mulVec_le η hc0 hLip).mp hSub
    obtain ⟨x, hxMetz, hxDiag, hxMul⟩ := (hMetz.and (h_diag_b.and h_ae)).exists
    have h0 : (jacobianMatrix T x *ᵥ η) 0 ≤ (1 - c) * η 0 := hxMul 0
    have h_diag0_mul : jacobianMatrix T x 0 0 * η 0 ≤ (jacobianMatrix T x *ᵥ η) 0 := by
      simp only [mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
      have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin n),
          jacobianMatrix T x 0 j * η j := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hj0 : (0 : Fin n) ≠ j := (Finset.ne_of_mem_erase hj).symm
        exact mul_nonneg (hxMetz.offDiag hj0) (hη.nonneg j)
      linarith
    have h_diag0_le : jacobianMatrix T x 0 0 ≤ 1 - c :=
      le_of_mul_le_mul_right (h_diag0_mul.trans h0) (hη.pos 0)
    have hxDiag0 : -jacobianMatrix T x 0 0 ≤ b := hxDiag 0
    have hcb : c ≤ b + 1 := by linarith
    rw [thm_inf_coenex hη hb0 ⟨hc0, hcb⟩ hLip]
    filter_upwards [hMetz, h_diag_b, h_ae] with y hyMetz hyDiag hyMul
    exact (absMajorant_smul_one_add_mulVec_le_iff hyMetz hyDiag).mpr hyMul

/-- **Corollary 3**: for a monotone dynamical system
$\boldsymbol{x}(k + 1) = \mathsf{T}(\boldsymbol{x}(k))$ on $\mathbb{R}^n$ (`[NeZero n]`), with
$\boldsymbol{\eta} \in \mathbb{R}^n_+$ and $b \ge 0$, $\mathsf{T}$ is $(b, c)$-enriched weakly
contractive with respect to $\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$ if and only if
$\mathsf{T}$ is $c$-strictly $\boldsymbol{\eta}$-subhomogeneous. -/
theorem cor_monoKSPC {n : ℕ} [NeZero n] {η : Fin n → ℝ} (hη : IsPositiveVec η) {b c : ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hMono : IsMonotoneSystem T) (hb : 0 ≤ b) :
    IsWeightedInfEnrichedWeaklyContractive η b c T ↔ IsStrictlySubhomogeneous η c T := by
  constructor
  · intro hT
    have hTw := (isWeightedInfEnrichedWeaklyContractive_def η b c T).mp hT
    rw [isStrictlySubhomogeneous_iff]
    refine ⟨hTw.2.1.1, fun x θ hθ i ↦ ?_⟩
    have h_ineq := hTw.2.2 (x + θ • η) x
    have hsub : (x + θ • η) - x = θ • η := add_sub_cancel_left x (θ • η)
    have hnorm : Matrix.weightedInfNorm η ((x + θ • η) - x) = θ := by
      rw [hsub, Matrix.weightedInfNorm_smul, abs_of_pos hθ, weightedInfNorm_eta hη, mul_one]
    have h_row := Matrix.abs_le_weightedInfNorm_mul hη.pos
      (b • ((x + θ • η) - x) + (T (x + θ • η) - T x)) i
    have h_le : (b • ((x + θ • η) - x) + (T (x + θ • η) - T x)) i ≤
        (b - c + 1) * θ * η i := by
      have h1 := (le_abs_self _).trans h_row
      have h2 := mul_le_mul_of_nonneg_right h_ineq (hη.nonneg i)
      rw [hnorm] at h2
      linarith
    rw [hsub] at h_le
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h_le
    linarith
  · intro hSub
    have hc0 : 0 ≤ c := hSub.1
    have hc1 : c ≤ 1 := by
      have h0_le : (0 : Fin n → ℝ) ≤ 0 + (1 : ℝ) • η := fun j ↦ by
        simp only [Pi.zero_apply, Pi.add_apply, zero_add, Pi.smul_apply, smul_eq_mul, one_mul]
        exact hη.nonneg j
      have hmono0 : T 0 0 ≤ T (0 + (1 : ℝ) • η) 0 := hMono h0_le 0
      have hsub0 := ((isStrictlySubhomogeneous_iff).mp hSub).2 0 1 zero_lt_one 0
      have h_mul : 0 ≤ (1 - c) * η 0 := by linarith
      have h_nonneg : 0 ≤ 1 - c := nonneg_of_mul_nonneg_left h_mul (hη.pos 0)
      linarith
    have hc_mem : c ∈ Set.Icc 0 (b + 1) := ⟨hc0, by linarith⟩
    rw [isWeightedInfEnrichedWeaklyContractive_def]
    refine ⟨hb, hc_mem, fun x y ↦ ?_⟩
    set r : ℝ := Matrix.weightedInfNorm η (x - y)
    have hr_nonneg : 0 ≤ r := Matrix.weightedInfNorm_nonneg η (x - y)
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
    · have hnorm0 : Matrix.weightedInfNorm η (x - y) = 0 := hr0.symm
      have hv0 : x - y = 0 := (Matrix.weightedInfNorm_eq_zero_iff hη.ne_zero).mp hnorm0
      have hxy : x = y := sub_eq_zero.mp hv0
      subst hxy
      rw [sub_self, sub_self, smul_zero, zero_add, Matrix.weightedInfNorm_zero]
      exact mul_nonneg (by linarith) hr_nonneg
    · have hxy_le : ∀ j : Fin n, |x j - y j| ≤ r * η j :=
        Matrix.abs_le_weightedInfNorm_mul hη.pos (x - y)
      have hle_ub : x ≤ y + r • η := fun j ↦ by
        have hj := (abs_le.mp (hxy_le j)).2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      have hle_lb : y - r • η ≤ x := fun j ↦ by
        have hj := (abs_le.mp (hxy_le j)).1
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      have hmono_ub : T x ≤ T (y + r • η) := hMono hle_ub
      have hmono_lb : T (y - r • η) ≤ T x := hMono hle_lb
      have hsub_ub := ((isStrictlySubhomogeneous_iff).mp hSub).2 y r hr_pos
      have hsub_lb := ((isStrictlySubhomogeneous_iff).mp hSub).2 (y - r • η) r hr_pos
      have hy_cancel : (y - r • η) + r • η = y := sub_add_cancel y (r • η)
      rw [hy_cancel] at hsub_lb
      have hbc : 0 ≤ b - c + 1 := by linarith
      rw [weightedInfNorm_le_iff_mul hη (mul_nonneg hbc hr_nonneg)]
      intro i
      have hi_ub : T x i - T y i ≤ r * (1 - c) * η i := by
        linarith [hmono_ub i, hsub_ub i]
      have hi_lb : -(r * (1 - c) * η i) ≤ T x i - T y i := by
        linarith [hmono_lb i, hsub_lb i]
      have habs_T : |T x i - T y i| ≤ (1 - c) * r * η i :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have habs_xy : |x i - y i| ≤ r * η i := hxy_le i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc
        |b * (x i - y i) + (T x i - T y i)|
          ≤ |b * (x i - y i)| + |T x i - T y i| := abs_add_le _ _
        _ = b * |x i - y i| + |T x i - T y i| := by rw [abs_mul, abs_of_nonneg hb]
        _ ≤ b * (r * η i) + (1 - c) * r * η i := by gcongr
        _ = (b - c + 1) * r * η i := by ring

/-- Joint non-vacuity witness for **Corollary 3** (`cor_monoKSPC`) on $\mathbb{R}^2$ (`Fin 2`):
a genuinely coupled, order-preserving linear operator $\mathsf{T}(\boldsymbol{x}) = A\boldsymbol{x}$
with positive off-diagonal couplings, weight vector $\boldsymbol{\eta} = (1, 2)$, $b = 1 \ge 0$,
and margin $c = 1/4 > 0$ is both $c$-strictly $\boldsymbol{\eta}$-subhomogeneous and $(b,
c)$-enriched weakly contractive with respect to $\|\cdot\|_{\infty, [\boldsymbol{\eta}]^{-1}}$. -/
theorem cor_monoKSPC_nonvacuous_fin_two :
    let η : Fin 2 → ℝ := ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 4, 1 / 4], ![1 / 8, 1 / 2]]
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ A *ᵥ x
    let b : ℝ := 1
    let c : ℝ := 1 / 4
    A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ IsPositiveVec η ∧
      IsMonotoneSystem T ∧ 0 ≤ b ∧ 0 < c ∧
      IsStrictlySubhomogeneous η c T ∧ IsWeightedInfEnrichedWeaklyContractive η b c T := by
  intro η A T b c
  have hA01 : A 0 1 ≠ 0 := by simp [A]
  have hA10 : A 1 0 ≠ 0 := by simp [A]
  have hη : IsPositiveVec η := isPositiveVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [η]
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hLip : ∃ K, LipschitzWith K T := ⟨‖L‖₊, L.lipschitzWith⟩
  have hA_nonneg : A.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hMono : IsMonotoneSystem T := by
    rw [isMonotoneSystem_iff, isOrderPreserving_iff_ae_jacobianMatrix_nonneg hLip]
    refine Eventually.of_forall fun x ↦ ?_
    rw [jacobianMatrix_mulVec_const]
    exact hA_nonneg
  have hb : 0 ≤ b := by norm_num [b]
  have hc_pos : 0 < c := by norm_num [c]
  have hSub : IsStrictlySubhomogeneous η c T := by
    rw [isStrictlySubhomogeneous_iff_ae_jacobianMatrix_mulVec_le η hc_pos.le hLip]
    refine Eventually.of_forall fun x i ↦ ?_
    rw [jacobianMatrix_mulVec_const]
    fin_cases i <;>
      simp [A, η, c, mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hEWC : IsWeightedInfEnrichedWeaklyContractive η b c T :=
    (cor_monoKSPC hη hMono hb).mpr hSub
  exact ⟨hA01, hA10, hη, hMono, hb, hc_pos, hSub, hEWC⟩

end Papers.arxiv_2506_17990
