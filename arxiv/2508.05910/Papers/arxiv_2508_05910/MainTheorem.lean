module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne Aitken, Kimberly Ayers, and Hanson Smith,
"General Boyd--Lawton Theorems with Multivariable Limits", arXiv:2508.05910 (v1),
https://arxiv.org/abs/2508.05910v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2508_05910.BoydLawtonCollection

/-!
# Proof of the Multivariable Boyd--Lawton Theorem and Corollaries

This file formalizes Section 5 (Theorem 5.1 and Corollary 5.2) and the main limit theorems of
Section 1.1 (Theorem 1.2, Corollary 1.3, and Corollary 1.4) of Aitken, Ayers, and Smith (*General
Boyd--Lawton Theorems with Multivariable Limits*, `arXiv:2508.05910v1`). Following the paper's
proof strategy, we establish the main case $n \ge 2$ via composition with a high-Boyd-height
cocharacter $q_{\mathbf{r}} : \mathbb{T} \to \mathbb{T}^m$ and the triangle inequality, deduce the
$n = 1$ case via the projection-product reduction to $\mathbb{T}^2$, and derive the
variable-dimension, fixed-dimension, sequential, surjective / infinite-height, and real-valued
forms.

## Main declarations

* `projFirstTorus`, `prodLastCircle`: projection `(Fin 2 → Circle) →ₜ* (Fin 1 → Circle)` and
  expanded homomorphism `(Fin (m + 1) → Circle) →ₜ* (Fin 2 → Circle)` for the $n = 1$ reduction.
* `IsBoydLawtonCollection.exists_nat_bound_norm_integral_sub_lt_of_two_le`,
  `IsBoydLawtonCollection.integral_comp_eq_of_two_le_boydHeight`,
  `IsBoydLawtonCollection.exists_nat_bound_norm_integral_sub_lt`,
  `IsBoydLawtonCollection.exists_ereal_bound_norm_integral_sub_lt`,
  `IsBoydLawtonCollection.exists_real_bound_norm_integral_sub_lt`: quantitative multivariable
  Boyd--Lawton theorem.
* `IsBoydLawtonCollection.integral_comp_eq_of_boydHeight_eq_top`,
  `IsBoydLawtonCollection.integral_comp_eq_of_surjective`: exact Haar integral invariance under
  homomorphisms of infinite Boyd height / surjective homomorphisms.
* `IsBoydLawtonCollection.tendsto_integral_multiTorusBoydHeightFilter`,
  `IsBoydLawtonCollection.tendsto_integral_multiMatrixBoydHeightFilter`,
  `IsBoydLawtonCollection.tendsto_integral_torusBoydHeightFilter`,
  `IsBoydLawtonCollection.tendsto_integral_matrixBoydHeightFilter`,
  `IsBoydLawtonCollection.tendsto_integral_seq_of_tendsto_boydHeight_top`,
  `IsBoydLawtonCollection.tendsto_integral_matrix_seq_of_tendsto_boydHeight_top`:
  variable-dimension, fixed-dimension, and sequential multivariable Boyd--Lawton theorems, plus
  real-valued integrand transfers.

## Source correspondence

* Section 1.1 — Theorem 1.2 (`\label{main_theorem}`, lines 527--534), Corollary 1.3
  (lines 542--549), and Corollary 1.4 (lines 554--564):
  `IsBoydLawtonCollection.tendsto_integral_multiTorusBoydHeightFilter`,
  `IsBoydLawtonCollection.tendsto_integral_multiMatrixBoydHeightFilter`,
  `IsBoydLawtonCollection.tendsto_integral_torusBoydHeightFilter`,
  `IsBoydLawtonCollection.tendsto_integral_matrixBoydHeightFilter`,
  `IsBoydLawtonCollection.tendsto_integral_seq_of_tendsto_boydHeight_top`,
  `IsBoydLawtonCollection.tendsto_integral_matrix_seq_of_tendsto_boydHeight_top`.
* Section 5 — Theorem 5.1 (`\label{main_theorem_alt}`, lines 1440--1596) and Corollary 5.2
  (`\label{cor_mt}`, lines 1600--1610): `projFirstTorus`, `prodLastCircle`,
  `IsBoydLawtonCollection.exists_nat_bound_norm_integral_sub_lt_of_two_le`,
  `IsBoydLawtonCollection.comp_projFirstTorus_mem`,
  `IsBoydLawtonCollection.integral_comp_eq_of_two_le_boydHeight`,
  `IsBoydLawtonCollection.exists_nat_bound_norm_integral_sub_lt`,
  `IsBoydLawtonCollection.exists_ereal_bound_norm_integral_sub_lt`,
  `IsBoydLawtonCollection.exists_real_bound_norm_integral_sub_lt`,
  `IsBoydLawtonCollection.integral_comp_eq_of_boydHeight_eq_top`,
  `IsBoydLawtonCollection.integral_comp_eq_of_surjective`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2508_05910

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Projection and Product Torus Homomorphisms for the $n = 1$ Reduction -/

/-- The continuous projection `(Fin 2 → Circle) →ₜ* (Fin 1 → Circle)` onto the first coordinate. -/
def projFirstTorus : (Fin 2 → Circle) →ₜ* (Fin 1 → Circle) where
  toFun z _ := z 0
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply 0

/-- Defining formula for `projFirstTorus`. -/
theorem projFirstTorus_def (z : Fin 2 → Circle) : projFirstTorus z = fun _ ↦ z 0 := rfl

@[simp, grind =] theorem projFirstTorus_apply (z : Fin 2 → Circle) (i : Fin 1) :
    projFirstTorus z i = z 0 := rfl

/-- `projFirstTorus` is surjective. -/
theorem projFirstTorus_surjective : Function.Surjective projFirstTorus :=
  fun u ↦ ⟨fun _ ↦ u 0, funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl⟩

@[simp] theorem boydHeight_projFirstTorus : boydHeight projFirstTorus = ⊤ :=
  boydHeight_eq_top_of_surjective projFirstTorus_surjective

/-- Given `φ : (Fin m → Circle) →ₜ* (Fin 1 → Circle)`, `prodLastCircle φ` is the expanded
homomorphism `(Fin (m + 1) → Circle) →ₜ* (Fin 2 → Circle)` sending `(z, w)` to `(φ z, w)`. -/
def prodLastCircle {m : ℕ} (φ : (Fin m → Circle) →ₜ* (Fin 1 → Circle)) :
    (Fin (m + 1) → Circle) →ₜ* (Fin 2 → Circle) where
  toFun z := Fin.cons (φ (Fin.init z) 0) (fun _ ↦ z (Fin.last m))
  map_one' := funext fun i ↦ Fin.cases (by change φ 1 0 = 1; rw [map_one]; rfl) (fun _ ↦ rfl) i
  map_mul' z₁ z₂ := funext fun i ↦ Fin.cases
    (by change φ (Fin.init z₁ * Fin.init z₂) 0 = _; rw [map_mul]; rfl) (fun _ ↦ rfl) i
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.cases ?_ (fun _ ↦ ?_) i
    · change Continuous fun a : Fin (m + 1) → Circle ↦ φ (Fin.init a) 0
      exact (continuous_apply (0 : Fin 1)).comp
        (φ.continuous.comp (continuous_pi fun j : Fin m ↦ continuous_apply j.castSucc))
    · change Continuous fun a : Fin (m + 1) → Circle ↦ a (Fin.last m)
      exact continuous_apply (Fin.last m)

/-- Defining formula for `prodLastCircle`. -/
theorem prodLastCircle_def {m : ℕ} (φ : (Fin m → Circle) →ₜ* (Fin 1 → Circle))
    (z : Fin (m + 1) → Circle) :
    prodLastCircle φ z = Fin.cons (φ (Fin.init z) 0) (fun _ ↦ z (Fin.last m)) := rfl

@[simp] theorem projFirstTorus_comp_prodLastCircle_apply {m : ℕ}
    (φ : (Fin m → Circle) →ₜ* (Fin 1 → Circle)) (z : Fin (m + 1) → Circle) :
    projFirstTorus (prodLastCircle φ z) = φ (Fin.init z) :=
  funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl

/-- If `φ : (Fin m → Circle) →ₜ* (Fin 1 → Circle)` is surjective, then `prodLastCircle φ` is
surjective. -/
theorem prodLastCircle_surjective {m : ℕ} {φ : (Fin m → Circle) →ₜ* (Fin 1 → Circle)}
    (hφ : Function.Surjective φ) : Function.Surjective (prodLastCircle φ) := by
  intro w
  obtain ⟨x, hx⟩ := hφ (fun _ ↦ w 0)
  refine ⟨Fin.snoc x (w 1), funext fun i ↦ ?_⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa [prodLastCircle_def] using congrFun hx 0
  · rw [Subsingleton.elim j 0]
    simp [prodLastCircle_def]

/-! ### Proof of the Multivariable Boyd--Lawton Theorem and Corollaries -/

namespace IsBoydLawtonCollection

variable {C : ∀ n : ℕ, Set ((Fin n → Circle) → ℂ)}

/-- Main case `2 ≤ n` of the quantitative multivariable Boyd--Lawton theorem. -/
theorem exists_nat_bound_norm_integral_sub_lt_of_two_le (hC : IsBoydLawtonCollection C)
    {n : ℕ} (hn : 2 ≤ n) {g : (Fin n → Circle) → ℂ} (hg : g ∈ C n) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ φ : (Fin m → Circle) →ₜ* (Fin n → Circle),
      (M : ℕ∞) ≤ boydHeight φ →
        ‖(∫ w, g w ∂TauCeti.haarProb (Fin n → Circle)) -
          (∫ z, g (φ z) ∂TauCeti.haarProb (Fin m → Circle))‖ < ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨M₁, hM₁⟩ :=
    (MvPolynomial.tendsto_boydHeightFilter_iff.mp
      (hC.tendsto_integral_comp_torusCochar (by omega) hg)) (ε / 2) hε2
  obtain ⟨M₂, hM₂⟩ := hC.eventually_comp_torusHom_mem (by omega) hg
  let M : ℕ := max M₁ M₂
  refine ⟨M, fun m hm φ hφ ↦ ?_⟩
  obtain ⟨A, rfl, -⟩ := existsUnique_torusHom φ
  have hA_mem : g ∘ torusHom A ∈ C m :=
    hM₂ hm (torusHom A) ((Nat.cast_le.mpr (le_max_right M₁ M₂)).trans hφ)
  obtain ⟨M₀', hM₀'⟩ :=
    (MvPolynomial.tendsto_boydHeightFilter_iff.mp
      (hC.tendsto_integral_comp_torusCochar hm hA_mem)) (ε / 2) hε2
  let M' : ℕ := max M₀' (n * intSupNorm A * M)
  obtain ⟨r, hr⟩ := exists_torusCochar_le_boydHeight m M'
  let t : Fin n → ℤ := Matrix.mulVec A r
  have ht_boyd : (M : ℕ∞) ≤ MvPolynomial.boydHeight t := by
    have hcomp := le_boydHeight_torusHom_comp_torusCochar_of_nat A r (b := M)
      ((Nat.cast_le.mpr (le_max_right M₀' _)).trans hr) hφ
    rwa [torusHom_comp_torusCochar, boydHeight_torusCochar] at hcomp
  have hdist₁ : dist (∫ z : Circle, g (torusCochar t z) ∂TauCeti.haarProb Circle)
      (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle)) < ε / 2 :=
    hM₁ t ((Nat.cast_le.mpr (le_max_left M₁ M₂)).trans ht_boyd)
  have hr_boyd : (M₀' : ℕ∞) ≤ MvPolynomial.boydHeight r := by
    rw [boydHeight_torusCochar] at hr
    exact (Nat.cast_le.mpr (le_max_left M₀' _)).trans hr
  have hdist₂ : dist
      (∫ z : Circle, g (torusHom A (torusCochar r z)) ∂TauCeti.haarProb Circle)
      (∫ u, g (torusHom A u) ∂TauCeti.haarProb (Fin m → Circle)) < ε / 2 :=
    hM₀' r hr_boyd
  have heq_t : (∫ z : Circle, g (torusHom A (torusCochar r z)) ∂TauCeti.haarProb Circle) =
      ∫ z : Circle, g (torusCochar t z) ∂TauCeti.haarProb Circle := by
    have hcomp := DFunLike.congr_fun (torusHom_comp_torusCochar A r)
    exact MeasureTheory.integral_congr_ae (.of_forall fun z ↦ congrArg g (hcomp z))
  rw [← dist_eq_norm]
  calc
    dist (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle))
        (∫ u, g (torusHom A u) ∂TauCeti.haarProb (Fin m → Circle))
      ≤ dist (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle))
          (∫ z : Circle, g (torusCochar t z) ∂TauCeti.haarProb Circle) +
        dist (∫ z : Circle, g (torusCochar t z) ∂TauCeti.haarProb Circle)
          (∫ u, g (torusHom A u) ∂TauCeti.haarProb (Fin m → Circle)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      rw [dist_comm]
      exact add_lt_add hdist₁ (heq_t ▸ hdist₂)
    _ = ε := add_halves ε

/-- Pulling `g ∈ C 1` back along the first-coordinate projection `projFirstTorus` yields an
element of `C 2`. -/
theorem comp_projFirstTorus_mem (hC : IsBoydLawtonCollection C)
    {g : (Fin 1 → Circle) → ℂ} (hg : g ∈ C 1) :
    g ∘ projFirstTorus ∈ C 2 := by
  obtain ⟨B, hB⟩ := hC.eventually_comp_torusHom_mem le_rfl hg
  exact hB (by omega) projFirstTorus (by simp)

/-- For `g ∈ C 1` and any `φ : (Fin m → Circle) →ₜ* (Fin 1 → Circle)` with `2 ≤ boydHeight φ`,
the normalized Haar integrals of `g` and `g ∘ φ` are equal, proved via the paper's `n = 2`
projection-product reduction. -/
theorem integral_comp_eq_of_two_le_boydHeight (hC : IsBoydLawtonCollection C) {m : ℕ}
    {g : (Fin 1 → Circle) → ℂ} (hg : g ∈ C 1)
    {φ : (Fin m → Circle) →ₜ* (Fin 1 → Circle)} (hφ : 2 ≤ boydHeight φ) :
    ∫ w, g w ∂TauCeti.haarProb (Fin 1 → Circle) =
      ∫ z, g (φ z) ∂TauCeti.haarProb (Fin m → Circle) := by
  let g₂ : (Fin 2 → Circle) → ℂ := g ∘ projFirstTorus
  have hg₂ : g₂ ∈ C 2 := hC.comp_projFirstTorus_mem hg
  have hφ_surj : Function.Surjective φ := surjective_of_two_le_boydHeight hφ
  have hprod_surj : Function.Surjective (prodLastCircle φ) := prodLastCircle_surjective hφ_surj
  have hprod_top : boydHeight (prodLastCircle φ) = ⊤ := boydHeight_eq_top_of_surjective hprod_surj
  have hg₂_eq : ∫ w, g₂ w ∂TauCeti.haarProb (Fin 2 → Circle) =
      ∫ z, g₂ (prodLastCircle φ z) ∂TauCeti.haarProb (Fin (m + 1) → Circle) := by
    apply eq_of_sub_eq_zero
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨M, hM⟩ := hC.exists_nat_bound_norm_integral_sub_lt_of_two_le le_rfl hg₂ hε
    exact hM (Nat.succ_pos m) (prodLastCircle φ) (by rw [hprod_top]; exact le_top)
  have hint₁ : Integrable g (TauCeti.haarProb (Fin 1 → Circle)) := hC.integrable le_rfl hg
  have hlhs : ∫ w, g₂ w ∂TauCeti.haarProb (Fin 2 → Circle) =
      ∫ u, g u ∂TauCeti.haarProb (Fin 1 → Circle) :=
    integral_comp_haarProb_of_surjective projFirstTorus projFirstTorus_surjective hint₁
  let initHom : (Fin (m + 1) → Circle) →ₜ* (Fin m → Circle) :=
    { toFun := Fin.init, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      continuous_toFun := continuous_pi fun j ↦ continuous_apply j.castSucc }
  have hinit_surj : Function.Surjective initHom := fun x ↦
    ⟨fun k ↦ if hk : (k : ℕ) < m then x ⟨k, hk⟩ else 1,
      funext fun j ↦ by change (if hk : (j : ℕ) < m then x ⟨j, hk⟩ else 1) = x j; simp [j.isLt]⟩
  have hint_φ : Integrable (g ∘ φ) (TauCeti.haarProb (Fin m → Circle)) :=
    integrable_comp_haarProb_of_surjective φ hφ_surj hint₁
  have hrhs : ∫ z, g₂ (prodLastCircle φ z) ∂TauCeti.haarProb (Fin (m + 1) → Circle) =
      ∫ x, g (φ x) ∂TauCeti.haarProb (Fin m → Circle) := by
    have hfun : (fun z ↦ g₂ (prodLastCircle φ z)) = fun z ↦ (g ∘ φ) (initHom z) :=
      funext fun z ↦ by
        simp only [g₂, Function.comp_apply, projFirstTorus_comp_prodLastCircle_apply]
        rfl
    rw [hfun]
    exact integral_comp_haarProb_of_surjective initHom hinit_surj hint_φ
  exact hlhs.symm.trans (hg₂_eq.trans hrhs)

/-- Quantitative multivariable Boyd--Lawton theorem (`ℕ` threshold): for any `1 ≤ n`, `g ∈ C n`,
and `ε > 0`, there exists `M : ℕ` such that for all `1 ≤ m` and
`φ : (Fin m → Circle) →ₜ* (Fin n → Circle)` with `(M : ℕ∞) ≤ boydHeight φ`, the normalized Haar
integrals of `g` and `g ∘ φ` differ by less than `ε`. -/
theorem exists_nat_bound_norm_integral_sub_lt (hC : IsBoydLawtonCollection C)
    {n : ℕ} (hn : 1 ≤ n) {g : (Fin n → Circle) → ℂ} (hg : g ∈ C n) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ φ : (Fin m → Circle) →ₜ* (Fin n → Circle),
      (M : ℕ∞) ≤ boydHeight φ →
        ‖(∫ w, g w ∂TauCeti.haarProb (Fin n → Circle)) -
          (∫ z, g (φ z) ∂TauCeti.haarProb (Fin m → Circle))‖ < ε := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨2, fun m _ φ hφ ↦ ?_⟩
    rw [hC.integral_comp_eq_of_two_le_boydHeight hg hφ, sub_self, norm_zero]
    exact hε
  · exact hC.exists_nat_bound_norm_integral_sub_lt_of_two_le hn2 hg hε

/-- Quantitative multivariable Boyd--Lawton theorem (`EReal` real threshold): for any `1 ≤ n`,
`g ∈ C n`, and `ε > 0`, there exists `M : ℝ` such that for all `1 ≤ m` and
`φ : (Fin m → Circle) →ₜ* (Fin n → Circle)` with `(M : EReal) ≤ ((boydHeight φ : ℝ≥0∞) : EReal)`,
`‖∫ g - ∫ g ∘ φ‖ < ε`. -/
theorem exists_ereal_bound_norm_integral_sub_lt (hC : IsBoydLawtonCollection C)
    {n : ℕ} (hn : 1 ≤ n) {g : (Fin n → Circle) → ℂ} (hg : g ∈ C n) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ φ : (Fin m → Circle) →ₜ* (Fin n → Circle),
      (M : EReal) ≤ ((boydHeight φ : ℝ≥0∞) : EReal) →
        ‖(∫ w, g w ∂TauCeti.haarProb (Fin n → Circle)) -
          (∫ z, g (φ z) ∂TauCeti.haarProb (Fin m → Circle))‖ < ε := by
  obtain ⟨M, hM⟩ := hC.exists_nat_bound_norm_integral_sub_lt hn hg hε
  refine ⟨(M : ℝ), fun m hm φ hφ ↦ hM hm φ ?_⟩
  rwa [coe_real_le_coe_enat_iff, Nat.ceil_natCast] at hφ

/-- Quantitative multivariable Boyd--Lawton theorem (`ℝ≥0∞` real threshold): for any `1 ≤ n`,
`g ∈ C n`, and `ε > 0`, there exists `M : ℝ` such that for all `1 ≤ m` and
`φ : (Fin m → Circle) →ₜ* (Fin n → Circle)` with `ENNReal.ofReal M ≤ (boydHeight φ : ℝ≥0∞)`,
`‖∫ g - ∫ g ∘ φ‖ < ε`. -/
theorem exists_real_bound_norm_integral_sub_lt (hC : IsBoydLawtonCollection C)
    {n : ℕ} (hn : 1 ≤ n) {g : (Fin n → Circle) → ℂ} (hg : g ∈ C n) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ φ : (Fin m → Circle) →ₜ* (Fin n → Circle),
      ENNReal.ofReal M ≤ (boydHeight φ : ℝ≥0∞) →
        ‖(∫ w, g w ∂TauCeti.haarProb (Fin n → Circle)) -
          (∫ z, g (φ z) ∂TauCeti.haarProb (Fin m → Circle))‖ < ε := by
  obtain ⟨M, hM⟩ := hC.exists_nat_bound_norm_integral_sub_lt hn hg hε
  refine ⟨(M : ℝ), fun m hm φ hφ ↦ hM hm φ ?_⟩
  rwa [ofReal_le_enat_iff, Nat.ceil_natCast] at hφ

/-- If `g ∈ C n` (`1 ≤ n`) and `φ : (Fin m → Circle) →ₜ* (Fin n → Circle)` has infinite Boyd
height, then `∫ w, g w ∂haarProb (Fin n → Circle) = ∫ z, g (φ z) ∂haarProb (Fin m → Circle)`. -/
theorem integral_comp_eq_of_boydHeight_eq_top (hC : IsBoydLawtonCollection C)
    {n m : ℕ} (hn : 1 ≤ n) {g : (Fin n → Circle) → ℂ} (hg : g ∈ C n)
    {φ : (Fin m → Circle) →ₜ* (Fin n → Circle)} (hφ : boydHeight φ = ⊤) :
    ∫ w, g w ∂TauCeti.haarProb (Fin n → Circle) =
      ∫ z, g (φ z) ∂TauCeti.haarProb (Fin m → Circle) := by
  have hm : 1 ≤ m := hn.trans (le_of_boydHeight_eq_top hφ)
  apply eq_of_sub_eq_zero
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [zero_add]
  obtain ⟨M, hM⟩ := hC.exists_nat_bound_norm_integral_sub_lt hn hg hε
  exact hM hm φ (by rw [hφ]; exact le_top)

/-- Surjective-homomorphism form of `integral_comp_eq_of_boydHeight_eq_top`. -/
theorem integral_comp_eq_of_surjective (hC : IsBoydLawtonCollection C)
    {n m : ℕ} (hn : 1 ≤ n) {g : (Fin n → Circle) → ℂ} (hg : g ∈ C n)
    {φ : (Fin m → Circle) →ₜ* (Fin n → Circle)} (hφ : Function.Surjective φ) :
    ∫ w, g w ∂TauCeti.haarProb (Fin n → Circle) =
      ∫ z, g (φ z) ∂TauCeti.haarProb (Fin m → Circle) :=
  hC.integral_comp_eq_of_boydHeight_eq_top hn hg (boydHeight_eq_top_of_surjective hφ)

/-- Multivariable Boyd--Lawton theorem along `multiTorusBoydHeightFilter n` (allowing the source
dimension `m ≥ 1` to vary in the limit). -/
theorem tendsto_integral_multiTorusBoydHeightFilter (hC : IsBoydLawtonCollection C)
    {n : ℕ} (hn : 1 ≤ n) {g : (Fin n → Circle) → ℂ} (hg : g ∈ C n) :
    Filter.Tendsto
      (fun p : Σ m : ℕ, (Fin m → Circle) →ₜ* (Fin n → Circle) ↦
        ∫ z, g (p.2 z) ∂TauCeti.haarProb (Fin p.1 → Circle))
      (multiTorusBoydHeightFilter n)
      (𝓝 (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle))) := by
  rw [tendsto_multiTorusBoydHeightFilter_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := hC.exists_nat_bound_norm_integral_sub_lt hn hg hε
  refine ⟨M, fun m hm φ hφ ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact hM hm φ hφ

/-- Matrix form of the multivariable Boyd--Lawton theorem along `multiMatrixBoydHeightFilter n`. -/
theorem tendsto_integral_multiMatrixBoydHeightFilter (hC : IsBoydLawtonCollection C)
    {n : ℕ} (hn : 1 ≤ n) {g : (Fin n → Circle) → ℂ} (hg : g ∈ C n) :
    Filter.Tendsto
      (fun p : Σ m : ℕ, Matrix (Fin n) (Fin m) ℤ ↦
        ∫ z, g (torusHom p.2 z) ∂TauCeti.haarProb (Fin p.1 → Circle))
      (multiMatrixBoydHeightFilter n)
      (𝓝 (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle))) :=
  (hC.tendsto_integral_multiTorusBoydHeightFilter hn hg).comp
    (tendsto_torusHom_multiMatrixBoydHeightFilter n)

/-- Fixed-dimension multivariable Boyd--Lawton corollary along `torusBoydHeightFilter m n` for
`1 ≤ n` and `1 ≤ m`. -/
theorem tendsto_integral_torusBoydHeightFilter (hC : IsBoydLawtonCollection C)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {g : (Fin n → Circle) → ℂ} (hg : g ∈ C n) :
    Filter.Tendsto
      (fun φ : (Fin m → Circle) →ₜ* (Fin n → Circle) ↦
        ∫ z, g (φ z) ∂TauCeti.haarProb (Fin m → Circle))
      (torusBoydHeightFilter m n)
      (𝓝 (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle))) :=
  (hC.tendsto_integral_multiTorusBoydHeightFilter hn hg).comp
    (tendsto_sigmaMk_multiTorusBoydHeightFilter hm)

/-- Fixed-dimension matrix multivariable Boyd--Lawton corollary along `matrixBoydHeightFilter n m`
for `1 ≤ n` and `1 ≤ m`. -/
theorem tendsto_integral_matrixBoydHeightFilter (hC : IsBoydLawtonCollection C)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {g : (Fin n → Circle) → ℂ} (hg : g ∈ C n) :
    Filter.Tendsto
      (fun A : Matrix (Fin n) (Fin m) ℤ ↦
        ∫ z, g (torusHom A z) ∂TauCeti.haarProb (Fin m → Circle))
      (matrixBoydHeightFilter n m)
      (𝓝 (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle))) :=
  (hC.tendsto_integral_torusBoydHeightFilter hn hm hg).comp
    (tendsto_torusHom_matrixBoydHeightFilter n m)

/-- Sequential multivariable Boyd--Lawton corollary for any sequence of homomorphisms
`φ i : (Fin (m i) → Circle) →ₜ* (Fin n → Circle)` with `1 ≤ m i` and `boydHeight (φ i) → ⊤`. -/
theorem tendsto_integral_seq_of_tendsto_boydHeight_top (hC : IsBoydLawtonCollection C)
    {n : ℕ} (hn : 1 ≤ n) {g : (Fin n → Circle) → ℂ} (hg : g ∈ C n) {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i)
    {φ : ∀ i, (Fin (m i) → Circle) →ₜ* (Fin n → Circle)}
    (hφ : Filter.Tendsto (fun i ↦ boydHeight (φ i)) Filter.atTop (𝓝 ⊤)) :
    Filter.Tendsto (fun i ↦ ∫ z, g (φ i z) ∂TauCeti.haarProb (Fin (m i) → Circle)) Filter.atTop
      (𝓝 (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle))) :=
  (hC.tendsto_integral_multiTorusBoydHeightFilter hn hg).comp
    (tendsto_multiTorusBoydHeightFilter_of_tendsto_boydHeight_top hm hφ)

/-- Sequential matrix multivariable Boyd--Lawton corollary for any sequence of integer matrices
`A i : Matrix (Fin n) (Fin (m i)) ℤ` with `1 ≤ m i` and `matrixBoydHeight (A i) → ⊤`. -/
theorem tendsto_integral_matrix_seq_of_tendsto_boydHeight_top (hC : IsBoydLawtonCollection C)
    {n : ℕ} (hn : 1 ≤ n) {g : (Fin n → Circle) → ℂ} (hg : g ∈ C n) {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i)
    {A : ∀ i, Matrix (Fin n) (Fin (m i)) ℤ}
    (hA : Filter.Tendsto (fun i ↦ matrixBoydHeight (A i)) Filter.atTop (𝓝 ⊤)) :
    Filter.Tendsto (fun i ↦ ∫ z, g (torusHom (A i) z) ∂TauCeti.haarProb (Fin (m i) → Circle))
      Filter.atTop (𝓝 (∫ w, g w ∂TauCeti.haarProb (Fin n → Circle))) :=
  hC.tendsto_integral_seq_of_tendsto_boydHeight_top hn hg hm (φ := fun i ↦ torusHom (A i))
    (by simpa only [boydHeight_torusHom] using hA)

/-! ### Real-Valued Integrand Transfers -/

/-- Variable-dimension multivariable Boyd--Lawton limit for a real-valued function `f` whose
complexification belongs to `C n`. -/
theorem tendsto_integral_multiTorusBoydHeightFilter_of_ofReal_mem
    (hC : IsBoydLawtonCollection C) {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → Circle) → ℝ} (hf : (fun w ↦ (f w : ℂ)) ∈ C n) :
    Filter.Tendsto (fun p : Σ m : ℕ, (Fin m → Circle) →ₜ* (Fin n → Circle) ↦
        ∫ z, f (p.2 z) ∂TauCeti.haarProb (Fin p.1 → Circle))
      (multiTorusBoydHeightFilter n)
      (𝓝 (∫ w, f w ∂TauCeti.haarProb (Fin n → Circle))) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (hC.tendsto_integral_multiTorusBoydHeightFilter hn hf)
  simpa only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] using h

/-- Variable-dimension matrix multivariable Boyd--Lawton limit for a real-valued function `f` whose
complexification belongs to `C n`. -/
theorem tendsto_integral_multiMatrixBoydHeightFilter_of_ofReal_mem
    (hC : IsBoydLawtonCollection C) {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → Circle) → ℝ} (hf : (fun w ↦ (f w : ℂ)) ∈ C n) :
    Filter.Tendsto (fun p : Σ m : ℕ, Matrix (Fin n) (Fin m) ℤ ↦
        ∫ z, f (torusHom p.2 z) ∂TauCeti.haarProb (Fin p.1 → Circle))
      (multiMatrixBoydHeightFilter n) (𝓝 (∫ w, f w ∂TauCeti.haarProb (Fin n → Circle))) :=
  (hC.tendsto_integral_multiTorusBoydHeightFilter_of_ofReal_mem hn hf).comp
    (tendsto_torusHom_multiMatrixBoydHeightFilter n)

/-- Fixed-dimension torus-homomorphism multivariable Boyd--Lawton limit for a real-valued function
`f` whose complexification belongs to `C n`. -/
theorem tendsto_integral_torusBoydHeightFilter_of_ofReal_mem
    (hC : IsBoydLawtonCollection C) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {f : (Fin n → Circle) → ℝ} (hf : (fun w ↦ (f w : ℂ)) ∈ C n) :
    Filter.Tendsto (fun φ : (Fin m → Circle) →ₜ* (Fin n → Circle) ↦
        ∫ z, f (φ z) ∂TauCeti.haarProb (Fin m → Circle))
      (torusBoydHeightFilter m n) (𝓝 (∫ w, f w ∂TauCeti.haarProb (Fin n → Circle))) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (hC.tendsto_integral_torusBoydHeightFilter hn hm hf)
  simpa only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] using h

/-- Fixed-dimension matrix multivariable Boyd--Lawton limit for a real-valued function `f` whose
complexification belongs to `C n`. -/
theorem tendsto_integral_matrixBoydHeightFilter_of_ofReal_mem
    (hC : IsBoydLawtonCollection C) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {f : (Fin n → Circle) → ℝ} (hf : (fun w ↦ (f w : ℂ)) ∈ C n) :
    Filter.Tendsto (fun A : Matrix (Fin n) (Fin m) ℤ ↦
        ∫ z, f (torusHom A z) ∂TauCeti.haarProb (Fin m → Circle))
      (matrixBoydHeightFilter n m) (𝓝 (∫ w, f w ∂TauCeti.haarProb (Fin n → Circle))) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (hC.tendsto_integral_matrixBoydHeightFilter hn hm hf)
  simpa only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] using h

/-- Sequential torus-homomorphism multivariable Boyd--Lawton limit for a real-valued function `f`
whose complexification belongs to `C n`. -/
theorem tendsto_integral_seq_of_tendsto_boydHeight_top_of_ofReal_mem
    (hC : IsBoydLawtonCollection C) {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → Circle) → ℝ} (hf : (fun w ↦ (f w : ℂ)) ∈ C n) {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i)
    {φ : ∀ i, (Fin (m i) → Circle) →ₜ* (Fin n → Circle)}
    (hφ : Filter.Tendsto (fun i ↦ boydHeight (φ i)) Filter.atTop (𝓝 ⊤)) :
    Filter.Tendsto (fun i ↦ ∫ z, f (φ i z) ∂TauCeti.haarProb (Fin (m i) → Circle)) Filter.atTop
      (𝓝 (∫ w, f w ∂TauCeti.haarProb (Fin n → Circle))) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (hC.tendsto_integral_seq_of_tendsto_boydHeight_top hn hf hm hφ)
  simpa only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] using h

/-- Sequential matrix multivariable Boyd--Lawton limit for a real-valued function `f` whose
complexification belongs to `C n`. -/
theorem tendsto_integral_matrix_seq_of_tendsto_boydHeight_top_of_ofReal_mem
    (hC : IsBoydLawtonCollection C) {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → Circle) → ℝ} (hf : (fun w ↦ (f w : ℂ)) ∈ C n) {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i)
    {A : ∀ i, Matrix (Fin n) (Fin (m i)) ℤ}
    (hA : Filter.Tendsto (fun i ↦ matrixBoydHeight (A i)) Filter.atTop (𝓝 ⊤)) :
    Filter.Tendsto (fun i ↦ ∫ z, f (torusHom (A i) z) ∂TauCeti.haarProb (Fin (m i) → Circle))
      Filter.atTop (𝓝 (∫ w, f w ∂TauCeti.haarProb (Fin n → Circle))) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (hC.tendsto_integral_matrix_seq_of_tendsto_boydHeight_top hn hf hm hA)
  simpa only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] using h

end IsBoydLawtonCollection

end Papers.arxiv_2508_05910
