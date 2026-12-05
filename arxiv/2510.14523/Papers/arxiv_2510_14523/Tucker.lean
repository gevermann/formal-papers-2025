module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliezer da Silva, Arto Klami, Diego
   Mesquita, Iñigo Urteaga, "On the Identifiability of Tensor Ranks via Prior Predictive
   Matching", arXiv:2510.14523 (v2), https://arxiv.org/abs/2510.14523. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14523.Defs
public import PaperLib.LinearAlgebra.TensorProduct.Rank

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# True Tucker Moments and Observable Rank Identifiability for `M ≥ 3`

Formalizes Section 3 (`sec:tucker_analysis`) and Appendix A.2 (`app:tucker`) of *On the
Identifiability of Tensor Ranks via Prior Predictive Matching* (`arXiv:2510.14523v2`) under
standard Lean axioms:
* Canonical Tucker model (`tuckerDomain`, `tuckerIdxMap`, `tuckerFactors`, `tuckerRate`,
  `IsTuckerPrior`) linked to `Matrix.TuckerDecomp` (`tuckerRate_eq_tuckerDecomp_eval`) and
  `rateOfFactors` (`tuckerRate_eq_rateOfFactors`).
* True moments (`tucker_rateMean`, `tucker_obsMean_sq`, `tucker_rateCov_true`) and observable
  pure interaction formulas (`tucker_obsCov_empty`, `tucker_obsPureTerm_nonempty`,
  `tucker_obsPureTerm_singleton`, `tucker_obsPureTerm_pair`) for proper sharing `S ⊂ univ`.
* Positive observable second-moment rank identifiability for `M ≥ 3` via rank-1 triangulation
  (`tuckerG0`, `tuckerPhi`, `tuckerDelta`, `tuckerZ`, `tucker_identifiable_of_M_ge_3`,
  `tucker_second_moments_uniquely_determine_ranks`, `tucker_ranks_unique_of_obsCov_eq`).

See `Papers/arxiv_2510_14523/TuckerRefutations.lean` and `README.md#formalization-notes` for
the disproofs of `lemma:tucker_moments`, `lem:tucker_identity`, `thm:tucker-appendix`, and
`thm:tucker:complete`, together with a `StandardBorelSpace` standing-hypothesis witness.
-/

public section

namespace Papers.arxiv_2510_14523

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

/-! ### 1. Canonical Tucker model and link to `Matrix.TuckerDecomp` -/

section TuckerModel

/-- Latent index type for order-`M` Tucker (`none` = core, `some q` = mode-`q` factor). -/
abbrev tuckerDomain {M : ℕ} (N r : Fin M → ℕ) (x : Option (Fin M)) : Type :=
  Option.elim x ((q : Fin M) → Fin (r q)) (fun q ↦ Fin (N q) × Fin (r q))

/-- Factor-index projection for the Tucker model viewed as an instance of `rateOfFactors`. -/
def tuckerIdxMap {M : ℕ} (N r : Fin M → ℕ) :
    (x : Option (Fin M)) → TensorIndex N → ((q : Fin M) → Fin (r q)) → tuckerDomain N r x
  | none, _, k => k
  | some p, i, k => (i p, k p)
@[simp] theorem tuckerIdxMap_none {M : ℕ} (N r : Fin M → ℕ) (i : TensorIndex N)
    (k : (q : Fin M) → Fin (r q)) : tuckerIdxMap N r none i k = k := by rfl
@[simp] theorem tuckerIdxMap_some {M : ℕ} (N r : Fin M → ℕ) (p : Fin M) (i : TensorIndex N)
    (k : (q : Fin M) → Fin (r q)) : tuckerIdxMap N r (some p) i k = (i p, k p) := by rfl

/-- Bundled Tucker parameter family over `Option (Fin M)` (`none ↦ G`, `some p ↦ θ p`). -/
def tuckerFactors {Ω : Type*} {M : ℕ} {N r : Fin M → ℕ}
    (G : ((q : Fin M) → Fin (r q)) → Ω → ℝ)
    (θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ) :
    (x : Option (Fin M)) → tuckerDomain N r x → Ω → ℝ
  | none, k, ω => G k ω
  | some p, ab, ω => θ p ab ω
@[simp] theorem tuckerFactors_none {Ω : Type*} {M : ℕ} {N r : Fin M → ℕ}
    (G : ((q : Fin M) → Fin (r q)) → Ω → ℝ) (θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ)
    (k : (q : Fin M) → Fin (r q)) (ω : Ω) : tuckerFactors G θ none k ω = G k ω := by rfl
@[simp] theorem tuckerFactors_some {Ω : Type*} {M : ℕ} {N r : Fin M → ℕ}
    (G : ((q : Fin M) → Fin (r q)) → Ω → ℝ) (θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ)
    (p : Fin M) (ab : Fin (N p) × Fin (r p)) (ω : Ω) :
    tuckerFactors G θ (some p) ab ω = θ p ab ω := by rfl

/-- The order-`M` Tucker rate tensor: `η_i = ∑ k, G k * ∏ p, θ p (i p, k p)`. -/
def tuckerRate {Ω : Type*} {M : ℕ} {N r : Fin M → ℕ} (G : ((q : Fin M) → Fin (r q)) → Ω → ℝ)
    (θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ) (i : TensorIndex N) (ω : Ω) : ℝ :=
  ∑ k : (q : Fin M) → Fin (r q), G k ω * ∏ p : Fin M, θ p (i p, k p) ω
theorem tuckerRate_def {Ω : Type*} {M : ℕ} {N r : Fin M → ℕ}
    (G : ((q : Fin M) → Fin (r q)) → Ω → ℝ) (θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ)
    (i : TensorIndex N) (ω : Ω) : tuckerRate G θ i ω =
      ∑ k : (q : Fin M) → Fin (r q), G k ω * ∏ p : Fin M, θ p (i p, k p) ω := by rfl

/-- Samplewise identification of `tuckerRate` with `Matrix.TuckerDecomp.eval`. -/
theorem tuckerRate_eq_tuckerDecomp_eval {Ω : Type*} {M : ℕ} {N r : Fin M → ℕ}
    (G : ((q : Fin M) → Fin (r q)) → Ω → ℝ) (θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ)
    (i : TensorIndex N) (ω : Ω) : (Matrix.TuckerDecomp.mk (fun k ↦ G k ω)
      (fun p ↦ Matrix.of fun a b ↦ θ p (a, b) ω)).eval i = tuckerRate G θ i ω := by
  rw [Matrix.TuckerDecomp.eval_apply, tuckerRate_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]; rfl

/-- Identification of `tuckerRate` with the generic `rateOfFactors` contraction. -/
theorem tuckerRate_eq_rateOfFactors {Ω : Type*} {M : ℕ} {N r : Fin M → ℕ}
    (G : ((q : Fin M) → Fin (r q)) → Ω → ℝ) (θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ)
    (i : TensorIndex N) (ω : Ω) :
    tuckerRate G θ i ω = rateOfFactors (tuckerFactors G θ) (tuckerIdxMap N r) i ω := by
  rw [tuckerRate_def, rateOfFactors_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.prod_option]; simp

/-- Tucker i.i.d. factor-prior assumption combining core `(μG, σGSq)` and factors `(μ p, σSq p)`. -/
abbrev IsTuckerPrior {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {M : ℕ} (N r : Fin M → ℕ) (G : ((q : Fin M) → Fin (r q)) → Ω → ℝ)
    (θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ) (μG σGSq : ℝ) (μ σSq : Fin M → ℝ) :
    Prop :=
  IsFactorPrior P (tuckerDomain N r) (tuckerFactors G θ)
    (Option.elim · μG μ) (Option.elim · σGSq σSq)

/-- Measurability of `tuckerRate G θ i` under `IsTuckerPrior`. -/
theorem measurable_tuckerRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} {N r : Fin M → ℕ}
    {G : ((q : Fin M) → Fin (r q)) → Ω → ℝ} {θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ}
    {μG σGSq : ℝ} {μ σSq : Fin M → ℝ} (h : IsTuckerPrior P N r G θ μG σGSq μ σSq)
    (i : TensorIndex N) : Measurable (tuckerRate G θ i) := by
  rw [show tuckerRate G θ i = rateOfFactors (tuckerFactors G θ) (tuckerIdxMap N r) i from
    funext fun ω ↦ tuckerRate_eq_rateOfFactors G θ i ω]
  exact measurable_rateOfFactors h (tuckerIdxMap N r) i

/-- Square-integrability (`MemLp 2`) of `tuckerRate G θ i` under `IsTuckerPrior`. -/
theorem memLp_tuckerRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} {N r : Fin M → ℕ} {G : ((q : Fin M) → Fin (r q)) → Ω → ℝ}
    {θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ} {μG σGSq : ℝ} {μ σSq : Fin M → ℝ}
    (h : IsTuckerPrior P N r G θ μG σGSq μ σSq) (i : TensorIndex N) :
    MemLp (tuckerRate G θ i) 2 P := by
  rw [show tuckerRate G θ i = rateOfFactors (tuckerFactors G θ) (tuckerIdxMap N r) i from
    funext fun ω ↦ tuckerRate_eq_rateOfFactors G θ i ω]
  exact memLp_rateOfFactors h (tuckerIdxMap N r) i

end TuckerModel

/-! ### 2. True Tucker moments and exact observable covariance formulas -/

section TrueMoments

/-- True core-variance contribution: `σ_G^2 * (∏ q, r_q) * (∏ p ∈ U, σ_p^2) * (∏ q ∉ U, μ_q^2)`. -/
def tuckerCoreTerm {M : ℕ} (r : Fin M → ℕ) (σGSq : ℝ) (μ σSq : Fin M → ℝ)
    (U : Finset (Fin M)) : ℝ :=
  σGSq * (∏ q : Fin M, (r q : ℝ)) * (∏ p ∈ U, σSq p) * ∏ q ∈ Finset.univ \ U, μ q ^ 2
theorem tuckerCoreTerm_def {M : ℕ} (r : Fin M → ℕ) (σGSq : ℝ) (μ σSq : Fin M → ℝ)
    (U : Finset (Fin M)) : tuckerCoreTerm r σGSq μ σSq U =
      σGSq * (∏ q : Fin M, (r q : ℝ)) * (∏ p ∈ U, σSq p) *
        ∏ q ∈ Finset.univ \ U, μ q ^ 2 := by rfl

/-- True factor-only contribution: `μ_G^2 * (∏ p ∈ U, r_p * σ_p^2) * (∏ q ∉ U, r_q^2 * μ_q^2)`. -/
def tuckerFactorTerm {M : ℕ} (r : Fin M → ℕ) (μG : ℝ) (μ σSq : Fin M → ℝ)
    (U : Finset (Fin M)) : ℝ :=
  μG ^ 2 * (∏ p ∈ U, (r p : ℝ) * σSq p) * ∏ q ∈ Finset.univ \ U, (r q : ℝ) ^ 2 * μ q ^ 2
theorem tuckerFactorTerm_def {M : ℕ} (r : Fin M → ℕ) (μG : ℝ) (μ σSq : Fin M → ℝ)
    (U : Finset (Fin M)) : tuckerFactorTerm r μG μ σSq U =
      μG ^ 2 * (∏ p ∈ U, (r p : ℝ) * σSq p) *
        ∏ q ∈ Finset.univ \ U, (r q : ℝ) ^ 2 * μ q ^ 2 := by rfl

/-- True core-only variance-source bookkeeping term `v_{G} = tuckerCoreTerm r σGSq μ σSq ∅`. -/
def tuckerBookkeeping_vG {M : ℕ} (r : Fin M → ℕ) (σGSq : ℝ) (μ : Fin M → ℝ) : ℝ :=
  σGSq * (∏ q : Fin M, (r q : ℝ)) * ∏ q : Fin M, μ q ^ 2
theorem tuckerBookkeeping_vG_def {M : ℕ} (r : Fin M → ℕ) (σGSq : ℝ) (μ : Fin M → ℝ) :
    tuckerBookkeeping_vG r σGSq μ =
      σGSq * (∏ q : Fin M, (r q : ℝ)) * ∏ q : Fin M, μ q ^ 2 := by rfl
theorem tuckerBookkeeping_vG_eq_coreTerm {M : ℕ} (r : Fin M → ℕ) (σGSq : ℝ) (μ σSq : Fin M → ℝ) :
    tuckerBookkeeping_vG r σGSq μ = tuckerCoreTerm r σGSq μ σSq ∅ := by
  simp [tuckerBookkeeping_vG_def, tuckerCoreTerm_def]

/-- True single-factor variance-source bookkeeping term `v_p = tuckerFactorTerm r μG μ σSq {p}`. -/
def tuckerBookkeeping_vp {M : ℕ} (r : Fin M → ℕ) (μG : ℝ) (μ σSq : Fin M → ℝ) (p : Fin M) : ℝ :=
  μG ^ 2 * ((r p : ℝ) * σSq p) * ∏ q ∈ Finset.univ \ {p}, (r q : ℝ) ^ 2 * μ q ^ 2
theorem tuckerBookkeeping_vp_def {M : ℕ} (r : Fin M → ℕ) (μG : ℝ) (μ σSq : Fin M → ℝ) (p : Fin M) :
    tuckerBookkeeping_vp r μG μ σSq p =
      μG ^ 2 * ((r p : ℝ) * σSq p) * ∏ q ∈ Finset.univ \ {p}, (r q : ℝ) ^ 2 * μ q ^ 2 := by rfl
theorem tuckerBookkeeping_vp_eq_factorTerm {M : ℕ} (r : Fin M → ℕ) (μG : ℝ) (μ σSq : Fin M → ℝ)
    (p : Fin M) : tuckerBookkeeping_vp r μG μ σSq p = tuckerFactorTerm r μG μ σSq {p} := by
  simp [tuckerBookkeeping_vp_def, tuckerFactorTerm_def]

/-- True core-plus-single-factor bookkeeping term `v_{G,p} = tuckerCoreTerm r σGSq μ σSq {p}`. -/
def tuckerBookkeeping_vGp {M : ℕ} (r : Fin M → ℕ) (σGSq : ℝ) (μ σSq : Fin M → ℝ) (p : Fin M) :
    ℝ :=
  σGSq * (∏ q : Fin M, (r q : ℝ)) * σSq p * ∏ q ∈ Finset.univ \ {p}, μ q ^ 2
theorem tuckerBookkeeping_vGp_def {M : ℕ} (r : Fin M → ℕ) (σGSq : ℝ) (μ σSq : Fin M → ℝ)
    (p : Fin M) : tuckerBookkeeping_vGp r σGSq μ σSq p =
      σGSq * (∏ q : Fin M, (r q : ℝ)) * σSq p * ∏ q ∈ Finset.univ \ {p}, μ q ^ 2 := by rfl
theorem tuckerBookkeeping_vGp_eq_coreTerm {M : ℕ} (r : Fin M → ℕ) (σGSq : ℝ) (μ σSq : Fin M → ℝ)
    (p : Fin M) : tuckerBookkeeping_vGp r σGSq μ σSq p = tuckerCoreTerm r σGSq μ σSq {p} := by
  simp [tuckerBookkeeping_vGp_def, tuckerCoreTerm_def]

section CovHelpers

private lemma tuckerCoreCount_eq {M : ℕ} {N r : Fin M → ℕ}
    [∀ x, DecidableEq (tuckerDomain N r x)] (U : Finset (Fin M)) (i j : TensorIndex N) :
    (∑ k : (q : Fin M) → Fin (r q), ∑ k' : (q : Fin M) → Fin (r q),
      if ∀ x ∈ insert none (U.image some), tuckerIdxMap N r x i k = tuckerIdxMap N r x j k'
      then (1 : ℝ) else 0) = if U ⊆ sharedModes i j then ∏ q : Fin M, (r q : ℝ) else 0 := by
  classical
  have hcond : ∀ k k' : (q : Fin M) → Fin (r q), (∀ x ∈ insert none (U.image some),
      tuckerIdxMap N r x i k = tuckerIdxMap N r x j k') ↔ (k = k' ∧ U ⊆ sharedModes i j) := by
    refine fun k k' ↦ ⟨fun h ↦ ⟨h none (Finset.mem_insert_self _ _), fun p hp ↦
      (mem_sharedModes_iff i j p).mpr (Prod.ext_iff.mp (h (some p)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hp)))).1⟩, ?_⟩
    rintro ⟨rfl, hU⟩ x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · rfl
    · rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact Prod.ext ((mem_sharedModes_iff i j p).mp (hU hp)) rfl
  simp_rw [hcond]; split_ifs with hU
  · have hdiag : ∀ k : (q : Fin M) → Fin (r q), (∑ k' : (q : Fin M) → Fin (r q),
        if k = k' ∧ U ⊆ sharedModes i j then (1 : ℝ) else 0) = 1 := fun k ↦ by
      rw [Finset.sum_eq_single k (fun _ _ hne ↦ by simp [hne.symm])
        (fun hk ↦ False.elim (hk (Finset.mem_univ _)))]; simp [hU]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_pi, Nat.cast_prod, Fintype.card_fin]
  · simp [hU]

private lemma tuckerFactorCount_eq {M : ℕ} {N r : Fin M → ℕ}
    [∀ x, DecidableEq (tuckerDomain N r x)] (U : Finset (Fin M)) (i j : TensorIndex N) :
    (∑ k : (q : Fin M) → Fin (r q), ∑ k' : (q : Fin M) → Fin (r q),
      if ∀ x ∈ U.image some, tuckerIdxMap N r x i k = tuckerIdxMap N r x j k'
      then (1 : ℝ) else 0) = if U ⊆ sharedModes i j then
        (∏ p ∈ U, (r p : ℝ)) * ∏ q ∈ Finset.univ \ U, (r q : ℝ) ^ 2 else 0 := by
  classical
  have hcond : ∀ k k' : (q : Fin M) → Fin (r q),
      (∀ x ∈ U.image some, tuckerIdxMap N r x i k = tuckerIdxMap N r x j k') ↔
      (U ⊆ sharedModes i j ∧ ∀ p ∈ U, k p = k' p) := by
    refine fun k k' ↦ ⟨fun h ↦ ⟨fun p hp ↦ (mem_sharedModes_iff i j p).mpr
      (Prod.ext_iff.mp (h (some p) (Finset.mem_image_of_mem some hp))).1,
      fun p hp ↦ (Prod.ext_iff.mp (h (some p) (Finset.mem_image_of_mem some hp))).2⟩, ?_⟩
    rintro ⟨h1, h2⟩ x hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact Prod.ext ((mem_sharedModes_iff i j p).mp (h1 hp)) (h2 p hp)
  simp_rw [hcond]; split_ifs with hU
  · have hprod_ind : ∀ k k' : (q : Fin M) → Fin (r q),
        (if U ⊆ sharedModes i j ∧ ∀ p ∈ U, k p = k' p then (1 : ℝ) else 0) =
          ∏ q : Fin M, if q ∈ U then (if k q = k' q then (1 : ℝ) else 0) else 1 := fun k k' ↦ by
      by_cases hk : ∀ p ∈ U, k p = k' p
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hU, hk⟩)]; symm
        refine Finset.prod_eq_one fun q _ ↦ ?_; split_ifs with hq hqk <;> simp_all
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk h.2)]; push Not at hk
        rcases hk with ⟨p, hpU, hpne⟩; symm
        exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hpU, hpne])
    simp_rw [hprod_ind]
    let e : (((q : Fin M) → Fin (r q)) × ((q : Fin M) → Fin (r q))) ≃
        ((q : Fin M) → Fin (r q) × Fin (r q)) :=
      ⟨fun p q ↦ (p.1 q, p.2 q), fun f ↦ (fun q ↦ (f q).1, fun q ↦ (f q).2),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have heq : (∑ x : ((q : Fin M) → Fin (r q)) × ((q : Fin M) → Fin (r q)),
          ∏ q : Fin M, if q ∈ U then (if x.1 q = x.2 q then (1 : ℝ) else 0) else 1) =
        ∑ kk' : (q : Fin M) → Fin (r q) × Fin (r q),
          ∏ q : Fin M, if q ∈ U then (if (kk' q).1 = (kk' q).2 then (1 : ℝ) else 0) else 1 :=
      Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    rw [← Fintype.sum_prod_type', heq, ← Fintype.prod_sum (fun q (ab : Fin (r q) × Fin (r q)) ↦
      if q ∈ U then (if ab.1 = ab.2 then (1 : ℝ) else 0) else 1)]
    have hterm : ∀ q : Fin M, (∑ ab : Fin (r q) × Fin (r q), if q ∈ U then
          (if ab.1 = ab.2 then (1 : ℝ) else 0) else 1) =
        if q ∈ U then (r q : ℝ) else (r q : ℝ) ^ 2 := fun q ↦ by
      by_cases hq : q ∈ U
      · simp only [hq, ↓reduceIte, Fintype.sum_prod_type]
        have hdiag : ∀ a : Fin (r q), (∑ b : Fin (r q), if a = b then (1 : ℝ) else 0) = 1 :=
          fun a ↦ by rw [Finset.sum_eq_single a (fun _ _ hne ↦ by simp [hne.symm])
            (fun ha ↦ False.elim (ha (Finset.mem_univ _)))]; simp
        simp [hdiag]
      · simp [hq, sq]
    simp_rw [hterm, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q ↦ q ∈ U)]
    congr 1
    · exact Finset.prod_congr (by ext q; simp) fun q hq ↦ by simp [hq]
    · exact Finset.prod_congr (by ext q; simp) fun q hq ↦ by simp [(Finset.mem_sdiff.mp hq).2]
  · simp [hU]

private lemma ssubset_univ_empty {M : ℕ} (hM : 0 < M) : (∅ : Finset (Fin M)) ⊂ Finset.univ := by
  rw [Finset.ssubset_univ_iff]; intro h0; exact Finset.notMem_empty ⟨0, hM⟩ (h0 ▸ Finset.mem_univ _)

private lemma ssubset_univ_singleton {M : ℕ} (hM : 2 ≤ M) (p : Fin M) :
    ({p} : Finset (Fin M)) ⊂ Finset.univ := by
  rw [Finset.ssubset_univ_iff]; intro heq
  have hc := congr_arg Finset.card heq; simp at hc; omega

private lemma ssubset_univ_pair {M : ℕ} (hM : 3 ≤ M) {p q : Fin M} (hpq : p ≠ q) :
    ({p, q} : Finset (Fin M)) ⊂ Finset.univ := by
  rw [Finset.ssubset_univ_iff]; intro heq
  have hc := congr_arg Finset.card heq; rw [Finset.card_pair hpq, Finset.card_univ] at hc
  simp at hc; omega

private lemma tucker_pureTerm_congr {α : Type*} {C₁ C₂ : Finset α → ℝ} {S : Finset α}
    (h : ∀ T ⊆ S, C₁ T = C₂ T) : pureTerm C₁ S = pureTerm C₂ S := by
  rw [pureTerm_def, pureTerm_def]
  exact Finset.sum_congr rfl fun T hT ↦ by rw [h T (Finset.mem_powerset.mp hT)]

end CovHelpers

section TuckerMomentTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {M : ℕ} {N r : Fin M → ℕ} {G : ((q : Fin M) → Fin (r q)) → Ω → ℝ}
  {θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ} {μG σGSq : ℝ} {μ σSq : Fin M → ℝ}

/-- True mean of a Tucker rate tensor entry: `E[η_i] = (∏ q, r_q) * μ_G * ∏ p, μ_p`. -/
theorem tucker_rateMean (h : IsTuckerPrior P N r G θ μG σGSq μ σSq) (i : TensorIndex N) :
    ∫ ω, tuckerRate G θ i ω ∂P = (∏ q : Fin M, (r q : ℝ)) * μG * ∏ p : Fin M, μ p := by
  simp_rw [tuckerRate_eq_rateOfFactors]
  rw [general_rateMean h (tuckerIdxMap N r) i, Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin, Fintype.prod_option, Option.elim_none, Option.elim_some, mul_assoc]

/-- **True Tucker variance-source covariance decomposition**:
for any multi-indices `i, j` with `S = sharedModes i j`, `Cov(η_i, η_j)` decomposes over
core-variance terms `U ⊆ S` and factor-only variance terms `∅ ≠ U ⊆ S`. -/
theorem tucker_rateCov_true (h : IsTuckerPrior P N r G θ μG σGSq μ σSq) (i j : TensorIndex N) :
    cov[tuckerRate G θ i, tuckerRate G θ j; P] =
      (∑ U ∈ (sharedModes i j).powerset, tuckerCoreTerm r σGSq μ σSq U) +
      (∑ U ∈ (sharedModes i j).powerset.filter Finset.Nonempty,
        tuckerFactorTerm r μG μ σSq U) := by
  classical
  let _ : ∀ x, DecidableEq (tuckerDomain N r x) := fun x ↦ by cases x <;> infer_instance
  rw [show tuckerRate G θ i = rateOfFactors (tuckerFactors G θ) (tuckerIdxMap N r) i from
      funext fun ω ↦ tuckerRate_eq_rateOfFactors G θ i ω,
    show tuckerRate G θ j = rateOfFactors (tuckerFactors G θ) (tuckerIdxMap N r) j from
      funext fun ω ↦ tuckerRate_eq_rateOfFactors G θ j ω,
    general_rateCov_eq_sum_nonempty h (tuckerIdxMap N r) i j]
  let P0 := (Finset.univ : Finset (Option (Fin M))).powerset.filter Finset.Nonempty
  rw [← Finset.sum_filter_add_sum_filter_not P0 (fun T ↦ none ∈ T)]
  congr 1
  · have hbij : (∑ T ∈ P0.filter (fun T ↦ none ∈ T),
          ((∑ k, ∑ k', if ∀ x ∈ T, tuckerIdxMap N r x i k = tuckerIdxMap N r x j k'
            then (1 : ℝ) else 0) * (∏ x ∈ T, Option.elim x σGSq σSq) *
            ∏ x ∈ Finset.univ \ T, Option.elim x μG μ ^ 2)) =
        ∑ U ∈ (Finset.univ : Finset (Fin M)).powerset,
          (if U ⊆ sharedModes i j then tuckerCoreTerm r σGSq μ σSq U else 0) := by
      symm; refine Finset.sum_nbij' (fun U ↦ insert none (U.image some))
        (fun T ↦ T.preimage some (Option.some_injective _).injOn) (fun _ _ ↦ by simp [P0])
        (fun _ _ ↦ by simp) (fun _ _ ↦ by ext p; simp)
        (fun T hT ↦ by ext x; cases x <;> simp [(Finset.mem_filter.mp hT).2]) fun U _ ↦ ?_
      rw [tuckerCoreCount_eq, show (∏ x ∈ insert none (U.image some), Option.elim x σGSq σSq) =
          σGSq * ∏ p ∈ U, σSq p from by
          rw [Finset.prod_insert (by simp), Option.elim_none,
            Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h)]; rfl,
        show (∏ x ∈ Finset.univ \ insert none (U.image some), Option.elim x μG μ ^ 2) =
          ∏ q ∈ Finset.univ \ U, μ q ^ 2 from by
          rw [show Finset.univ \ insert none (U.image some) = (Finset.univ \ U).image some from by
              ext x; cases x <;> simp,
            Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h)]; rfl]
      by_cases hU : U ⊆ sharedModes i j
      · simp only [hU, ↓reduceIte, tuckerCoreTerm_def]; ring
      · simp [hU]
    rw [hbij, ← Finset.sum_filter]; exact Finset.sum_congr (by ext U; simp) fun _ _ ↦ rfl
  · have hbij : (∑ T ∈ P0.filter (fun T ↦ ¬ none ∈ T),
          ((∑ k, ∑ k', if ∀ x ∈ T, tuckerIdxMap N r x i k = tuckerIdxMap N r x j k'
            then (1 : ℝ) else 0) * (∏ x ∈ T, Option.elim x σGSq σSq) *
            ∏ x ∈ Finset.univ \ T, Option.elim x μG μ ^ 2)) =
        ∑ U ∈ (Finset.univ : Finset (Fin M)).powerset.filter Finset.Nonempty,
          (if U ⊆ sharedModes i j then tuckerFactorTerm r μG μ σSq U else 0) := by
      symm; refine Finset.sum_nbij' (fun U ↦ U.image some)
        (fun T ↦ T.preimage some (Option.some_injective _).injOn)
        (fun U hU ↦ by simp [P0, (Finset.mem_filter.mp hU).2]) (fun T hT ↦ ?_)
        (fun _ _ ↦ by ext p; simp)
        (fun T hT ↦ by ext x; cases x <;> simp [(Finset.mem_filter.mp hT).2]) fun U _ ↦ ?_
      · simp only [P0, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hT
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        rcases hT.1 with ⟨x, hx⟩
        cases x with | none => exact False.elim (hT.2 hx) | some p => exact ⟨p, by simpa using hx⟩
      rw [tuckerFactorCount_eq, show (∏ x ∈ U.image some, Option.elim x σGSq σSq) =
          ∏ p ∈ U, σSq p from by rw [Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h)]; rfl,
        show (∏ x ∈ Finset.univ \ U.image some, Option.elim x μG μ ^ 2) =
          μG ^ 2 * ∏ q ∈ Finset.univ \ U, μ q ^ 2 from by
          rw [show Finset.univ \ U.image some = insert none ((Finset.univ \ U).image some) from by
              ext x; cases x <;> simp, Finset.prod_insert (by simp), Option.elim_none,
            Finset.prod_image (fun _ _ _ _ h ↦ Option.some.inj h)]; rfl]
      by_cases hU : U ⊆ sharedModes i j
      · simp only [hU, ↓reduceIte, tuckerFactorTerm_def, Finset.prod_mul_distrib]; ring
      · simp [hU]
    rw [hbij, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext U; simp [and_comm]) fun _ _ ↦ rfl

variable [StandardBorelSpace Ω] {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}

/-- True squared observable mean of a Tucker model: `(E[Y_i])^2 = μ_G^2 * ∏ q, r_q^2 * μ_q^2`. -/
theorem tucker_obsMean_sq (hobs : IsCondObsTensor P (tuckerRate G θ) Y φ)
    (hprior : IsTuckerPrior P N r G θ μG σGSq μ σSq) (i : TensorIndex N) :
    (∫ ω, Y i ω ∂P) ^ 2 = μG ^ 2 * ∏ q : Fin M, ((r q : ℝ) ^ 2 * μ q ^ 2) := by
  rw [hobs.obsMean_eq_rateMean i, tucker_rateMean hprior i]
  simp only [mul_pow, ← Finset.prod_pow, Finset.prod_mul_distrib]; ring

/-- For any proper sharing pattern `S ⊂ Finset.univ`, `cov[Y i, Y j; P]` depends only on `S`
and equals the true Tucker covariance sum over `S`. -/
theorem tucker_obsCov_eq_of_isExactSharing (hobs : IsCondObsTensor P (tuckerRate G θ) Y φ)
    (hprior : IsTuckerPrior P N r G θ μG σGSq μ σSq) {S : Finset (Fin M)} (hS : S ⊂ Finset.univ)
    {i j : TensorIndex N} (hij : IsExactSharing S i j) :
    cov[Y i, Y j; P] = (∑ U ∈ S.powerset, tuckerCoreTerm r σGSq μ σSq U) +
      (∑ U ∈ S.powerset.filter Finset.Nonempty, tuckerFactorTerm r μG μ σSq U) := by
  have hij' : sharedModes i j = S := (isExactSharing_def S i j).mp hij
  rw [hobs.obsCov_eq_rateCov (ne_of_sharedModes_ssubset hS hij'), tucker_rateCov_true hprior i j,
    hij']

/-- Empty-sharing observable covariance `C_obs ∅ = tuckerBookkeeping_vG r σGSq μ`
(nonzero when `σ_G^2 > 0`, `r_q > 0`, `μ_q ≠ 0`), refuting `C_∅ = 0`. -/
theorem tucker_obsCov_empty (hM : 0 < M) (hobs : IsCondObsTensor P (tuckerRate G θ) Y φ)
    (hprior : IsTuckerPrior P N r G θ μG σGSq μ σSq) {C_obs : Finset (Fin M) → ℝ}
    {i j : TensorIndex N} (hij : IsExactSharing ∅ i j) (hC : C_obs ∅ = cov[Y i, Y j; P]) :
    C_obs ∅ = tuckerBookkeeping_vG r σGSq μ := by
  have hfilt : (∅ : Finset (Fin M)).powerset.filter Finset.Nonempty = ∅ := by ext; simp
  rw [hC, tucker_obsCov_eq_of_isExactSharing hobs hprior (ssubset_univ_empty hM) hij,
    hfilt, Finset.sum_empty, add_zero, Finset.powerset_empty, Finset.sum_singleton,
    tuckerBookkeeping_vG_eq_coreTerm r σGSq μ σSq]

/-- Quantitative relation `C_obs ∅ = g_0 * (E[Y])^2` with `g_0 = (σ_G^2 / μ_G^2) / ∏ q, r_q`. -/
theorem tucker_obsCov_empty_eq_g0_mul (hM : 0 < M) (hr : ∀ q, 0 < r q) (hμG : μG ≠ 0)
    (hobs : IsCondObsTensor P (tuckerRate G θ) Y φ)
    (hprior : IsTuckerPrior P N r G θ μG σGSq μ σSq) {C_obs : Finset (Fin M) → ℝ}
    {i j : TensorIndex N} (i₀ : TensorIndex N) (hij : IsExactSharing ∅ i j)
    (hC : C_obs ∅ = cov[Y i, Y j; P]) :
    C_obs ∅ = ((σGSq / μG ^ 2) / ∏ q : Fin M, (r q : ℝ)) * (∫ ω, Y i₀ ω ∂P) ^ 2 := by
  rw [tucker_obsCov_empty hM hobs hprior hij hC, tuckerBookkeeping_vG_def,
    tucker_obsMean_sq hobs hprior i₀]
  have hr0 : (∏ q : Fin M, (r q : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ ↦ Nat.cast_ne_zero.mpr (hr q).ne'
  have hμG0 : μG ^ 2 ≠ 0 := pow_ne_zero 2 hμG
  rw [show (∏ q : Fin M, ((r q : ℝ) ^ 2 * μ q ^ 2)) = (∏ q : Fin M, (r q : ℝ)) *
    (∏ q : Fin M, (r q : ℝ)) * ∏ q : Fin M, μ q ^ 2 by simp only [Finset.prod_mul_distrib, sq]]
  field_simp

/-- **True observable pure interaction term** for any nonempty proper subset `S ⊂ Finset.univ`:
`pureTerm C_obs S = tuckerCoreTerm r σGSq μ σSq S + tuckerFactorTerm r μG μ σSq S`. -/
theorem tucker_obsPureTerm_nonempty (hN : ∀ m, 2 ≤ N m)
    (hobs : IsCondObsTensor P (tuckerRate G θ) Y φ)
    (hprior : IsTuckerPrior P N r G θ μG σGSq μ σSq) {C_obs : Finset (Fin M) → ℝ}
    {S : Finset (Fin M)} (hS_ssub : S ⊂ Finset.univ) (hS_ne : S.Nonempty)
    (hC : ∀ T ⊆ S, ∀ i j : TensorIndex N, IsExactSharing T i j → C_obs T = cov[Y i, Y j; P]) :
    pureTerm C_obs S = tuckerCoreTerm r σGSq μ σSq S + tuckerFactorTerm r μG μ σSq S := by
  classical
  let w : Finset (Fin M) → ℝ := fun U ↦ if U = ∅ then tuckerCoreTerm r σGSq μ σSq ∅
    else tuckerCoreTerm r σGSq μ σSq U + tuckerFactorTerm r μG μ σSq U
  let C_rate : Finset (Fin M) → ℝ := fun T ↦ ∑ U ∈ T.powerset, w U
  have hwS : pureTerm C_rate S = tuckerCoreTerm r σGSq μ σSq S + tuckerFactorTerm r μG μ σSq S := by
    rw [← (cov_eq_sum_pureTerm_iff C_rate w).mp (fun _ ↦ rfl) S]; simp [w, hS_ne.ne_empty]
  refine (tucker_pureTerm_congr fun T hTS ↦ ?_).trans hwS
  rcases exists_pair_sharedModes hN T with ⟨i, j, hij⟩
  rw [hC T hTS i j hij,
    tucker_obsCov_eq_of_isExactSharing hobs hprior (lt_of_le_of_lt hTS hS_ssub) hij]
  simp only [C_rate, w]; symm
  have hsplit : (∑ U ∈ T.powerset, if U = ∅ then tuckerCoreTerm r σGSq μ σSq ∅
      else tuckerCoreTerm r σGSq μ σSq U + tuckerFactorTerm r μG μ σSq U) =
      (∑ U ∈ T.powerset, tuckerCoreTerm r σGSq μ σSq U) +
      ∑ U ∈ T.powerset, if U = ∅ then (0 : ℝ) else tuckerFactorTerm r μG μ σSq U := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun U _ ↦ by by_cases hU : U = ∅ <;> simp [hU]
  rw [hsplit]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not T.powerset Finset.Nonempty]
  have hzero : (∑ U ∈ T.powerset.filter (fun U ↦ ¬ U.Nonempty),
      if U = ∅ then (0 : ℝ) else tuckerFactorTerm r μG μ σSq U) = 0 := Finset.sum_eq_zero fun U hU ↦
    by rw [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hU).2]
       exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun U hU ↦
    ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_filter.mp hU).2.ne_empty h)

/-- Factored observable pure interaction formula for any nonempty `S ⊂ Finset.univ`:
`pureTerm C_obs S = (1 + g_0 * ∏ p ∈ S, r_p) * ((E[Y])^2 * ∏ p ∈ S, σ_p^2 / (r_p * μ_p^2))`. -/
theorem tucker_obsPureTerm_eq_factor (hN : ∀ m, 2 ≤ N m) (hr : ∀ m, 0 < r m) (hμG : μG ≠ 0)
    (hμ : ∀ m, μ m ≠ 0) (hobs : IsCondObsTensor P (tuckerRate G θ) Y φ)
    (hprior : IsTuckerPrior P N r G θ μG σGSq μ σSq) {C_obs : Finset (Fin M) → ℝ}
    {S : Finset (Fin M)} (hS_ssub : S ⊂ Finset.univ) (hS_ne : S.Nonempty) (i₀ : TensorIndex N)
    (hC : ∀ T ⊆ S, ∀ i j : TensorIndex N, IsExactSharing T i j → C_obs T = cov[Y i, Y j; P]) :
    pureTerm C_obs S =
      (1 + ((σGSq / μG ^ 2) / ∏ q : Fin M, (r q : ℝ)) * ∏ p ∈ S, (r p : ℝ)) *
        ((∫ ω, Y i₀ ω ∂P) ^ 2 * ∏ p ∈ S, σSq p / ((r p : ℝ) * μ p ^ 2)) := by
  rw [tucker_obsPureTerm_nonempty hN hobs hprior hS_ssub hS_ne hC,
    tuckerCoreTerm_def, tuckerFactorTerm_def, tucker_obsMean_sq hobs hprior i₀]
  have hr_ne : ∀ m, (r m : ℝ) ≠ 0 := fun m ↦ Nat.cast_ne_zero.mpr (hr m).ne'
  have hprod_rS : (∏ q : Fin M, (r q : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ ↦ hr_ne q
  have hμG0 : μG ^ 2 ≠ 0 := pow_ne_zero 2 hμG
  have hsplit_r : (∏ q : Fin M, (r q : ℝ)) =
      (∏ p ∈ S, (r p : ℝ)) * ∏ q ∈ Finset.univ \ S, (r q : ℝ) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
  have hsplit_eY : (∏ q : Fin M, ((r q : ℝ) ^ 2 * μ q ^ 2)) =
      (∏ p ∈ S, ((r p : ℝ) ^ 2 * μ p ^ 2)) * ∏ q ∈ Finset.univ \ S, ((r q : ℝ) ^ 2 * μ q ^ 2) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
  have hprod_S : (∏ p ∈ S, ((r p : ℝ) ^ 2 * μ p ^ 2)) *
      (∏ p ∈ S, σSq p / ((r p : ℝ) * μ p ^ 2)) = ∏ p ∈ S, ((r p : ℝ) * σSq p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by have hrp := hr_ne p; have hμp := hμ p; field_simp
  have hfactor : (μG ^ 2 * ∏ q : Fin M, ((r q : ℝ) ^ 2 * μ q ^ 2)) *
      (∏ p ∈ S, σSq p / ((r p : ℝ) * μ p ^ 2)) =
      (μG ^ 2 * ∏ p ∈ S, (r p : ℝ) * σSq p) * ∏ q ∈ Finset.univ \ S, (r q : ℝ) ^ 2 * μ q ^ 2 := by
    rw [hsplit_eY, show (μG ^ 2 * ((∏ p ∈ S, (r p : ℝ) ^ 2 * μ p ^ 2) *
        ∏ q ∈ Finset.univ \ S, (r q : ℝ) ^ 2 * μ q ^ 2)) *
        (∏ p ∈ S, σSq p / ((r p : ℝ) * μ p ^ 2)) = (μG ^ 2 * ((∏ p ∈ S, (r p : ℝ) ^ 2 * μ p ^ 2) *
        ∏ p ∈ S, σSq p / ((r p : ℝ) * μ p ^ 2))) *
        ∏ q ∈ Finset.univ \ S, (r q : ℝ) ^ 2 * μ q ^ 2 by ring, hprod_S]
  have hcore_fac : (((σGSq / μG ^ 2) / ∏ q : Fin M, (r q : ℝ)) * ∏ p ∈ S, (r p : ℝ)) *
      ((μG ^ 2 * ∏ p ∈ S, (r p : ℝ) * σSq p) * ∏ q ∈ Finset.univ \ S, (r q : ℝ) ^ 2 * μ q ^ 2) =
      σGSq * (∏ q : Fin M, (r q : ℝ)) * (∏ p ∈ S, σSq p) * ∏ q ∈ Finset.univ \ S, μ q ^ 2 := by
    rw [show (∏ q ∈ Finset.univ \ S, (r q : ℝ) ^ 2 * μ q ^ 2) = (∏ q ∈ Finset.univ \ S, (r q : ℝ)) *
        (∏ q ∈ Finset.univ \ S, (r q : ℝ)) * ∏ q ∈ Finset.univ \ S, μ q ^ 2 by
        simp only [Finset.prod_mul_distrib, sq],
      Finset.prod_mul_distrib, hsplit_r]; field_simp
  rw [add_mul, one_mul, hfactor, hcore_fac, add_comm]

/-- True observable singleton pure term for `M ≥ 2`:
`pureTerm C_obs {p} = (1 + g_0 * r_p) * ((E[Y])^2 * ρ_p)`. -/
theorem tucker_obsPureTerm_singleton (hM : 2 ≤ M) (hN : ∀ m, 2 ≤ N m) (hr : ∀ m, 0 < r m)
    (hμG : μG ≠ 0) (hμ : ∀ m, μ m ≠ 0) (hobs : IsCondObsTensor P (tuckerRate G θ) Y φ)
    (hprior : IsTuckerPrior P N r G θ μG σGSq μ σSq) {C_obs : Finset (Fin M) → ℝ} (p : Fin M)
    (i₀ : TensorIndex N) (hC : ∀ T ⊆ ({p} : Finset (Fin M)),
      ∀ i j : TensorIndex N, IsExactSharing T i j → C_obs T = cov[Y i, Y j; P]) :
    pureTerm C_obs {p} = (1 + ((σGSq / μG ^ 2) / ∏ q : Fin M, (r q : ℝ)) * (r p : ℝ)) *
      ((∫ ω, Y i₀ ω ∂P) ^ 2 * (σSq p / ((r p : ℝ) * μ p ^ 2))) := by
  simpa only [Finset.prod_singleton] using tucker_obsPureTerm_eq_factor hN hr hμG hμ hobs hprior
    (ssubset_univ_singleton hM p) (Finset.singleton_nonempty p) i₀ hC

/-- True observable pair pure term for `M ≥ 3` and `p ≠ q`:
`pureTerm C_obs {p, q} = (1 + g_0 * r_p * r_q) * ((E[Y])^2 * ρ_p * ρ_q)`. -/
theorem tucker_obsPureTerm_pair (hM : 3 ≤ M) (hN : ∀ m, 2 ≤ N m) (hr : ∀ m, 0 < r m)
    (hμG : μG ≠ 0) (hμ : ∀ m, μ m ≠ 0) (hobs : IsCondObsTensor P (tuckerRate G θ) Y φ)
    (hprior : IsTuckerPrior P N r G θ μG σGSq μ σSq) {C_obs : Finset (Fin M) → ℝ} {p q : Fin M}
    (hpq : p ≠ q) (i₀ : TensorIndex N) (hC : ∀ T ⊆ ({p, q} : Finset (Fin M)),
      ∀ i j : TensorIndex N, IsExactSharing T i j → C_obs T = cov[Y i, Y j; P]) :
    pureTerm C_obs {p, q} =
      (1 + ((σGSq / μG ^ 2) / ∏ m : Fin M, (r m : ℝ)) * (r p : ℝ) * (r q : ℝ)) *
        ((∫ ω, Y i₀ ω ∂P) ^ 2 *
          (σSq p / ((r p : ℝ) * μ p ^ 2)) * (σSq q / ((r q : ℝ) * μ q ^ 2))) := by
  simpa only [Finset.prod_pair hpq, mul_assoc] using tucker_obsPureTerm_eq_factor hN hr hμG hμ hobs
    hprior (ssubset_univ_pair hM hpq) ⟨p, Finset.mem_insert_self p {q}⟩ i₀ hC

end TuckerMomentTheorems

end TrueMoments

/-! ### 3. Observable rank-1 triangulation and uniqueness for `M ≥ 3` -/

section RankTriangulation

/-- Observable core-to-mean ratio `g_0 = C_obs ∅ / (E[Y])^2`. -/
noncomputable def tuckerG0 (eY cEmpty : ℝ) : ℝ := cEmpty / eY ^ 2
theorem tuckerG0_def (eY cEmpty : ℝ) : tuckerG0 eY cEmpty = cEmpty / eY ^ 2 := by rfl

/-- Observable normalized cross-mode ratio
`Φ_{p,q} = pureTerm C_obs {p, q} * (E[Y])^2 / (pureTerm C_obs {p} * pureTerm C_obs {q})`. -/
noncomputable def tuckerPhi (eY vp vq vpq : ℝ) : ℝ := vpq * eY ^ 2 / (vp * vq)
theorem tuckerPhi_def (eY vp vq vpq : ℝ) :
    tuckerPhi eY vp vq vpq = vpq * eY ^ 2 / (vp * vq) := by rfl

/-- Rank-1 triangulation invariant `Δ_{p,q} = ((1 + g_0) / g_0) * (Φ_{p,q} - 1 / (1 + g_0))`. -/
noncomputable def tuckerDelta (g0 phi : ℝ) : ℝ := ((1 + g0) / g0) * (phi - 1 / (1 + g0))
theorem tuckerDelta_def (g0 phi : ℝ) :
    tuckerDelta g0 phi = ((1 + g0) / g0) * (phi - 1 / (1 + g0)) := by rfl

/-- Latent mode-rank transform `z_p = (r_p - 1) / (1 + g_0 * r_p)`. -/
noncomputable def tuckerZ (g0 r : ℝ) : ℝ := (r - 1) / (1 + g0 * r)
theorem tuckerZ_def (g0 r : ℝ) : tuckerZ g0 r = (r - 1) / (1 + g0 * r) := by rfl

/-- Cancellation of `ρ_p, ρ_q, (E[Y])^2` in `tuckerPhi`. -/
theorem tuckerPhi_eq {g0 eY rp rq ρp ρq vp vq vpq : ℝ}
    (heY : eY ≠ 0) (hρp : ρp ≠ 0) (hρq : ρq ≠ 0) (h1p : 1 + g0 * rp ≠ 0) (h1q : 1 + g0 * rq ≠ 0)
    (hvp : vp = (1 + g0 * rp) * (eY ^ 2 * ρp)) (hvq : vq = (1 + g0 * rq) * (eY ^ 2 * ρq))
    (hvpq : vpq = (1 + g0 * rp * rq) * (eY ^ 2 * ρp * ρq)) :
    tuckerPhi eY vp vq vpq = (1 + g0 * rp * rq) / ((1 + g0 * rp) * (1 + g0 * rq)) := by
  rw [tuckerPhi_def, hvp, hvq, hvpq]; have heY2 : eY ^ 2 ≠ 0 := pow_ne_zero 2 heY; field_simp

/-- Rank-1 factorization `Δ_{p,q} = z_p * z_q`. -/
theorem tuckerDelta_eq_mul_tuckerZ {g0 rp rq : ℝ}
    (hg0 : g0 ≠ 0) (h1g0 : 1 + g0 ≠ 0) (h1p : 1 + g0 * rp ≠ 0) (h1q : 1 + g0 * rq ≠ 0) :
    tuckerDelta g0 ((1 + g0 * rp * rq) / ((1 + g0 * rp) * (1 + g0 * rq))) =
      tuckerZ g0 rp * tuckerZ g0 rq := by
  rw [tuckerDelta_def, tuckerZ_def, tuckerZ_def]; field_simp; ring

/-- Algebraic inversion recovering `r_p = (1 + z_p) / (1 - g_0 * z_p)` from `z_p`. -/
theorem tucker_rank_from_tuckerZ {g0 rp : ℝ} (hg0 : 0 < g0) (hrp : 1 ≤ rp) :
    (1 + tuckerZ g0 rp) / (1 - g0 * tuckerZ g0 rp) = rp := by
  have h1p : 1 + g0 * rp ≠ 0 := by nlinarith
  have h1g0 : 1 + g0 ≠ 0 := by linarith
  rw [tuckerZ_def, show 1 + (rp - 1) / (1 + g0 * rp) = rp * (1 + g0) / (1 + g0 * rp) by
    field_simp; ring, show 1 - g0 * ((rp - 1) / (1 + g0 * rp)) = (1 + g0) / (1 + g0 * rp) by
    field_simp; ring]
  field_simp

/-- **Observable second-moment identifiability for `M ≥ 3`**:
for any pairwise distinct modes `p, q, s : Fin M` with `1 ≤ r p`, `2 ≤ r q`, `2 ≤ r s`,
`z_p = √(Δ_{p,q} Δ_{p,s} / Δ_{q,s})` and `(r p : ℝ) = (1 + z_p) / (1 - g_0 z_p)`. -/
theorem tucker_identifiable_of_M_ge_3 {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {N r : Fin M → ℕ}
    {G : ((q : Fin M) → Fin (r q)) → Ω → ℝ} {θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ} {μG σGSq : ℝ} {μ σSq : Fin M → ℝ}
    (hM : 3 ≤ M) (hN : ∀ m, 2 ≤ N m) (hr : ∀ m, 0 < r m)
    (hσG : 0 < σGSq) (hμG : μG ≠ 0) (hμ : ∀ m, μ m ≠ 0) (hσ : ∀ m, 0 < σSq m)
    (hobs : IsCondObsTensor P (tuckerRate G θ) Y φ)
    (hprior : IsTuckerPrior P N r G θ μG σGSq μ σSq) {C_obs : Finset (Fin M) → ℝ}
    (i₀ : TensorIndex N) (hC : ∀ S ⊂ Finset.univ,
      ∀ i j : TensorIndex N, IsExactSharing S i j → C_obs S = cov[Y i, Y j; P])
    {p q s : Fin M} (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s) (hrq : 2 ≤ r q) (hrs : 2 ≤ r s) :
    let eY := ∫ ω, Y i₀ ω ∂P
    let g0 := tuckerG0 eY (C_obs ∅)
    let Δpq := tuckerDelta g0
      (tuckerPhi eY (pureTerm C_obs {p}) (pureTerm C_obs {q}) (pureTerm C_obs {p, q}))
    let Δps := tuckerDelta g0
      (tuckerPhi eY (pureTerm C_obs {p}) (pureTerm C_obs {s}) (pureTerm C_obs {p, s}))
    let Δqs := tuckerDelta g0
      (tuckerPhi eY (pureTerm C_obs {q}) (pureTerm C_obs {s}) (pureTerm C_obs {q, s}))
    let zp := Real.sqrt (Δpq * Δps / Δqs)
    zp = tuckerZ g0 (r p : ℝ) ∧ (1 + zp) / (1 - g0 * zp) = (r p : ℝ) := by
  have hM0 : 0 < M := by omega
  have hM2 : 2 ≤ M := by omega
  let eY := ∫ ω, Y i₀ ω ∂P
  let g0_true := (σGSq / μG ^ 2) / ∏ m : Fin M, (r m : ℝ)
  have heY_sq : eY ^ 2 = μG ^ 2 * ∏ m : Fin M, ((r m : ℝ) ^ 2 * μ m ^ 2) :=
    tucker_obsMean_sq hobs hprior i₀
  have heY_ne : eY ≠ 0 := fun h0 ↦ by
    have hsq0 : eY ^ 2 = 0 := by rw [h0]; norm_num
    rw [heY_sq] at hsq0
    exact mul_ne_zero (pow_ne_zero 2 hμG) (Finset.prod_ne_zero_iff.mpr fun m _ ↦
      mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (hr m).ne')) (pow_ne_zero 2 (hμ m))) hsq0
  have hg0_pos : 0 < g0_true := div_pos (div_pos hσG (sq_pos_of_ne_zero hμG))
    (Finset.prod_pos fun m _ ↦ Nat.cast_pos.mpr (hr m))
  have hg0_eq : tuckerG0 eY (C_obs ∅) = g0_true := by
    rcases exists_pair_sharedModes hN ∅ with ⟨i1, j1, hij1⟩
    rw [tuckerG0_def, tucker_obsCov_empty_eq_g0_mul hM0 hr hμG hobs hprior i₀ hij1
      (hC ∅ (ssubset_univ_empty hM0) i1 j1 hij1)]
    have heY2 : eY ^ 2 ≠ 0 := pow_ne_zero 2 heY_ne; change g0_true * eY ^ 2 / eY ^ 2 = _; field_simp
  have hsing : ∀ m : Fin M, pureTerm C_obs {m} =
      (1 + g0_true * (r m : ℝ)) * (eY ^ 2 * (σSq m / ((r m : ℝ) * μ m ^ 2))) := fun m ↦
    tucker_obsPureTerm_singleton hM2 hN hr hμG hμ hobs hprior m i₀ fun T hT i j hij ↦
      hC T (lt_of_le_of_lt hT (ssubset_univ_singleton hM2 m)) i j hij
  have hpair : ∀ {a b : Fin M} (hab : a ≠ b), pureTerm C_obs {a, b} =
      (1 + g0_true * (r a : ℝ) * (r b : ℝ)) *
        (eY ^ 2 * (σSq a / ((r a : ℝ) * μ a ^ 2)) * (σSq b / ((r b : ℝ) * μ b ^ 2))) :=
    fun {a b} hab ↦ tucker_obsPureTerm_pair hM hN hr hμG hμ hobs hprior hab i₀ fun T hT i j hij ↦
      hC T (lt_of_le_of_lt hT (ssubset_univ_pair hM hab)) i j hij
  have hρ_ne : ∀ m : Fin M, σSq m / ((r m : ℝ) * μ m ^ 2) ≠ 0 := fun m ↦
    div_ne_zero (hσ m).ne' (mul_ne_zero (Nat.cast_ne_zero.mpr (hr m).ne') (pow_ne_zero 2 (hμ m)))
  have h1r_ne : ∀ m : Fin M, 1 + g0_true * (r m : ℝ) ≠ 0 := fun m ↦ by
    have : (0 : ℝ) ≤ (r m : ℝ) := Nat.cast_nonneg _; nlinarith
  have hΔ : ∀ {a b : Fin M} (hab : a ≠ b),
      tuckerDelta g0_true (tuckerPhi eY (pureTerm C_obs {a}) (pureTerm C_obs {b})
        (pureTerm C_obs {a, b})) = tuckerZ g0_true (r a : ℝ) * tuckerZ g0_true (r b : ℝ) :=
    fun {a b} hab ↦ by
      rw [tuckerPhi_eq heY_ne (hρ_ne a) (hρ_ne b) (h1r_ne a) (h1r_ne b)
        (hsing a) (hsing b) (hpair hab)]
      exact tuckerDelta_eq_mul_tuckerZ hg0_pos.ne' (by linarith) (h1r_ne a) (h1r_ne b)
  dsimp only; rw [hg0_eq, hΔ hpq, hΔ hps, hΔ hqs]
  have hzp_nonneg : 0 ≤ tuckerZ g0_true (r p : ℝ) := by
    rw [tuckerZ_def]; have : (1 : ℝ) ≤ (r p : ℝ) := Nat.one_le_cast.mpr (hr p)
    have : (0 : ℝ) ≤ (r p : ℝ) := Nat.cast_nonneg _; exact div_nonneg (by linarith) (by nlinarith)
  have hz_pos : ∀ {m : Fin M}, 2 ≤ r m → 0 < tuckerZ g0_true (r m : ℝ) := fun {m} hm ↦ by
    rw [tuckerZ_def]; have hm2 : (2 : ℝ) ≤ (r m : ℝ) := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ (r m : ℝ) := Nat.cast_nonneg _; exact div_pos (by linarith) (by nlinarith)
  have hsqrt : Real.sqrt (tuckerZ g0_true (r p : ℝ) * tuckerZ g0_true (r q : ℝ) *
      (tuckerZ g0_true (r p : ℝ) * tuckerZ g0_true (r s : ℝ)) /
      (tuckerZ g0_true (r q : ℝ) * tuckerZ g0_true (r s : ℝ))) = tuckerZ g0_true (r p : ℝ) := by
    have hq0 := (hz_pos hrq).ne'; have hs0 := (hz_pos hrs).ne'
    rw [show tuckerZ g0_true (r p : ℝ) * tuckerZ g0_true (r q : ℝ) *
        (tuckerZ g0_true (r p : ℝ) * tuckerZ g0_true (r s : ℝ)) /
        (tuckerZ g0_true (r q : ℝ) * tuckerZ g0_true (r s : ℝ)) =
        (tuckerZ g0_true (r p : ℝ)) ^ 2 by field_simp, Real.sqrt_sq hzp_nonneg]
  refine ⟨hsqrt, ?_⟩
  rw [hsqrt]; exact tucker_rank_from_tuckerZ hg0_pos (Nat.one_le_cast.mpr (hr p))

private lemma exists_two_distinct_ne {M : ℕ} (hM : 3 ≤ M) (p : Fin M) :
    ∃ q s : Fin M, p ≠ q ∧ p ≠ s ∧ q ≠ s := by
  have hc1 : ({p} : Finset (Fin M)).card < (Finset.univ : Finset (Fin M)).card := by simp; omega
  obtain ⟨q, -, hqp⟩ := Finset.exists_mem_notMem_of_card_lt_card hc1
  rw [Finset.mem_singleton] at hqp
  have hc2 : ({p, q} : Finset (Fin M)).card < (Finset.univ : Finset (Fin M)).card := by
    rw [Finset.card_pair (Ne.symm hqp), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hc2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  exact ⟨q, s, Ne.symm hqp, Ne.symm hs.1, Ne.symm hs.2⟩

section Uniqueness

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Ω']
  [StandardBorelSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {M : ℕ} {N r r' : Fin M → ℕ}
  {G : ((q : Fin M) → Fin (r q)) → Ω → ℝ} {θ : (p : Fin M) → (Fin (N p) × Fin (r p)) → Ω → ℝ}
  {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ} {μG σGSq : ℝ} {μ σSq : Fin M → ℝ}
  {G' : ((q : Fin M) → Fin (r' q)) → Ω' → ℝ}
  {θ' : (p : Fin M) → (Fin (N p) × Fin (r' p)) → Ω' → ℝ} {Y' : TensorIndex N → Ω' → ℝ}
  {φ' : ℝ → ℝ} {μG' σGSq' : ℝ} {μ' σSq' : Fin M → ℝ}
  (hM : 3 ≤ M) (hN : ∀ m, 2 ≤ N m) (hr : ∀ m, 2 ≤ r m) (hr' : ∀ m, 2 ≤ r' m)
  (hσG : 0 < σGSq) (hμG : μG ≠ 0) (hμσ : ∀ m, μ m ≠ 0 ∧ 0 < σSq m)
  (hσG' : 0 < σGSq') (hμG' : μG' ≠ 0) (hμσ' : ∀ m, μ' m ≠ 0 ∧ 0 < σSq' m)
  (hobs : IsCondObsTensor P (tuckerRate G θ) Y φ)
  (hprior : IsTuckerPrior P N r G θ μG σGSq μ σSq)
  (hobs' : IsCondObsTensor P' (tuckerRate G' θ') Y' φ')
  (hprior' : IsTuckerPrior P' N r' G' θ' μG' σGSq' μ' σSq')

include hM hN hr hr' hσG hμG hμσ hσG' hμG' hμσ' hobs hprior hobs' hprior'

/-- **Uniqueness of Tucker ranks from second moments (`M ≥ 3`)**:
if two order-`M` (`M ≥ 3`) Tucker models with `N ≥ 2`, `r_m, r'_m ≥ 2`, positive core/factor
variances, and nonzero means have identical `(E[Y])^2` and identical exact-sharing covariances
`C_obs S` on `S ∈ {∅, {p}, {p, q}}`, then `r = r'`. -/
theorem tucker_second_moments_uniquely_determine_ranks {C_obs C_obs' : Finset (Fin M) → ℝ}
    (i₀ i₀' : TensorIndex N)
    (hC : ∀ S ⊂ Finset.univ,
      ∀ i j : TensorIndex N, IsExactSharing S i j → C_obs S = cov[Y i, Y j; P])
    (hC' : ∀ S ⊂ Finset.univ,
      ∀ i j : TensorIndex N, IsExactSharing S i j → C_obs' S = cov[Y' i, Y' j; P'])
    (heY_eq : (∫ ω, Y i₀ ω ∂P) ^ 2 = (∫ ω', Y' i₀' ω' ∂P') ^ 2)
    (hC0 : C_obs ∅ = C_obs' ∅) (hC1 : ∀ p : Fin M, C_obs {p} = C_obs' {p})
    (hC2 : ∀ p q : Fin M, p ≠ q → C_obs {p, q} = C_obs' {p, q}) : r = r' := by
  have hpure1 : ∀ p : Fin M, pureTerm C_obs {p} = pureTerm C_obs' {p} := fun p ↦ by
    simp only [pureTerm_singleton, hC1 p, hC0]
  have hpure2 : ∀ p q : Fin M, p ≠ q → pureTerm C_obs {p, q} = pureTerm C_obs' {p, q} := by
    intro p q hpq; classical
    rw [pureTerm_pair C_obs hpq, pureTerm_pair C_obs' hpq, hC2 p q hpq, hC1 p, hC1 q, hC0]
  ext p; rcases exists_two_distinct_ne hM p with ⟨q, s, hpq, hps, hqs⟩
  have h1 := tucker_identifiable_of_M_ge_3 hM hN (fun m ↦ by have := hr m; omega) hσG hμG
    (fun m ↦ (hμσ m).1) (fun m ↦ (hμσ m).2) hobs hprior i₀ hC hpq hps hqs (hr q) (hr s)
  have h2 := tucker_identifiable_of_M_ge_3 hM hN (fun m ↦ by have := hr' m; omega) hσG' hμG'
    (fun m ↦ (hμσ' m).1) (fun m ↦ (hμσ' m).2) hobs' hprior' i₀' hC' hpq hps hqs (hr' q) (hr' s)
  have hg0 : tuckerG0 (∫ ω, Y i₀ ω ∂P) (C_obs ∅) =
      tuckerG0 (∫ ω', Y' i₀' ω' ∂P') (C_obs' ∅) := by
    rw [tuckerG0_def, tuckerG0_def, heY_eq, hC0]
  have hphi : ∀ {a b : Fin M} (hab : a ≠ b),
      tuckerPhi (∫ ω, Y i₀ ω ∂P) (pureTerm C_obs {a}) (pureTerm C_obs {b})
        (pureTerm C_obs {a, b}) =
      tuckerPhi (∫ ω', Y' i₀' ω' ∂P') (pureTerm C_obs' {a}) (pureTerm C_obs' {b})
        (pureTerm C_obs' {a, b}) := fun {a b} hab ↦ by
    rw [tuckerPhi_def, tuckerPhi_def, heY_eq, hpure1 a, hpure1 b, hpure2 a b hab]
  exact Nat.cast_injective (by rw [← h1.2, ← h2.2, hg0, hphi hpq, hphi hps, hphi hqs])

/-- Direct off-diagonal covariance uniqueness corollary: two `M ≥ 3` Tucker models with identical
`(E[Y])^2` and identical off-diagonal observable covariances `cov[Y i, Y j; P]` (`i ≠ j`)
necessarily have identical ranks `r = r'`. -/
theorem tucker_ranks_unique_of_obsCov_eq (i₀ i₀' : TensorIndex N)
    (heY_eq : (∫ ω, Y i₀ ω ∂P) ^ 2 = (∫ ω', Y' i₀' ω' ∂P') ^ 2)
    (hcov_eq : ∀ i j : TensorIndex N, i ≠ j → cov[Y i, Y j; P] = cov[Y' i, Y' j; P']) :
    r = r' := by
  classical
  let C_obs : Finset (Fin M) → ℝ := fun S ↦
    let h := exists_pair_sharedModes hN S; cov[Y h.choose, Y h.choose_spec.choose; P]
  have hC : ∀ S ⊂ Finset.univ,
      ∀ i j : TensorIndex N, IsExactSharing S i j → C_obs S = cov[Y i, Y j; P] := by
    intro S hS i j hij; let h := exists_pair_sharedModes hN S
    change cov[Y h.choose, Y h.choose_spec.choose; P] = cov[Y i, Y j; P]
    rw [tucker_obsCov_eq_of_isExactSharing hobs hprior hS h.choose_spec.choose_spec,
      tucker_obsCov_eq_of_isExactSharing hobs hprior hS hij]
  have hC' : ∀ S ⊂ Finset.univ,
      ∀ i j : TensorIndex N, IsExactSharing S i j → C_obs S = cov[Y' i, Y' j; P'] := by
    intro S hS i j hij; let h := exists_pair_sharedModes hN S
    have hne : h.choose ≠ h.choose_spec.choose :=
      ne_of_sharedModes_ssubset hS ((isExactSharing_def S _ _).mp h.choose_spec.choose_spec)
    change cov[Y h.choose, Y h.choose_spec.choose; P] = cov[Y' i, Y' j; P']
    rw [hcov_eq h.choose h.choose_spec.choose hne,
      tucker_obsCov_eq_of_isExactSharing hobs' hprior' hS h.choose_spec.choose_spec,
      tucker_obsCov_eq_of_isExactSharing hobs' hprior' hS hij]
  exact tucker_second_moments_uniquely_determine_ranks hM hN hr hr' hσG hμG hμσ
    hσG' hμG' hμσ' hobs hprior hobs' hprior' i₀ i₀' hC hC' heY_eq
    rfl (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

end Uniqueness

end RankTriangulation

end Papers.arxiv_2510_14523
