module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2501_11077.GraphStep

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Step Expectation Operators and Classical Specializations

One-step expectation operators and special-case regimes for the two duplication-divergence models
with edge deletion on `SimpleGraph (Fin n)`:

1. **Divergence product weights and one-step expectations**: independent Bernoulli(`1 - p`)
   product weights `dupDivNbrWeight` (with exact binomial subset-cardinality marginalization
   `sum_dupDivNbrWeight_of_ncard_inter`), `dupDivExpectation`, `modelAStepExpectation`, and
   `modelBStepExpectation`, together with constant, linearity, nonnegativity, and monotonicity
   laws.
2. **Classical special-case regimes and isolated-clique invariance**: specializations to standard
   duplication-divergence (`q = 1, r = 0` and `q = 1, r = 1`), Bernoulli bond percolation on a
   random recursive tree (`p = 1, q = 1`), and full-neighborhood duplication with vertex-edge
   deletion (`p = 0, r = 1` in Model B), together with isolated-clique invariance
   `IsIsolatedCliques.dupDivStepGraph_true_all` and `IsIsolatedCliques.delOnlyStepGraph`.

## Main declarations

* `Papers.«arxiv-2501.11077».dupDivNbrWeight`,
  `Papers.«arxiv-2501.11077».sum_dupDivNbrWeight_of_ncard_inter`,
  `Papers.«arxiv-2501.11077».sum_dupDivNbrWeight_ite_apply`
* `Papers.«arxiv-2501.11077».dupDivExpectation`,
  `Papers.«arxiv-2501.11077».modelAStepExpectation`,
  `Papers.«arxiv-2501.11077».modelBStepExpectation`
* `Papers.«arxiv-2501.11077».modelAStepExpectation_one_zero`,
  `Papers.«arxiv-2501.11077».modelAStepExpectation_one_one`,
  `Papers.«arxiv-2501.11077».modelAStepExpectation_percolation_rrt`,
  `Papers.«arxiv-2501.11077».modelBStepExpectation_zero_one`
* `Papers.«arxiv-2501.11077».IsIsolatedCliques`,
  `Papers.«arxiv-2501.11077».IsIsolatedCliques.dupDivStepGraph_true_all`,
  `Papers.«arxiv-2501.11077».IsIsolatedCliques.delOnlyStepGraph`

## Source correspondence

Corresponds to `arXiv:2501.11077v1` (`arxiv_main.tex`):
* `\label{sec:newmodel}` (Section 2, lines 214–234): `dupDivNbrWeight`, `dupDivExpectation`,
  `modelAStepExpectation`, and `modelBStepExpectation`.
* Remark 2.1(1)–(4) (Section 2, lines 236–246): `modelAStepExpectation_one_zero`,
  `modelAStepExpectation_one_one`, `modelAStepExpectation_percolation_rrt`,
  `modelBStepExpectation_zero_one`, `IsIsolatedCliques`,
  `IsIsolatedCliques.dupDivStepGraph_true_all`, and `IsIsolatedCliques.delOnlyStepGraph`.

-/

public section
noncomputable section

namespace Papers.arxiv_2501_11077

open Finset SimpleGraph

/-! ### 1. Divergence product weights and one-step expectation operators -/

/-- Independent Bernoulli(`1 - p`) product weight
`∏ u : Fin n, (if keepNbr u then 1 - p else p)`. -/
def dupDivNbrWeight {n : ℕ} (p : ℝ) (keepNbr : Fin n → Bool) : ℝ :=
  ∏ u : Fin n, if keepNbr u then 1 - p else p

theorem dupDivNbrWeight_def {n : ℕ} (p : ℝ) (keepNbr : Fin n → Bool) :
    dupDivNbrWeight p keepNbr = ∏ u : Fin n, if keepNbr u then 1 - p else p := by rfl

/-- Nonnegativity of `dupDivNbrWeight p keepNbr` for `p ∈ [0, 1]`. -/
theorem dupDivNbrWeight_nonneg {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (keepNbr : Fin n → Bool) : 0 ≤ dupDivNbrWeight p keepNbr := by
  rw [dupDivNbrWeight_def]
  refine Finset.prod_induction _ (0 ≤ ·) (fun _ _ ↦ mul_nonneg) zero_le_one fun u _ ↦ ?_
  cases keepNbr u <;> simp <;> linarith

@[simp] theorem sum_dupDivNbrWeight {n : ℕ} (p : ℝ) :
    ∑ keepNbr : Fin n → Bool, dupDivNbrWeight p keepNbr = 1 := by
  simp_rw [dupDivNbrWeight_def]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ if b then 1 - p else p)]; simp

@[simp] theorem dupDivNbrWeight_zero {n : ℕ} (keepNbr : Fin n → Bool) :
    dupDivNbrWeight 0 keepNbr = if keepNbr = fun _ ↦ true then 1 else 0 := by
  split_ifs with h
  · subst h; simp [dupDivNbrWeight_def]
  · rw [dupDivNbrWeight_def]
    have hex : ∃ u : Fin n, keepNbr u = false := by
      by_contra! hall; exact h (funext fun u ↦ Bool.eq_true_of_not_eq_false (hall u))
    obtain ⟨u, hu⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])

@[simp] theorem dupDivNbrWeight_one {n : ℕ} (keepNbr : Fin n → Bool) :
    dupDivNbrWeight 1 keepNbr = if keepNbr = fun _ ↦ false then 1 else 0 := by
  split_ifs with h
  · subst h; simp [dupDivNbrWeight_def]
  · rw [dupDivNbrWeight_def]
    have hex : ∃ u : Fin n, keepNbr u = true := by
      by_contra! hall; exact h (funext fun u ↦ Bool.eq_false_iff.mpr (hall u))
    obtain ⟨u, hu⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])

private lemma prod_ite_mem_eq_pow {n : ℕ} (p : ℝ) {B T : Finset (Fin n)} (hsub : T ⊆ B) :
    (∏ u ∈ B, if u ∈ T then 1 - p else p) = (1 - p) ^ #T * p ^ (#B - #T) := by
  rw [← Finset.prod_sdiff hsub]
  have h1 : (∏ u ∈ T, if u ∈ T then 1 - p else p) = (1 - p) ^ #T :=
    (Finset.prod_congr rfl fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu h).trans
      (Finset.prod_const (1 - p))
  have h2 : (∏ u ∈ B \ T, if u ∈ T then 1 - p else p) = p ^ (#B - #T) :=
    (Finset.prod_congr rfl fun u hu ↦ ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.mem_sdiff.mp hu).2).trans
      ((Finset.prod_const p).trans (by rw [Finset.card_sdiff_of_subset hsub]))
  rw [h1, h2, mul_comm]

/-- Exact binomial distribution of `{u ∈ S | keepNbr u = true}.ncard` under
`dupDivNbrWeight p`. -/
theorem sum_dupDivNbrWeight_of_ncard_inter {n : ℕ} (p : ℝ) (S : Set (Fin n)) (g : ℕ → ℝ) :
    ∑ keepNbr : Fin n → Bool,
        dupDivNbrWeight p keepNbr * g {u : Fin n | u ∈ S ∧ keepNbr u = true}.ncard =
      ∑ k ∈ Finset.range (S.ncard + 1),
        (Nat.choose S.ncard k : ℝ) * (1 - p) ^ k * p ^ (S.ncard - k) * g k := by
  classical
  let A : Finset (Fin n) := S.toFinset
  have hAncard : S.ncard = #A := Set.ncard_eq_toFinset_card' S
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun f ↦ Finset.univ.filter fun u ↦ f u = true
      invFun := fun U u ↦ decide (u ∈ U)
      left_inv := fun f ↦ funext fun u ↦ by simp
      right_inv := fun U ↦ by ext u; simp }
  rw [Fintype.sum_equiv e _ (fun U : Finset (Fin n) ↦
    (∏ u : Fin n, if u ∈ U then 1 - p else p) * g #(U ∩ A))]
  · have hbij :
        ∑ U : Finset (Fin n), (∏ u : Fin n, if u ∈ U then 1 - p else p) * g #(U ∩ A) =
          ∑ T ∈ A.powerset, ∑ R ∈ Aᶜ.powerset,
            ((∏ u ∈ A, if u ∈ T then 1 - p else p) * g #T) *
              (∏ u ∈ Aᶜ, if u ∈ R then 1 - p else p) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun U _ ↦ (U ∩ A, U ∩ Aᶜ)) (fun _ _ ↦ ?_) (fun _ _ _ _ h ↦ ?_)
        (fun ⟨T, R⟩ hTR ↦ ?_) (fun U _ ↦ ?_)
      · simp only [Finset.mem_product, Finset.mem_powerset]
        exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
      · simp only [Prod.mk.injEq] at h; ext u
        by_cases hu : u ∈ A <;> [simpa [hu] using Finset.ext_iff.mp h.1 u;
          simpa [hu] using Finset.ext_iff.mp h.2 u]
      · simp only [Finset.mem_product, Finset.mem_powerset] at hTR
        refine ⟨T ∪ R, Finset.mem_univ _, Prod.ext ?_ ?_⟩ <;> ext u
        · simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h1, hA⟩ ↦ h1.resolve_right fun hR ↦ Finset.mem_compl.mp (hTR.2 hR) hA,
            fun hT ↦ ⟨Or.inl hT, hTR.1 hT⟩⟩
        · simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
          exact ⟨fun ⟨h1, hnA⟩ ↦ h1.resolve_left fun hT ↦ hnA (hTR.1 hT),
            fun hR ↦ ⟨Or.inr hR, Finset.mem_compl.mp (hTR.2 hR)⟩⟩
      · have hsdiff : Finset.univ \ A = Aᶜ := by ext u; simp
        have hsplit : (∏ u : Fin n, if u ∈ U then 1 - p else p) =
            (∏ u ∈ A, if u ∈ U ∩ A then 1 - p else p) *
              (∏ u ∈ Aᶜ, if u ∈ U ∩ Aᶜ then 1 - p else p) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]; congr 1
          · exact Finset.prod_congr rfl fun u hu ↦ by simp [hu]
          · refine Finset.prod_congr hsdiff fun u hu ↦ ?_
            have hu' : u ∈ Aᶜ := hsdiff ▸ hu; simp [hu']
        rw [hsplit]; ring
    rw [hbij]
    have hRsum : ∑ R ∈ Aᶜ.powerset, (∏ u ∈ Aᶜ, if u ∈ R then 1 - p else p) = 1 := by
      have hprod := (Finset.prod_add (fun _ : Fin n ↦ 1 - p) (fun _ : Fin n ↦ p) Aᶜ).symm
      simp only [sub_add_cancel, Finset.prod_const_one, Finset.prod_const] at hprod
      refine (Finset.sum_congr rfl fun R hR ↦ ?_).trans hprod
      have hsub := Finset.mem_powerset.mp hR
      rw [prod_ite_mem_eq_pow p hsub, Finset.card_sdiff_of_subset hsub]
    have hsimpT : ∀ T ∈ A.powerset,
        (∑ R ∈ Aᶜ.powerset, ((∏ u ∈ A, if u ∈ T then 1 - p else p) * g #T) *
          (∏ u ∈ Aᶜ, if u ∈ R then 1 - p else p)) = (1 - p) ^ #T * p ^ (#A - #T) * g #T := by
      intro T hT
      rw [← Finset.mul_sum, hRsum, mul_one, prod_ite_mem_eq_pow p (Finset.mem_powerset.mp hT)]
    rw [Finset.sum_congr rfl hsimpT, hAncard,
      Finset.sum_powerset_apply_card (fun k ↦ (1 - p) ^ k * p ^ (#A - k) * g k)]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [nsmul_eq_mul]; ring
  · intro keepNbr
    have hcard : {u : Fin n | u ∈ S ∧ keepNbr u = true}.ncard = #(e keepNbr ∩ A) := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext u; simp [e, A, and_comm]
    rw [hcard, dupDivNbrWeight_def]; congr 1
    exact Finset.prod_congr rfl fun u _ ↦ by simp [e]

/-- Marginal expectation of a single coordinate indicator `keepNbr u` under
`dupDivNbrWeight p`. -/
theorem sum_dupDivNbrWeight_ite_apply {n : ℕ} (p : ℝ) (u : Fin n) :
    ∑ keepNbr : Fin n → Bool,
        dupDivNbrWeight p keepNbr * (if keepNbr u = true then 1 else 0) = 1 - p := by
  have h := sum_dupDivNbrWeight_of_ncard_inter p {u} (fun k ↦ (k : ℝ))
  have hcard (keepNbr : Fin n → Bool) :
      ({x : Fin n | x ∈ ({u} : Set (Fin n)) ∧ keepNbr x = true}.ncard : ℝ) =
        if keepNbr u = true then 1 else 0 := by
    by_cases hu : keepNbr u = true
    · have hs : {x : Fin n | x ∈ ({u} : Set (Fin n)) ∧ keepNbr x = true} = {u} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_left_iff_imp]
        rintro rfl; exact hu
      rw [hs]; simp [hu]
    · have hs : {x : Fin n | x ∈ ({u} : Set (Fin n)) ∧ keepNbr x = true} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]; rintro rfl; exact hu
      rw [hs]; simp [hu]
  simp_rw [hcard] at h
  rw [h, Set.ncard_singleton, Finset.sum_range_succ, Finset.sum_range_one]; norm_num

/-- One-step expectation operator for a duplication-divergence transition from `G`. -/
def dupDivExpectation {n : ℕ} (p r : ℝ) (G : SimpleGraph (Fin n))
    (f : SimpleGraph (Fin (n + 1)) → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ v : Fin n, ∑ b : Bool, (if b then r else 1 - r) *
    ∑ keepNbr : Fin n → Bool, dupDivNbrWeight p keepNbr * f (dupDivStepGraph G v b keepNbr)

theorem dupDivExpectation_def {n : ℕ} (p r : ℝ) (G : SimpleGraph (Fin n))
    (f : SimpleGraph (Fin (n + 1)) → ℝ) :
    dupDivExpectation p r G f =
      (n : ℝ)⁻¹ * ∑ v : Fin n, ∑ b : Bool, (if b then r else 1 - r) *
        ∑ keepNbr : Fin n → Bool,
          dupDivNbrWeight p keepNbr * f (dupDivStepGraph G v b keepNbr) := by rfl

/-- One-step expectation operator for Model A from `G` with parameters `(p, q, r)`. -/
def modelAStepExpectation {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n))
    (f : SimpleGraph (Fin (n + 1)) → ℝ) : ℝ :=
  q * dupDivExpectation p r G f + (1 - q) * ((n : ℝ)⁻¹ * ∑ v : Fin n, f (delAddStepGraph G v))

theorem modelAStepExpectation_def {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n))
    (f : SimpleGraph (Fin (n + 1)) → ℝ) :
    modelAStepExpectation p q r G f =
      q * dupDivExpectation p r G f +
        (1 - q) * ((n : ℝ)⁻¹ * ∑ v : Fin n, f (delAddStepGraph G v)) := by rfl

/-- One-step expectation operator for Model B from `G` with parameters `(p, q, r)`. -/
def modelBStepExpectation {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n))
    (fDup : SimpleGraph (Fin (n + 1)) → ℝ) (fDel : SimpleGraph (Fin n) → ℝ) : ℝ :=
  q * dupDivExpectation p r G fDup +
    (1 - q) * ((n : ℝ)⁻¹ * ∑ v : Fin n, fDel (delOnlyStepGraph G v))

theorem modelBStepExpectation_def {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n))
    (fDup : SimpleGraph (Fin (n + 1)) → ℝ) (fDel : SimpleGraph (Fin n) → ℝ) :
    modelBStepExpectation p q r G fDup fDel =
      q * dupDivExpectation p r G fDup +
        (1 - q) * ((n : ℝ)⁻¹ * ∑ v : Fin n, fDel (delOnlyStepGraph G v)) := by rfl

@[simp] theorem dupDivExpectation_zero {n : ℕ} (p r : ℝ) (G : SimpleGraph (Fin n)) :
    dupDivExpectation p r G (fun _ ↦ 0) = 0 := by simp [dupDivExpectation_def]

@[simp] theorem modelAStepExpectation_zero {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n)) :
    modelAStepExpectation p q r G (fun _ ↦ 0) = 0 := by simp [modelAStepExpectation_def]

@[simp] theorem modelBStepExpectation_zero {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n)) :
    modelBStepExpectation p q r G (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  simp [modelBStepExpectation_def]

/-- `dupDivExpectation` evaluates to `c` on `fun _ ↦ c` whenever `0 < n`. -/
@[simp] theorem dupDivExpectation_const {n : ℕ} (hn : 0 < n) (p r : ℝ) (G : SimpleGraph (Fin n))
    (c : ℝ) : dupDivExpectation p r G (fun _ ↦ c) = c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [dupDivExpectation_def]
  simp_rw [← Finset.sum_mul, sum_dupDivNbrWeight, one_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn']
  rw [Fintype.sum_bool]; norm_num

/-- `modelAStepExpectation` evaluates to `c` on `fun _ ↦ c` whenever `0 < n`. -/
@[simp] theorem modelAStepExpectation_const {n : ℕ} (hn : 0 < n) (p q r : ℝ)
    (G : SimpleGraph (Fin n)) (c : ℝ) : modelAStepExpectation p q r G (fun _ ↦ c) = c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [modelAStepExpectation_def, dupDivExpectation_const hn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn']; ring

/-- `modelBStepExpectation` evaluates to `c` on `(fun _ ↦ c, fun _ ↦ c)` whenever `0 < n`. -/
@[simp] theorem modelBStepExpectation_const {n : ℕ} (hn : 0 < n) (p q r : ℝ)
    (G : SimpleGraph (Fin n)) (c : ℝ) :
    modelBStepExpectation p q r G (fun _ ↦ c) (fun _ ↦ c) = c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [modelBStepExpectation_def, dupDivExpectation_const hn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn']; ring

/-- Additivity of `dupDivExpectation`. -/
theorem dupDivExpectation_add {n : ℕ} (p r : ℝ) (G : SimpleGraph (Fin n))
    (f g : SimpleGraph (Fin (n + 1)) → ℝ) :
    dupDivExpectation p r G (fun H ↦ f H + g H) =
      dupDivExpectation p r G f + dupDivExpectation p r G g := by
  simp only [dupDivExpectation_def, mul_add, Finset.sum_add_distrib]

/-- Scalar-multiplication linearity of `dupDivExpectation`. -/
theorem dupDivExpectation_const_mul {n : ℕ} (p r : ℝ) (G : SimpleGraph (Fin n)) (c : ℝ)
    (f : SimpleGraph (Fin (n + 1)) → ℝ) :
    dupDivExpectation p r G (fun H ↦ c * f H) = c * dupDivExpectation p r G f := by
  rw [dupDivExpectation_def, dupDivExpectation_def]
  have hinner (v : Fin n) (b : Bool) :
      (∑ keepNbr : Fin n → Bool,
          dupDivNbrWeight p keepNbr * (c * f (dupDivStepGraph G v b keepNbr))) =
        c * ∑ keepNbr : Fin n → Bool,
          dupDivNbrWeight p keepNbr * f (dupDivStepGraph G v b keepNbr) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hinner]
  have hmid (v : Fin n) :
      (∑ b : Bool, (if b = true then r else 1 - r) *
        (c * ∑ keepNbr : Fin n → Bool,
          dupDivNbrWeight p keepNbr * f (dupDivStepGraph G v b keepNbr))) =
        c * ∑ b : Bool, (if b = true then r else 1 - r) *
          ∑ keepNbr : Fin n → Bool,
            dupDivNbrWeight p keepNbr * f (dupDivStepGraph G v b keepNbr) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hmid, ← Finset.mul_sum]; ring

/-- Subtraction linearity of `dupDivExpectation`. -/
theorem dupDivExpectation_sub {n : ℕ} (p r : ℝ) (G : SimpleGraph (Fin n))
    (f g : SimpleGraph (Fin (n + 1)) → ℝ) :
    dupDivExpectation p r G (fun H ↦ f H - g H) =
      dupDivExpectation p r G f - dupDivExpectation p r G g := by
  simp_rw [sub_eq_add_neg, dupDivExpectation_add, ← neg_one_mul (g _),
    dupDivExpectation_const_mul]; ring

/-- Additivity of `modelAStepExpectation`. -/
theorem modelAStepExpectation_add {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n))
    (f g : SimpleGraph (Fin (n + 1)) → ℝ) :
    modelAStepExpectation p q r G (fun H ↦ f H + g H) =
      modelAStepExpectation p q r G f + modelAStepExpectation p q r G g := by
  rw [modelAStepExpectation_def, dupDivExpectation_add, Finset.sum_add_distrib]
  simp only [modelAStepExpectation_def]; ring

/-- Scalar-multiplication linearity of `modelAStepExpectation`. -/
theorem modelAStepExpectation_const_mul {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n)) (c : ℝ)
    (f : SimpleGraph (Fin (n + 1)) → ℝ) :
    modelAStepExpectation p q r G (fun H ↦ c * f H) =
      c * modelAStepExpectation p q r G f := by
  rw [modelAStepExpectation_def, dupDivExpectation_const_mul, ← Finset.mul_sum,
    modelAStepExpectation_def]; ring

/-- Subtraction linearity of `modelAStepExpectation`. -/
theorem modelAStepExpectation_sub {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n))
    (f g : SimpleGraph (Fin (n + 1)) → ℝ) :
    modelAStepExpectation p q r G (fun H ↦ f H - g H) =
      modelAStepExpectation p q r G f - modelAStepExpectation p q r G g := by
  simp_rw [sub_eq_add_neg, modelAStepExpectation_add, ← neg_one_mul (g _),
    modelAStepExpectation_const_mul]; ring

/-- Additivity of `modelBStepExpectation`. -/
theorem modelBStepExpectation_add {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n))
    (fDup gDup : SimpleGraph (Fin (n + 1)) → ℝ) (fDel gDel : SimpleGraph (Fin n) → ℝ) :
    modelBStepExpectation p q r G (fun H ↦ fDup H + gDup H) (fun H ↦ fDel H + gDel H) =
      modelBStepExpectation p q r G fDup fDel +
        modelBStepExpectation p q r G gDup gDel := by
  rw [modelBStepExpectation_def, dupDivExpectation_add, Finset.sum_add_distrib]
  simp only [modelBStepExpectation_def]; ring

/-- Scalar-multiplication linearity of `modelBStepExpectation`. -/
theorem modelBStepExpectation_const_mul {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n)) (c : ℝ)
    (fDup : SimpleGraph (Fin (n + 1)) → ℝ) (fDel : SimpleGraph (Fin n) → ℝ) :
    modelBStepExpectation p q r G (fun H ↦ c * fDup H) (fun H ↦ c * fDel H) =
      c * modelBStepExpectation p q r G fDup fDel := by
  rw [modelBStepExpectation_def, dupDivExpectation_const_mul, ← Finset.mul_sum,
    modelBStepExpectation_def]; ring

/-- Subtraction linearity of `modelBStepExpectation`. -/
theorem modelBStepExpectation_sub {n : ℕ} (p q r : ℝ) (G : SimpleGraph (Fin n))
    (fDup gDup : SimpleGraph (Fin (n + 1)) → ℝ) (fDel gDel : SimpleGraph (Fin n) → ℝ) :
    modelBStepExpectation p q r G (fun H ↦ fDup H - gDup H) (fun H ↦ fDel H - gDel H) =
      modelBStepExpectation p q r G fDup fDel -
        modelBStepExpectation p q r G gDup gDel := by
  simp_rw [sub_eq_add_neg, modelBStepExpectation_add, ← neg_one_mul (gDup _),
    ← neg_one_mul (gDel _), modelBStepExpectation_const_mul]; ring

/-- Nonnegativity of `dupDivExpectation` for `p, r ∈ [0, 1]`. -/
theorem dupDivExpectation_nonneg {n : ℕ} {p r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n))
    {f : SimpleGraph (Fin (n + 1)) → ℝ} (hf : ∀ H, 0 ≤ f H) :
    0 ≤ dupDivExpectation p r G f := by
  rw [dupDivExpectation_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun b _ ↦ ?_)
  refine mul_nonneg (by cases b <;> simp <;> linarith) (Finset.sum_nonneg fun keepNbr _ ↦ ?_)
  exact mul_nonneg (dupDivNbrWeight_nonneg hp₀ hp₁ keepNbr) (hf _)

/-- Monotonicity of `dupDivExpectation` for `p, r ∈ [0, 1]`. -/
theorem dupDivExpectation_mono {n : ℕ} {p r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n))
    {f g : SimpleGraph (Fin (n + 1)) → ℝ} (hfg : ∀ H, f H ≤ g H) :
    dupDivExpectation p r G f ≤ dupDivExpectation p r G g := by
  have := dupDivExpectation_nonneg hp₀ hp₁ hr₀ hr₁ G (f := fun H ↦ g H - f H)
    (fun H ↦ sub_nonneg.mpr (hfg H))
  rw [dupDivExpectation_sub] at this; linarith

/-- Nonnegativity of `modelAStepExpectation` for `p, q, r ∈ [0, 1]`. -/
theorem modelAStepExpectation_nonneg {n : ℕ} {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n))
    {f : SimpleGraph (Fin (n + 1)) → ℝ} (hf : ∀ H, 0 ≤ f H) :
    0 ≤ modelAStepExpectation p q r G f := by
  rw [modelAStepExpectation_def]
  refine add_nonneg (mul_nonneg hq₀ (dupDivExpectation_nonneg hp₀ hp₁ hr₀ hr₁ G hf)) ?_
  exact mul_nonneg (by linarith) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hf _))

/-- Monotonicity of `modelAStepExpectation` for `p, q, r ∈ [0, 1]`. -/
theorem modelAStepExpectation_mono {n : ℕ} {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n))
    {f g : SimpleGraph (Fin (n + 1)) → ℝ} (hfg : ∀ H, f H ≤ g H) :
    modelAStepExpectation p q r G f ≤ modelAStepExpectation p q r G g := by
  have := modelAStepExpectation_nonneg hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ G (f := fun H ↦ g H - f H)
    (fun H ↦ sub_nonneg.mpr (hfg H))
  rw [modelAStepExpectation_sub] at this; linarith

/-- Nonnegativity of `modelBStepExpectation` for `p, q, r ∈ [0, 1]`. -/
theorem modelBStepExpectation_nonneg {n : ℕ} {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n))
    {fDup : SimpleGraph (Fin (n + 1)) → ℝ} {fDel : SimpleGraph (Fin n) → ℝ}
    (hfDup : ∀ H, 0 ≤ fDup H) (hfDel : ∀ H, 0 ≤ fDel H) :
    0 ≤ modelBStepExpectation p q r G fDup fDel := by
  rw [modelBStepExpectation_def]
  refine add_nonneg (mul_nonneg hq₀ (dupDivExpectation_nonneg hp₀ hp₁ hr₀ hr₁ G hfDup)) ?_
  exact mul_nonneg (by linarith)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hfDel _))

/-- Monotonicity of `modelBStepExpectation` for `p, q, r ∈ [0, 1]`. -/
theorem modelBStepExpectation_mono {n : ℕ} {p q r : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (G : SimpleGraph (Fin n))
    {fDup gDup : SimpleGraph (Fin (n + 1)) → ℝ} {fDel gDel : SimpleGraph (Fin n) → ℝ}
    (hDup : ∀ H, fDup H ≤ gDup H) (hDel : ∀ H, fDel H ≤ gDel H) :
    modelBStepExpectation p q r G fDup fDel ≤ modelBStepExpectation p q r G gDup gDel := by
  rw [modelBStepExpectation_def, modelBStepExpectation_def]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (dupDivExpectation_mono hp₀ hp₁ hr₀ hr₁ G hDup) hq₀) ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ ↦ hDel _) (by positivity)) (by linarith)

@[simp] theorem modelAStepExpectation_zero_q {n : ℕ} (p r : ℝ) (G : SimpleGraph (Fin n))
    (f : SimpleGraph (Fin (n + 1)) → ℝ) :
    modelAStepExpectation p 0 r G f = (n : ℝ)⁻¹ * ∑ v : Fin n, f (delAddStepGraph G v) := by
  simp [modelAStepExpectation_def]

@[simp] theorem modelAStepExpectation_one_q {n : ℕ} (p r : ℝ) (G : SimpleGraph (Fin n))
    (f : SimpleGraph (Fin (n + 1)) → ℝ) :
    modelAStepExpectation p 1 r G f = dupDivExpectation p r G f := by
  simp [modelAStepExpectation_def]

@[simp] theorem modelBStepExpectation_zero_q {n : ℕ} (p r : ℝ) (G : SimpleGraph (Fin n))
    (fDup : SimpleGraph (Fin (n + 1)) → ℝ) (fDel : SimpleGraph (Fin n) → ℝ) :
    modelBStepExpectation p 0 r G fDup fDel =
      (n : ℝ)⁻¹ * ∑ v : Fin n, fDel (delOnlyStepGraph G v) := by
  simp [modelBStepExpectation_def]

@[simp] theorem modelBStepExpectation_one_q {n : ℕ} (p r : ℝ) (G : SimpleGraph (Fin n))
    (fDup : SimpleGraph (Fin (n + 1)) → ℝ) (fDel : SimpleGraph (Fin n) → ℝ) :
    modelBStepExpectation p 1 r G fDup fDel = dupDivExpectation p r G fDup := by
  simp [modelBStepExpectation_def]

/-! ### 2. Classical special-case regimes and isolated-clique invariance -/

/-- Pure duplication-divergence without parent-child edges (`q = 1, r = 0`). -/
theorem modelAStepExpectation_one_zero {n : ℕ} (p : ℝ) (G : SimpleGraph (Fin n))
    (f : SimpleGraph (Fin (n + 1)) → ℝ) :
    modelAStepExpectation p 1 0 G f =
      (n : ℝ)⁻¹ * ∑ v : Fin n, ∑ keepNbr : Fin n → Bool,
        dupDivNbrWeight p keepNbr * f (dupDivStepGraph G v false keepNbr) := by
  simp [dupDivExpectation_def]

/-- Pure duplication-divergence with mandatory parent-child edges (`q = 1, r = 1`). -/
theorem modelAStepExpectation_one_one {n : ℕ} (p : ℝ) (G : SimpleGraph (Fin n))
    (f : SimpleGraph (Fin (n + 1)) → ℝ) :
    modelAStepExpectation p 1 1 G f =
      (n : ℝ)⁻¹ * ∑ v : Fin n, ∑ keepNbr : Fin n → Bool,
        dupDivNbrWeight p keepNbr * f (dupDivStepGraph G v true keepNbr) := by
  simp [dupDivExpectation_def]

/-- Bernoulli(`r`) bond percolation on a random recursive tree (`p = 1, q = 1`). -/
theorem modelAStepExpectation_percolation_rrt {n : ℕ} (r : ℝ) (G : SimpleGraph (Fin n))
    (f : SimpleGraph (Fin (n + 1)) → ℝ) :
    modelAStepExpectation 1 1 r G f =
      (n : ℝ)⁻¹ * ∑ v : Fin n,
        (r * f (dupDivStepGraph G v true (fun _ ↦ false)) +
          (1 - r) * f (dupDivStepGraph G v false (fun _ ↦ false))) := by
  simp only [modelAStepExpectation_one_q, dupDivExpectation_def, dupDivNbrWeight_one, ite_mul,
    one_mul, zero_mul, Fintype.sum_bool]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_ite_eq']

/-- Full-neighborhood duplication with vertex-edge deletion (`p = 0, r = 1` in Model B). -/
theorem modelBStepExpectation_zero_one {n : ℕ} (q : ℝ) (G : SimpleGraph (Fin n))
    (fDup : SimpleGraph (Fin (n + 1)) → ℝ) (fDel : SimpleGraph (Fin n) → ℝ) :
    modelBStepExpectation 0 q 1 G fDup fDel =
      q * ((n : ℝ)⁻¹ * ∑ v : Fin n, fDup (dupDivStepGraph G v true (fun _ ↦ true))) +
        (1 - q) * ((n : ℝ)⁻¹ * ∑ v : Fin n, fDel (delOnlyStepGraph G v)) := by
  rw [modelBStepExpectation_def]; congr 2
  simp only [dupDivExpectation_def, dupDivNbrWeight_zero, ite_mul, one_mul, zero_mul,
    Fintype.sum_bool]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_ite_eq']

/-- A simple graph consists of isolated cliques if adjacency is transitive across distinct
vertices: whenever `x` is adjacent to `y` and `y` is adjacent to `z` with `x ≠ z`, `x` is
adjacent to `z`. -/
def IsIsolatedCliques {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃x y z : Fin n⦄, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z

theorem IsIsolatedCliques_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsIsolatedCliques G = ∀ ⦃x y z : Fin n⦄, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z := by
  rfl

theorem isIsolatedCliques_iff {n : ℕ} {G : SimpleGraph (Fin n)} :
    IsIsolatedCliques G ↔ ∀ ⦃x y z : Fin n⦄, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z := by
  rfl

/-- `IsIsolatedCliques G` holds if and only if reflexive-adjacency `x = y ∨ G.Adj x y` is an
equivalence relation on `Fin n`. -/
theorem isIsolatedCliques_iff_equivalence {n : ℕ} {G : SimpleGraph (Fin n)} :
    IsIsolatedCliques G ↔ Equivalence (fun x y : Fin n ↦ x = y ∨ G.Adj x y) := by
  refine ⟨fun hG ↦ ⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩, fun heq x y z hxy hyz hxz ↦
    (heq.trans (Or.inr hxy) (Or.inr hyz)).resolve_left hxz⟩
  · intro x y h
    rcases h with rfl | hxy
    · exact Or.inl rfl
    · exact Or.inr hxy.symm
  · intro x y z h₁ h₂
    rcases h₁ with rfl | hxy
    · exact h₂
    · rcases h₂ with rfl | hyz
      · exact Or.inr hxy
      · by_cases hxz : x = z
        · exact Or.inl hxz
        · exact Or.inr (hG hxy hyz hxz)

@[simp] theorem isIsolatedCliques_bot (n : ℕ) :
    IsIsolatedCliques (⊥ : SimpleGraph (Fin n)) := by
  intro _ _ _ hxy; simp at hxy

@[simp] theorem isIsolatedCliques_top (n : ℕ) :
    IsIsolatedCliques (⊤ : SimpleGraph (Fin n)) := by
  intro _ _ _ _ _ hxz; simp [hxz]

@[simp] theorem isIsolatedCliques_castFinGraph {m n : ℕ} (h : m = n)
    (G : SimpleGraph (Fin m)) :
    IsIsolatedCliques (castFinGraph h G) ↔ IsIsolatedCliques G := by
  cases h; rw [castFinGraph_rfl]

/-- Full-neighborhood duplication with mandatory parent-child edge (`p = 0, r = 1`, i.e.
`keepParent = true` and `keepNbr = fun _ ↦ true`) preserves isolated cliques, adjoining the new
vertex to the clique of `v`. -/
theorem IsIsolatedCliques.dupDivStepGraph_true_all {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIsolatedCliques G) (v : Fin n) :
    IsIsolatedCliques (dupDivStepGraph G v true (fun _ ↦ true)) := by
  let H := dupDivStepGraph G v true (fun _ ↦ true)
  let π : Fin (n + 1) → Fin n := Fin.lastCases v id
  have hrel (a b : Fin (n + 1)) : (a = b ∨ H.Adj a b) ↔ (π a = π b ∨ G.Adj (π a) (π b)) := by
    refine Fin.lastCases ?_ (fun x ↦ ?_) a <;> refine Fin.lastCases ?_ (fun y ↦ ?_) b
    · simp [π]
    · have hne : Fin.last n ≠ Fin.castSucc y := (Fin.castSucc_ne_last y).symm
      simp [H, π, hne, eq_comm]
    · simp [H, π, Fin.castSucc_ne_last, G.adj_comm]
    · simp [H, π, Fin.castSucc_inj]
  have heq := isIsolatedCliques_iff_equivalence.mp hG
  exact isIsolatedCliques_iff_equivalence.mpr
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ (hrel _ _).mpr (heq.symm ((hrel _ _).mp h)),
     fun h₁ h₂ ↦ (hrel _ _).mpr (heq.trans ((hrel _ _).mp h₁) ((hrel _ _).mp h₂))⟩

/-- Generalization of `IsIsolatedCliques.dupDivStepGraph_true_all` when `keepNbr u = true` holds
on all neighbors of `v`. -/
theorem IsIsolatedCliques.dupDivStepGraph_true_of_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIsolatedCliques G) (v : Fin n) {keepNbr : Fin n → Bool}
    (hkeep : ∀ u, G.Adj v u → keepNbr u = true) :
    IsIsolatedCliques (dupDivStepGraph G v true keepNbr) := by
  rw [dupDivStepGraph_congr G v true (keepNbr₂ := fun _ ↦ true) fun u hu ↦ hkeep u hu]
  exact hG.dupDivStepGraph_true_all v

/-- Vertex-edge deletion `delOnlyStepGraph G v` preserves isolated cliques, isolating `v` from
its former clique. -/
theorem IsIsolatedCliques.delOnlyStepGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIsolatedCliques G) (v : Fin n) :
    IsIsolatedCliques (delOnlyStepGraph G v) := by
  intro x y z hxy hyz hxz
  rw [delOnlyStepGraph_adj] at hxy hyz ⊢
  exact ⟨hG hxy.1 hyz.1 hxz, hxy.2.1, hyz.2.2⟩

/-- Deletion-and-addition `delAddStepGraph G v` also preserves isolated cliques. -/
theorem IsIsolatedCliques.delAddStepGraph {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsIsolatedCliques G) (v : Fin n) :
    IsIsolatedCliques (delAddStepGraph G v) := by
  intro a b c
  refine Fin.lastCases ?_ (fun x ↦ ?_) a
  · intro hab; exact absurd hab (delAddStepGraph_adj_last_left G v b)
  · refine Fin.lastCases ?_ (fun y ↦ ?_) b
    · intro hab; exact absurd hab (delAddStepGraph_adj_last_right G v _)
    · refine Fin.lastCases ?_ (fun z ↦ ?_) c
      · intro _ hbc; exact absurd hbc (delAddStepGraph_adj_last_right G v _)
      · intro hab hbc hac
        rw [delAddStepGraph_adj_castSucc_castSucc] at hab hbc ⊢
        exact ⟨hG hab.1 hbc.1 fun hxz ↦ hac (by rw [hxz]), hab.2.1, hbc.2.2⟩

end Papers.arxiv_2501_11077
