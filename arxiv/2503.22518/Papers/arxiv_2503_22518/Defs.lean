module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Rik
   Versendaal, "A limit theorem for the total progeny distribution of multi-type branching
   processes", arXiv:2503.22518, https://arxiv.org/abs/2503.22518v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.MultitypeSubstitution
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Definitions, Generating Functions, Rate Function, and Assumptions (`arXiv:2503.22518`)

Core definitions for the total progeny asymptotics of discrete-time multi-type Galton–Watson
branching processes in Section 2 of Hoogendijk, Kryven, and Versendaal (`arXiv:2503.22518`):
independent product offspring distributions on `Fin m → ℕ`, multivariate probability and moment
generating functions with their coordinate-wise product factorizations, the canonical multi-type
branching process and total progeny distribution, the large-deviation rate function `Γ(ρ)` on
the probability simplex `Convexity.StdSimplex ℝ (Fin m)`, the sequence and offspring assumptions,
and a concrete `m = 2` Poisson-type non-vacuity witness.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_22518.totalSize`, `Papers.arxiv_2503_22518.offspringVecPMF`,
  `Papers.arxiv_2503_22518.offspringPGF`, `Papers.arxiv_2503_22518.offspringPGF_eq_prod`,
  `Papers.arxiv_2503_22518.marginalMGF`, `Papers.arxiv_2503_22518.offspringMGF`,
  `Papers.arxiv_2503_22518.offspringMGF_eq_prod`.
- `Papers.arxiv_2503_22518.branchingMeasure`, `Papers.arxiv_2503_22518.branchingProcess`,
  `Papers.arxiv_2503_22518.totalProgenyAtRootEvent`,
  `Papers.arxiv_2503_22518.mem_totalProgenyAtRootEvent_iff`,
  `Papers.arxiv_2503_22518.totalProgenyProbAtRoot`,
  `Papers.arxiv_2503_22518.totalProgenyProb`,
  `Papers.arxiv_2503_22518.totalProgenyPGF`.
- `Papers.arxiv_2503_22518.rateFunction`,
  `Papers.arxiv_2503_22518.SequenceAssumption`,
  `Papers.arxiv_2503_22518.OffspringAssumption`,
  `Papers.arxiv_2503_22518.StrongOffspringAssumption`,
  `Papers.arxiv_2503_22518.exists_nondegenerate_multitype_setting`.

## Source correspondence

`mixing_in_multitype_bps.tex`:
- `\label{sec:main}` (lines 158–166): `totalSize`, `offspringVecPMF`, `offspringPGF`,
  `offspringPGF_eq_prod`, `marginalMGF`, `offspringMGF`, `offspringMGF_eq_prod`,
  `branchingMeasure`, `branchingProcess`, `totalProgenyAtRootEvent`,
  `mem_totalProgenyAtRootEvent_iff`, `totalProgenyProbAtRoot`, `totalProgenyProb`,
  `totalProgenyPGF`.
- `\label{ass:sequence_assumption}`: `SequenceAssumption`.
- `\label{ass:offspring_assumptions}`: `OffspringAssumption`, `StrongOffspringAssumption`.
- `\label{eq:GammaRho}`: `rateFunction`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2503_22518

/-! ### 1. Total size, offspring product PMF, and generating functions -/

/-- Total population size `|n| = ∑_{i=1}^m n_i` of a multi-type count vector `n : Fin m → ℕ`. -/
def totalSize {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, n i

theorem totalSize_def {m : ℕ} (n : Fin m → ℕ) :
    totalSize n = ∑ i : Fin m, n i := rfl

@[simp, grind =] theorem totalSize_zero (m : ℕ) :
    totalSize (0 : Fin m → ℕ) = 0 := by
  simp [totalSize_def]

@[simp, grind =] theorem totalSize_add {m : ℕ} (n₁ n₂ : Fin m → ℕ) :
    totalSize (n₁ + n₂) = totalSize n₁ + totalSize n₂ := by
  simp [totalSize_def, Finset.sum_add_distrib]

@[simp, grind =] theorem totalSize_single {m : ℕ} (i : Fin m) (k : ℕ) :
    totalSize (Pi.single i k) = k := by
  simp [totalSize_def]

/-- A count vector `n : Fin m → ℕ` has total size `0` if and only if `n = 0`. -/
theorem totalSize_eq_zero_iff {m : ℕ} (n : Fin m → ℕ) :
    totalSize n = 0 ↔ n = 0 := by
  simp [totalSize_def, funext_iff]

/-- Every nonzero count vector `n : Fin m → ℕ` has strictly positive total size. -/
theorem pos_totalSize_of_ne_zero {m : ℕ} {n : Fin m → ℕ} (hn : n ≠ 0) :
    0 < totalSize n :=
  Nat.pos_of_ne_zero (mt (totalSize_eq_zero_iff n).mp hn)

/-- Each coordinate of a count vector is bounded above by its total size. -/
theorem le_totalSize {m : ℕ} (n : Fin m → ℕ) (i : Fin m) :
    n i ≤ totalSize n :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Real-cast expansion of `totalSize n`. -/
theorem cast_totalSize {m : ℕ} (n : Fin m → ℕ) :
    (totalSize n : ℝ) = ∑ i : Fin m, (n i : ℝ) := by
  simp [totalSize_def]

private def finSuccPiEquiv (m : ℕ) : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) where
  toFun n := (n 0, fun j ↦ n j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv n := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp
  right_inv p := by
    ext <;> simp

/-- Product mass normalization for independent `PMF ℕ` coordinates indexed by `Fin m`. -/
theorem hasSum_prod_pmf :
    ∀ {m : ℕ} (ν : Fin m → PMF ℕ), HasSum (fun n : Fin m → ℕ ↦ ∏ j : Fin m, ν j (n j)) 1
  | 0, _ => by
    rw [Summable.hasSum_iff CompleteLattice.summable, tsum_fintype, Fintype.sum_unique]
    simp
  | m + 1, ν => by
    rw [Summable.hasSum_iff CompleteLattice.summable]
    have hrew : (∑' n : Fin (m + 1) → ℕ, ∏ j : Fin (m + 1), ν j (n j)) =
        ∑' p : ℕ × (Fin m → ℕ), ν 0 p.1 * ∏ j : Fin m, ν j.succ (p.2 j) := by
      rw [← (finSuccPiEquiv m).tsum_eq
        (fun p : ℕ × (Fin m → ℕ) ↦ ν 0 p.1 * ∏ j : Fin m, ν j.succ (p.2 j))]
      refine tsum_congr fun n ↦ ?_
      rw [Fin.prod_univ_succ]
      rfl
    rw [hrew, tsum_prod (f := fun k (n' : Fin m → ℕ) ↦ ν 0 k * ∏ j : Fin m, ν j.succ (n' j))]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, (ν 0).tsum_coe, one_mul,
      (hasSum_prod_pmf (fun j ↦ ν j.succ)).tsum_eq]

/-- Joint offspring distribution of an individual of type `i : Fin m`, where the counts of
offspring of types `j : Fin m` are independent with marginal probability mass functions `μ i j`. -/
def offspringVecPMF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) : PMF (Fin m → ℕ) :=
  ⟨fun n ↦ ∏ j : Fin m, μ i j (n j), hasSum_prod_pmf (μ i)⟩

/-- Coordinate product formula for the joint offspring probability mass function. -/
theorem offspringVecPMF_apply {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) (n : Fin m → ℕ) :
    offspringVecPMF μ i n = ∏ j : Fin m, μ i j (n j) := rfl

@[simp, grind =] theorem offspringVecPMF_apply_toReal {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) (n : Fin m → ℕ) :
    (offspringVecPMF μ i n).toReal = ∏ j : Fin m, (μ i j (n j)).toReal :=
  ENNReal.toReal_prod Finset.univ (fun j ↦ μ i j (n j))

/-- Strict positivity of joint offspring probabilities when all marginal probabilities are
strictly positive. -/
theorem offspringVecPMF_apply_toReal_pos {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (hμ : ∀ (k j : Fin m) (l : ℕ), 0 < (μ k j l).toReal) (i : Fin m) (n : Fin m → ℕ) :
    0 < (offspringVecPMF μ i n).toReal := by
  rw [offspringVecPMF_apply_toReal]
  exact Finset.prod_pos fun j _ ↦ hμ i j (n j)

/-- Multivariate probability generating function `G_{X_i}(s) = ∑_{n ∈ ℕ^m} P(X_i = n) s^n` of
the offspring vector of an individual of type `i : Fin m`. -/
def offspringPGF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) : MvPowerSeries (Fin m) ℝ :=
  fun α : Fin m →₀ ℕ ↦ (offspringVecPMF μ i (fun j ↦ α j)).toReal

theorem offspringPGF_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) :
    offspringPGF μ i = fun α : Fin m →₀ ℕ ↦ (offspringVecPMF μ i (fun j ↦ α j)).toReal := rfl

@[simp, grind =] theorem coeff_offspringPGF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (i : Fin m) (α : Fin m →₀ ℕ) :
    MvPowerSeries.coeff α (offspringPGF μ i) = (offspringVecPMF μ i (fun j ↦ α j)).toReal :=
  rfl

@[simp, grind =] theorem constantCoeff_offspringPGF {m : ℕ}
    (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) :
    MvPowerSeries.constantCoeff (offspringPGF μ i) = ∏ j : Fin m, (μ i j 0).toReal := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_offspringPGF]
  simp

/-- Positivity of the constant coefficient `G_{X_i}(0)` when every marginal zero-offspring
probability is strictly positive. -/
theorem constantCoeff_offspringPGF_pos {m : ℕ} {μ : Fin m → Fin m → PMF ℕ} {i : Fin m}
    (h0 : ∀ j : Fin m, 0 < (μ i j 0).toReal) :
    0 < MvPowerSeries.constantCoeff (offspringPGF μ i) := by
  rw [constantCoeff_offspringPGF]
  exact Finset.prod_pos fun j _ ↦ h0 j

/-- Invertibility of the constant coefficient `G_{X_i}(0)` in `ℝ` when every marginal
zero-offspring probability is strictly positive. -/
theorem isUnit_constantCoeff_offspringPGF {m : ℕ} {μ : Fin m → Fin m → PMF ℕ} {i : Fin m}
    (h0 : ∀ j : Fin m, 0 < (μ i j 0).toReal) :
    IsUnit (MvPowerSeries.constantCoeff (offspringPGF μ i)) :=
  (constantCoeff_offspringPGF_pos h0).ne'.isUnit

private lemma unit_finsupp_eq_single (u : Unit →₀ ℕ) : u = Finsupp.single () (u ()) :=
  Finsupp.ext fun x ↦ by cases x; simp

private lemma coeff_toMvPowerSeries_eq {m : ℕ} (i : Fin m) (w : PowerSeries ℝ) (d : Fin m →₀ ℕ) :
    MvPowerSeries.coeff d (w.toMvPowerSeries i) =
      if d = Finsupp.single i (d i) then PowerSeries.coeff (d i) w else 0 := by
  classical
  rw [PowerSeries.toMvPowerSeries_apply, MvPowerSeries.coeff_rename]
  split_ifs with hd
  · rw [Finset.sum_eq_single (Finsupp.single () (d i))]
    · exact PowerSeries.coeff_coeToMvPowerSeries (d i)
    · intro u hu hne
      exfalso
      apply hne
      have hu_eq := unit_finsupp_eq_single u
      have hmap : Finsupp.mapDomain (fun _ : Unit ↦ i) u = d := by
        simpa using (Set.Finite.mem_toFinset _).mp hu
      rw [hu_eq, Finsupp.mapDomain_single] at hmap
      have hval : u () = d i := by
        simpa using DFunLike.congr_fun hmap i
      rw [hu_eq, hval]
    · intro hnot
      exfalso
      apply hnot
      rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
        Finsupp.mapDomain_single]
      exact hd.symm
  · apply Finset.sum_eq_zero
    intro u hu
    exfalso
    apply hd
    have hu_eq := unit_finsupp_eq_single u
    have hmap : Finsupp.mapDomain (fun _ : Unit ↦ i) u = d := by
      simpa using (Set.Finite.mem_toFinset _).mp hu
    rw [hu_eq, Finsupp.mapDomain_single] at hmap
    have hval : u () = d i := by
      simpa using DFunLike.congr_fun hmap i
    exact hmap.symm.trans (congrArg (Finsupp.single i) hval)

private lemma coeff_prod_toMvPowerSeries {m : ℕ} (g : Fin m → PowerSeries ℝ) :
    ∀ (s : Finset (Fin m)) (α : Fin m →₀ ℕ),
      MvPowerSeries.coeff α (∏ j ∈ s, (g j).toMvPowerSeries j) =
        if ∀ j ∉ s, α j = 0 then ∏ j ∈ s, PowerSeries.coeff (α j) (g j) else 0 := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro α
    simp only [Finset.prod_empty, Finset.notMem_empty, not_false_eq_true, forall_true_left,
      MvPowerSeries.coeff_one]
    by_cases hα : α = 0
    · subst hα; simp
    · have hex : ¬ ∀ j : Fin m, α j = 0 := fun h ↦ hα (Finsupp.ext h)
      simp [hα, hex]
  | @insert a s ha ih =>
    intro α
    rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul]
    let β₀ : Fin m →₀ ℕ := Finsupp.single a (α a)
    let γ₀ : Fin m →₀ ℕ := α - β₀
    have hsum0 : β₀ + γ₀ = α := by
      ext j
      by_cases hja : j = a
      · rw [hja]; simp [β₀, γ₀]
      · simp [β₀, γ₀]
    have hsingle : ∀ p ∈ Finset.antidiagonal α, p ≠ (β₀, γ₀) →
        MvPowerSeries.coeff p.1 ((g a).toMvPowerSeries a) *
          MvPowerSeries.coeff p.2 (∏ j ∈ s, (g j).toMvPowerSeries j) = 0 := by
      intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      rw [coeff_toMvPowerSeries_eq, ih p.2]
      split_ifs with h1 h2
      · exfalso
        apply hne
        have hp1 : p.1 = β₀ := by
          ext j
          by_cases hja : j = a
          · rw [hja]
            have hpa : p.1 a + p.2 a = α a := by simpa using DFunLike.congr_fun hp a
            have hp2a : p.2 a = 0 := h2 a ha
            simp only [β₀, Finsupp.single_eq_same]
            omega
          · have h1j := DFunLike.congr_fun h1 j
            have haj : a ≠ j := fun h ↦ hja h.symm
            simp only [β₀, Finsupp.single_apply, haj, ↓reduceIte] at h1j ⊢
            exact h1j
        have hp2 : p.2 = γ₀ := by
          ext j
          have hpj : p.1 j + p.2 j = α j := by simpa using DFunLike.congr_fun hp j
          rw [hp1] at hpj
          simp only [γ₀, Finsupp.coe_tsub, Pi.sub_apply]
          omega
        exact Prod.ext hp1 hp2
      · simp
      · simp
      · simp
    rw [Finset.sum_eq_single (β₀, γ₀) hsingle (fun hnot ↦
      (hnot (Finset.mem_antidiagonal.mpr hsum0)).elim)]
    rw [coeff_toMvPowerSeries_eq, ih γ₀]
    have hβ₀ : β₀ = Finsupp.single a (β₀ a) := by simp [β₀]
    have hβ₀a : β₀ a = α a := by simp [β₀]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hβ₀).elim), hβ₀a]
    by_cases hall : ∀ j ∉ insert a s, α j = 0
    · have hγ₀ : ∀ j ∉ s, γ₀ j = 0 := by
        intro j hj
        by_cases hja : j = a
        · rw [hja]; simp [β₀, γ₀]
        · have hja_mem : j ∉ insert a s := by simp [hja, hj]
          simp [β₀, γ₀, hja, hall j hja_mem]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hall).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hγ₀).elim), Finset.prod_insert ha]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
      simp [β₀, γ₀, hja]
    · have hnotγ₀ : ¬ ∀ j ∉ s, γ₀ j = 0 := by
        intro hγ₀
        apply hall
        intro j hj
        simp only [Finset.mem_insert, not_or] at hj
        have h1 := hγ₀ j hj.2
        simpa [β₀, γ₀, hj.1] using h1
      rw [ite_eq_right_iff.mpr (fun h ↦ (hall h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hnotγ₀ h).elim), mul_zero]

/-- Factorization of the multivariate offspring probability generating function `G_{X_i}` as
the product of the univariate coordinate generating functions. -/
theorem offspringPGF_eq_prod {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) :
    offspringPGF μ i =
      ∏ j : Fin m, (PowerSeries.mk fun k ↦ (μ i j k).toReal).toMvPowerSeries j := by
  ext α
  rw [coeff_offspringPGF, offspringVecPMF_apply_toReal,
    coeff_prod_toMvPowerSeries (fun j ↦ PowerSeries.mk fun k ↦ (μ i j k).toReal) Finset.univ α]
  simp [PowerSeries.coeff_mk]

/-- Marginal moment generating function `E[exp(t X_{i,j})] = ∑_{k=0}^∞ P(X_{i,j} = k) exp(t k)`
of a single offspring coordinate distribution `ν : PMF ℕ`. -/
def marginalMGF (ν : PMF ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, (ν k).toReal * Real.exp (t * (k : ℝ))

theorem marginalMGF_def (ν : PMF ℕ) (t : ℝ) :
    marginalMGF ν t = ∑' k : ℕ, (ν k).toReal * Real.exp (t * (k : ℝ)) := rfl

/-- Joint moment generating function `E[exp(λ · X_i)]` of the offspring distribution of an
individual of type `i : Fin m`. -/
def offspringMGF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) (lam : Fin m → ℝ) : ℝ :=
  ∑' n : Fin m → ℕ, (offspringVecPMF μ i n).toReal * Real.exp (∑ j : Fin m, lam j * (n j : ℝ))

theorem offspringMGF_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) (lam : Fin m → ℝ) :
    offspringMGF μ i lam =
      ∑' n : Fin m → ℕ,
        (offspringVecPMF μ i n).toReal * Real.exp (∑ j : Fin m, lam j * (n j : ℝ)) := rfl

private lemma summable_and_tsum_prod_of_nonneg :
    ∀ {m : ℕ} (g : Fin m → ℕ → ℝ),
      (∀ j k, 0 ≤ g j k) → (∀ j, Summable (g j)) →
      Summable (fun n : Fin m → ℕ ↦ ∏ j : Fin m, g j (n j)) ∧
        (∑' n : Fin m → ℕ, ∏ j : Fin m, g j (n j)) = ∏ j : Fin m, ∑' k : ℕ, g j k
  | 0, _, _, _ => by
    refine ⟨(hasSum_unique (fun _ : Fin 0 → ℕ ↦ (1 : ℝ))).summable, ?_⟩
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | m + 1, g, hnonneg, hsum => by
    have ih := summable_and_tsum_prod_of_nonneg (fun j ↦ g j.succ)
      (fun j k ↦ hnonneg j.succ k) (fun j ↦ hsum j.succ)
    have hnorm0 : Summable fun k : ℕ ↦ ‖g 0 k‖ := by
      simpa [Real.norm_of_nonneg (hnonneg 0 _)] using hsum 0
    have hnorm_tail : Summable fun n' : Fin m → ℕ ↦ ‖∏ j : Fin m, g j.succ (n' j)‖ := by
      have hnn : ∀ n' : Fin m → ℕ, 0 ≤ ∏ j : Fin m, g j.succ (n' j) :=
        fun n' ↦ Finset.prod_nonneg fun j _ ↦ hnonneg j.succ (n' j)
      simpa [Real.norm_of_nonneg (hnn _)] using ih.1
    have hprod_sum : Summable fun p : ℕ × (Fin m → ℕ) ↦ g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) :=
      summable_mul_of_summable_norm hnorm0 hnorm_tail
    have hprod_symm : Summable fun p : ℕ × (Fin m → ℕ) ↦
        ∏ j : Fin (m + 1), g j ((finSuccPiEquiv m).symm p j) :=
      hprod_sum.congr fun p ↦ by rw [Fin.prod_univ_succ]; rfl
    have hsum_eq : Summable fun n : Fin (m + 1) → ℕ ↦ ∏ j : Fin (m + 1), g j (n j) :=
      ((finSuccPiEquiv m).symm.summable_iff (f := fun n : Fin (m + 1) → ℕ ↦
        ∏ j : Fin (m + 1), g j (n j))).mp hprod_symm
    refine ⟨hsum_eq, ?_⟩
    have htsum_rew : (∑' n : Fin (m + 1) → ℕ, ∏ j : Fin (m + 1), g j (n j)) =
        ∑' p : ℕ × (Fin m → ℕ), g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) := by
      rw [← (finSuccPiEquiv m).symm.tsum_eq
        (fun n : Fin (m + 1) → ℕ ↦ ∏ j : Fin (m + 1), g j (n j))]
      refine tsum_congr fun p ↦ ?_
      rw [Fin.prod_univ_succ]
      rfl
    rw [htsum_rew, ← tsum_mul_tsum_of_summable_norm hnorm0 hnorm_tail, ih.2, Fin.prod_univ_succ]

/-- Product factorization of the joint offspring moment generating function when all marginal
moment generating functions are finite at `lam`. -/
theorem offspringMGF_eq_prod {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) (lam : Fin m → ℝ)
    (hsum : ∀ j : Fin m, Summable fun k : ℕ ↦ (μ i j k).toReal * Real.exp (lam j * (k : ℝ))) :
    offspringMGF μ i lam = ∏ j : Fin m, marginalMGF (μ i j) (lam j) := by
  let g : Fin m → ℕ → ℝ := fun j k ↦ (μ i j k).toReal * Real.exp (lam j * (k : ℝ))
  have hnonneg : ∀ j k, 0 ≤ g j k :=
    fun j k ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)
  have hterm : ∀ n : Fin m → ℕ,
      (offspringVecPMF μ i n).toReal * Real.exp (∑ j : Fin m, lam j * (n j : ℝ)) =
        ∏ j : Fin m, g j (n j) := fun n ↦ by
    rw [offspringVecPMF_apply_toReal, Real.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [offspringMGF_def, hterm]
  exact (summable_and_tsum_prod_of_nonneg g hnonneg hsum).2

/-! ### 2. Multi-type branching process and total progeny distribution -/

/-- Canonical product probability measure realizing independent offspring vectors at every
generation, type, and individual index. -/
def branchingMeasure {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) :
    Measure (ProbabilityTheory.CanonicalSubstSample (Fin m) (fun _ : Fin m ↦ Fin m → ℕ)) :=
  ProbabilityTheory.canonicalSubstMeasure (offspringVecPMF μ)

theorem branchingMeasure_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) :
    branchingMeasure μ = ProbabilityTheory.canonicalSubstMeasure (offspringVecPMF μ) := rfl

/-- Discrete-time multi-type Galton–Watson branching process `(Z_t)_{t ∈ ℕ}` starting from a single
individual of root type `i : Fin m`. -/
def branchingProcess {m : ℕ} (_μ : Fin m → Fin m → PMF ℕ) (i : Fin m) :
    ℕ → ProbabilityTheory.CanonicalSubstSample (Fin m) (fun _ : Fin m ↦ Fin m → ℕ) → (Fin m → ℕ) :=
  ProbabilityTheory.canonicalSubstProcess (fun _ x ↦ x) (Pi.single i 1)

theorem branchingProcess_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) :
    branchingProcess μ i =
      ProbabilityTheory.canonicalSubstProcess (fun _ x ↦ x) (Pi.single i 1) := rfl

@[simp, grind =] theorem branchingProcess_zero {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m)
    (ω : ProbabilityTheory.CanonicalSubstSample (Fin m) (fun _ : Fin m ↦ Fin m → ℕ)) :
    branchingProcess μ i 0 ω = Pi.single i 1 := rfl

@[simp, grind =] theorem branchingProcess_succ {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m)
    (t : ℕ)
    (ω : ProbabilityTheory.CanonicalSubstSample (Fin m) (fun _ : Fin m ↦ Fin m → ℕ)) :
    branchingProcess μ i (t + 1) ω =
      ProbabilityTheory.canonicalSubstStep (fun _ x ↦ x) t (branchingProcess μ i t ω) ω := rfl

/-- Extinction is an absorbing state for `branchingProcess`. -/
theorem branchingProcess_eq_zero_of_le {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m)
    {ω : ProbabilityTheory.CanonicalSubstSample (Fin m) (fun _ : Fin m ↦ Fin m → ℕ)}
    {t s : ℕ} (ht : branchingProcess μ i t ω = 0) (hts : t ≤ s) :
    branchingProcess μ i s ω = 0 := by
  induction s, hts using Nat.le_induction with
  | base => exact ht
  | succ k _ ih =>
    rw [branchingProcess_succ, ih, ProbabilityTheory.canonicalSubstStep_def]
    simp

/-- Sample-space event that the multi-type branching process started at root type `i : Fin m`
becomes extinct in finite time and has total progeny vector `n : Fin m → ℕ`. -/
def totalProgenyAtRootEvent {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) (n : Fin m → ℕ) :
    Set (ProbabilityTheory.CanonicalSubstSample (Fin m) (fun _ : Fin m ↦ Fin m → ℕ)) :=
  {ω | ∃ g : ℕ, branchingProcess μ i (g + 1) ω = 0 ∧
    ∑ t ∈ Finset.range (g + 1), branchingProcess μ i t ω = n}

theorem totalProgenyAtRootEvent_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m)
    (n : Fin m → ℕ) :
    totalProgenyAtRootEvent μ i n =
      {ω | ∃ g : ℕ, branchingProcess μ i (g + 1) ω = 0 ∧
        ∑ t ∈ Finset.range (g + 1), branchingProcess μ i t ω = n} := rfl

/-- Since each non-extinct generation contributes at least `1` to total population size, a
sample path has finite total progeny `n` if and only if it extinguishes by generation
`totalSize n + 1` with cumulative sum `n`. -/
theorem mem_totalProgenyAtRootEvent_iff {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m)
    (n : Fin m → ℕ)
    (ω : ProbabilityTheory.CanonicalSubstSample (Fin m) (fun _ : Fin m ↦ Fin m → ℕ)) :
    ω ∈ totalProgenyAtRootEvent μ i n ↔
      (∑ t ∈ Finset.range (totalSize n + 1), branchingProcess μ i t ω = n ∧
        branchingProcess μ i (totalSize n + 1) ω = 0) := by
  constructor
  · rintro ⟨g, hext_g, hsum_g⟩
    set K := totalSize n
    by_cases hgK : g ≤ K
    · have hle : g + 1 ≤ K + 1 := Nat.add_le_add_right hgK 1
      have hext_K : branchingProcess μ i (K + 1) ω = 0 :=
        branchingProcess_eq_zero_of_le μ i hext_g hle
      have hsum_K : ∑ t ∈ Finset.range (K + 1), branchingProcess μ i t ω = n := by
        rw [← Finset.sum_range_add_sum_Ico (fun t ↦ branchingProcess μ i t ω) hle, hsum_g]
        have htail : ∑ t ∈ Finset.Ico (g + 1) (K + 1), branchingProcess μ i t ω = 0 :=
          Finset.sum_eq_zero fun t ht ↦
            branchingProcess_eq_zero_of_le μ i hext_g (Finset.mem_Ico.mp ht).1
        rw [htail, add_zero]
      exact ⟨hsum_K, hext_K⟩
    · have hKg : K + 1 ≤ g := by omega
      have hext_K : branchingProcess μ i (K + 1) ω = 0 := by
        by_contra hne
        have hpos_step : ∀ t ∈ Finset.range (K + 2), 1 ≤ totalSize (branchingProcess μ i t ω) := by
          intro t ht
          have ht_le : t ≤ K + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have hzt : branchingProcess μ i t ω ≠ 0 :=
            fun hz ↦ hne (branchingProcess_eq_zero_of_le μ i hz ht_le)
          exact pos_totalSize_of_ne_zero hzt
        have hsub : Finset.range (K + 2) ⊆ Finset.range (g + 1) :=
          Finset.range_mono (by omega)
        have h1 : K + 2 ≤ ∑ t ∈ Finset.range (K + 2), totalSize (branchingProcess μ i t ω) := by
          simpa using Finset.sum_le_sum hpos_step
        have h2 : ∑ t ∈ Finset.range (K + 2), totalSize (branchingProcess μ i t ω) ≤
            ∑ t ∈ Finset.range (g + 1), totalSize (branchingProcess μ i t ω) :=
          Finset.sum_le_sum_of_subset hsub
        have h3 : ∑ t ∈ Finset.range (g + 1), totalSize (branchingProcess μ i t ω) = K := by
          simp only [K, ← hsum_g, totalSize_def, Finset.sum_apply]
          exact Finset.sum_comm
        omega
      have hsum_K : ∑ t ∈ Finset.range (K + 1), branchingProcess μ i t ω = n := by
        have hle : K + 1 ≤ g + 1 := Nat.le_succ_of_le hKg
        have hsplit := Finset.sum_range_add_sum_Ico (fun t ↦ branchingProcess μ i t ω) hle
        rw [hsum_g] at hsplit
        have htail : ∑ t ∈ Finset.Ico (K + 1) (g + 1), branchingProcess μ i t ω = 0 :=
          Finset.sum_eq_zero fun t ht ↦
            branchingProcess_eq_zero_of_le μ i hext_K (Finset.mem_Ico.mp ht).1
        rw [htail, add_zero] at hsplit
        exact hsplit
      exact ⟨hsum_K, hext_K⟩
  · rintro ⟨hsum, hext⟩
    exact ⟨totalSize n, hext, hsum⟩

/-- Probability `P(T^{(i)} = n)` that a multi-type branching process started with a single
individual of type `i : Fin m` has finite total progeny vector `n : Fin m → ℕ`. -/
def totalProgenyProbAtRoot {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) (n : Fin m → ℕ) : ℝ :=
  (branchingMeasure μ).real (totalProgenyAtRootEvent μ i n)

theorem totalProgenyProbAtRoot_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m)
    (n : Fin m → ℕ) :
    totalProgenyProbAtRoot μ i n = (branchingMeasure μ).real (totalProgenyAtRootEvent μ i n) := rfl

/-- Nonnegativity of the root-indexed total progeny probability `P(T^{(i)} = n)`. -/
theorem totalProgenyProbAtRoot_nonneg {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m)
    (n : Fin m → ℕ) :
    0 ≤ totalProgenyProbAtRoot μ i n :=
  MeasureTheory.measureReal_nonneg

/-- Probability `P(T = n) = ∑_{i=1}^m p_i P(T^{(i)} = n)` that a multi-type branching process
with root type distribution `p ∈ Δ_m` has finite total progeny vector `n : Fin m → ℕ`. -/
def totalProgenyProb {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (p : StdSimplex ℝ (Fin m))
    (n : Fin m → ℕ) : ℝ :=
  ∑ i : Fin m, p.weights i * totalProgenyProbAtRoot μ i n

theorem totalProgenyProb_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (p : StdSimplex ℝ (Fin m))
    (n : Fin m → ℕ) :
    totalProgenyProb μ p n = ∑ i : Fin m, p.weights i * totalProgenyProbAtRoot μ i n := rfl

/-- Nonnegativity of the total progeny probability `P(T = n)` for `p ∈ Δ_m`. -/
theorem totalProgenyProb_nonneg {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (p : StdSimplex ℝ (Fin m))
    (n : Fin m → ℕ) :
    0 ≤ totalProgenyProb μ p n :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (p.weights_nonneg i) (totalProgenyProbAtRoot_nonneg μ i n)

/-- Multivariate probability generating function `G_{T^{(i)}}(s) = ∑_{n ∈ ℕ^m} P(T^{(i)} = n) s^n`
of the total progeny vector starting from a single individual of type `i : Fin m`. -/
def totalProgenyPGF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) : MvPowerSeries (Fin m) ℝ :=
  fun α : Fin m →₀ ℕ ↦ totalProgenyProbAtRoot μ i (fun j ↦ α j)

theorem totalProgenyPGF_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (i : Fin m) :
    totalProgenyPGF μ i = fun α : Fin m →₀ ℕ ↦ totalProgenyProbAtRoot μ i (fun j ↦ α j) := rfl

@[simp, grind =] theorem coeff_totalProgenyPGF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ)
    (i : Fin m) (α : Fin m →₀ ℕ) :
    MvPowerSeries.coeff α (totalProgenyPGF μ i) = totalProgenyProbAtRoot μ i (fun j ↦ α j) :=
  rfl

/-! ### 3. Rate function `Γ(ρ)` and standing assumptions -/

/-- Exponential moment summability predicate `E[exp(lam · X_k)] < ∞` for offspring type `k`. -/
def SummableOffspringMGF {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (k : Fin m)
    (lam : Fin m → ℝ) : Prop :=
  Summable fun n : Fin m → ℕ ↦
    (offspringVecPMF μ k n).toReal * Real.exp (∑ j : Fin m, lam j * (n j : ℝ))

theorem summableOffspringMGF_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (k : Fin m)
    (lam : Fin m → ℝ) :
    SummableOffspringMGF μ k lam ↔
      Summable fun n : Fin m → ℕ ↦
        (offspringVecPMF μ k n).toReal * Real.exp (∑ j : Fin m, lam j * (n j : ℝ)) :=
  Iff.rfl

/-- At `lam = 0`, every offspring distribution has summable exponential moment. -/
theorem summableOffspringMGF_zero {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (k : Fin m) :
    SummableOffspringMGF μ k 0 := by
  have hsum : Summable fun n : Fin m → ℕ ↦ (offspringVecPMF μ k n).toReal :=
    ENNReal.summable_toReal (by simp [(offspringVecPMF μ k).tsum_coe])
  refine hsum.congr fun n ↦ ?_
  simp

private lemma exists_pos_pmf_nat (ν : PMF ℕ) : ∃ l : ℕ, 0 < (ν l).toReal := by
  by_contra hall
  push Not at hall
  have h0 : ∀ l : ℕ, ν l = 0 := fun l ↦ by
    by_contra hne
    have hpos : 0 < (ν l).toReal := ENNReal.toReal_pos hne (PMF.apply_ne_top ν l)
    linarith [hall l]
  have hsum := ν.tsum_coe
  simp [h0] at hsum

/-- Joint exponential-moment summability `SummableOffspringMGF μ k lam` is equivalent to
marginal summability across all offspring coordinates `j : Fin m`. -/
theorem summableOffspringMGF_iff_marginal {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (k : Fin m)
    (lam : Fin m → ℝ) :
    SummableOffspringMGF μ k lam ↔
      ∀ j : Fin m, Summable fun l : ℕ ↦ (μ k j l).toReal * Real.exp (lam j * (l : ℝ)) := by
  classical
  constructor
  · intro hsum j₀
    choose l₀ hl₀ using fun j : Fin m ↦ exists_pos_pmf_nat (μ k j)
    let C : ℝ := ∏ j ∈ Finset.univ.erase j₀,
      ((μ k j (l₀ j)).toReal * Real.exp (lam j * (l₀ j : ℝ)))
    have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦ mul_pos (hl₀ j) (Real.exp_pos _)
    have hinj : Function.Injective (fun l : ℕ ↦ Function.update l₀ j₀ l) := fun a b h ↦ by
      simpa using congrFun h j₀
    have hcomp := (hsum.comp_injective hinj).div_const C
    refine hcomp.congr fun l ↦ ?_
    have hterm :
        (offspringVecPMF μ k (Function.update l₀ j₀ l)).toReal *
            Real.exp (∑ j : Fin m, lam j * (Function.update l₀ j₀ l j : ℝ)) =
          C * ((μ k j₀ l).toReal * Real.exp (lam j₀ * (l : ℝ))) := by
      rw [offspringVecPMF_apply_toReal, Real.exp_sum, ← Finset.prod_mul_distrib,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      simp only [Function.update_self]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [Function.comp_apply, hterm, mul_div_cancel_left₀ _ hC_pos.ne']
  · intro hsum
    have hpi := summable_and_tsum_prod_of_nonneg
      (fun j l ↦ (μ k j l).toReal * Real.exp (lam j * (l : ℝ)))
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)) hsum
    refine hpi.1.congr fun n ↦ ?_
    rw [offspringVecPMF_apply_toReal, Real.exp_sum, ← Finset.prod_mul_distrib]

/-- Product factorization of `offspringMGF` from `SummableOffspringMGF`. -/
theorem offspringMGF_eq_prod_of_summable {m : ℕ} {μ : Fin m → Fin m → PMF ℕ} {k : Fin m}
    {lam : Fin m → ℝ} (hsum : SummableOffspringMGF μ k lam) :
    offspringMGF μ k lam = ∏ j : Fin m, marginalMGF (μ k j) (lam j) :=
  offspringMGF_eq_prod μ k lam ((summableOffspringMGF_iff_marginal μ k lam).mp hsum)

/-- Strict positivity of `offspringMGF` when `lam` lies in the summability domain. -/
theorem offspringMGF_pos_of_summable {m : ℕ} {μ : Fin m → Fin m → PMF ℕ} {k : Fin m}
    {lam : Fin m → ℝ} (hsum : SummableOffspringMGF μ k lam) :
    0 < offspringMGF μ k lam := by
  choose n₀ hn₀ using fun j : Fin m ↦ exists_pos_pmf_nat (μ k j)
  have hterm_pos :
      0 < (offspringVecPMF μ k n₀).toReal * Real.exp (∑ j : Fin m, lam j * (n₀ j : ℝ)) := by
    rw [offspringVecPMF_apply_toReal]
    exact mul_pos (Finset.prod_pos fun j _ ↦ hn₀ j) (Real.exp_pos _)
  have hle := hsum.le_tsum n₀ fun n _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)
  rw [← offspringMGF_def] at hle
  exact lt_of_lt_of_le hterm_pos hle

/-- Large-deviation rate function
`Γ(ρ) = sup {λ · ρ - ∑_{k=1}^m ρ_k log E[exp(λ · X_k)]}` on the simplex `Δ_m`, where the
supremum is taken over `λ ∈ ℝ^m` for which `E[exp(λ · X_k)]` is summable whenever `ρ_k > 0`. -/
def rateFunction {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (ρ : StdSimplex ℝ (Fin m)) : ℝ :=
  sSup ((fun lam : Fin m → ℝ ↦
    (∑ j : Fin m, lam j * ρ.weights j) -
      ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam)) ''
    {lam : Fin m → ℝ | ∀ k : Fin m, 0 < ρ.weights k → SummableOffspringMGF μ k lam})

theorem rateFunction_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) (ρ : StdSimplex ℝ (Fin m)) :
    rateFunction μ ρ = sSup ((fun lam : Fin m → ℝ ↦
      (∑ j : Fin m, lam j * ρ.weights j) -
        ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam)) ''
      {lam : Fin m → ℝ | ∀ k : Fin m, 0 < ρ.weights k → SummableOffspringMGF μ k lam}) := rfl

/-- Growth and directional concentration assumption on a sequence `(n_N)` in `ℕ^m` along
`ρ ∈ Δ_m`: `|n_N| → ∞` and `‖n_N - |n_N| ρ‖₂ ≤ C √|n_N|` for some `C ≥ 0`. -/
def SequenceAssumption {m : ℕ} (nSeq : ℕ → (Fin m → ℕ)) (ρ : StdSimplex ℝ (Fin m)) : Prop :=
  Tendsto (fun N ↦ totalSize (nSeq N)) atTop atTop ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ‖(WithLp.equiv 2 (Fin m → ℝ)).symm
        (fun j ↦ (nSeq N j : ℝ) - (totalSize (nSeq N) : ℝ) * ρ.weights j)‖ ≤
        C * Real.sqrt (totalSize (nSeq N) : ℝ)

theorem sequenceAssumption_def {m : ℕ} (nSeq : ℕ → (Fin m → ℕ)) (ρ : StdSimplex ℝ (Fin m)) :
    SequenceAssumption nSeq ρ ↔
      Tendsto (fun N ↦ totalSize (nSeq N)) atTop atTop ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
          ‖(WithLp.equiv 2 (Fin m → ℝ)).symm
            (fun j ↦ (nSeq N j : ℝ) - (totalSize (nSeq N) : ℝ) * ρ.weights j)‖ ≤
            C * Real.sqrt (totalSize (nSeq N) : ℝ) := Iff.rfl

/-- Standing offspring assumption: every marginal moment generating function is finite on some
Euclidean ball `B_r(0)` (`r > 0`), and every marginal offspring distribution has full support
`P(X_{k,j} = l) > 0` for all `k, j ∈ Fin m` and `l ∈ ℕ`. -/
def OffspringAssumption {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) : Prop :=
  (∃ r : ℝ, 0 < r ∧ ∀ (lam : Fin m → ℝ), ‖(WithLp.equiv 2 (Fin m → ℝ)).symm lam‖ < r →
    ∀ k j : Fin m, Summable fun l : ℕ ↦ (μ k j l).toReal * Real.exp (lam j * (l : ℝ))) ∧
    (∀ (k j : Fin m) (l : ℕ), 0 < (μ k j l).toReal)

theorem offspringAssumption_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) :
    OffspringAssumption μ ↔
      (∃ r : ℝ, 0 < r ∧ ∀ (lam : Fin m → ℝ), ‖(WithLp.equiv 2 (Fin m → ℝ)).symm lam‖ < r →
        ∀ k j : Fin m, Summable fun l : ℕ ↦ (μ k j l).toReal * Real.exp (lam j * (l : ℝ))) ∧
        (∀ (k j : Fin m) (l : ℕ), 0 < (μ k j l).toReal) := Iff.rfl

/-- Exponential-moment offspring assumption: every marginal moment generating function is finite
for all `λ ∈ ℝ^m`, and every marginal offspring distribution has full support
`P(X_{k,j} = l) > 0` for all `k, j ∈ Fin m` and `l ∈ ℕ`. -/
def StrongOffspringAssumption {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) : Prop :=
  (∀ (lam : Fin m → ℝ) (k j : Fin m),
    Summable fun l : ℕ ↦ (μ k j l).toReal * Real.exp (lam j * (l : ℝ))) ∧
    (∀ (k j : Fin m) (l : ℕ), 0 < (μ k j l).toReal)

theorem strongOffspringAssumption_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) :
    StrongOffspringAssumption μ ↔
      (∀ (lam : Fin m → ℝ) (k j : Fin m),
        Summable fun l : ℕ ↦ (μ k j l).toReal * Real.exp (lam j * (l : ℝ))) ∧
        (∀ (k j : Fin m) (l : ℕ), 0 < (μ k j l).toReal) := Iff.rfl

/-- Global finite exponential moments together with positivity at `{0, 1, 2}` (satisfied both by
`StrongOffspringAssumption` and by finite truncations on `{0, ..., M}` with `M ≥ 2`). -/
def GlobalMGFSupportTwo {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) : Prop :=
  (∀ (lam : Fin m → ℝ) (k j : Fin m),
    Summable fun l : ℕ ↦ (μ k j l).toReal * Real.exp (lam j * (l : ℝ))) ∧
    (∀ (k j : Fin m) (l : ℕ), l ≤ 2 → 0 < (μ k j l).toReal)

theorem globalMGFSupportTwo_def {m : ℕ} (μ : Fin m → Fin m → PMF ℕ) :
    GlobalMGFSupportTwo μ ↔
      (∀ (lam : Fin m → ℝ) (k j : Fin m),
        Summable fun l : ℕ ↦ (μ k j l).toReal * Real.exp (lam j * (l : ℝ))) ∧
        (∀ (k j : Fin m) (l : ℕ), l ≤ 2 → 0 < (μ k j l).toReal) := Iff.rfl

/-- Any offspring family with finite exponential moments everywhere satisfies the local
exponential-moment condition of `OffspringAssumption`. -/
theorem StrongOffspringAssumption.toOffspringAssumption {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (h : StrongOffspringAssumption μ) : OffspringAssumption μ :=
  ⟨⟨1, zero_lt_one, fun lam _ k j ↦ h.1 lam k j⟩, h.2⟩

/-- Any offspring family satisfying `StrongOffspringAssumption` satisfies `GlobalMGFSupportTwo`. -/
theorem StrongOffspringAssumption.toGlobalMGFSupportTwo {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (h : StrongOffspringAssumption μ) : GlobalMGFSupportTwo μ :=
  ⟨h.1, fun k j l _ ↦ h.2 k j l⟩

/-- Under `GlobalMGFSupportTwo`, the joint moment generating function `offspringMGF μ i lam`
factorizes as a product of marginal moment generating functions at every `lam : Fin m → ℝ`. -/
theorem GlobalMGFSupportTwo.offspringMGF_eq_prod {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (h : GlobalMGFSupportTwo μ) (i : Fin m) (lam : Fin m → ℝ) :
    offspringMGF μ i lam = ∏ j : Fin m, marginalMGF (μ i j) (lam j) :=
  Papers.arxiv_2503_22518.offspringMGF_eq_prod μ i lam fun j ↦ h.1 lam i j

/-- Under `StrongOffspringAssumption`, the joint moment generating function `offspringMGF μ i lam`
factorizes as a product of marginal moment generating functions at every `lam : Fin m → ℝ`. -/
theorem StrongOffspringAssumption.offspringMGF_eq_prod {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (h : StrongOffspringAssumption μ) (i : Fin m) (lam : Fin m → ℝ) :
    offspringMGF μ i lam = ∏ j : Fin m, marginalMGF (μ i j) (lam j) :=
  h.toGlobalMGFSupportTwo.offspringMGF_eq_prod i lam

/-- Under `GlobalMGFSupportTwo` (in particular under `StrongOffspringAssumption`), `rateFunction`
equals the unconstrained supremum over `Fin m → ℝ`. -/
theorem GlobalMGFSupportTwo.rateFunction_eq_sSup_range {m : ℕ} {μ : Fin m → Fin m → PMF ℕ}
    (h : GlobalMGFSupportTwo μ) (ρ : StdSimplex ℝ (Fin m)) :
    rateFunction μ ρ = sSup (Set.range fun lam : Fin m → ℝ ↦
      (∑ j : Fin m, lam j * ρ.weights j) -
        ∑ k : Fin m, ρ.weights k * Real.log (offspringMGF μ k lam)) := by
  rw [rateFunction_def]
  have huniv : {lam : Fin m → ℝ | ∀ k : Fin m, 0 < ρ.weights k → SummableOffspringMGF μ k lam} =
      Set.univ :=
    Set.eq_univ_iff_forall.mpr fun lam k _ ↦
      (summableOffspringMGF_iff_marginal μ k lam).mpr fun j ↦ h.1 lam k j
  rw [huniv, Set.image_univ]

/-! ### 4. Concrete `m = 2` Poisson-type non-vacuity witness -/

private lemma summable_pow_div_factorial (x : ℝ) :
    Summable fun l : ℕ ↦ x ^ l / (l.factorial : ℝ) :=
  NormedSpace.expSeries_div_summable x

private lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun l : ℕ ↦ x ^ l / (l.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma hasSum_poissonOne_real :
    HasSum (fun l : ℕ ↦ Real.exp (-1) / (l.factorial : ℝ)) 1 := by
  have h1 := (hasSum_pow_div_factorial 1).mul_left (Real.exp (-1))
  have hexp : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hexp] at h1
  refine h1.congr fun l ↦ ?_
  simp [div_eq_mul_inv]

private lemma hasSum_poissonOne_ennreal :
    HasSum (fun l : ℕ ↦ ENNReal.ofReal (Real.exp (-1) / (l.factorial : ℝ))) 1 := by
  have hnn : ∀ l : ℕ, 0 ≤ Real.exp (-1) / (l.factorial : ℝ) :=
    fun l ↦ div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)
  have hfun1 : (fun l : ℕ ↦ (Real.toNNReal (Real.exp (-1) / (l.factorial : ℝ)) : ℝ)) =
      fun l : ℕ ↦ Real.exp (-1) / (l.factorial : ℝ) :=
    funext fun l ↦ Real.coe_toNNReal _ (hnn l)
  have hcoe : HasSum (fun l : ℕ ↦ Real.toNNReal (Real.exp (-1) / (l.factorial : ℝ))) 1 := by
    rw [← NNReal.hasSum_coe, hfun1]
    exact hasSum_poissonOne_real
  exact ENNReal.hasSum_coe.mpr hcoe

private def poissonOnePMF : PMF ℕ :=
  ⟨fun l ↦ ENNReal.ofReal (Real.exp (-1) / (l.factorial : ℝ)), hasSum_poissonOne_ennreal⟩

private lemma poissonOnePMF_apply_toReal (l : ℕ) :
    (poissonOnePMF l).toReal = Real.exp (-1) / (l.factorial : ℝ) :=
  ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))

private lemma poissonOnePMF_apply_toReal_pos (l : ℕ) :
    0 < (poissonOnePMF l).toReal := by
  rw [poissonOnePMF_apply_toReal]
  exact div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos l))

private lemma summable_poissonOne_mul_exp (t : ℝ) :
    Summable fun l : ℕ ↦ (poissonOnePMF l).toReal * Real.exp (t * (l : ℝ)) := by
  refine ((summable_pow_div_factorial (Real.exp t)).mul_left (Real.exp (-1))).congr fun l ↦ ?_
  rw [poissonOnePMF_apply_toReal, mul_comm t (l : ℝ), Real.exp_nat_mul]
  ring

private def uniformFin2Simplex : StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ)
  nonneg _ := by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp

/-- Concrete intended-domain non-vacuity witness on `m = 2` types: a two-type unit-rate Poisson
offspring family `μ`, uniform root distribution `p = (1/2, 1/2)`, interior target direction
`ρ = (1/2, 1/2)`, and balanced sequence `nSeq N = (N + 1, N + 1)` jointly satisfy
`StrongOffspringAssumption`, `OffspringAssumption`, `SequenceAssumption`, and strict positivity
of `ρ`. -/
theorem exists_nondegenerate_multitype_setting :
    ∃ (μ : Fin 2 → Fin 2 → PMF ℕ) (p ρ : StdSimplex ℝ (Fin 2)) (nSeq : ℕ → (Fin 2 → ℕ)),
      (∀ (k j : Fin 2) (l : ℕ), (μ k j l).toReal = Real.exp (-1) / (l.factorial : ℝ)) ∧
      (∀ j : Fin 2, p.weights j = 1 / 2) ∧
      (∀ j : Fin 2, ρ.weights j = 1 / 2) ∧
      (∀ N : ℕ, nSeq N = fun _ ↦ N + 1) ∧
      StrongOffspringAssumption μ ∧
      OffspringAssumption μ ∧
      SequenceAssumption nSeq ρ ∧
      (∀ j : Fin 2, 0 < ρ.weights j) := by
  let μ : Fin 2 → Fin 2 → PMF ℕ := fun _ _ ↦ poissonOnePMF
  let nSeq : ℕ → (Fin 2 → ℕ) := fun N _ ↦ N + 1
  have hStrong : StrongOffspringAssumption μ :=
    ⟨fun lam _ j ↦ summable_poissonOne_mul_exp (lam j),
      fun _ _ l ↦ poissonOnePMF_apply_toReal_pos l⟩
  have hSeq : SequenceAssumption nSeq uniformFin2Simplex := by
    refine ⟨?_, 0, le_rfl, fun N ↦ ?_⟩
    · have hsz : (fun N ↦ totalSize (nSeq N)) = fun N ↦ 2 * (N + 1) := by
        ext N
        simp [totalSize_def, nSeq, two_mul]
      rw [hsz]
      exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    · have hzero : (fun j : Fin 2 ↦
          (nSeq N j : ℝ) - (totalSize (nSeq N) : ℝ) * uniformFin2Simplex.weights j) = 0 := by
        ext j
        simp only [nSeq, totalSize_def, uniformFin2Simplex, Fin.sum_univ_two, Pi.zero_apply,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        push_cast
        ring
      rw [hzero]
      simp
  have hp_val : ∀ j : Fin 2, uniformFin2Simplex.weights j = 1 / 2 := fun j ↦ by
    simp [uniformFin2Simplex]
  exact ⟨μ, uniformFin2Simplex, uniformFin2Simplex, nSeq,
    fun _ _ l ↦ poissonOnePMF_apply_toReal l, hp_val, hp_val, fun _ ↦ rfl,
    hStrong, hStrong.toOffspringAssumption, hSeq, fun j ↦ by rw [hp_val j]; norm_num⟩

end Papers.arxiv_2503_22518
