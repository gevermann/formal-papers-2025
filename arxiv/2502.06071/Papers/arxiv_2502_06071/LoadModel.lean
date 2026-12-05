module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06071.CongestionModel
public import PaperLib.Optimization.Combinatorial.DiscreteConvex

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive

/-!
# Load Profile Space, Unlabeled Chain, Particle-Hole Duality, and Log M-Concavity

This module formalizes the unlabeled load profile space $\Xi_{n, S, \kappa}$, the load-profile
Markov chain and its pushforward intertwining with the Glauber dynamics, conditional binomial
stationary distribution $\pi_n$, particle-hole duality, and log M-concavity under standard Lean
axioms.

## Main declarations

* `LoadSpace`, `toLoad`, `factorial_prod_mul_card_toLoad_fiber`, `surjective_toLoad`,
  `nonempty_loadSpace_iff`, `IsLoadStep`, `loadMatrix`, `loadKernel`.
* `sum_glauberMatrix_toLoad_eq_loadMatrix`, `glauberMatrix_mul_detKernel_toLoad`,
  `vecMul_glauberMatrix_pow_toLoad`, `loadStationaryDist`, `loadStationaryDist_eq_choose_prod`,
  `loadStationaryDist_eq_cond_binomial`, `sum_gibbsDist_toLoad_eq_loadStationaryDist`,
  `isReversibleMeasure_loadMatrix_loadStationaryDist`, `isIrreducible_loadMatrix`,
  `isAperiodic_loadMatrix`, `isPrimitive_loadMatrix`, `loadMaxTvDist`, `loadMixingTime`.
* `dualLoad`, `loadStationaryDist_dualLoad`, `loadMatrix_dualLoad_mul_eq`, `IsLogMConcave`,
  `extendLoadDist`, `isLogMConcave_extendLoadDist_of_convex`, `isLogMConcave_loadStationaryDist`,
  `negLogPotential`, `isLogMConcave_iff_discreteConvex`,
  `discreteConvex_negLogPotential_loadStationaryDist`.

## Source correspondence

`20250207congestion.tex` (`arXiv:2502.06071`):
* `\label{Sec:introduction}`, `\label{Sec:setting}` (lines 151–238,
  310–348).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_06071

private lemma update_eq_of_adj {Q n : ℕ} (σ τ : Fin n → Fin Q) (i : Fin n)
    (hadj : ∀ j : Fin n, j ≠ i → σ j = τ j) : Function.update σ i (τ i) = τ := by
  ext j; by_cases hji : j = i
  · subst hji; simp
  · simp [hji, hadj j hji]

private lemma mem_rowStochastic_toNNReal {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    (Matrix.of fun x y ↦ Real.toNNReal (P x y)) ∈ Matrix.rowStochastic ℝ≥0 S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ by positivity, fun x ↦ NNReal.eq ?_⟩
  rw [NNReal.coe_sum, NNReal.coe_one, ← hP.row_sum x]
  exact Finset.sum_congr rfl fun y _ ↦ Real.coe_toNNReal _ (hP.nonneg x y)

private lemma pow_diag_pos_of_diag_pos {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hnn : ∀ x y, 0 ≤ P x y) (hdiag : ∀ x, 0 < P x x) (x : S) (k : ℕ) : 0 < (P ^ k) x x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos ih (hdiag x))
      (Finset.single_le_sum (fun y _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnn k x y) (hnn y x))
        (Finset.mem_univ x))

private lemma eq_of_isPrimitive_stationary {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hprim : P.IsPrimitive) (hstoch : IsStochasticMatrix P)
    {π ν : S → ℝ} (hπ_stat : IsStationaryMeasure P π) (hπ_prob : IsProbDist π)
    (hν_stat : IsStationaryMeasure P ν) (hν_prob : IsProbDist ν) : ν = π := by
  have htend := hprim.tendsto_maxTvDist hstoch hπ_stat hπ_prob
  have hconst : ∀ t : ℕ, tvDistVec ν π ≤ P.maxTvDist π t := fun t ↦ by
    rw [← hν_stat.pow t]; exact Matrix.tvDistVec_vecMul_pow_le_maxTvDist P π t hν_prob
  exact tvDistVec_eq_zero_iff.mp
    (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hconst)) (tvDistVec_nonneg _ _))

/-! ### 2. Load Profile Space, Unlabeled Chain, Duality, and Log M-Concavity -/

/-- Space of unlabeled load profiles
$\Xi_{n, S, \kappa} = \{\xi \in \{0, \dots, \kappa\}^S : \sum_{v \in S} \xi_v = n\}$. -/
def LoadSpace (Q n κ : ℕ) : Type := {ξ : Fin Q → ℕ // (∀ v : Fin Q, ξ v ≤ κ) ∧ ∑ v : Fin Q, ξ v = n}
/-- Extensionality for `LoadSpace`. -/
lemma LoadSpace.ext {Q n κ : ℕ} {ξ η : LoadSpace Q n κ} (h : ξ.1 = η.1) : ξ = η := Subtype.ext h
instance instDecidableEqLoadSpace (Q n κ : ℕ) : DecidableEq (LoadSpace Q n κ) :=
  inferInstanceAs (DecidableEq {ξ : Fin Q → ℕ // (∀ v : Fin Q, ξ v ≤ κ) ∧ ∑ v : Fin Q, ξ v = n})
noncomputable instance instFintypeLoadSpace (Q n κ : ℕ) : Fintype (LoadSpace Q n κ) :=
  Fintype.ofInjective
    (fun (ξ : LoadSpace Q n κ) (v : Fin Q) ↦ (⟨ξ.1 v, Nat.lt_succ_of_le (ξ.2.1 v)⟩ : Fin (κ + 1)))
    fun _ _ h ↦ Subtype.ext (funext fun v ↦ congrArg Fin.val (congrFun h v))
instance instMeasurableSpaceLoadSpace (Q n κ : ℕ) : MeasurableSpace (LoadSpace Q n κ) := ⊤
instance instDiscreteMeasurableSpaceLoadSpace (Q n κ : ℕ) :
    DiscreteMeasurableSpace (LoadSpace Q n κ) := ⟨fun _ ↦ trivial⟩

/-- Canonical load-profile projection $\sigma \mapsto (\xi_v(\sigma))_{v \in S}$. -/
def toLoad {Q n κ : ℕ} (σ : ConfigSpace Q n κ) : LoadSpace Q n κ :=
  ⟨loadCount σ.1, σ.2, sum_loadCount σ.1⟩
/-- Definitional equality for `toLoad`. -/
lemma toLoad_def {Q n κ : ℕ} (σ : ConfigSpace Q n κ) :
    toLoad σ = ⟨loadCount σ.1, σ.2, sum_loadCount σ.1⟩ := rfl
/-- Coordinatewise evaluation of `toLoad`. -/
@[simp, grind =]
lemma toLoad_apply {Q n κ : ℕ} (σ : ConfigSpace Q n κ) (v : Fin Q) :
    (toLoad σ).1 v = loadCount σ.1 v := rfl

private lemma loadCount_snoc {Q n : ℕ} (σ' : Fin n → Fin Q) (w v : Fin Q) :
    loadCount (Fin.snoc (α := fun _ ↦ Fin Q) σ' w) v =
      loadCount σ' v + if v = w then 1 else 0 := by
  classical
  let f : Fin (n + 1) := Fin.last n
  have hsplit : (Finset.univ : Finset (Fin (n + 1))) =
      insert f (Finset.univ.image Fin.castSucc) := by
    ext x; refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ x⟩
    rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_insert_self _ _
  have hnotmem : f ∉ Finset.univ.image (Fin.castSucc : Fin n → Fin (n + 1)) := by simp [f]
  rw [loadCount_apply, hsplit, Finset.filter_insert]
  have himg : ((Finset.univ.image Fin.castSucc).filter
      (fun i : Fin (n + 1) ↦ Fin.snoc (α := fun _ ↦ Fin Q) σ' w i = v)).card = loadCount σ' v := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (Fin.castSucc_injective n),
      loadCount_apply]
    exact congrArg Finset.card (Finset.ext fun i ↦ by simp [Fin.snoc_castSucc])
  by_cases hvw : v = w
  · subst hvw
    have hf_eq : Fin.snoc (α := fun _ ↦ Fin Q) σ' v f = v := by simp [f, Fin.snoc_last]
    rw [ite_eq_left hf_eq, Finset.card_insert_of_notMem
      (fun hm ↦ hnotmem (Finset.mem_of_mem_filter f hm)), himg, ite_eq_left rfl, add_comm]
  · have hf_ne : Fin.snoc (α := fun _ ↦ Fin Q) σ' w f ≠ v := by
      simpa [f, Fin.snoc_last] using Ne.symm hvw
    rw [ite_eq_right hf_ne, himg, ite_eq_right hvw, add_zero]

private lemma factorial_prod_mul_card_loadCount_fiber {Q : ℕ} :
    ∀ (n : ℕ) (ξ : Fin Q → ℕ), ∑ v : Fin Q, ξ v = n →
      (∏ v : Fin Q, (ξ v).factorial) *
        (Finset.univ.filter (fun σ : Fin n → Fin Q ↦ loadCount σ = ξ)).card = n.factorial
  | 0, ξ, hsum => by
    have hξ : ξ = 0 := funext fun v ↦ (Finset.sum_eq_zero_iff.mp hsum) v (Finset.mem_univ v)
    subst hξ
    have hall : Finset.univ.filter (fun σ : Fin 0 → Fin Q ↦ loadCount σ = 0) = {Fin.elim0} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i,
        fun _ ↦ funext fun v ↦ by simp [loadCount_apply]⟩
    rw [hall, Finset.card_singleton]; simp
  | n + 1, ξ, hsum => by
    classical
    let F := Finset.univ.filter (fun σ : Fin (n + 1) → Fin Q ↦ loadCount σ = ξ)
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ ↦ σ (Fin.last n)) (s := F) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
    have hterm : ∀ w : Fin Q,
        (∏ v : Fin Q, (ξ v).factorial) * (F.filter (fun σ ↦ σ (Fin.last n) = w)).card =
          ξ w * n.factorial := fun w ↦ by
      by_cases hw0 : ξ w = 0
      · have hemp : F.filter (fun σ ↦ σ (Fin.last n) = w) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ ↦ by
            have hload : loadCount σ = ξ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
            have hlast : σ (Fin.last n) = w := (Finset.mem_filter.mp hσ).2
            have hpos : 1 ≤ loadCount σ (σ (Fin.last n)) :=
              Finset.card_pos.mpr ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            rw [hload, hlast, hw0] at hpos; omega
        simp [hemp, hw0]
      · have hw_pos : 1 ≤ ξ w := Nat.pos_of_ne_zero hw0
        let ξ' : Fin Q → ℕ := Function.update ξ w (ξ w - 1)
        have hsum' : ∑ v : Fin Q, ξ' v = n := by
          have h1 := Finset.add_sum_erase Finset.univ ξ' (Finset.mem_univ w)
          have h2 := Finset.add_sum_erase Finset.univ ξ (Finset.mem_univ w)
          have herase : ∑ v ∈ Finset.univ.erase w, ξ' v = ∑ v ∈ Finset.univ.erase w, ξ v :=
            Finset.sum_congr rfl fun v hv ↦ by simp [ξ', (Finset.mem_erase.mp hv).1]
          have hw' : ξ' w = ξ w - 1 := by simp [ξ']
          omega
        have hcard_eq : (F.filter (fun σ ↦ σ (Fin.last n) = w)).card =
            (Finset.univ.filter (fun σ' : Fin n → Fin Q ↦ loadCount σ' = ξ')).card :=
          Finset.card_bij (fun σ _ ↦ Fin.init σ)
            (fun σ hσ ↦ by
              have hload : loadCount σ = ξ := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
              have hlast : σ (Fin.last n) = w := (Finset.mem_filter.mp hσ).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun v ↦ ?_⟩
              have hcnt := loadCount_snoc (Fin.init σ) w v
              rw [show Fin.snoc (α := fun _ ↦ Fin Q) (Fin.init σ) w = σ by
                rw [← hlast]; exact Fin.snoc_init_self σ, hload] at hcnt
              by_cases hvw : v = w
              · subst hvw; simp [ξ'] at hcnt ⊢; omega
              · simp [ξ', hvw] at hcnt ⊢; omega)
            (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ by
              rw [← Fin.snoc_init_self σ₁, ← Fin.snoc_init_self σ₂, heq,
                (Finset.mem_filter.mp hσ₁).2, (Finset.mem_filter.mp hσ₂).2])
            (fun σ' hσ' ↦ ⟨Fin.snoc (α := fun _ ↦ Fin Q) σ' w,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun v ↦ by
                rw [loadCount_snoc, (Finset.mem_filter.mp hσ').2]
                by_cases hvw : v = w
                · subst hvw; simp [ξ']; omega
                · simp [ξ', hvw]⟩, Fin.snoc_last _ _⟩, by simp⟩)
        have hprod_eq : ∏ v : Fin Q, (ξ v).factorial = ξ w * ∏ v : Fin Q, (ξ' v).factorial := by
          have hrest : ∏ v ∈ Finset.univ.erase w, (ξ v).factorial =
              ∏ v ∈ Finset.univ.erase w, (ξ' v).factorial :=
            Finset.prod_congr rfl fun v hv ↦ by
              dsimp only [ξ']; rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]
          have hfac : (ξ w).factorial = ξ w * (ξ' w).factorial := by
            simp only [ξ', Function.update_self]
            conv_lhs => rw [show ξ w = (ξ w - 1) + 1 by omega, Nat.factorial_succ]
            rw [show (ξ w - 1) + 1 = ξ w by omega]
          rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ (ξ v).factorial) (Finset.mem_univ w),
            ← Finset.mul_prod_erase Finset.univ (fun v ↦ (ξ' v).factorial) (Finset.mem_univ w),
            hrest, hfac, mul_assoc]
        rw [hcard_eq, hprod_eq, mul_assoc, factorial_prod_mul_card_loadCount_fiber n ξ' hsum']
    simp_rw [hterm, ← Finset.sum_mul, hsum, Nat.factorial_succ]

/-- Multinomial fiber identity:
$(\prod_v \xi_v!) \cdot \#\{\sigma \in \mathcal{S}_n : \mathrm{toLoad}(\sigma) = \xi\} = n!$. -/
theorem factorial_prod_mul_card_toLoad_fiber {Q n κ : ℕ} (ξ : LoadSpace Q n κ) :
    (∏ v : Fin Q, (ξ.1 v).factorial) *
      (Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoad σ = ξ)).card = n.factorial := by
  have hcard : (Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoad σ = ξ)).card =
      (Finset.univ.filter (fun σ : Fin n → Fin Q ↦ loadCount σ = ξ.1)).card :=
    Finset.card_bij (fun σ _ ↦ σ.1)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        congrArg Subtype.val (Finset.mem_filter.mp hσ).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun σ hσ ↦ let hload := (Finset.mem_filter.mp hσ).2
        ⟨⟨σ, fun v ↦ hload ▸ ξ.2.1 v⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hload⟩, rfl⟩)
  rw [hcard]; exact factorial_prod_mul_card_loadCount_fiber n ξ.1 ξ.2.2

/-- The load-profile projection `toLoad : ConfigSpace Q n κ → LoadSpace Q n κ` is surjective. -/
theorem surjective_toLoad (Q n κ : ℕ) :
    Function.Surjective (toLoad (Q := Q) (n := n) (κ := κ)) := fun ξ ↦ by
  have hpos : 0 < (Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoad σ = ξ)).card := by
    by_contra h0; rw [Nat.not_lt, Nat.le_zero] at h0
    have hmul := factorial_prod_mul_card_toLoad_fiber ξ
    rw [h0, mul_zero] at hmul; exact Nat.factorial_ne_zero n hmul.symm
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos; exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

/-- `LoadSpace Q n κ` is nonempty if and only if $n \le \kappa Q$. -/
theorem nonempty_loadSpace_iff {Q n κ : ℕ} : Nonempty (LoadSpace Q n κ) ↔ n ≤ κ * Q :=
  ⟨fun ⟨ξ⟩ ↦ let ⟨σ, _⟩ := surjective_toLoad Q n κ ξ; le_mul_of_configSpace σ,
   fun h ↦ let ⟨σ⟩ := nonempty_configSpace_of_le h; ⟨toLoad σ⟩⟩

/-- Predicate stating that $\xi'$ is obtained from $\xi$ by decrementing $v_-$ by $1$ and
incrementing $v_+ \ne v_-$ by $1$. -/
def IsLoadStep {Q : ℕ} (ξ ξ' : Fin Q → ℕ) (vMinus vPlus : Fin Q) : Prop :=
  vMinus ≠ vPlus ∧ ξ' vMinus + 1 = ξ vMinus ∧ ξ' vPlus = ξ vPlus + 1 ∧
    ∀ v : Fin Q, v ≠ vMinus → v ≠ vPlus → ξ' v = ξ v
instance instDecidableIsLoadStep {Q : ℕ} (ξ ξ' : Fin Q → ℕ) (vMinus vPlus : Fin Q) :
    Decidable (IsLoadStep ξ ξ' vMinus vPlus) := by unfold IsLoadStep; infer_instance

/-- Symmetry of `IsLoadStep` upon swapping $(v_-, v_+)$ and $(\xi, \xi')$. -/
lemma IsLoadStep.symm {Q : ℕ} {ξ ξ' : Fin Q → ℕ} {vMinus vPlus : Fin Q}
    (h : IsLoadStep ξ ξ' vMinus vPlus) : IsLoadStep ξ' ξ vPlus vMinus :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, fun v hv1 hv2 ↦ (h.2.2.2 v hv2 hv1).symm⟩

/-- Uniqueness of the decrement/increment pair $(v_-, v_+)$ for $\xi \to \xi'$. -/
lemma IsLoadStep.unique {Q : ℕ} {ξ ξ' : Fin Q → ℕ} {v₁ w₁ v₂ w₂ : Fin Q}
    (h₁ : IsLoadStep ξ ξ' v₁ w₁) (h₂ : IsLoadStep ξ ξ' v₂ w₂) : v₁ = v₂ ∧ w₁ = w₂ :=
  ⟨by by_contra hne; by_cases hvw : v₁ = w₂ <;> [subst hvw; have := h₂.2.2.2 v₁ hne hvw] <;>
        linarith [h₁.2.1, h₂.2.2.1],
   by by_contra hne; by_cases hwv : w₁ = v₂ <;> [subst hwv; have := h₂.2.2.2 w₁ hwv hne] <;>
        linarith [h₁.2.2.1, h₂.2.1]⟩

private lemma isLoadStep_of_adj {Q n κ : ℕ} {σ σ' : ConfigSpace Q n κ}
    (hload_ne : toLoad σ ≠ toLoad σ') (i : Fin n) (hadj : ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j) :
    IsLoadStep (toLoad σ).1 (toLoad σ').1 (σ.1 i) (σ'.1 i) := by
  have hne_i : σ'.1 i ≠ σ.1 i := fun heq ↦ hload_ne (congrArg toLoad
    (Subtype.ext (funext fun j ↦ if hji : j = i then hji ▸ heq.symm else hadj j hji)))
  have hupd := update_eq_of_adj σ.1 σ'.1 i hadj
  refine ⟨hne_i.symm, ?_, ?_, fun v hv1 hv2 ↦ ?_⟩
  · simpa only [toLoad_apply, hupd] using loadCount_update_source σ.1 i hne_i
  · simpa only [toLoad_apply, hupd] using loadCount_update_target σ.1 i hne_i
  · simpa only [toLoad_apply, hupd] using loadCount_update_other σ.1 i hv1 hv2

/-- Transition matrix of the unlabeled load-profile Markov chain on `LoadSpace Q n κ`. -/
noncomputable def loadMatrix (Q n κ : ℕ) : Matrix (LoadSpace Q n κ) (LoadSpace Q n κ) ℝ :=
  if n = 0 then 1
  else Matrix.of fun ξ ξ' ↦
    if ξ = ξ' then
      ∑ v : Fin Q, ((ξ.1 v : ℝ) / (n : ℝ)) *
        ((1 + (κ : ℝ) - (ξ.1 v : ℝ)) / (1 + (κ * Q : ℝ) - (n : ℝ)))
    else
      ∑ p : Fin Q × Fin Q,
        if IsLoadStep ξ.1 ξ'.1 p.1 p.2 then
          ((ξ.1 p.1 : ℝ) / (n : ℝ)) * (((κ - ξ.1 p.2 : ℕ) : ℝ) / (1 + (κ * Q : ℝ) - (n : ℝ)))
        else 0
/-- Definitional equality for `loadMatrix`. -/
lemma loadMatrix_def (Q n κ : ℕ) :
    loadMatrix Q n κ =
      if n = 0 then 1
      else Matrix.of fun ξ ξ' ↦
        if ξ = ξ' then
          ∑ v : Fin Q, ((ξ.1 v : ℝ) / (n : ℝ)) *
            ((1 + (κ : ℝ) - (ξ.1 v : ℝ)) / (1 + (κ * Q : ℝ) - (n : ℝ)))
        else
          ∑ p : Fin Q × Fin Q,
            if IsLoadStep ξ.1 ξ'.1 p.1 p.2 then
              ((ξ.1 p.1 : ℝ) / (n : ℝ)) *
                (((κ - ξ.1 p.2 : ℕ) : ℝ) / (1 + (κ * Q : ℝ) - (n : ℝ)))
            else 0 := rfl
/-- At $n = 0$, `loadMatrix` is the identity matrix. -/
@[simp, grind =]
lemma loadMatrix_zero (Q κ : ℕ) : loadMatrix Q 0 κ = 1 := by simp [loadMatrix_def]

/-- Diagonal holding probability formula for `loadMatrix` when $0 < n$. -/
theorem loadMatrix_apply_diag {Q n κ : ℕ} (hn : 0 < n) (ξ : LoadSpace Q n κ) :
    loadMatrix Q n κ ξ ξ =
      ∑ v : Fin Q, ((ξ.1 v : ℝ) / (n : ℝ)) *
        ((1 + (κ : ℝ) - (ξ.1 v : ℝ)) / (1 + (κ * Q : ℝ) - (n : ℝ))) := by
  simp [loadMatrix_def, hn.ne']

/-- Off-diagonal transition probability of `loadMatrix` along $(v_-, v_+)$. -/
theorem loadMatrix_apply_of_isLoadStep {Q n κ : ℕ} {ξ ξ' : LoadSpace Q n κ}
    {vMinus vPlus : Fin Q} (hstep : IsLoadStep ξ.1 ξ'.1 vMinus vPlus) :
    loadMatrix Q n κ ξ ξ' =
      ((ξ.1 vMinus : ℝ) / (n : ℝ)) *
        (((κ - ξ.1 vPlus : ℕ) : ℝ) / (1 + (κ * Q : ℝ) - (n : ℝ))) := by
  have hn : n ≠ 0 := fun h0 ↦ by
    have hsum0 : ∑ v : Fin Q, ξ.1 v = 0 := ξ.2.2.trans h0
    have hv := (Finset.sum_eq_zero_iff.mp hsum0) vMinus (Finset.mem_univ _)
    linarith [hstep.2.1]
  have hne : ξ ≠ ξ' := fun heq ↦ by
    have := congrFun (congrArg Subtype.val heq) vMinus; linarith [hstep.2.1]
  rw [loadMatrix_def, ite_eq_right hn, Matrix.of_apply, ite_eq_right hne,
    Fintype.sum_eq_single (vMinus, vPlus) (fun p hp ↦ ite_eq_right fun hs ↦
      hp (Prod.ext (hs.unique hstep).1 (hs.unique hstep).2))]
  dsimp only; rw [ite_eq_left hstep]

/-- Off-diagonal entries of `loadMatrix` vanish when no single-particle load step connects
$\xi \ne \xi'$. -/
theorem loadMatrix_apply_of_not_isLoadStep {Q n κ : ℕ} {ξ ξ' : LoadSpace Q n κ}
    (hne : ξ ≠ ξ') (hnot : ∀ vMinus vPlus : Fin Q, ¬ IsLoadStep ξ.1 ξ'.1 vMinus vPlus) :
    loadMatrix Q n κ ξ ξ' = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Subtype.ext (funext fun v ↦ by
      have h1 := (Finset.sum_eq_zero_iff.mp ξ.2.2) v (Finset.mem_univ v)
      have h2 := (Finset.sum_eq_zero_iff.mp ξ'.2.2) v (Finset.mem_univ v); omega)) hne
  · rw [loadMatrix_def, ite_eq_right hn.ne', Matrix.of_apply, ite_eq_right hne]
    exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right (hnot p.1 p.2)

/-- Exact Markov lumping identity: summing `glauberMatrix Q n κ σ σ'` over `toLoad σ' = ξ'` equals
`loadMatrix Q n κ (toLoad σ) ξ'`. -/
theorem sum_glauberMatrix_toLoad_eq_loadMatrix {Q n κ : ℕ} (σ : ConfigSpace Q n κ)
    (ξ' : LoadSpace Q n κ) :
    (∑ σ' ∈ Finset.univ.filter (fun σ' : ConfigSpace Q n κ ↦ toLoad σ' = ξ'),
        glauberMatrix Q n κ σ σ') = loadMatrix Q n κ (toLoad σ) ξ' := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hξ : ξ' = toLoad σ := Subtype.ext (funext fun v ↦ by
      have h1 := (Finset.sum_eq_zero_iff.mp ξ'.2.2) v (Finset.mem_univ v)
      have h2 := (Finset.sum_eq_zero_iff.mp (toLoad σ).2.2) v (Finset.mem_univ v); omega)
    subst hξ
    have hset : Finset.univ.filter (fun σ' : ConfigSpace Q 0 κ ↦ toLoad σ' = toLoad σ) = {σ} := by
      ext σ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i), fun h ↦ h ▸ rfl⟩
    simp [hset, glauberMatrix_zero, loadMatrix_zero]
  · by_cases hdiag : ξ' = toLoad σ
    · subst hdiag
      let F₀ := Finset.univ.filter (fun σ' : ConfigSpace Q n κ ↦ toLoad σ' = toLoad σ)
      have honly : ∀ σ' ∈ F₀, σ' ≠ σ → glauberMatrix Q n κ σ σ' = 0 := fun σ' hσ' hne ↦
        glauberMatrix_apply_of_not_adj hne.symm fun ⟨i, hadj⟩ ↦ by
          have hvi : σ'.1 i ≠ σ.1 i := fun heq ↦ hne (Subtype.ext (funext fun j ↦
            if hji : j = i then hji ▸ heq else (hadj j hji).symm))
          have hcnt := loadCount_update_target σ.1 i hvi
          rw [update_eq_of_adj σ.1 σ'.1 i hadj] at hcnt
          have hload := congrFun (congrArg Subtype.val (Finset.mem_filter.mp hσ').2) (σ'.1 i)
          dsimp only [toLoad] at hload; omega
      have hmem₀ : σ ∈ F₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ σ, rfl⟩
      rw [Finset.sum_eq_single_of_mem σ hmem₀ honly,
        glauberMatrix_apply_diag hn σ, loadMatrix_apply_diag hn (toLoad σ)]
      let term : Fin Q → ℝ := fun v ↦
        (1 + (κ : ℝ) - (loadCount σ.1 v : ℝ)) / ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ)))
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := σ.1)
        (f := fun i : Fin n ↦ term (σ.1 i)) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_congr rfl fun i (hi : i ∈ Finset.univ.filter (fun i ↦ σ.1 i = v)) ↦
        congrArg term (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul,
        ← loadCount_apply]
      dsimp only [term, toLoad]
      rw [div_eq_mul_inv, mul_inv]; ring
    · have hload_ne_of_mem : ∀ {τ : ConfigSpace Q n κ}, toLoad τ = ξ' → toLoad σ ≠ toLoad τ :=
        fun hτ heq ↦ hdiag (hτ.symm.trans heq.symm)
      by_cases hex : ∃ vMinus vPlus : Fin Q, IsLoadStep (toLoad σ).1 ξ'.1 vMinus vPlus
      · obtain ⟨vMinus, vPlus, hstep⟩ := hex
        rw [loadMatrix_apply_of_isLoadStep hstep]
        have hcap : loadCount σ.1 vPlus < κ := by
          have h1 : ξ'.1 vPlus = loadCount σ.1 vPlus + 1 := hstep.2.2.1
          have := ξ'.2.1 vPlus; omega
        let S_i := Finset.univ.filter (fun i : Fin n ↦ σ.1 i = vMinus)
        let S_adj := (Finset.univ.filter (fun σ' : ConfigSpace Q n κ ↦ toLoad σ' = ξ')).filter
          (fun σ' ↦ ∃ i : Fin n, ∀ j : Fin n, j ≠ i → σ.1 j = σ'.1 j)
        have hsub : (∑ σ' ∈ Finset.univ.filter (fun σ' : ConfigSpace Q n κ ↦ toLoad σ' = ξ'),
            glauberMatrix Q n κ σ σ') = ∑ σ' ∈ S_adj, glauberMatrix Q n κ σ σ' :=
          (Finset.sum_subset (Finset.filter_subset _ _) fun σ' hσ' hnot ↦
            glauberMatrix_apply_of_not_adj
              (fun hσσ' ↦ hload_ne_of_mem (Finset.mem_filter.mp hσ').2 (congrArg toLoad hσσ'))
              fun hex_i ↦ hnot (Finset.mem_filter.mpr ⟨hσ', hex_i⟩)).symm
        have hbij : ∑ _ ∈ S_i, ((κ - loadCount σ.1 vPlus : ℕ) : ℝ) /
              ((n : ℝ) * (1 + (κ * Q : ℝ) - (n : ℝ))) =
            ∑ σ' ∈ S_adj, glauberMatrix Q n κ σ σ' := by
          refine Finset.sum_bij (fun i _ ↦ updateConfig σ i vPlus (Or.inr hcap))
            (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ _ heq ↦ ?_) (fun σ' hσ' ↦ ?_) (fun i hi ↦ ?_)
          · have hi_eq : σ.1 i = vMinus := (Finset.mem_filter.mp hi).2
            have hload' : toLoad (updateConfig σ i vPlus (Or.inr hcap)) = ξ' :=
              Subtype.ext (funext fun v ↦ by
                change loadCount (Function.update σ.1 i vPlus) v = ξ'.1 v
                have hne_vp : vPlus ≠ σ.1 i := hi_eq ▸ hstep.1.symm
                by_cases hvp : v = vPlus
                · rw [hvp, loadCount_update_target σ.1 i hne_vp, hstep.2.2.1]; rfl
                · by_cases hvm : v = vMinus
                  · rw [hvm]; have hs := loadCount_update_source σ.1 i hne_vp
                    rw [hi_eq] at hs; have hst1 : ξ'.1 vMinus + 1 = loadCount σ.1 vMinus :=
                      hstep.2.1
                    omega
                  · rw [loadCount_update_other σ.1 i (hi_eq ▸ hvm) hvp]
                    exact (hstep.2.2.2 v hvm hvp).symm)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hload'⟩,
              ⟨i, fun j hji ↦ by simp [updateConfig_val, hji]⟩⟩
          · by_contra hne
            have hval := congrFun (congrArg Subtype.val heq) i₁
            simp only [updateConfig_val, Function.update_self, Function.update_of_ne hne] at hval
            exact hstep.1 ((Finset.mem_filter.mp hi₁).2.symm.trans hval.symm)
          · obtain ⟨hload_mem, i, hadj⟩ := Finset.mem_filter.mp hσ'
            have hload : toLoad σ' = ξ' := (Finset.mem_filter.mp hload_mem).2
            have hst : IsLoadStep (toLoad σ).1 ξ'.1 (σ.1 i) (σ'.1 i) :=
              hload ▸ isLoadStep_of_adj (hload_ne_of_mem hload) i hadj
            obtain ⟨hvm, hvp⟩ := hst.unique hstep
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvm⟩, Subtype.ext ?_⟩
            change Function.update σ.1 i vPlus = σ'.1
            rw [← hvp]; exact update_eq_of_adj σ.1 σ'.1 i hadj
          · have hi_eq : σ.1 i = vMinus := (Finset.mem_filter.mp hi).2
            have hne_σσ' : σ ≠ updateConfig σ i vPlus (Or.inr hcap) := fun heq ↦ by
              have hval := congrFun (congrArg Subtype.val heq) i
              simp only [updateConfig_val, Function.update_self] at hval
              exact hstep.1 (hi_eq.symm.trans hval)
            rw [glauberMatrix_apply_of_ne hn hne_σσ' i
              (fun j hji ↦ by simp [updateConfig_val, hji])]
            simp [updateConfig_val]
        rw [hsub, ← hbij, Finset.sum_const, nsmul_eq_mul]
        have hcard_i : S_i.card = (toLoad σ).1 vMinus := rfl
        rw [hcard_i]; dsimp only [toLoad]
        rw [div_eq_mul_inv, mul_inv]; ring
      · push Not at hex
        rw [loadMatrix_apply_of_not_isLoadStep (Ne.symm hdiag) hex]
        refine Finset.sum_eq_zero fun σ' hσ' ↦ ?_
        have hload : toLoad σ' = ξ' := (Finset.mem_filter.mp hσ').2
        exact glauberMatrix_apply_of_not_adj
          (fun hσσ' ↦ hload_ne_of_mem hload (congrArg toLoad hσσ')) fun ⟨i, hadj⟩ ↦
            hex (σ.1 i) (σ'.1 i) (hload ▸ isLoadStep_of_adj (hload_ne_of_mem hload) i hadj)

/-- Matrix intertwining `glauberMatrix * detKernel toLoad = detKernel toLoad * loadMatrix`. -/
theorem glauberMatrix_mul_detKernel_toLoad (Q n κ : ℕ) :
    glauberMatrix Q n κ * detKernel (R := ℝ) (toLoad (Q := Q) (n := n) (κ := κ)) =
      detKernel (R := ℝ) (toLoad (Q := Q) (n := n) (κ := κ)) * loadMatrix Q n κ := by
  ext σ ξ'
  rw [Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_eq_single (toLoad σ) (fun ξ hξ ↦ by simp [detKernel_apply, hξ.symm])]
  simp only [detKernel_apply, ↓reduceIte, one_mul, ← sum_glauberMatrix_toLoad_eq_loadMatrix σ ξ',
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun σ' _ ↦ by split_ifs <;> simp

/-- Multi-step intertwining `(glauberMatrix Q n κ ^ t) * detKernel toLoad = detKernel toLoad *
(loadMatrix Q n κ ^ t)`. -/
theorem glauberMatrix_pow_mul_detKernel_toLoad (Q n κ t : ℕ) :
    (glauberMatrix Q n κ ^ t) * detKernel (R := ℝ) (toLoad (Q := Q) (n := n) (κ := κ)) =
      detKernel (R := ℝ) (toLoad (Q := Q) (n := n) (κ := κ)) * (loadMatrix Q n κ ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Matrix.mul_assoc, glauberMatrix_mul_detKernel_toLoad, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc, ← pow_succ]

/-- Pushing forward the $t$-step distribution of `glauberMatrix` under `toLoad` equals the $t$-step
distribution of `loadMatrix` started from the pushed-forward initial law. -/
theorem vecMul_glauberMatrix_pow_toLoad {Q n κ : ℕ} (ν : ConfigSpace Q n κ → ℝ) (t : ℕ) :
    (ν ᵥ* glauberMatrix Q n κ ^ t) ᵥ* detKernel (R := ℝ) (toLoad (Q := Q) (n := n) (κ := κ)) =
      (ν ᵥ* detKernel (R := ℝ) (toLoad (Q := Q) (n := n) (κ := κ))) ᵥ* (loadMatrix Q n κ ^ t) := by
  rw [Matrix.vecMul_vecMul, glauberMatrix_pow_mul_detKernel_toLoad, ← Matrix.vecMul_vecMul]

/-- Partition function $Z_{n, S, \kappa}$ of the load-profile stationary measure. -/
noncomputable def loadPartition (Q n κ : ℕ) : ℝ :=
  ∑ ξ : LoadSpace Q n κ,
    ∏ v : Fin Q, (((ξ.1 v).factorial : ℝ) * ((κ - ξ.1 v).factorial : ℝ))⁻¹
/-- Whenever `LoadSpace Q n κ` is nonempty, `loadPartition Q n κ > 0`. -/
lemma loadPartition_pos {Q n κ : ℕ} (h : Nonempty (LoadSpace Q n κ)) :
    0 < loadPartition Q n κ := by
  have := h
  exact Finset.sum_pos (fun _ _ ↦ Finset.prod_pos fun _ _ ↦ inv_pos.mpr (mul_pos
    (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
    Finset.univ_nonempty

/-- Stationary distribution $\pi_n(\xi) = Z_{n, S, \kappa}^{-1} \prod_{v \in S}
(\xi_v! (\kappa - \xi_v)!)^{-1}$ on `LoadSpace Q n κ`. -/
noncomputable def loadStationaryDist {Q n κ : ℕ} (ξ : LoadSpace Q n κ) : ℝ :=
  (∏ v : Fin Q, (((ξ.1 v).factorial : ℝ) * ((κ - ξ.1 v).factorial : ℝ))⁻¹) / loadPartition Q n κ
/-- Definitional equality for `loadStationaryDist`. -/
lemma loadStationaryDist_def {Q n κ : ℕ} :
    loadStationaryDist (Q := Q) (n := n) (κ := κ) =
      fun ξ ↦ (∏ v : Fin Q, (((ξ.1 v).factorial : ℝ) * ((κ - ξ.1 v).factorial : ℝ))⁻¹) /
        loadPartition Q n κ := rfl
/-- Evaluation formula for `loadStationaryDist`. -/
lemma loadStationaryDist_apply {Q n κ : ℕ} (ξ : LoadSpace Q n κ) :
    loadStationaryDist ξ =
      (∏ v : Fin Q, (((ξ.1 v).factorial : ℝ) * ((κ - ξ.1 v).factorial : ℝ))⁻¹) /
        loadPartition Q n κ := rfl

private lemma choose_eq_factorial_mul_inv {κ m : ℕ} (hm : m ≤ κ) :
    (Nat.choose κ m : ℝ) =
      (κ.factorial : ℝ) * (((m.factorial : ℝ) * ((κ - m).factorial : ℝ))⁻¹) := by
  have hcast : (Nat.choose κ m : ℝ) * ((m.factorial : ℝ) * ((κ - m).factorial : ℝ)) =
      (κ.factorial : ℝ) := by
    exact_mod_cast (by linarith [Nat.choose_mul_factorial_mul_factorial hm] :
      Nat.choose κ m * (m.factorial * (κ - m).factorial) = κ.factorial)
  have hne : (m.factorial : ℝ) * ((κ - m).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [← hcast, mul_assoc, mul_inv_cancel₀ hne, mul_one]

private lemma sum_sub_loadSpace {Q n κ : ℕ} (ξ : LoadSpace Q n κ) :
    ∑ v : Fin Q, (κ - ξ.1 v) = κ * Q - n := by
  have hadd : (∑ v : Fin Q, (κ - ξ.1 v)) + ∑ v : Fin Q, ξ.1 v = κ * Q := by
    rw [← Finset.sum_add_distrib]
    calc ∑ v : Fin Q, (κ - ξ.1 v + ξ.1 v) = ∑ _ : Fin Q, κ :=
          Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (ξ.2.1 v)
      _ = κ * Q := by simp [Nat.mul_comm]
  rw [ξ.2.2] at hadd; omega

/-- Binomial-coefficient form of `loadStationaryDist`: proportional to
$\prod_{v \in S} \binom{\kappa}{\xi_v}$. -/
theorem loadStationaryDist_eq_choose_prod {Q n κ : ℕ} (ξ : LoadSpace Q n κ) :
    loadStationaryDist ξ =
      (∏ v : Fin Q, (Nat.choose κ (ξ.1 v) : ℝ)) /
        ∑ η : LoadSpace Q n κ, ∏ v : Fin Q, (Nat.choose κ (η.1 v) : ℝ) := by
  have hprod : ∀ η : LoadSpace Q n κ, (∏ v : Fin Q, (Nat.choose κ (η.1 v) : ℝ)) =
      ((κ.factorial : ℝ) ^ Q) *
        ∏ v : Fin Q, (((η.1 v).factorial : ℝ) * ((κ - η.1 v).factorial : ℝ))⁻¹ := fun η ↦ by
    simp_rw [choose_eq_factorial_mul_inv (η.2.1 _), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  simp_rw [hprod, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (pow_ne_zero Q (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ))),
    loadStationaryDist_apply, loadPartition]

/-- Conditioned product-of-binomials formula: for every $p \in (0, 1)$, `loadStationaryDist` equals
the product of $Q$ copies of $\mathrm{Binomial}(\kappa, p)$ conditioned on $\sum_v \xi_v = n$. -/
theorem loadStationaryDist_eq_cond_binomial {Q n κ : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ξ : LoadSpace Q n κ) :
    loadStationaryDist ξ =
      (∏ v : Fin Q, ((Nat.choose κ (ξ.1 v) : ℝ) * p ^ (ξ.1 v) * (1 - p) ^ (κ - ξ.1 v))) /
        ∑ η : LoadSpace Q n κ,
          ∏ v : Fin Q, ((Nat.choose κ (η.1 v) : ℝ) * p ^ (η.1 v) * (1 - p) ^ (κ - η.1 v)) := by
  have hprod : ∀ η : LoadSpace Q n κ,
      (∏ v : Fin Q, ((Nat.choose κ (η.1 v) : ℝ) * p ^ (η.1 v) * (1 - p) ^ (κ - η.1 v))) =
        (p ^ n * (1 - p) ^ (κ * Q - n)) * ∏ v : Fin Q, (Nat.choose κ (η.1 v) : ℝ) := fun η ↦ by
    simp_rw [mul_assoc, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, η.2.2,
      sum_sub_loadSpace η]; ring
  simp_rw [hprod, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hp0.ne')
    (pow_ne_zero _ (sub_pos.mpr hp1).ne')), loadStationaryDist_eq_choose_prod]

/-- Pushing forward `gibbsDist` along `toLoad` yields `loadStationaryDist`. -/
theorem sum_gibbsDist_toLoad_eq_loadStationaryDist {Q n κ : ℕ} (ξ : LoadSpace Q n κ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoad σ = ξ), gibbsDist σ) =
      loadStationaryDist ξ := by
  classical
  let w : LoadSpace Q n κ → ℝ := fun η ↦
    ∏ v : Fin Q, (((η.1 v).factorial : ℝ) * ((κ - η.1 v).factorial : ℝ))⁻¹
  have hfib_sum : ∀ η : LoadSpace Q n κ,
      (∑ σ ∈ Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoad σ = η),
          ∏ v : Fin Q, (((κ - loadCount σ.1 v).factorial : ℝ))⁻¹) =
        (n.factorial : ℝ) * w η := fun η ↦ by
    have hconst : (∑ σ ∈ Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoad σ = η),
        ∏ v : Fin Q, (((κ - loadCount σ.1 v).factorial : ℝ))⁻¹) =
        ∑ _ ∈ Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoad σ = η),
          ∏ v : Fin Q, (((κ - η.1 v).factorial : ℝ))⁻¹ :=
      Finset.sum_congr rfl fun σ hσ ↦ Finset.prod_congr rfl fun v _ ↦ by
        rw [show loadCount σ.1 v = η.1 v from
          congrFun (congrArg Subtype.val (Finset.mem_filter.mp hσ).2) v]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hm : (∏ v : Fin Q, ((η.1 v).factorial : ℝ)) *
        ((Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoad σ = η)).card : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast factorial_prod_mul_card_toLoad_fiber η
    have hne : (∏ v : Fin Q, ((η.1 v).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcard : ((Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoad σ = η)).card : ℝ) =
        (n.factorial : ℝ) * ∏ v : Fin Q, (((η.1 v).factorial : ℝ))⁻¹ := by
      rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, eq_div_iff hne]; linarith [hm]
    rw [hcard, mul_assoc, ← Finset.prod_mul_distrib]; simp only [w, mul_inv]
  simp_rw [gibbsDist_eq_inv_factorial_prod, ← Finset.sum_div]
  have htot : (∑ τ : ConfigSpace Q n κ, ∏ v : Fin Q, (((κ - loadCount τ.1 v).factorial : ℝ))⁻¹) =
      (n.factorial : ℝ) * loadPartition Q n κ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := toLoad)
      (fun _ _ ↦ Finset.mem_univ _)]
    simp_rw [hfib_sum, ← Finset.mul_sum]; rfl
  rw [hfib_sum ξ, htot, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]; rfl

/-- Vector-matrix form of `sum_gibbsDist_toLoad_eq_loadStationaryDist`. -/
theorem vecMul_gibbsDist_toLoad (Q n κ : ℕ) :
    gibbsDist (Q := Q) (n := n) (κ := κ) ᵥ*
        detKernel (R := ℝ) (toLoad (Q := Q) (n := n) (κ := κ)) =
      loadStationaryDist (Q := Q) (n := n) (κ := κ) := by
  ext ξ; simp only [Matrix.vecMul, dotProduct, detKernel_apply]
  rw [← sum_gibbsDist_toLoad_eq_loadStationaryDist ξ, Finset.sum_filter]
  exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> simp

/-- Every load profile in `LoadSpace Q n κ` has strictly positive stationary weight. -/
lemma loadStationaryDist_pos {Q n κ : ℕ} (ξ : LoadSpace Q n κ) : 0 < loadStationaryDist ξ :=
  div_pos (Finset.prod_pos fun _ _ ↦ inv_pos.mpr (mul_pos
    (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
    (loadPartition_pos ⟨ξ⟩)

/-- Whenever $n \le \kappa Q$, `loadStationaryDist` is a probability distribution on
`LoadSpace Q n κ`. -/
theorem isProbDist_loadStationaryDist {Q n κ : ℕ} (h : n ≤ κ * Q) :
    IsProbDist (loadStationaryDist (Q := Q) (n := n) (κ := κ)) := by
  refine ⟨fun ξ ↦ (loadStationaryDist_pos ξ).le, ?_⟩
  simp only [loadStationaryDist_apply, ← Finset.sum_div]
  exact div_self (loadPartition_pos (nonempty_loadSpace_iff.mpr h)).ne'

/-- `loadMatrix Q n κ` is row-stochastic for all $Q, n, \kappa$. -/
theorem isStochasticMatrix_loadMatrix (Q n κ : ℕ) : IsStochasticMatrix (loadMatrix Q n κ) := by
  refine ⟨fun ξ ξ' ↦ ?_, fun ξ ↦ ?_⟩
  · obtain ⟨σ, rfl⟩ := surjective_toLoad Q n κ ξ
    rw [← sum_glauberMatrix_toLoad_eq_loadMatrix]
    exact Finset.sum_nonneg fun σ' _ ↦ (isStochasticMatrix_glauberMatrix Q n κ).nonneg σ σ'
  · obtain ⟨σ, rfl⟩ := surjective_toLoad Q n κ ξ
    simp_rw [← sum_glauberMatrix_toLoad_eq_loadMatrix]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := toLoad)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact (isStochasticMatrix_glauberMatrix Q n κ).row_sum σ

/-- Finite Markov kernel associated to `loadMatrix Q n κ`. -/
noncomputable def loadKernel (Q n κ : ℕ) : Kernel (LoadSpace Q n κ) (LoadSpace Q n κ) :=
  Matrix.rowStochastic.toKernel
    ⟨Matrix.of fun x y ↦ Real.toNNReal (loadMatrix Q n κ x y),
      by exact mem_rowStochastic_toNNReal (isStochasticMatrix_loadMatrix Q n κ)⟩
instance instIsMarkovKernelLoadKernel (Q n κ : ℕ) : IsMarkovKernel (loadKernel Q n κ) := by
  unfold loadKernel; infer_instance

/-- Singleton transition probability of `loadKernel Q n κ`. -/
lemma loadKernel_apply_singleton (Q n κ : ℕ) (ξ ξ' : LoadSpace Q n κ) :
    loadKernel Q n κ ξ {ξ'} = ENNReal.ofReal (loadMatrix Q n κ ξ ξ') := by
  simp [loadKernel, ENNReal.ofReal]

/-- Detailed balance: `loadMatrix Q n κ` is reversible with respect to `loadStationaryDist`. -/
theorem isReversibleMeasure_loadMatrix_loadStationaryDist (Q n κ : ℕ) :
    IsReversibleMeasure (loadMatrix Q n κ) (loadStationaryDist (Q := Q) (n := n) (κ := κ)) := by
  classical
  intro ξ ξ'
  have hlhs : ∀ a b : LoadSpace Q n κ, loadStationaryDist a * loadMatrix Q n κ a b =
      ∑ σ ∈ Finset.univ.filter (fun σ : ConfigSpace Q n κ ↦ toLoad σ = a),
        ∑ σ' ∈ Finset.univ.filter (fun σ' : ConfigSpace Q n κ ↦ toLoad σ' = b),
          gibbsDist σ * glauberMatrix Q n κ σ σ' := fun a b ↦ by
    rw [← sum_gibbsDist_toLoad_eq_loadStationaryDist a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [← (Finset.mem_filter.mp hσ).2, ← sum_glauberMatrix_toLoad_eq_loadMatrix σ b, Finset.mul_sum]
  rw [hlhs ξ ξ', hlhs ξ' ξ, Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ' _ ↦ Finset.sum_congr rfl fun σ _ ↦
    isReversibleMeasure_glauberMatrix_gibbsDist Q n κ σ σ'

/-- `loadStationaryDist` is a stationary distribution of `loadMatrix Q n κ`. -/
theorem isStationaryMeasure_loadMatrix_loadStationaryDist (Q n κ : ℕ) :
    IsStationaryMeasure (loadMatrix Q n κ) (loadStationaryDist (Q := Q) (n := n) (κ := κ)) :=
  (isReversibleMeasure_loadMatrix_loadStationaryDist Q n κ).isStationaryMeasure
    (isStochasticMatrix_loadMatrix Q n κ)

/-- Every load profile has strictly positive holding probability under `loadMatrix Q n κ`. -/
theorem loadMatrix_diag_pos {Q n κ : ℕ} (ξ : LoadSpace Q n κ) : 0 < loadMatrix Q n κ ξ ξ := by
  obtain ⟨σ, rfl⟩ := surjective_toLoad Q n κ ξ
  rw [← sum_glauberMatrix_toLoad_eq_loadMatrix]
  exact lt_of_lt_of_le (glauberMatrix_diag_pos σ)
    (Finset.single_le_sum (fun σ' _ ↦ (isStochasticMatrix_glauberMatrix Q n κ).nonneg σ σ')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, rfl⟩))

/-- `loadMatrix Q n κ` is aperiodic. -/
theorem isAperiodic_loadMatrix (Q n κ : ℕ) : (loadMatrix Q n κ).IsAperiodic :=
  fun ξ ↦ ⟨0, fun k _ ↦ pow_diag_pos_of_diag_pos
    (isStochasticMatrix_loadMatrix Q n κ).nonneg loadMatrix_diag_pos ξ k⟩

/-- Whenever $n < \kappa Q$, `loadMatrix Q n κ` is irreducible on `LoadSpace Q n κ`. -/
theorem isIrreducible_loadMatrix {Q n κ : ℕ} (h : n < κ * Q) :
    (loadMatrix Q n κ).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (isStochasticMatrix_loadMatrix Q n κ).nonneg]
  intro ξ ξ'
  obtain ⟨σ, rfl⟩ := surjective_toLoad Q n κ ξ
  obtain ⟨σ', rfl⟩ := surjective_toLoad Q n κ ξ'
  obtain ⟨k, hk0, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos
    (isStochasticMatrix_glauberMatrix Q n κ).nonneg).mp (isIrreducible_glauberMatrix h) σ σ'
  refine ⟨k, hk0, ?_⟩
  have hint := congrFun (congrFun (glauberMatrix_pow_mul_detKernel_toLoad Q n κ k) σ) (toLoad σ')
  have hrhs : (detKernel (R := ℝ) (toLoad (Q := Q) (n := n) (κ := κ)) * (loadMatrix Q n κ ^ k))
      σ (toLoad σ') = (loadMatrix Q n κ ^ k) (toLoad σ) (toLoad σ') := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single (toLoad σ)
      (fun η hη ↦ by simp [detKernel_apply, hη.symm])]
    simp [detKernel_apply]
  rw [← hrhs, ← hint, Matrix.mul_apply]
  exact lt_of_lt_of_le (by simpa [detKernel_apply] using hk)
    (Finset.single_le_sum (fun τ _ ↦ mul_nonneg
      (Matrix.pow_apply_nonneg (isStochasticMatrix_glauberMatrix Q n κ).nonneg k σ τ)
      (detKernel_nonneg toLoad τ (toLoad σ'))) (Finset.mem_univ σ'))

/-- Whenever $n < \kappa Q$, `loadMatrix Q n κ` is primitive. -/
theorem isPrimitive_loadMatrix {Q n κ : ℕ} (h : n < κ * Q) : (loadMatrix Q n κ).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr
    ⟨isIrreducible_loadMatrix h, isAperiodic_loadMatrix Q n κ⟩

/-- Uniqueness of the stationary probability distribution of `loadMatrix` when $n < \kappa Q$. -/
theorem eq_loadStationaryDist_of_isStationaryMeasure_loadMatrix {Q n κ : ℕ} (h : n < κ * Q)
    {ν : LoadSpace Q n κ → ℝ} (hstat : IsStationaryMeasure (loadMatrix Q n κ) ν)
    (hprob : IsProbDist ν) : ν = loadStationaryDist (Q := Q) (n := n) (κ := κ) :=
  eq_of_isPrimitive_stationary (isPrimitive_loadMatrix h) (isStochasticMatrix_loadMatrix Q n κ)
    (isStationaryMeasure_loadMatrix_loadStationaryDist Q n κ) (isProbDist_loadStationaryDist h.le)
    hstat hprob

/-- Worst-case total variation distance of the load-profile chain at step $t$. -/
noncomputable def loadMaxTvDist (Q n κ t : ℕ) : ℝ :=
  (loadMatrix Q n κ).maxTvDist (loadStationaryDist (Q := Q) (n := n) (κ := κ)) t
/-- Evaluation formula for `loadMaxTvDist`. -/
lemma loadMaxTvDist_def (Q n κ t : ℕ) : loadMaxTvDist Q n κ t =
    (loadMatrix Q n κ).maxTvDist (loadStationaryDist (Q := Q) (n := n) (κ := κ)) t := rfl
/-- Worst-case total variation mixing time $T^{\mathrm{mix}}(\varepsilon)$ of `loadMatrix`. -/
noncomputable def loadMixingTime (Q n κ : ℕ) (ε : ℝ) : ℕ :=
  (loadMatrix Q n κ).mixingTime (loadStationaryDist (Q := Q) (n := n) (κ := κ)) ε
/-- Evaluation formula for `loadMixingTime`. -/
lemma loadMixingTime_def (Q n κ : ℕ) (ε : ℝ) : loadMixingTime Q n κ ε =
    (loadMatrix Q n κ).mixingTime (loadStationaryDist (Q := Q) (n := n) (κ := κ)) ε := rfl

/-- When $n < \kappa Q$, `loadMaxTvDist Q n κ t` converges to $0$ as $t \to \infty$. -/
theorem tendsto_loadMaxTvDist {Q n κ : ℕ} (h : n < κ * Q) :
    Tendsto (loadMaxTvDist Q n κ) atTop (𝓝 0) :=
  (isPrimitive_loadMatrix h).tendsto_maxTvDist (isStochasticMatrix_loadMatrix Q n κ)
    (isStationaryMeasure_loadMatrix_loadStationaryDist Q n κ) (isProbDist_loadStationaryDist h.le)

/-- For $n < \kappa Q$ and $\varepsilon > 0$, `loadMaxTvDist` at `loadMixingTime` is at most
$\varepsilon$. -/
theorem loadMaxTvDist_loadMixingTime_le {Q n κ : ℕ} (h : n < κ * Q) {ε : ℝ} (hε : 0 < ε) :
    loadMaxTvDist Q n κ (loadMixingTime Q n κ ε) ≤ ε :=
  (isPrimitive_loadMatrix h).maxTvDist_mixingTime_le (isStochasticMatrix_loadMatrix Q n κ)
    (isStationaryMeasure_loadMatrix_loadStationaryDist Q n κ)
    (isProbDist_loadStationaryDist h.le) hε

/-- Particle-hole duality equivalence $\xi \mapsto (\kappa - \xi_v)_{v \in S}$ between
`LoadSpace Q n κ` and `LoadSpace Q (κ * Q - n) κ` when $n \le \kappa Q$. -/
def dualLoad {Q n κ : ℕ} (h : n ≤ κ * Q) : LoadSpace Q n κ ≃ LoadSpace Q (κ * Q - n) κ where
  toFun ξ := ⟨fun v ↦ κ - ξ.1 v, by exact ⟨fun _ ↦ Nat.sub_le _ _, sum_sub_loadSpace ξ⟩⟩
  invFun η := ⟨fun v ↦ κ - η.1 v, by
    refine ⟨fun _ ↦ Nat.sub_le _ _, ?_⟩; rw [sum_sub_loadSpace η]; omega⟩
  left_inv ξ := by exact Subtype.ext (funext fun v ↦ Nat.sub_sub_self (ξ.2.1 v))
  right_inv η := by exact Subtype.ext (funext fun v ↦ Nat.sub_sub_self (η.2.1 v))
/-- Coordinatewise evaluation of `dualLoad`. -/
@[simp, grind =]
lemma dualLoad_apply {Q n κ : ℕ} (h : n ≤ κ * Q) (ξ : LoadSpace Q n κ) (v : Fin Q) :
    (dualLoad h ξ).1 v = κ - ξ.1 v := rfl
/-- Coordinatewise evaluation of `(dualLoad h).symm`. -/
@[simp, grind =]
lemma dualLoad_symm_apply {Q n κ : ℕ} (h : n ≤ κ * Q) (η : LoadSpace Q (κ * Q - n) κ) (v : Fin Q) :
    ((dualLoad h).symm η).1 v = κ - η.1 v := rfl

/-- Particle-hole invariance of the stationary distribution:
`loadStationaryDist (dualLoad h ξ) = loadStationaryDist ξ`. -/
theorem loadStationaryDist_dualLoad {Q n κ : ℕ} (h : n ≤ κ * Q) (ξ : LoadSpace Q n κ) :
    loadStationaryDist (dualLoad h ξ) = loadStationaryDist ξ := by
  have hterm : ∀ η : LoadSpace Q n κ,
      (∏ v : Fin Q,
          ((((dualLoad h η).1 v).factorial : ℝ) * ((κ - (dualLoad h η).1 v).factorial : ℝ))⁻¹) =
        ∏ v : Fin Q, (((η.1 v).factorial : ℝ) * ((κ - η.1 v).factorial : ℝ))⁻¹ := fun η ↦
    Finset.prod_congr rfl fun v _ ↦ by
      simp only [dualLoad_apply, Nat.sub_sub_self (η.2.1 v), mul_comm]
  have hpart : loadPartition Q (κ * Q - n) κ = loadPartition Q n κ := by
    unfold loadPartition; rw [← (dualLoad h).sum_comp]
    exact Finset.sum_congr rfl fun η _ ↦ hterm η
  rw [loadStationaryDist_apply, loadStationaryDist_apply, hterm ξ, hpart]

/-- Exact off-diagonal transition scaling between the $n$-player and $(\kappa Q - n)$-player
load-profile chains under particle-hole duality. -/
theorem loadMatrix_dualLoad_mul_eq {Q n κ : ℕ} (h : n ≤ κ * Q)
    {ξ ξ' : LoadSpace Q n κ} (hne : ξ ≠ ξ') :
    (n : ℝ) * (1 + ((κ * Q - n : ℕ) : ℝ)) * loadMatrix Q n κ ξ ξ' =
      ((κ * Q - n : ℕ) : ℝ) * (1 + (n : ℝ)) *
        loadMatrix Q (κ * Q - n) κ (dualLoad h ξ) (dualLoad h ξ') := by
  have hne' : dualLoad h ξ ≠ dualLoad h ξ' := (dualLoad h).injective.ne hne
  have hstep_iff : ∀ vMinus vPlus : Fin Q,
      IsLoadStep (dualLoad h ξ).1 (dualLoad h ξ').1 vPlus vMinus ↔
        IsLoadStep ξ.1 ξ'.1 vMinus vPlus := fun vMinus vPlus ↦
    ⟨fun hs ↦ ⟨hs.1.symm,
      by have h1 := hs.2.2.1; simp only [dualLoad_apply] at h1
         have := ξ.2.1 vMinus; have := ξ'.2.1 vMinus; omega,
      by have h1 := hs.2.1; simp only [dualLoad_apply] at h1
         have := ξ.2.1 vPlus; have := ξ'.2.1 vPlus; omega,
      fun v hv1 hv2 ↦ by
         have h1 := hs.2.2.2 v hv2 hv1; simp only [dualLoad_apply] at h1
         have := ξ.2.1 v; have := ξ'.2.1 v; omega⟩,
     fun hs ↦ ⟨hs.1.symm,
      by simp only [dualLoad_apply]; have := hs.2.2.1; have := ξ.2.1 vPlus
         have := ξ'.2.1 vPlus; omega,
      by simp only [dualLoad_apply]; have := hs.2.1; have := ξ.2.1 vMinus
         have := ξ'.2.1 vMinus; omega,
      fun v hv1 hv2 ↦ by simp only [dualLoad_apply]; have := hs.2.2.2 v hv2 hv1; omega⟩⟩
  by_cases hex : ∃ vMinus vPlus : Fin Q, IsLoadStep ξ.1 ξ'.1 vMinus vPlus
  · obtain ⟨vMinus, vPlus, hstep⟩ := hex
    have hstep_dual := (hstep_iff vMinus vPlus).mpr hstep
    rw [loadMatrix_apply_of_isLoadStep hstep, loadMatrix_apply_of_isLoadStep hstep_dual]
    have hn_pos : 0 < n := by
      have := hstep.2.1; have := ξ.2.2
      have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ vMinus) (f := ξ.1)
      omega
    have hm_pos : 0 < κ * Q - n := by
      have := hstep_dual.2.1; have := (dualLoad h ξ).2.2
      have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ vPlus) (f := (dualLoad h ξ).1)
      omega
    have h1 : 1 + (κ * Q : ℝ) - (n : ℝ) = 1 + ((κ * Q - n : ℕ) : ℝ) := by
      rw [Nat.cast_sub h]; push_cast; ring
    have h2 : 1 + (κ * Q : ℝ) - ((κ * Q - n : ℕ) : ℝ) = 1 + (n : ℝ) := by
      rw [Nat.cast_sub h]; push_cast; ring
    rw [h1, h2]; simp only [dualLoad_apply, Nat.sub_sub_self (ξ.2.1 vMinus)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hm0 : ((κ * Q - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hd1 : 1 + ((κ * Q - n : ℕ) : ℝ) ≠ 0 := by positivity
    have hd2 : 1 + (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0, hm0, hd1, hd2]
  · push Not at hex
    rw [loadMatrix_apply_of_not_isLoadStep hne hex,
      loadMatrix_apply_of_not_isLoadStep hne' (fun v w hs ↦ hex w v ((hstep_iff w v).mp hs)),
      mul_zero, mul_zero]

/-- Divided ratio form of particle-hole off-diagonal transition scaling for $n < \kappa Q$. -/
theorem loadMatrix_dualLoad_div_eq {Q n κ : ℕ} (hlt : n < κ * Q)
    {ξ ξ' : LoadSpace Q n κ} (hne : ξ ≠ ξ') :
    loadMatrix Q (κ * Q - n) κ (dualLoad hlt.le ξ) (dualLoad hlt.le ξ') =
      (((n : ℝ) * (1 + ((κ * Q - n : ℕ) : ℝ))) /
        (((κ * Q - n : ℕ) : ℝ) * (1 + (n : ℝ)))) * loadMatrix Q n κ ξ ξ' := by
  have hm0 : ((κ * Q - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hlt).ne'
  have hd : 1 + (n : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hm0 hd)]
  linarith [loadMatrix_dualLoad_mul_eq hlt.le hne]

/-- A probability distribution $\pi$ on $\mathbb{Z}^Q$ is *log M-concave* if it is supported on an
affine hyperplane $\{\xi \in \mathbb{Z}^Q : \sum_i \xi_i = n\}$ ($n \in \mathbb{N}$) and satisfies
the symmetric M-concave exchange inequality in its support. -/
def IsLogMConcave {Q : ℕ} (π : (Fin Q → ℤ) → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ (∑' x, π x = 1) ∧
    (∃ n : ℕ, ∀ x, 0 < π x → ∑ i : Fin Q, x i = (n : ℤ)) ∧
    ∀ x y : Fin Q → ℤ, 0 < π x → 0 < π y → ∀ i : Fin Q, y i < x i →
      ∃ j : Fin Q, x j < y j ∧
        0 < π (x - Pi.single i 1 + Pi.single j 1) ∧
        0 < π (y - Pi.single j 1 + Pi.single i 1) ∧
        Real.log (π x) + Real.log (π y) ≤
          Real.log (π (x - Pi.single i 1 + Pi.single j 1)) +
            Real.log (π (y - Pi.single j 1 + Pi.single i 1))
/-- Definitional equality for `IsLogMConcave`. -/
lemma isLogMConcave_def {Q : ℕ} (π : (Fin Q → ℤ) → ℝ) :
    IsLogMConcave π = ((∀ x, 0 ≤ π x) ∧ (∑' x, π x = 1) ∧
      (∃ n : ℕ, ∀ x, 0 < π x → ∑ i : Fin Q, x i = (n : ℤ)) ∧
      ∀ x y : Fin Q → ℤ, 0 < π x → 0 < π y → ∀ i : Fin Q, y i < x i →
        ∃ j : Fin Q, x j < y j ∧
          0 < π (x - Pi.single i 1 + Pi.single j 1) ∧
          0 < π (y - Pi.single j 1 + Pi.single i 1) ∧
          Real.log (π x) + Real.log (π y) ≤
            Real.log (π (x - Pi.single i 1 + Pi.single j 1)) +
              Real.log (π (y - Pi.single j 1 + Pi.single i 1))) := rfl
/-- Unfolding equivalence for `IsLogMConcave`. -/
@[simp, grind =]
lemma isLogMConcave_iff {Q : ℕ} {π : (Fin Q → ℤ) → ℝ} :
    IsLogMConcave π ↔ (∀ x, 0 ≤ π x) ∧ (∑' x, π x = 1) ∧
      (∃ n : ℕ, ∀ x, 0 < π x → ∑ i : Fin Q, x i = (n : ℤ)) ∧
      ∀ x y : Fin Q → ℤ, 0 < π x → 0 < π y → ∀ i : Fin Q, y i < x i →
        ∃ j : Fin Q, x j < y j ∧
          0 < π (x - Pi.single i 1 + Pi.single j 1) ∧
          0 < π (y - Pi.single j 1 + Pi.single i 1) ∧
          Real.log (π x) + Real.log (π y) ≤
            Real.log (π (x - Pi.single i 1 + Pi.single j 1)) +
              Real.log (π (y - Pi.single j 1 + Pi.single i 1)) := Iff.rfl

/-- Inclusion of `LoadSpace Q n κ` into $\mathbb{Z}^Q$. -/
def LoadSpace.toIntVec {Q n κ : ℕ} (ξ : LoadSpace Q n κ) : Fin Q → ℤ := fun v ↦ (ξ.1 v : ℤ)

private lemma LoadSpace.toIntVec_injective {Q n κ : ℕ} :
    Function.Injective (LoadSpace.toIntVec (Q := Q) (n := n) (κ := κ)) :=
  fun _ _ h ↦ Subtype.ext (funext fun v ↦ Int.ofNat.inj (congrFun h v))

private lemma intVec_mem_loadSpace {Q n κ : ℕ} {x : Fin Q → ℤ}
    (hx : (∀ v : Fin Q, 0 ≤ x v ∧ x v ≤ (κ : ℤ)) ∧ ∑ v : Fin Q, x v = (n : ℤ)) :
    (∀ v : Fin Q, (x v).toNat ≤ κ) ∧ ∑ v : Fin Q, (x v).toNat = n :=
  ⟨fun v ↦ Int.toNat_le.mpr (hx.1 v).2, by
    have hsum : (∑ v : Fin Q, ((x v).toNat : ℤ)) = (n : ℤ) := by
      rw [← hx.2]; exact Finset.sum_congr rfl fun v _ ↦ Int.toNat_of_nonneg (hx.1 v).1
    exact_mod_cast hsum⟩

/-- Zero-extension of a function on `LoadSpace Q n κ` to $\mathbb{Z}^Q$. -/
noncomputable def extendLoadDist {Q n κ : ℕ} (p : LoadSpace Q n κ → ℝ) (x : Fin Q → ℤ) : ℝ :=
  if hx : (∀ v : Fin Q, 0 ≤ x v ∧ x v ≤ (κ : ℤ)) ∧ ∑ v : Fin Q, x v = (n : ℤ) then
    p ⟨fun v ↦ (x v).toNat, by exact intVec_mem_loadSpace hx⟩
  else 0

/-- Evaluating `extendLoadDist p` on `LoadSpace.toIntVec ξ` recovers `p ξ`. -/
@[simp, grind =]
lemma extendLoadDist_toIntVec {Q n κ : ℕ} (p : LoadSpace Q n κ → ℝ) (ξ : LoadSpace Q n κ) :
    extendLoadDist p (LoadSpace.toIntVec ξ) = p ξ := by
  have hx : (∀ v : Fin Q, 0 ≤ (LoadSpace.toIntVec ξ) v ∧ (LoadSpace.toIntVec ξ) v ≤ (κ : ℤ)) ∧
      ∑ v : Fin Q, (LoadSpace.toIntVec ξ) v = (n : ℤ) :=
    ⟨fun v ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (ξ.2.1 v)⟩, by
      simp only [LoadSpace.toIntVec]; exact_mod_cast ξ.2.2⟩
  rw [extendLoadDist, dite_eq_left hx]
  exact congrArg p (Subtype.ext (funext fun v ↦ Int.toNat_natCast (ξ.1 v)))

private lemma diff_mono_of_discrete_convex {κ : ℕ} {g : ℕ → ℝ}
    (hconv : ∀ m : ℕ, m + 2 ≤ κ → 2 * g (m + 1) ≤ g m + g (m + 2)) :
    ∀ a b : ℕ, a ≤ b → b + 1 ≤ κ → g (a + 1) - g a ≤ g (b + 1) - g b := by
  intro a b hab hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := hconv (a + d) (by omega); have hprev := ih (Nat.le_add_right a d) (by omega)
    rw [show a + (d + 1) + 1 = a + d + 2 by omega, show a + (d + 1) = a + d + 1 by omega]
    linarith

private def exchangeLoad {Q n κ : ℕ} (ξ : LoadSpace Q n κ) {i j : Fin Q} (hij : i ≠ j)
    (_hi : 1 ≤ ξ.1 i) (hj : ξ.1 j + 1 ≤ κ) : LoadSpace Q n κ :=
  ⟨fun v ↦ if v = i then ξ.1 i - 1 else if v = j then ξ.1 j + 1 else ξ.1 v,
   ⟨fun v ↦ by
      by_cases hvi : v = i
      · subst hvi; simp only [↓reduceIte]; exact le_trans (Nat.sub_le _ _) (ξ.2.1 v)
      · by_cases hvj : v = j
        · subst hvj; simp [hvi, hj]
        · simp [hvi, hvj, ξ.2.1 v],
    by
      have hsplit : ∀ f : Fin Q → ℕ, ∑ v : Fin Q, f v =
          f i + (f j + ∑ v ∈ (Finset.univ.erase i).erase j, f v) := fun f ↦ by
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) f
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)]
      rw [hsplit]; have h1 := hsplit ξ.1; rw [ξ.2.2] at h1
      have hrest : (∑ v ∈ (Finset.univ.erase i).erase j,
          (if v = i then ξ.1 i - 1 else if v = j then ξ.1 j + 1 else ξ.1 v)) =
          ∑ v ∈ (Finset.univ.erase i).erase j, ξ.1 v :=
        Finset.sum_congr rfl fun v hv ↦ by
          simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1, (Finset.mem_erase.mp hv).1]
      simp only [↓reduceIte, hij.symm, hrest]; omega⟩⟩

private lemma toIntVec_exchangeLoad {Q n κ : ℕ} (ξ : LoadSpace Q n κ) {i j : Fin Q} (hij : i ≠ j)
    (hi : 1 ≤ ξ.1 i) (hj : ξ.1 j + 1 ≤ κ) :
    LoadSpace.toIntVec ξ - Pi.single i 1 + Pi.single j 1 =
      LoadSpace.toIntVec (exchangeLoad ξ hij hi hj) := by
  ext v; simp only [LoadSpace.toIntVec, exchangeLoad, Pi.add_apply, Pi.sub_apply]
  by_cases hvi : v = i
  · subst hvi; simp [hij]; omega
  · by_cases hvj : v = j
    · subst hvj; simp [hvi]
    · simp [hvi, hvj]

/-- General discrete-convexity criterion for log M-concavity on `LoadSpace Q n κ`: if each
$g_v(m) = \log(m!) + \sum_{s=0}^m \varphi_v(s)$ is discretely convex on $\{0, \dots, \kappa\}$,
then the induced measure on $\mathbb{Z}^Q$ is log M-concave. -/
theorem isLogMConcave_extendLoadDist_of_convex {Q n κ : ℕ} (hn : n ≤ κ * Q)
    (φ : Fin Q → ℕ → ℝ)
    (hconv : ∀ v : Fin Q, ∀ m : ℕ, m + 2 ≤ κ →
      2 * (Real.log (((m + 1).factorial : ℝ)) + ∑ s ∈ Finset.range (m + 2), φ v s) ≤
        (Real.log ((m.factorial : ℝ)) + ∑ s ∈ Finset.range (m + 1), φ v s) +
          (Real.log (((m + 2).factorial : ℝ)) + ∑ s ∈ Finset.range (m + 3), φ v s)) :
    let g : Fin Q → ℕ → ℝ := fun v m ↦
      Real.log ((m.factorial : ℝ)) + ∑ s ∈ Finset.range (m + 1), φ v s
    let Z : ℝ := ∑ η : LoadSpace Q n κ, Real.exp (-∑ v : Fin Q, g v (η.1 v))
    IsLogMConcave (extendLoadDist (Q := Q) (n := n) (κ := κ)
      (fun ξ ↦ Real.exp (-∑ v : Fin Q, g v (ξ.1 v)) / Z)) := by
  classical
  intro g Z
  have : Nonempty (LoadSpace Q n κ) := nonempty_loadSpace_iff.mpr hn
  have hZ_pos : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let p : LoadSpace Q n κ → ℝ := fun ξ ↦ Real.exp (-∑ v : Fin Q, g v (ξ.1 v)) / Z
  have hp_pos : ∀ ξ : LoadSpace Q n κ, 0 < p ξ := fun _ ↦ div_pos (Real.exp_pos _) hZ_pos
  have hsupp : ∀ x : Fin Q → ℤ,
      0 < extendLoadDist p x ↔ ∃ ξ : LoadSpace Q n κ, LoadSpace.toIntVec ξ = x := fun x ↦ by
    refine ⟨fun hpos ↦ ?_, fun ⟨ξ, hξ⟩ ↦ hξ ▸ (extendLoadDist_toIntVec p ξ).symm ▸ hp_pos ξ⟩
    rw [extendLoadDist] at hpos
    by_cases hx : (∀ v : Fin Q, 0 ≤ x v ∧ x v ≤ (κ : ℤ)) ∧ ∑ v : Fin Q, x v = (n : ℤ)
    · exact ⟨⟨fun v ↦ (x v).toNat, intVec_mem_loadSpace hx⟩,
        funext fun v ↦ Int.toNat_of_nonneg (hx.1 v).1⟩
    · rw [dite_eq_right hx] at hpos; exact absurd hpos (lt_irrefl 0)
  have hnn : ∀ x : Fin Q → ℤ, 0 ≤ extendLoadDist p x := fun x ↦ by
    rw [extendLoadDist]; split_ifs <;> [exact (hp_pos _).le; exact le_rfl]
  refine ⟨hnn, ?_, ⟨n, fun x hx ↦ ?_⟩, fun x y hx hy i hyx ↦ ?_⟩
  · rw [tsum_eq_sum (s := Finset.univ.image LoadSpace.toIntVec) fun x hx ↦ by
      by_contra hne
      obtain ⟨ξ, rfl⟩ := (hsupp x).mp (lt_of_le_of_ne (hnn x) (Ne.symm hne))
      exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ ξ))]
    rw [Finset.sum_image fun _ _ _ _ h ↦ LoadSpace.toIntVec_injective h,
      Finset.sum_congr rfl fun ξ (_ : ξ ∈ Finset.univ) ↦ extendLoadDist_toIntVec p ξ]
    simp only [p, ← Finset.sum_div]; exact div_self hZ_pos.ne'
  · obtain ⟨ξ, rfl⟩ := (hsupp x).mp hx
    simp only [LoadSpace.toIntVec]; exact_mod_cast ξ.2.2
  · obtain ⟨ξ, rfl⟩ := (hsupp x).mp hx; obtain ⟨η, rfl⟩ := (hsupp y).mp hy
    simp only [LoadSpace.toIntVec] at hyx
    have hi_lt : η.1 i < ξ.1 i := by exact_mod_cast hyx
    have hex_j : ∃ j : Fin Q, ξ.1 j < η.1 j := by
      by_contra! hall
      have hlt_sum := Finset.sum_lt_sum (fun v _ ↦ hall v) ⟨i, Finset.mem_univ i, hi_lt⟩
      rw [ξ.2.2, η.2.2] at hlt_sum; omega
    obtain ⟨j, hj_lt⟩ := hex_j
    have hij : i ≠ j := by intro rfl; omega
    let ξ' := exchangeLoad ξ hij (by omega) (by have := η.2.1 j; omega)
    let η' := exchangeLoad η hij.symm (by omega) (by have := ξ.2.1 i; omega)
    have hξ'_vec := toIntVec_exchangeLoad ξ hij (by omega) (by have := η.2.1 j; omega)
    have hη'_vec := toIntVec_exchangeLoad η hij.symm (by omega) (by have := ξ.2.1 i; omega)
    refine ⟨j, by simp only [LoadSpace.toIntVec]; exact_mod_cast hj_lt,
      hξ'_vec ▸ (extendLoadDist_toIntVec p ξ').symm ▸ hp_pos ξ',
      hη'_vec ▸ (extendLoadDist_toIntVec p η').symm ▸ hp_pos η', ?_⟩
    rw [hξ'_vec, hη'_vec, extendLoadDist_toIntVec, extendLoadDist_toIntVec,
      extendLoadDist_toIntVec, extendLoadDist_toIntVec]
    have hlog : ∀ ζ : LoadSpace Q n κ, Real.log (p ζ) = -(∑ v : Fin Q, g v (ζ.1 v)) - Real.log Z :=
      fun ζ ↦ by dsimp only [p]; rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
    rw [hlog ξ, hlog η, hlog ξ', hlog η']
    have hsplit : ∀ f : Fin Q → ℝ, ∑ v : Fin Q, f v =
        f i + (f j + ∑ v ∈ (Finset.univ.erase i).erase j, f v) := fun f ↦ by
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) f
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)]
    rw [hsplit (fun v ↦ g v (ξ.1 v)), hsplit (fun v ↦ g v (η.1 v)),
      hsplit (fun v ↦ g v (ξ'.1 v)), hsplit (fun v ↦ g v (η'.1 v))]
    have hr1 : (∑ v ∈ (Finset.univ.erase i).erase j, g v (ξ'.1 v)) =
        ∑ v ∈ (Finset.univ.erase i).erase j, g v (ξ.1 v) :=
      Finset.sum_congr rfl fun v hv ↦ by
        simp [ξ', exchangeLoad, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1,
          (Finset.mem_erase.mp hv).1]
    have hr2 : (∑ v ∈ (Finset.univ.erase i).erase j, g v (η'.1 v)) =
        ∑ v ∈ (Finset.univ.erase i).erase j, g v (η.1 v) :=
      Finset.sum_congr rfl fun v hv ↦ by
        simp [η', exchangeLoad, (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1,
          (Finset.mem_erase.mp hv).1]
    rw [hr1, hr2]
    have hξ'i : ξ'.1 i = ξ.1 i - 1 := by simp [ξ', exchangeLoad]
    have hξ'j : ξ'.1 j = ξ.1 j + 1 := by simp [ξ', exchangeLoad, hij.symm]
    have hη'i : η'.1 i = η.1 i + 1 := by simp [η', exchangeLoad, hij]
    have hη'j : η'.1 j = η.1 j - 1 := by simp [η', exchangeLoad]
    rw [hξ'i, hξ'j, hη'i, hη'j]
    have hci : g i (η.1 i + 1) - g i (η.1 i) ≤ g i (ξ.1 i) - g i (ξ.1 i - 1) := by
      simpa [show ξ.1 i - 1 + 1 = ξ.1 i by omega] using
        diff_mono_of_discrete_convex (hconv i) (η.1 i) (ξ.1 i - 1) (by omega)
          (by have := ξ.2.1 i; omega)
    have hcj : g j (ξ.1 j + 1) - g j (ξ.1 j) ≤ g j (η.1 j) - g j (η.1 j - 1) := by
      simpa [show η.1 j - 1 + 1 = η.1 j by omega] using
        diff_mono_of_discrete_convex (hconv j) (ξ.1 j) (η.1 j - 1) (by omega)
          (by have := η.2.1 j; omega)
    linarith

/-- Whenever $n \le \kappa Q$, the load-profile stationary distribution `loadStationaryDist`
(extended by zero to $\mathbb{Z}^Q$) is log M-concave. -/
theorem isLogMConcave_loadStationaryDist {Q n κ : ℕ} (h : n ≤ κ * Q) :
    IsLogMConcave (extendLoadDist (loadStationaryDist (Q := Q) (n := n) (κ := κ))) := by
  have hconv : ∀ _ : Fin Q, ∀ m : ℕ, m + 2 ≤ κ →
      2 * (Real.log (((m + 1).factorial : ℝ)) + ∑ s ∈ Finset.range (m + 2), sitePotential κ s) ≤
        (Real.log ((m.factorial : ℝ)) + ∑ s ∈ Finset.range (m + 1), sitePotential κ s) +
          (Real.log (((m + 2).factorial : ℝ)) + ∑ s ∈ Finset.range (m + 3), sitePotential κ s) := by
    intro _ m hm
    have hl1 : Real.log (((m + 1).factorial : ℝ)) - Real.log ((m.factorial : ℝ)) =
        Real.log (m + 1 : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
      push_cast; ring
    have hl2 : Real.log (((m + 2).factorial : ℝ)) - Real.log (((m + 1).factorial : ℝ)) =
        Real.log (m + 2 : ℝ) := by
      rw [show m + 2 = (m + 1) + 1 from rfl, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))),
        show ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 by push_cast; ring]
      ring
    rw [Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ _ (m + 1)]
    have hm' : (m : ℝ) + 2 ≤ (κ : ℝ) := by exact_mod_cast hm
    have hlog1 : Real.log (m + 1 : ℝ) ≤ Real.log (m + 2 : ℝ) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog2 : Real.log ((κ + 1 : ℝ) - ((m + 2 : ℕ) : ℝ)) ≤
        Real.log ((κ + 1 : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
      refine Real.log_le_log ?_ ?_ <;> push_cast <;> linarith
    simp only [sitePotential_apply]; linarith
  have hgen := isLogMConcave_extendLoadDist_of_convex (n := n) h (fun _ ↦ sitePotential κ) hconv
  refine (show extendLoadDist _ = extendLoadDist loadStationaryDist from ?_) ▸ hgen
  congr 1; ext ξ
  let g : ℕ → ℝ := fun m ↦
    Real.log ((m.factorial : ℝ)) + ∑ s ∈ Finset.range (m + 1), sitePotential κ s
  have hexp_g : ∀ η : LoadSpace Q n κ, Real.exp (-∑ v : Fin Q, g (η.1 v)) =
      ((κ.factorial : ℝ) ^ Q / (κ + 1 : ℝ) ^ n) *
        ∏ v : Fin Q, (((η.1 v).factorial : ℝ) * ((κ - η.1 v).factorial : ℝ))⁻¹ := fun η ↦ by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    have hterm : ∀ v : Fin Q, Real.exp (-g (η.1 v)) =
        ((κ.factorial : ℝ) / (κ + 1 : ℝ) ^ (η.1 v)) *
          (((η.1 v).factorial : ℝ) * ((κ - η.1 v).factorial : ℝ))⁻¹ := fun v ↦ by
      dsimp only [g]
      have hf1 : ((η.1 v).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((κ - η.1 v).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp : (κ + 1 : ℝ) ^ (η.1 v) ≠ 0 := pow_ne_zero _ (by positivity)
      have hkp1 : (κ + 1 : ℝ) ≠ 0 := by positivity
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity),
        exp_neg_sum_sitePotential (η.2.1 v), Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast; field_simp [hf1, hf2, hp, hkp1]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, η.2.2]
  change Real.exp (-∑ v : Fin Q, g (ξ.1 v)) /
    (∑ η : LoadSpace Q n κ, Real.exp (-∑ v : Fin Q, g (η.1 v))) = loadStationaryDist ξ
  simp_rw [hexp_g, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (div_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero κ)))
    (pow_ne_zero _ (by positivity)))

/-- Negative log-potential $-\log \pi$ taking values in `WithTop ℝ`, with value $\top$ outside the
positive support $\{x : 0 < \pi(x)\}$. -/
noncomputable def negLogPotential {Q : ℕ} (π : (Fin Q → ℤ) → ℝ) (x : Fin Q → ℤ) : WithTop ℝ :=
  if 0 < π x then ((-Real.log (π x) : ℝ) : WithTop ℝ) else ⊤

/-- Definitional equality for `negLogPotential`. -/
lemma negLogPotential_def {Q : ℕ} (π : (Fin Q → ℤ) → ℝ) (x : Fin Q → ℤ) :
    negLogPotential π x = if 0 < π x then ((-Real.log (π x) : ℝ) : WithTop ℝ) else ⊤ := rfl

/-- The effective domain of `negLogPotential π` is the positive support $\{x : 0 < \pi(x)\}$. -/
lemma mem_effDom_negLogPotential_iff {Q : ℕ} {π : (Fin Q → ℤ) → ℝ} {x : Fin Q → ℤ} :
    x ∈ DiscreteConvex.effDom (negLogPotential π) ↔ 0 < π x := by
  rw [DiscreteConvex.mem_effDom_iff, negLogPotential_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Equivalence between `IsLogMConcave π` and canonical `DiscreteConvex.IsMConvex` M-convexity
of the negative log-potential `negLogPotential π`. -/
theorem isLogMConcave_iff_discreteConvex {Q : ℕ} {π : (Fin Q → ℤ) → ℝ} :
    IsLogMConcave π ↔ (∀ x, 0 ≤ π x) ∧ (∑' x, π x = 1) ∧
      (∃ n : ℕ, ∀ x, 0 < π x → ∑ i : Fin Q, x i = (n : ℤ)) ∧
      DiscreteConvex.IsMConvex (negLogPotential π) := by
  rw [isLogMConcave_iff, DiscreteConvex.isMConvex_iff]
  constructor
  · rintro ⟨hnn, hsum1, hsupp, hexch⟩
    refine ⟨hnn, hsum1, hsupp, ?_, fun x hx y hy i hi ↦ ?_⟩
    · by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hzero : ∀ x, π x = 0 := fun x ↦ by
        have hnot : ¬ 0 < π x := fun hpos ↦ by
          have hx' : x ∈ DiscreteConvex.effDom (negLogPotential π) :=
            mem_effDom_negLogPotential_iff.mpr hpos
          rw [hne] at hx'
          exact hx'
        exact le_antisymm (not_lt.mp hnot) (hnn x)
      simp [hzero] at hsum1
    · rw [mem_effDom_negLogPotential_iff] at hx hy
      have hyi : y i < x i := DiscreteConvex.posSupp_sub_iff.mp hi
      obtain ⟨j, hj, hx', hy', hlog⟩ := hexch x y hx hy i hyi
      have hvec : y + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) =
          y - Pi.single j (1 : ℤ) + Pi.single i (1 : ℤ) := by abel
      refine ⟨j, DiscreteConvex.posSupp_sub_iff.mpr hj, ?_⟩
      simp only [DiscreteConvex.singleVec_def, hvec, negLogPotential_def, hx, hy, hx', hy',
        ↓reduceIte, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
  · rintro ⟨hnn, hsum1, hsupp, ⟨_, hexch⟩⟩
    refine ⟨hnn, hsum1, hsupp, fun x y hx hy i hi ↦ ?_⟩
    obtain ⟨j, hj, hineq⟩ := hexch x (mem_effDom_negLogPotential_iff.mpr hx)
      y (mem_effDom_negLogPotential_iff.mpr hy) i (DiscreteConvex.posSupp_sub_iff.mpr hi)
    have hvec : y + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) =
        y - Pi.single j (1 : ℤ) + Pi.single i (1 : ℤ) := by abel
    simp only [DiscreteConvex.singleVec_def, hvec, negLogPotential_def, hx, hy,
      ↓reduceIte] at hineq
    by_cases hx' : 0 < π (x - Pi.single i 1 + Pi.single j 1)
    · by_cases hy' : 0 < π (y - Pi.single j 1 + Pi.single i 1)
      · simp only [hx', hy', ↓reduceIte, ← WithTop.coe_add, WithTop.coe_le_coe] at hineq
        exact ⟨j, DiscreteConvex.posSupp_sub_iff.mp hj, hx', hy', by linarith⟩
      · simp only [hx', hy', ↓reduceIte, WithTop.add_top, ← WithTop.coe_add,
          top_le_iff] at hineq
        exact absurd hineq WithTop.coe_ne_top
    · simp only [hx', ↓reduceIte, WithTop.top_add, ← WithTop.coe_add, top_le_iff] at hineq
      exact absurd hineq WithTop.coe_ne_top

/-- Whenever $n \le \kappa Q$, the negative log-potential of the zero-extended load-profile
stationary distribution is M-convex in the canonical `DiscreteConvex.IsMConvex` sense. -/
theorem discreteConvex_negLogPotential_loadStationaryDist {Q n κ : ℕ} (h : n ≤ κ * Q) :
    DiscreteConvex.IsMConvex
      (negLogPotential (extendLoadDist (loadStationaryDist (Q := Q) (n := n) (κ := κ)))) :=
  (isLogMConcave_iff_discreteConvex.mp (isLogMConcave_loadStationaryDist h)).2.2.2

end Papers.arxiv_2502_06071
