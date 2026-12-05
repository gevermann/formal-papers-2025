module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leah Hoogstra, Katherine Slyman, Bjorn
   Sandstede, "Quantitative metrics for trait and identity distributions", arXiv:2509.14237
   (v1), https://arxiv.org/abs/2509.14237. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intersecting Diversity and Shared Identity Metrics

Formalizes the mathematical framework for multidimensional trait distributions from Section 2
(`sec:definitions`) and Section 4 (`sec:proofs`) of Hoogstra, Slyman, and Sandstede
(`arXiv:2509.14237v1`): aggregate identity tuples $\boldsymbol{\mathcal{C}} = \prod_{t=1}^T
\{1, \dots, v_t\}$, empirical pushforward distributions $p = Z_\# \mu$, shared trait counts
$X(i, j)$, Intersecting Diversity $\mathcal{D}$, Shared Identity $\mathcal{S}$, finite-sample
Shared Identity $\mathcal{S}_N$, and the probabilistic interpretation of $\mathcal{S}_N$ via
sampling without replacement.

## Main declarations

- `Papers.arxiv_2509_14237.AggregateIdentity`: the finite product space $\boldsymbol{\mathcal{C}}$
  of aggregate identities across $T$ traits with mutually exclusive value counts $v_t$.
- `Papers.arxiv_2509_14237.intersectionalDiversity`: Intersecting Diversity $\mathcal{D}(p)$
  (`\eqref{ID_defn}`).
- `Papers.arxiv_2509_14237.sharedIdentity`: Shared Identity $\mathcal{S}(p)$ (`\eqref{Sinf_def}`).
- `Papers.arxiv_2509_14237.sampleSharedIdentity`: finite-sample Shared Identity $\mathcal{S}_N$
  (`\eqref{eqn: OG S}`).
- `Papers.arxiv_2509_14237.lemma_prob_int_S`: expectation formula for $\mathcal{S}_N$ under
  sampling without replacement.
- `Papers.arxiv_2509_14237.lemma_prob_int_S_measure`: measure-theoretic pushforward
  formulation of `\eqref{e:EY}` via `MeasureTheory.Measure.map`.

## Source correspondence

- `manuscript.tex`, Section 2 (`sec:definitions`, Table
  `tab:notation`, Equations `ID_defn`, `Sinf_def`, `eqn: OG S`, Lemma `lemma:prob_int_S`) and
  Section 4 (`sec:proofs`, Equations `e:Y`, `e:EY`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement discrepancies in
Section 2 (`lemma:admissible`) and Section 4 (`sec:proofs`).
-/

@[expose] public section

namespace Papers.arxiv_2509_14237

open scoped BigOperators
open Finset

/-- The finite set $\boldsymbol{\mathcal{C}} = \prod_{t=1}^T \{0, \dots, v_t - 1\}$ of all
aggregate identities across $T$ traits where trait $t$ has $v_t$ mutually exclusive values. -/
abbrev AggregateIdentity {T : ℕ} (v : Fin T → ℕ) : Type :=
  ∀ t : Fin T, Fin (v t)

/-- Total number $C = |\boldsymbol{\mathcal{C}}| = \prod_{t=1}^T v_t$ of possible aggregate
identities. -/
def numAggregateIdentities {T : ℕ} (v : Fin T → ℕ) : ℕ :=
  ∏ t : Fin T, v t

lemma numAggregateIdentities_def {T : ℕ} (v : Fin T → ℕ) :
    numAggregateIdentities v = ∏ t : Fin T, v t := rfl

lemma card_aggregateIdentity {T : ℕ} (v : Fin T → ℕ) :
    Fintype.card (AggregateIdentity v) = numAggregateIdentities v := by
  simp [AggregateIdentity, numAggregateIdentities]

lemma numAggregateIdentities_pos {T : ℕ} {v : Fin T → ℕ} (hv : ∀ t, 0 < v t) :
    0 < numAggregateIdentities v :=
  Finset.prod_pos fun t _ ↦ hv t

lemma nonempty_aggregateIdentity {T : ℕ} {v : Fin T → ℕ} (hv : ∀ t, 0 < v t) :
    Nonempty (AggregateIdentity v) :=
  Fintype.card_pos_iff.mp (by rw [card_aggregateIdentity]; exact numAggregateIdentities_pos hv)

/-- Marginal probability $\sum_{c \in \boldsymbol{\mathcal{C}},\, c_t = w} p_c$ that trait $t$
takes value $w$. -/
def traitMarginal {T : ℕ} (v : Fin T → ℕ) (p : AggregateIdentity v → ℝ)
    (t : Fin T) (w : Fin (v t)) : ℝ :=
  ∑ c : AggregateIdentity v with c t = w, p c

lemma traitMarginal_def {T : ℕ} (v : Fin T → ℕ) (p : AggregateIdentity v → ℝ)
    (t : Fin T) (w : Fin (v t)) :
    traitMarginal v p t w = ∑ c : AggregateIdentity v with c t = w, p c := rfl

lemma traitMarginal_nonneg {T : ℕ} {v : Fin T → ℕ} {p : AggregateIdentity v → ℝ}
    (hp : ∀ c, 0 ≤ p c) (t : Fin T) (w : Fin (v t)) :
    0 ≤ traitMarginal v p t w :=
  Finset.sum_nonneg fun c _ ↦ hp c

lemma sum_traitMarginal {T : ℕ} (v : Fin T → ℕ) (p : AggregateIdentity v → ℝ) (t : Fin T) :
    ∑ w : Fin (v t), traitMarginal v p t w = ∑ c : AggregateIdentity v, p c := by
  simp only [traitMarginal_def]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : AggregateIdentity v ↦ c t)
    (fun _ _ ↦ Finset.mem_univ _)]

lemma isProbDist_traitMarginal {T : ℕ} {v : Fin T → ℕ} {p : AggregateIdentity v → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (t : Fin T) :
    ProbabilityTheory.IsProbDist (traitMarginal v p t) := by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨fun w ↦ traitMarginal_nonneg hp.nonneg t w,
    (sum_traitMarginal v p t).trans hp.sum_eq_one⟩

/-- Intersecting Diversity $\mathcal{D}(p) := \frac{C}{C - 1}\left(1 - \sum_{c \in
\boldsymbol{\mathcal{C}}} p_c^2\right)$ (`\eqref{ID_defn}`). -/
noncomputable def intersectionalDiversity {T : ℕ} (v : Fin T → ℕ)
    (p : AggregateIdentity v → ℝ) : ℝ :=
  ((numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
    (1 - ∑ c : AggregateIdentity v, p c ^ 2)

lemma intersectionalDiversity_def {T : ℕ} (v : Fin T → ℕ) (p : AggregateIdentity v → ℝ) :
    intersectionalDiversity v p =
      ((numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
        (1 - ∑ c : AggregateIdentity v, p c ^ 2) := rfl

/-- Shared Identity $\mathcal{S}(p) := \frac{1}{T} \sum_{t=1}^T \sum_{w=1}^{v_t}
\left(\sum_{c \in \boldsymbol{\mathcal{C}},\, c_t = w} p_c\right)^2$ (`\eqref{Sinf_def}`). -/
noncomputable def sharedIdentity {T : ℕ} (v : Fin T → ℕ) (p : AggregateIdentity v → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, ∑ w : Fin (v t), (traitMarginal v p t w) ^ 2

lemma sharedIdentity_def {T : ℕ} (v : Fin T → ℕ) (p : AggregateIdentity v → ℝ) :
    sharedIdentity v p =
      (1 / (T : ℝ)) * ∑ t : Fin T, ∑ w : Fin (v t), (traitMarginal v p t w) ^ 2 := rfl

/-- Theoretical minimum Shared Identity $\mathcal{S}_{\min} := \frac{1}{T} \sum_{t=1}^T
\frac{1}{v_t}$ achieved at the uniform distribution (`\label{main_thm}(ii)`). -/
noncomputable def sharedIdentityMin {T : ℕ} (v : Fin T → ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, (1 / (v t : ℝ))

lemma sharedIdentityMin_def {T : ℕ} (v : Fin T → ℕ) :
    sharedIdentityMin v = (1 / (T : ℝ)) * ∑ t : Fin T, (1 / (v t : ℝ)) := rfl

lemma sharedIdentityMin_pos {T : ℕ} {v : Fin T → ℕ} (hT : 0 < T) (hv : ∀ t, 0 < v t) :
    0 < sharedIdentityMin v := by
  rw [sharedIdentityMin_def]
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hne : (Finset.univ : Finset (Fin T)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hT⟩⟩
  refine mul_pos (one_div_pos.mpr hT') (Finset.sum_pos (fun t _ ↦ ?_) hne)
  exact one_div_pos.mpr (Nat.cast_pos.mpr (hv t))

lemma sum_sq_le_one_of_isProbDist {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    ∑ x : X, p x ^ 2 ≤ 1 := by
  calc ∑ x : X, p x ^ 2
      ≤ ∑ x : X, p x := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        nlinarith [hp.nonneg x, hp.le_one x]
    _ = 1 := hp.sum_eq_one

lemma one_le_card_mul_sum_sq_of_isProbDist {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) :
    1 ≤ (Fintype.card X : ℝ) * ∑ x : X, p x ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset X)) (f := p)
  rw [hp.sum_eq_one, one_pow, Finset.card_univ] at hcs
  exact hcs

lemma intersectionalDiversity_nonneg {T : ℕ} {v : Fin T → ℕ} {p : AggregateIdentity v → ℝ}
    (hC : 1 < numAggregateIdentities v) (hp : ProbabilityTheory.IsProbDist p) :
    0 ≤ intersectionalDiversity v p := by
  rw [intersectionalDiversity_def]
  have hC1 : (1 : ℝ) < (numAggregateIdentities v : ℝ) := by exact_mod_cast hC
  have hsq : ∑ c, p c ^ 2 ≤ 1 := sum_sq_le_one_of_isProbDist hp
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)

lemma intersectionalDiversity_le_one {T : ℕ} {v : Fin T → ℕ} {p : AggregateIdentity v → ℝ}
    (hC : 1 < numAggregateIdentities v) (hp : ProbabilityTheory.IsProbDist p) :
    intersectionalDiversity v p ≤ 1 := by
  rw [intersectionalDiversity_def]
  have hC1 : (1 : ℝ) < (numAggregateIdentities v : ℝ) := by exact_mod_cast hC
  have hcs := one_le_card_mul_sum_sq_of_isProbDist hp
  rw [card_aggregateIdentity] at hcs
  have hsub : 0 < (numAggregateIdentities v : ℝ) - 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_one hsub]
  nlinarith

lemma intersectionalDiversity_pi_single {T : ℕ} (v : Fin T → ℕ) (c₀ : AggregateIdentity v) :
    intersectionalDiversity v (Pi.single c₀ (1 : ℝ) : AggregateIdentity v → ℝ) = 0 := by
  rw [intersectionalDiversity_def]
  have hsum : ∑ c : AggregateIdentity v,
      (Pi.single c₀ (1 : ℝ) : AggregateIdentity v → ℝ) c ^ 2 = 1 := by
    simp [Pi.single_apply]
  rw [hsum, sub_self, mul_zero]

lemma intersectionalDiversity_uniform {T : ℕ} {v : Fin T → ℕ}
    (hC : 1 < numAggregateIdentities v) :
    intersectionalDiversity v (fun _ : AggregateIdentity v ↦ 1 / (numAggregateIdentities v : ℝ)) =
      1 := by
  rw [intersectionalDiversity_def]
  have hC1 : (1 : ℝ) < (numAggregateIdentities v : ℝ) := by exact_mod_cast hC
  have hCne : (numAggregateIdentities v : ℝ) ≠ 0 := by linarith
  have hCsub : (numAggregateIdentities v : ℝ) - 1 ≠ 0 := by linarith
  have hsum : ∑ _ : AggregateIdentity v, (1 / (numAggregateIdentities v : ℝ)) ^ 2 =
      1 / (numAggregateIdentities v : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, card_aggregateIdentity, nsmul_eq_mul]
    field_simp
  rw [hsum]
  field_simp

lemma sharedIdentity_nonneg {T : ℕ} (v : Fin T → ℕ) (p : AggregateIdentity v → ℝ) :
    0 ≤ sharedIdentity v p := by
  rw [sharedIdentity_def]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T)) ?_
  refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun w _ ↦ sq_nonneg _

lemma sharedIdentity_le_one {T : ℕ} {v : Fin T → ℕ} {p : AggregateIdentity v → ℝ}
    (hT : 0 < T) (hp : ProbabilityTheory.IsProbDist p) :
    sharedIdentity v p ≤ 1 := by
  rw [sharedIdentity_def]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum : ∑ t : Fin T, ∑ w : Fin (v t), (traitMarginal v p t w) ^ 2 ≤ (T : ℝ) := by
    calc ∑ t : Fin T, ∑ w : Fin (v t), (traitMarginal v p t w) ^ 2
        ≤ ∑ _t : Fin T, (1 : ℝ) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          exact sum_sq_le_one_of_isProbDist (isProbDist_traitMarginal hp t)
      _ = (T : ℝ) := by simp
  rw [one_div_mul_eq_div, div_le_one hTpos]
  exact hsum

lemma sharedIdentity_pi_single {T : ℕ} {v : Fin T → ℕ} (hT : 0 < T)
    (c₀ : AggregateIdentity v) :
    sharedIdentity v (Pi.single c₀ (1 : ℝ)) = 1 := by
  rw [sharedIdentity_def]
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hT)
  have hmarg : ∀ (t : Fin T) (w : Fin (v t)),
      traitMarginal v (Pi.single c₀ (1 : ℝ)) t w = if c₀ t = w then 1 else 0 := by
    intro t w
    rw [traitMarginal_def]
    by_cases htw : c₀ t = w
    · subst htw
      have hc₀ : c₀ ∈ Finset.univ.filter (fun c : AggregateIdentity v ↦ c t = c₀ t) := by
        simp
      rw [Finset.sum_eq_single c₀]
      · simp
      · intro c _ hne
        simp [hne]
      · intro hnot
        exact False.elim (hnot hc₀)
    · simp only [htw, ↓reduceIte]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [Finset.mem_filter] at hc
      have hne : c ≠ c₀ := fun h ↦ htw (h ▸ hc.2)
      simp [hne]
  simp only [hmarg]
  have hinner : ∀ t : Fin T,
      ∑ w : Fin (v t), (if c₀ t = w then (1 : ℝ) else 0) ^ 2 = 1 := by
    intro t
    rw [Finset.sum_eq_single (c₀ t)]
    · simp
    · intro w _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

/-! ### Finite Population, Shared Trait Counts, and Sampling With/Without Replacement -/

/-- Number $X(i, j)$ of traits on which individuals $i, j \in G$ share the same value. -/
def sharedTraitCount {G : Type*} {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) (i j : G) : ℕ :=
  #{t : Fin T | Z i t = Z j t}

lemma sharedTraitCount_def {G : Type*} {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) (i j : G) :
    sharedTraitCount Z i j = #{t : Fin T | Z i t = Z j t} := rfl

lemma sharedTraitCount_comm {G : Type*} {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) (i j : G) :
    sharedTraitCount Z i j = sharedTraitCount Z j i := by
  simp only [sharedTraitCount_def, eq_comm]

lemma sharedTraitCount_self {G : Type*} {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) (i : G) :
    sharedTraitCount Z i i = T := by
  simp [sharedTraitCount_def]

lemma sharedTraitCount_le {G : Type*} {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) (i j : G) :
    sharedTraitCount Z i j ≤ T := by
  simpa [sharedTraitCount_def] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin T)) (fun t ↦ Z i t = Z j t))

lemma sharedTraitCount_eq_top_iff {G : Type*} {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) (i j : G) :
    sharedTraitCount Z i j = T ↔ Z i = Z j := by
  rw [sharedTraitCount_def]
  constructor
  · intro h
    funext t
    have hcard : #{s : Fin T | Z i s = Z j s} = #(Finset.univ : Finset (Fin T)) := by
      simpa using h
    have hfilter := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard.symm)
    have ht : t ∈ Finset.univ.filter (fun s : Fin T ↦ Z i s = Z j s) := by
      rw [hfilter]; exact Finset.mem_univ t
    exact (Finset.mem_filter.mp ht).2
  · intro h
    simp [h]

/-- Indicator decomposition `\eqref{e:Y}`:
$X(i, j) = \sum_{t=1}^T \sum_{w=1}^{v_t} \mathbf{1}_{Z_t(i) = w} \mathbf{1}_{Z_t(j) = w}$. -/
lemma sharedTraitCount_eq_sum_indicator {G : Type*} {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) (i j : G) :
    (sharedTraitCount Z i j : ℝ) =
      ∑ t : Fin T, ∑ w : Fin (v t),
        (if Z i t = w then (1 : ℝ) else 0) * (if Z j t = w then 1 else 0) := by
  rw [sharedTraitCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single (Z i t)]
  · by_cases hij : Z i t = Z j t
    · simp [hij]
    · have hji : Z j t ≠ Z i t := Ne.symm hij
      simp [hij, hji]
  · intro w _ hne
    simp [Ne.symm hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Empirical distribution $p = Z_\# \mu$ of aggregate identities in a finite population $G$. -/
noncomputable def empiricalDist {G : Type*} [Fintype G] {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) (c : AggregateIdentity v) : ℝ :=
  (1 / (Fintype.card G : ℝ)) * (#{j : G | Z j = c} : ℝ)

lemma empiricalDist_def {G : Type*} [Fintype G] {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) :
    empiricalDist Z = fun c ↦ (1 / (Fintype.card G : ℝ)) * (#{j : G | Z j = c} : ℝ) := rfl

lemma empiricalDist_apply {G : Type*} [Fintype G] {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) (c : AggregateIdentity v) :
    empiricalDist Z c = (1 / (Fintype.card G : ℝ)) * (#{j : G | Z j = c} : ℝ) := rfl

lemma isProbDist_empiricalDist {G : Type*} [Fintype G] [Nonempty G] {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) :
    ProbabilityTheory.IsProbDist (empiricalDist Z) := by
  classical
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun c ↦ mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _), ?_⟩
  simp only [empiricalDist_apply, ← Finset.mul_sum, ← Nat.cast_sum]
  have hsum : ∑ c : AggregateIdentity v, #{j : G | Z j = c} = Fintype.card G := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      rw [Finset.mem_filter] at hj₁ hj₂
      exact hne (hj₁.2.symm.trans hj₂.2)
  rw [hsum]
  have hN : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

lemma traitMarginal_empiricalDist {G : Type*} [Fintype G] {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) (t : Fin T) (w : Fin (v t)) :
    traitMarginal v (empiricalDist Z) t w =
      (1 / (Fintype.card G : ℝ)) * (#{j : G | Z j t = w} : ℝ) := by
  classical
  rw [traitMarginal_def]
  simp only [empiricalDist_apply, ← Finset.mul_sum, ← Nat.cast_sum]
  congr 2
  rw [← Finset.card_biUnion]
  · congr 1
    ext j
    simp
  · intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [Finset.mem_filter] at hj₁ hj₂
    exact hne (hj₁.2.symm.trans hj₂.2)

/-- The set $O = \{(i, j) \in G \times G : i \neq j\}$ of pairs of distinct individuals. -/
def distinctPairs (G : Type*) [Fintype G] [DecidableEq G] : Finset (G × G) :=
  Finset.univ.filter (fun ij : G × G ↦ ij.1 ≠ ij.2)

lemma distinctPairs_def (G : Type*) [Fintype G] [DecidableEq G] :
    distinctPairs G = Finset.univ.filter (fun ij : G × G ↦ ij.1 ≠ ij.2) := rfl

lemma mem_distinctPairs {G : Type*} [Fintype G] [DecidableEq G] {ij : G × G} :
    ij ∈ distinctPairs G ↔ ij.1 ≠ ij.2 := by
  simp [distinctPairs]

lemma card_distinctPairs (G : Type*) [Fintype G] [DecidableEq G] :
    #(distinctPairs G) = Fintype.card G * (Fintype.card G - 1) := by
  have hdiag : (Finset.univ.image (fun i : G ↦ (i, i))).card = Fintype.card G := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
  have hsdiff : distinctPairs G = Finset.univ \ Finset.univ.image (fun i : G ↦ (i, i)) := by
    ext ⟨i, j⟩
    simp [distinctPairs, eq_comm]
  rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_prod, hdiag, Nat.mul_sub_left_distrib, mul_one]

/-- Original finite-sample Shared Identity measure $\mathcal{S}_N$ (`\eqref{eqn: OG S}`),
expressed symmetrically over distinct pairs $(i, j) \in O$ (`\eqref{e:EY}`). -/
noncomputable def sampleSharedIdentity {G : Type*} [Fintype G] [DecidableEq G] {T : ℕ}
    {v : Fin T → ℕ} (Z : G → AggregateIdentity v) : ℝ :=
  (1 / (T : ℝ)) *
    ((∑ ij ∈ distinctPairs G, (sharedTraitCount Z ij.1 ij.2 : ℝ)) /
      ((Fintype.card G * (Fintype.card G - 1) : ℕ) : ℝ))

lemma sampleSharedIdentity_def {G : Type*} [Fintype G] [DecidableEq G] {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) :
    sampleSharedIdentity Z =
      (1 / (T : ℝ)) *
        ((∑ ij ∈ distinctPairs G, (sharedTraitCount Z ij.1 ij.2 : ℝ)) /
          ((Fintype.card G * (Fintype.card G - 1) : ℕ) : ℝ)) := rfl

/-- Equivalence between the symmetric distinct-pair sum and the ordered sum
$\sum_{i > j} X(i, j) / \binom{N}{2}$ in `\eqref{eqn: OG S}` for $G = \mathrm{Fin}\, N$. -/
lemma sampleSharedIdentity_fin_eq_choose {N T : ℕ} {v : Fin T → ℕ}
    (Z : Fin N → AggregateIdentity v) :
    sampleSharedIdentity Z =
      (1 / (T : ℝ)) *
        ((∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i),
          (sharedTraitCount Z i j : ℝ)) / (Nat.choose N 2 : ℝ)) := by
  rw [sampleSharedIdentity_def, Fintype.card_fin]
  have hsum : ∑ ij ∈ distinctPairs (Fin N), (sharedTraitCount Z ij.1 ij.2 : ℝ) =
      2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i),
        (sharedTraitCount Z i j : ℝ) := by
    have hsplit : distinctPairs (Fin N) =
        (Finset.univ.filter (fun ij : Fin N × Fin N ↦ ij.2 < ij.1)) ∪
        (Finset.univ.filter (fun ij : Fin N × Fin N ↦ ij.1 < ij.2)) := by
      ext ⟨i, j⟩
      simp only [mem_distinctPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt.trans or_comm
    have hdisj : Disjoint
        (Finset.univ.filter (fun ij : Fin N × Fin N ↦ ij.2 < ij.1))
        (Finset.univ.filter (fun ij : Fin N × Fin N ↦ ij.1 < ij.2)) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    rw [hsplit, Finset.sum_union hdisj]
    have hswap : ∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N ↦ ij.1 < ij.2),
        (sharedTraitCount Z ij.1 ij.2 : ℝ) =
        ∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N ↦ ij.2 < ij.1),
          (sharedTraitCount Z ij.1 ij.2 : ℝ) := by
      refine Finset.sum_bij (fun ij _ ↦ (ij.2, ij.1)) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hij
        simpa using hij
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
        cases h; rfl
      · intro ⟨i, j⟩ hij
        refine ⟨(j, i), ?_, rfl⟩
        simpa using hij
      · intro ⟨i, j⟩ _
        rw [sharedTraitCount_comm]
    rw [hswap, ← two_mul]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_bij (fun ij _ ↦ ij.2) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
      rcases hab with ⟨hba, rfl⟩
      exact hba
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      dsimp at h
      subst h
      rw [h₁.2, h₂.2]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨(i, j), ?_, rfl⟩
      simp [hj]
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      rw [hab.2]
  have hchoose : ((N * (N - 1) : ℕ) : ℝ) = 2 * (Nat.choose N 2 : ℝ) := by
    have hnat : N * (N - 1) = 2 * Nat.choose N 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd).symm
    exact_mod_cast hnat
  rw [hsum, hchoose]
  by_cases hch : (Nat.choose N 2 : ℝ) = 0
  · simp [hch]
  · congr 1
    field_simp

/-- Probability $P(X = x)$ that two individuals sampled uniformly with replacement share
exactly $x$ traits. -/
noncomputable def probSharedTraitsWithReplacement {G : Type*} [Fintype G] {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) (x : ℕ) : ℝ :=
  (#{ij : G × G | sharedTraitCount Z ij.1 ij.2 = x} : ℝ) / ((Fintype.card G : ℝ) ^ 2)

lemma probSharedTraitsWithReplacement_def {G : Type*} [Fintype G] {T : ℕ} {v : Fin T → ℕ}
    (Z : G → AggregateIdentity v) (x : ℕ) :
    probSharedTraitsWithReplacement Z x =
      (#{ij : G × G | sharedTraitCount Z ij.1 ij.2 = x} : ℝ) / ((Fintype.card G : ℝ) ^ 2) := rfl

/-- Probability $P(X|_O = x)$ that two distinct individuals sampled uniformly without
replacement share exactly $x$ traits. -/
noncomputable def probSharedTraitsWithoutReplacement {G : Type*} [Fintype G] [DecidableEq G]
    {T : ℕ} {v : Fin T → ℕ} (Z : G → AggregateIdentity v) (x : ℕ) : ℝ :=
  (((distinctPairs G).filter (fun ij ↦ sharedTraitCount Z ij.1 ij.2 = x)).card : ℝ) /
    ((Fintype.card G * (Fintype.card G - 1) : ℕ) : ℝ)

lemma probSharedTraitsWithoutReplacement_def {G : Type*} [Fintype G] [DecidableEq G]
    {T : ℕ} {v : Fin T → ℕ} (Z : G → AggregateIdentity v) (x : ℕ) :
    probSharedTraitsWithoutReplacement Z x =
      (((distinctPairs G).filter (fun ij ↦ sharedTraitCount Z ij.1 ij.2 = x)).card : ℝ) /
        ((Fintype.card G * (Fintype.card G - 1) : ℕ) : ℝ) := rfl

lemma probSharedTraitsWithReplacement_top_eq_sum_sq {G : Type*} [Fintype G] [Nonempty G]
    {T : ℕ} {v : Fin T → ℕ} (Z : G → AggregateIdentity v) :
    probSharedTraitsWithReplacement Z T =
      ∑ c : AggregateIdentity v, (empiricalDist Z c) ^ 2 := by
  classical
  rw [probSharedTraitsWithReplacement_def]
  have hcard : #{ij : G × G | sharedTraitCount Z ij.1 ij.2 = T} =
      ∑ c : AggregateIdentity v, #{j : G | Z j = c} ^ 2 := by
    have hset : Finset.univ.filter (fun ij : G × G ↦ sharedTraitCount Z ij.1 ij.2 = T) =
        Finset.univ.biUnion (fun c : AggregateIdentity v ↦
          (Finset.univ.filter (fun j : G ↦ Z j = c)) ×ˢ
          (Finset.univ.filter (fun j : G ↦ Z j = c))) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, sharedTraitCount_eq_top_iff]
      constructor
      · intro h
        exact ⟨Z i, rfl, h.symm⟩
      · rintro ⟨c, h1, h2⟩
        exact h1.trans h2.symm
    rw [hset, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.card_product, sq]
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  rw [hcard, Nat.cast_sum]
  simp only [empiricalDist_apply, Nat.cast_pow, mul_pow, ← Finset.mul_sum]
  have hN : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Probabilistic interpretation `\eqref{ID_defn}`:
$\mathcal{D}(Z_\#\mu) = \frac{C}{C - 1}(1 - P(X = T))$. -/
theorem intersectionalDiversity_empiricalDist_eq_prob {G : Type*} [Fintype G] [Nonempty G]
    {T : ℕ} {v : Fin T → ℕ} (Z : G → AggregateIdentity v) :
    intersectionalDiversity v (empiricalDist Z) =
      ((numAggregateIdentities v : ℝ) / ((numAggregateIdentities v : ℝ) - 1)) *
        (1 - probSharedTraitsWithReplacement Z T) := by
  rw [intersectionalDiversity_def, probSharedTraitsWithReplacement_top_eq_sum_sq]

/-- Probabilistic interpretation `\eqref{Sinf_def}`:
$\mathcal{S}(Z_\#\mu) = \frac{1}{T} \sum_{x=0}^T x \, P(X = x) = \frac{\mathbb{E}[X]}{T}$. -/
theorem sharedIdentity_empiricalDist_eq_expectation {G : Type*} [Fintype G] [Nonempty G]
    {T : ℕ} {v : Fin T → ℕ} (Z : G → AggregateIdentity v) :
    sharedIdentity v (empiricalDist Z) =
      (1 / (T : ℝ)) *
        ∑ x ∈ Finset.range (T + 1), (x : ℝ) * probSharedTraitsWithReplacement Z x := by
  have hsum_sq : ∑ t : Fin T, ∑ w : Fin (v t), (traitMarginal v (empiricalDist Z) t w) ^ 2 =
      ((∑ ij : G × G, (sharedTraitCount Z ij.1 ij.2 : ℝ)) / ((Fintype.card G : ℝ) ^ 2)) := by
    simp only [traitMarginal_empiricalDist, mul_pow, ← Finset.mul_sum]
    have hN : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcount : ∑ t : Fin T, ∑ w : Fin (v t), (#{j : G | Z j t = w} : ℝ) ^ 2 =
        ∑ ij : G × G, (sharedTraitCount Z ij.1 ij.2 : ℝ) := by
      simp_rw [sharedTraitCount_eq_sum_indicator]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [sq, Fintype.sum_prod_type]
      dsimp only
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hcount]
    field_simp
  have hfib : ∑ ij : G × G, (sharedTraitCount Z ij.1 ij.2 : ℝ) =
      ∑ x ∈ Finset.range (T + 1),
        (x : ℝ) * (#{ij : G × G | sharedTraitCount Z ij.1 ij.2 = x} : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ij : G × G ↦ sharedTraitCount Z ij.1 ij.2)
      (t := Finset.range (T + 1))
      (fun ij _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (sharedTraitCount_le Z ij.1 ij.2)))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcongr : ∑ ij ∈ Finset.univ.filter (fun ij : G × G ↦ sharedTraitCount Z ij.1 ij.2 = x),
        (sharedTraitCount Z ij.1 ij.2 : ℝ) =
        ∑ _ij ∈ Finset.univ.filter (fun ij : G × G ↦ sharedTraitCount Z ij.1 ij.2 = x),
          (x : ℝ) := by
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [(Finset.mem_filter.mp hij).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [sharedIdentity_def, hsum_sq, hfib]
  simp only [probSharedTraitsWithReplacement_def, mul_div_assoc', ← Finset.sum_div]

/-- **Lemma 1**: For a population $G$ of $N$ individuals with $T$
traits having mutually exclusive values, the finite-sample Shared Identity measure $\mathcal{S}_N$
equals the expected fraction of shared traits when sampling distinct pairs without replacement:
$$\mathcal{S}_N = \frac{1}{T} \frac{\sum_{i > j} X(i, j)}{\binom{N}{2}}
  = \frac{1}{T} \sum_{x=0}^T x \, P(X|_O = x).$$ -/
theorem lemma_prob_int_S {N T : ℕ} {v : Fin T → ℕ} (Z : Fin N → AggregateIdentity v) :
    sampleSharedIdentity Z =
      (1 / (T : ℝ)) *
        ((∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j < i),
          (sharedTraitCount Z i j : ℝ)) / (Nat.choose N 2 : ℝ)) ∧
    sampleSharedIdentity Z =
      (1 / (T : ℝ)) *
        ∑ x ∈ Finset.range (T + 1), (x : ℝ) * probSharedTraitsWithoutReplacement Z x := by
  refine ⟨sampleSharedIdentity_fin_eq_choose Z, ?_⟩
  rw [sampleSharedIdentity_def, Fintype.card_fin]
  congr 1
  have hfib : ∑ ij ∈ distinctPairs (Fin N), (sharedTraitCount Z ij.1 ij.2 : ℝ) =
      ∑ x ∈ Finset.range (T + 1),
        (x : ℝ) * (((distinctPairs (Fin N)).filter
          (fun ij ↦ sharedTraitCount Z ij.1 ij.2 = x)).card : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ij : Fin N × Fin N ↦ sharedTraitCount Z ij.1 ij.2)
      (t := Finset.range (T + 1))
      (fun ij _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (sharedTraitCount_le Z ij.1 ij.2)))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcongr : ∑ ij ∈ (distinctPairs (Fin N)).filter
        (fun ij ↦ sharedTraitCount Z ij.1 ij.2 = x), (sharedTraitCount Z ij.1 ij.2 : ℝ) =
        ∑ _ij ∈ (distinctPairs (Fin N)).filter
          (fun ij ↦ sharedTraitCount Z ij.1 ij.2 = x), (x : ℝ) := by
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [(Finset.mem_filter.mp hij).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hfib]
  simp only [probSharedTraitsWithoutReplacement_def, Fintype.card_fin, mul_div_assoc',
    ← Finset.sum_div]

/-- Uniform probability distribution $\nu(\{(i, j)\}) = \frac{1}{N(N-1)}$ on the set
$O = \{(i, j) \in G \times G : i \neq j\}$ of distinct pairs. -/
noncomputable def uniformDistinctDist (G : Type*) [Fintype G] [DecidableEq G]
    (_ij : {ij : G × G // ij ∈ distinctPairs G}) : ℝ :=
  1 / ((Fintype.card G * (Fintype.card G - 1) : ℕ) : ℝ)

lemma isProbDist_uniformDistinctDist {G : Type*} [Fintype G] [DecidableEq G]
    (hN : 2 ≤ Fintype.card G) :
    ProbabilityTheory.IsProbDist (uniformDistinctDist G) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp only [uniformDistinctDist, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    card_distinctPairs, nsmul_eq_mul]
  have hpos : 0 < Fintype.card G * (Fintype.card G - 1) := Nat.mul_pos (by omega) (by omega)
  have hne : ((Fintype.card G * (Fintype.card G - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  field_simp

/-- Uniform probability measure $\nu(U) = \frac{|U|}{N(N-1)}$ on $O = \{(i, j) \in G \times G :
i \neq j\}$ for a population $G$ of size $N \ge 2$ (`\eqref{e:EY}`). -/
noncomputable def uniformDistinctMeasure {G : Type*} [Fintype G] [DecidableEq G]
    (hN : 2 ≤ Fintype.card G) :
    @MeasureTheory.Measure {ij : G × G // ij ∈ distinctPairs G} ⊤ :=
  @PMF.toMeasure _ ⊤ ((isProbDist_uniformDistinctDist hN).toPMF)

/-- Measure-theoretic pushforward formulation of Lemma 1 (`\eqref{e:EY}`):
$\mathcal{S}_N = \frac{1}{T} \int_{\mathbb{N}} y \, \mathrm{d}(Y_\# \nu)(y)$. -/
theorem lemma_prob_int_S_measure {G : Type*} [Fintype G] [DecidableEq G]
    (hN : 2 ≤ Fintype.card G) {T : ℕ} {v : Fin T → ℕ} (Z : G → AggregateIdentity v) :
    sampleSharedIdentity Z =
      (1 / (T : ℝ)) *
        ∫ y : ℕ, (y : ℝ) ∂(@MeasureTheory.Measure.map _ _ ⊤ _
          (fun ij : {ij : G × G // ij ∈ distinctPairs G} ↦ sharedTraitCount Z ij.1.1 ij.1.2)
          (uniformDistinctMeasure hN)) := by
  let : MeasurableSpace {ij : G × G // ij ∈ distinctPairs G} := ⊤
  have : MeasureTheory.IsProbabilityMeasure (uniformDistinctMeasure hN) :=
    PMF.toMeasure.isProbabilityMeasure _
  have hint : ∫ y : ℕ, (y : ℝ) ∂(MeasureTheory.Measure.map
      (fun ij : {ij : G × G // ij ∈ distinctPairs G} ↦ sharedTraitCount Z ij.1.1 ij.1.2)
      (uniformDistinctMeasure hN)) =
      (∑ ij ∈ distinctPairs G, (sharedTraitCount Z ij.1 ij.2 : ℝ)) /
        ((Fintype.card G * (Fintype.card G - 1) : ℕ) : ℝ) := by
    rw [MeasureTheory.integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite)]
    simp only [uniformDistinctMeasure, MeasureTheory.Measure.real,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      ProbabilityTheory.IsProbDist.toReal_toPMF_apply, uniformDistinctDist,
      smul_eq_mul, one_div, inv_mul_eq_div, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_coe_sort (distinctPairs G) (fun ij ↦ (sharedTraitCount Z ij.1 ij.2 : ℝ))]
  rw [sampleSharedIdentity_def, hint]

end Papers.arxiv_2509_14237
