module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Péter L. Erdős, Gábor Lippner, Na'ama Nevo, and Lajos Soukup, "Any fully graphic region of degree
sequences can be sampled rapidly", arXiv:2511.13564 (v1), https://arxiv.org/abs/2511.13564v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_13564/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.ErdosGallai
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2511_13564.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal `LEG` Degree Sequences and Characterization of Fully Graphic Simple Regions

Formalizes the extremal degree sequence $\mathrm{LEG}(n, \Sigma, c_1, c_2)$ associated with a
simple degree sequence region $\mathbb{D}(n, \Sigma, c_1, c_2)$, its real-floor and fractional-part
formulas, downward closure of the antitone Erdős–Gallai inequalities under prefix-sum majorization,
and the equivalence between full graphicality of a nonempty simple region and graphicality of its
associated $\mathrm{LEG}$ sequence, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_13564.legSeq`: the extremal antitone sequence
  $\mathrm{LEG}(n, \Sigma, c_1, c_2)$ on `Fin n`, together with its coordinate, prefix-sum, total
  sum, simple-region membership, and real-floor/fractional-part equations (`legSeq_apply_of_lt`,
  `prefix_sum_legSeq_of_lt`, `floor_alpha_eq_div`, `fract_alpha_eq_mod`, `sum_legSeq`,
  `legSeq_mem_simpleRegion`).
* `Papers.arxiv_2511_13564.isErdosGallai_of_majorized`: downward closure of
  `SimpleGraph.IsErdosGallai` under antitone prefix-sum majorization, proved by elementary
  antitone Robin-Hood transfers.
* `Papers.arxiv_2511_13564.prefix_sum_le_legSeq`,
  `Papers.arxiv_2511_13564.prefix_sum_sortDesc_le_legSeq`: prefix-sum majorization of every
  sequence in `simpleRegion n σ c₁ c₂` (and its nonincreasing rearrangement) by
  `legSeq n σ c₁ c₂`.
* `Papers.arxiv_2511_13564.isFullyGraphic_simpleRegion_iff_isGraphical_legSeq`: a nonempty simple
  region $\mathbb{D}(n, \Sigma, c_1, c_2)$ is fully graphic if and only if
  $\mathrm{LEG}(n, \Sigma, c_1, c_2)$ is graphical.
* `Papers.arxiv_2511_13564.isGraphical_legSeq_fin4_witness`: concrete nontrivial witness on
  `Fin 4` certifying joint satisfiability of the hypotheses and positive characterization.

## Source correspondence

`p-stable-final.tex` (`arXiv:2511.13564v1`):
* Extremal sequence $\mathrm{LEG}(n, \Sigma, c_1, c_2)$ and parameter $\alpha$
  (`\label{eq:LEG}`, lines 1232–1241): `legSeq`, `floor_alpha_eq_div`, `fract_alpha_eq_mod`,
  `legSeq_mem_simpleRegion`.
* Lemma 3.1 (`\label{lem:LEG}`, lines 1245–1247):
  `isErdosGallai_of_majorized`, `prefix_sum_sortDesc_le_legSeq`,
  `isFullyGraphic_simpleRegion_iff_isGraphical_legSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_13564

open Finset SimpleGraph

/-! ### Finite index prefix and suffix helpers -/

section FinFilters

private theorem filter_val_lt_of_ge {n k : ℕ} (hk : n ≤ k) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k) = Finset.univ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact iff_true_intro (lt_of_lt_of_le i.2 hk)

private theorem filter_val_lt_succ {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < k) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := by omega
    rw [filter_val_lt_succ hkn, Finset.card_insert_of_notMem (by simp), ih (by omega)]

private theorem sum_val_lt_add_sum_val_ge {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → M) (k : ℕ) :
    (∑ i : Fin n with i.1 < k, f i) + (∑ i : Fin n with k ≤ i.1, f i) = ∑ i : Fin n, f i := by
  have hfilter :
      (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1) =
        (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < k) := by
    ext i
    simp [not_lt]
  rw [hfilter]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k) f

private theorem card_filter_val_ge {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1).card = n - k := by
  have htot := sum_val_lt_add_sum_val_ge (fun _ : Fin n ↦ (1 : ℕ)) k
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
  rw [card_filter_val_lt hk] at htot
  omega

end FinFilters

/-! ### The extremal sequence `LEG(n, Σ, c₁, c₂)` -/

section LegSeq

/-- The extremal degree sequence `LEG(n, Σ, c₁, c₂)` associated with `simpleRegion n σ c₁ c₂`.
When `c₂ < c₁`, let `q = (σ - n * c₂) / (c₁ - c₂)` and `rem = (σ - n * c₂) % (c₁ - c₂)`: the first
`q` entries equal `c₁`, entry `q` (when `q < n`) equals `c₂ + rem`, and all remaining entries equal
`c₂`. When `c₁ ≤ c₂`, all entries equal `c₂`. -/
def legSeq (n σ c₁ c₂ : ℕ) : Fin n → ℕ :=
  fun i ↦
    if c₁ ≤ c₂ then c₂
    else if i.1 < (σ - n * c₂) / (c₁ - c₂) then c₁
    else if i.1 = (σ - n * c₂) / (c₁ - c₂) then c₂ + (σ - n * c₂) % (c₁ - c₂)
    else c₂

/-- Definitional equation for `legSeq`. -/
theorem legSeq_def (n σ c₁ c₂ : ℕ) :
    legSeq n σ c₁ c₂ = fun i ↦
      if c₁ ≤ c₂ then c₂
      else if i.1 < (σ - n * c₂) / (c₁ - c₂) then c₁
      else if i.1 = (σ - n * c₂) / (c₁ - c₂) then c₂ + (σ - n * c₂) % (c₁ - c₂)
      else c₂ := by rfl

/-- Coordinate evaluation of `legSeq`. -/
@[simp, grind =]
theorem legSeq_apply (n σ c₁ c₂ : ℕ) (i : Fin n) :
    legSeq n σ c₁ c₂ i =
      if c₁ ≤ c₂ then c₂
      else if i.1 < (σ - n * c₂) / (c₁ - c₂) then c₁
      else if i.1 = (σ - n * c₂) / (c₁ - c₂) then c₂ + (σ - n * c₂) % (c₁ - c₂)
      else c₂ := by rfl

/-- Coordinate evaluation of `legSeq n σ c₁ c₂` in the nondegenerate regime `c₂ < c₁`. -/
theorem legSeq_apply_of_lt {n σ c₁ c₂ : ℕ} (hc₁₂ : c₂ < c₁) (i : Fin n) :
    legSeq n σ c₁ c₂ i =
      if i.1 < (σ - n * c₂) / (c₁ - c₂) then c₁
      else if i.1 = (σ - n * c₂) / (c₁ - c₂) then c₂ + (σ - n * c₂) % (c₁ - c₂)
      else c₂ := by
  have hc_not : ¬ c₁ ≤ c₂ := by omega
  simp [legSeq_apply, hc_not]

/-- Real-floor formula matching `⌊α⌋₊ = (σ - n * c₂) / (c₁ - c₂)` for
`α = (σ - n * c₂) / (c₁ - c₂)` in `ℝ`. -/
theorem floor_alpha_eq_div {n σ c₁ c₂ : ℕ} (hc₁₂ : c₂ < c₁) (hlow : n * c₂ ≤ σ) :
    ⌊(((σ : ℝ) - n * c₂) / ((c₁ : ℝ) - c₂))⌋₊ = (σ - n * c₂) / (c₁ - c₂) := by
  set d := c₁ - c₂
  set q := (σ - n * c₂) / d
  set rem := (σ - n * c₂) % d
  have hd_pos : (0 : ℝ) < (c₁ : ℝ) - c₂ := sub_pos.mpr (by exact_mod_cast hc₁₂)
  have hdiv_nat : d * q + rem = σ - n * c₂ := Nat.div_add_mod (σ - n * c₂) d
  have hrem_lt : rem < d := Nat.mod_lt _ (Nat.sub_pos_of_lt hc₁₂)
  have hnum_eq : ((σ : ℝ) - n * c₂) = ((c₁ : ℝ) - c₂) * q + rem := by
    have hcast := congrArg (Nat.cast (R := ℝ)) hdiv_nat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hc₁₂.le, Nat.cast_sub hlow, Nat.cast_mul] at hcast
    linarith
  have hα_nonneg : 0 ≤ (((σ : ℝ) - n * c₂) / ((c₁ : ℝ) - c₂)) := by
    apply div_nonneg _ hd_pos.le
    have : (n : ℝ) * c₂ ≤ σ := by exact_mod_cast hlow
    linarith
  rw [Nat.floor_eq_iff hα_nonneg]
  constructor
  · rw [le_div_iff₀ hd_pos]
    have hrem_nonneg : (0 : ℝ) ≤ rem := Nat.cast_nonneg rem
    linarith
  · rw [div_lt_iff₀ hd_pos]
    have hrem_lt_real : (rem : ℝ) < (c₁ : ℝ) - c₂ := by
      have h1 : (rem : ℝ) < (d : ℝ) := by exact_mod_cast hrem_lt
      rwa [Nat.cast_sub hc₁₂.le] at h1
    linarith

/-- Real fractional-part formula matching `c₂ + (c₁ - c₂) * {α} = c₂ + (σ - n * c₂) % (c₁ - c₂)`. -/
theorem fract_alpha_eq_mod {n σ c₁ c₂ : ℕ} (hc₁₂ : c₂ < c₁) (hlow : n * c₂ ≤ σ) :
    (c₂ : ℝ) + ((c₁ : ℝ) - c₂) * Int.fract (((σ : ℝ) - n * c₂) / ((c₁ : ℝ) - c₂)) =
      ((c₂ + (σ - n * c₂) % (c₁ - c₂) : ℕ) : ℝ) := by
  set α : ℝ := ((σ : ℝ) - n * c₂) / ((c₁ : ℝ) - c₂)
  set d := c₁ - c₂
  set q := (σ - n * c₂) / d
  set rem := (σ - n * c₂) % d
  have hd_pos : (0 : ℝ) < (c₁ : ℝ) - c₂ := sub_pos.mpr (by exact_mod_cast hc₁₂)
  have hdiv_nat : d * q + rem = σ - n * c₂ := Nat.div_add_mod (σ - n * c₂) d
  have hrem_lt : rem < d := Nat.mod_lt _ (Nat.sub_pos_of_lt hc₁₂)
  have hnum_eq : ((σ : ℝ) - n * c₂) = ((c₁ : ℝ) - c₂) * q + rem := by
    have hcast := congrArg (Nat.cast (R := ℝ)) hdiv_nat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hc₁₂.le, Nat.cast_sub hlow, Nat.cast_mul] at hcast
    linarith
  have hfloor : ⌊α⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    constructor
    · rw [le_div_iff₀ hd_pos]
      have : (0 : ℝ) ≤ rem := Nat.cast_nonneg rem
      linarith
    · rw [div_lt_iff₀ hd_pos]
      have h1 : (rem : ℝ) < (d : ℝ) := by exact_mod_cast hrem_lt
      rw [Nat.cast_sub hc₁₂.le] at h1
      linarith
  have hfract := Int.fract_add_floor α
  rw [hfloor, Int.cast_natCast] at hfract
  have hmul : ((c₁ : ℝ) - c₂) * (Int.fract α + (q : ℝ)) = ((c₁ : ℝ) - c₂) * α :=
    congrArg (((c₁ : ℝ) - c₂) * ·) hfract
  have hα_mul : ((c₁ : ℝ) - c₂) * α = (σ : ℝ) - n * c₂ := mul_div_cancel₀ _ hd_pos.ne'
  rw [Nat.cast_add]
  linarith

/-- `legSeq n σ c₁ c₂` is always antitone on `Fin n`. -/
theorem antitone_legSeq (n σ c₁ c₂ : ℕ) : Antitone (legSeq n σ c₁ c₂) := by
  intro i j hij
  have hij_val : i.1 ≤ j.1 := hij
  simp only [legSeq_apply]
  by_cases hc : c₁ ≤ c₂
  · simp [hc]
  · have hrem : (σ - n * c₂) % (c₁ - c₂) < c₁ - c₂ := Nat.mod_lt _ (by omega)
    split_ifs <;> omega

/-- Coordinate bounds `c₂ ≤ legSeq n σ c₁ c₂ i ≤ c₁` whenever `c₂ ≤ c₁`. -/
theorem legSeq_bounds (n σ : ℕ) {c₁ c₂ : ℕ} (hc₁₂ : c₂ ≤ c₁) (i : Fin n) :
    c₂ ≤ legSeq n σ c₁ c₂ i ∧ legSeq n σ c₁ c₂ i ≤ c₁ := by
  simp only [legSeq_apply]
  by_cases hc : c₁ ≤ c₂
  · simp only [hc, ↓reduceIte]; omega
  · have hrem : (σ - n * c₂) % (c₁ - c₂) < c₁ - c₂ := Nat.mod_lt _ (by omega)
    split_ifs <;> omega

/-- Prefix sum of the first `k ≤ n` entries of `legSeq n σ c₁ c₂` when `c₂ < c₁`. -/
theorem prefix_sum_legSeq_of_lt {n σ c₁ c₂ k : ℕ} (hc₁₂ : c₂ < c₁) (hk : k ≤ n) :
    ∑ i : Fin n with i.1 < k, legSeq n σ c₁ c₂ i =
      if k ≤ (σ - n * c₂) / (c₁ - c₂) then k * c₁
      else (σ - n * c₂) + k * c₂ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := by omega
    rw [filter_val_lt_succ hkn, Finset.sum_insert (by simp), ih (by omega),
      legSeq_apply_of_lt hc₁₂ ⟨k, hkn⟩]
    change (if k < (σ - n * c₂) / (c₁ - c₂) then c₁
        else if k = (σ - n * c₂) / (c₁ - c₂) then c₂ + (σ - n * c₂) % (c₁ - c₂) else c₂) +
      (if k ≤ (σ - n * c₂) / (c₁ - c₂) then k * c₁ else σ - n * c₂ + k * c₂) =
      if k + 1 ≤ (σ - n * c₂) / (c₁ - c₂) then (k + 1) * c₁ else σ - n * c₂ + (k + 1) * c₂
    set q := (σ - n * c₂) / (c₁ - c₂)
    set rem := (σ - n * c₂) % (c₁ - c₂)
    have hdiv : (c₁ - c₂) * q + rem = σ - n * c₂ := Nat.div_add_mod (σ - n * c₂) (c₁ - c₂)
    by_cases hkq : k + 1 ≤ q
    · have hk_lt : k < q := by omega
      have hk_le : k ≤ q := by omega
      simp only [hk_lt, hk_le, hkq, ↓reduceIte]
      ring
    · by_cases hk_eq : k = q
      · subst hk_eq
        simp only [lt_irrefl, le_refl, hkq, ↓reduceIte]
        rw [← hdiv]
        zify [hc₁₂.le]
        ring
      · have hk_not_lt : ¬ k < q := by omega
        have hk_not_le : ¬ k ≤ q := by omega
        simp only [hk_not_lt, hk_eq, hk_not_le, hkq, ↓reduceIte]
        ring

/-- The coordinate sum of `legSeq n σ c₁ c₂` equals `σ` when `c₂ ≤ c₁` and `n * c₂ ≤ σ ≤ n * c₁`. -/
theorem sum_legSeq {n σ c₁ c₂ : ℕ} (hc₁₂ : c₂ ≤ c₁) (hlow : n * c₂ ≤ σ) (hhigh : σ ≤ n * c₁) :
    ∑ i, legSeq n σ c₁ c₂ i = σ := by
  by_cases h_eq : c₁ = c₂
  · subst h_eq
    have hσ : σ = n * c₁ := by omega
    simp [hσ]
  · have hc_lt : c₂ < c₁ := by omega
    have hpref := prefix_sum_legSeq_of_lt (n := n) (σ := σ) hc_lt le_rfl
    rw [filter_val_lt_of_ge le_rfl] at hpref
    rw [hpref]
    split_ifs with hnq
    · have hmul : (c₁ - c₂) * n ≤ (c₁ - c₂) * ((σ - n * c₂) / (c₁ - c₂)) :=
        Nat.mul_le_mul_left (c₁ - c₂) hnq
      have hle : (c₁ - c₂) * ((σ - n * c₂) / (c₁ - c₂)) ≤ σ - n * c₂ := Nat.mul_div_le _ _
      have hsub : σ - n * c₂ ≤ (c₁ - c₂) * n := by
        zify [hc₁₂, hlow]
        linarith
      have h_all : σ = n * c₁ := by
        have h1 : (c₁ - c₂) * n = σ - n * c₂ := le_antisymm (hmul.trans hle) hsub
        zify [hc₁₂, hlow] at h1
        linarith
      omega
    · omega

/-- Under the standing simple-region bounds, `legSeq n σ c₁ c₂` belongs to
`simpleRegion n σ c₁ c₂`. -/
theorem legSeq_mem_simpleRegion {n σ c₁ c₂ : ℕ} (hc₂ : 1 ≤ c₂) (hc₁₂ : c₂ ≤ c₁) (hc₁ : c₁ < n)
    (hσ_even : Even σ) (hlow : n * c₂ ≤ σ) (hhigh : σ ≤ n * c₁) :
    legSeq n σ c₁ c₂ ∈ simpleRegion n σ c₁ c₂ := by
  rw [mem_simpleRegion_iff, isDegreeSeq_iff]
  have hsum := sum_legSeq hc₁₂ hlow hhigh
  refine ⟨⟨fun i ↦ ?_, hsum.symm ▸ hσ_even⟩, fun i ↦ legSeq_bounds n σ hc₁₂ i, hsum⟩
  have hb := legSeq_bounds n σ hc₁₂ i
  omega

end LegSeq

/-! ### Antitone majorization closure of Erdős–Gallai -/

section Majorization

private def robinHoodStep {n : ℕ} (x : Fin n → ℕ) (u v : Fin n) : Fin n → ℕ :=
  fun i ↦ if i = u then x u - 1 else if i = v then x v + 1 else x i

private theorem sum_map_robinHoodStep_of_notMem {n : ℕ} (x : Fin n → ℕ) {u v : Fin n}
    {S : Finset (Fin n)} (hu : u ∉ S) (hv : v ∉ S) (g : ℕ → ℕ) :
    ∑ i ∈ S, g (robinHoodStep x u v i) = ∑ i ∈ S, g (x i) := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiu : i ≠ u := fun h ↦ hu (h ▸ hi)
  have hiv : i ≠ v := fun h ↦ hv (h ▸ hi)
  simp [robinHoodStep, hiu, hiv]

private theorem sum_map_robinHoodStep_of_mem_left {n : ℕ} (x : Fin n → ℕ) {u v : Fin n}
    {S : Finset (Fin n)} (hu : u ∈ S) (hv : v ∉ S) (g : ℕ → ℕ) :
    ∑ i ∈ S, g (robinHoodStep x u v i) + g (x u) = ∑ i ∈ S, g (x i) + g (x u - 1) := by
  rw [← Finset.add_sum_erase S (fun i ↦ g (robinHoodStep x u v i)) hu,
    ← Finset.add_sum_erase S (fun i ↦ g (x i)) hu]
  have hrest : ∑ i ∈ S.erase u, g (robinHoodStep x u v i) = ∑ i ∈ S.erase u, g (x i) :=
    sum_map_robinHoodStep_of_notMem x (Finset.notMem_erase u S)
      (fun h ↦ hv (Finset.mem_of_mem_erase h)) g
  rw [hrest]
  simp only [robinHoodStep, ↓reduceIte]
  omega

private theorem sum_map_robinHoodStep_of_mem_right {n : ℕ} (x : Fin n → ℕ) {u v : Fin n}
    {S : Finset (Fin n)} (hu : u ∉ S) (hv : v ∈ S) (g : ℕ → ℕ) :
    ∑ i ∈ S, g (robinHoodStep x u v i) + g (x v) = ∑ i ∈ S, g (x i) + g (x v + 1) := by
  have huv : v ≠ u := fun h ↦ hu (h ▸ hv)
  rw [← Finset.add_sum_erase S (fun i ↦ g (robinHoodStep x u v i)) hv,
    ← Finset.add_sum_erase S (fun i ↦ g (x i)) hv]
  have hrest : ∑ i ∈ S.erase v, g (robinHoodStep x u v i) = ∑ i ∈ S.erase v, g (x i) :=
    sum_map_robinHoodStep_of_notMem x (fun h ↦ hu (Finset.mem_of_mem_erase h))
      (Finset.notMem_erase v S) g
  rw [hrest]
  simp only [robinHoodStep, huv, ↓reduceIte]
  omega

private theorem sum_map_robinHoodStep_of_mem_both {n : ℕ} (x : Fin n → ℕ) {u v : Fin n}
    (huv : u ≠ v) {S : Finset (Fin n)} (hu : u ∈ S) (hv : v ∈ S) (g : ℕ → ℕ) :
    ∑ i ∈ S, g (robinHoodStep x u v i) + g (x u) + g (x v) =
      ∑ i ∈ S, g (x i) + g (x u - 1) + g (x v + 1) := by
  have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  rw [← Finset.add_sum_erase S (fun i ↦ g (robinHoodStep x u v i)) hu,
    ← Finset.add_sum_erase S (fun i ↦ g (x i)) hu,
    ← Finset.add_sum_erase (S.erase u) (fun i ↦ g (robinHoodStep x u v i)) hv_er,
    ← Finset.add_sum_erase (S.erase u) (fun i ↦ g (x i)) hv_er]
  have hrest :
      ∑ i ∈ (S.erase u).erase v, g (robinHoodStep x u v i) =
        ∑ i ∈ (S.erase u).erase v, g (x i) :=
    sum_map_robinHoodStep_of_notMem x
      (fun h ↦ Finset.notMem_erase u S (Finset.mem_of_mem_erase h))
      (Finset.notMem_erase v (S.erase u)) g
  rw [hrest]
  simp only [robinHoodStep, huv.symm, ↓reduceIte]
  omega

private theorem sum_robinHoodStep {n : ℕ} (x : Fin n → ℕ) {u v : Fin n}
    (huv : u ≠ v) (hxu : 1 ≤ x u) :
    ∑ i, robinHoodStep x u v i = ∑ i, x i := by
  have h := sum_map_robinHoodStep_of_mem_both x huv (Finset.mem_univ u) (Finset.mem_univ v) id
  simp only [id_eq] at h
  omega

private theorem prefix_sum_robinHoodStep {n : ℕ} (x : Fin n → ℕ) {u v : Fin n}
    (huv : u < v) (hxu : 1 ≤ x u) (k : ℕ) :
    ∑ i : Fin n with i.1 < k, robinHoodStep x u v i =
      if u.1 < k ∧ k ≤ v.1 then (∑ i : Fin n with i.1 < k, x i) - 1
      else ∑ i : Fin n with i.1 < k, x i := by
  have huv_ne : u ≠ v := huv.ne
  have huv_val : u.1 < v.1 := huv
  set S := Finset.univ.filter fun i : Fin n ↦ i.1 < k
  by_cases huk : u.1 < k
  · by_cases hkv : k ≤ v.1
    · have hu : u ∈ S := by simp [S, huk]
      have hv : v ∉ S := by simp [S]; omega
      have h := sum_map_robinHoodStep_of_mem_left x hu hv id
      simp only [id_eq, huk, hkv, and_self, ↓reduceIte] at h ⊢
      omega
    · have hu : u ∈ S := by simp [S, huk]
      have hv : v ∈ S := by simp [S]; omega
      have h := sum_map_robinHoodStep_of_mem_both x huv_ne hu hv id
      simp only [id_eq, huk, hkv, and_false, ↓reduceIte] at h ⊢
      omega
  · have hu : u ∉ S := by simp [S, huk]
    have hv : v ∉ S := by simp [S]; omega
    have h := sum_map_robinHoodStep_of_notMem x hu hv id
    simp only [id_eq, huk, false_and, ↓reduceIte] at h ⊢
    exact h

private theorem isErdosGallai_robinHoodStep {n : ℕ} {x : Fin n → ℕ} {u v : Fin n}
    (hx_eg : IsErdosGallai x) (huv : u < v) (hxu : 1 ≤ x u)
    (hx'_anti : Antitone (robinHoodStep x u v)) :
    IsErdosGallai (robinHoodStep x u v) := by
  rw [isErdosGallai_iff] at hx_eg ⊢
  rcases hx_eg with ⟨_, hx_even, hx_lt, hx_ineq⟩
  have hgap : x v + 2 ≤ x u := by
    have hle := hx'_anti huv.le
    simp only [robinHoodStep, huv.ne.symm, ↓reduceIte] at hle
    omega
  refine ⟨hx'_anti, ?_, fun i ↦ ?_, fun k hk1 hk ↦ ?_⟩
  · rw [sum_robinHoodStep x huv.ne hxu]
    exact hx_even
  · have hxu_lt := hx_lt u
    have hxi_lt := hx_lt i
    simp only [robinHoodStep]
    split_ifs <;> omega
  · have hk_base := hx_ineq k hk1 hk
    have hpref := prefix_sum_robinHoodStep x huv hxu k
    set T := Finset.univ.filter fun i : Fin n ↦ k ≤ i.1
    by_cases hku : k ≤ u.1
    · have hu : u ∈ T := by simp [T, hku]
      have hv : v ∈ T := by simp [T]; omega
      have hsuff := sum_map_robinHoodStep_of_mem_both x huv.ne hu hv (fun m ↦ min k m)
      have hmin : min k (x u) + min k (x v) ≤ min k (x u - 1) + min k (x v + 1) := by omega
      have hnot : ¬ (u.1 < k ∧ k ≤ v.1) := by omega
      simp only [hnot, ↓reduceIte] at hpref
      omega
    · by_cases hkv : k ≤ v.1
      · have hu : u ∉ T := by simp [T]; omega
        have hv : v ∈ T := by simp [T, hkv]
        have hsuff := sum_map_robinHoodStep_of_mem_right x hu hv (fun m ↦ min k m)
        have hmin : min k (x v) ≤ min k (x v + 1) := by omega
        have hcond : u.1 < k ∧ k ≤ v.1 := ⟨by omega, hkv⟩
        simp only [hcond, and_self, ↓reduceIte] at hpref
        omega
      · have hu : u ∉ T := by simp [T]; omega
        have hv : v ∉ T := by simp [T]; omega
        have hsuff := sum_map_robinHoodStep_of_notMem x hu hv (fun m ↦ min k m)
        have hnot : ¬ (u.1 < k ∧ k ≤ v.1) := by omega
        simp only [hnot, ↓reduceIte] at hpref
        omega

private def majorizationPotential {n : ℕ} (d x : Fin n → ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    ((∑ i : Fin n with i.1 < k, x i) - (∑ i : Fin n with i.1 < k, d i))

private theorem exists_strict_majorization_indices {n : ℕ} {x d : Fin n → ℕ}
    (hd_anti : Antitone d) (hsum : ∑ i, d i = ∑ i, x i)
    (hmaj : ∀ k ≤ n, (∑ i : Fin n with i.1 < k, d i) ≤ (∑ i : Fin n with i.1 < k, x i))
    (hne : x ≠ d) :
    ∃ u₀ v₀ : Fin n, u₀ < v₀ ∧ x v₀ + 2 ≤ x u₀ ∧
      ∀ k, u₀.1 + 1 ≤ k → k ≤ v₀.1 →
        (∑ i : Fin n with i.1 < k, d i) < (∑ i : Fin n with i.1 < k, x i) := by
  have pref_succ : ∀ (y : Fin n → ℕ) (i : Fin n),
      (∑ j : Fin n with j.1 < i.1 + 1, y j) = y i + ∑ j : Fin n with j.1 < i.1, y j := by
    intro y i
    rw [filter_val_lt_succ i.2, Finset.sum_insert (by simp), Fin.eta]
  set S := (Finset.range (n + 1)).filter fun k ↦
    (∑ i : Fin n with i.1 < k, d i) < (∑ i : Fin n with i.1 < k, x i)
  have hS_nonempty : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hpref_eq : ∀ k ≤ n,
        (∑ i : Fin n with i.1 < k, x i) = (∑ i : Fin n with i.1 < k, d i) := by
      intro k hk
      have hk_not : k ∉ S := by rw [hS_empty]; simp
      simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hk_not
      exact le_antisymm (hk_not (by omega)) (hmaj k hk)
    apply hne
    ext i
    have h1 := hpref_eq i.1 i.2.le
    have h2 := hpref_eq (i.1 + 1) (by omega)
    rw [pref_succ x i, pref_succ d i, h1] at h2
    omega
  set k₀ := S.min' hS_nonempty
  have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS_nonempty
  simp only [S, Finset.mem_filter, Finset.mem_range] at hk₀_mem
  have hk₀_pos : 1 ≤ k₀ := by
    rcases k₀ with _ | k₀'
    · simp at hk₀_mem
    · omega
  have hk₀_lt_n : k₀ < n := by
    by_contra hge
    have hkn : k₀ = n := by omega
    have hmem2 := hk₀_mem.2
    rw [hkn, filter_val_lt_of_ge le_rfl] at hmem2
    omega
  let u₀ : Fin n := ⟨k₀ - 1, by omega⟩
  have hu₀_succ : u₀.1 + 1 = k₀ := by dsimp [u₀]; omega
  have hpref_u₀ : (∑ i : Fin n with i.1 < u₀.1, d i) = (∑ i : Fin n with i.1 < u₀.1, x i) := by
    have hnot : u₀.1 ∉ S := fun h ↦ by
      have hle := Finset.min'_le S u₀.1 h
      omega
    simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hnot
    exact le_antisymm (hmaj u₀.1 u₀.2.le) (hnot (by omega))
  have hdu₀_lt : d u₀ < x u₀ := by
    have h2 := hk₀_mem.2
    rw [← hu₀_succ, pref_succ d u₀, pref_succ x u₀, hpref_u₀] at h2
    omega
  set T := (Finset.Icc (u₀.1 + 1) n).filter fun k ↦
    (∑ i : Fin n with i.1 < k, d i) = (∑ i : Fin n with i.1 < k, x i)
  have hn_mem_T : n ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, le_rfl⟩, ?_⟩
    simp only [filter_val_lt_of_ge le_rfl, hsum]
  set k₁ := T.min' ⟨n, hn_mem_T⟩
  have hk₁_mem : k₁ ∈ T := Finset.min'_mem T ⟨n, hn_mem_T⟩
  simp only [T, Finset.mem_filter, Finset.mem_Icc] at hk₁_mem
  have hk₁_gt : u₀.1 + 2 ≤ k₁ := by
    by_contra hle
    have heq : k₁ = k₀ := by omega
    rw [heq] at hk₁_mem
    exact hk₀_mem.2.ne hk₁_mem.2
  have hstrict_on : ∀ k, u₀.1 + 1 ≤ k → k < k₁ →
      (∑ i : Fin n with i.1 < k, d i) < (∑ i : Fin n with i.1 < k, x i) := by
    intro k hk_lo hk_hi
    have hk_not : k ∉ T := fun h ↦ by
      have hmin := Finset.min'_le T k h
      omega
    simp only [T, Finset.mem_filter, Finset.mem_Icc, not_and] at hk_not
    exact lt_of_le_of_ne (hmaj k (by omega)) (hk_not ⟨hk_lo, by omega⟩)
  let v₀ : Fin n := ⟨k₁ - 1, by omega⟩
  have hv₀_succ : v₀.1 + 1 = k₁ := by dsimp [v₀]; omega
  have hu₀_lt_v₀ : u₀ < v₀ := by change u₀.1 < v₀.1; dsimp [v₀]; omega
  have hxv₀_lt : x v₀ < d v₀ := by
    have hlt := hstrict_on v₀.1 (by dsimp [v₀]; omega) (by dsimp [v₀]; omega)
    have heq := hk₁_mem.2
    rw [← hv₀_succ, pref_succ d v₀, pref_succ x v₀] at heq
    omega
  have hgap₀ : x v₀ + 2 ≤ x u₀ := by
    have hd_le : d v₀ ≤ d u₀ := hd_anti hu₀_lt_v₀.le
    omega
  refine ⟨u₀, v₀, hu₀_lt_v₀, hgap₀, fun k hk_lo hk_hi ↦ hstrict_on k hk_lo (by omega)⟩

private theorem exists_antitone_robinHoodStep {n : ℕ} {x d : Fin n → ℕ}
    (hx_anti : Antitone x) (hd_anti : Antitone d) (hsum : ∑ i, d i = ∑ i, x i)
    (hmaj : ∀ k ≤ n, (∑ i : Fin n with i.1 < k, d i) ≤ (∑ i : Fin n with i.1 < k, x i))
    (hne : x ≠ d) :
    ∃ u v : Fin n, u < v ∧ 1 ≤ x u ∧
      Antitone (robinHoodStep x u v) ∧
      (∀ k ≤ n, (∑ i : Fin n with i.1 < k, d i) ≤
        (∑ i : Fin n with i.1 < k, robinHoodStep x u v i)) ∧
      majorizationPotential d (robinHoodStep x u v) < majorizationPotential d x := by
  obtain ⟨u₀, v₀, _, hgap₀, hstrict_on⟩ :=
    exists_strict_majorization_indices hd_anti hsum hmaj hne
  set U := Finset.univ.filter fun i : Fin n ↦ x i = x u₀
  have hu₀_mem_U : u₀ ∈ U := by simp [U]
  let u := U.max' ⟨u₀, hu₀_mem_U⟩
  have hu_mem : u ∈ U := Finset.max'_mem U ⟨u₀, hu₀_mem_U⟩
  have hxu_eq : x u = x u₀ := by simpa [U] using hu_mem
  have hu₀_le_u : u₀ ≤ u := Finset.le_max' U u₀ hu₀_mem_U
  set V := Finset.univ.filter fun i : Fin n ↦ x i = x v₀
  have hv₀_mem_V : v₀ ∈ V := by simp [V]
  let v := V.min' ⟨v₀, hv₀_mem_V⟩
  have hv_mem : v ∈ V := Finset.min'_mem V ⟨v₀, hv₀_mem_V⟩
  have hxv_eq : x v = x v₀ := by simpa [V] using hv_mem
  have hv_le_v₀ : v ≤ v₀ := Finset.min'_le V v₀ hv₀_mem_V
  have huv : u < v := by
    by_contra hge
    have hx_le : x u ≤ x v := hx_anti (not_lt.mp hge)
    omega
  have hxu_pos : 1 ≤ x u := by omega
  have h_gt_u : ∀ i : Fin n, u < i → x i ≤ x u - 1 := by
    intro i hiu
    have hi_not : i ∉ U := fun h ↦ not_lt_of_ge (Finset.le_max' U i h) hiu
    have hne_i : x i ≠ x u₀ := by simpa [U] using hi_not
    have hle_i : x i ≤ x u := hx_anti hiu.le
    omega
  have h_lt_v : ∀ i : Fin n, i < v → x v + 1 ≤ x i := by
    intro i hiv
    have hi_not : i ∉ V := fun h ↦ not_lt_of_ge (Finset.min'_le V i h) hiv
    have hne_i : x i ≠ x v₀ := by simpa [V] using hi_not
    have hle_i : x v ≤ x i := hx_anti hiv.le
    omega
  have hx'_anti : Antitone (robinHoodStep x u v) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij_lt
    · exact le_rfl
    · simp only [robinHoodStep]
      by_cases hiu : i = u
      · subst hiu
        by_cases hjv : j = v
        · subst hjv
          simp only [↓reduceIte, huv.ne.symm]
          omega
        · simp only [↓reduceIte, hij_lt.ne.symm, hjv]
          exact h_gt_u j hij_lt
      · by_cases hju : j = u
        · subst hju
          have hiv : i ≠ v := by intro h; subst h; exact not_lt_of_ge hij_lt.le huv
          simp only [hiu, hiv, ↓reduceIte]
          have hle := hx_anti hij_lt.le
          omega
        · by_cases hiv : i = v
          · subst hiv
            simp only [huv.ne.symm, ↓reduceIte, hju, hij_lt.ne.symm]
            have hle := hx_anti hij_lt.le
            omega
          · by_cases hjv : j = v
            · subst hjv
              simp only [hiu, hiv, huv.ne.symm, ↓reduceIte]
              exact h_lt_v i hij_lt
            · simp only [hiu, hiv, hju, hjv, ↓reduceIte]
              exact hx_anti hij_lt.le
  have hu₀_val : u₀.1 ≤ u.1 := hu₀_le_u
  have hv₀_val : v.1 ≤ v₀.1 := hv_le_v₀
  have h_on_uv : ∀ k, u.1 < k → k ≤ v.1 →
      (∑ i : Fin n with i.1 < k, d i) < (∑ i : Fin n with i.1 < k, x i) :=
    fun k huk hkv ↦ hstrict_on k (by omega) (by omega)
  have hmaj' : ∀ k ≤ n, (∑ i : Fin n with i.1 < k, d i) ≤
      (∑ i : Fin n with i.1 < k, robinHoodStep x u v i) := by
    intro k hk
    rw [prefix_sum_robinHoodStep x huv hxu_pos k]
    split_ifs with hcond
    · have hlt := h_on_uv k hcond.1 hcond.2
      omega
    · exact hmaj k hk
  have hpot_lt : majorizationPotential d (robinHoodStep x u v) < majorizationPotential d x := by
    unfold majorizationPotential
    have huv_val : u.1 < v.1 := huv
    refine Finset.sum_lt_sum ?_ ⟨u.1 + 1, Finset.mem_range.mpr (by omega), ?_⟩
    · intro k _
      rw [prefix_sum_robinHoodStep x huv hxu_pos k]
      split_ifs <;> omega
    · rw [prefix_sum_robinHoodStep x huv hxu_pos (u.1 + 1)]
      have hcond : u.1 < u.1 + 1 ∧ u.1 + 1 ≤ v.1 := ⟨by omega, huv_val⟩
      simp only [hcond, and_self, ↓reduceIte]
      have hlt := h_on_uv (u.1 + 1) hcond.1 hcond.2
      omega
  exact ⟨u, v, huv, hxu_pos, hx'_anti, hmaj', hpot_lt⟩

/-- Downward closure of `SimpleGraph.IsErdosGallai` under antitone prefix-sum majorization:
if `L` and `d` are antitone with equal coordinate sums, every prefix sum of `d` is bounded above by
the corresponding prefix sum of `L`, and `L` satisfies `IsErdosGallai`, then so does `d`. -/
theorem isErdosGallai_of_majorized {n : ℕ} {L d : Fin n → ℕ}
    (hL_anti : Antitone L) (hd_anti : Antitone d)
    (hsum : ∑ i, d i = ∑ i, L i)
    (hmaj : ∀ k ≤ n, (∑ i : Fin n with i.1 < k, d i) ≤ (∑ i : Fin n with i.1 < k, L i))
    (hL_eg : IsErdosGallai L) :
    IsErdosGallai d := by
  suffices ∀ (P : ℕ) (x : Fin n → ℕ),
      majorizationPotential d x = P → Antitone x → ∑ i, d i = ∑ i, x i →
      (∀ k ≤ n, (∑ i : Fin n with i.1 < k, d i) ≤ (∑ i : Fin n with i.1 < k, x i)) →
      IsErdosGallai x → IsErdosGallai d from
    this (majorizationPotential d L) L rfl hL_anti hsum hmaj hL_eg
  intro P
  refine Nat.strong_induction_on P fun P ih x hP hx_anti hx_sum hx_maj hx_eg ↦ ?_
  by_cases hxd : x = d
  · exact hxd ▸ hx_eg
  · obtain ⟨u, v, huv, hxu, hx'_anti, hx'_maj, hpot⟩ :=
      exists_antitone_robinHoodStep hx_anti hd_anti hx_sum hx_maj hxd
    rw [hP] at hpot
    exact ih (majorizationPotential d (robinHoodStep x u v)) hpot (robinHoodStep x u v) rfl
      hx'_anti (hx_sum.trans (sum_robinHoodStep x huv.ne hxu).symm) hx'_maj
      (isErdosGallai_robinHoodStep hx_eg huv hxu hx'_anti)

/-- Every sequence `x : Fin n → ℕ` with coordinates in `[c₂, c₁]` and sum `σ` has all prefix sums
bounded above by those of `legSeq n σ c₁ c₂`. -/
theorem prefix_sum_le_legSeq {n σ c₁ c₂ : ℕ} {x : Fin n → ℕ}
    (hb : ∀ i, c₂ ≤ x i ∧ x i ≤ c₁) (hsum : ∑ i, x i = σ) :
    ∀ k ≤ n, (∑ i : Fin n with i.1 < k, x i) ≤ (∑ i : Fin n with i.1 < k, legSeq n σ c₁ c₂ i) := by
  intro k hk
  have hlow : n * c₂ ≤ σ := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hb i).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    omega
  by_cases h_eq : c₁ ≤ c₂
  · have hconst : ∀ i, x i = c₂ := fun i ↦ by have := hb i; omega
    simp [legSeq_apply, h_eq, hconst]
  · have hc_lt : c₂ < c₁ := by omega
    rw [prefix_sum_legSeq_of_lt hc_lt hk]
    split_ifs with hkq
    · calc
        (∑ i : Fin n with i.1 < k, x i) ≤ ∑ i : Fin n with i.1 < k, c₁ :=
          Finset.sum_le_sum fun i _ ↦ (hb i).2
        _ = k * c₁ := by simp [card_filter_val_lt hk]
    · have hsuff : (n - k) * c₂ ≤ ∑ i : Fin n with k ≤ i.1, x i := by
        calc
          (n - k) * c₂ = ∑ i : Fin n with k ≤ i.1, c₂ := by simp [card_filter_val_ge hk]
          _ ≤ ∑ i : Fin n with k ≤ i.1, x i := Finset.sum_le_sum fun i _ ↦ (hb i).1
      have htot := sum_val_lt_add_sum_val_ge x k
      have hsub_add : (σ - n * c₂) + n * c₂ = σ := Nat.sub_add_cancel hlow
      have hmul_split : (n - k) * c₂ + k * c₂ = n * c₂ := by
        rw [← add_mul, Nat.sub_add_cancel hk]
      omega

/-- For any `d ∈ simpleRegion n σ c₁ c₂`, its nonincreasing rearrangement `d ∘ Tuple.sortDesc d` is
majorized in all prefix sums by `legSeq n σ c₁ c₂`. -/
theorem prefix_sum_sortDesc_le_legSeq {n σ c₁ c₂ : ℕ} {d : Fin n → ℕ}
    (hd : d ∈ simpleRegion n σ c₁ c₂) :
    ∀ k ≤ n, (∑ i : Fin n with i.1 < k, d (Tuple.sortDesc d i)) ≤
      (∑ i : Fin n with i.1 < k, legSeq n σ c₁ c₂ i) := by
  rw [mem_simpleRegion_iff] at hd
  refine prefix_sum_le_legSeq (fun i ↦ hd.2.1 (Tuple.sortDesc d i)) ?_
  rw [Equiv.Perm.sum_comp (Tuple.sortDesc d) Finset.univ d (by simp)]
  exact hd.2.2

/-- A nonempty simple degree sequence region `simpleRegion n σ c₁ c₂` is fully graphic if and only
if its associated extremal sequence `legSeq n σ c₁ c₂` is graphical. -/
theorem isFullyGraphic_simpleRegion_iff_isGraphical_legSeq {n σ c₁ c₂ : ℕ}
    (hc₂ : 1 ≤ c₂) (hc₁₂ : c₂ ≤ c₁) (hc₁ : c₁ < n) (hσ_even : Even σ)
    (hlow : n * c₂ ≤ σ) (hhigh : σ ≤ n * c₁) :
    IsFullyGraphic (simpleRegion n σ c₁ c₂) ↔ IsGraphical (legSeq n σ c₁ c₂) := by
  rw [isFullyGraphic_iff]
  constructor
  · intro hfg
    exact hfg (legSeq n σ c₁ c₂) (legSeq_mem_simpleRegion hc₂ hc₁₂ hc₁ hσ_even hlow hhigh)
  · intro hleg d hd
    have hd'_anti : Antitone (d ∘ Tuple.sortDesc d) := Tuple.antitone_sortDesc d
    rw [← isGraphical_comp_equiv (Tuple.sortDesc d) d, ← isErdosGallai_iff_isGraphical hd'_anti]
    have hL_eg : IsErdosGallai (legSeq n σ c₁ c₂) :=
      hleg.isErdosGallai (antitone_legSeq n σ c₁ c₂)
    have hd_mem := hd
    rw [mem_simpleRegion_iff] at hd_mem
    have hd'_sum : ∑ i, (d ∘ Tuple.sortDesc d) i = ∑ i, legSeq n σ c₁ c₂ i := by
      change ∑ i, d (Tuple.sortDesc d i) = _
      rw [Equiv.Perm.sum_comp (Tuple.sortDesc d) Finset.univ d (by simp), hd_mem.2.2,
        sum_legSeq hc₁₂ hlow hhigh]
    exact isErdosGallai_of_majorized (antitone_legSeq n σ c₁ c₂) hd'_anti hd'_sum
      (prefix_sum_sortDesc_le_legSeq hd) hL_eg

end Majorization

/-! ### Concrete nontrivial positive witness -/

section Witness

/-- Concrete nontrivial witness on `Fin 4` (`n = 4, σ = 6, c₁ = 2, c₂ = 1`):
`legSeq 4 6 2 1 = ![2, 2, 1, 1]` is graphical and `simpleRegion 4 6 2 1` is nonempty and fully
graphic. -/
theorem isGraphical_legSeq_fin4_witness :
    Nontrivial (Fin 4) ∧
    legSeq 4 6 2 1 = ![2, 2, 1, 1] ∧
    legSeq 4 6 2 1 ∈ simpleRegion 4 6 2 1 ∧
    IsGraphical (legSeq 4 6 2 1) ∧
    IsFullyGraphic (simpleRegion 4 6 2 1) := by
  have hleg : legSeq 4 6 2 1 = ![2, 2, 1, 1] := by
    ext i
    fin_cases i <;> rfl
  have hmem : legSeq 4 6 2 1 ∈ simpleRegion 4 6 2 1 :=
    legSeq_mem_simpleRegion (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have heg : IsErdosGallai (legSeq 4 6 2 1) := by
    rw [isErdosGallai_iff]
    refine ⟨antitone_legSeq 4 6 2 1, ?_, fun i ↦ ?_, fun k hk1 hk4 ↦ ?_⟩
    · rw [hleg]; decide
    · rw [hleg]; fin_cases i <;> decide
    · rw [hleg]; interval_cases k <;> decide
  have hgr : IsGraphical (legSeq 4 6 2 1) :=
    (isErdosGallai_iff_isGraphical (antitone_legSeq 4 6 2 1)).mp heg
  have hfg : IsFullyGraphic (simpleRegion 4 6 2 1) :=
    (isFullyGraphic_simpleRegion_iff_isGraphical_legSeq
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr hgr
  exact ⟨inferInstance, hleg, hmem, hgr, hfg⟩

end Witness

end Papers.arxiv_2511_13564
