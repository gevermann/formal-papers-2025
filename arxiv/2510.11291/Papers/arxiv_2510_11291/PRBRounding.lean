module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Bilal, Xiaolong Xu,
   "Network-Optimised Spiking Neural Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and
   Delay-Tail Control", arXiv:2510.11291 (v2), https://arxiv.org/abs/2510.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11291.SystemAndKernel

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Four-Step Integer PRB Rounding and Residual Water-Filling

Formalization of the four-step integer Physical Resource Block (PRB) rounding algorithm from
Sections III-C and IV-E of Muhammad Bilal and Xiaolong Xu, *"Network-Optimised Spiking Neural
Network (NOS) Scheduling for 6G O-RAN: Spectral Margin and Delay-Tail Control"*
(`arXiv:2510.11291v2`), under standard Lean axioms:

1. Compute continuous proportional-fairness PRB fractions (`continuousCliqueAlloc`).
2. Map continuous shares to baseline whole PRBs via flooring (`floorPRBCount`).
3. Drop bearers failing the MCS transport-block minimum (`survivingClique`) and renormalize
   continuous shares over survivors (`survivorCliqueAlloc`) to preserve budget $\gamma$.
4. Greedily water-fill remaining integer PRBs up to $\lfloor \gamma P \rfloor$ by selecting an
   eligible surviving bearer maximizing the fractional residual $x_i P - p_i$ (`waterFillStep`,
   `waterFillAlloc`, `integerPRBCount`, `integerPRBFraction`).
-/

namespace Papers.arxiv_2510_11291

noncomputable section

public section

/-! ### Steps 1–3: MCS Drop and Survivor Renormalization -/

/-- Surviving sub-clique retaining only bearers in `C` meeting MCS eligibility. -/
@[expose] def survivingClique {N : ℕ} (C : Finset (Fin N)) (mcsEligible : Fin N → Bool) :
    Finset (Fin N) := C.filter (fun i ↦ mcsEligible i = true)

lemma survivingClique_def {N : ℕ} (C : Finset (Fin N)) (mcsEligible : Fin N → Bool) :
    survivingClique C mcsEligible = C.filter (fun i ↦ mcsEligible i = true) := rfl

@[simp, grind =] lemma mem_survivingClique {N : ℕ} (C : Finset (Fin N))
    (mcsEligible : Fin N → Bool) (i : Fin N) :
    i ∈ survivingClique C mcsEligible ↔ i ∈ C ∧ mcsEligible i = true := Finset.mem_filter

lemma survivingClique_subset {N : ℕ} (C : Finset (Fin N)) (mcsEligible : Fin N → Bool) :
    survivingClique C mcsEligible ⊆ C := Finset.filter_subset _ _

/-- MCS minimum transport-block eligibility predicate after initial PRB flooring: bearer `i`
survives iff $\lfloor x_i^{\mathrm{cont}} P \rfloor$ achieves at least `minTB i` under `tbSize`. -/
@[expose] def tbMinEligible {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ ε : ℝ) (w : Fin N → ℝ)
    (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) (i : Fin N) : Bool :=
  decide (minTB i ≤ tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i))

lemma tbMinEligible_def {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ ε : ℝ) (w : Fin N → ℝ)
    (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) (i : Fin N) :
    tbMinEligible C P γ ε w tbSize minTB i =
      decide (minTB i ≤ tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i)) := rfl

@[simp, grind =] lemma tbMinEligible_eq_true {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ ε : ℝ)
    (w : Fin N → ℝ) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) (i : Fin N) :
    tbMinEligible C P γ ε w tbSize minTB i = true ↔
      minTB i ≤ tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i) := by
  rw [tbMinEligible_def, decide_eq_true_eq]

@[simp, grind =] lemma tbMinEligible_eq_false {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ ε : ℝ)
    (w : Fin N → ℝ) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) (i : Fin N) :
    tbMinEligible C P γ ε w tbSize minTB i = false ↔
      tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i) < minTB i := by
  rw [tbMinEligible_def, decide_eq_false_iff_not, not_le]

lemma mem_survivingClique_tbMinEligible {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ ε : ℝ)
    (w : Fin N → ℝ) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) (i : Fin N) :
    i ∈ survivingClique C (tbMinEligible C P γ ε w tbSize minTB) ↔
      i ∈ C ∧ minTB i ≤ tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i) := by
  rw [mem_survivingClique, tbMinEligible_eq_true]

/-- Survivor-renormalized continuous PRB allocation over `survivingClique C mcsEligible`,
assigning `0` outside `C` or on MCS-ineligible bearers. -/
@[expose] def survivorCliqueAlloc {N : ℕ} (C : Finset (Fin N)) (γ ε : ℝ)
    (mcsEligible : Fin N → Bool) (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  continuousCliqueAlloc (survivingClique C mcsEligible) γ ε w i

lemma survivorCliqueAlloc_def {N : ℕ} (C : Finset (Fin N)) (γ ε : ℝ) (mcsEligible : Fin N → Bool)
    (w : Fin N → ℝ) (i : Fin N) : survivorCliqueAlloc C γ ε mcsEligible w i =
      continuousCliqueAlloc (survivingClique C mcsEligible) γ ε w i := rfl

@[simp] theorem survivorCliqueAlloc_eq_zero_of_not_mem {N : ℕ} {C : Finset (Fin N)} (γ ε : ℝ)
    (mcsEligible : Fin N → Bool) (w : Fin N → ℝ) {i : Fin N} (hi : i ∉ C) :
    survivorCliqueAlloc C γ ε mcsEligible w i = 0 :=
  continuousCliqueAlloc_eq_zero_of_not_mem γ ε w
    (fun h ↦ hi (survivingClique_subset C mcsEligible h))

@[simp] theorem survivorCliqueAlloc_eq_zero_of_not_eligible {N : ℕ} (C : Finset (Fin N))
    (γ ε : ℝ) {mcsEligible : Fin N → Bool} (w : Fin N → ℝ) {i : Fin N}
    (hi : mcsEligible i = false) : survivorCliqueAlloc C γ ε mcsEligible w i = 0 :=
  continuousCliqueAlloc_eq_zero_of_not_mem γ ε w
    (fun h ↦ by rw [mem_survivingClique, hi] at h; simp at h)

lemma survivorCliqueAlloc_nonneg {N : ℕ} {C : Finset (Fin N)} {γ ε : ℝ} (hγ : 0 ≤ γ)
    (hε : 0 < ε) (mcsEligible : Fin N → Bool) {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j)
    (i : Fin N) : 0 ≤ survivorCliqueAlloc C γ ε mcsEligible w i :=
  continuousCliqueAlloc_nonneg hγ hε (fun j hj ↦ hw j (survivingClique_subset C mcsEligible hj)) i

lemma survivorCliqueAlloc_le_one {N : ℕ} (C : Finset (Fin N)) (γ ε : ℝ)
    (mcsEligible : Fin N → Bool) (w : Fin N → ℝ) (i : Fin N) :
    survivorCliqueAlloc C γ ε mcsEligible w i ≤ 1 :=
  continuousCliqueAlloc_le_one (survivingClique C mcsEligible) γ ε w i

/-- Total survivor-renormalized continuous PRB allocation over `C` is strictly below `γ`
for $\gamma > 0$ and $\varepsilon > 0$. -/
theorem sum_survivorCliqueAlloc_lt_budget {N : ℕ} (C : Finset (Fin N)) {γ ε : ℝ} (hγ : 0 < γ)
    (hε : 0 < ε) (mcsEligible : Fin N → Bool) {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j) :
    ∑ i ∈ C, survivorCliqueAlloc C γ ε mcsEligible w i < γ := by
  have hsum : ∑ i ∈ C, survivorCliqueAlloc C γ ε mcsEligible w i =
      ∑ i ∈ C, continuousCliqueAlloc (survivingClique C mcsEligible) γ ε w i := rfl
  rw [hsum, ← Finset.sum_subset (survivingClique_subset C mcsEligible)
    (fun _ _ hi ↦ continuousCliqueAlloc_eq_zero_of_not_mem γ ε w hi)]
  exact sum_continuousCliqueAlloc_lt_budget (survivingClique C mcsEligible) hγ hε
    (fun j hj ↦ hw j (survivingClique_subset C mcsEligible hj))

/-- Total survivor-renormalized continuous PRB allocation over `C` respects $\gamma$. -/
theorem sum_survivorCliqueAlloc_le_budget {N : ℕ} (C : Finset (Fin N)) {γ ε : ℝ} (hγ : 0 ≤ γ)
    (hε : 0 < ε) (mcsEligible : Fin N → Bool) {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j) :
    ∑ i ∈ C, survivorCliqueAlloc C γ ε mcsEligible w i ≤ γ := by
  have hsum : ∑ i ∈ C, survivorCliqueAlloc C γ ε mcsEligible w i =
      ∑ i ∈ C, continuousCliqueAlloc (survivingClique C mcsEligible) γ ε w i := rfl
  rw [hsum, ← Finset.sum_subset (survivingClique_subset C mcsEligible)
    (fun _ _ hi ↦ continuousCliqueAlloc_eq_zero_of_not_mem γ ε w hi)]
  exact sum_continuousCliqueAlloc_le_budget (survivingClique C mcsEligible) hγ hε
    (fun j hj ↦ hw j (survivingClique_subset C mcsEligible hj))

/-- Survivor renormalization preserves interference clique feasibility on `C`. -/
theorem isCliqueFeasible_survivorCliqueAlloc {N : ℕ} (C : Finset (Fin N)) {γ ε : ℝ}
    (hγ : 0 ≤ γ) (hε : 0 < ε) (mcsEligible : Fin N → Bool) {w : Fin N → ℝ}
    (hw : ∀ j ∈ C, 0 ≤ w j) : IsCliqueFeasible C γ (survivorCliqueAlloc C γ ε mcsEligible w) :=
  ⟨fun i ↦ ⟨survivorCliqueAlloc_nonneg hγ hε mcsEligible hw i,
      survivorCliqueAlloc_le_one C γ ε mcsEligible w i⟩,
    sum_survivorCliqueAlloc_le_budget C hγ hε mcsEligible hw⟩

/-- Dropping MCS-ineligible bearers weakly increases the continuous PRB share of every surviving
bearer $i \in \mathcal{C}_{\mathrm{surv}}$. -/
theorem continuousCliqueAlloc_le_survivorCliqueAlloc {N : ℕ} {C : Finset (Fin N)} {γ ε : ℝ}
    (hγ : 0 ≤ γ) (hε : 0 < ε) {mcsEligible : Fin N → Bool} {w : Fin N → ℝ}
    (hw : ∀ j ∈ C, 0 ≤ w j) {i : Fin N} (hi : i ∈ survivingClique C mcsEligible) :
    continuousCliqueAlloc C γ ε w i ≤ survivorCliqueAlloc C γ ε mcsEligible w i := by
  have hiC : i ∈ C := survivingClique_subset C mcsEligible hi
  rw [survivorCliqueAlloc_def, continuousCliqueAlloc_def, continuousCliqueAlloc_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hiC h), ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
  refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ hγ)
  have hsum_surv : 0 ≤ ∑ j ∈ survivingClique C mcsEligible, w j :=
    Finset.sum_nonneg (fun j hj ↦ hw j (survivingClique_subset C mcsEligible hj))
  have hsum_le : ∑ j ∈ survivingClique C mcsEligible, w j ≤ ∑ j ∈ C, w j :=
    Finset.sum_le_sum_of_subset_of_nonneg (survivingClique_subset C mcsEligible)
      (fun j hj _ ↦ hw j hj)
  exact div_le_div_of_nonneg_left (hw i hiC) (by linarith) (by linarith)

/-- Step (iii) drop property under `tbMinEligible`: any bearer whose baseline floored PRB count
yields a transport block strictly below `minTB i` is dropped from the surviving clique and
assigned `0` in the survivor-renormalized continuous allocation. -/
theorem survivorCliqueAlloc_tbMinEligible_eq_zero_of_lt {N : ℕ} (C : Finset (Fin N))
    (P : ℕ) (γ ε : ℝ) (w : Fin N → ℝ) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ)
    {i : Fin N}
    (hlt : tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i) < minTB i) :
    survivorCliqueAlloc C γ ε (tbMinEligible C P γ ε w tbSize minTB) w i = 0 :=
  survivorCliqueAlloc_eq_zero_of_not_eligible C γ ε w
    ((tbMinEligible_eq_false C P γ ε w tbSize minTB i).mpr hlt)

/-- Step (iii) survivor monotonicity under `tbMinEligible`: every bearer $i \in \mathcal{C}$
meeting the minimum transport-block requirement weakly increases its continuous PRB share upon
renormalization over survivors. -/
theorem continuousCliqueAlloc_le_survivorCliqueAlloc_tbMinEligible {N : ℕ}
    {C : Finset (Fin N)} {P : ℕ} {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε)
    {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j)
    (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) {i : Fin N} (hi : i ∈ C)
    (hmin : minTB i ≤ tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i)) :
    continuousCliqueAlloc C γ ε w i ≤
      survivorCliqueAlloc C γ ε (tbMinEligible C P γ ε w tbSize minTB) w i :=
  continuousCliqueAlloc_le_survivorCliqueAlloc hγ hε hw
    ((mem_survivingClique_tbMinEligible C P γ ε w tbSize minTB i).mpr ⟨hi, hmin⟩)

/-- Step (iii) survivor renormalization with `tbMinEligible` preserves clique feasibility on `C`.
-/
theorem isCliqueFeasible_survivorCliqueAlloc_tbMinEligible {N : ℕ} (C : Finset (Fin N))
    (P : ℕ) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) {w : Fin N → ℝ}
    (hw : ∀ j ∈ C, 0 ≤ w j) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) :
    IsCliqueFeasible C γ
      (survivorCliqueAlloc C γ ε (tbMinEligible C P γ ε w tbSize minTB) w) :=
  isCliqueFeasible_survivorCliqueAlloc C hγ hε (tbMinEligible C P γ ε w tbSize minTB) hw

/-! ### Step 4: Residual Demand and Greedy Water-Filling -/

/-- Fractional PRB residual $x_i P - p_i$ at continuous share `x`, total PRBs `P`, and grant `p`. -/
@[expose] def residualPRB {N : ℕ} (P : ℕ) (x : Fin N → ℝ) (p : Fin N → ℕ) (i : Fin N) : ℝ :=
  x i * (P : ℝ) - (p i : ℝ)

lemma residualPRB_def {N : ℕ} (P : ℕ) (x : Fin N → ℝ) (p : Fin N → ℕ) (i : Fin N) :
    residualPRB P x p i = x i * (P : ℝ) - (p i : ℝ) := rfl

@[simp, grind =] lemma residualPRB_apply {N : ℕ} (P : ℕ) (x : Fin N → ℝ) (p : Fin N → ℕ)
    (i : Fin N) : residualPRB P x p i = x i * (P : ℝ) - (p i : ℝ) := rfl

lemma residualPRB_nonneg_of_le_floor {N : ℕ} (P : ℕ) {x : Fin N → ℝ} {p : Fin N → ℕ}
    {i : Fin N} (hx : 0 ≤ x i) (hp : p i ≤ floorPRBCount P x i) : 0 ≤ residualPRB P x p i := by
  rw [residualPRB_apply, sub_nonneg]
  exact (Nat.cast_le.mpr hp).trans (Nat.floor_le (mul_nonneg hx (Nat.cast_nonneg P)))

lemma residualPRB_lt_one_of_floor_le {N : ℕ} (P : ℕ) {x : Fin N → ℝ} {p : Fin N → ℕ}
    {i : Fin N} (hp : floorPRBCount P x i ≤ p i) : residualPRB P x p i < 1 := by
  rw [residualPRB_apply, sub_lt_iff_lt_add']
  have hlt : x i * (P : ℝ) < (floorPRBCount P x i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcast : (floorPRBCount P x i : ℝ) ≤ (p i : ℝ) := Nat.cast_le.mpr hp
  linarith

/-- Candidate subset of `C` eligible for `+1` PRB at `p` under increment predicate `canAdd`. -/
@[expose] def waterFillCandidates {N : ℕ} (C : Finset (Fin N)) (canAdd : Fin N → ℕ → Bool)
    (p : Fin N → ℕ) : Finset (Fin N) := C.filter (fun i ↦ canAdd i (p i + 1) = true)

lemma waterFillCandidates_def {N : ℕ} (C : Finset (Fin N)) (canAdd : Fin N → ℕ → Bool)
    (p : Fin N → ℕ) :
    waterFillCandidates C canAdd p = C.filter (fun i ↦ canAdd i (p i + 1) = true) := rfl

@[simp, grind =] lemma mem_waterFillCandidates {N : ℕ} (C : Finset (Fin N))
    (canAdd : Fin N → ℕ → Bool) (p : Fin N → ℕ) (i : Fin N) :
    i ∈ waterFillCandidates C canAdd p ↔ i ∈ C ∧ canAdd i (p i + 1) = true := Finset.mem_filter

lemma waterFillCandidates_subset {N : ℕ} (C : Finset (Fin N)) (canAdd : Fin N → ℕ → Bool)
    (p : Fin N → ℕ) : waterFillCandidates C canAdd p ⊆ C := Finset.filter_subset _ _

private def waterFillArgmax {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ) (P : ℕ)
    (canAdd : Fin N → ℕ → Bool) (p : Fin N → ℕ)
    (hne : (waterFillCandidates C canAdd p).Nonempty) : Fin N :=
  Classical.choose
    (Finset.exists_max_image (waterFillCandidates C canAdd p) (residualPRB P x p) hne)

/-- One greedy residual water-filling step on clique `C` with integer budget `B`: if
$\sum_{i \in C} p_i < B$ and `waterFillCandidates C canAdd p` is nonempty, increment an argmax
bearer maximizing `residualPRB P x p` by `+1`; otherwise leave `p` unchanged. -/
def waterFillStep {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ) (P B : ℕ)
    (canAdd : Fin N → ℕ → Bool) (p : Fin N → ℕ) : Fin N → ℕ :=
  if h : ∑ i ∈ C, p i < B ∧ (waterFillCandidates C canAdd p).Nonempty then
    Function.update p (waterFillArgmax C x P canAdd p h.2)
      (p (waterFillArgmax C x P canAdd p h.2) + 1)
  else p

/-- When `waterFillStep` is active ($\sum_{i \in C} p_i < B$ and candidates nonempty), the selected
bearer $i^\star$ lies in `waterFillCandidates C canAdd p`, attains the maximum residual
$x_j P - p_j$ over candidates, and `waterFillStep` updates $p_{i^\star} \mapsto p_{i^\star} + 1$. -/
theorem waterFillStep_spec_argmax {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ) (P B : ℕ)
    (canAdd : Fin N → ℕ → Bool) (p : Fin N → ℕ) (hsum : ∑ i ∈ C, p i < B)
    (hne : (waterFillCandidates C canAdd p).Nonempty) :
    ∃ iStar ∈ waterFillCandidates C canAdd p,
      (∀ j ∈ waterFillCandidates C canAdd p, residualPRB P x p j ≤ residualPRB P x p iStar) ∧
      waterFillStep C x P B canAdd p = Function.update p iStar (p iStar + 1) := by
  have hspec := Classical.choose_spec
    (Finset.exists_max_image (waterFillCandidates C canAdd p) (residualPRB P x p) hne)
  refine ⟨waterFillArgmax C x P canAdd p hne, hspec.1, hspec.2, ?_⟩
  unfold waterFillStep; split_ifs with h
  · rfl
  · exact absurd ⟨hsum, hne⟩ h

theorem waterFillStep_eq_self_of_not_active {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ)
    (P B : ℕ) (canAdd : Fin N → ℕ → Bool) (p : Fin N → ℕ)
    (hnot : ¬ (∑ i ∈ C, p i < B ∧ (waterFillCandidates C canAdd p).Nonempty)) :
    waterFillStep C x P B canAdd p = p := by
  unfold waterFillStep; rw [dite_eq_right_iff]; exact fun h ↦ absurd h hnot

/-- When a unique candidate $i_0 \in \mathrm{waterFillCandidates}$ strictly maximizes
`residualPRB P x p` and $\sum_{i \in C} p_i < B$, `waterFillStep` increments $i_0$. -/
theorem waterFillStep_eq_of_unique_max {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ) (P B : ℕ)
    (canAdd : Fin N → ℕ → Bool) (p : Fin N → ℕ) {i₀ : Fin N} (hsum : ∑ i ∈ C, p i < B)
    (hi₀ : i₀ ∈ waterFillCandidates C canAdd p)
    (huniq : ∀ j ∈ waterFillCandidates C canAdd p,
      j ≠ i₀ → residualPRB P x p j < residualPRB P x p i₀) :
    waterFillStep C x P B canAdd p = Function.update p i₀ (p i₀ + 1) := by
  obtain ⟨iStar, hiStar, hmax, hstep⟩ := waterFillStep_spec_argmax C x P B canAdd p hsum ⟨i₀, hi₀⟩
  have heq : iStar = i₀ := by
    by_contra hne; exact absurd (hmax i₀ hi₀) (not_le_of_gt (huniq iStar hiStar hne))
  simpa [heq] using hstep

lemma self_le_waterFillStep {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ) (P B : ℕ)
    (canAdd : Fin N → ℕ → Bool) (p : Fin N → ℕ) (i : Fin N) :
    p i ≤ waterFillStep C x P B canAdd p i := by
  by_cases hact : ∑ j ∈ C, p j < B ∧ (waterFillCandidates C canAdd p).Nonempty
  · obtain ⟨iStar, -, -, hstep⟩ := waterFillStep_spec_argmax C x P B canAdd p hact.1 hact.2
    rw [hstep]; by_cases hi : i = iStar <;> simp [hi]
  · rw [waterFillStep_eq_self_of_not_active C x P B canAdd p hact]

lemma waterFillStep_eq_self_of_not_mem {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ) (P B : ℕ)
    (canAdd : Fin N → ℕ → Bool) (p : Fin N → ℕ) {i : Fin N} (hi : i ∉ C) :
    waterFillStep C x P B canAdd p i = p i := by
  by_cases hact : ∑ j ∈ C, p j < B ∧ (waterFillCandidates C canAdd p).Nonempty
  · obtain ⟨iStar, hiStar, -, hstep⟩ := waterFillStep_spec_argmax C x P B canAdd p hact.1 hact.2
    have hne : i ≠ iStar := fun heq ↦ hi (heq ▸ waterFillCandidates_subset C canAdd p hiStar)
    rw [hstep, Function.update_of_ne hne]
  · rw [waterFillStep_eq_self_of_not_active C x P B canAdd p hact]

lemma sum_waterFillStep_eq_add_one {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ) (P B : ℕ)
    (canAdd : Fin N → ℕ → Bool) (p : Fin N → ℕ) (hsum : ∑ i ∈ C, p i < B)
    (hne : (waterFillCandidates C canAdd p).Nonempty) :
    ∑ i ∈ C, waterFillStep C x P B canAdd p i = (∑ i ∈ C, p i) + 1 := by
  obtain ⟨iStar, hiStar, -, hstep⟩ := waterFillStep_spec_argmax C x P B canAdd p hsum hne
  have hiC : iStar ∈ C := waterFillCandidates_subset C canAdd p hiStar
  have herase := Finset.add_sum_erase C p hiC
  rw [hstep, Finset.sum_update_of_mem hiC, Finset.sdiff_singleton_eq_erase]; omega

/-- One greedy water-fill step preserves $\sum_{i \in C} p_i \le B$ and zero support outside `C`.
-/
theorem sum_waterFillStep_le {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ) (P B : ℕ)
    (canAdd : Fin N → ℕ → Bool) (p : Fin N → ℕ) (hsum : ∑ i ∈ C, p i ≤ B)
    (hsupp : ∀ i ∉ C, p i = 0) :
    ∑ i ∈ C, waterFillStep C x P B canAdd p i ≤ B ∧
      ∀ i ∉ C, waterFillStep C x P B canAdd p i = 0 := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · by_cases hact : ∑ i ∈ C, p i < B ∧ (waterFillCandidates C canAdd p).Nonempty
    · rw [sum_waterFillStep_eq_add_one C x P B canAdd p hact.1 hact.2]; exact hact.1
    · rw [waterFillStep_eq_self_of_not_active C x P B canAdd p hact]; exact hsum
  · rw [waterFillStep_eq_self_of_not_mem C x P B canAdd p hi, hsupp i hi]

/-- Multi-round greedy residual water-filling allocator iterating `waterFillStep` for `B` rounds
from baseline integer PRB grant `p₀`. -/
def waterFillAlloc {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ) (P B : ℕ)
    (canAdd : Fin N → ℕ → Bool) (p₀ : Fin N → ℕ) : Fin N → ℕ :=
  (waterFillStep C x P B canAdd)^[B] p₀

private lemma waterFillStep_iterate_inv {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ) (P B : ℕ)
    (canAdd : Fin N → ℕ → Bool) (p₀ : Fin N → ℕ) (k : ℕ) :
    (∀ i, p₀ i ≤ (waterFillStep C x P B canAdd)^[k] p₀ i) ∧
      (∑ i ∈ C, p₀ i ≤ B → ∑ i ∈ C, (waterFillStep C x P B canAdd)^[k] p₀ i ≤ B) ∧
      ((∀ i ∉ C, p₀ i = 0) → ∀ i ∉ C, (waterFillStep C x P B canAdd)^[k] p₀ i = 0) := by
  induction k with
  | zero => exact ⟨fun _ ↦ le_rfl, id, id⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨fun i ↦ (ih.1 i).trans (self_le_waterFillStep C x P B canAdd _ i), fun hsum ↦ ?_,
      fun hsupp i hi ↦ ?_⟩
    · by_cases hact : ∑ i ∈ C, (waterFillStep C x P B canAdd)^[k] p₀ i < B ∧
          (waterFillCandidates C canAdd ((waterFillStep C x P B canAdd)^[k] p₀)).Nonempty
      · rw [sum_waterFillStep_eq_add_one C x P B canAdd _ hact.1 hact.2]; exact hact.1
      · rw [waterFillStep_eq_self_of_not_active C x P B canAdd _ hact]; exact ih.2.1 hsum
    · rw [waterFillStep_eq_self_of_not_mem C x P B canAdd _ hi, ih.2.2 hsupp i hi]

lemma self_le_waterFillAlloc {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ) (P B : ℕ)
    (canAdd : Fin N → ℕ → Bool) (p₀ : Fin N → ℕ) (i : Fin N) :
    p₀ i ≤ waterFillAlloc C x P B canAdd p₀ i :=
  (waterFillStep_iterate_inv C x P B canAdd p₀ B).1 i

theorem sum_waterFillAlloc_le {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ) (P B : ℕ)
    (canAdd : Fin N → ℕ → Bool) (p₀ : Fin N → ℕ) (hsum : ∑ i ∈ C, p₀ i ≤ B)
    (hsupp : ∀ i ∉ C, p₀ i = 0) :
    ∑ i ∈ C, waterFillAlloc C x P B canAdd p₀ i ≤ B ∧
      ∀ i ∉ C, waterFillAlloc C x P B canAdd p₀ i = 0 :=
  ⟨(waterFillStep_iterate_inv C x P B canAdd p₀ B).2.1 hsum,
   (waterFillStep_iterate_inv C x P B canAdd p₀ B).2.2 hsupp⟩

/-- After `B` rounds of greedy water-filling from $\sum_{i \in C} p_0(i) \le B$, `waterFillAlloc`
reaches a fixed point of `waterFillStep`. -/
theorem waterFillStep_waterFillAlloc_eq_self {N : ℕ} (C : Finset (Fin N)) (x : Fin N → ℝ)
    (P B : ℕ) (canAdd : Fin N → ℕ → Bool) (p₀ : Fin N → ℕ) (hsum : ∑ i ∈ C, p₀ i ≤ B) :
    waterFillStep C x P B canAdd (waterFillAlloc C x P B canAdd p₀) =
      waterFillAlloc C x P B canAdd p₀ := by
  let f := waterFillStep C x P B canAdd
  change f (f^[B] p₀) = f^[B] p₀
  by_contra hne
  have hactive : ∀ k ≤ B, f (f^[k] p₀) ≠ f^[k] p₀ := fun k hk heq ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, Function.iterate_add_apply, Function.iterate_fixed heq] at hne; exact hne heq
  have hsum_step : ∀ k ≤ B + 1, ∑ i ∈ C, (f^[k] p₀) i = (∑ i ∈ C, p₀ i) + k := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hne_k := hactive k (Nat.lt_succ_iff.mp hk)
      have hact_k : ∑ i ∈ C, (f^[k] p₀) i < B ∧
          (waterFillCandidates C canAdd (f^[k] p₀)).Nonempty := by
        by_contra hnot
        exact hne_k (waterFillStep_eq_self_of_not_active C x P B canAdd (f^[k] p₀) hnot)
      rw [Function.iterate_succ_apply',
        sum_waterFillStep_eq_add_one C x P B canAdd (f^[k] p₀) hact_k.1 hact_k.2, ih (by omega)]
      omega
  have hle := (waterFillStep_iterate_inv C x P B canAdd p₀ (B + 1)).2.1 hsum
  change ∑ i ∈ C, (f^[B + 1] p₀) i ≤ B at hle
  have heq := hsum_step (B + 1) le_rfl
  omega

/-- Exact remainder exhaustion: if `waterFillCandidates` stays nonempty whenever the clique sum is
strictly below `B`, then `waterFillAlloc` allocates all `B` integer PRBs. -/
theorem sum_waterFillAlloc_eq_of_candidates_nonempty {N : ℕ} (C : Finset (Fin N))
    (x : Fin N → ℝ) (P B : ℕ) (canAdd : Fin N → ℕ → Bool) (p₀ : Fin N → ℕ)
    (hsum : ∑ i ∈ C, p₀ i ≤ B)
    (hne : ∀ p, ∑ i ∈ C, p i < B → (waterFillCandidates C canAdd p).Nonempty) :
    ∑ i ∈ C, waterFillAlloc C x P B canAdd p₀ i = B := by
  have hle := (waterFillStep_iterate_inv C x P B canAdd p₀ B).2.1 hsum
  refine le_antisymm hle ?_
  by_contra hlt; rw [not_le] at hlt
  have hcand := hne (waterFillAlloc C x P B canAdd p₀) hlt
  have hfix := waterFillStep_waterFillAlloc_eq_self C x P B canAdd p₀ hsum
  have hadd := sum_waterFillStep_eq_add_one C x P B canAdd
    (waterFillAlloc C x P B canAdd p₀) hlt hcand
  rw [hfix] at hadd; omega

/-! ### Complete 4-Step Integer PRB Rounding Pipeline -/

/-- Complete four-step integer PRB count for interference clique `C`:
(i)–(iii) drop MCS-ineligible bearers and renormalize over `survivingClique C mcsEligible`,
floor to baseline whole PRBs, and
(iv) greedily water-fill remaining PRBs up to $\lfloor \gamma P \rfloor$ by largest residual. -/
def integerPRBCount {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ : ℝ) (mcsEligible : Fin N → Bool)
    (canAdd : Fin N → ℕ → Bool) (ε : ℝ) (w : Fin N → ℝ) : Fin N → ℕ :=
  let xSurv := survivorCliqueAlloc C γ ε mcsEligible w
  waterFillAlloc (survivingClique C mcsEligible) xSurv P (Nat.floor (γ * (P : ℝ)))
    canAdd (floorPRBCount P xSurv)

/-- Effective rational PRB fraction $p_i / P$ produced by the four-step integer PRB rounding
pipeline. -/
@[expose] def integerPRBFraction {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ : ℝ)
    (mcsEligible : Fin N → Bool) (canAdd : Fin N → ℕ → Bool) (ε : ℝ) (w : Fin N → ℝ)
    (i : Fin N) : ℝ := (integerPRBCount C P γ mcsEligible canAdd ε w i : ℝ) / (P : ℝ)

lemma integerPRBFraction_def {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ : ℝ)
    (mcsEligible : Fin N → Bool) (canAdd : Fin N → ℕ → Bool) (ε : ℝ) (w : Fin N → ℝ)
    (i : Fin N) : integerPRBFraction C P γ mcsEligible canAdd ε w i =
      (integerPRBCount C P γ mcsEligible canAdd ε w i : ℝ) / (P : ℝ) := rfl

@[simp, grind =] lemma integerPRBFraction_apply {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ : ℝ)
    (mcsEligible : Fin N → Bool) (canAdd : Fin N → ℕ → Bool) (ε : ℝ) (w : Fin N → ℝ)
    (i : Fin N) : integerPRBFraction C P γ mcsEligible canAdd ε w i =
      (integerPRBCount C P γ mcsEligible canAdd ε w i : ℝ) / (P : ℝ) := rfl

private lemma floorPRBCount_survivor_eq_zero {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ : ℝ)
    (mcsEligible : Fin N → Bool) (ε : ℝ) (w : Fin N → ℝ) {i : Fin N}
    (hi : i ∉ survivingClique C mcsEligible) :
    floorPRBCount P (survivorCliqueAlloc C γ ε mcsEligible w) i = 0 := by
  rw [floorPRBCount_def, survivorCliqueAlloc_def,
    continuousCliqueAlloc_eq_zero_of_not_mem γ ε w hi, zero_mul, Nat.floor_zero]

private lemma integerPRBCount_eq_zero_of_not_mem_surviving {N : ℕ} (C : Finset (Fin N)) (P : ℕ)
    (γ : ℝ) (mcsEligible : Fin N → Bool) (canAdd : Fin N → ℕ → Bool) (ε : ℝ) (w : Fin N → ℝ)
    {i : Fin N} (hi : i ∉ survivingClique C mcsEligible) :
    integerPRBCount C P γ mcsEligible canAdd ε w i = 0 :=
  (waterFillStep_iterate_inv (survivingClique C mcsEligible)
    (survivorCliqueAlloc C γ ε mcsEligible w) P (Nat.floor (γ * (P : ℝ))) canAdd
    (floorPRBCount P (survivorCliqueAlloc C γ ε mcsEligible w)) (Nat.floor (γ * (P : ℝ)))).2.2
    (fun _ hj ↦ floorPRBCount_survivor_eq_zero C P γ mcsEligible ε w hj) i hi

private lemma sum_floorPRBCount_surviving_le {N : ℕ} (C : Finset (Fin N)) (P : ℕ) {γ ε : ℝ}
    (hγ : 0 ≤ γ) (hε : 0 < ε) (mcsEligible : Fin N → Bool) {w : Fin N → ℝ}
    (hw : ∀ j ∈ C, 0 ≤ w j) : ∑ i ∈ survivingClique C mcsEligible,
      floorPRBCount P (survivorCliqueAlloc C γ ε mcsEligible w) i ≤ Nat.floor (γ * (P : ℝ)) := by
  rw [Finset.sum_subset (survivingClique_subset C mcsEligible)
    (fun _ _ hi ↦ floorPRBCount_survivor_eq_zero C P γ mcsEligible ε w hi)]
  exact sum_floorPRBCount_le_floor_budget C P hγ
    (isCliqueFeasible_survivorCliqueAlloc C hγ hε mcsEligible hw)

private lemma sum_surviving_integerPRBCount_eq {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ : ℝ)
    (mcsEligible : Fin N → Bool) (canAdd : Fin N → ℕ → Bool) (ε : ℝ) (w : Fin N → ℝ) :
    ∑ i ∈ survivingClique C mcsEligible, integerPRBCount C P γ mcsEligible canAdd ε w i =
      ∑ i ∈ C, integerPRBCount C P γ mcsEligible canAdd ε w i :=
  Finset.sum_subset (survivingClique_subset C mcsEligible) fun _ _ hi ↦
    integerPRBCount_eq_zero_of_not_mem_surviving C P γ mcsEligible canAdd ε w hi

@[simp] theorem integerPRBCount_eq_zero_of_not_mem {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ : ℝ)
    (mcsEligible : Fin N → Bool) (canAdd : Fin N → ℕ → Bool) (ε : ℝ) (w : Fin N → ℝ)
    {i : Fin N} (hi : i ∉ C) : integerPRBCount C P γ mcsEligible canAdd ε w i = 0 :=
  integerPRBCount_eq_zero_of_not_mem_surviving C P γ mcsEligible canAdd ε w
    (fun h ↦ hi (survivingClique_subset C mcsEligible h))

@[simp] theorem integerPRBCount_eq_zero_of_not_eligible {N : ℕ} (C : Finset (Fin N)) (P : ℕ)
    (γ : ℝ) {mcsEligible : Fin N → Bool} (canAdd : Fin N → ℕ → Bool) (ε : ℝ) (w : Fin N → ℝ)
    {i : Fin N} (hi : mcsEligible i = false) :
    integerPRBCount C P γ mcsEligible canAdd ε w i = 0 :=
  integerPRBCount_eq_zero_of_not_mem_surviving C P γ mcsEligible canAdd ε w
    (by rw [mem_survivingClique, hi]; simp)

theorem integerPRBFraction_eq_zero_of_not_mem {N : ℕ} (C : Finset (Fin N)) (P : ℕ)
    (γ : ℝ) (mcsEligible : Fin N → Bool) (canAdd : Fin N → ℕ → Bool) (ε : ℝ) (w : Fin N → ℝ)
    {i : Fin N} (hi : i ∉ C) : integerPRBFraction C P γ mcsEligible canAdd ε w i = 0 := by
  simp [integerPRBFraction_apply,
    integerPRBCount_eq_zero_of_not_mem C P γ mcsEligible canAdd ε w hi]

theorem integerPRBFraction_eq_zero_of_not_eligible {N : ℕ} (C : Finset (Fin N)) (P : ℕ)
    (γ : ℝ) {mcsEligible : Fin N → Bool} (canAdd : Fin N → ℕ → Bool) (ε : ℝ) (w : Fin N → ℝ)
    {i : Fin N} (hi : mcsEligible i = false) :
    integerPRBFraction C P γ mcsEligible canAdd ε w i = 0 := by
  simp [integerPRBFraction_apply, integerPRBCount_eq_zero_of_not_eligible C P γ canAdd ε w hi]

/-- Greedy water-filling only adds PRBs on top of the baseline survivor floor count:
$\lfloor x_i^{\mathrm{surv}} P \rfloor \le p_i^{\mathrm{int}}$. -/
theorem floorPRBCount_le_integerPRBCount {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ : ℝ)
    (mcsEligible : Fin N → Bool) (canAdd : Fin N → ℕ → Bool) (ε : ℝ) (w : Fin N → ℝ)
    (i : Fin N) : floorPRBCount P (survivorCliqueAlloc C γ ε mcsEligible w) i ≤
      integerPRBCount C P γ mcsEligible canAdd ε w i :=
  self_le_waterFillAlloc (survivingClique C mcsEligible)
    (survivorCliqueAlloc C γ ε mcsEligible w) P (Nat.floor (γ * (P : ℝ))) canAdd _ i

theorem floorPRBFraction_le_integerPRBFraction {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ : ℝ)
    (mcsEligible : Fin N → Bool) (canAdd : Fin N → ℕ → Bool) (ε : ℝ) (w : Fin N → ℝ)
    (i : Fin N) : floorPRBFraction P (survivorCliqueAlloc C γ ε mcsEligible w) i ≤
      integerPRBFraction C P γ mcsEligible canAdd ε w i :=
  div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (floorPRBCount_le_integerPRBCount C P γ mcsEligible canAdd ε w i))
    (Nat.cast_nonneg P)

/-- Total integer PRBs allocated across clique `C` never exceed $\lfloor \gamma P \rfloor$. -/
theorem sum_integerPRBCount_le {N : ℕ} (C : Finset (Fin N)) (P : ℕ) {γ ε : ℝ} (hγ : 0 ≤ γ)
    (hε : 0 < ε) (mcsEligible : Fin N → Bool) (canAdd : Fin N → ℕ → Bool) {w : Fin N → ℝ}
    (hw : ∀ j ∈ C, 0 ≤ w j) :
    ∑ i ∈ C, integerPRBCount C P γ mcsEligible canAdd ε w i ≤ Nat.floor (γ * (P : ℝ)) := by
  rw [← sum_surviving_integerPRBCount_eq]
  exact (sum_waterFillAlloc_le (survivingClique C mcsEligible)
    (survivorCliqueAlloc C γ ε mcsEligible w) P (Nat.floor (γ * (P : ℝ))) canAdd
    (floorPRBCount P (survivorCliqueAlloc C γ ε mcsEligible w))
    (sum_floorPRBCount_surviving_le C P hγ hε mcsEligible hw)
    (fun _ hj ↦ floorPRBCount_survivor_eq_zero C P γ mcsEligible ε w hj)).1

/-- **Main Feasibility Theorem**: Under $P > 0$, $\gamma \in [0, 1]$, $\varepsilon > 0$, and
non-negative PF weights $w_j \ge 0$, the 4-step integer PRB rounding pipeline produces a
clique-feasible PRB fraction vector `IsCliqueFeasible C γ (integerPRBFraction ...)`. -/
theorem isCliqueFeasible_integerPRBFraction {N : ℕ} (C : Finset (Fin N)) {P : ℕ} (hP : 0 < P)
    {γ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) (mcsEligible : Fin N → Bool)
    (canAdd : Fin N → ℕ → Bool) {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j) :
    IsCliqueFeasible C γ (integerPRBFraction C P γ mcsEligible canAdd ε w) := by
  change IsCliqueFeasible C γ
    (fun i ↦ (integerPRBCount C P γ mcsEligible canAdd ε w i : ℝ) / (P : ℝ))
  exact isCliqueFeasible_waterFillPRBFraction C hP hγ₀ hγ₁
    (fun _ hi ↦ integerPRBCount_eq_zero_of_not_mem C P γ mcsEligible canAdd ε w hi)
    (sum_integerPRBCount_le C P hγ₀ hε mcsEligible canAdd hw)

/-- Total rational PRB fraction allocated across clique `C` respects the clique budget $\gamma$.
-/
theorem sum_integerPRBFraction_le {N : ℕ} (C : Finset (Fin N)) {P : ℕ} (hP : 0 < P)
    {γ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) (mcsEligible : Fin N → Bool)
    (canAdd : Fin N → ℕ → Bool) {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j) :
    ∑ i ∈ C, integerPRBFraction C P γ mcsEligible canAdd ε w i ≤ γ :=
  (isCliqueFeasible_integerPRBFraction C hP hγ₀ hγ₁ hε mcsEligible canAdd hw).sum_le

/-- Total rational PRB fraction allocated across clique `C` never exceeds `1`. -/
theorem sum_integerPRBFraction_le_one {N : ℕ} (C : Finset (Fin N)) {P : ℕ} (hP : 0 < P)
    {γ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) (mcsEligible : Fin N → Bool)
    (canAdd : Fin N → ℕ → Bool) {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j) :
    ∑ i ∈ C, integerPRBFraction C P γ mcsEligible canAdd ε w i ≤ 1 :=
  sum_le_one_of_isCliqueFeasible
    (isCliqueFeasible_integerPRBFraction C hP hγ₀ hγ₁ hε mcsEligible canAdd hw) hγ₁

/-- When surviving water-fill candidates remain nonempty below budget $\lfloor \gamma P \rfloor$,
the 4-step rounding pipeline exhausts all $\lfloor \gamma P \rfloor$ available PRBs. -/
theorem sum_integerPRBCount_eq_of_candidates_nonempty {N : ℕ} (C : Finset (Fin N)) (P : ℕ)
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) (mcsEligible : Fin N → Bool)
    (canAdd : Fin N → ℕ → Bool) {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j)
    (hne : ∀ p, ∑ i ∈ survivingClique C mcsEligible, p i < Nat.floor (γ * (P : ℝ)) →
      (waterFillCandidates (survivingClique C mcsEligible) canAdd p).Nonempty) :
    ∑ i ∈ C, integerPRBCount C P γ mcsEligible canAdd ε w i = Nat.floor (γ * (P : ℝ)) := by
  rw [← sum_surviving_integerPRBCount_eq]
  exact sum_waterFillAlloc_eq_of_candidates_nonempty (survivingClique C mcsEligible)
    (survivorCliqueAlloc C γ ε mcsEligible w) P (Nat.floor (γ * (P : ℝ))) canAdd
    (floorPRBCount P (survivorCliqueAlloc C γ ε mcsEligible w))
    (sum_floorPRBCount_surviving_le C P hγ hε mcsEligible hw) hne

theorem sum_integerPRBCount_eq_of_always_canAdd {N : ℕ} (C : Finset (Fin N)) (P : ℕ)
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) (mcsEligible : Fin N → Bool)
    (canAdd : Fin N → ℕ → Bool) {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j)
    (hex : ∃ i ∈ survivingClique C mcsEligible, ∀ k, canAdd i k = true) :
    ∑ i ∈ C, integerPRBCount C P γ mcsEligible canAdd ε w i = Nat.floor (γ * (P : ℝ)) := by
  refine sum_integerPRBCount_eq_of_candidates_nonempty C P hγ hε mcsEligible canAdd hw fun p _ ↦ ?_
  obtain ⟨i, hi, hcan⟩ := hex
  exact ⟨i, (mem_waterFillCandidates _ canAdd p i).mpr ⟨hi, hcan (p i + 1)⟩⟩

/-! ### Four-Step Pipeline with Explicit MCS Transport-Block Minimum (`tbMinEligible`) -/

/-- Complete four-step integer PRB count from Sections III-C and IV-E:
(i) compute continuous PF PRB fractions `continuousCliqueAlloc C γ ε w`,
(ii) floor to whole PRBs `floorPRBCount P`,
(iii) drop users failing `minTB` via `tbMinEligible` and renormalize over survivors, and
(iv) greedily water-fill remaining PRBs up to $\lfloor \gamma P \rfloor$ by largest residual. -/
@[expose] def integerPRBCountOfTBMin {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ ε : ℝ)
    (w : Fin N → ℝ) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) : Fin N → ℕ :=
  integerPRBCount C P γ (tbMinEligible C P γ ε w tbSize minTB) (fun _ _ ↦ true) ε w

lemma integerPRBCountOfTBMin_def {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ ε : ℝ)
    (w : Fin N → ℝ) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) :
    integerPRBCountOfTBMin C P γ ε w tbSize minTB =
      integerPRBCount C P γ (tbMinEligible C P γ ε w tbSize minTB) (fun _ _ ↦ true) ε w :=
  rfl

/-- Effective rational PRB fraction $p_i / P$ produced by `integerPRBCountOfTBMin`. -/
@[expose] def integerPRBFractionOfTBMin {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ ε : ℝ)
    (w : Fin N → ℝ) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) (i : Fin N) : ℝ :=
  (integerPRBCountOfTBMin C P γ ε w tbSize minTB i : ℝ) / (P : ℝ)

lemma integerPRBFractionOfTBMin_def {N : ℕ} (C : Finset (Fin N)) (P : ℕ) (γ ε : ℝ)
    (w : Fin N → ℝ) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) (i : Fin N) :
    integerPRBFractionOfTBMin C P γ ε w tbSize minTB i =
      (integerPRBCountOfTBMin C P γ ε w tbSize minTB i : ℝ) / (P : ℝ) := rfl

@[simp, grind =] lemma integerPRBFractionOfTBMin_apply {N : ℕ} (C : Finset (Fin N)) (P : ℕ)
    (γ ε : ℝ) (w : Fin N → ℝ) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) (i : Fin N) :
    integerPRBFractionOfTBMin C P γ ε w tbSize minTB i =
      (integerPRBCountOfTBMin C P γ ε w tbSize minTB i : ℝ) / (P : ℝ) := rfl

/-- Step (iii) drop in the 4-step pipeline: any bearer whose initial floored PRB count
fails the MCS transport-block minimum (`tbSize i p_init < minTB i`) receives `0` PRBs. -/
theorem integerPRBCount_tbMinEligible_eq_zero_of_lt {N : ℕ} (C : Finset (Fin N)) (P : ℕ)
    (γ : ℝ) (canAdd : Fin N → ℕ → Bool) (ε : ℝ) (w : Fin N → ℝ)
    (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) {i : Fin N}
    (hlt : tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i) < minTB i) :
    integerPRBCount C P γ (tbMinEligible C P γ ε w tbSize minTB) canAdd ε w i = 0 :=
  integerPRBCount_eq_zero_of_not_eligible C P γ canAdd ε w
    ((tbMinEligible_eq_false C P γ ε w tbSize minTB i).mpr hlt)

theorem integerPRBCountOfTBMin_eq_zero_of_lt {N : ℕ} (C : Finset (Fin N)) (P : ℕ)
    (γ ε : ℝ) (w : Fin N → ℝ) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) {i : Fin N}
    (hlt : tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i) < minTB i) :
    integerPRBCountOfTBMin C P γ ε w tbSize minTB i = 0 :=
  integerPRBCount_tbMinEligible_eq_zero_of_lt C P γ (fun _ _ ↦ true) ε w tbSize minTB hlt

theorem integerPRBFractionOfTBMin_eq_zero_of_lt {N : ℕ} (C : Finset (Fin N)) (P : ℕ)
    (γ ε : ℝ) (w : Fin N → ℝ) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) {i : Fin N}
    (hlt : tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i) < minTB i) :
    integerPRBFractionOfTBMin C P γ ε w tbSize minTB i = 0 := by
  rw [integerPRBFractionOfTBMin_apply,
    integerPRBCountOfTBMin_eq_zero_of_lt C P γ ε w tbSize minTB hlt]
  simp

/-- Every surviving bearer $i \in \mathcal{C}$ meeting the MCS minimum receives at least
its initial step-(ii) floored PRB count after survivor renormalization and water-filling. -/
theorem floorPRBCount_le_integerPRBCount_tbMinEligible {N : ℕ} {C : Finset (Fin N)}
    (P : ℕ) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) (canAdd : Fin N → ℕ → Bool)
    {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j) (tbSize : Fin N → ℕ → ℕ)
    (minTB : Fin N → ℕ) {i : Fin N} (hi : i ∈ C)
    (hmin : minTB i ≤ tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i)) :
    floorPRBCount P (continuousCliqueAlloc C γ ε w) i ≤
      integerPRBCount C P γ (tbMinEligible C P γ ε w tbSize minTB) canAdd ε w i := by
  have hx := continuousCliqueAlloc_le_survivorCliqueAlloc_tbMinEligible
    hγ hε hw tbSize minTB hi hmin
  have hfloor : floorPRBCount P (continuousCliqueAlloc C γ ε w) i ≤
      floorPRBCount P
        (survivorCliqueAlloc C γ ε (tbMinEligible C P γ ε w tbSize minTB) w) i :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg P))
  exact hfloor.trans (floorPRBCount_le_integerPRBCount C P γ
    (tbMinEligible C P γ ε w tbSize minTB) canAdd ε w i)

theorem floorPRBCount_le_integerPRBCountOfTBMin {N : ℕ} {C : Finset (Fin N)} (P : ℕ)
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j)
    (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) {i : Fin N} (hi : i ∈ C)
    (hmin : minTB i ≤ tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i)) :
    floorPRBCount P (continuousCliqueAlloc C γ ε w) i ≤
      integerPRBCountOfTBMin C P γ ε w tbSize minTB i :=
  floorPRBCount_le_integerPRBCount_tbMinEligible
    P hγ hε (fun _ _ ↦ true) hw tbSize minTB hi hmin

/-- Under monotone transport-block sizing `Monotone (tbSize i)`, every bearer
$i \in \mathcal{C}$ retained by `tbMinEligible` continues to satisfy its minimum
transport-block requirement `minTB i` after survivor renormalization and water-filling. -/
theorem minTB_le_tbSize_integerPRBCount_tbMinEligible {N : ℕ} {C : Finset (Fin N)}
    (P : ℕ) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) (canAdd : Fin N → ℕ → Bool)
    {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j) (tbSize : Fin N → ℕ → ℕ)
    (minTB : Fin N → ℕ) {i : Fin N} (htb : Monotone (tbSize i)) (hi : i ∈ C)
    (hmin : minTB i ≤ tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i)) :
    minTB i ≤ tbSize i
      (integerPRBCount C P γ (tbMinEligible C P γ ε w tbSize minTB) canAdd ε w i) :=
  hmin.trans (htb (floorPRBCount_le_integerPRBCount_tbMinEligible
    P hγ hε canAdd hw tbSize minTB hi hmin))

theorem minTB_le_tbSize_integerPRBCountOfTBMin {N : ℕ} {C : Finset (Fin N)} (P : ℕ)
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j)
    (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) {i : Fin N}
    (htb : Monotone (tbSize i)) (hi : i ∈ C)
    (hmin : minTB i ≤ tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i)) :
    minTB i ≤ tbSize i (integerPRBCountOfTBMin C P γ ε w tbSize minTB i) :=
  minTB_le_tbSize_integerPRBCount_tbMinEligible
    P hγ hε (fun _ _ ↦ true) hw tbSize minTB htb hi hmin

/-- Total integer PRBs allocated by `integerPRBCountOfTBMin` across clique `C` never exceed
$\lfloor \gamma P \rfloor$. -/
theorem sum_integerPRBCountOfTBMin_le {N : ℕ} (C : Finset (Fin N)) (P : ℕ) {γ ε : ℝ}
    (hγ : 0 ≤ γ) (hε : 0 < ε) {w : Fin N → ℝ} (hw : ∀ j ∈ C, 0 ≤ w j)
    (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) :
    ∑ i ∈ C, integerPRBCountOfTBMin C P γ ε w tbSize minTB i ≤ Nat.floor (γ * (P : ℝ)) :=
  sum_integerPRBCount_le C P hγ hε (tbMinEligible C P γ ε w tbSize minTB)
    (fun _ _ ↦ true) hw

/-- **Feasibility of the Full TB-Minimum 4-Step Pipeline**: Under $P > 0$,
$\gamma \in [0, 1]$, $\varepsilon > 0$, and $w_j \ge 0$, `integerPRBFractionOfTBMin`
satisfies `IsCliqueFeasible C γ` (in particular $\sum_{i \in C} x_i \le \gamma \le 1$). -/
theorem isCliqueFeasible_integerPRBFractionOfTBMin {N : ℕ} (C : Finset (Fin N)) {P : ℕ}
    (hP : 0 < P) {γ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) {w : Fin N → ℝ}
    (hw : ∀ j ∈ C, 0 ≤ w j) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) :
    IsCliqueFeasible C γ (integerPRBFractionOfTBMin C P γ ε w tbSize minTB) :=
  isCliqueFeasible_integerPRBFraction C hP hγ₀ hγ₁ hε
    (tbMinEligible C P γ ε w tbSize minTB) (fun _ _ ↦ true) hw

theorem sum_integerPRBFractionOfTBMin_le {N : ℕ} (C : Finset (Fin N)) {P : ℕ}
    (hP : 0 < P) {γ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) {w : Fin N → ℝ}
    (hw : ∀ j ∈ C, 0 ≤ w j) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) :
    ∑ i ∈ C, integerPRBFractionOfTBMin C P γ ε w tbSize minTB i ≤ γ :=
  (isCliqueFeasible_integerPRBFractionOfTBMin C hP hγ₀ hγ₁ hε hw tbSize minTB).sum_le

theorem sum_integerPRBFractionOfTBMin_le_one {N : ℕ} (C : Finset (Fin N)) {P : ℕ}
    (hP : 0 < P) {γ ε : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hε : 0 < ε) {w : Fin N → ℝ}
    (hw : ∀ j ∈ C, 0 ≤ w j) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ) :
    ∑ i ∈ C, integerPRBFractionOfTBMin C P γ ε w tbSize minTB i ≤ 1 :=
  sum_le_one_of_isCliqueFeasible
    (isCliqueFeasible_integerPRBFractionOfTBMin C hP hγ₀ hγ₁ hε hw tbSize minTB) hγ₁

/-- Whenever at least one bearer $i \in \mathcal{C}$ meets the MCS transport-block
minimum, `integerPRBCountOfTBMin` allocates all $\lfloor \gamma P \rfloor$ available PRBs.
-/
theorem sum_integerPRBCountOfTBMin_eq_of_exists_eligible {N : ℕ} (C : Finset (Fin N))
    (P : ℕ) {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 < ε) {w : Fin N → ℝ}
    (hw : ∀ j ∈ C, 0 ≤ w j) (tbSize : Fin N → ℕ → ℕ) (minTB : Fin N → ℕ)
    (hex : ∃ i ∈ C,
      minTB i ≤ tbSize i (floorPRBCount P (continuousCliqueAlloc C γ ε w) i)) :
    ∑ i ∈ C, integerPRBCountOfTBMin C P γ ε w tbSize minTB i = Nat.floor (γ * (P : ℝ)) := by
  obtain ⟨i, hi, hmin⟩ := hex
  exact sum_integerPRBCount_eq_of_always_canAdd C P hγ hε
    (tbMinEligible C P γ ε w tbSize minTB) (fun _ _ ↦ true) hw
    ⟨i, (mem_survivingClique_tbMinEligible C P γ ε w tbSize minTB i).mpr ⟨hi, hmin⟩,
      fun _ ↦ rfl⟩

/-! ### Non-Degenerate Concrete Witness -/

private lemma witness_step01 (x : Fin 3 → ℝ) (p : Fin 3 → ℕ) (i₀ i₁ : Fin 3)
    (h01 : ({0, 1} : Finset (Fin 3)) = {i₀, i₁})
    (hsum : ∑ i ∈ ({0, 1} : Finset (Fin 3)), p i < 8)
    (hres : x i₁ * 10 - (p i₁ : ℝ) < x i₀ * 10 - (p i₀ : ℝ)) :
    waterFillStep ({0, 1} : Finset (Fin 3)) x 10 8 (fun _ _ ↦ true) p =
      Function.update p i₀ (p i₀ + 1) := by
  have hcand : waterFillCandidates ({0, 1} : Finset (Fin 3)) (fun _ _ ↦ true) p = {0, 1} := by
    ext i; simp [waterFillCandidates_def]
  refine waterFillStep_eq_of_unique_max _ x 10 8 _ p hsum (by rw [hcand, h01]; simp) ?_
  rw [hcand, h01]; intro j hj hne
  rcases Finset.mem_insert.mp hj with rfl | hj'
  · exact absurd rfl hne
  · rw [Finset.mem_singleton.mp hj']; exact hres

private lemma witness_survivor_values :
    let w : Fin 3 → ℝ := ![47 / 10, 25 / 10, 30 / 10]
    let ε : ℝ := 8 / 10
    let C : Finset (Fin 3) := Finset.univ
    let mcsEligible : Fin 3 → Bool := (· != 2)
    let xSurv := survivorCliqueAlloc C (4 / 5) ε mcsEligible w
    xSurv 0 = 47 / 100 ∧ xSurv 1 = 25 / 100 ∧
      floorPRBCount 10 xSurv = (![4, 2, 0] : Fin 3 → ℕ) ∧
      integerPRBCount C 10 (4 / 5) mcsEligible (fun _ _ ↦ true) ε w = ![5, 3, 0] := by
  dsimp only
  set w : Fin 3 → ℝ := ![47 / 10, 25 / 10, 30 / 10]
  set ε : ℝ := 8 / 10
  set C : Finset (Fin 3) := Finset.univ
  set mcsEligible : Fin 3 → Bool := (· != 2)
  set canAdd : Fin 3 → ℕ → Bool := fun _ _ ↦ true
  set xSurv := survivorCliqueAlloc C (4 / 5) ε mcsEligible w
  have hCsurv : survivingClique C mcsEligible = ({0, 1} : Finset (Fin 3)) := by decide
  have hsum_surv : (∑ j ∈ ({0, 1} : Finset (Fin 3)), w j) + ε = 8 := by
    simp [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), w, ε]; norm_num
  have hx0 : xSurv 0 = 47 / 100 := by
    change survivorCliqueAlloc C (4 / 5) ε mcsEligible w 0 = 47 / 100
    rw [survivorCliqueAlloc_def, hCsurv, continuousCliqueAlloc_def,
      ite_eq_left_iff.mpr (by decide), hsum_surv]; norm_num [w]
  have hx1 : xSurv 1 = 25 / 100 := by
    change survivorCliqueAlloc C (4 / 5) ε mcsEligible w 1 = 25 / 100
    rw [survivorCliqueAlloc_def, hCsurv, continuousCliqueAlloc_def,
      ite_eq_left_iff.mpr (by decide), hsum_surv]; norm_num [w]
  have hB : Nat.floor ((4 / 5 : ℝ) * (10 : ℕ)) = 8 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  let p₀ : Fin 3 → ℕ := ![4, 2, 0]
  have hp₀_eq : floorPRBCount 10 xSurv = p₀ := by
    ext i; fin_cases i
    · rw [Fin.zero_eta, floorPRBCount_def, hx0, Nat.floor_eq_iff (by norm_num)]; norm_num [p₀]
    · rw [Fin.mk_one, floorPRBCount_def, hx1, Nat.floor_eq_iff (by norm_num)]; norm_num [p₀]
    · have hx2 : xSurv 2 = 0 :=
        survivorCliqueAlloc_eq_zero_of_not_eligible C (4 / 5) ε w (by decide)
      change floorPRBCount 10 xSurv 2 = 0; rw [floorPRBCount_def, hx2]; simp
  let p₁ : Fin 3 → ℕ := ![5, 2, 0]
  let p₂ : Fin 3 → ℕ := ![5, 3, 0]
  have hstep1 : waterFillStep ({0, 1} : Finset (Fin 3)) xSurv 10 8 canAdd p₀ = p₁ := by
    rw [witness_step01 xSurv p₀ 0 1 rfl
      (by simp [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), p₀])
      (by rw [hx0, hx1]; norm_num [p₀])]
    ext i; fin_cases i <;> rfl
  have hstep2 : waterFillStep ({0, 1} : Finset (Fin 3)) xSurv 10 8 canAdd p₁ = p₂ := by
    rw [witness_step01 xSurv p₁ 1 0 (Finset.pair_comm 0 1)
      (by simp [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), p₁])
      (by rw [hx0, hx1]; norm_num [p₁])]
    ext i; fin_cases i <;> rfl
  have hstep3 : waterFillStep ({0, 1} : Finset (Fin 3)) xSurv 10 8 canAdd p₂ = p₂ :=
    waterFillStep_eq_self_of_not_active _ xSurv 10 8 canAdd p₂
      (by simp [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), p₂])
  have hpInt_eq : integerPRBCount C 10 (4 / 5) mcsEligible canAdd ε w = p₂ := by
    have hwf : integerPRBCount C 10 (4 / 5) mcsEligible canAdd ε w =
        waterFillAlloc ({0, 1} : Finset (Fin 3)) xSurv 10 8 canAdd p₀ := by
      change waterFillAlloc (survivingClique C mcsEligible) xSurv 10
        (Nat.floor ((4 / 5 : ℝ) * (10 : ℕ))) canAdd (floorPRBCount 10 xSurv) = _
      rw [hCsurv, hB, hp₀_eq]
    rw [hwf, waterFillAlloc, show (8 : ℕ) = 6 + 2 from rfl, Function.iterate_add_apply]
    change (waterFillStep ({0, 1} : Finset (Fin 3)) xSurv 10 8 canAdd)^[6]
      (waterFillStep _ xSurv 10 8 canAdd (waterFillStep _ xSurv 10 8 canAdd p₀)) = p₂
    rw [hstep1, hstep2, Function.iterate_fixed hstep3 6]
  exact ⟨hx0, hx1, hp₀_eq, hpInt_eq⟩

/-- Non-degenerate 3-bearer concrete witness ($N = 3$, $P = 10$, $\gamma = 4/5$, $B = 8$,
$\mathcal{C} = \mathrm{univ}$, $\varepsilon = 4/5$, $w = (47/10, 5/2, 3)$) where bearer `2` fails
MCS eligibility (`mcsEligible = (· != 2)`): bearer `2` receives `0` PRBs, surviving bearers `0`
and `1` are water-filled from $(4, 2)$ to $(5, 3)$ PRBs, clique feasibility holds, and the rounded
allocation strictly differs from baseline flooring (`integerPRBFraction ≠ floorPRBFraction`). -/
theorem exists_nontrivial_integerPRBRounding_witness :
    ∃ (w : Fin 3 → ℝ) (canAdd : Fin 3 → ℕ → Bool) (ε : ℝ),
      (∀ j, 0 < w j) ∧ 0 < ε ∧
      let C : Finset (Fin 3) := Finset.univ
      let P : ℕ := 10
      let γ : ℝ := 4 / 5
      let mcsEligible : Fin 3 → Bool := (· != 2)
      let xSurv := survivorCliqueAlloc C γ ε mcsEligible w
      let pInt := integerPRBCount C P γ mcsEligible canAdd ε w
      let xInt := integerPRBFraction C P γ mcsEligible canAdd ε w
      pInt 0 = 5 ∧ pInt 1 = 3 ∧ pInt 2 = 0 ∧ IsCliqueFeasible C γ xInt ∧
      ∑ i ∈ C, xInt i ≤ 4 / 5 ∧ xInt ≠ floorPRBFraction P xSurv ∧
      xInt ≠ floorPRBFraction P (continuousCliqueAlloc C γ ε w) := by
  let w : Fin 3 → ℝ := ![47 / 10, 25 / 10, 30 / 10]
  let canAdd : Fin 3 → ℕ → Bool := fun _ _ ↦ true
  let ε : ℝ := 8 / 10
  refine ⟨w, canAdd, ε, fun j ↦ by fin_cases j <;> simp [w], by norm_num [ε], ?_⟩
  dsimp only
  set C : Finset (Fin 3) := Finset.univ
  set mcsEligible : Fin 3 → Bool := (· != 2)
  set xSurv := survivorCliqueAlloc C (4 / 5) ε mcsEligible w
  set pInt := integerPRBCount C 10 (4 / 5) mcsEligible canAdd ε w
  set xInt := integerPRBFraction C 10 (4 / 5) mcsEligible canAdd ε w
  obtain ⟨-, -, hp₀_eq, hpInt_eq⟩ := witness_survivor_values
  change pInt = ![5, 3, 0] at hpInt_eq
  have hp0 : pInt 0 = 5 := by rw [hpInt_eq]; rfl
  have hp1 : pInt 1 = 3 := by rw [hpInt_eq]; rfl
  have hp2 : pInt 2 = 0 := by rw [hpInt_eq]; rfl
  have hfeas : IsCliqueFeasible C (4 / 5) xInt :=
    isCliqueFeasible_integerPRBFraction C (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [ε]) mcsEligible canAdd
      (fun j _ ↦ by fin_cases j <;> simp [w] <;> norm_num)
  have hne_surv : xInt ≠ floorPRBFraction 10 xSurv := fun heq ↦ by
    have h0 := congr_fun heq 0
    change (pInt 0 : ℝ) / (10 : ℕ) = floorPRBFraction 10 xSurv 0 at h0
    rw [hp0, floorPRBFraction_def, hp₀_eq] at h0; norm_num at h0
  have hne_cont : xInt ≠ floorPRBFraction 10 (continuousCliqueAlloc C (4 / 5) ε w) := fun heq ↦ by
    have h2 := congr_fun heq 2
    have hcont2 : floorPRBCount 10 (continuousCliqueAlloc C (4 / 5) ε w) 2 = 2 := by
      have hsum_all : (∑ j ∈ C, w j) + ε = 11 := by simp [C, Fin.sum_univ_three, w, ε]; norm_num
      rw [floorPRBCount_def, continuousCliqueAlloc_def, ite_eq_left_iff.mpr (by decide),
        hsum_all, Nat.floor_eq_iff (by norm_num [w])]
      norm_num [w]
    change (pInt 2 : ℝ) / (10 : ℕ) = floorPRBFraction 10 (continuousCliqueAlloc C (4 / 5) ε w) 2
      at h2
    rw [hp2, floorPRBFraction_def, hcont2] at h2; norm_num at h2
  exact ⟨hp0, hp1, hp2, hfeas, hfeas.sum_le, hne_surv, hne_cont⟩

/-- End-to-end 3-bearer witness for the full TB-minimum 4-step pipeline
(`integerPRBCountOfTBMin`, `integerPRBFractionOfTBMin`): under $P = 10$, $\gamma = 4/5$,
$\varepsilon = 4/5$, $w = (47/10, 5/2, 3)$, linear transport-block sizes
`tbSize i k = ![2, 3, 1] i * k`, and target `minTB = 3`, initial flooring yields `(3, 1, 2)`
PRBs so bearer `2` fails `minTB` (`tbSize 2 2 = 2 < 3`) and is dropped in step (iii), while
surviving bearers `0` and `1` renormalize and water-fill to `(5, 3, 0)` PRBs, preserving clique
feasibility and target TB size. -/
theorem exists_nontrivial_integerPRBRoundingOfTBMin_witness :
    ∃ (w : Fin 3 → ℝ) (tbSize : Fin 3 → ℕ → ℕ) (minTB : Fin 3 → ℕ) (ε : ℝ),
      (∀ j, 0 < w j) ∧ 0 < ε ∧ (∀ j, Monotone (tbSize j)) ∧
      let C : Finset (Fin 3) := Finset.univ
      let P : ℕ := 10
      let γ : ℝ := 4 / 5
      let pInt := integerPRBCountOfTBMin C P γ ε w tbSize minTB
      let xInt := integerPRBFractionOfTBMin C P γ ε w tbSize minTB
      tbMinEligible C P γ ε w tbSize minTB = (· != 2) ∧
      pInt 0 = 5 ∧ pInt 1 = 3 ∧ pInt 2 = 0 ∧
      (∀ i ∈ survivingClique C (tbMinEligible C P γ ε w tbSize minTB), minTB i ≤
        tbSize i (pInt i)) ∧
      IsCliqueFeasible C γ xInt ∧ ∑ i ∈ C, xInt i = 4 / 5 ∧
      xInt ≠ floorPRBFraction P (continuousCliqueAlloc C γ ε w) := by
  let w : Fin 3 → ℝ := ![47 / 10, 25 / 10, 30 / 10]
  let tbSize : Fin 3 → ℕ → ℕ := fun i k ↦ (![2, 3, 1] : Fin 3 → ℕ) i * k
  let minTB : Fin 3 → ℕ := fun _ ↦ 3
  let ε : ℝ := 8 / 10
  refine ⟨w, tbSize, minTB, ε, fun j ↦ by fin_cases j <;> simp [w], by norm_num [ε],
    fun j _ _ hab ↦ Nat.mul_le_mul_left _ hab, ?_⟩
  dsimp only
  set C : Finset (Fin 3) := Finset.univ
  have hsum_all : (∑ j ∈ C, w j) + ε = 11 := by simp [C, Fin.sum_univ_three, w, ε]; norm_num
  have hfl0 : floorPRBCount 10 (continuousCliqueAlloc C (4 / 5) ε w) 0 = 3 := by
    rw [floorPRBCount_def, continuousCliqueAlloc_def, ite_eq_left_iff.mpr (by decide),
      hsum_all, Nat.floor_eq_iff (by norm_num [w])]
    norm_num [w]
  have hfl1 : floorPRBCount 10 (continuousCliqueAlloc C (4 / 5) ε w) 1 = 1 := by
    rw [floorPRBCount_def, continuousCliqueAlloc_def, ite_eq_left_iff.mpr (by decide),
      hsum_all, Nat.floor_eq_iff (by norm_num [w])]
    norm_num [w]
  have hfl2 : floorPRBCount 10 (continuousCliqueAlloc C (4 / 5) ε w) 2 = 2 := by
    rw [floorPRBCount_def, continuousCliqueAlloc_def, ite_eq_left_iff.mpr (by decide),
      hsum_all, Nat.floor_eq_iff (by norm_num [w])]
    norm_num [w]
  have helig : tbMinEligible C 10 (4 / 5) ε w tbSize minTB = (· != 2) := by
    ext i; fin_cases i
    · rw [Fin.zero_eta, tbMinEligible_def, hfl0]; decide
    · rw [Fin.mk_one, tbMinEligible_def, hfl1]; decide
    · dsimp; rw [tbMinEligible_def, hfl2]; decide
  obtain ⟨-, -, -, hpInt_raw⟩ := witness_survivor_values
  have hpInt_eq : integerPRBCountOfTBMin C 10 (4 / 5) ε w tbSize minTB = ![5, 3, 0] := by
    rw [integerPRBCountOfTBMin_def, helig]
    exact hpInt_raw
  have hp0 : integerPRBCountOfTBMin C 10 (4 / 5) ε w tbSize minTB 0 = 5 := by
    rw [hpInt_eq]; rfl
  have hp1 : integerPRBCountOfTBMin C 10 (4 / 5) ε w tbSize minTB 1 = 3 := by
    rw [hpInt_eq]; rfl
  have hp2 : integerPRBCountOfTBMin C 10 (4 / 5) ε w tbSize minTB 2 = 0 := by
    rw [hpInt_eq]; rfl
  have htb_surv : ∀ i ∈ survivingClique C (tbMinEligible C 10 (4 / 5) ε w tbSize minTB),
      minTB i ≤ tbSize i (integerPRBCountOfTBMin C 10 (4 / 5) ε w tbSize minTB i) := by
    intro i hi
    rw [helig] at hi
    fin_cases i
    · rw [Fin.zero_eta, hp0]; decide
    · rw [Fin.mk_one, hp1]; decide
    · exfalso; revert hi; decide
  have hfeas : IsCliqueFeasible C (4 / 5)
      (integerPRBFractionOfTBMin C 10 (4 / 5) ε w tbSize minTB) :=
    isCliqueFeasible_integerPRBFractionOfTBMin C (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [ε]) (fun j _ ↦ by fin_cases j <;> simp [w] <;> norm_num) tbSize minTB
  have hsum_eq : ∑ i ∈ C, integerPRBFractionOfTBMin C 10 (4 / 5) ε w tbSize minTB i = 4 / 5 := by
    simp only [integerPRBFractionOfTBMin_apply, ← Finset.sum_div, ← Nat.cast_sum]
    have hsum_cnt :
        ∑ i ∈ C, integerPRBCountOfTBMin C 10 (4 / 5) ε w tbSize minTB i = 8 := by
      simp [C, Fin.sum_univ_three, hp0, hp1, hp2]
    rw [hsum_cnt]; norm_num
  have hne_cont : integerPRBFractionOfTBMin C 10 (4 / 5) ε w tbSize minTB ≠
      floorPRBFraction 10 (continuousCliqueAlloc C (4 / 5) ε w) := fun heq ↦ by
    have h2 := congr_fun heq 2
    change (integerPRBCountOfTBMin C 10 (4 / 5) ε w tbSize minTB 2 : ℝ) / (10 : ℕ) =
      floorPRBFraction 10 (continuousCliqueAlloc C (4 / 5) ε w) 2 at h2
    rw [hp2, floorPRBFraction_def, hfl2] at h2; norm_num at h2
  exact ⟨helig, hp0, hp1, hp2, htb_surv, hfeas, hsum_eq, hne_cont⟩

end

end

end Papers.arxiv_2510_11291
