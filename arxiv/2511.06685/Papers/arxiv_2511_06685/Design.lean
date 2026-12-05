module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Jia, Peter Frazier, Nathan Kallus,
   Christina Lee Yu, "Experimentation Under Non-stationary Interference", arXiv:2511.06685 (v1),
   https://arxiv.org/abs/2511.06685. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2511_06685.Defs

/-!
# Vertical Designs, Horvitz--Thompson Estimators, Cluster Degree, and Last Interaction Time

Cluster-randomized vertical designs, metric-induced interference graphs, region-based vertical
designs, truncated exposure mappings and probabilities, inverse-probability Horvitz--Thompson
estimators, clustering-induced graphs, cluster degrees, and last interaction times for Su Jia,
Peter Frazier, Nathan Kallus, and Christina Lee Yu, *"Experimentation Under Non-stationary
Interference"* (`arXiv:2511.06685v1`).

## Main declarations

* `Papers.arxiv_2511_06685.VerticalDesign`, `Papers.arxiv_2511_06685.VerticalDesign.design`,
  `Papers.arxiv_2511_06685.metricInterferenceGraph`,
  `Papers.arxiv_2511_06685.IsRegionBasedPartition`,
  `Papers.arxiv_2511_06685.VerticalDesign.IsRegionBased`: vertical cluster-randomized designs,
  metric-induced interference graphs, and region-based vertical designs.
* `Papers.arxiv_2511_06685.exposureEvent`, `Papers.arxiv_2511_06685.exposureIndicator`,
  `Papers.arxiv_2511_06685.exposureProb`, `Papers.arxiv_2511_06685.htUnitOutcome`,
  `Papers.arxiv_2511_06685.htTerm`, `Papers.arxiv_2511_06685.htEstimator`: truncated exposure
  mappings, exposure probabilities, and Horvitz--Thompson estimators.
* `Papers.arxiv_2511_06685.cigRel`, `Papers.arxiv_2511_06685.cigGraph`,
  `Papers.arxiv_2511_06685.clusterDegree`, `Papers.arxiv_2511_06685.avgClusterDegree`,
  `Papers.arxiv_2511_06685.maxClusterDegree`, `Papers.arxiv_2511_06685.lastInteractionTime`:
  clustering-induced graphs, cluster degrees ($\mathrm{CD}_k(i)$, $\overline{\mathrm{CD}}$,
  $\mathrm{CD}_{\max}$), and last interaction time $\uptau^\star(i, i'; t)$.

## Source correspondence

* `_main.tex` (`arXiv:2511.06685v1`):
  - Section 3.1 (Definitions *"Vertical Design"*, *"Exposure Mapping"*, and *"Horvitz-Thompson
    Estimator"*): `VerticalDesign`, `VerticalDesign.design`, `exposureEvent`, `exposureIndicator`,
    `exposureProb`, `VerticalDesign.exposureProb_true_eq_false`,
    `VerticalDesign.exposureProb_eq_half_pow`, `VerticalDesign.exposureProb_pos`,
    `htUnitOutcome`, `htTerm`, `htEstimator`.
  - Section 3.2 (Definition *"Clustering-Induced Graph"*): `cigRel`, `cigGraph`, `clusterDegree`,
    `one_le_clusterDegree`, `clusterDegree_eq_one_of_bot`, `avgClusterDegree`, `maxClusterDegree`.
  - Section 3.3 (Metric-induced interference & Definition *"Region-based Vertical Design"*):
    `metricInterferenceGraph`, `mem_neighborhood_metricInterferenceGraph_iff`,
    `IsRegionBasedPartition`, `VerticalDesign.IsRegionBased`.
  - Section 4.1 (Definition *"Last Interaction Time"*): `lastInteractionTime`,
    `lastInteractionTime_self`, `lastInteractionTime_le_add_blockLen`,
    `not_cigRel_of_lastInteractionTime_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2511_06685

/-! ### Section 1: Vertical Designs, Exposure Mappings, and Horvitz--Thompson Estimator -/

/-- A **vertical randomized experimental design** over `N` individuals and horizon `T` with uniform
time-block length `ℓ` (`0 < ℓ` and `ℓ ∣ T`). -/
@[ext] structure VerticalDesign (N T ℓ : ℕ) where
  /-- Positivity of the uniform time-block length `ℓ > 0`. -/
  blockLen_pos : 0 < ℓ
  /-- Exact divisibility of the horizon `T` into `T / ℓ` uniform time blocks. -/
  blockLen_dvd : ℓ ∣ T
  /-- Spatial partition $\Pi_k$ of `[N]` for each time block `k : Fin (T / ℓ)`. -/
  partition : Fin (T / ℓ) → Finpartition (univ : Finset (Fin N))

section VerticalDesignAPI

variable {N T ℓ : ℕ}

/-- Number of time blocks `T / ℓ` in a vertical design. -/
def VerticalDesign.numBlocks (_ : VerticalDesign N T ℓ) : ℕ := T / ℓ
theorem VerticalDesign.numBlocks_def (V : VerticalDesign N T ℓ) : V.numBlocks = T / ℓ := rfl

/-- Index `⟨t.val / ℓ, ...⟩ : Fin (T / ℓ)` of the time block containing round `t : Fin T`. -/
def VerticalDesign.timeBlockIndex (V : VerticalDesign N T ℓ) (t : Fin T) : Fin (T / ℓ) :=
  ⟨t.val / ℓ, Nat.div_lt_of_lt_mul <| by
    rw [mul_comm, Nat.div_mul_cancel V.blockLen_dvd]; exact t.isLt⟩
@[simp, grind =] theorem VerticalDesign.val_timeBlockIndex (V : VerticalDesign N T ℓ) (t : Fin T) :
    (V.timeBlockIndex t).val = t.val / ℓ := rfl

/-- Starting round `k.val * ℓ : Fin T` of the `k`-th time block $[k\ell, (k + 1)\ell)$. -/
def VerticalDesign.blockStart (V : VerticalDesign N T ℓ) (k : Fin (T / ℓ)) : Fin T :=
  ⟨k.val * ℓ, ((Nat.mul_lt_mul_right V.blockLen_pos).mpr k.isLt).trans_eq
    (Nat.div_mul_cancel V.blockLen_dvd)⟩
@[simp, grind =] theorem VerticalDesign.val_blockStart (V : VerticalDesign N T ℓ)
    (k : Fin (T / ℓ)) : (V.blockStart k).val = k.val * ℓ := rfl

/-- The `k`-th time block $\{t \in [T] : \lfloor t / \ell \rfloor = k\}$. -/
def VerticalDesign.timeBlock (V : VerticalDesign N T ℓ) (k : Fin (T / ℓ)) : Finset (Fin T) :=
  univ.filter fun t ↦ V.timeBlockIndex t = k
theorem VerticalDesign.timeBlock_def (V : VerticalDesign N T ℓ) (k : Fin (T / ℓ)) :
    V.timeBlock k = univ.filter fun t ↦ V.timeBlockIndex t = k := rfl
@[simp, grind =] theorem VerticalDesign.mem_timeBlock_iff (V : VerticalDesign N T ℓ)
    {k : Fin (T / ℓ)} {t : Fin T} : t ∈ V.timeBlock k ↔ V.timeBlockIndex t = k := by
  simp [VerticalDesign.timeBlock]

/-- Arithmetic characterization: `t ∈ V.timeBlock k ↔ k.val * ℓ ≤ t.val ∧ t.val < (k.val + 1) * ℓ`.
-/
theorem VerticalDesign.mem_timeBlock_iff_Ico (V : VerticalDesign N T ℓ) {k : Fin (T / ℓ)}
    {t : Fin T} : t ∈ V.timeBlock k ↔ k.val * ℓ ≤ t.val ∧ t.val < (k.val + 1) * ℓ := by
  rw [V.mem_timeBlock_iff, Fin.ext_iff, V.val_timeBlockIndex]
  have hpos := V.blockLen_pos
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ le_antisymm
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr h2)) ((Nat.le_div_iff_mul_le hpos).mpr h1)⟩
  have h1 := Nat.div_mul_le_self t.val ℓ
  have h2 : t.val < (t.val / ℓ + 1) * ℓ := by
    have hmod := Nat.div_add_mod t.val ℓ; have hlt := Nat.mod_lt t.val hpos; nlinarith
  rw [h] at h1 h2; exact ⟨h1, h2⟩

/-- Every round `t` belongs to `V.timeBlock (V.timeBlockIndex t)`. -/
theorem VerticalDesign.mem_timeBlock_timeBlockIndex (V : VerticalDesign N T ℓ) (t : Fin T) :
    t ∈ V.timeBlock (V.timeBlockIndex t) := V.mem_timeBlock_iff.mpr rfl

/-- The starting round `V.blockStart k` belongs to `V.timeBlock k`. -/
theorem VerticalDesign.blockStart_mem_timeBlock (V : VerticalDesign N T ℓ)
    (k : Fin (T / ℓ)) : V.blockStart k ∈ V.timeBlock k := by
  rw [V.mem_timeBlock_iff_Ico, V.val_blockStart]
  have hpos := V.blockLen_pos; exact ⟨le_rfl, by nlinarith⟩

/-- Unique spatial block $B \in \Pi_k$ containing individual `i` in time block `k`. -/
def VerticalDesign.spatialBlockOf (V : VerticalDesign N T ℓ) (k : Fin (T / ℓ)) (i : Fin N) :
    Finset (Fin N) := (V.partition k).part i

theorem VerticalDesign.spatialBlockOf_def (V : VerticalDesign N T ℓ) (k : Fin (T / ℓ))
    (i : Fin N) : V.spatialBlockOf k i = (V.partition k).part i := rfl

/-- `V.spatialBlockOf k i` belongs to `(V.partition k).parts`. -/
@[simp] theorem VerticalDesign.spatialBlockOf_mem_parts (V : VerticalDesign N T ℓ)
    (k : Fin (T / ℓ)) (i : Fin N) : V.spatialBlockOf k i ∈ (V.partition k).parts :=
  (V.partition k).part_mem.mpr (mem_univ i)

/-- Every individual `i` belongs to its own spatial block `V.spatialBlockOf k i`. -/
@[simp] theorem VerticalDesign.mem_spatialBlockOf_self (V : VerticalDesign N T ℓ)
    (k : Fin (T / ℓ)) (i : Fin N) : i ∈ V.spatialBlockOf k i :=
  (V.partition k).mem_part (mem_univ i)

/-- Uniqueness characterization of `V.spatialBlockOf k i` among parts `B ∈ (V.partition k).parts`.
-/
theorem VerticalDesign.spatialBlockOf_eq_iff_mem (V : VerticalDesign N T ℓ) {k : Fin (T / ℓ)}
    {i : Fin N} {B : Finset (Fin N)} (hB : B ∈ (V.partition k).parts) :
    V.spatialBlockOf k i = B ↔ i ∈ B := (V.partition k).part_eq_iff_mem hB

/-- Two individuals share a spatial block in `V.partition k` iff one lies in the other's block. -/
theorem VerticalDesign.mem_spatialBlockOf_iff (V : VerticalDesign N T ℓ) {k : Fin (T / ℓ)}
    {i j : Fin N} : i ∈ V.spatialBlockOf k j ↔ V.spatialBlockOf k i = V.spatialBlockOf k j :=
  (V.partition k).mem_part_iff_part_eq_part (mem_univ i) (mem_univ j)

/-- Type of spatio-temporal clusters `(k, B)` of a vertical design `V`. -/
abbrev VerticalDesign.Cluster (V : VerticalDesign N T ℓ) : Type :=
  Σ k : Fin (T / ℓ), ↥(V.partition k).parts

/-- Spatio-temporal cluster `C[i, t]` containing individual `i` at round `t`. -/
def VerticalDesign.clusterOf (V : VerticalDesign N T ℓ) (i : Fin N) (t : Fin T) : V.Cluster :=
  ⟨V.timeBlockIndex t, ⟨V.spatialBlockOf (V.timeBlockIndex t) i, V.spatialBlockOf_mem_parts _ _⟩⟩
theorem VerticalDesign.clusterOf_def (V : VerticalDesign N T ℓ) (i : Fin N) (t : Fin T) :
    V.clusterOf i t = ⟨V.timeBlockIndex t,
      ⟨V.spatialBlockOf (V.timeBlockIndex t) i, V.spatialBlockOf_mem_parts _ _⟩⟩ := rfl

/-- Deterministic map lifting cluster-level arm assignments `z : V.Cluster → Bool` to `W`. -/
def VerticalDesign.clusterAssign (V : VerticalDesign N T ℓ) (z : V.Cluster → Bool) :
    TreatmentMatrix N T := fun i t ↦ z (V.clusterOf i t)
theorem VerticalDesign.clusterAssign_def (V : VerticalDesign N T ℓ) (z : V.Cluster → Bool) :
    V.clusterAssign z = fun i t ↦ z (V.clusterOf i t) := rfl
@[simp, grind =] theorem VerticalDesign.clusterAssign_apply (V : VerticalDesign N T ℓ)
    (z : V.Cluster → Bool) (i : Fin N) (t : Fin T) :
    V.clusterAssign z i t = z (V.clusterOf i t) := rfl

/-- Fair `Ber(1/2)` probability measure on `Bool`. -/
def fairBernoulli : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
theorem fairBernoulli_def : fairBernoulli = bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := rfl
/-- `fairBernoulli` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairBernoulli : IsProbabilityMeasure fairBernoulli := by
  rw [fairBernoulli_def]; infer_instance
@[simp] theorem fairBernoulli_real_singleton (a : Bool) : fairBernoulli.real {a} = 1 / 2 := by
  rw [fairBernoulli_def]
  cases a
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by decide) (Set.mem_singleton false)]; norm_num
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (Set.mem_singleton true) (by decide)]
@[simp] theorem fairBernoulli_singleton (a : Bool) :
    fairBernoulli {a} = ENNReal.ofReal (1 / 2) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top fairBernoulli {a}), ← Measure.real,
    fairBernoulli_real_singleton]

/-- Randomized treatment-assignment distribution $\mathcal{D}_V$ of a vertical design `V`. -/
def VerticalDesign.design (V : VerticalDesign N T ℓ) : Measure (TreatmentMatrix N T) :=
  (Measure.pi fun _ : V.Cluster ↦ fairBernoulli).map V.clusterAssign
theorem VerticalDesign.design_def (V : VerticalDesign N T ℓ) :
    V.design = (Measure.pi fun _ : V.Cluster ↦ fairBernoulli).map V.clusterAssign := rfl
/-- `V.design` is a probability measure on `TreatmentMatrix N T`. -/
instance VerticalDesign.instIsProbabilityMeasureDesign (V : VerticalDesign N T ℓ) :
    IsProbabilityMeasure V.design := by rw [VerticalDesign.design_def]; infer_instance

/-- **Metric-induced interference graph** at round `t`: `i ≠ j` and `dist (x t i) (x t j) ≤ κ`. -/
def metricInterferenceGraph {N T : ℕ} {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    (x : Fin T → Fin N → 𝒳) (κ : ℝ) (t : Fin T) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ dist (x t i) (x t j) ≤ κ
  symm := ⟨fun i j h ↦ ⟨h.1.symm, dist_comm (x t i) (x t j) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
@[simp, grind =] theorem metricInterferenceGraph_adj {N T : ℕ} {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    (x : Fin T → Fin N → 𝒳) (κ : ℝ) (t : Fin T) (i j : Fin N) :
    (metricInterferenceGraph x κ t).Adj i j ↔ i ≠ j ∧ dist (x t i) (x t j) ≤ κ := Iff.rfl

/-- Closed neighborhood membership in `metricInterferenceGraph x κ t` for `0 ≤ κ`. -/
theorem mem_neighborhood_metricInterferenceGraph_iff {N T : ℕ} {𝒳 : Type*} [PseudoMetricSpace 𝒳]
    (x : Fin T → Fin N → 𝒳) {κ : ℝ} (hκ : 0 ≤ κ) (t : Fin T) (i j : Fin N) :
    j ∈ neighborhood (metricInterferenceGraph x κ) t i ↔ dist (x t i) (x t j) ≤ κ := by
  rw [mem_neighborhood_iff, metricInterferenceGraph_adj]
  rcases eq_or_ne j i with rfl | hne
  · simp [hκ]
  · simp [hne, hne.symm]

/-- A spatial partition `P` of `[N]` is **region-based** at round `t` with respect to `x`. -/
def IsRegionBasedPartition {N T : ℕ} {𝒳 : Type*} (x : Fin T → Fin N → 𝒳) (t : Fin T)
    (P : Finpartition (univ : Finset (Fin N))) : Prop :=
  ∃ R : Setoid 𝒳, ∀ i j : Fin N, i ∈ P.part j ↔ R.r (x t i) (x t j)
theorem isRegionBasedPartition_def {N T : ℕ} {𝒳 : Type*} (x : Fin T → Fin N → 𝒳) (t : Fin T)
    (P : Finpartition (univ : Finset (Fin N))) : IsRegionBasedPartition x t P =
      (∃ R : Setoid 𝒳, ∀ i j : Fin N, i ∈ P.part j ↔ R.r (x t i) (x t j)) := rfl
@[simp, grind =] theorem isRegionBasedPartition_iff {N T : ℕ} {𝒳 : Type*} {x : Fin T → Fin N → 𝒳}
    {t : Fin T} {P : Finpartition (univ : Finset (Fin N))} :
    IsRegionBasedPartition x t P ↔
      ∃ R : Setoid 𝒳, ∀ i j : Fin N, i ∈ P.part j ↔ R.r (x t i) (x t j) := Iff.rfl

/-- A vertical design `V` is **region-based** with respect to location trajectories `x` if every
block partition `V.partition k` is region-based at `V.blockStart k`. -/
def VerticalDesign.IsRegionBased {𝒳 : Type*} (V : VerticalDesign N T ℓ)
    (x : Fin T → Fin N → 𝒳) : Prop :=
  ∀ k : Fin (T / ℓ), IsRegionBasedPartition x (V.blockStart k) (V.partition k)
theorem VerticalDesign.isRegionBased_def {𝒳 : Type*} (V : VerticalDesign N T ℓ)
    (x : Fin T → Fin N → 𝒳) : V.IsRegionBased x =
      ∀ k : Fin (T / ℓ), IsRegionBasedPartition x (V.blockStart k) (V.partition k) := rfl
@[simp, grind =] theorem VerticalDesign.isRegionBased_iff {𝒳 : Type*} {V : VerticalDesign N T ℓ}
    {x : Fin T → Fin N → 𝒳} : V.IsRegionBased x ↔
      ∀ k : Fin (T / ℓ), IsRegionBasedPartition x (V.blockStart k) (V.partition k) := Iff.rfl

end VerticalDesignAPI

section ExposureAndHT

variable {N T : ℕ} {S : Type*} [MeasurableSpace S]

/-- Truncated exposure event $\{w : \forall (j, \tau) \in \mathcal{N}^r(i, t),\; w_{j\tau} = a\}$.
-/
def exposureEvent (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool) :
    Set (TreatmentMatrix N T) := {w | ∀ p ∈ stNeighborhood G r i t, w p.1 p.2 = a}
theorem exposureEvent_def (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) (i : Fin N) (t : Fin T)
    (a : Bool) : exposureEvent G r i t a = {w | ∀ p ∈ stNeighborhood G r i t, w p.1 p.2 = a} := rfl
@[simp, grind =] theorem mem_exposureEvent_iff {G : Fin T → SimpleGraph (Fin N)} {r : ℕ}
    {i : Fin N} {t : Fin T} {a : Bool} {w : TreatmentMatrix N T} :
    w ∈ exposureEvent G r i t a ↔ ∀ p ∈ stNeighborhood G r i t, w p.1 p.2 = a := Iff.rfl

/-- Truncated **exposure mapping** indicator
$X_{ita}^r(w) = \mathbf{1}(w_{\mathcal{N}^r(i, t)} \equiv a \cdot {\bf 1})$. -/
def exposureIndicator (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) (i : Fin N) (t : Fin T)
    (a : Bool) (w : TreatmentMatrix N T) : ℝ := by
  classical exact if ∀ p ∈ stNeighborhood G r i t, w p.1 p.2 = a then 1 else 0
theorem exposureIndicator_def (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) (i : Fin N) (t : Fin T)
    (a : Bool) (w : TreatmentMatrix N T) :
    exposureIndicator G r i t a w = (exposureEvent G r i t a).indicator (fun _ ↦ (1 : ℝ)) w := by
  classical simp [exposureIndicator, exposureEvent, Set.indicator]
@[simp] theorem exposureIndicator_of_mem {G : Fin T → SimpleGraph (Fin N)} {r : ℕ} {i : Fin N}
    {t : Fin T} {a : Bool} {w : TreatmentMatrix N T} (hw : w ∈ exposureEvent G r i t a) :
    exposureIndicator G r i t a w = 1 := by rw [exposureIndicator_def, Set.indicator_of_mem hw]
@[simp] theorem exposureIndicator_of_notMem {G : Fin T → SimpleGraph (Fin N)} {r : ℕ} {i : Fin N}
    {t : Fin T} {a : Bool} {w : TreatmentMatrix N T} (hw : w ∉ exposureEvent G r i t a) :
    exposureIndicator G r i t a w = 0 := by rw [exposureIndicator_def, Set.indicator_of_notMem hw]
/-- `exposureIndicator G r i t a w` always lies in `[0, 1]`. -/
theorem exposureIndicator_mem_Icc (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) (i : Fin N)
    (t : Fin T) (a : Bool) (w : TreatmentMatrix N T) :
    exposureIndicator G r i t a w ∈ Set.Icc (0 : ℝ) 1 := by
  classical unfold exposureIndicator; split_ifs <;> simp
/-- `exposureIndicator G r i t a w` squared equals itself (`X^2 = X`). -/
@[simp] theorem sq_exposureIndicator (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) (i : Fin N)
    (t : Fin T) (a : Bool) (w : TreatmentMatrix N T) :
    exposureIndicator G r i t a w ^ 2 = exposureIndicator G r i t a w := by
  classical unfold exposureIndicator; split_ifs <;> norm_num

/-- **Exposure probability** $p_{ita}^r = \mathbb{P}_{W \sim \mathcal{D}}[X_{ita}^r(W) = 1]$. -/
def exposureProb (G : Fin T → SimpleGraph (Fin N)) (D : Measure (TreatmentMatrix N T))
    (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool) : ℝ := D.real (exposureEvent G r i t a)
theorem exposureProb_def (G : Fin T → SimpleGraph (Fin N)) (D : Measure (TreatmentMatrix N T))
    (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool) :
    exposureProb G D r i t a = D.real (exposureEvent G r i t a) := rfl
/-- Nonnegativity of `exposureProb`. -/
@[simp] theorem exposureProb_nonneg (G : Fin T → SimpleGraph (Fin N))
    (D : Measure (TreatmentMatrix N T)) (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool) :
    0 ≤ exposureProb G D r i t a := measureReal_nonneg

/-- Under any vertical design `V`, $p_{it1}^r = p_{it0}^r$. -/
theorem VerticalDesign.exposureProb_true_eq_false {ℓ : ℕ} (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) (i : Fin N) (t : Fin T) :
    exposureProb G V.design r i t true = exposureProb G V.design r i t false := by
  have hflip_one : fairBernoulli.map Bool.not = fairBernoulli := by
    rw [fairBernoulli_def, map_bernoulliMeasure true false Bool.not ⟨1 / 2, by norm_num⟩]
    change bernoulliMeasure false true ⟨1 / 2, by norm_num⟩ =
      bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    refine eq_bernoulliMeasure (fun _ hu ht hf ↦ bernoulliMeasure_apply_of_mem_of_mem _ hu hf ht)
      (fun _ hu ht hf ↦ ?_) (fun _ hu ht hf ↦ ?_)
      (fun _ hu ht hf ↦ bernoulliMeasure_apply_of_notMem_of_notMem _ hu hf ht) <;>
      [rw [bernoulliMeasure_apply_of_notMem_of_mem _ hu hf ht];
        rw [bernoulliMeasure_apply_of_mem_of_notMem _ hu hf ht]] <;>
      (congr 1; ext; norm_num [unitInterval.symm])
  have hflip_pi : (Measure.pi fun _ : V.Cluster ↦ fairBernoulli).map (fun z c ↦ !(z c)) =
      Measure.pi fun _ : V.Cluster ↦ fairBernoulli :=
    (measurePreserving_pi _ _ fun _ ↦ ⟨measurable_of_countable _, hflip_one⟩).map_eq
  rw [exposureProb_def, exposureProb_def, VerticalDesign.design_def,
    map_measureReal_apply (measurable_of_countable _)
      (DiscreteMeasurableSpace.forall_measurableSet _),
    map_measureReal_apply (measurable_of_countable _)
      (DiscreteMeasurableSpace.forall_measurableSet _)]
  nth_rw 1 [← hflip_pi]
  rw [map_measureReal_apply (measurable_of_countable _)
    (DiscreteMeasurableSpace.forall_measurableSet _)]
  congr 1; ext z; simp [exposureEvent]

/-- Exact formula $p_{ita}^r = (1 / 2)^{|\mathcal{C}^r(i, t)|}$ under a vertical design. -/
theorem VerticalDesign.exposureProb_eq_half_pow {ℓ : ℕ} (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool) :
    exposureProb G V.design r i t a =
      (1 / 2 : ℝ) ^ ((stNeighborhood G r i t).image fun p ↦ V.clusterOf p.1 p.2).card := by
  classical
  set S : Finset V.Cluster := (stNeighborhood G r i t).image fun p ↦ V.clusterOf p.1 p.2
  rw [exposureProb_def, VerticalDesign.design_def,
    map_measureReal_apply (measurable_of_countable _)
      (DiscreteMeasurableSpace.forall_measurableSet _)]
  have hpre : V.clusterAssign ⁻¹' exposureEvent G r i t a =
      (S : Set V.Cluster).pi fun _ ↦ {a} := by
    ext z
    simp only [Set.mem_preimage, mem_exposureEvent_iff, VerticalDesign.clusterAssign_apply,
      Set.mem_pi, mem_coe, S, mem_image, Prod.exists, Set.mem_singleton_iff]
    exact ⟨fun h c ⟨j, τ, hjτ, hc⟩ ↦ hc ▸ h (j, τ) hjτ,
      fun h ⟨j, τ⟩ hjτ ↦ h (V.clusterOf j τ) ⟨j, τ, hjτ, rfl⟩⟩
  rw [hpre, Measure.real, Measure.pi_pi_finset]; simp [S]

/-- Strict positivity $p_{ita}^r > 0$ of every exposure probability under any vertical design `V`.
-/
theorem VerticalDesign.exposureProb_pos {ℓ : ℕ} (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool) :
    0 < exposureProb G V.design r i t a := by rw [V.exposureProb_eq_half_pow]; positivity

/-- Inverse-probability weighted arm outcome
$\widehat{Y}_{ita}^r(\omega) = \frac{X_{ita}^r(W(\omega))}{p_{ita}^r} Y_{it}(\omega)$. -/
def htUnitOutcome (M : InterferenceModel N T S) (D : Measure (TreatmentMatrix N T))
    (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool) (ω : SampleSpace N T S) : ℝ :=
  (exposureIndicator M.graph r i t a ω.1 / exposureProb M.graph D r i t a) * M.outcome i t ω
theorem htUnitOutcome_def (M : InterferenceModel N T S) (D : Measure (TreatmentMatrix N T))
    (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool) : htUnitOutcome M D r i t a = fun ω ↦
      (exposureIndicator M.graph r i t a ω.1 / exposureProb M.graph D r i t a) *
        M.outcome i t ω := rfl
@[simp, grind =] theorem htUnitOutcome_apply (M : InterferenceModel N T S)
    (D : Measure (TreatmentMatrix N T)) (r : ℕ) (i : Fin N) (t : Fin T) (a : Bool)
    (ω : SampleSpace N T S) : htUnitOutcome M D r i t a ω =
      (exposureIndicator M.graph r i t a ω.1 / exposureProb M.graph D r i t a) *
        M.outcome i t ω := rfl

/-- Individual **Horvitz--Thompson term**
$\widehat{\Delta}_{it}^r = \widehat{Y}_{it1}^r - \widehat{Y}_{it0}^r$. -/
def htTerm (M : InterferenceModel N T S) (D : Measure (TreatmentMatrix N T))
    (r : ℕ) (i : Fin N) (t : Fin T) (ω : SampleSpace N T S) : ℝ :=
  htUnitOutcome M D r i t true ω - htUnitOutcome M D r i t false ω
theorem htTerm_def (M : InterferenceModel N T S) (D : Measure (TreatmentMatrix N T))
    (r : ℕ) (i : Fin N) (t : Fin T) : htTerm M D r i t = fun ω ↦
      htUnitOutcome M D r i t true ω - htUnitOutcome M D r i t false ω := rfl
@[simp, grind =] theorem htTerm_apply (M : InterferenceModel N T S)
    (D : Measure (TreatmentMatrix N T)) (r : ℕ) (i : Fin N) (t : Fin T) (ω : SampleSpace N T S) :
    htTerm M D r i t ω = htUnitOutcome M D r i t true ω - htUnitOutcome M D r i t false ω := rfl

/-- Truncated **Horvitz--Thompson estimator**
$\widehat{\Delta}^r = \frac{1}{NT} \sum_{i \in [N]} \sum_{t \in [T]} \widehat{\Delta}_{it}^r$. -/
def htEstimator (M : InterferenceModel N T S) (D : Measure (TreatmentMatrix N T))
    (r : ℕ) (ω : SampleSpace N T S) : ℝ :=
  (1 / ((N : ℝ) * (T : ℝ))) * ∑ i : Fin N, ∑ t : Fin T, htTerm M D r i t ω
theorem htEstimator_def (M : InterferenceModel N T S) (D : Measure (TreatmentMatrix N T))
    (r : ℕ) : htEstimator M D r = fun ω ↦
      (1 / ((N : ℝ) * (T : ℝ))) * ∑ i : Fin N, ∑ t : Fin T, htTerm M D r i t ω := rfl
@[simp, grind =] theorem htEstimator_apply (M : InterferenceModel N T S)
    (D : Measure (TreatmentMatrix N T)) (r : ℕ) (ω : SampleSpace N T S) :
    htEstimator M D r ω =
      (1 / ((N : ℝ) * (T : ℝ))) * ∑ i : Fin N, ∑ t : Fin T, htTerm M D r i t ω := rfl

end ExposureAndHT

/-! ### Section 2: Clustering-Induced Graphs, Cluster Degree, and Last Interaction Time -/

section CIGAndLIT

variable {N T ℓ : ℕ}

/-- Reflexive-symmetric **clustering-induced graph relation** $(i, i') \in F_k$ in time block `k`.
-/
def cigRel (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N)) (k : Fin (T / ℓ))
    (i i' : Fin N) : Prop :=
  ∃ B ∈ (V.partition k).parts,
    (∃ τ ∈ V.timeBlock k, ∃ j ∈ neighborhood G τ i, j ∈ B) ∧
      (∃ τ' ∈ V.timeBlock k, ∃ j' ∈ neighborhood G τ' i', j' ∈ B)
theorem cigRel_def (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    (k : Fin (T / ℓ)) (i i' : Fin N) : cigRel V G k i i' = (∃ B ∈ (V.partition k).parts,
      (∃ τ ∈ V.timeBlock k, ∃ j ∈ neighborhood G τ i, j ∈ B) ∧
        (∃ τ' ∈ V.timeBlock k, ∃ j' ∈ neighborhood G τ' i', j' ∈ B)) := rfl
@[simp, grind =] theorem cigRel_iff {V : VerticalDesign N T ℓ} {G : Fin T → SimpleGraph (Fin N)}
    {k : Fin (T / ℓ)} {i i' : Fin N} : cigRel V G k i i' ↔ ∃ B ∈ (V.partition k).parts,
      (∃ τ ∈ V.timeBlock k, ∃ j ∈ neighborhood G τ i, j ∈ B) ∧
        (∃ τ' ∈ V.timeBlock k, ∃ j' ∈ neighborhood G τ' i', j' ∈ B) := Iff.rfl
/-- Reflexivity of `cigRel`: every individual `i` has a self-edge `(i, i) ∈ F_k` in every block. -/
theorem cigRel_refl (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    (k : Fin (T / ℓ)) (i : Fin N) : cigRel V G k i i :=
  ⟨V.spatialBlockOf k i, V.spatialBlockOf_mem_parts k i,
    ⟨V.blockStart k, V.blockStart_mem_timeBlock k, i, mem_neighborhood_self G _ i,
      V.mem_spatialBlockOf_self k i⟩,
    ⟨V.blockStart k, V.blockStart_mem_timeBlock k, i, mem_neighborhood_self G _ i,
      V.mem_spatialBlockOf_self k i⟩⟩
/-- Symmetry of `cigRel`: `(i, i') ∈ F_k → (i', i) ∈ F_k`. -/
theorem cigRel_symm {V : VerticalDesign N T ℓ} {G : Fin T → SimpleGraph (Fin N)}
    {k : Fin (T / ℓ)} {i i' : Fin N} (h : cigRel V G k i i') : cigRel V G k i' i := by
  rcases h with ⟨B, hB, h1, h2⟩; exact ⟨B, hB, h2, h1⟩
/-- Commutativity of `cigRel`. -/
theorem cigRel_comm {V : VerticalDesign N T ℓ} {G : Fin T → SimpleGraph (Fin N)}
    {k : Fin (T / ℓ)} {i i' : Fin N} : cigRel V G k i i' ↔ cigRel V G k i' i :=
  ⟨cigRel_symm, cigRel_symm⟩

/-- Irreflexive `SimpleGraph` underlying the `k`-th clustering-induced graph `H_k` on `i ≠ i'`. -/
def cigGraph (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N)) (k : Fin (T / ℓ)) :
    SimpleGraph (Fin N) where
  Adj i i' := i ≠ i' ∧ cigRel V G k i i'
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, cigRel_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
@[simp, grind =] theorem cigGraph_adj (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    (k : Fin (T / ℓ)) (i i' : Fin N) :
    (cigGraph V G k).Adj i i' ↔ i ≠ i' ∧ cigRel V G k i i' := Iff.rfl

/-- **Cluster degree** $\mathrm{CD}_k(i) = |\{i' \in [N] : (i, i') \in F_k\}|$. -/
def clusterDegree (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    (k : Fin (T / ℓ)) (i : Fin N) : ℕ := by classical exact #{i' : Fin N | cigRel V G k i i'}
theorem clusterDegree_def (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    (k : Fin (T / ℓ)) (i : Fin N) :
    clusterDegree V G k i = ({i' : Fin N | cigRel V G k i i'}).ncard := by
  classical rw [clusterDegree, ← Set.ncard_coe_finset]; congr 1; ext; simp
/-- Because `(i, i) ∈ F_k` always holds, `1 ≤ clusterDegree V G k i` for every `k` and `i`. -/
theorem one_le_clusterDegree (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    (k : Fin (T / ℓ)) (i : Fin N) : 1 ≤ clusterDegree V G k i := by
  classical
  rw [clusterDegree]
  exact Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, cigRel_refl V G k i⟩⟩

/-- When `G τ = ⊥` throughout block `k` and `V.partition k = ⊥` (singleton spatial clusters),
`clusterDegree V G k i = 1`. -/
theorem clusterDegree_eq_one_of_bot (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    (k : Fin (T / ℓ)) (hG : ∀ τ ∈ V.timeBlock k, G τ = ⊥) (hP : V.partition k = ⊥)
    (i : Fin N) : clusterDegree V G k i = 1 := by
  classical
  rw [clusterDegree]
  have hfilter : ({i' : Fin N | cigRel V G k i i'} : Finset (Fin N)) = {i} := by
    ext i'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun ⟨B, hB, ⟨τ, hτ, j, hj, hjB⟩, ⟨τ', hτ', j', hj', hj'B⟩⟩ ↦ ?_,
      fun h ↦ h ▸ cigRel_refl V G k i⟩
    rcases Finpartition.mem_bot_iff.mp (hP ▸ hB) with ⟨u, _, rfl⟩
    rw [mem_singleton] at hjB hj'B
    rw [mem_neighborhood_iff, hG τ hτ] at hj; rw [mem_neighborhood_iff, hG τ' hτ'] at hj'
    rcases hj with rfl | hfalse
    · rcases hj' with rfl | hfalse'
      · exact hj'B.trans hjB.symm
      · exact False.elim hfalse'
    · exact False.elim hfalse
  rw [hfilter, card_singleton]

/-- **Average cluster degree** $\overline{\mathrm{CD}}$. -/
def avgClusterDegree (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N)) : ℝ :=
  (1 / ((N : ℝ) * (T / ℓ : ℕ))) * ∑ i : Fin N, ∑ k : Fin (T / ℓ), (clusterDegree V G k i : ℝ)

theorem avgClusterDegree_def (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N)) :
    avgClusterDegree V G = (1 / ((N : ℝ) * (T / ℓ : ℕ))) *
      ∑ i : Fin N, ∑ k : Fin (T / ℓ), (clusterDegree V G k i : ℝ) := rfl

/-- **Maximum cluster degree** $\mathrm{CD}_{\max}$. -/
def maxClusterDegree (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N)) : ℕ :=
  univ.sup fun p : Fin N × Fin (T / ℓ) ↦ clusterDegree V G p.2 p.1

theorem maxClusterDegree_def (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N)) :
    maxClusterDegree V G = univ.sup fun p : Fin N × Fin (T / ℓ) ↦ clusterDegree V G p.2 p.1 := rfl

/-- Every `clusterDegree V G k i` is bounded above by `maxClusterDegree V G`. -/
theorem clusterDegree_le_maxClusterDegree (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) (k : Fin (T / ℓ)) (i : Fin N) :
    clusterDegree V G k i ≤ maxClusterDegree V G :=
  Finset.le_sup (f := fun p : Fin N × Fin (T / ℓ) ↦ clusterDegree V G p.2 p.1) (mem_univ (i, k))

/-- **Last interaction time** (LIT) $\uptau^\star(i, i'; t) = k^\star \ell$. -/
def lastInteractionTime (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    (i i' : Fin N) (t : Fin T) : ℕ := by
  classical exact ((univ.filter fun k' : Fin (T / ℓ) ↦ k'.val ≤ t.val / ℓ ∧ cigRel V G k' i i').sup
    fun k' ↦ k'.val + 1) * ℓ

theorem lastInteractionTime_def (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    (i i' : Fin N) (t : Fin T) : lastInteractionTime V G i i' t =
      (sSup ((fun k' : Fin (T / ℓ) ↦ k'.val + 1) ''
        {k' : Fin (T / ℓ) | k'.val ≤ t.val / ℓ ∧ cigRel V G k' i i'})) * ℓ := by
  classical
  rw [lastInteractionTime]; congr 1
  set S : Finset (Fin (T / ℓ)) :=
    univ.filter fun k' : Fin (T / ℓ) ↦ k'.val ≤ t.val / ℓ ∧ cigRel V G k' i i'
  have hcoe : (S : Set (Fin (T / ℓ))) =
      {k' : Fin (T / ℓ) | k'.val ≤ t.val / ℓ ∧ cigRel V G k' i i'} := by ext; simp [S]
  rw [← hcoe]
  rcases S.eq_empty_or_nonempty with hS | hne
  · rw [hS]; simp
  · rw [← Finset.sup'_eq_csSup_image S hne, Finset.sup'_eq_sup]

/-- Symmetry of `lastInteractionTime` in `(i, i')`. -/
theorem lastInteractionTime_comm (V : VerticalDesign N T ℓ) (G : Fin T → SimpleGraph (Fin N))
    (i i' : Fin N) (t : Fin T) :
    lastInteractionTime V G i i' t = lastInteractionTime V G i' i t := by
  classical
  simp only [lastInteractionTime, cigRel_comm]

/-- Self-interaction identity: `lastInteractionTime V G i i t = (t.val / ℓ + 1) * ℓ`. -/
@[simp] theorem lastInteractionTime_self (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) (i : Fin N) (t : Fin T) :
    lastInteractionTime V G i i t = (t.val / ℓ + 1) * ℓ := by
  classical
  rw [lastInteractionTime]; congr 1
  refine le_antisymm (Finset.sup_le fun k' hk' ↦ Nat.add_le_add_right (mem_filter.mp hk').2.1 1) ?_
  exact Finset.le_sup (f := fun k' : Fin (T / ℓ) ↦ k'.val + 1)
    (mem_filter.mpr ⟨mem_univ (V.timeBlockIndex t), le_rfl, cigRel_refl V G _ i⟩)

/-- Upper bound `lastInteractionTime V G i i' t ≤ t.val + ℓ`. -/
theorem lastInteractionTime_le_add_blockLen (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) (i i' : Fin N) (t : Fin T) :
    lastInteractionTime V G i i' t ≤ t.val + ℓ := by
  classical
  rw [lastInteractionTime]
  have hsup : (univ.filter fun k' : Fin (T / ℓ) ↦ k'.val ≤ t.val / ℓ ∧ cigRel V G k' i i').sup
      (fun k' ↦ k'.val + 1) ≤ t.val / ℓ + 1 :=
    Finset.sup_le fun k' hk' ↦ Nat.add_le_add_right (mem_filter.mp hk').2.1 1
  calc _ ≤ (t.val / ℓ + 1) * ℓ := Nat.mul_le_mul_right ℓ hsup
    _ = (t.val / ℓ) * ℓ + ℓ := by ring
    _ ≤ t.val + ℓ := Nat.add_le_add_right (Nat.div_mul_le_self t.val ℓ) ℓ

/-- In any block `k'` after `lastInteractionTime V G i i' t` (`lastInteractionTime ≤ k' * ℓ`) up to
`t`'s block (`k' ≤ t.val / ℓ`), `i` and `i'` have no edge in the `k'`-th CIG. -/
theorem not_cigRel_of_lastInteractionTime_le (V : VerticalDesign N T ℓ)
    (G : Fin T → SimpleGraph (Fin N)) {i i' : Fin N} {t : Fin T} {k' : Fin (T / ℓ)}
    (hk' : k'.val ≤ t.val / ℓ) (hlit : lastInteractionTime V G i i' t ≤ k'.val * ℓ) :
    ¬ cigRel V G k' i i' := by
  classical
  intro hrel; rw [lastInteractionTime] at hlit
  have hmem : k' ∈ univ.filter
      (fun k'' : Fin (T / ℓ) ↦ k''.val ≤ t.val / ℓ ∧ cigRel V G k'' i i') :=
    mem_filter.mpr ⟨mem_univ k', hk', hrel⟩
  have hle := Finset.le_sup (f := fun k'' : Fin (T / ℓ) ↦ k''.val + 1) hmem
  have hmul : (k'.val + 1) * ℓ ≤ k'.val * ℓ := (Nat.mul_le_mul_right ℓ hle).trans hlit
  have hpos := V.blockLen_pos; nlinarith

end CIGAndLIT

end Papers.arxiv_2511_06685

end
end
