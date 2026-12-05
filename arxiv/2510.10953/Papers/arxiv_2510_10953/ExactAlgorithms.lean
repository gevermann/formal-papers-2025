module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhu, Xian Yu, Yu-Li Huang,
   "Distributionally Robust Optimization for Chemotherapy Scheduling under Asymmetric and
   Multi-Modal Uncertainty", arXiv:2510.10953, https://arxiv.org/abs/2510.10953. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_10953.ExactSubproblems
public import PaperLib.Combinatorics.Enumerative.Twelvefold

import Mathlib.Topology.Order.Compact

/-!
# Section 3.2 Exact Grouping Partition Enumeration (`arXiv:2510.10953`)

Bell-number set-partition enumeration (`Finpartition`, `Nat.bell`), exact bijection between
`Finpartition (Finset.univ : Finset (Fin L))` and canonical $G = L$ schedules, and global
optimality of exhaustive grouping enumeration for both $\rho = 0$ (`algo:enumerate all groupings`)
and $\rho \ge 0$ (`algo:eq14 algo`) for Zhu, Yu, and Huang (`arXiv:2510.10953`).

## Main declarations

- **Set partitions & Bell counts**: `groupMask`, `card_finpartition_univ`,
  `card_finpartition_three`, `finpartitionOfAssignment`, `parts_finpartitionOfAssignment`,
  `card_parts_finpartitionOfAssignment`, `assignmentOfFinpartition`,
  `assignmentOfFinpartition_spec`.
- **Partition objectives & exact algorithms (`algo:enumerate all groupings`, `algo:eq14 algo`)**:
  `groupBestCost`, `rhoZeroGroupBestCost`, `partitionCost`, `partitionCostRhoZero`,
  `partitionCost_eq_partitionCostRhoZero`, `partitionCost_le_mmaDroObjective`,
  `algo_eq14_enumerate_exact`, `algo_enumerate_rho_zero_exact`.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.2 (`\label{algo:enumerate all groupings}`, `\label{algo:eq14 algo}`,
  lines 857–881, 947, 994–1015): exhaustive enumeration across all `Nat.bell L` set partitions
  with inner group subproblems solved via Algorithms 1 and 3 (`ExactSubproblems`).

## Formalization notes

Algorithms 2 and 4 write a uniform group opening cost $c_g$ in `Cost(P)`, which
corresponds to uniform assignment costs $c_g = c_0$ across groups).
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_10953

/-! ### 1. Set Partitions (`Finpartition`), Bell Numbers, and Exact Grouping Enumeration -/

section GroupingEnumeration

/-- Boolean group-membership mask `fun l ↦ decide (l ∈ S)` for a block `S : Finset (Fin L)`. -/
def groupMask {L : ℕ} (S : Finset (Fin L)) (l : Fin L) : Bool := decide (l ∈ S)

lemma groupMask_def {L : ℕ} (S : Finset (Fin L)) (l : Fin L) :
    groupMask S l = decide (l ∈ S) := by
  unfold groupMask; rfl

@[simp, grind =] lemma groupMask_apply {L : ℕ} (S : Finset (Fin L)) (l : Fin L) :
    groupMask S l = decide (l ∈ S) := groupMask_def S l

/-- Total number of partitions of `L` patient types equals the Bell number `Nat.bell L`
(`algo:enumerate all groupings`). -/
theorem card_finpartition_univ (L : ℕ) :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin L))) = Nat.bell L := by
  rw [Finpartition.card_finpartition, Finset.card_univ, Fintype.card_fin]

/-- For `L = 3` patient types, there are exactly `Nat.bell 3 = 5` grouping partitions. -/
theorem card_finpartition_three :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin 3))) = 5 := by
  rw [card_finpartition_univ, Nat.bell_succ]
  have hIic : Finset.Iic 2 = {0, 1, 2} := Finset.eq_of_veq rfl
  rw [hIic]
  simp [Nat.bell_zero, Nat.bell_one, Nat.bell_two, Nat.choose]

/-- Set partition of `Fin L` induced by any feasible discrete grouping `(x, y)`. -/
noncomputable def finpartitionOfAssignment {L G : ℕ} {x : Fin L → Fin G → Bool} {y : Fin G → Bool}
    (huniq : ∀ l, ∃! g, x l g = true) (hxy : ∀ l g, x l g = true → y g = true)
    (hyx : ∀ g, y g = true → ∃ l, x l g = true) :
    Finpartition (Finset.univ : Finset (Fin L)) :=
  let activeG : Finset (Fin G) := Finset.univ.filter fun g ↦ y g = true
  let fiber : Fin G → Finset (Fin L) := fun g ↦ Finset.univ.filter fun l ↦ x l g = true
  Finpartition.ofExistsUnique (activeG.image fiber)
    (fun _ _ ↦ Finset.subset_univ _)
    (fun l _ ↦ by
      obtain ⟨g, hg, huniq_g⟩ := huniq l
      have hyg : g ∈ activeG := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy l g hg⟩
      refine ⟨fiber g, ⟨Finset.mem_image_of_mem _ hyg,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩, fun S ⟨hS, hlS⟩ ↦ ?_⟩
      obtain ⟨g', _, rfl⟩ := Finset.mem_image.mp hS
      have hlg' : x l g' = true := (Finset.mem_filter.mp hlS).2
      rw [huniq_g g' hlg'])
    (fun hmem ↦ by
      obtain ⟨g, hg, heq⟩ := Finset.mem_image.mp hmem
      obtain ⟨l, hl⟩ := hyx g (Finset.mem_filter.mp hg).2
      have : l ∈ fiber g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
      rw [heq] at this; exact Finset.notMem_empty l this)

theorem parts_finpartitionOfAssignment {L G : ℕ} {x : Fin L → Fin G → Bool} {y : Fin G → Bool}
    (huniq : ∀ l, ∃! g, x l g = true) (hxy : ∀ l g, x l g = true → y g = true)
    (hyx : ∀ g, y g = true → ∃ l, x l g = true) :
    (finpartitionOfAssignment huniq hxy hyx).parts =
      (Finset.univ.filter fun g ↦ y g = true).image
        (fun g ↦ Finset.univ.filter fun l ↦ x l g = true) := by
  unfold finpartitionOfAssignment; rfl

theorem card_parts_finpartitionOfAssignment {L G : ℕ} {x : Fin L → Fin G → Bool} {y : Fin G → Bool}
    (huniq : ∀ l, ∃! g, x l g = true) (hxy : ∀ l g, x l g = true → y g = true)
    (hyx : ∀ g, y g = true → ∃ l, x l g = true) :
    ((finpartitionOfAssignment huniq hxy hyx).parts.card : ℝ) =
      ∑ g : Fin G, boolIndicator (y g) := by
  let activeG : Finset (Fin G) := Finset.univ.filter fun g ↦ y g = true
  let fiber : Fin G → Finset (Fin L) := fun g ↦ Finset.univ.filter fun l ↦ x l g = true
  have hinj : (activeG : Set (Fin G)).InjOn fiber := fun g₁ hg₁ g₂ hg₂ heq ↦ by
    obtain ⟨l, hl₁⟩ := hyx g₁ (Finset.mem_filter.mp hg₁).2
    have hl₂ : l ∈ fiber g₂ := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₁⟩
    exact (huniq l).unique hl₁ (Finset.mem_filter.mp hl₂).2
  rw [parts_finpartitionOfAssignment, Finset.card_image_of_injOn hinj, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  cases hy : y g <;> simp

/-- Feasible `G = L` grouping `(x, y)` induced by a set partition `P` of `Fin L`. -/
noncomputable def assignmentOfFinpartition {L : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin L))) :
    (Fin L → Fin L → Bool) × (Fin L → Bool) :=
  let e := P.parts.equivFin
  let hle : P.parts.card ≤ L := by
    simpa [Finset.card_univ, Fintype.card_fin] using P.card_parts_le_card
  let emb : P.parts → Fin L := fun S ↦ Fin.castLE hle (e S)
  (fun l g ↦ decide (∃ S : P.parts, l ∈ S.1 ∧ emb S = g),
   fun g ↦ decide (∃ S : P.parts, emb S = g))

theorem assignmentOfFinpartition_spec {L : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin L))) :
    let x := (assignmentOfFinpartition P).1
    let y := (assignmentOfFinpartition P).2
    (∀ l, ∃! g, x l g = true) ∧ (∀ l g, x l g = true → y g = true) ∧
      (∀ g, y g = true → ∃ l, x l g = true) ∧
      ((∀ {T : ℝ} {t : Fin L → ℝ}, (∀ g, 0 ≤ t g ∧ t g ≤ T) → IsFeasibleSchedule T x y t)) ∧
      (∑ g : Fin L, boolIndicator (y g) = (P.parts.card : ℝ)) ∧
      ∀ (F : (Fin L → Bool) → ℝ),
        (∀ g, y g = false → F (fun _ ↦ false) = 0) →
        ∑ g : Fin L, F (fun l ↦ x l g) = ∑ S ∈ P.parts, F (groupMask S) := by
  intro x y
  let e := P.parts.equivFin
  let hle : P.parts.card ≤ L := by
    simpa [Finset.card_univ, Fintype.card_fin] using P.card_parts_le_card
  let emb : P.parts → Fin L := fun S ↦ Fin.castLE hle (e S)
  have hemb_inj : Function.Injective emb := (Fin.castLE_injective hle).comp e.injective
  have hx_iff : ∀ l g, x l g = true ↔ ∃ S : P.parts, l ∈ S.1 ∧ emb S = g := fun l g ↦ by
    dsimp only [x, assignmentOfFinpartition]; simp [emb, e]
  have hy_iff : ∀ g, y g = true ↔ ∃ S : P.parts, emb S = g := fun g ↦ by
    dsimp only [y, assignmentOfFinpartition]; simp [emb, e]
  have huniq : ∀ l, ∃! g, x l g = true := fun l ↦ by
    obtain ⟨S, hS, huniq_S⟩ := P.existsUnique_mem (Finset.mem_univ l)
    refine ⟨emb ⟨S, hS.1⟩, (hx_iff l _).mpr ⟨⟨S, hS.1⟩, hS.2, rfl⟩, fun g hg ↦ ?_⟩
    obtain ⟨S', hlS', rfl⟩ := (hx_iff l g).mp hg
    have hS'_eq : S'.1 = S := huniq_S S'.1 ⟨S'.2, hlS'⟩
    exact congrArg emb (Subtype.ext hS'_eq)
  have hxy : ∀ l g, x l g = true → y g = true := fun l g hlg ↦ by
    obtain ⟨S, _, rfl⟩ := (hx_iff l g).mp hlg
    exact (hy_iff _).mpr ⟨S, rfl⟩
  have hyx : ∀ g, y g = true → ∃ l, x l g = true := fun g hg ↦ by
    obtain ⟨S, rfl⟩ := (hy_iff g).mp hg
    obtain ⟨l, hl⟩ := P.nonempty_of_mem_parts S.2
    exact ⟨l, (hx_iff l (emb S)).mpr ⟨S, hl, rfl⟩⟩
  have hsum_y : ∑ g : Fin L, boolIndicator (y g) = (P.parts.card : ℝ) := by
    have hfilt : (Finset.univ.filter fun g : Fin L ↦ y g = true) =
        Finset.univ.image emb := by
      ext g; simp [hy_iff]
    rw [show ∑ g : Fin L, boolIndicator (y g) =
        ∑ g : Fin L, if y g = true then (1 : ℝ) else 0 from Finset.sum_congr rfl fun g _ ↦ by
      cases y g <;> simp]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_coe]
  refine ⟨huniq, hxy, hyx, fun ht ↦ ⟨huniq, hxy, hyx, ht⟩, hsum_y, fun F hF0 ↦ ?_⟩
  have hmask : ∀ S : P.parts, (fun l ↦ x l (emb S)) = groupMask S.1 := fun S ↦ by
    ext l
    by_cases hl : l ∈ S.1
    · rw [groupMask_apply, decide_eq_true hl, (hx_iff l (emb S)).mpr ⟨S, hl, rfl⟩]
    · rw [groupMask_apply, decide_eq_false hl]
      cases hxt : x l (emb S)
      · rfl
      · obtain ⟨S', hl', heq⟩ := (hx_iff l (emb S)).mp hxt
        have := hemb_inj heq
        subst this; exact absurd hl' hl
  have hzero : ∀ g : Fin L, g ∉ Finset.univ.image emb → F (fun l ↦ x l g) = 0 := fun g hg ↦ by
    have hyf : y g = false := by
      cases hyg : y g
      · rfl
      · obtain ⟨S, rfl⟩ := (hy_iff g).mp hyg
        exact absurd (Finset.mem_image_of_mem emb (Finset.mem_univ S)) hg
    have hxf : (fun l ↦ x l g) = fun _ ↦ false := funext fun l ↦ by
      cases hxt : x l g
      · rfl
      · exact absurd (hyf ▸ hxy l g hxt) Bool.false_ne_true
    rw [hxf]; exact hF0 g hyf
  calc ∑ g : Fin L, F (fun l ↦ x l g)
      = ∑ g ∈ Finset.univ.image emb, F (fun l ↦ x l g) :=
        (Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ hzero g hg).symm
    _ = ∑ S : P.parts, F (fun l ↦ x l (emb S)) :=
        Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h
    _ = ∑ S : P.parts, F (groupMask S.1) := Finset.sum_congr rfl fun S _ ↦ by rw [hmask S]
    _ = ∑ S ∈ P.parts, F (groupMask S) := Finset.sum_coe_sort P.parts (fun S ↦ F (groupMask S))

/-- Minimum group cost $\min_{t \in [0, T]} \Omega_g(t)$ for a block `S : Finset (Fin L)`. -/
noncomputable def groupBestCost {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ) (ρ b q T : ℝ)
    (S : Finset (Fin L)) : ℝ :=
  sInf ((fun t ↦ groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (groupMask S l))
    (boolIndicator true) ρ b q t) '' Set.Icc 0 T)

lemma groupBestCost_def {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ) (ρ b q T : ℝ)
    (S : Finset (Fin L)) :
    groupBestCost Ξ m σ s pHat ρ b q T S =
      sInf ((fun t ↦ groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (groupMask S l))
        (boolIndicator true) ρ b q t) '' Set.Icc 0 T) := by
  unfold groupBestCost; rfl

/-- Minimum $\rho = 0$ group cost $\min_{t \in [0, T]} \Pi(t)$ for a block `S : Finset (Fin L)`. -/
noncomputable def rhoZeroGroupBestCost {L : ℕ} (m σ s pHat : Fin L → ℝ) (b q T : ℝ)
    (S : Finset (Fin L)) : ℝ :=
  sInf ((fun t ↦ rhoZeroGroupCost (Set.Ici 0) m σ s pHat (groupMask S) b q t) '' Set.Icc 0 T)

lemma rhoZeroGroupBestCost_def {L : ℕ} (m σ s pHat : Fin L → ℝ) (b q T : ℝ)
    (S : Finset (Fin L)) :
    rhoZeroGroupBestCost m σ s pHat b q T S =
      sInf ((fun t ↦ rhoZeroGroupCost (Set.Ici 0) m σ s pHat (groupMask S) b q t) ''
        Set.Icc 0 T) := by
  unfold rhoZeroGroupBestCost; rfl

/-- Partition objective $c_0 |P| + \frac{1}{|P|} \sum_{S \in P} \min_{t \in [0,T]} \Omega_S(t)$
in `algo:eq14 algo`. -/
noncomputable def partitionCost {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ) (c₀ ρ b q T : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin L))) : ℝ :=
  c₀ * (P.parts.card : ℝ) + (1 / (P.parts.card : ℝ)) *
    ∑ S ∈ P.parts, groupBestCost Ξ m σ s pHat ρ b q T S

lemma partitionCost_def {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ) (c₀ ρ b q T : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin L))) :
    partitionCost Ξ m σ s pHat c₀ ρ b q T P =
      c₀ * (P.parts.card : ℝ) + (1 / (P.parts.card : ℝ)) *
        ∑ S ∈ P.parts, groupBestCost Ξ m σ s pHat ρ b q T S := by
  unfold partitionCost; rfl

/-- Partition objective at $\rho = 0$ in `algo:enumerate all groupings`. -/
noncomputable def partitionCostRhoZero {L : ℕ} (m σ s pHat : Fin L → ℝ) (c₀ b q T : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin L))) : ℝ :=
  c₀ * (P.parts.card : ℝ) + (1 / (P.parts.card : ℝ)) *
    ∑ S ∈ P.parts, rhoZeroGroupBestCost m σ s pHat b q T S

lemma partitionCostRhoZero_def {L : ℕ} (m σ s pHat : Fin L → ℝ) (c₀ b q T : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin L))) :
    partitionCostRhoZero m σ s pHat c₀ b q T P =
      c₀ * (P.parts.card : ℝ) + (1 / (P.parts.card : ℝ)) *
        ∑ S ∈ P.parts, rhoZeroGroupBestCost m σ s pHat b q T S := by
  unfold partitionCostRhoZero; rfl

theorem partitionCost_eq_partitionCostRhoZero {L : ℕ} {m σ s pHat : Fin L → ℝ}
    (hpHat_nn : ∀ l, 0 ≤ pHat l) (hpHat_pos : ∀ l, 0 < pHat l) (c₀ b q T : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin L))) :
    partitionCost (Set.Ici 0) m σ s pHat c₀ 0 b q T P =
      partitionCostRhoZero m σ s pHat c₀ b q T P := by
  rw [partitionCost_def, partitionCostRhoZero_def]
  congr 2
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨l₀, hl₀⟩ := P.nonempty_of_mem_parts hS
  have hsum_pos : 0 < ∑ k : Fin L, boolIndicator (groupMask S k) * pHat k :=
    lt_of_lt_of_le (by simpa [groupMask_apply, hl₀] using hpHat_pos l₀)
      (Finset.single_le_sum (f := fun k ↦ boolIndicator (groupMask S k) * pHat k)
        (fun k _ ↦ mul_nonneg (boolIndicator_nonneg _) (hpHat_nn k)) (Finset.mem_univ l₀))
  rw [groupBestCost_def, rhoZeroGroupBestCost_def]
  congr 1; ext z; simp only [Set.mem_image]
  refine ⟨fun ⟨t, ht, heq⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, heq⟩ ↦ ⟨t, ht, ?_⟩⟩
  · rwa [← groupWorstCaseCost_rho_zero (Set.Ici 0) m σ s hpHat_nn hsum_pos b q t]
  · rwa [groupWorstCaseCost_rho_zero (Set.Ici 0) m σ s hpHat_nn hsum_pos b q t]

private lemma groupWorstCaseCost_inactive_zero {L : ℕ} (Ξ : Set ℝ) (m σ s pHat : Fin L → ℝ)
    (ρ b q t : ℝ) :
    groupWorstCaseCost Ξ m σ s pHat (fun _ ↦ 0) (boolIndicator false) ρ b q t = 0 := by
  rw [groupWorstCaseCost_def]
  have hsub : modeVariationSet pHat (fun _ : Fin L ↦ (0 : ℝ)) (boolIndicator false) ρ =
      {fun _ ↦ 0} := by
    ext p; simp only [mem_modeVariationSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp0, hp_le, _⟩; ext l; exact le_antisymm (hp_le l) (hp0 l)
    · rintro rfl; simp [boolIndicator_apply]
  rw [hsub, Set.image_singleton, csSup_singleton]; simp

/-- Any feasible schedule `(x', y', t')` in arbitrary group dimension `G` induces a partition `P`
with `partitionCost ... P ≤ mmaDroObjective ... x' y' t'`. -/
theorem partitionCost_le_mmaDroObjective {L G : ℕ} {Ξ : Set ℝ} {m σ s pHat : Fin L → ℝ}
    {c₀ ρ b q T : ℝ} (hpHat : ∀ l, 0 ≤ pHat l) (hb : 0 ≤ b) (hq : 0 ≤ q) (hρ : 0 ≤ ρ)
    (hU : ∀ l, (modeAmbiguitySet Ξ (m l) (σ l) (s l)).Nonempty)
    {x' : Fin L → Fin G → Bool} {y' : Fin G → Bool} {t' : Fin G → ℝ}
    (hsched : IsFeasibleSchedule T x' y' t') :
    let P := finpartitionOfAssignment hsched.1 hsched.2.1 hsched.2.2.1
    partitionCost Ξ m σ s pHat c₀ ρ b q T P ≤
      mmaDroObjective Ξ m σ s pHat (fun _ ↦ c₀) ρ b q x' y' t' := by
  intro P
  have hcard := card_parts_finpartitionOfAssignment hsched.1 hsched.2.1 hsched.2.2.1
  let activeG := Finset.univ.filter fun g : Fin G ↦ y' g = true
  let fiber : Fin G → Finset (Fin L) := fun g ↦ Finset.univ.filter fun l ↦ x' l g = true
  have hinj : (activeG : Set (Fin G)).InjOn fiber := fun g₁ hg₁ g₂ hg₂ heq ↦ by
    obtain ⟨l, hl₁⟩ := hsched.2.2.1 g₁ (Finset.mem_filter.mp hg₁).2
    have hl₂ : l ∈ fiber g₂ := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₁⟩
    exact (hsched.1 l).unique hl₁ (Finset.mem_filter.mp hl₂).2
  have hsum_c : ∑ g : Fin G, c₀ * boolIndicator (y' g) = c₀ * (P.parts.card : ℝ) := by
    rw [← Finset.mul_sum, hcard]
  have hpart_le : ∑ S ∈ P.parts, groupBestCost Ξ m σ s pHat ρ b q T S ≤
      ∑ g : Fin G, groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x' l g))
        (boolIndicator (y' g)) ρ b q (t' g) := by
    rw [parts_finpartitionOfAssignment, Finset.sum_image (fun g₁ hg₁ g₂ hg₂ ↦ hinj hg₁ hg₂)]
    have hsplit : ∑ g : Fin G, groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x' l g))
          (boolIndicator (y' g)) ρ b q (t' g) =
        ∑ g ∈ activeG, groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x' l g))
          (boolIndicator true) ρ b q (t' g) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin G))
        (fun g ↦ y' g = true)]
      have hzero : ∑ g ∈ Finset.univ.filter (fun g ↦ ¬y' g = true),
          groupWorstCaseCost Ξ m σ s pHat (fun l ↦ boolIndicator (x' l g))
            (boolIndicator (y' g)) ρ b q (t' g) = 0 := by
        refine Finset.sum_eq_zero fun g hg ↦ ?_
        have hyf : y' g = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hg).2
        have hxf : (fun l ↦ boolIndicator (x' l g)) = fun _ ↦ 0 := funext fun l ↦ by
          cases hxt : x' l g
          · simp
          · exact absurd (hyf ▸ hsched.2.1 l g hxt) Bool.false_ne_true
        rw [hxf, hyf, groupWorstCaseCost_inactive_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [(Finset.mem_filter.mp hg).2]
    rw [hsplit]
    refine Finset.sum_le_sum fun g hg ↦ ?_
    have hyg : y' g = true := (Finset.mem_filter.mp hg).2
    have hmask_eq : (fun l ↦ boolIndicator (groupMask (fiber g) l)) =
        fun l ↦ boolIndicator (x' l g) := funext fun l ↦ by
      simp [fiber, groupMask_apply]
    have hne : (modeVariationSet pHat (fun l ↦ boolIndicator (groupMask (fiber g) l))
        (boolIndicator true) ρ).Nonempty := by
      rw [hmask_eq, ← hyg]
      exact nonempty_modeVariationSet_of_isFeasibleSchedule hsched hpHat hρ g
    have hcont := continuous_groupWorstCaseCost hb hq hne (fun l _ ↦ hU l)
    rw [groupBestCost_def, hmask_eq]
    have hne' : (modeVariationSet pHat (fun l ↦ boolIndicator (x' l g))
        (boolIndicator true) ρ).Nonempty := by
      rw [← hmask_eq]; exact hne
    have hcont' := continuous_groupWorstCaseCost hb hq hne' (fun l _ ↦ hU l)
    have hbdd : BddBelow ((fun t ↦ groupWorstCaseCost Ξ m σ s pHat
        (fun l ↦ boolIndicator (x' l g)) (boolIndicator true) ρ b q t) '' Set.Icc 0 T) := by
      obtain ⟨t_opt, _, ht_min⟩ := isCompact_Icc.exists_isMinOn
        ⟨t' g, hsched.2.2.2 g⟩ hcont'.continuousOn
      exact ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact ht_min ht⟩
    exact csInf_le hbdd (Set.mem_image_of_mem _ (hsched.2.2.2 g))
  have hy_eq : ∑ g : Fin G, boolIndicator (y' g) = (P.parts.card : ℝ) := hcard.symm
  rw [partitionCost_def, mmaDroObjective_def, hsum_c, hy_eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpart_le
    (one_div_nonneg.mpr (Nat.cast_nonneg _)))

/-- **Algorithm 4 (`algo:eq14 algo`, exact grouping enumeration for $\rho \ge 0$)**:
assuming `0 < L`, `0 ≤ ρ, b, q, T`, `∀ l, 0 < pHat l`, and Assumption 1 on every mode,
enumerating all `Nat.bell L` set partitions of `Fin L` yields a feasible `G = L` schedule
`(x^*, y^*, t^*)` whose `mmaDroObjective` attains the global minimum across all feasible schedules
in every group dimension `G'`. -/
theorem algo_eq14_enumerate_exact {L : ℕ} (hL : 0 < L) {m σ s pHat : Fin L → ℝ}
    (hpHat : ∀ l, 0 < pHat l) (hfeas : ∀ l, IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {c₀ ρ b q T : ℝ} (hρ : 0 ≤ ρ) (hb : 0 ≤ b) (hq : 0 ≤ q) (hT : 0 ≤ T) :
    ∃ (PStar : Finpartition (Finset.univ : Finset (Fin L))) (tStar : Fin L → ℝ),
      let xStar := (assignmentOfFinpartition PStar).1
      let yStar := (assignmentOfFinpartition PStar).2
      IsFeasibleSchedule T xStar yStar tStar ∧
      mmaDroObjective (Set.Ici 0) m σ s pHat (fun _ ↦ c₀) ρ b q xStar yStar tStar =
        partitionCost (Set.Ici 0) m σ s pHat c₀ ρ b q T PStar ∧
      (∀ P : Finpartition (Finset.univ : Finset (Fin L)),
        partitionCost (Set.Ici 0) m σ s pHat c₀ ρ b q T PStar ≤
          partitionCost (Set.Ici 0) m σ s pHat c₀ ρ b q T P) ∧
      ∀ (G : ℕ) (x' : Fin L → Fin G → Bool) (y' : Fin G → Bool) (t' : Fin G → ℝ),
        IsFeasibleSchedule T x' y' t' →
          mmaDroObjective (Set.Ici 0) m σ s pHat (fun _ ↦ c₀) ρ b q xStar yStar tStar ≤
            mmaDroObjective (Set.Ici 0) m σ s pHat (fun _ ↦ c₀) ρ b q x' y' t' := by
  classical
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  let P₀ : Finpartition (Finset.univ : Finset (Fin L)) := ⊤
  obtain ⟨PStar, _, hPStar_min⟩ := Finset.univ.exists_min_image
    (partitionCost (Set.Ici 0) m σ s pHat c₀ ρ b q T) ⟨P₀, Finset.mem_univ P₀⟩
  let xStar := (assignmentOfFinpartition PStar).1
  let yStar := (assignmentOfFinpartition PStar).2
  have hU : ∀ l, (modeAmbiguitySet (Set.Ici 0) (m l) (σ l) (s l)).Nonempty := fun l ↦
    ⟨twoPointModeMeasure (m l) (σ l) (s l),
      twoPointModeMeasure_mem_modeAmbiguitySet_Ici (hfeas l)⟩
  have hspec := assignmentOfFinpartition_spec PStar
  have ht_choice : ∀ g : Fin L, ∃ t_g ∈ Set.Icc 0 T,
      IsMinOn (groupWorstCaseCost (Set.Ici 0) m σ s pHat (fun l ↦ boolIndicator (xStar l g))
        (boolIndicator (yStar g)) ρ b q) (Set.Icc 0 T) t_g := fun g ↦ by
    cases hy : yStar g
    · refine ⟨0, ⟨le_rfl, hT⟩, fun t _ ↦ ?_⟩
      have hxf : (fun l ↦ boolIndicator (xStar l g)) = fun _ ↦ 0 := funext fun l ↦ by
        cases hxt : xStar l g
        · simp
        · exact absurd (hy ▸ hspec.2.1 l g hxt) Bool.false_ne_true
      change groupWorstCaseCost (Set.Ici 0) m σ s pHat (fun l ↦ boolIndicator (xStar l g))
          (boolIndicator false) ρ b q 0 ≤
        groupWorstCaseCost (Set.Ici 0) m σ s pHat (fun l ↦ boolIndicator (xStar l g))
          (boolIndicator false) ρ b q t
      rw [hxf, groupWorstCaseCost_inactive_zero, groupWorstCaseCost_inactive_zero]
    · obtain ⟨l₀, hl₀⟩ := hspec.2.2.1 g hy
      have hl₀' : xStar l₀ g = true := hl₀
      have hne : (modeVariationSet pHat (fun l ↦ boolIndicator (xStar l g))
          (boolIndicator true) ρ).Nonempty :=
        nonempty_modeVariationSet_of_binary (fun l ↦ (hpHat l).le) hρ
          (fun _ ↦ boolIndicator_eq_zero_or_one _) (Or.inr ⟨rfl, l₀, by simp [hl₀']⟩)
      exact exists_isMinOn_groupWorstCaseCost_Icc hb hq hT hne (fun l _ ↦ hU l)
  choose tStar htStar_mem htStar_min using ht_choice
  have hsched : IsFeasibleSchedule T xStar yStar tStar := hspec.2.2.2.1 htStar_mem
  have hobj_eq : mmaDroObjective (Set.Ici 0) m σ s pHat (fun _ ↦ c₀) ρ b q xStar yStar tStar =
      partitionCost (Set.Ici 0) m σ s pHat c₀ ρ b q T PStar := by
    let e := PStar.parts.equivFin
    have hle : PStar.parts.card ≤ L := by
      simpa [Finset.card_univ, Fintype.card_fin] using PStar.card_parts_le_card
    let emb : PStar.parts → Fin L := fun S ↦ Fin.castLE hle (e S)
    have hemb_inj : Function.Injective emb := (Fin.castLE_injective hle).comp e.injective
    have hy_sum := hspec.2.2.2.2.1
    have hact_g : ∀ S : PStar.parts, yStar (emb S) = true ∧
        (fun l ↦ xStar l (emb S)) = groupMask S.1 := fun S ↦ by
      have hx_iff : ∀ l g, xStar l g = true ↔ ∃ S' : PStar.parts, l ∈ S'.1 ∧ emb S' = g :=
        fun l g ↦ by dsimp only [xStar, assignmentOfFinpartition]; simp [emb, e]
      have hy_iff : ∀ g, yStar g = true ↔ ∃ S' : PStar.parts, emb S' = g := fun g ↦ by
        dsimp only [yStar, assignmentOfFinpartition]; simp [emb, e]
      refine ⟨(hy_iff _).mpr ⟨S, rfl⟩, funext fun l ↦ ?_⟩
      by_cases hl : l ∈ S.1
      · rw [groupMask_apply, decide_eq_true hl, (hx_iff l (emb S)).mpr ⟨S, hl, rfl⟩]
      · rw [groupMask_apply, decide_eq_false hl]
        cases hxt : xStar l (emb S)
        · rfl
        · obtain ⟨S', hl', heq⟩ := (hx_iff l (emb S)).mp hxt
          have := hemb_inj heq
          subst this; exact absurd hl' hl
    have hgroup_sum : ∑ g : Fin L, groupWorstCaseCost (Set.Ici 0) m σ s pHat
          (fun l ↦ boolIndicator (xStar l g)) (boolIndicator (yStar g)) ρ b q (tStar g) =
        ∑ S ∈ PStar.parts, groupBestCost (Set.Ici 0) m σ s pHat ρ b q T S := by
      have hinactive : ∀ g : Fin L, g ∉ Finset.univ.image emb →
          groupWorstCaseCost (Set.Ici 0) m σ s pHat (fun l ↦ boolIndicator (xStar l g))
            (boolIndicator (yStar g)) ρ b q (tStar g) = 0 := fun g hg ↦ by
        have hyf : yStar g = false := by
          cases hyg : yStar g
          · rfl
          · dsimp only [yStar, assignmentOfFinpartition] at hyg
            rw [decide_eq_true_eq] at hyg
            obtain ⟨S, rfl⟩ := hyg
            exact absurd (Finset.mem_image_of_mem emb (Finset.mem_univ S)) hg
        have hxf : (fun l ↦ boolIndicator (xStar l g)) = fun _ ↦ 0 := funext fun l ↦ by
          cases hxt : xStar l g
          · simp
          · exact absurd (hyf ▸ hspec.2.1 l g hxt) Bool.false_ne_true
        rw [hxf, hyf, groupWorstCaseCost_inactive_zero]
      calc ∑ g : Fin L, groupWorstCaseCost (Set.Ici 0) m σ s pHat
            (fun l ↦ boolIndicator (xStar l g)) (boolIndicator (yStar g)) ρ b q (tStar g)
          = ∑ g ∈ Finset.univ.image emb, groupWorstCaseCost (Set.Ici 0) m σ s pHat
              (fun l ↦ boolIndicator (xStar l g)) (boolIndicator (yStar g)) ρ b q (tStar g) :=
            (Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ hinactive g hg).symm
        _ = ∑ S : PStar.parts, groupWorstCaseCost (Set.Ici 0) m σ s pHat
              (fun l ↦ boolIndicator (xStar l (emb S))) (boolIndicator (yStar (emb S)))
              ρ b q (tStar (emb S)) :=
            Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h
        _ = ∑ S : PStar.parts, groupBestCost (Set.Ici 0) m σ s pHat ρ b q T S := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            have hminS := htStar_min (emb S)
            have hx_eq : (fun l ↦ boolIndicator (xStar l (emb S))) =
                fun l ↦ boolIndicator (groupMask S.1 l) :=
              funext fun l ↦ congrArg boolIndicator (congrFun (hact_g S).2 l)
            have hy_eq : boolIndicator (yStar (emb S)) = boolIndicator true := by
              rw [(hact_g S).1]
            rw [groupBestCost_def, ← hx_eq, ← hy_eq]
            have hbdd : BddBelow ((fun t ↦ groupWorstCaseCost (Set.Ici 0) m σ s pHat
                (fun l ↦ boolIndicator (xStar l (emb S))) (boolIndicator (yStar (emb S)))
                ρ b q t) '' Set.Icc 0 T) :=
              ⟨_, by rintro _ ⟨t, ht, rfl⟩; exact hminS ht⟩
            exact le_antisymm
              (le_csInf ((Set.nonempty_Icc.mpr hT).image _)
                (by rintro _ ⟨t, ht, rfl⟩; exact hminS ht))
              (csInf_le hbdd (Set.mem_image_of_mem _ (htStar_mem (emb S))))
        _ = ∑ S ∈ PStar.parts, groupBestCost (Set.Ici 0) m σ s pHat ρ b q T S :=
            Finset.sum_coe_sort PStar.parts (fun S ↦ groupBestCost (Set.Ici 0) m σ s pHat ρ b q T S)
    rw [mmaDroObjective_def, partitionCost_def, ← Finset.mul_sum, hy_sum, hgroup_sum]
  refine ⟨PStar, tStar, hsched, hobj_eq, fun P ↦ hPStar_min P (Finset.mem_univ P), ?_⟩
  intro G x' y' t' hsched'
  let P' := finpartitionOfAssignment hsched'.1 hsched'.2.1 hsched'.2.2.1
  rw [hobj_eq]
  exact (hPStar_min P' (Finset.mem_univ P')).trans
    (partitionCost_le_mmaDroObjective (fun l ↦ (hpHat l).le) hb hq hρ hU hsched')

/-- **Algorithm 2 (`algo:enumerate all groupings`, exact grouping enumeration for $\rho = 0$)**:
same global optimality certificate specialized to $\rho = 0$ and `partitionCostRhoZero`
(using Algorithm 1 per partition block across all `Nat.bell L` partitions). -/
theorem algo_enumerate_rho_zero_exact {L : ℕ} (hL : 0 < L) {m σ s pHat : Fin L → ℝ}
    (hpHat : ∀ l, 0 < pHat l) (hfeas : ∀ l, IsAsymmetricMomentFeasible (m l) (σ l) (s l))
    {c₀ b q T : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hT : 0 ≤ T) :
    ∃ (PStar : Finpartition (Finset.univ : Finset (Fin L))) (tStar : Fin L → ℝ),
      let xStar := (assignmentOfFinpartition PStar).1
      let yStar := (assignmentOfFinpartition PStar).2
      IsFeasibleSchedule T xStar yStar tStar ∧
      mmaDroObjective (Set.Ici 0) m σ s pHat (fun _ ↦ c₀) 0 b q xStar yStar tStar =
        partitionCostRhoZero m σ s pHat c₀ b q T PStar ∧
      (∀ P : Finpartition (Finset.univ : Finset (Fin L)),
        partitionCostRhoZero m σ s pHat c₀ b q T PStar ≤
          partitionCostRhoZero m σ s pHat c₀ b q T P) ∧
      ∀ (G : ℕ) (x' : Fin L → Fin G → Bool) (y' : Fin G → Bool) (t' : Fin G → ℝ),
        IsFeasibleSchedule T x' y' t' →
          mmaDroObjective (Set.Ici 0) m σ s pHat (fun _ ↦ c₀) 0 b q xStar yStar tStar ≤
            mmaDroObjective (Set.Ici 0) m σ s pHat (fun _ ↦ c₀) 0 b q x' y' t' := by
  obtain ⟨PStar, tStar, hsched, hobj_eq, hminP, hopt⟩ :=
    algo_eq14_enumerate_exact hL hpHat hfeas le_rfl hb hq hT (c₀ := c₀)
  refine ⟨PStar, tStar, hsched, ?_, fun P ↦ ?_, hopt⟩
  · rw [hobj_eq, partitionCost_eq_partitionCostRhoZero (fun l ↦ (hpHat l).le) hpHat]
  · rw [← partitionCost_eq_partitionCostRhoZero (fun l ↦ (hpHat l).le) hpHat,
      ← partitionCost_eq_partitionCostRhoZero (fun l ↦ (hpHat l).le) hpHat]
    exact hminP P

end GroupingEnumeration

end Papers.arxiv_2510_10953
