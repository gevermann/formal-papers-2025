module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2511_11110.Partitions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multivariate Vitali Variation, Hardy-Krause Variation, and Algebra Closure

This module formalizes multivariate Vitali bounded variation (`MemBV`) and Hardy-Krause bounded
variation (`MemBVHK`) on axis-aligned hyperrectangles under standard Lean axioms, proving
strict-partition equivalence, finite-cell additivity, 1D agreement with Mathlib's `eVariationOn`,
anchor-point invariance across `hyperrect s t`, uniform boundedness, and closure of `BVHK[s, t]`
under linear combinations and pointwise products.

## Main declarations

* `Papers.arxiv_2511_11110.eSubVitaliVariation`, `Papers.arxiv_2511_11110.subVitaliVariation`,
  and `Papers.arxiv_2511_11110.MemSubBV`: coordinate-subset Vitali variation and finiteness
  predicate with anchor `z`.
* `Papers.arxiv_2511_11110.eVitaliVariation`, `Papers.arxiv_2511_11110.vitaliVariation`, and
  `Papers.arxiv_2511_11110.MemBV`: full-dimensional Vitali variation and `BV[s, t]` predicate,
  with `eVitaliVariation_eq_iSup_strict`.
* `Papers.arxiv_2511_11110.eHKVariation`, `Papers.arxiv_2511_11110.hkVariation`, and
  `Papers.arxiv_2511_11110.MemBVHK`: Hardy-Krause variation and `BVHK[s, t]` predicate, with
  cell additivity (`sum_eSubVitaliVariation_cells`), 1D equivalence
  (`eSubVitaliVariation_singleton_eq_eVariationOn`, `eVitaliVariation_eq_eHKVariation_one`,
  `eVitaliVariation_one_eq_eVariationOn`), anchor invariance (`memBVHK_iff_anchor`), and uniform
  boundedness (`MemBVHK.abs_le_add_hkVariation`).
* `Papers.arxiv_2511_11110.MemBVHK.add`, `Papers.arxiv_2511_11110.MemBVHK.const_mul`,
  `Papers.arxiv_2511_11110.subRectIncrement_mul`, and `Papers.arxiv_2511_11110.MemBVHK.mul`:
  vector-space and pointwise-product algebra closure of `BVHK[s, t]`.

## Source correspondence

* Definition 2.13 (`versio6.tex`, lines 296–303): `partitionVariation`, `eVitaliVariation`,
  `vitaliVariation`, `MemBV`, `eVitaliVariation_eq_iSup_strict`.
* Definition 2.14 (`versio6.tex`, lines 305–312): `eSubVitaliVariation`, `subVitaliVariation`,
  `eHKVariation`, `hkVariation`, `MemBVHK`, `MemBVHK.memBV`, `eVitaliVariation_le_eHKVariation`.
* Remark 2.15 (`versio6.tex`, lines 314–318): `eVitaliVariation_eq_eHKVariation_one`,
  `eVitaliVariation_one_eq_eVariationOn`, `memBVHK_iff_anchor`,
  `MemBVHK.memSubBV_of_mem_hyperrect`, `MemBVHK.abs_le_add_hkVariation`.
* Lemma 2.16 (`versio6.tex`, lines 321–324): `MemBVHK.add`, `MemBVHK.const_mul`,
  `subRectIncrement_mul`, `MemBVHK.mul`.
-/

public section

open scoped ENNReal
open Set

namespace Papers.arxiv_2511_11110

/-! ### Vitali variation, Hardy-Krause variation, cell additivity, and anchor invariance -/

section Variation

variable {N : ℕ}

/-- Variation sum `V_P(f) = ∑_c |[f]_{cellLower c}^{cellUpper c}|` over a `GridPartition`. -/
noncomputable def partitionVariation {s t : Fin N → ℝ}
    (P : GridPartition s t) (f : (Fin N → ℝ) → ℝ) : ℝ :=
  ∑ c : P.Idx, |rectIncrement f (P.cellLower c) (P.cellUpper c)|

theorem partitionVariation_def {s t : Fin N → ℝ} (P : GridPartition s t) (f : (Fin N → ℝ) → ℝ) :
    partitionVariation P f = ∑ c : P.Idx, |rectIncrement f (P.cellLower c) (P.cellUpper c)| := by
  rfl

theorem partitionVariation_nonneg {s t : Fin N → ℝ} (P : GridPartition s t)
    (f : (Fin N → ℝ) → ℝ) : 0 ≤ partitionVariation P f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem partitionVariation_le_of_pointSet_subset {s t : Fin N → ℝ} {P R : GridPartition s t}
    (hPR : ∀ m, (P m).pointSet ⊆ (R m).pointSet) (hR : IsStrictGridPartition R)
    (f : (Fin N → ℝ) → ℝ) : partitionVariation P f ≤ partitionVariation R f := by
  rw [partitionVariation_def, partitionVariation_def,
    ← Finset.sum_fiberwise_of_maps_to (g := P.parentCell R hPR hR) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_le_sum fun c _ ↦
    (P.sum_rectIncrement_subcells f R hPR hR c) ▸ Finset.abs_sum_le_sum_abs _ _

theorem partitionVariation_le_refine_left {s t : Fin N → ℝ} (P Q : GridPartition s t)
    (f : (Fin N → ℝ) → ℝ) : partitionVariation P f ≤ partitionVariation (P.refine Q) f :=
  partitionVariation_le_of_pointSet_subset
    (P.pointSet_subset_refine_left Q) (P.isStrictGridPartition_refine Q) f

theorem partitionVariation_le_refine_right {s t : Fin N → ℝ} (P Q : GridPartition s t)
    (f : (Fin N → ℝ) → ℝ) : partitionVariation Q f ≤ partitionVariation (P.refine Q) f :=
  partitionVariation_le_of_pointSet_subset
    (P.pointSet_subset_refine_right Q) (P.isStrictGridPartition_refine Q) f

/-- Sub-rectangular partition variation along `v : Finset (Fin N)` with anchor `z`. -/
noncomputable def subPartitionVariation {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  if v = ∅ then 0
  else ∑ c : P.Idx, |subRectIncrement v f (P.cellLower c z) (P.cellUpper c z) z|

theorem subPartitionVariation_of_nonempty {v : Finset (Fin N)} (hv : v.Nonempty)
    {s t : Fin N → ℝ} (P : SubGridPartition v s t) (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    subPartitionVariation P f z =
      ∑ c : P.Idx, |subRectIncrement v f (P.cellLower c z) (P.cellUpper c z) z| := by
  rw [subPartitionVariation, ite_eq_right_iff.mpr fun h ↦ (hv.ne_empty h).elim]

theorem ofReal_subPartitionVariation_of_nonempty {v : Finset (Fin N)} (hv : v.Nonempty)
    {s t : Fin N → ℝ} (P : SubGridPartition v s t) (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    ENNReal.ofReal (subPartitionVariation P f z) =
      ∑ c : P.Idx,
        ENNReal.ofReal |subRectIncrement v f (P.cellLower c z) (P.cellUpper c z) z| := by
  rw [subPartitionVariation_of_nonempty hv, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]

theorem subPartitionVariation_le_of_pointSet_subset {v : Finset (Fin N)} {s t : Fin N → ℝ}
    {P R : SubGridPartition v s t} (hPR : ∀ m : v, (P m).pointSet ⊆ (R m).pointSet)
    (hR : IsStrictSubGridPartition R) (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    subPartitionVariation P f z ≤ subPartitionVariation R f z := by
  rw [subPartitionVariation, subPartitionVariation]; split_ifs
  · exact le_rfl
  · rw [← Finset.sum_fiberwise_of_maps_to (g := P.parentCell R hPR hR)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_le_sum fun c _ ↦
      (P.sum_subRectIncrement_subcells f R hPR hR c z) ▸ Finset.abs_sum_le_sum_abs _ _

/-- Extended Vitali variation on coordinate subset `v` with `-v` anchored at `z`. -/
noncomputable def eSubVitaliVariation (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) : ℝ≥0∞ :=
  if v = ∅ then 0
  else ⨆ P : SubGridPartition v s t, ENNReal.ofReal (subPartitionVariation P f z)

/-- Real-valued Vitali variation on coordinate subset `v` with `-v` anchored at `z`. -/
noncomputable def subVitaliVariation (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) : ℝ := (eSubVitaliVariation v f s t z).toReal
/-- Finite Vitali variation predicate on coordinate subset `v` with `-v` anchored at `z`. -/
def MemSubBV (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) : Prop :=
  eSubVitaliVariation v f s t z < ⊤
/-- Extended full-dimensional Vitali variation `V(f, [s, t])` in `ℝ≥0∞`. -/
noncomputable def eVitaliVariation (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) : ℝ≥0∞ :=
  eSubVitaliVariation Finset.univ f s t t
/-- Real-valued full-dimensional Vitali variation `V(f, [s, t])`. -/
noncomputable def vitaliVariation (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) : ℝ :=
  (eVitaliVariation f s t).toReal
/-- Vitali bounded variation predicate `f ∈ BV[s, t]`. -/
def MemBV (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) : Prop := eVitaliVariation f s t < ⊤
/-- Extended Hardy-Krause variation `V_{HK}(f, [s, t])` in `ℝ≥0∞`. -/
noncomputable def eHKVariation (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) : ℝ≥0∞ :=
  ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, eSubVitaliVariation v f s t t
/-- Real-valued Hardy-Krause variation `V_{HK}(f, [s, t])`. -/
noncomputable def hkVariation (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) : ℝ :=
  (eHKVariation f s t).toReal
/-- Hardy-Krause bounded variation predicate `f ∈ BVHK[s, t]`. -/
def MemBVHK (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) : Prop := eHKVariation f s t < ⊤

theorem subVitaliVariation_def (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) :
    subVitaliVariation v f s t z = (eSubVitaliVariation v f s t z).toReal := by rfl
@[simp, grind =] theorem memSubBV_iff {v : Finset (Fin N)} {f : (Fin N → ℝ) → ℝ}
    {s t z : Fin N → ℝ} : MemSubBV v f s t z ↔ eSubVitaliVariation v f s t z < ⊤ := by rfl
theorem eVitaliVariation_def (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    eVitaliVariation f s t = eSubVitaliVariation Finset.univ f s t t := by rfl
theorem vitaliVariation_def (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    vitaliVariation f s t = (eVitaliVariation f s t).toReal := by rfl
theorem vitaliVariation_eq_subVitaliVariation_univ (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    vitaliVariation f s t = subVitaliVariation Finset.univ f s t t := by rfl
@[simp, grind =] theorem memBV_iff {f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} :
    MemBV f s t ↔ eVitaliVariation f s t < ⊤ := by rfl
theorem eHKVariation_def (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    eHKVariation f s t =
      ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, eSubVitaliVariation v f s t t := by
  rfl
theorem hkVariation_def (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    hkVariation f s t = (eHKVariation f s t).toReal := by rfl
@[simp, grind =] theorem memBVHK_iff_lt_top {f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} :
    MemBVHK f s t ↔ eHKVariation f s t < ⊤ := by rfl

theorem memBVHK_iff {f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} :
    MemBVHK f s t ↔ ∀ v : Finset (Fin N), v.Nonempty → MemSubBV v f s t t := by
  rw [memBVHK_iff_lt_top, eHKVariation_def, ENNReal.sum_lt_top]
  exact ⟨fun h v hv ↦ h v (Finset.mem_erase.mpr
    ⟨hv.ne_empty, Finset.mem_powerset.mpr (Finset.subset_univ v)⟩),
    fun h v hv ↦ h v (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1)⟩

@[simp] theorem eSubVitaliVariation_empty (f : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) :
    eSubVitaliVariation ∅ f s t z = 0 := by simp [eSubVitaliVariation]
theorem vitaliVariation_nonneg (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    0 ≤ vitaliVariation f s t := ENNReal.toReal_nonneg
theorem hkVariation_nonneg (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    0 ≤ hkVariation f s t := ENNReal.toReal_nonneg

theorem eSubVitaliVariation_of_nonempty {v : Finset (Fin N)} (hv : v.Nonempty)
    (f : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) :
    eSubVitaliVariation v f s t z =
      ⨆ P : SubGridPartition v s t, ENNReal.ofReal (subPartitionVariation P f z) := by
  rw [eSubVitaliVariation, ite_eq_right_iff.mpr fun h ↦ (hv.ne_empty h).elim]

theorem ofReal_subPartitionVariation_le {v : Finset (Fin N)} {s t : Fin N → ℝ}
    (P : SubGridPartition v s t) (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    ENNReal.ofReal (subPartitionVariation P f z) ≤ eSubVitaliVariation v f s t z := by
  by_cases hv : v = ∅
  · subst hv; simp [subPartitionVariation]
  · rw [eSubVitaliVariation, ite_eq_right_iff.mpr fun h ↦ (hv h).elim]
    exact le_iSup (fun Q : SubGridPartition v s t ↦ ENNReal.ofReal (subPartitionVariation Q f z)) P

/-- Degenerate sub-hyperrectangles (`∃ i ∈ v, s i = t i`) have zero Vitali variation. -/
theorem eSubVitaliVariation_eq_zero_of_eq {v : Finset (Fin N)} (f : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (z : Fin N → ℝ) (h : ∃ i ∈ v, s i = t i) :
    eSubVitaliVariation v f s t z = 0 := by
  by_cases hv : v = ∅
  · subst hv; simp
  · rw [eSubVitaliVariation, ite_eq_right_iff.mpr fun he ↦ (hv he).elim]
    obtain ⟨i, hiv, hst_i⟩ := h
    refine nonpos_iff_eq_zero.mp (iSup_le fun P ↦ ?_)
    have hsum : subPartitionVariation P f z = 0 := by
      rw [subPartitionVariation, ite_eq_right_iff.mpr fun he ↦ (hv he).elim]
      refine Finset.sum_eq_zero fun c _ ↦ abs_eq_zero.mpr ?_
      refine subRectIncrement_eq_zero_of_eq f z ⟨i, hiv, ?_⟩
      have hlow := (P ⟨i, hiv⟩).lower_mem_Icc (c ⟨i, hiv⟩)
      have hup := (P ⟨i, hiv⟩).upper_mem_Icc (c ⟨i, hiv⟩)
      simp only [SubGridPartition.cellLower_of_mem P c z hiv,
        SubGridPartition.cellUpper_of_mem P c z hiv]
      linarith [hlow.1, hlow.2, hup.1, hup.2]
    simp [hsum]

/-- Equivalence of Vitali variation over strict vs monotone sub-grid partitions. -/
theorem eSubVitaliVariation_eq_iSup_strict {v : Finset (Fin N)} (hv : v.Nonempty)
    (f : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) :
    eSubVitaliVariation v f s t z =
      ⨆ (P : SubGridPartition v s t) (_ : IsStrictSubGridPartition P),
        ENNReal.ofReal (subPartitionVariation P f z) := by
  rw [eSubVitaliVariation_of_nonempty hv]
  refine le_antisymm (iSup_le fun P ↦ ?_) (iSup₂_le fun P _ ↦
    le_iSup (fun Q : SubGridPartition v s t ↦ ENNReal.ofReal (subPartitionVariation Q f z)) P)
  refine le_trans (ENNReal.ofReal_le_ofReal (subPartitionVariation_le_of_pointSet_subset
    (P.pointSet_subset_refine_left P) (P.isStrictSubGridPartition_refine P) f z)) ?_
  exact le_iSup₂ (f := fun (Q : SubGridPartition v s t) (_ : IsStrictSubGridPartition Q) ↦
    ENNReal.ofReal (subPartitionVariation Q f z)) (P.refine P) (P.isStrictSubGridPartition_refine P)

private theorem partitionVariation_eq_subPartitionVariation_univ (hN : 0 < N)
    {s t : Fin N → ℝ} (P : GridPartition s t) (f : (Fin N → ℝ) → ℝ) :
    partitionVariation P f = subPartitionVariation (P.restrict Finset.univ) f t := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [subPartitionVariation_of_nonempty huniv, partitionVariation_def]
  let e : P.Idx ≃ (P.restrict Finset.univ).Idx :=
    ⟨fun c m ↦ c m.1, fun c m ↦ c ⟨m, Finset.mem_univ m⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 : (P.restrict Finset.univ).cellLower (e c) t = P.cellLower c := by
    ext m
    rw [SubGridPartition.cellLower_of_mem _ _ t (Finset.mem_univ m), GridPartition.cellLower_apply]
    rfl
  have h2 : (P.restrict Finset.univ).cellUpper (e c) t = P.cellUpper c := by
    ext m
    rw [SubGridPartition.cellUpper_of_mem _ _ t (Finset.mem_univ m), GridPartition.cellUpper_apply]
    rfl
  rw [h1, h2, subRectIncrement_univ]

/-- Full-dimensional Vitali variation equals `⨆ P : GridPartition s t, ofReal (V_P(f))` for
`0 < N`. -/
theorem eVitaliVariation_eq_iSup_partitionVariation (hN : 0 < N)
    (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    eVitaliVariation f s t = ⨆ P : GridPartition s t, ENNReal.ofReal (partitionVariation P f) := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  rw [eVitaliVariation_def, eSubVitaliVariation_of_nonempty huniv]
  refine le_antisymm (iSup_le fun P ↦ ?_) (iSup_le fun P ↦ ?_)
  · let Q : GridPartition s t := fun m ↦ P ⟨m, Finset.mem_univ m⟩
    have hQP : Q.restrict Finset.univ = P := rfl
    rw [← hQP, ← partitionVariation_eq_subPartitionVariation_univ hN Q f]
    exact le_iSup (fun R : GridPartition s t ↦ ENNReal.ofReal (partitionVariation R f)) Q
  · rw [partitionVariation_eq_subPartitionVariation_univ hN P f]
    exact le_iSup (fun R : SubGridPartition Finset.univ s t ↦
      ENNReal.ofReal (subPartitionVariation R f t)) (P.restrict Finset.univ)

/-- Strict-partition characterization of full-dimensional Vitali variation for `0 < N`. -/
theorem eVitaliVariation_eq_iSup_strict (hN : 0 < N) (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    eVitaliVariation f s t =
      ⨆ (P : GridPartition s t) (_ : IsStrictGridPartition P),
        ENNReal.ofReal (partitionVariation P f) := by
  rw [eVitaliVariation_eq_iSup_partitionVariation hN]
  refine le_antisymm (iSup_le fun P ↦ ?_) (iSup₂_le fun P _ ↦
    le_iSup (fun Q : GridPartition s t ↦ ENNReal.ofReal (partitionVariation Q f)) P)
  refine le_trans (ENNReal.ofReal_le_ofReal (partitionVariation_le_refine_left P P f)) ?_
  exact le_iSup₂ (f := fun (Q : GridPartition s t) (_ : IsStrictGridPartition Q) ↦
    ENNReal.ofReal (partitionVariation Q f)) (P.refine P) (P.isStrictGridPartition_refine P)

theorem MemBVHK.memBV {f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (hf : MemBVHK f s t) :
    MemBV f s t := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [MemBV, eVitaliVariation]
  · exact memBVHK_iff.mp hf Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩

theorem eVitaliVariation_le_eHKVariation (f : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    eVitaliVariation f s t ≤ eHKVariation f s t := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [eVitaliVariation]
  · rw [eVitaliVariation_def, eHKVariation_def]
    refine Finset.single_le_sum (f := fun v ↦ eSubVitaliVariation v f s t t)
      (fun _ _ ↦ zero_le) ?_
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    exact Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩

private theorem fintype_sum_iSup_ennreal {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Nonempty (α i)] (g : ∀ i, α i → ℝ≥0∞) :
    (∑ i : ι, ⨆ x : α i, g i x) = ⨆ choice : (∀ i, α i), ∑ i : ι, g i (choice i) := by
  classical
  suffices ∀ S : Finset ι,
      (∑ i ∈ S, ⨆ x : α i, g i x) = ⨆ choice : (∀ i, α i), ∑ i ∈ S, g i (choice i) from
    this Finset.univ
  intro S; induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.sum_insert ha, ih, ENNReal.iSup_add]; simp_rw [ENNReal.add_iSup]
      refine le_antisymm (iSup_le fun x₀ ↦ iSup_le fun choice ↦ ?_) (iSup_le fun choice ↦ ?_)
      · refine le_iSup_of_le (Function.update choice a x₀) ?_
        rw [Finset.sum_insert ha, Function.update_self]
        gcongr with i hi
        have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        rw [Function.update, dite_eq_right_iff.mpr fun h ↦ (hne h).elim]
      · exact le_iSup_of_le (choice a) (le_iSup_of_le choice (by rw [Finset.sum_insert ha]))

/-- Exact finite-cell additivity of `eSubVitaliVariation` across any `SubGridPartition v s t`. -/
theorem sum_eSubVitaliVariation_cells (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    {s t : Fin N → ℝ} (P : SubGridPartition v s t) (z : Fin N → ℝ) :
    (∑ c : P.Idx, eSubVitaliVariation v f (P.cellLower c z) (P.cellUpper c z) z) =
      eSubVitaliVariation v f s t z := by
  classical
  by_cases hv : v = ∅
  · subst hv; simp
  have hv_ne : v.Nonempty := Finset.nonempty_iff_ne_empty.mpr hv
  have _ : ∀ c : P.Idx, Nonempty (SubGridPartition v (P.cellLower c z) (P.cellUpper c z)) :=
    fun c ↦ ⟨SubGridPartition.single fun i _ ↦ P.cellLower_le_cellUpper c z i⟩
  refine le_antisymm ?_ ?_
  · simp_rw [eSubVitaliVariation_of_nonempty hv_ne]; rw [fintype_sum_iSup_ennreal]
    refine iSup_le fun choice ↦ ?_
    let S : ∀ m : v, Finset ℝ :=
      fun m ↦ (P m).pointSet ∪ Finset.univ.biUnion fun c : P.Idx ↦ (choice c m).pointSet
    have haS : ∀ m : v, s m.1 ∈ S m := fun m ↦ Finset.mem_union_left _ (P m).left_mem_pointSet
    have hbS : ∀ m : v, t m.1 ∈ S m := fun m ↦ Finset.mem_union_left _ (P m).right_mem_pointSet
    have hIccS : ∀ (m : v), ∀ x ∈ S m, x ∈ Set.Icc (s m.1) (t m.1) := by
      intro m x hx; rcases Finset.mem_union.mp hx with hP | hU
      · exact (P m).pointSet_subset_Icc hP
      · obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp hU
        have hmem := (choice c m).pointSet_subset_Icc hc
        simp only [Set.mem_Icc, P.cellLower_of_mem c z m.2, P.cellUpper_of_mem c z m.2] at hmem
        exact ⟨((P m).lower_mem_Icc (c m)).1.trans hmem.1,
          hmem.2.trans ((P m).upper_mem_Icc (c m)).2⟩
    let R : SubGridPartition v s t := fun m ↦ Partition1D.ofFinset (S m) (haS m) (hbS m) (hIccS m)
    have hR : IsStrictSubGridPartition R := isStrictSubGridPartition_iff.mpr
      fun m ↦ Partition1D.isStrictPartition1D_ofFinset (S m) (haS m) (hbS m) (hIccS m)
    have hPR : ∀ m : v, (P m).pointSet ⊆ (R m).pointSet := fun m ↦ by
      rw [show (R m).pointSet = S m from Partition1D.pointSet_ofFinset _ _ _ _]
      exact Finset.subset_union_left
    have hcell_le : ∀ c : P.Idx,
        ENNReal.ofReal (subPartitionVariation (choice c) f z) ≤
          ∑ d ∈ Finset.univ.filter (fun d : R.Idx ↦ P.parentCell R hPR hR d = c),
            ENNReal.ofReal |subRectIncrement v f (R.cellLower d z) (R.cellUpper d z) z| := by
      intro c; by_cases hdeg : ∃ m : v, (P m).lower (c m) = (P m).upper (c m)
      · obtain ⟨m, hm⟩ := hdeg
        have hzero := eSubVitaliVariation_eq_zero_of_eq (v := v) f
          (s := P.cellLower c z) (t := P.cellUpper c z) z ⟨m.1, m.2, by simpa [m.2] using hm⟩
        exact ((ofReal_subPartitionVariation_le (choice c) f z).trans hzero.le).trans zero_le
      · push Not at hdeg
        have hc : ∀ m : v, (P m).lower (c m) < (P m).upper (c m) :=
          fun m ↦ lt_of_le_of_ne ((P m).lower_le_upper (c m)) (hdeg m)
        have hQstrict : IsStrictSubGridPartition (P.sliceCell R hPR hR c z hc) :=
          P.isStrictSubGridPartition_sliceCell R hPR hR c z hc
        have hsubQ : ∀ m : v, (choice c m).pointSet ⊆ (P.sliceCell R hPR hR c z hc m).pointSet :=
          fun m x hx ↦ by
            have hxR : x ∈ (R m).pointSet := by
              rw [show (R m).pointSet = S m from Partition1D.pointSet_ofFinset _ _ _ _]
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hx⟩)
            exact P.subset_pointSet_sliceCell R hPR hR c z hc m hxR
              ((choice c m).pointSet_subset_Icc hx)
        rw [P.sum_parentCell_eq_sliceCell
          (fun a b ↦ ENNReal.ofReal |subRectIncrement v f a b z|) R hPR hR c z hc,
          ← ofReal_subPartitionVariation_of_nonempty hv_ne (P.sliceCell R hPR hR c z hc) f z]
        exact ENNReal.ofReal_le_ofReal
          (subPartitionVariation_le_of_pointSet_subset hsubQ hQstrict f z)
    calc
      (∑ c : P.Idx, ENNReal.ofReal (subPartitionVariation (choice c) f z)) ≤
          ∑ c : P.Idx, ∑ d ∈ Finset.univ.filter (fun d : R.Idx ↦ P.parentCell R hPR hR d = c),
            ENNReal.ofReal |subRectIncrement v f (R.cellLower d z) (R.cellUpper d z) z| :=
        Finset.sum_le_sum fun c _ ↦ hcell_le c
      _ = ENNReal.ofReal (subPartitionVariation R f z) := by
        rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _),
          ofReal_subPartitionVariation_of_nonempty hv_ne R f z]
      _ ≤ ⨆ T : SubGridPartition v s t, ENNReal.ofReal (subPartitionVariation T f z) :=
        le_iSup (fun T : SubGridPartition v s t ↦ ENNReal.ofReal (subPartitionVariation T f z)) R
  · rw [eSubVitaliVariation_of_nonempty hv_ne]; refine iSup_le fun Q ↦ ?_
    let R := P.refine Q
    have hPR : ∀ m : v, (P m).pointSet ⊆ (R m).pointSet := P.pointSet_subset_refine_left Q
    have hQR : ∀ m : v, (Q m).pointSet ⊆ (R m).pointSet := P.pointSet_subset_refine_right Q
    have hR : IsStrictSubGridPartition R := P.isStrictSubGridPartition_refine Q
    calc
      ENNReal.ofReal (subPartitionVariation Q f z) ≤ ENNReal.ofReal (subPartitionVariation R f z) :=
        ENNReal.ofReal_le_ofReal (subPartitionVariation_le_of_pointSet_subset hQR hR f z)
      _ = ∑ c : P.Idx, ∑ d ∈ Finset.univ.filter (fun d : R.Idx ↦ P.parentCell R hPR hR d = c),
            ENNReal.ofReal |subRectIncrement v f (R.cellLower d z) (R.cellUpper d z) z| := by
        rw [ofReal_subPartitionVariation_of_nonempty hv_ne R f z,
          ← Finset.sum_fiberwise_of_maps_to (g := P.parentCell R hPR hR)
            (fun _ _ ↦ Finset.mem_univ _)]
      _ ≤ ∑ c : P.Idx, eSubVitaliVariation v f (P.cellLower c z) (P.cellUpper c z) z := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        by_cases hdeg : ∃ m : v, (P m).lower (c m) = (P m).upper (c m)
        · rw [P.filter_parentCell_eq_empty_of_eq R hPR hR c hdeg, Finset.sum_empty]; exact zero_le
        · push Not at hdeg
          have hc : ∀ m : v, (P m).lower (c m) < (P m).upper (c m) :=
            fun m ↦ lt_of_le_of_ne ((P m).lower_le_upper (c m)) (hdeg m)
          rw [P.sum_parentCell_eq_sliceCell
            (fun a b ↦ ENNReal.ofReal |subRectIncrement v f a b z|) R hPR hR c z hc,
            ← ofReal_subPartitionVariation_of_nonempty hv_ne]
          exact ofReal_subPartitionVariation_le _ f z

theorem eSubVitaliVariation_congr (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    {s₁ t₁ z₁ s₂ t₂ z₂ : Fin N → ℝ} (hs : ∀ i ∈ v, s₁ i = s₂ i) (ht : ∀ i ∈ v, t₁ i = t₂ i)
    (hz : ∀ i ∉ v, z₁ i = z₂ i) :
    eSubVitaliVariation v f s₁ t₁ z₁ = eSubVitaliVariation v f s₂ t₂ z₂ := by
  by_cases hv : v = ∅
  · subst hv; simp
  have hv_ne : v.Nonempty := Finset.nonempty_iff_ne_empty.mpr hv
  rw [eSubVitaliVariation_of_nonempty hv_ne, eSubVitaliVariation_of_nonempty hv_ne]
  have htr : ∀ {a₁ b₁ r₁ a₂ b₂ r₂ : Fin N → ℝ}
      (ha : ∀ i ∈ v, a₁ i = a₂ i) (hb : ∀ i ∈ v, b₁ i = b₂ i) (hr : ∀ i ∉ v, r₁ i = r₂ i),
      (⨆ P : SubGridPartition v a₁ b₁, ENNReal.ofReal (subPartitionVariation P f r₁)) ≤
        ⨆ P : SubGridPartition v a₂ b₂, ENNReal.ofReal (subPartitionVariation P f r₂) := by
    intro a₁ b₁ r₁ a₂ b₂ r₂ ha hb hr; refine iSup_le fun P ↦ ?_
    let Q : SubGridPartition v a₂ b₂ := fun m ↦
      ⟨(P m).n, (P m).pts, (P m).first_eq.trans (ha m.1 m.2),
        (P m).last_eq.trans (hb m.1 m.2), (P m).mono⟩
    have heq : subPartitionVariation P f r₁ = subPartitionVariation Q f r₂ := by
      rw [subPartitionVariation_of_nonempty hv_ne, subPartitionVariation_of_nonempty hv_ne]
      refine Finset.sum_congr rfl fun c _ ↦ congrArg abs ?_
      exact subRectIncrement_congr (fun _ ↦ rfl)
        (fun i hi ↦ by
          rw [P.cellLower_of_mem c r₁ hi, Q.cellLower_of_mem c r₂ hi,
            Partition1D.lower_apply, Partition1D.lower_apply])
        (fun i hi ↦ by
          rw [P.cellUpper_of_mem c r₁ hi, Q.cellUpper_of_mem c r₂ hi,
            Partition1D.upper_apply, Partition1D.upper_apply]) hr
    rw [heq]
    exact le_iSup
      (fun T : SubGridPartition v a₂ b₂ ↦ ENNReal.ofReal (subPartitionVariation T f r₂)) Q
  exact le_antisymm (htr hs ht hz)
    (htr (fun i hi ↦ (hs i hi).symm) (fun i hi ↦ (ht i hi).symm) (fun i hi ↦ (hz i hi).symm))

/-- Sub-box monotonicity of `eSubVitaliVariation` whenever `[a_v, b_v] ⊆ [s_v, t_v]`. -/
theorem eSubVitaliVariation_mono_box (v : Finset (Fin N)) (f : (Fin N → ℝ) → ℝ)
    {s t a b : Fin N → ℝ} (z : Fin N → ℝ)
    (hsa : ∀ i ∈ v, s i ≤ a i) (hab : ∀ i ∈ v, a i ≤ b i) (hbt : ∀ i ∈ v, b i ≤ t i) :
    eSubVitaliVariation v f a b z ≤ eSubVitaliVariation v f s t z := by
  let P : SubGridPartition v s t :=
    fun m ↦ Partition1D.threeCell (hsa m.1 m.2) (hab m.1 m.2) (hbt m.1 m.2)
  let c1 : P.Idx :=
    fun m ↦ Partition1D.threeCellMid (hsa m.1 m.2) (hab m.1 m.2) (hbt m.1 m.2)
  have hcongr : eSubVitaliVariation v f a b z =
      eSubVitaliVariation v f (P.cellLower c1 z) (P.cellUpper c1 z) z :=
    eSubVitaliVariation_congr v f
      (fun i hi ↦ by simp [P, c1, hi])
      (fun i hi ↦ by simp [P, c1, hi])
      (fun _ _ ↦ rfl)
  rw [hcongr, ← sum_eSubVitaliVariation_cells v f P z]
  exact Finset.single_le_sum
    (f := fun c : P.Idx ↦ eSubVitaliVariation v f (P.cellLower c z) (P.cellUpper c z) z)
    (fun _ _ ↦ zero_le) (Finset.mem_univ c1)

/-- Single sub-increment bound by `eSubVitaliVariation` on any sub-box inside `[s, t]`. -/
theorem ofReal_abs_subRectIncrement_le_eSubVitaliVariation {v : Finset (Fin N)}
    (hv : v.Nonempty) (f : (Fin N → ℝ) → ℝ) {s t a b : Fin N → ℝ} (z : Fin N → ℝ)
    (ha : ∀ i ∈ v, a i ∈ Set.Icc (s i) (t i)) (hb : ∀ i ∈ v, b i ∈ Set.Icc (s i) (t i)) :
    ENNReal.ofReal |subRectIncrement v f a b z| ≤ eSubVitaliVariation v f s t z := by
  rw [abs_subRectIncrement_eq_inf_sup]
  let P0 : SubGridPartition v (a ⊓ b) (a ⊔ b) := SubGridPartition.single fun i _ ↦ inf_le_sup
  have h1 : ENNReal.ofReal |subRectIncrement v f (a ⊓ b) (a ⊔ b) z| ≤
      ENNReal.ofReal (subPartitionVariation P0 f z) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [subPartitionVariation_of_nonempty hv]
    let c0 : P0.Idx := SubGridPartition.singleIdx fun i _ ↦ inf_le_sup
    have heq : subRectIncrement v f (P0.cellLower c0 z) (P0.cellUpper c0 z) z =
        subRectIncrement v f (a ⊓ b) (a ⊔ b) z :=
      subRectIncrement_congr (fun _ ↦ rfl)
        (fun i hi ↦ by simp [P0, c0, hi])
        (fun i hi ↦ by simp [P0, c0, hi])
        (fun _ _ ↦ rfl)
    rw [← heq]
    exact Finset.single_le_sum
      (f := fun c : P0.Idx ↦ |subRectIncrement v f (P0.cellLower c z) (P0.cellUpper c z) z|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c0)
  refine h1.trans ((ofReal_subPartitionVariation_le P0 f z).trans ?_)
  exact eSubVitaliVariation_mono_box v f z
    (fun i hi ↦ le_inf (ha i hi).1 (hb i hi).1) (fun _ _ ↦ inf_le_sup)
    (fun i hi ↦ sup_le (ha i hi).2 (hb i hi).2)

/-- Singleton-coordinate Vitali variation equals Mathlib's `eVariationOn` on `[s i, t i]`. -/
theorem eSubVitaliVariation_singleton_eq_eVariationOn (i : Fin N)
    (f : (Fin N → ℝ) → ℝ) (s t z : Fin N → ℝ) (hst : s i ≤ t i) :
    eSubVitaliVariation {i} f s t z =
      eVariationOn (fun c : ℝ ↦ f (Function.update z i c)) (Set.Icc (s i) (t i)) := by
  let g : ℝ → ℝ := fun c ↦ f (Function.update z i c)
  have hinc : ∀ a b : Fin N → ℝ,
      ENNReal.ofReal |subRectIncrement {i} f a b z| = edist (g (b i)) (g (a i)) := fun a b ↦ by
    rw [subRectIncrement_singleton, coordDiff_apply, edist_dist, Real.dist_eq]
  rw [eSubVitaliVariation_of_nonempty (Finset.singleton_nonempty i)]
  refine le_antisymm (iSup_le fun P ↦ ?_) (iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_)
  · rw [ofReal_subPartitionVariation_of_nonempty (Finset.singleton_nonempty i)]
    let iMem : ↥({i} : Finset (Fin N)) := ⟨i, Finset.mem_singleton_self i⟩
    let Q : Partition1D (s i) (t i) := P iMem
    let e : Fin Q.n ≃ P.Idx :=
      { toFun := fun k q ↦ Fin.cast
          (congrArg (fun x ↦ (P x).n) (Subtype.ext (Finset.mem_singleton.mp q.2).symm)) k
        invFun := fun c ↦ c iMem
        left_inv := fun _ ↦ rfl
        right_inv := fun c ↦ funext fun q ↦ by
          have hq : q = iMem := Subtype.ext (Finset.mem_singleton.mp q.2); subst hq; rfl }
    rw [← Equiv.sum_comp e]
    let u : ℕ → ℝ := fun r ↦ if hr : r ≤ Q.n then Q.pts ⟨r, Nat.lt_succ_of_le hr⟩ else t i
    have hu_m : Monotone u := fun r₁ r₂ hr ↦ by
      dsimp only [u]; split_ifs with h₁ h₂
      · exact Q.mono (Fin.mk_le_mk.mpr hr)
      · exact (Q.pts_mem_Icc _).2
      · omega
      · exact le_rfl
    have hu_s : ∀ r, u r ∈ Set.Icc (s i) (t i) := fun r ↦ by
      dsimp only [u]; split_ifs
      · exact Q.pts_mem_Icc _
      · exact ⟨hst, le_rfl⟩
    have hterms : ∀ k : Fin Q.n,
        ENNReal.ofReal |subRectIncrement {i} f (P.cellLower (e k) z) (P.cellUpper (e k) z) z| =
          edist (g (u (k.1 + 1))) (g (u k.1)) := fun k ↦ by
      rw [hinc]
      have hlow : P.cellLower (e k) z i = u k.1 := by
        rw [SubGridPartition.cellLower_of_mem _ _ z (Finset.mem_singleton_self i),
          Partition1D.lower_apply]
        have hk : k.1 ≤ Q.n := k.2.le
        simp only [u, hk, ↓reduceDIte]
        exact congrArg Q.pts (Fin.ext rfl)
      have hup : P.cellUpper (e k) z i = u (k.1 + 1) := by
        rw [SubGridPartition.cellUpper_of_mem _ _ z (Finset.mem_singleton_self i),
          Partition1D.upper_apply]
        have hk1 : k.1 + 1 ≤ Q.n := k.2
        simp only [u, hk1, ↓reduceDIte]
        exact congrArg Q.pts (Fin.ext rfl)
      rw [hlow, hup]
    simp_rw [hterms]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ edist (g (u (r + 1))) (g (u r))) Q.n]
    exact eVariationOn.sum_le hu_m hu_s
  · let P : SubGridPartition {i} s t := fun q ↦
      have hqi : q.1 = i := Finset.mem_singleton.mp q.2
      { n := m + 2
        pts := fun j ↦ if j.1 = 0 then s q.1 else if j.1 ≤ m + 1 then u (j.1 - 1) else t q.1
        first_eq := by simp
        last_eq := by
          have h2 : ¬(m + 2 ≤ m + 1) := by omega
          simp [Fin.val_last, h2]
        mono := fun x y hxy ↦ by
          have hx := x.2; have hy := y.2; have hle : x.1 ≤ y.1 := hxy
          dsimp only; split_ifs
          · exact le_rfl
          · rw [hqi]; exact (hu_mem _).1
          · rw [hqi]; exact hst
          · omega
          · exact hu_mono (by omega)
          · rw [hqi]; exact (hu_mem _).2
          · omega
          · omega
          · exact le_rfl }
    refine le_trans ?_ (le_iSup (fun Q : SubGridPartition {i} s t ↦
      ENNReal.ofReal (subPartitionVariation Q f z)) P)
    rw [ofReal_subPartitionVariation_of_nonempty (Finset.singleton_nonempty i)]
    let emb : ℕ → P.Idx := fun r _ ↦
      if hr : r < m then ⟨r + 1, by dsimp [P]; omega⟩ else ⟨0, by dsimp [P]; omega⟩
    have hinj : Set.InjOn emb (Finset.range m) := by
      intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      have hval := congrArg Fin.val (congrFun heq ⟨i, Finset.mem_singleton_self i⟩)
      simp only [emb, hr₁, hr₂, ↓reduceDIte] at hval; omega
    calc
      (∑ r ∈ Finset.range m, edist (g (u (r + 1))) (g (u r))) =
          ∑ r ∈ Finset.range m, ENNReal.ofReal
            |subRectIncrement {i} f (P.cellLower (emb r) z) (P.cellUpper (emb r) z) z| := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr; rw [hinc]
        have hlow : P.cellLower (emb r) z i = u r := by
          rw [SubGridPartition.cellLower_of_mem _ _ z (Finset.mem_singleton_self i),
            Partition1D.lower_apply]
          have h2 : r + 1 ≤ m + 1 := by omega
          simp [P, emb, hr, h2]
        have hup : P.cellUpper (emb r) z i = u (r + 1) := by
          rw [SubGridPartition.cellUpper_of_mem _ _ z (Finset.mem_singleton_self i),
            Partition1D.upper_apply]
          have h2 : r + 1 + 1 ≤ m + 1 := by omega
          simp [P, emb, hr, h2]
        rw [hlow, hup]
      _ = ∑ c ∈ (Finset.range m).image emb,
            ENNReal.ofReal |subRectIncrement {i} f (P.cellLower c z) (P.cellUpper c z) z| :=
        (Finset.sum_image (f := fun c : P.Idx ↦
          ENNReal.ofReal |subRectIncrement {i} f (P.cellLower c z) (P.cellUpper c z) z|) hinj).symm
      _ ≤ ∑ c : P.Idx,
            ENNReal.ofReal |subRectIncrement {i} f (P.cellLower c z) (P.cellUpper c z) z| :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le

/-- In dimension `N = 1`, Vitali variation and Hardy-Krause variation coincide identically. -/
theorem eVitaliVariation_eq_eHKVariation_one (f : (Fin 1 → ℝ) → ℝ) (s t : Fin 1 → ℝ) :
    eVitaliVariation f s t = eHKVariation f s t := by
  have hpow : (Finset.univ : Finset (Fin 1)).powerset.erase ∅ = {Finset.univ} := by decide
  rw [eHKVariation_def, hpow, Finset.sum_singleton, eVitaliVariation_def]

/-- In dimension `N = 1` for `s 0 ≤ t 0`, `eVitaliVariation f s t` equals Mathlib's univariate
total variation `eVariationOn (fun x ↦ f (fun _ ↦ x)) (Set.Icc (s 0) (t 0))`. -/
theorem eVitaliVariation_one_eq_eVariationOn (f : (Fin 1 → ℝ) → ℝ) {s t : Fin 1 → ℝ}
    (hs : s 0 ≤ t 0) :
    eVitaliVariation f s t =
      eVariationOn (fun x : ℝ ↦ f (fun _ ↦ x)) (Set.Icc (s 0) (t 0)) := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have hfun : (fun c : ℝ ↦ f (Function.update t 0 c)) = fun x : ℝ ↦ f (fun _ ↦ x) := by
    ext x; congr 1; ext k; fin_cases k; simp
  rw [eVitaliVariation_def, huniv, eSubVitaliVariation_singleton_eq_eVariationOn 0 f s t t hs, hfun]

/-- Anchor comparison inequality between `y ∈ hyperrect s t` and `z ∈ hyperrect s t`. -/
theorem eSubVitaliVariation_le_sum_powerset_compl {v : Finset (Fin N)} (hv : v.Nonempty)
    (f : (Fin N → ℝ) → ℝ) {s t y z : Fin N → ℝ}
    (hy : y ∈ hyperrect s t) (hz : z ∈ hyperrect s t) :
    eSubVitaliVariation v f s t y ≤
      ∑ u ∈ vᶜ.powerset, eSubVitaliVariation (v ∪ u) f s t z := by
  have hst : ∀ i, s i ≤ t i := fun i ↦
    (mem_hyperrect_iff.mp hy i).1.trans (mem_hyperrect_iff.mp hy i).2
  rw [eSubVitaliVariation_of_nonempty hv]; refine iSup_le fun P ↦ ?_
  rw [ofReal_subPartitionVariation_of_nonempty hv]
  have hcell : ∀ c : P.Idx,
      ENNReal.ofReal |subRectIncrement v f (P.cellLower c y) (P.cellUpper c y) y| ≤
        ∑ u ∈ vᶜ.powerset, ENNReal.ofReal |subRectIncrement (v ∪ u) f
          (coordSplice v (P.cellLower c y) y) (coordSplice v (P.cellUpper c y) z) z| := by
    intro c
    let G : (Fin N → ℝ) → ℝ := subRectIncrement v f (P.cellLower c y) (P.cellUpper c y)
    have hexp := sum_powerset_neg_one_pow_mul_subRectIncrement_self vᶜ G y z
    have hlhs : G (coordSplice vᶜ y z) =
        subRectIncrement v f (P.cellLower c y) (P.cellUpper c y) y :=
      subRectIncrement_congr_compl _ _ _ fun i hi ↦ by simp [Finset.mem_compl.mpr hi]
    rw [hlhs] at hexp
    have hterm : ∀ u ∈ vᶜ.powerset,
        |(-1 : ℝ) ^ u.card * subRectIncrement u G y z z| =
          |subRectIncrement (v ∪ u) f (coordSplice v (P.cellLower c y) y)
            (coordSplice v (P.cellUpper c y) z) z| := by
      intro u hu
      have hdisj : Disjoint v u := Finset.disjoint_left.mpr fun x hxv hxu ↦
        (Finset.mem_compl.mp (Finset.mem_powerset.mp hu hxu)) hxv
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      let A := coordSplice v (P.cellLower c y) y
      let B := coordSplice v (P.cellUpper c y) z
      have hG : G = subRectIncrement v f A B := funext fun _ ↦
        subRectIncrement_congr (fun _ ↦ rfl) (fun i hi ↦ by simp [A, hi])
          (fun i hi ↦ by simp [B, hi]) (fun _ _ ↦ rfl)
      have huAB : subRectIncrement u G y z z =
          subRectIncrement u (subRectIncrement v f A B) A B z := by
        rw [hG]
        exact subRectIncrement_congr (fun _ ↦ rfl)
          (fun i hi ↦ by simp [A, Finset.disjoint_right.mp hdisj hi])
          (fun i hi ↦ by simp [B, Finset.disjoint_right.mp hdisj hi]) (fun _ _ ↦ rfl)
      rw [huAB, subRectIncrement_disjoint_union hdisj f A B z]
    rw [← hexp, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    exact ENNReal.ofReal_le_ofReal
      ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl hterm)))
  calc
    (∑ c : P.Idx, ENNReal.ofReal |subRectIncrement v f (P.cellLower c y) (P.cellUpper c y) y|) ≤
        ∑ c : P.Idx, ∑ u ∈ vᶜ.powerset, ENNReal.ofReal |subRectIncrement (v ∪ u) f
          (coordSplice v (P.cellLower c y) y) (coordSplice v (P.cellUpper c y) z) z| :=
      Finset.sum_le_sum fun c _ ↦ hcell c
    _ = ∑ u ∈ vᶜ.powerset, ∑ c : P.Idx, ENNReal.ofReal |subRectIncrement (v ∪ u) f
          (coordSplice v (P.cellLower c y) y) (coordSplice v (P.cellUpper c y) z) z| :=
      Finset.sum_comm
    _ ≤ ∑ u ∈ vᶜ.powerset, eSubVitaliVariation (v ∪ u) f s t z := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hvu_ne : (v ∪ u).Nonempty := hv.mono Finset.subset_union_left
      let Q := P.extendToSuperset (w := v ∪ u) (fun i _ ↦ hst i)
      let eQ := P.extendToSupersetIdxEquiv (Finset.subset_union_left (s₂ := u)) (fun i _ ↦ hst i)
      rw [← sum_eSubVitaliVariation_cells (v ∪ u) f Q z, ← Equiv.sum_comp eQ]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      refine ofReal_abs_subRectIncrement_le_eSubVitaliVariation hvu_ne f z (fun i hi ↦ ?_)
        (fun i hi ↦ ?_)
      · rw [P.extendToSuperset_cellLower _ _ c z hi, P.extendToSuperset_cellUpper _ _ c z hi]
        by_cases hiv : i ∈ v
        · simp [hiv, (P ⟨i, hiv⟩).lower_le_upper (c ⟨i, hiv⟩)]
        · simpa [hiv] using mem_hyperrect_iff.mp hy i
      · rw [P.extendToSuperset_cellLower _ _ c z hi, P.extendToSuperset_cellUpper _ _ c z hi]
        by_cases hiv : i ∈ v
        · simp [hiv, (P ⟨i, hiv⟩).lower_le_upper (c ⟨i, hiv⟩)]
        · simpa [hiv] using mem_hyperrect_iff.mp hz i

/-- For any nonempty `v` and any `y, z ∈ hyperrect s t`, `eSubVitaliVariation v f s t y` is
bounded by the `z`-anchored Hardy-Krause sum. -/
theorem eSubVitaliVariation_le_sum_anchor {v : Finset (Fin N)} (hv : v.Nonempty)
    (f : (Fin N → ℝ) → ℝ) {s t y z : Fin N → ℝ}
    (hy : y ∈ hyperrect s t) (hz : z ∈ hyperrect s t) :
    eSubVitaliVariation v f s t y ≤
      ∑ w ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, eSubVitaliVariation w f s t z := by
  refine (eSubVitaliVariation_le_sum_powerset_compl hv f hy hz).trans ?_
  have hinj : Set.InjOn (fun u ↦ v ∪ u) vᶜ.powerset := by
    intro u₁ hu₁ u₂ hu₂ heq; dsimp only at heq
    have hd₁ : Disjoint v u₁ := Finset.disjoint_left.mpr fun x hxv hxu ↦
      (Finset.mem_compl.mp (Finset.mem_powerset.mp hu₁ hxu)) hxv
    have hd₂ : Disjoint v u₂ := Finset.disjoint_left.mpr fun x hxv hxu ↦
      (Finset.mem_compl.mp (Finset.mem_powerset.mp hu₂ hxu)) hxv
    rw [← Finset.union_sdiff_cancel_left hd₁, ← Finset.union_sdiff_cancel_left hd₂, heq]
  rw [← Finset.sum_image (f := fun w ↦ eSubVitaliVariation w f s t z) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_) (fun _ _ _ ↦ zero_le)
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw
  exact Finset.mem_erase.mpr
    ⟨(hv.mono Finset.subset_union_left).ne_empty, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩

/-- Every `z ∈ hyperrect s t` yields `eSubVitaliVariation v f s t z ≤ eHKVariation f s t`. -/
theorem eSubVitaliVariation_le_eHKVariation_of_mem_hyperrect {v : Finset (Fin N)}
    (hv : v.Nonempty) (f : (Fin N → ℝ) → ℝ) {s t z : Fin N → ℝ} (hz : z ∈ hyperrect s t) :
    eSubVitaliVariation v f s t z ≤ eHKVariation f s t :=
  eSubVitaliVariation_le_sum_anchor hv f hz (right_mem_hyperrect fun i ↦
    (mem_hyperrect_iff.mp hz i).1.trans (mem_hyperrect_iff.mp hz i).2)

theorem MemBVHK.memSubBV_of_mem_hyperrect {f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hf : MemBVHK f s t) {v : Finset (Fin N)} (hv : v.Nonempty) {z : Fin N → ℝ}
    (hz : z ∈ hyperrect s t) : MemSubBV v f s t z :=
  (eSubVitaliVariation_le_eHKVariation_of_mem_hyperrect hv f hz).trans_lt hf

/-- Anchor-point invariance of `MemBVHK` across `z ∈ hyperrect s t`. -/
theorem memBVHK_iff_anchor {f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ} (hz : z ∈ hyperrect s t) :
    MemBVHK f s t ↔
      (∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, eSubVitaliVariation v f s t z) <
        ⊤ := by
  have ht : t ∈ hyperrect s t := right_mem_hyperrect fun i ↦
    (mem_hyperrect_iff.mp hz i).1.trans (mem_hyperrect_iff.mp hz i).2
  rw [memBVHK_iff_lt_top, eHKVariation_def, ENNReal.sum_lt_top, ENNReal.sum_lt_top]
  exact ⟨fun h v hv ↦ (eSubVitaliVariation_le_sum_anchor
      (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1) f hz ht).trans_lt
      (ENNReal.sum_lt_top.mpr h),
    fun h v hv ↦ (eSubVitaliVariation_le_sum_anchor
      (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1) f ht hz).trans_lt
      (ENNReal.sum_lt_top.mpr h)⟩

theorem MemBVHK.hkVariation_eq_sum {f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (hf : MemBVHK f s t) :
    hkVariation f s t =
      ∑ v ∈ (Finset.univ : Finset (Fin N)).powerset.erase ∅, subVitaliVariation v f s t t := by
  rw [hkVariation_def, eHKVariation_def, ENNReal.toReal_sum]
  · rfl
  · exact fun v hv ↦ ((ENNReal.sum_lt_top.mp hf) v hv).ne

/-- Pointwise supremum bound for `f ∈ BVHK[s, t]`: `|f x| ≤ |f t| + hkVariation f s t` on
`hyperrect s t`. -/
theorem MemBVHK.abs_le_add_hkVariation {f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hst : ∀ i, s i ≤ t i) (hf : MemBVHK f s t) {x : Fin N → ℝ} (hx : x ∈ hyperrect s t) :
    |f x| ≤ |f t| + hkVariation f s t := by
  have hexp := sum_univ_neg_one_pow_mul_subRectIncrement f x t
  have huniv_eq : (Finset.univ : Finset (Finset (Fin N))) =
      (Finset.univ : Finset (Fin N)).powerset := by ext v; simp
  rw [huniv_eq, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)] at hexp
  simp only [Finset.card_empty, pow_zero, one_mul, subRectIncrement_empty] at hexp
  rw [← hexp]; refine (abs_add_le _ _).trans (add_le_add_right ?_ _); rw [hf.hkVariation_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv ↦ ?_)
  have hv_ne : v.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hv).1
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hle := ofReal_abs_subRectIncrement_le_eSubVitaliVariation hv_ne f t
    (fun i _ ↦ mem_hyperrect_iff.mp hx i) (fun i _ ↦ ⟨hst i, le_rfl⟩)
  exact (ENNReal.ofReal_le_iff_le_toReal (memBVHK_iff.mp hf v hv_ne).ne).mp hle

end Variation

/-! ### Algebra closure of Vitali and Hardy-Krause bounded variation -/

section Algebra

variable {N : ℕ}

theorem eSubVitaliVariation_const (v : Finset (Fin N)) (c : ℝ) (s t z : Fin N → ℝ) :
    eSubVitaliVariation v (fun _ ↦ c) s t z = 0 := by
  by_cases hv : v = ∅
  · subst hv; simp
  have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
  rw [eSubVitaliVariation_of_nonempty hv_ne]
  refine nonpos_iff_eq_zero.mp (iSup_le fun P ↦ ?_)
  rw [ofReal_subPartitionVariation_of_nonempty hv_ne]
  simp [subRectIncrement_const_of_nonempty hv_ne]

@[simp] theorem eHKVariation_const (c : ℝ) (s t : Fin N → ℝ) :
    eHKVariation (fun _ ↦ c) s t = 0 := by simp [eHKVariation_def, eSubVitaliVariation_const]
@[simp] theorem hkVariation_const (c : ℝ) (s t : Fin N → ℝ) :
    hkVariation (fun _ ↦ c) s t = 0 := by simp [hkVariation_def]
theorem memBVHK_const (c : ℝ) (s t : Fin N → ℝ) : MemBVHK (fun _ ↦ c) s t := by simp [MemBVHK]
theorem memBV_const (c : ℝ) (s t : Fin N → ℝ) : MemBV (fun _ ↦ c) s t :=
  (memBVHK_const c s t).memBV

theorem eSubVitaliVariation_const_mul_le (v : Finset (Fin N)) (a : ℝ) (f : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) :
    eSubVitaliVariation v (fun x ↦ a * f x) s t z ≤
      ENNReal.ofReal |a| * eSubVitaliVariation v f s t z := by
  by_cases hv : v = ∅
  · subst hv; simp
  have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
  rw [eSubVitaliVariation_of_nonempty hv_ne]
  refine iSup_le fun P ↦ ?_
  rw [ofReal_subPartitionVariation_of_nonempty hv_ne]
  have hmul : (∑ c : P.Idx, ENNReal.ofReal
      |subRectIncrement v (fun x ↦ a * f x) (P.cellLower c z) (P.cellUpper c z) z|) =
      ENNReal.ofReal |a| * ENNReal.ofReal (subPartitionVariation P f z) := by
    rw [ofReal_subPartitionVariation_of_nonempty hv_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [subRectIncrement_const_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg a)]
  rw [hmul]
  exact mul_le_mul_of_nonneg_left (ofReal_subPartitionVariation_le P f z) zero_le

theorem MemSubBV.const_mul {v : Finset (Fin N)} {f : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hf : MemSubBV v f s t z) (a : ℝ) : MemSubBV v (fun x ↦ a * f x) s t z :=
  (eSubVitaliVariation_const_mul_le v a f s t z).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

theorem MemBV.const_mul {f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (hf : MemBV f s t) (a : ℝ) :
    MemBV (fun x ↦ a * f x) s t := MemSubBV.const_mul hf a

theorem MemBVHK.const_mul {f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (hf : MemBVHK f s t) (a : ℝ) :
    MemBVHK (fun x ↦ a * f x) s t :=
  memBVHK_iff.mpr fun v hv ↦ (memBVHK_iff.mp hf v hv).const_mul a

theorem MemBVHK.mul_const {f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (hf : MemBVHK f s t) (a : ℝ) :
    MemBVHK (fun x ↦ f x * a) s t := by
  simpa only [mul_comm] using hf.const_mul a

theorem MemBVHK.neg {f : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (hf : MemBVHK f s t) :
    MemBVHK (fun x ↦ -f x) s t := by simpa using hf.const_mul (-1)

theorem eSubVitaliVariation_add_le (v : Finset (Fin N)) (f g : (Fin N → ℝ) → ℝ)
    (s t z : Fin N → ℝ) :
    eSubVitaliVariation v (fun x ↦ f x + g x) s t z ≤
      eSubVitaliVariation v f s t z + eSubVitaliVariation v g s t z := by
  by_cases hv : v = ∅
  · subst hv; simp
  have hv_ne := Finset.nonempty_iff_ne_empty.mpr hv
  rw [eSubVitaliVariation_of_nonempty hv_ne]; refine iSup_le fun P ↦ ?_
  rw [ofReal_subPartitionVariation_of_nonempty hv_ne]
  calc
    (∑ c : P.Idx, ENNReal.ofReal
        |subRectIncrement v (fun x ↦ f x + g x) (P.cellLower c z) (P.cellUpper c z) z|) ≤
        (∑ c : P.Idx, ENNReal.ofReal
          |subRectIncrement v f (P.cellLower c z) (P.cellUpper c z) z|) +
          ∑ c : P.Idx, ENNReal.ofReal
            |subRectIncrement v g (P.cellLower c z) (P.cellUpper c z) z| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [subRectIncrement_add, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal (subPartitionVariation P f z) +
          ENNReal.ofReal (subPartitionVariation P g z) := by
      rw [← ofReal_subPartitionVariation_of_nonempty hv_ne,
        ← ofReal_subPartitionVariation_of_nonempty hv_ne]
    _ ≤ eSubVitaliVariation v f s t z + eSubVitaliVariation v g s t z :=
      add_le_add (ofReal_subPartitionVariation_le P f z) (ofReal_subPartitionVariation_le P g z)

theorem eHKVariation_add_le (f g : (Fin N → ℝ) → ℝ) (s t : Fin N → ℝ) :
    eHKVariation (fun x ↦ f x + g x) s t ≤ eHKVariation f s t + eHKVariation g s t := by
  rw [eHKVariation_def, eHKVariation_def, eHKVariation_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ ↦ eSubVitaliVariation_add_le v f g s t t

theorem MemSubBV.add {v : Finset (Fin N)} {f g : (Fin N → ℝ) → ℝ} {s t z : Fin N → ℝ}
    (hf : MemSubBV v f s t z) (hg : MemSubBV v g s t z) :
    MemSubBV v (fun x ↦ f x + g x) s t z :=
  (eSubVitaliVariation_add_le v f g s t z).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

theorem MemBV.add {f g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hf : MemBV f s t) (hg : MemBV g s t) : MemBV (fun x ↦ f x + g x) s t :=
  MemSubBV.add hf hg

/-- Closure of `MemBVHK` under pointwise addition. -/
theorem MemBVHK.add {f g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hf : MemBVHK f s t) (hg : MemBVHK g s t) : MemBVHK (fun x ↦ f x + g x) s t :=
  (eHKVariation_add_le f g s t).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

theorem MemBVHK.sub {f g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ}
    (hf : MemBVHK f s t) (hg : MemBVHK g s t) : MemBVHK (fun x ↦ f x - g x) s t := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Multivariate discrete Leibniz formula expanding `subRectIncrement v (f * g) a b r` over
`u ⊆ v`. -/
theorem subRectIncrement_mul (v : Finset (Fin N)) (f g : (Fin N → ℝ) → ℝ) (a b r : Fin N → ℝ) :
    subRectIncrement v (fun x ↦ f x * g x) a b r =
      ∑ u ∈ v.powerset,
        subRectIncrement u f a b (coordSplice (v \ u) a r) *
          subRectIncrement (v \ u) g a b (coordSplice u b r) := by
  induction v using Finset.induction_on generalizing r with
  | empty => simp
  | insert j w hj ih =>
      rw [subRectIncrement_insert hj, coordDiff_apply, ih, ih, ← Finset.sum_sub_distrib,
        Finset.sum_powerset_insert hj, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hju : j ∉ u := fun h ↦ hj (Finset.mem_powerset.mp hu h)
      have hjwu : j ∉ w \ u := fun h ↦ hj (Finset.mem_sdiff.mp h).1
      have hsdiff1 : insert j w \ u = insert j (w \ u) := by
        ext k; by_cases hk : k = j <;> simp [hk, hju]
      have hsdiff2 : insert j w \ insert j u = w \ u := by
        ext k; by_cases hk : k = j <;> simp [hk, hj]
      have hspA : ∀ y : ℝ,
          coordSplice (w \ u) a (Function.update r j y) =
            Function.update (coordSplice (w \ u) a r) j y := fun y ↦ by
        ext k; by_cases hk : k = j
        · subst hk; simp [hjwu]
        · simp [coordSplice_apply, Function.update, hk]
      have hspB : ∀ y : ℝ,
          coordSplice u b (Function.update r j y) =
            Function.update (coordSplice u b r) j y := fun y ↦ by
        ext k; by_cases hk : k = j
        · subst hk; simp [hju]
        · simp [coordSplice_apply, Function.update, hk]
      have hupdA : Function.update (coordSplice (w \ u) a r) j (a j) =
          coordSplice (insert j (w \ u)) a r := by
        ext k; by_cases hk : k = j
        · subst hk; simp
        · simp [coordSplice_apply, Function.update, hk]
      have hupdB : Function.update (coordSplice u b r) j (b j) =
          coordSplice (insert j u) b r := by
        ext k; by_cases hk : k = j
        · subst hk; simp
        · simp [coordSplice_apply, Function.update, hk]
      rw [hsdiff1, hsdiff2, subRectIncrement_insert hjwu, subRectIncrement_insert hju,
        coordDiff_apply, coordDiff_apply, hspA (b j), hspA (a j), hspB (b j), hspB (a j),
        ← hupdA, ← hupdB]
      ring

/-- Pointwise product closure of `BVHK[s, t]`: if `f, g ∈ BVHK[s, t]` on `s ≤ t`, then
`f * g ∈ BVHK[s, t]`. -/
theorem MemBVHK.mul {f g : (Fin N → ℝ) → ℝ} {s t : Fin N → ℝ} (hst : ∀ i, s i ≤ t i)
    (hf : MemBVHK f s t) (hg : MemBVHK g s t) : MemBVHK (fun x ↦ f x * g x) s t := by
  let Mf : ℝ := |f t| + hkVariation f s t
  let Mg : ℝ := |g t| + hkVariation g s t
  have hMf_mem : ∀ x ∈ hyperrect s t, |f x| ≤ Mf := fun _ hx ↦ hf.abs_le_add_hkVariation hst hx
  have hMg_mem : ∀ x ∈ hyperrect s t, |g x| ≤ Mg := fun _ hx ↦ hg.abs_le_add_hkVariation hst hx
  have ht_mem : t ∈ hyperrect s t := right_mem_hyperrect hst
  refine memBVHK_iff.mpr fun v hv ↦ ?_
  let B : Finset (Fin N) → ℝ≥0∞ := fun u ↦
    if u = ∅ then ENNReal.ofReal Mf * eHKVariation g s t
    else if v \ u = ∅ then eHKVariation f s t * ENNReal.ofReal Mg
    else ((2 ^ (v \ u).card : ℕ) : ℝ≥0∞) * eHKVariation f s t * eHKVariation g s t
  have hB_lt : (∑ u ∈ v.powerset, B u) < ⊤ := by
    refine ENNReal.sum_lt_top.mpr fun u _ ↦ ?_
    dsimp only [B]; split_ifs
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg
    · exact ENNReal.mul_lt_top hf ENNReal.ofReal_lt_top
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hf) hg
  refine lt_of_le_of_lt ?_ hB_lt
  rw [eSubVitaliVariation_of_nonempty hv]; refine iSup_le fun P ↦ ?_
  rw [ofReal_subPartitionVariation_of_nonempty hv]
  have hcell : ∀ c : P.Idx,
      ENNReal.ofReal
          |subRectIncrement v (fun x ↦ f x * g x) (P.cellLower c t) (P.cellUpper c t) t| ≤
        ∑ u ∈ v.powerset,
          ENNReal.ofReal |subRectIncrement u f (P.cellLower c t) (P.cellUpper c t)
              (coordSplice (v \ u) (P.cellLower c t) t)| *
            ENNReal.ofReal |subRectIncrement (v \ u) g (P.cellLower c t) (P.cellUpper c t)
              (coordSplice u (P.cellUpper c t) t)| := fun c ↦ by
    rw [subRectIncrement_mul]
    have hnn : ∀ u ∈ v.powerset, 0 ≤ |subRectIncrement u f (P.cellLower c t) (P.cellUpper c t)
        (coordSplice (v \ u) (P.cellLower c t) t)| *
        |subRectIncrement (v \ u) g (P.cellLower c t) (P.cellUpper c t)
          (coordSplice u (P.cellUpper c t) t)| := fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    simp_rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    refine ENNReal.ofReal_le_ofReal ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
  refine (Finset.sum_le_sum fun c _ ↦ hcell c).trans (Finset.sum_comm.le.trans ?_)
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have hu_sub : u ⊆ v := Finset.mem_powerset.mp hu
  have hcellL_mem : ∀ c : P.Idx, P.cellLower c t ∈ hyperrect s t := fun c ↦ by
    rw [mem_hyperrect_iff]; intro i
    by_cases hi : i ∈ v
    · simpa [hi] using (P ⟨i, hi⟩).lower_mem_Icc (c ⟨i, hi⟩)
    · simpa [hi] using mem_hyperrect_iff.mp ht_mem i
  by_cases hu0 : u = ∅
  · subst hu0
    simp only [B, ↓reduceIte, Finset.sdiff_empty, subRectIncrement_empty, coordSplice_empty]
    calc
      (∑ c : P.Idx, ENNReal.ofReal |f (coordSplice v (P.cellLower c t) t)| *
          ENNReal.ofReal |subRectIncrement v g (P.cellLower c t) (P.cellUpper c t) t|) ≤
          ∑ c : P.Idx, ENNReal.ofReal Mf *
            ENNReal.ofReal |subRectIncrement v g (P.cellLower c t) (P.cellUpper c t) t| := by
        refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (hMf_mem _ ?_)) zero_le
        rw [mem_hyperrect_iff]; intro i
        by_cases hi : i ∈ v
        · simpa [hi] using (P ⟨i, hi⟩).lower_mem_Icc (c ⟨i, hi⟩)
        · simp [hi, hst i]
      _ = ENNReal.ofReal Mf * ENNReal.ofReal (subPartitionVariation P g t) := by
        rw [← Finset.mul_sum, ofReal_subPartitionVariation_of_nonempty hv]
      _ ≤ ENNReal.ofReal Mf * eHKVariation g s t :=
        mul_le_mul_of_nonneg_left ((ofReal_subPartitionVariation_le P g t).trans
          (eSubVitaliVariation_le_eHKVariation_of_mem_hyperrect hv g ht_mem)) zero_le
  by_cases hvu0 : v \ u = ∅
  · have huv : u = v := le_antisymm hu_sub (Finset.sdiff_eq_empty_iff_subset.mp hvu0)
    subst huv
    simp only [B, hu0, Finset.sdiff_self, ↓reduceIte, subRectIncrement_empty, coordSplice_empty]
    calc
      (∑ c : P.Idx, ENNReal.ofReal |subRectIncrement u f (P.cellLower c t) (P.cellUpper c t) t| *
          ENNReal.ofReal |g (coordSplice u (P.cellUpper c t) t)|) ≤
          ∑ c : P.Idx, ENNReal.ofReal |subRectIncrement u f (P.cellLower c t) (P.cellUpper c t) t| *
            ENNReal.ofReal Mg := by
        refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
          (ENNReal.ofReal_le_ofReal (hMg_mem _ ?_)) zero_le
        rw [mem_hyperrect_iff]; intro i
        by_cases hi : i ∈ u
        · simpa [hi] using (P ⟨i, hi⟩).upper_mem_Icc (c ⟨i, hi⟩)
        · simp [hi, hst i]
      _ = ENNReal.ofReal (subPartitionVariation P f t) * ENNReal.ofReal Mg := by
        rw [← Finset.sum_mul, ofReal_subPartitionVariation_of_nonempty hv]
      _ ≤ eHKVariation f s t * ENNReal.ofReal Mg :=
        mul_le_mul_of_nonneg_right ((ofReal_subPartitionVariation_le P f t).trans
          (eSubVitaliVariation_le_eHKVariation_of_mem_hyperrect hv f ht_mem)) zero_le
  simp only [B, hu0, hvu0, ↓reduceIte]
  have hu_ne : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hu0
  have hvu_ne : (v \ u).Nonempty := Finset.nonempty_iff_ne_empty.mpr hvu0
  let Pu : SubGridPartition u s t := fun m ↦ P ⟨m.1, hu_sub m.2⟩
  let Pvu : SubGridPartition (v \ u) s t := fun m ↦ P ⟨m.1, (Finset.mem_sdiff.mp m.2).1⟩
  let eProd : P.Idx ≃ Pu.Idx × Pvu.Idx :=
    { toFun := fun c ↦ (fun m ↦ c ⟨m.1, hu_sub m.2⟩, fun m ↦ c ⟨m.1, (Finset.mem_sdiff.mp m.2).1⟩)
      invFun := fun p m ↦
        if hmu : m.1 ∈ u then p.1 ⟨m.1, hmu⟩ else p.2 ⟨m.1, Finset.mem_sdiff.mpr ⟨m.2, hmu⟩⟩
      left_inv := fun c ↦ by ext m; by_cases hmu : m.1 ∈ u <;> simp [hmu]
      right_inv := fun ⟨cu, cvu⟩ ↦ Prod.ext (by ext m; simp [m.2])
        (by ext m; simp [(Finset.mem_sdiff.mp m.2).2]) }
  rw [← Equiv.sum_comp eProd.symm, Fintype.sum_prod_type]
  let Qu : ∀ w : Finset (Fin N), SubGridPartition (u ∪ w) s t :=
    fun w ↦ Pu.extendToSuperset (w := u ∪ w) (fun i _ ↦ hst i)
  let eQu : ∀ w : Finset (Fin N), Pu.Idx ≃ (Qu w).Idx :=
    fun w ↦ Pu.extendToSupersetIdxEquiv (Finset.subset_union_left (s₂ := w)) (fun i _ ↦ hst i)
  let M : Pu.Idx → ℝ≥0∞ := fun cu ↦
    ∑ w ∈ (v \ u).powerset,
      eSubVitaliVariation (u ∪ w) f ((Qu w).cellLower (eQu w cu) t)
        ((Qu w).cellUpper (eQu w cu) t) t
  have hfactor1 : ∀ (cu : Pu.Idx) (cvu : Pvu.Idx),
      ENNReal.ofReal |subRectIncrement u f (P.cellLower (eProd.symm (cu, cvu)) t)
          (P.cellUpper (eProd.symm (cu, cvu)) t)
          (coordSplice (v \ u) (P.cellLower (eProd.symm (cu, cvu)) t) t)| ≤ M cu := by
    intro cu cvu
    let c := eProd.symm (cu, cvu)
    let G : (Fin N → ℝ) → ℝ := subRectIncrement u f (Pu.cellLower cu t) (Pu.cellUpper cu t)
    have hexp := sum_powerset_neg_one_pow_mul_subRectIncrement_self (v \ u) G (P.cellLower c t) t
    have hlhs : G (coordSplice (v \ u) (P.cellLower c t) t) =
        subRectIncrement u f (P.cellLower c t) (P.cellUpper c t)
          (coordSplice (v \ u) (P.cellLower c t) t) :=
      subRectIncrement_congr (fun _ ↦ rfl)
        (fun i hi ↦ by simp [Pu, c, eProd, hi, hu_sub hi])
        (fun i hi ↦ by simp [Pu, c, eProd, hi, hu_sub hi]) (fun _ _ ↦ rfl)
    rw [hlhs] at hexp
    have hterm : ∀ w ∈ (v \ u).powerset,
        ENNReal.ofReal |(-1 : ℝ) ^ w.card * subRectIncrement w G (P.cellLower c t) t t| ≤
          eSubVitaliVariation (u ∪ w) f ((Qu w).cellLower (eQu w cu) t)
            ((Qu w).cellUpper (eQu w cu) t) t := by
      intro w hw
      have hdisj : Disjoint u w := Finset.disjoint_left.mpr fun x hxu hxw ↦
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hw hxw)).2 hxu
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      let A := coordSplice u (Pu.cellLower cu t) (P.cellLower c t)
      let B' := coordSplice u (Pu.cellUpper cu t) t
      have hG : G = subRectIncrement u f A B' := funext fun _ ↦
        subRectIncrement_congr (fun _ ↦ rfl) (fun i hi ↦ by simp [A, hi])
          (fun i hi ↦ by simp [B', hi]) (fun _ _ ↦ rfl)
      have hwAB : subRectIncrement w G (P.cellLower c t) t t =
          subRectIncrement (u ∪ w) f A B' t := by
        rw [hG, ← subRectIncrement_disjoint_union hdisj f A B' t]
        exact subRectIncrement_congr (fun _ ↦ rfl)
          (fun i hi ↦ by simp [A, Finset.disjoint_right.mp hdisj hi])
          (fun i hi ↦ by simp [B', Finset.disjoint_right.mp hdisj hi]) (fun _ _ ↦ rfl)
      rw [hwAB]
      have huw_ne : (u ∪ w).Nonempty := hu_ne.mono Finset.subset_union_left
      refine ofReal_abs_subRectIncrement_le_eSubVitaliVariation huw_ne f t
        (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · rw [Pu.extendToSuperset_cellLower _ _ cu t hi, Pu.extendToSuperset_cellUpper _ _ cu t hi]
        by_cases hiu : i ∈ u
        · simp [A, hiu, (Pu ⟨i, hiu⟩).lower_le_upper (cu ⟨i, hiu⟩)]
        · simpa [A, hiu] using mem_hyperrect_iff.mp (hcellL_mem c) i
      · rw [Pu.extendToSuperset_cellLower _ _ cu t hi, Pu.extendToSuperset_cellUpper _ _ cu t hi]
        by_cases hiu : i ∈ u
        · simp [B', hiu, (Pu ⟨i, hiu⟩).lower_le_upper (cu ⟨i, hiu⟩)]
        · simp [B', hiu, hst i]
    rw [← hexp]
    refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    exact Finset.sum_le_sum hterm
  have hfactor2 : ∀ cu : Pu.Idx,
      (∑ cvu : Pvu.Idx, ENNReal.ofReal
        |subRectIncrement (v \ u) g (P.cellLower (eProd.symm (cu, cvu)) t)
          (P.cellUpper (eProd.symm (cu, cvu)) t)
          (coordSplice u (P.cellUpper (eProd.symm (cu, cvu)) t) t)|) ≤
        eHKVariation g s t := by
    intro cu
    let z₂ := Pu.cellUpper cu t
    have hz₂ : z₂ ∈ hyperrect s t := by
      rw [mem_hyperrect_iff]; intro i
      by_cases hiu : i ∈ u
      · simpa [z₂, hiu] using (Pu ⟨i, hiu⟩).upper_mem_Icc (cu ⟨i, hiu⟩)
      · simpa [z₂, hiu] using mem_hyperrect_iff.mp ht_mem i
    have heq : ∀ cvu : Pvu.Idx,
        subRectIncrement (v \ u) g (P.cellLower (eProd.symm (cu, cvu)) t)
            (P.cellUpper (eProd.symm (cu, cvu)) t)
            (coordSplice u (P.cellUpper (eProd.symm (cu, cvu)) t) t) =
          subRectIncrement (v \ u) g (Pvu.cellLower cvu z₂) (Pvu.cellUpper cvu z₂) z₂ :=
      fun cvu ↦ subRectIncrement_congr (fun _ ↦ rfl)
        (fun i hi ↦ by
          have hiv : i ∈ v := (Finset.mem_sdiff.mp hi).1
          have hiu : i ∉ u := (Finset.mem_sdiff.mp hi).2
          simp [Pvu, eProd, hi, hiv, hiu])
        (fun i hi ↦ by
          have hiv : i ∈ v := (Finset.mem_sdiff.mp hi).1
          have hiu : i ∉ u := (Finset.mem_sdiff.mp hi).2
          simp [Pvu, eProd, hi, hiv, hiu])
        (fun i _ ↦ by
          by_cases hiu : i ∈ u
          · simp [z₂, Pu, eProd, hiu, hu_sub hiu]
          · simp [z₂, hiu])
    simp_rw [heq]
    rw [← ofReal_subPartitionVariation_of_nonempty hvu_ne Pvu g z₂]
    exact (ofReal_subPartitionVariation_le Pvu g z₂).trans
      (eSubVitaliVariation_le_eHKVariation_of_mem_hyperrect hvu_ne g hz₂)
  calc
    (∑ cu : Pu.Idx, ∑ cvu : Pvu.Idx,
        ENNReal.ofReal |subRectIncrement u f (P.cellLower (eProd.symm (cu, cvu)) t)
            (P.cellUpper (eProd.symm (cu, cvu)) t)
            (coordSplice (v \ u) (P.cellLower (eProd.symm (cu, cvu)) t) t)| *
          ENNReal.ofReal |subRectIncrement (v \ u) g (P.cellLower (eProd.symm (cu, cvu)) t)
            (P.cellUpper (eProd.symm (cu, cvu)) t)
            (coordSplice u (P.cellUpper (eProd.symm (cu, cvu)) t) t)|) ≤
        ∑ cu : Pu.Idx, M cu * eHKVariation g s t := by
      refine Finset.sum_le_sum fun cu _ ↦ ?_
      calc
        _ ≤ ∑ cvu : Pvu.Idx, M cu * ENNReal.ofReal
            |subRectIncrement (v \ u) g (P.cellLower (eProd.symm (cu, cvu)) t)
              (P.cellUpper (eProd.symm (cu, cvu)) t)
              (coordSplice u (P.cellUpper (eProd.symm (cu, cvu)) t) t)| :=
          Finset.sum_le_sum fun cvu _ ↦ mul_le_mul_of_nonneg_right (hfactor1 cu cvu) zero_le
        _ = M cu * ∑ cvu : Pvu.Idx, ENNReal.ofReal
            |subRectIncrement (v \ u) g (P.cellLower (eProd.symm (cu, cvu)) t)
              (P.cellUpper (eProd.symm (cu, cvu)) t)
              (coordSplice u (P.cellUpper (eProd.symm (cu, cvu)) t) t)| :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ M cu * eHKVariation g s t := mul_le_mul_of_nonneg_left (hfactor2 cu) zero_le
    _ = (∑ cu : Pu.Idx, M cu) * eHKVariation g s t := (Finset.sum_mul _ _ _).symm
    _ ≤ (((2 ^ (v \ u).card : ℕ) : ℝ≥0∞) * eHKVariation f s t) * eHKVariation g s t := by
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      dsimp only [M]; rw [Finset.sum_comm]
      calc
        (∑ w ∈ (v \ u).powerset, ∑ cu : Pu.Idx,
            eSubVitaliVariation (u ∪ w) f ((Qu w).cellLower (eQu w cu) t)
              ((Qu w).cellUpper (eQu w cu) t) t) =
            ∑ w ∈ (v \ u).powerset, eSubVitaliVariation (u ∪ w) f s t t := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← sum_eSubVitaliVariation_cells (u ∪ w) f (Qu w) t, ← Equiv.sum_comp (eQu w)]
        _ ≤ ∑ _w ∈ (v \ u).powerset, eHKVariation f s t :=
          Finset.sum_le_sum fun w _ ↦ eSubVitaliVariation_le_eHKVariation_of_mem_hyperrect
            (hu_ne.mono Finset.subset_union_left) f ht_mem
        _ = ((2 ^ (v \ u).card : ℕ) : ℝ≥0∞) * eHKVariation f s t := by
          simp [Finset.card_powerset]

end Algebra

end Papers.arxiv_2511_11110

end
