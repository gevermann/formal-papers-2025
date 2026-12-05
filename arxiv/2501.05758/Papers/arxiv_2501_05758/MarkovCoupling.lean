module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Imre Péter Tóth,
"Lonely passenger problem: the more buses there are, the more lonely passengers there will be",
arXiv:2501.05758 (v1), https://arxiv.org/abs/2501.05758v1.
Original paper copyright (c) 2025 Imre Péter Tóth, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2501_05758.Model

/-!
# Markov Chain Couplings for Pure Birth and Pure Death Processes

Formalization of Section 3.1 of Imre Péter Tóth's paper
`arXiv:2501.05758v1`: finite-horizon inhomogeneous Markov chains (`IsInhomMarkovChain`), pure
birth and pure death chains (`IsPureBirthChain`, `IsPureDeathChain`), Lemma 3.1
(`birth_process_dominance`) via the $2 \times 2$ diagonal birth coupling, and coalescing and
monotone-difference pure-death couplings (`death_process_coalescing_coupling`,
`death_process_coalescing_dominance`, `exists_death_process_monotone_diff_coupling`).

## Main declarations

- `Papers.arxiv_2501_05758.IsInhomMarkovChain`,
  `Papers.arxiv_2501_05758.isInhomMarkovChain_of_edgeProd`,
  `Papers.arxiv_2501_05758.isInhomMarkovChain_iff_cylinder`
- `Papers.arxiv_2501_05758.IsPureBirthChain`, `Papers.arxiv_2501_05758.IsPureDeathChain`
- `Papers.arxiv_2501_05758.birth_process_dominance` (Lemma 3.1)
- `Papers.arxiv_2501_05758.death_process_coalescing_coupling`,
  `Papers.arxiv_2501_05758.death_process_coalescing_dominance`,
  `Papers.arxiv_2501_05758.exists_death_process_monotone_diff_coupling`

## Source correspondence

- `§3.1` (`\label{lem:birth_process_dominance}`, Lemma 3.1): `IsInhomMarkovChain`,
  `isInhomMarkovChain_of_edgeProd`, `isInhomMarkovChain_iff_cylinder`, `IsPureBirthChain`,
  `IsPureDeathChain`, `birth_process_dominance`, `death_process_coalescing_coupling`,
  `death_process_coalescing_dominance`, `exists_death_process_monotone_diff_coupling`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_05758

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

/-! ### Discrete-time inhomogeneous Markov chains and cylinder characterization -/

/-- The discrete-time inhomogeneous Markov property for a trajectory measure `P` on
`Fin (n + 1) → S`: for every step `m : Fin n`, prefix `x : Fin (m.1 + 1) → S` of positive
`P`-mass, and next state `j : S`, the conditional probability of `{ω | ω m.succ = j}` given the
entire prefix `x` equals its conditional probability given only the current state
`ω m.castSucc = x (Fin.last m.1)`. -/
def IsInhomMarkovChain {n : ℕ} {S : Type*} [MeasurableSpace S]
    (P : Measure (Fin (n + 1) → S)) : Prop :=
  ∀ (m : Fin n) (x : Fin (m.1 + 1) → S) (j : S),
    P {ω | ∀ r : Fin (m.1 + 1), ω (Fin.castLE (Nat.succ_le_succ m.2.le) r) = x r} ≠ 0 →
      (P[|{ω | ∀ r : Fin (m.1 + 1), ω (Fin.castLE (Nat.succ_le_succ m.2.le) r) = x r}])
          {ω | ω m.succ = j} =
        (P[|{ω | ω m.castSucc = x (Fin.last m.1)}]) {ω | ω m.succ = j}

theorem isInhomMarkovChain_def {n : ℕ} {S : Type*} [MeasurableSpace S]
    (P : Measure (Fin (n + 1) → S)) :
    IsInhomMarkovChain P =
      ∀ (m : Fin n) (x : Fin (m.1 + 1) → S) (j : S),
        P {ω | ∀ r : Fin (m.1 + 1), ω (Fin.castLE (Nat.succ_le_succ m.2.le) r) = x r} ≠ 0 →
          (P[|{ω | ∀ r : Fin (m.1 + 1), ω (Fin.castLE (Nat.succ_le_succ m.2.le) r) = x r}])
              {ω | ω m.succ = j} =
            (P[|{ω | ω m.castSucc = x (Fin.last m.1)}]) {ω | ω m.succ = j} := rfl

section DiscreteHelpers

private def prefixEvent {n : ℕ} {S : Type*} (r : ℕ) (hr : r ≤ n) (x : Fin (r + 1) → S) :
    Set (Fin (n + 1) → S) :=
  {ω | ∀ t : Fin (r + 1), ω (Fin.castLE (Nat.succ_le_succ hr) t) = x t}

private noncomputable def canonicalStepKernel {n : ℕ} {S : Type*}
    [MeasurableSpace S] [DecidableEq S]
    (P : Measure (Fin (n + 1) → S)) (m : Fin n) (i j : S) : ℝ≥0∞ :=
  if P {ω | ω m.castSucc = i} = 0 then (if j = i then 1 else 0)
  else (P[|{ω | ω m.castSucc = i}]) {ω | ω m.succ = j}

private theorem tsum_canonicalStepKernel {n : ℕ} {S : Type*}
    [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S]
    {P : Measure (Fin (n + 1) → S)} [IsFiniteMeasure P] (m : Fin n) (i : S) :
    ∑' j : S, canonicalStepKernel P m i j = 1 := by
  simp only [canonicalStepKernel]
  split_ifs with h0
  · exact tsum_ite_eq i (fun _ ↦ (1 : ℝ≥0∞))
  · let _ : IsProbabilityMeasure (P[|{ω | ω m.castSucc = i}]) := cond_isProbabilityMeasure h0
    have huniv :
        (∑' j : S, (P[|{ω | ω m.castSucc = i}]) {ω | ω m.succ = j}) =
          (P[|{ω | ω m.castSucc = i}]) (⋃ j : S, {ω | ω m.succ = j}) :=
      (measure_iUnion (fun _ _ hab ↦ Set.disjoint_left.mpr
        fun _ (ha : _ = _) (hb : _ = _) ↦ hab (ha.symm.trans hb))
        (fun _ ↦ MeasurableSet.of_discrete)).symm
    have hall : (⋃ j : S, {ω : Fin (n + 1) → S | ω m.succ = j}) = Set.univ := by ext ω; simp
    rw [huniv, hall, measure_univ]

private theorem measure_eq_tsum_indicator_singleton {α : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure α) (A : Set α) :
    P A = ∑' x : α, A.indicator (fun x ↦ P {x}) x := by
  conv_lhs => rw [← P.sum_smul_dirac]
  rw [Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun x ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' x MeasurableSet.of_discrete]
  by_cases hx : x ∈ A <;> simp [hx]

private theorem singleton_eq_canonical_prod {n : ℕ} {S : Type*}
    [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] [DecidableEq S]
    {P : Measure (Fin (n + 1) → S)} [IsFiniteMeasure P]
    (hP : IsInhomMarkovChain P) (ω : Fin (n + 1) → S) :
    P {ω} = P {ω' | ω' 0 = ω 0} *
      ∏ m : Fin n, canonicalStepKernel P m (ω m.castSucc) (ω m.succ) := by
  have hpref :
      ∀ (r : ℕ) (hr : r ≤ n),
        P (prefixEvent r hr fun t ↦ ω (Fin.castLE (Nat.succ_le_succ hr) t)) =
          P {ω' | ω' 0 = ω 0} *
            ∏ t : Fin r,
              canonicalStepKernel P ⟨t.1, lt_of_lt_of_le t.2 hr⟩
                (ω (Fin.castLE (Nat.succ_le_succ hr) t.castSucc))
                (ω (Fin.castLE (Nat.succ_le_succ hr) t.succ)) := by
    intro r
    induction r with
    | zero =>
      intro hr
      rw [show prefixEvent 0 hr (fun t ↦ ω (Fin.castLE (Nat.succ_le_succ hr) t)) =
          {ω' | ω' 0 = ω 0} by
        ext ω'; simp only [prefixEvent, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h 0, fun h t ↦ by rw [Fin.eq_zero t]; exact h⟩,
        Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    | succ r ih =>
      intro hr1
      have hr : r ≤ n := Nat.le_of_succ_le hr1
      let m : Fin n := ⟨r, hr1⟩
      let x : Fin (r + 1) → S := fun t ↦ ω (Fin.castLE (Nat.succ_le_succ hr) t)
      let A : Set (Fin (n + 1) → S) := prefixEvent r hr x
      let B : Set (Fin (n + 1) → S) := {ω' | ω' m.succ = ω m.succ}
      rw [show prefixEvent (r + 1) hr1 (fun t ↦ ω (Fin.castLE (Nat.succ_le_succ hr1) t)) =
          A ∩ B by
        ext ω'; simp only [prefixEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, A, B, x]
        exact ⟨fun h ↦ ⟨fun t ↦ h t.castSucc, h (Fin.last (r + 1))⟩,
          fun ⟨hA, hB⟩ t ↦ Fin.lastCases hB (fun s ↦ hA s) t⟩,
        show (P {ω' | ω' 0 = ω 0} *
          ∏ t : Fin (r + 1), canonicalStepKernel P ⟨t.1, lt_of_lt_of_le t.2 hr1⟩
            (ω (Fin.castLE (Nat.succ_le_succ hr1) t.castSucc))
            (ω (Fin.castLE (Nat.succ_le_succ hr1) t.succ))) =
          P A * canonicalStepKernel P m (ω m.castSucc) (ω m.succ) by
        rw [Fin.prod_univ_castSucc, ← mul_assoc, ih hr]; rfl]
      by_cases hA0 : P A = 0
      · rw [measure_mono_null Set.inter_subset_left hA0, hA0, zero_mul]
      · have hD0 : P {ω' | ω' m.castSucc = x (Fin.last r)} ≠ 0 :=
          fun h0 ↦ hA0 (measure_mono_null (fun ω' hω' ↦ hω' (Fin.last r)) h0)
        rw [show P (A ∩ B) = P A * (P[|A]) B by
          rw [cond_apply MeasurableSet.of_discrete, ← mul_assoc,
            ENNReal.mul_inv_cancel hA0 (measure_ne_top P A), one_mul]]
        dsimp only [A, B, prefixEvent]
        rw [hP m x (ω m.succ) hA0,
          show canonicalStepKernel P m (ω m.castSucc) (ω m.succ) =
            (P[|{ω' | ω' m.castSucc = x (Fin.last r)}]) {ω' | ω' m.succ = ω m.succ} by
          change canonicalStepKernel P m (x (Fin.last r)) (ω m.succ) = _
          simp only [canonicalStepKernel, hD0, ↓reduceIte]]
  have h1 := hpref n le_rfl
  rwa [show prefixEvent n le_rfl (fun t ↦ ω (Fin.castLE (Nat.succ_le_succ le_rfl) t)) = {ω} by
    ext ω'; simp [prefixEvent, Set.mem_singleton_iff, funext_iff]] at h1

/-- Edge-product criterion for discrete-time inhomogeneous Markov chains: if every singleton
trajectory `{ω}` has `Q`-mass
`f₀ (ω 0) * (∏ t : Fin n, M t (ω t.castSucc) (ω t.succ)) * fₙ (ω (Fin.last n))`
under a finite measure `Q` on `Fin (n + 1) → S`, then `Q` satisfies `IsInhomMarkovChain Q`. -/
theorem isInhomMarkovChain_of_edgeProd {n : ℕ} {S : Type*}
    [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {Q : Measure (Fin (n + 1) → S)} [IsFiniteMeasure Q]
    (f₀ fₙ : S → ℝ≥0∞) (M : Fin n → S → S → ℝ≥0∞)
    (hQ : ∀ ω : Fin (n + 1) → S,
      Q {ω} = f₀ (ω 0) * (∏ t : Fin n, M t (ω t.castSucc) (ω t.succ)) * fₙ (ω (Fin.last n))) :
    IsInhomMarkovChain Q := by
  classical
  rw [isInhomMarkovChain_def]; intro m x j hC0
  let C : Set (Fin (n + 1) → S) := prefixEvent m.1 m.2.le x
  let D : Set (Fin (n + 1) → S) := {ω | ω m.castSucc = x (Fin.last m.1)}
  let E : Set (Fin (n + 1) → S) := {ω | ω m.succ = j}
  let i : S := x (Fin.last m.1)
  change Q C ≠ 0 at hC0; change (Q[|C]) E = (Q[|D]) E
  have hD0 : Q D ≠ 0 := fun h0 ↦ hC0 (measure_mono_null (fun ω hω ↦ hω (Fin.last m.1)) h0)
  rw [cond_apply MeasurableSet.of_discrete, cond_apply MeasurableSet.of_discrete]
  let idx0 : Fin (n - m.1) := ⟨0, by omega⟩
  let idxLast : Fin (n - m.1) := ⟨n - m.1 - 1, by omega⟩
  let W_pref : (Fin (m.1 + 1) → S) → ℝ≥0∞ := fun y ↦
    f₀ (y 0) * ∏ t : Fin m.1, M ⟨t.1, lt_of_lt_of_le t.2 m.2.le⟩ (y t.castSucc) (y t.succ)
  let W_suff : (Fin (n - m.1) → S) → ℝ≥0∞ := fun z ↦
    (∏ s : Fin (n - m.1 - 1),
      M ⟨m.1 + 1 + s.1, by omega⟩ (z ⟨s.1, by omega⟩) (z ⟨s.1 + 1, by omega⟩)) *
      fₙ (z idxLast)
  let splitEquiv : (Fin (n + 1) → S) ≃ (Fin (m.1 + 1) → S) × (Fin (n - m.1) → S) :=
    { toFun := fun ω ↦
        (fun r : Fin (m.1 + 1) ↦ ω ⟨r.1, by omega⟩,
         fun s : Fin (n - m.1) ↦ ω ⟨m.1 + 1 + s.1, by omega⟩)
      invFun := fun p u ↦
        if h : u.1 < m.1 + 1 then p.1 ⟨u.1, h⟩ else p.2 ⟨u.1 - (m.1 + 1), by omega⟩
      left_inv := fun ω ↦ funext fun u ↦ by
        by_cases h : u.1 < m.1 + 1
        · simp [h]
        · have hidx : (⟨m.1 + 1 + (u.1 - (m.1 + 1)), by omega⟩ : Fin (n + 1)) = u :=
            Fin.ext (by dsimp; omega)
          simp [h, hidx]
      right_inv := fun p ↦ Prod.ext (funext fun r ↦ by simp [r.2]) (funext fun s ↦ by
        have h1 : ¬ m.1 + 1 + s.1 < m.1 + 1 := by omega
        have h2 : m.1 + 1 + s.1 - (m.1 + 1) = s.1 := by omega
        simp [h1, h2]) }
  have hweight_split :
      ∀ p : (Fin (m.1 + 1) → S) × (Fin (n - m.1) → S),
        Q {splitEquiv.symm p} =
          W_pref p.1 * (M m (p.1 (Fin.last m.1)) (p.2 idx0) * W_suff p.2) := by
    rintro ⟨y, z⟩; rw [hQ]
    have h0 : splitEquiv.symm (y, z) 0 = y 0 := by simp [splitEquiv]
    have hnot_last : ¬ (Fin.last n).1 < m.1 + 1 := by simp
    have hlast_eq : (⟨(Fin.last n).1 - (m.1 + 1), by omega⟩ : Fin (n - m.1)) = idxLast :=
      Fin.ext (by simp [idxLast]; omega)
    have hlast : splitEquiv.symm (y, z) (Fin.last n) = z idxLast := by
      simp only [splitEquiv, Equiv.coe_fn_symm_mk, hnot_last, ↓reduceDIte, hlast_eq]
    let eFin : Fin m.1 ⊕ Unit ⊕ Fin (n - m.1 - 1) ≃ Fin n :=
      { toFun := fun s ↦ match s with
          | Sum.inl t => ⟨t.1, lt_trans t.2 m.2⟩
          | Sum.inr (Sum.inl ()) => m
          | Sum.inr (Sum.inr s) => ⟨m.1 + 1 + s.1, by omega⟩
        invFun := fun t ↦
          if hlt : t.1 < m.1 then Sum.inl ⟨t.1, hlt⟩
          else if heq : t.1 = m.1 then Sum.inr (Sum.inl ())
          else Sum.inr (Sum.inr ⟨t.1 - (m.1 + 1), by omega⟩)
        left_inv := fun s ↦ by
          rcases s with t | ⟨⟩ | s
          · simp [t.2]
          · simp
          · have h1 : ¬ m.1 + 1 + s.1 < m.1 := by omega
            have h2 : m.1 + 1 + s.1 ≠ m.1 := by omega
            have h3 : m.1 + 1 + s.1 - (m.1 + 1) = s.1 := by omega
            simp [h1, h2, h3]
        right_inv := fun t ↦ by
          by_cases hlt : t.1 < m.1
          · simp [hlt]
          · by_cases heq : t.1 = m.1
            · simp [Fin.ext heq]
            · ext; dsimp; simp only [hlt, ↓reduceDIte, heq]; omega }
    have hprod_split :
        (∏ t : Fin n, M t (splitEquiv.symm (y, z) t.castSucc) (splitEquiv.symm (y, z) t.succ)) =
          (∏ t : Fin m.1, M ⟨t.1, lt_of_lt_of_le t.2 m.2.le⟩ (y t.castSucc) (y t.succ)) *
            (M m (y (Fin.last m.1)) (z idx0) *
              ∏ s : Fin (n - m.1 - 1),
                M ⟨m.1 + 1 + s.1, by omega⟩ (z ⟨s.1, by omega⟩) (z ⟨s.1 + 1, by omega⟩)) := by
      rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun t _ ↦ ?_; simp [eFin, splitEquiv]; rfl
      · rw [Fintype.prod_sum_type, Fintype.prod_unique]
        congr 1
        · have hlast_fin : (⟨m.1, Nat.lt_succ_self m.1⟩ : Fin (m.1 + 1)) = Fin.last m.1 := rfl
          simp [eFin, splitEquiv, idx0, hlast_fin]
        · refine Finset.prod_congr rfl fun s _ ↦ ?_
          have h1 : ¬ m.1 + 1 + s.1 ≤ m.1 := by omega
          have h2 : ¬ m.1 + 1 + s.1 < m.1 := by omega
          have h3 : m.1 + 1 + s.1 - (m.1 + 1) = s.1 := by omega
          have h4 : m.1 + 1 + s.1 + 1 - (m.1 + 1) = s.1 + 1 := by omega
          simp [eFin, splitEquiv, h1, h2, h3, h4]
    rw [h0, hlast, hprod_split]; simp only [W_pref, W_suff]; ring
  have hsum_rect : ∀ (Y : Set (Fin (m.1 + 1) → S)) (Z : Set (Fin (n - m.1) → S)),
      (∀ y ∈ Y, y (Fin.last m.1) = i) →
      Q (splitEquiv ⁻¹' (Y ×ˢ Z)) =
        (∑' y : Fin (m.1 + 1) → S, Y.indicator W_pref y) *
          (∑' z : Fin (n - m.1) → S, Z.indicator (fun z ↦ M m i (z idx0) * W_suff z) z) := by
    intro Y Z hYi
    rw [measure_eq_tsum_indicator_singleton, ← splitEquiv.symm.tsum_eq,
      tsum_prod (f := fun y z ↦
        (splitEquiv ⁻¹' (Y ×ˢ Z)).indicator (fun ω ↦ Q {ω}) (splitEquiv.symm (y, z)))]
    have hterm : ∀ y z,
        (splitEquiv ⁻¹' (Y ×ˢ Z)).indicator (fun ω ↦ Q {ω}) (splitEquiv.symm (y, z)) =
          Y.indicator W_pref y * Z.indicator (fun z ↦ M m i (z idx0) * W_suff z) z := by
      intro y z
      have hnot_eq : ∀ (hnot : ¬ (y ∈ Y ∧ z ∈ Z)),
          (splitEquiv ⁻¹' (Y ×ˢ Z)).indicator (fun ω ↦ Q {ω}) (splitEquiv.symm (y, z)) = 0 :=
        fun hnot ↦ Set.indicator_of_notMem (by
          rw [Set.mem_preimage, splitEquiv.apply_symm_apply]; exact hnot) _
      by_cases hy : y ∈ Y <;> by_cases hz : z ∈ Z
      · have hmem : splitEquiv.symm (y, z) ∈ splitEquiv ⁻¹' (Y ×ˢ Z) := by
          rw [Set.mem_preimage, splitEquiv.apply_symm_apply]; exact ⟨hy, hz⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy, Set.indicator_of_mem hz,
          hweight_split]; dsimp only; rw [hYi y hy]
      · rw [hnot_eq (fun h ↦ hz h.2), Set.indicator_of_notMem hz, mul_zero]
      · rw [hnot_eq (fun h ↦ hy h.1), Set.indicator_of_notMem hy, zero_mul]
      · rw [hnot_eq (fun h ↦ hy h.1), Set.indicator_of_notMem hy, zero_mul]
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  let Y_C : Set (Fin (m.1 + 1) → S) := {x}
  let Y_D : Set (Fin (m.1 + 1) → S) := {y | y (Fin.last m.1) = i}
  let Z_U : Set (Fin (n - m.1) → S) := Set.univ
  let Z_E : Set (Fin (n - m.1) → S) := {z | z idx0 = j}
  have h0_idx : (⟨m.1 + 1 + idx0.1, by omega⟩ : Fin (n + 1)) = m.succ := Fin.ext (by simp [idx0])
  have hC_eq : C = splitEquiv ⁻¹' (Y_C ×ˢ Z_U) := by
    ext ω; simp [C, prefixEvent, Y_C, Z_U, splitEquiv, funext_iff]; rfl
  have hCE_eq : C ∩ E = splitEquiv ⁻¹' (Y_C ×ˢ Z_E) := by
    ext ω; simp [C, E, prefixEvent, Y_C, Z_E, splitEquiv, funext_iff, h0_idx]; tauto
  have hD_eq : D = splitEquiv ⁻¹' (Y_D ×ˢ Z_U) := by
    ext ω; simp [D, Y_D, Z_U, splitEquiv, i]; rfl
  have hDE_eq : D ∩ E = splitEquiv ⁻¹' (Y_D ×ˢ Z_E) := by
    ext ω; simp [D, E, Y_D, Z_E, splitEquiv, i, h0_idx]; tauto
  have hratio : ∀ Y : Set (Fin (m.1 + 1) → S), (∀ y ∈ Y, y (Fin.last m.1) = i) →
      Q (splitEquiv ⁻¹' (Y ×ˢ Z_U)) ≠ 0 →
      (Q (splitEquiv ⁻¹' (Y ×ˢ Z_E))) / (Q (splitEquiv ⁻¹' (Y ×ˢ Z_U))) =
        (∑' z : Fin (n - m.1) → S, Z_E.indicator (fun z ↦ M m i (z idx0) * W_suff z) z) /
          (∑' z : Fin (n - m.1) → S, Z_U.indicator (fun z ↦ M m i (z idx0) * W_suff z) z) :=
    fun Y hYi hne ↦ by
      rw [hsum_rect Y Z_E hYi, hsum_rect Y Z_U hYi]
      exact ENNReal.mul_div_mul_left _ _
        (fun h0 ↦ hne (by rw [hsum_rect Y Z_U hYi, h0, zero_mul]))
        (fun htop ↦ measure_ne_top Q (splitEquiv ⁻¹' (Y ×ˢ Z_U))
          (by rw [hsum_rect Y Z_U hYi, htop, ENNReal.top_mul
            (fun h0 ↦ hne (by rw [hsum_rect Y Z_U hYi, h0, mul_zero]))]))
  rw [mul_comm _ (Q (C ∩ E)), mul_comm _ (Q (D ∩ E)), ← div_eq_mul_inv, ← div_eq_mul_inv,
    hCE_eq, hC_eq, hDE_eq, hD_eq, hratio Y_C (fun y hy ↦ by rw [hy]) (hC_eq ▸ hC0),
    hratio Y_D (fun y hy ↦ hy) (hD_eq ▸ hD0)]

end DiscreteHelpers

/-- Cylinder-product characterization of discrete-time inhomogeneous Markov chains on a
countable discrete state space `S`: a probability measure `P` on `Fin (n + 1) → S` is an
inhomogeneous Markov chain if and only if there exist initial weights `μ₀ : S → ℝ≥0∞` and
normalized step transition weights `K : Fin n → S → S → ℝ≥0∞` (`∑' j, K m i j = 1`) such that
every singleton trajectory `{ω}` has `P`-mass
`μ₀ (ω 0) * ∏ m : Fin n, K m (ω m.castSucc) (ω m.succ)`. -/
theorem isInhomMarkovChain_iff_cylinder {n : ℕ} {S : Type*}
    [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : Measure (Fin (n + 1) → S)) [IsProbabilityMeasure P] :
    IsInhomMarkovChain P ↔
      ∃ (μ₀ : S → ℝ≥0∞) (K : Fin n → S → S → ℝ≥0∞),
        (∀ (m : Fin n) (i : S), ∑' j : S, K m i j = 1) ∧
          ∀ ω : Fin (n + 1) → S,
            P {ω} = μ₀ (ω 0) * ∏ m : Fin n, K m (ω m.castSucc) (ω m.succ) := by
  classical
  refine ⟨fun hP ↦ ⟨fun s ↦ P {ω | ω 0 = s}, canonicalStepKernel P,
    fun m i ↦ tsum_canonicalStepKernel m i, singleton_eq_canonical_prod hP⟩, ?_⟩
  rintro ⟨μ₀, K, _, hP⟩
  exact isInhomMarkovChain_of_edgeProd μ₀ (fun _ ↦ 1) K fun ω ↦ by rw [hP ω, mul_one]

/-! ### Pure birth and pure death chains -/

/-- A trajectory measure `P` on `Fin (n + 1) → ℕ` is a (possibly time-inhomogeneous) pure birth
chain if it is an inhomogeneous Markov chain whose one-step increments lie in `{0, 1}` almost
surely at every step `m : Fin n`. -/
def IsPureBirthChain {n : ℕ} (P : Measure (Fin (n + 1) → ℕ)) : Prop :=
  IsInhomMarkovChain P ∧
    ∀ m : Fin n, ∀ᵐ ω ∂P, ω m.succ = ω m.castSucc ∨ ω m.succ = ω m.castSucc + 1

theorem isPureBirthChain_def {n : ℕ} (P : Measure (Fin (n + 1) → ℕ)) :
    IsPureBirthChain P = (IsInhomMarkovChain P ∧
      ∀ m : Fin n, ∀ᵐ ω ∂P, ω m.succ = ω m.castSucc ∨ ω m.succ = ω m.castSucc + 1) := rfl

@[simp, grind =]
theorem isPureBirthChain_iff {n : ℕ} {P : Measure (Fin (n + 1) → ℕ)} :
    IsPureBirthChain P ↔ IsInhomMarkovChain P ∧
      ∀ m : Fin n, ∀ᵐ ω ∂P, ω m.succ = ω m.castSucc ∨ ω m.succ = ω m.castSucc + 1 := Iff.rfl

/-- A trajectory measure `P` on `Fin (n + 1) → ℕ` is a (possibly time-inhomogeneous) pure death
chain if it is an inhomogeneous Markov chain whose one-step decrements lie in `{0, 1}` almost
surely at every step `m : Fin n`. -/
def IsPureDeathChain {n : ℕ} (P : Measure (Fin (n + 1) → ℕ)) : Prop :=
  IsInhomMarkovChain P ∧
    ∀ m : Fin n, ∀ᵐ ω ∂P, ω m.succ = ω m.castSucc ∨ ω m.succ + 1 = ω m.castSucc

theorem isPureDeathChain_def {n : ℕ} (P : Measure (Fin (n + 1) → ℕ)) :
    IsPureDeathChain P = (IsInhomMarkovChain P ∧
      ∀ m : Fin n, ∀ᵐ ω ∂P, ω m.succ = ω m.castSucc ∨ ω m.succ + 1 = ω m.castSucc) := rfl

@[simp, grind =]
theorem isPureDeathChain_iff {n : ℕ} {P : Measure (Fin (n + 1) → ℕ)} :
    IsPureDeathChain P ↔ IsInhomMarkovChain P ∧
      ∀ m : Fin n, ∀ᵐ ω ∂P, ω m.succ = ω m.castSucc ∨ ω m.succ + 1 = ω m.castSucc := Iff.rfl

section PureJumpHelpers

private theorem canonicalStepKernel_step_support {n : ℕ} {P : Measure (Fin (n + 1) → ℕ)}
    {R : ℕ → ℕ → Prop} (hR : ∀ m : Fin n, ∀ᵐ ω ∂P, R (ω m.castSucc) (ω m.succ))
    (m : Fin n) (i i' : ℕ) (hsupp : canonicalStepKernel P m i i' ≠ 0) :
    i' = i ∨ R i i' := by
  simp only [canonicalStepKernel] at hsupp; split_ifs at hsupp with h0 h1
  · exact Or.inl h1
  · exact absurd rfl hsupp
  · rw [cond_apply MeasurableSet.of_discrete] at hsupp
    have hinter : P ({ω | ω m.castSucc = i} ∩ {ω | ω m.succ = i'}) ≠ 0 :=
      fun h0' ↦ hsupp (by simp [h0'])
    have hae := hR m; rw [ae_iff] at hae; by_contra hnot
    have hsub : {ω : Fin (n + 1) → ℕ | ω m.castSucc = i} ∩ {ω | ω m.succ = i'} ⊆
        {ω | ¬ R (ω m.castSucc) (ω m.succ)} := by
      rintro ω ⟨h1, h2⟩; simp only [Set.mem_ofPred_eq] at h1 h2 ⊢; rw [h1, h2]; tauto
    exact hinter (measure_mono_null hsub hae)

private theorem tsum_eq_two_terms {f : ℕ → ℝ≥0∞} {a b : ℕ} (hab : a ≠ b)
    (hsupp : ∀ k : ℕ, k ≠ a → k ≠ b → f k = 0) :
    ∑' k : ℕ, f k = f a + f b := by
  rw [tsum_eq_add_tsum_ite a]; congr 1
  rw [tsum_eq_single b fun k hkb ↦ by
    by_cases hka : k = a
    · simp [hka]
    · simp [hka, hsupp k hka hkb]]
  simp [hab.symm]

private theorem canonicalStepKernel_birth_support {n : ℕ} {P : Measure (Fin (n + 1) → ℕ)}
    (hP : IsPureBirthChain P) (m : Fin n) (i i' : ℕ)
    (hsupp : canonicalStepKernel P m i i' ≠ 0) : i' = i ∨ i' = i + 1 := by
  rcases canonicalStepKernel_step_support (R := fun a b ↦ b = a ∨ b = a + 1)
    hP.2 m i i' hsupp with rfl | h
  · exact Or.inl rfl
  · exact h

private theorem canonicalStepKernel_birth_stay {n : ℕ} {P : Measure (Fin (n + 1) → ℕ)}
    [IsFiniteMeasure P] (hP : IsPureBirthChain P) (m : Fin n) (i : ℕ) :
    canonicalStepKernel P m i i + canonicalStepKernel P m i (i + 1) = 1 := by
  rw [← tsum_canonicalStepKernel (P := P) m i,
    tsum_eq_two_terms (by omega : i ≠ i + 1) fun k hk1 hk2 ↦ by
      by_contra hk0
      rcases canonicalStepKernel_birth_support hP m i k hk0 with h | h <;> contradiction]

private theorem canonicalStepKernel_death_support {n : ℕ} {P : Measure (Fin (n + 1) → ℕ)}
    (hP : IsPureDeathChain P) (m : Fin n) (i i' : ℕ)
    (hsupp : canonicalStepKernel P m i i' ≠ 0) : i' = i ∨ i' + 1 = i := by
  rcases canonicalStepKernel_step_support (R := fun a b ↦ b = a ∨ b + 1 = a)
    hP.2 m i i' hsupp with rfl | h
  · exact Or.inl rfl
  · exact h

private theorem canonicalStepKernel_death_stay_zero {n : ℕ} {P : Measure (Fin (n + 1) → ℕ)}
    [IsFiniteMeasure P] (hP : IsPureDeathChain P) (m : Fin n) :
    canonicalStepKernel P m 0 0 = 1 := by
  rw [← tsum_canonicalStepKernel (P := P) m 0, tsum_eq_single 0]
  intro k hne; by_contra hk0
  rcases canonicalStepKernel_death_support hP m 0 k hk0 with rfl | hsucc
  · exact hne rfl
  · omega

private theorem canonicalStepKernel_death_stay_succ {n : ℕ} {P : Measure (Fin (n + 1) → ℕ)}
    [IsFiniteMeasure P] (hP : IsPureDeathChain P) (m : Fin n) (i : ℕ) :
    canonicalStepKernel P m (i + 1) (i + 1) + canonicalStepKernel P m (i + 1) i = 1 := by
  rw [← tsum_canonicalStepKernel (P := P) m (i + 1),
    tsum_eq_two_terms (by omega : i + 1 ≠ i) fun k hk1 hk2 ↦ by
      by_contra hk0
      rcases canonicalStepKernel_death_support hP m (i + 1) k hk0 with h | h <;> omega]

end PureJumpHelpers

/-! ### Unified inhomogeneous Markov coupling engine and pure birth/death dominance -/

section MarkovCouplingEngine

private noncomputable def markovCouplingWeight {n : ℕ}
    (π₀ : ℕ × ℕ → ℝ≥0∞) (Q : Fin n → ℕ × ℕ → ℕ × ℕ → ℝ≥0∞)
    (z : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)) : ℝ≥0∞ :=
  π₀ (z.1 0, z.2 0) *
    ∏ m : Fin n, Q m (z.1 m.castSucc, z.2 m.castSucc) (z.1 m.succ, z.2 m.succ)

private theorem tsum_markovCouplingWeight_snd {n : ℕ}
    (π₀ : ℕ × ℕ → ℝ≥0∞) (Q : Fin n → ℕ × ℕ → ℕ × ℕ → ℝ≥0∞)
    (μX : ℕ → ℝ≥0∞) (KX : Fin n → ℕ → ℕ → ℝ≥0∞)
    (hπ₀ : ∀ i : ℕ, ∑' j : ℕ, π₀ (i, j) = μX i)
    (hQ : ∀ (m : Fin n) (i j i' : ℕ), ∑' j' : ℕ, Q m (i, j) (i', j') = KX m i i')
    (x : Fin (n + 1) → ℕ) :
    (∑' y : Fin (n + 1) → ℕ, markovCouplingWeight π₀ Q (x, y)) =
      μX (x 0) * ∏ m : Fin n, KX m (x m.castSucc) (x m.succ) := by
  induction n with
  | zero =>
    simp only [markovCouplingWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]
    have h0 : ∀ c : ℕ, (Equiv.funUnique (Fin 1) ℕ).symm c 0 = c := fun _ ↦ rfl
    simp_rw [h0]; exact hπ₀ (x 0)
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ ℕ)).tsum_eq,
      tsum_prod (f := fun j' y' ↦
        markovCouplingWeight π₀ Q (x, (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ ℕ)) (j', y')))]
    have hsplit : ∀ j' y',
        markovCouplingWeight π₀ Q (x, (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ ℕ)) (j', y')) =
          markovCouplingWeight (n := n) π₀ (fun m ↦ Q m.castSucc) (Fin.init x, y') *
            Q (Fin.last n) (x (Fin.last n).castSucc, y' (Fin.last n))
              (x (Fin.last n).succ, j') := by
      intro j' y'
      change markovCouplingWeight π₀ Q (x, Fin.snoc y' j') = _
      simp only [markovCouplingWeight, Fin.prod_univ_castSucc, Fin.init_def, ← Fin.castSucc_zero,
        ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, ← mul_assoc]
    have hlast_sum : ∀ y' : Fin (n + 1) → ℕ,
        (∑' j' : ℕ, Q (Fin.last n) (x (Fin.last n).castSucc, y' (Fin.last n))
          (x (Fin.last n).succ, j')) =
          KX (Fin.last n) (x (Fin.last n).castSucc) (x (Fin.last n).succ) :=
      fun y' ↦ hQ (Fin.last n) (x (Fin.last n).castSucc) (y' (Fin.last n)) (x (Fin.last n).succ)
    rw [tsum_comm,
      tsum_congr fun y' : Fin (n + 1) → ℕ ↦ by
        rw [tsum_congr fun j' : ℕ ↦ hsplit j' y', ENNReal.tsum_mul_left, hlast_sum y'],
      ENNReal.tsum_mul_right,
      ih (fun m ↦ Q m.castSucc) (fun m ↦ KX m.castSucc) (fun m ↦ hQ m.castSucc) (Fin.init x),
      Fin.prod_univ_castSucc, Fin.init_def, ← mul_assoc]
    rfl

private theorem tsum_markovCouplingWeight_fst {n : ℕ}
    (π₀ : ℕ × ℕ → ℝ≥0∞) (Q : Fin n → ℕ × ℕ → ℕ × ℕ → ℝ≥0∞)
    (μY : ℕ → ℝ≥0∞) (KY : Fin n → ℕ → ℕ → ℝ≥0∞)
    (hπ₀ : ∀ j : ℕ, ∑' i : ℕ, π₀ (i, j) = μY j)
    (hQ : ∀ (m : Fin n) (i j j' : ℕ), ∑' i' : ℕ, Q m (i, j) (i', j') = KY m j j')
    (y : Fin (n + 1) → ℕ) :
    (∑' x : Fin (n + 1) → ℕ, markovCouplingWeight π₀ Q (x, y)) =
      μY (y 0) * ∏ m : Fin n, KY m (y m.castSucc) (y m.succ) :=
  tsum_markovCouplingWeight_snd (fun p ↦ π₀ p.swap) (fun m p q ↦ Q m p.swap q.swap)
    μY KY hπ₀ (fun m j i j' ↦ hQ m i j j') y

private theorem prod_map_fst_singleton {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure (α × β)) (a : α) :
    (μ.map Prod.fst) {a} = ∑' b : β, μ {(a, b)} := by
  classical
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    measure_eq_tsum_indicator_singleton,
    tsum_prod (f := fun x y ↦
      (Prod.fst ⁻¹' {a} : Set (α × β)).indicator (fun z ↦ μ {z}) (x, y))]
  have hrow : ∀ x : α,
      (∑' b : β, (Prod.fst ⁻¹' {a} : Set (α × β)).indicator (fun z ↦ μ {z}) (x, b)) =
        if x = a then ∑' b : β, μ {(a, b)} else 0 := fun x ↦ by
    by_cases hxa : x = a
    · subst hxa; simp only [↓reduceIte]; exact tsum_congr fun b ↦ Set.indicator_of_mem rfl _
    · simp only [hxa, ↓reduceIte, tsum_eq_zero_iff]
      intro b; exact Set.indicator_of_notMem (fun hm : (x, b) ∈ Prod.fst ⁻¹' {a} ↦ hxa hm) _
  simp_rw [hrow]; exact tsum_ite_eq a (fun _ ↦ ∑' b : β, μ {(a, b)})

private theorem prod_map_snd_singleton {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure (α × β)) (b : β) :
    (μ.map Prod.snd) {b} = ∑' a : α, μ {(a, b)} := by
  have hswap : μ.map Prod.snd = (μ.map Prod.swap).map Prod.fst := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  rw [hswap, prod_map_fst_singleton]
  refine tsum_congr fun a ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    show Prod.swap ⁻¹' {(b, a)} = {(a, b)} by ext ⟨x, y⟩; simp; tauto]

private theorem exists_inhomMarkovCoupling {n : ℕ}
    {PX PY : Measure (Fin (n + 1) → ℕ)} [IsFiniteMeasure PX] [IsFiniteMeasure PY]
    (hPX : IsInhomMarkovChain PX) (hPY : IsInhomMarkovChain PY)
    (π₀ : ℕ × ℕ → ℝ≥0∞) (Q : Fin n → ℕ × ℕ → ℕ × ℕ → ℝ≥0∞)
    (hπ₀_fst : ∀ i : ℕ, ∑' j : ℕ, π₀ (i, j) = PX {ω | ω 0 = i})
    (hπ₀_snd : ∀ j : ℕ, ∑' i : ℕ, π₀ (i, j) = PY {ω | ω 0 = j})
    (hQ_fst : ∀ (m : Fin n) (i j i' : ℕ),
      PX {ω | ω m.castSucc = i} ≠ 0 → PY {ω | ω m.castSucc = j} ≠ 0 →
        ∑' j' : ℕ, Q m (i, j) (i', j') = canonicalStepKernel PX m i i')
    (hQ_snd : ∀ (m : Fin n) (i j j' : ℕ),
      PX {ω | ω m.castSucc = i} ≠ 0 → PY {ω | ω m.castSucc = j} ≠ 0 →
        ∑' i' : ℕ, Q m (i, j) (i', j') = canonicalStepKernel PY m j j')
    (R : Fin (n + 1) → ℕ × ℕ → Prop) (S_step : Fin n → ℕ × ℕ → ℕ × ℕ → Prop)
    (hR₀ : ∀ p : ℕ × ℕ, π₀ p ≠ 0 → R 0 p)
    (hR_step : ∀ (m : Fin n) (p q : ℕ × ℕ), R m.castSucc p →
      PX {ω | ω m.castSucc = p.1} ≠ 0 → PY {ω | ω m.castSucc = p.2} ≠ 0 →
        Q m p q ≠ 0 → R m.succ q ∧ S_step m p q) :
    ∃ π : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)),
      TauCeti.IsCoupling π PX PY ∧
        ∀ᵐ z ∂π, (∀ m : Fin (n + 1), R m (z.1 m, z.2 m)) ∧
          ∀ m : Fin n, S_step m (z.1 m.castSucc, z.2 m.castSucc) (z.1 m.succ, z.2 m.succ) := by
  let Q_safe : Fin n → ℕ × ℕ → ℕ × ℕ → ℝ≥0∞ := fun m p q ↦
    if PX {ω | ω m.castSucc = p.1} ≠ 0 ∧ PY {ω | ω m.castSucc = p.2} ≠ 0 then Q m p q
    else canonicalStepKernel PX m p.1 q.1 * canonicalStepKernel PY m p.2 q.2
  have hQ_safe_fst : ∀ (m : Fin n) (i j i' : ℕ),
      ∑' j' : ℕ, Q_safe m (i, j) (i', j') = canonicalStepKernel PX m i i' := fun m i j i' ↦ by
    simp only [Q_safe]; split_ifs with hpos
    · exact hQ_fst m i j i' hpos.1 hpos.2
    · rw [ENNReal.tsum_mul_left, tsum_canonicalStepKernel (P := PY) m j, mul_one]
  have hQ_safe_snd : ∀ (m : Fin n) (i j j' : ℕ),
      ∑' i' : ℕ, Q_safe m (i, j) (i', j') = canonicalStepKernel PY m j j' := fun m i j j' ↦ by
    simp only [Q_safe]; split_ifs with hpos
    · exact hQ_snd m i j j' hpos.1 hpos.2
    · rw [ENNReal.tsum_mul_right, tsum_canonicalStepKernel (P := PX) m i, one_mul]
  let w : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ) → ℝ≥0∞ := markovCouplingWeight π₀ Q_safe
  let π : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)) :=
    Measure.sum fun z ↦ w z • Measure.dirac z
  have hπ_sing : ∀ z, π {z} = w z := fun z ↦ by
    rw [Measure.sum_apply _ MeasurableSet.of_discrete,
      tsum_eq_single z fun z' hne ↦ by
        simp [Measure.dirac_apply' z' MeasurableSet.of_discrete, Ne.symm hne]]; simp
  refine ⟨π, ⟨Measure.ext_of_singleton fun x ↦ by
      rw [Measure.fst, prod_map_fst_singleton]; simp_rw [hπ_sing]
      rw [tsum_markovCouplingWeight_snd π₀ Q_safe (fun i ↦ PX {ω | ω 0 = i})
        (canonicalStepKernel PX) hπ₀_fst hQ_safe_fst x, ← singleton_eq_canonical_prod hPX x],
    Measure.ext_of_singleton fun y ↦ by
      rw [Measure.snd, prod_map_snd_singleton]; simp_rw [hπ_sing]
      rw [tsum_markovCouplingWeight_fst π₀ Q_safe (fun j ↦ PY {ω | ω 0 = j})
        (canonicalStepKernel PY) hπ₀_snd hQ_safe_snd y, ← singleton_eq_canonical_prod hPY y]⟩, ?_⟩
  rw [ae_iff, measure_eq_tsum_indicator_singleton, tsum_eq_zero_iff]
  intro z
  let Good : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ) → Prop := fun z' ↦
    (∀ m : Fin (n + 1), R m (z'.1 m, z'.2 m)) ∧
      ∀ m : Fin n, S_step m (z'.1 m.castSucc, z'.2 m.castSucc) (z'.1 m.succ, z'.2 m.succ)
  by_cases hGood : Good z
  · simp [Good, hGood]
  · rw [Set.indicator_of_mem (hGood : z ∈ {z' | ¬ Good z'}), hπ_sing]
    by_contra hw0
    have hπ₀_ne : π₀ (z.1 0, z.2 0) ≠ 0 := left_ne_zero_of_mul hw0
    have hQ_ne :
        ∀ m : Fin n, Q_safe m (z.1 m.castSucc, z.2 m.castSucc) (z.1 m.succ, z.2 m.succ) ≠ 0 :=
      fun m ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw0) m (Finset.mem_univ m)
    have hsucc_pos : ∀ {P : Measure (Fin (n + 1) → ℕ)} [IsFiniteMeasure P] (m : Fin n) (a b : ℕ),
        P {ω | ω m.castSucc = a} ≠ 0 → canonicalStepKernel P m a b ≠ 0 →
          P {ω | ω m.succ = b} ≠ 0 := fun m a b ha hKab hb ↦ by
      simp only [canonicalStepKernel, ha, cond_apply MeasurableSet.of_discrete, ↓reduceIte] at hKab
      exact hKab (by simp [measure_mono_null Set.inter_subset_right hb])
    have hne_of_sum : ∀ {f : ℕ → ℝ≥0∞} {a : ℕ} {s : ℝ≥0∞}, f a ≠ 0 → ∑' x : ℕ, f x = s → s ≠ 0 :=
      fun ha hs h0 ↦ ha (nonpos_iff_eq_zero.mp (h0 ▸ hs ▸ le_tsum _ _))
    have hind : ∀ (k : ℕ) (hk : k ≤ n),
        let idx : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
        R idx (z.1 idx, z.2 idx) ∧ PX {ω | ω idx = z.1 idx} ≠ 0 ∧ PY {ω | ω idx = z.2 idx} ≠ 0 := by
      intro k; induction k with
      | zero =>
        intro _
        exact ⟨hR₀ _ hπ₀_ne, hne_of_sum hπ₀_ne (hπ₀_fst _), hne_of_sum hπ₀_ne (hπ₀_snd _)⟩
      | succ k ih =>
        intro hk1
        obtain ⟨hRk, hXk, hYk⟩ := ih (Nat.le_of_succ_le hk1)
        let m : Fin n := ⟨k, hk1⟩
        have hQm_safe := hQ_ne m
        have hQm : Q m (z.1 m.castSucc, z.2 m.castSucc) (z.1 m.succ, z.2 m.succ) ≠ 0 := by
          dsimp only [Q_safe] at hQm_safe
          rwa [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hXk, hYk⟩ h)] at hQm_safe
        exact ⟨(hR_step m _ _ hRk hXk hYk hQm).1,
          hsucc_pos m _ _ hXk (hne_of_sum hQm_safe (hQ_safe_fst m _ _ _)),
          hsucc_pos m _ _ hYk (hne_of_sum hQm_safe (hQ_safe_snd m _ _ _))⟩
    refine hGood ⟨fun m ↦ (hind m.1 (Nat.le_of_lt_succ m.2)).1, fun m ↦ ?_⟩
    obtain ⟨hRm, hXm, hYm⟩ := hind m.1 m.2.le
    have hQm : Q m (z.1 m.castSucc, z.2 m.castSucc) (z.1 m.succ, z.2 m.succ) ≠ 0 := by
      have hQm_safe := hQ_ne m; dsimp only [Q_safe] at hQm_safe
      rwa [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hXm, hYm⟩ h)] at hQm_safe
    exact (hR_step m _ _ hRm hXm hYm hQm).2

private theorem exists_init_coupling_of_stochDomNat {n : ℕ}
    {PX PY : Measure (Fin (n + 1) → ℕ)} [IsProbabilityMeasure PX] [IsProbabilityMeasure PY]
    (h0 : StochDomNat PX (fun ω ↦ ω 0) PY (fun ω ↦ ω 0)) :
    ∃ π₀ : ℕ × ℕ → ℝ≥0∞,
      (∀ i : ℕ, ∑' j : ℕ, π₀ (i, j) = PX {ω | ω 0 = i}) ∧
      (∀ j : ℕ, ∑' i : ℕ, π₀ (i, j) = PY {ω | ω 0 = j}) ∧
      (∀ p : ℕ × ℕ, π₀ p ≠ 0 → p.2 ≤ p.1) := by
  obtain ⟨πm, hπm, hle⟩ := (stochDomNat_iff_exists_isCoupling
    (Measurable.of_discrete (f := fun ω : Fin (n + 1) → ℕ ↦ ω 0))
    (Measurable.of_discrete (f := fun ω : Fin (n + 1) → ℕ ↦ ω 0))).mp h0
  refine ⟨fun p ↦ πm {p}, fun i ↦ ?_, fun j ↦ ?_, fun p hp ↦ ?_⟩
  · rw [← prod_map_fst_singleton,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      ← Measure.fst_apply MeasurableSet.of_discrete, congrFun (congrArg DFunLike.coe hπm.1) {i},
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]; rfl
  · rw [← prod_map_snd_singleton,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      ← Measure.snd_apply MeasurableSet.of_discrete, congrFun (congrArg DFunLike.coe hπm.2) {j},
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]; rfl
  · rw [ae_iff] at hle; by_contra hnot
    exact hp (measure_mono_null (Set.singleton_subset_iff.mpr hnot) hle)

private theorem ennreal_sub_add_sub {a b c : ℝ≥0∞} (hbc : c ≤ b) (hab : b ≤ a) (ha : a ≠ ⊤) :
    (a - b) + (b - c) = a - c := by
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top ha (hbc.trans hab)
  rw [← ENNReal.add_left_inj hc, add_assoc, tsub_add_cancel_of_le hbc,
    tsub_add_cancel_of_le hab, tsub_add_cancel_of_le (hbc.trans hab)]

private noncomputable def twoByTwoUpStep (rX rY : ℝ≥0∞) (i i' j' : ℕ) : ℝ≥0∞ :=
  if i' = i ∧ j' = i then 1 - rX
  else if i' = i + 1 ∧ j' = i then rX - rY
  else if i' = i + 1 ∧ j' = i + 1 then rY else 0

private theorem tsum_twoByTwoUpStep_snd {rX rY : ℝ≥0∞} (hr : rY ≤ rX) (i i' : ℕ) :
    ∑' j' : ℕ, twoByTwoUpStep rX rY i i' j' =
      if i' = i then 1 - rX else if i' = i + 1 then rX else 0 := by
  rcases eq_or_ne i' i with rfl | hi₀
  · rw [tsum_eq_single i' (fun j' hne ↦ by simp [twoByTwoUpStep, hne])]; simp [twoByTwoUpStep]
  · rcases eq_or_ne i' (i + 1) with rfl | hi₁
    · simp only [hi₀, ↓reduceIte]
      rw [tsum_eq_two_terms (by omega : i ≠ i + 1)
        (fun k hk1 hk2 ↦ by simp [twoByTwoUpStep, hk1, hk2])]
      simp [twoByTwoUpStep, tsub_add_cancel_of_le hr]
    · simp only [hi₀, hi₁, ↓reduceIte, tsum_eq_zero_iff]; intro j'; simp [twoByTwoUpStep, hi₀, hi₁]

private theorem tsum_twoByTwoUpStep_fst {rX rY : ℝ≥0∞} (hr : rY ≤ rX) (hr1 : rX ≤ 1) (i j' : ℕ) :
    ∑' i' : ℕ, twoByTwoUpStep rX rY i i' j' =
      if j' = i then 1 - rY else if j' = i + 1 then rY else 0 := by
  rcases eq_or_ne j' i with rfl | hj₀
  · rw [tsum_eq_two_terms (by omega : j' ≠ j' + 1)
      (fun k hk1 hk2 ↦ by simp [twoByTwoUpStep, hk1, hk2])]
    simp only [twoByTwoUpStep, ↓reduceIte, and_self, Nat.succ_ne_self, false_and]
    exact ennreal_sub_add_sub hr hr1 ENNReal.one_ne_top
  · rcases eq_or_ne j' (i + 1) with rfl | hj₁
    · simp only [↓reduceIte]
      rw [tsum_eq_single (i + 1) (fun k hne ↦ by simp [twoByTwoUpStep, hne])]
      simp [twoByTwoUpStep]
    · simp only [hj₀, hj₁, ↓reduceIte, tsum_eq_zero_iff]; intro i'; simp [twoByTwoUpStep, hj₀, hj₁]

private noncomputable def twoByTwoDownStep (dX dY : ℝ≥0∞) (i j i' j' : ℕ) : ℝ≥0∞ :=
  if i' = i ∧ j' = j then 1 - dX
  else if i' = i - 1 ∧ j' = j then dX - dY
  else if i' = i - 1 ∧ j' = j - 1 then dY else 0

private theorem tsum_twoByTwoDownStep_snd {dX dY : ℝ≥0∞} (hd : dY ≤ dX)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (i' : ℕ) :
    ∑' j' : ℕ, twoByTwoDownStep dX dY i j i' j' =
      if i' = i then 1 - dX else if i' = i - 1 then dX else 0 := by
  have hi_ne : i ≠ i - 1 := by omega
  have hj_ne : j ≠ j - 1 := by omega
  rcases eq_or_ne i' i with rfl | hi₀
  · rw [tsum_eq_single j (fun j' hne ↦ by simp [twoByTwoDownStep, hi_ne, hne])]
    simp [twoByTwoDownStep]
  · rcases eq_or_ne i' (i - 1) with rfl | hi₁
    · simp only [hi₀, ↓reduceIte]
      rw [tsum_eq_two_terms hj_ne (fun k hk1 hk2 ↦ by simp [twoByTwoDownStep, hk1, hk2])]
      simp [twoByTwoDownStep, hi_ne.symm, hj_ne.symm, tsub_add_cancel_of_le hd]
    · simp only [hi₀, hi₁, ↓reduceIte, tsum_eq_zero_iff]
      intro j'; simp [twoByTwoDownStep, hi₀, hi₁]

private theorem tsum_twoByTwoDownStep_fst {dX dY : ℝ≥0∞} (hd : dY ≤ dX) (hd1 : dX ≤ 1)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (j' : ℕ) :
    ∑' i' : ℕ, twoByTwoDownStep dX dY i j i' j' =
      if j' = j then 1 - dY else if j' = j - 1 then dY else 0 := by
  have hi_ne : i ≠ i - 1 := by omega
  have hj_ne : j ≠ j - 1 := by omega
  rcases eq_or_ne j' j with rfl | hj₀
  · rw [tsum_eq_two_terms hi_ne (fun k hk1 hk2 ↦ by simp [twoByTwoDownStep, hk1, hk2])]
    simp only [twoByTwoDownStep, ↓reduceIte, and_self, hi_ne.symm, false_and]
    exact ennreal_sub_add_sub hd hd1 ENNReal.one_ne_top
  · rcases eq_or_ne j' (j - 1) with rfl | hj₁
    · simp only [↓reduceIte]
      rw [tsum_eq_single (i - 1) (fun k hne ↦ by simp [twoByTwoDownStep, hne, hj_ne.symm])]
      simp [twoByTwoDownStep, hj_ne.symm]
    · simp only [hj₀, hj₁, ↓reduceIte, tsum_eq_zero_iff]
      intro i'; simp [twoByTwoDownStep, hj₀, hj₁]

private theorem canonicalStepKernel_birth_formula {n : ℕ} {P : Measure (Fin (n + 1) → ℕ)}
    [IsFiniteMeasure P] (hP : IsPureBirthChain P) (m : Fin n) (i i' : ℕ) :
    canonicalStepKernel P m i i' =
      if i' = i then 1 - canonicalStepKernel P m i (i + 1)
      else if i' = i + 1 then canonicalStepKernel P m i (i + 1) else 0 := by
  have hstay := canonicalStepKernel_birth_stay hP m i
  have hle1 : canonicalStepKernel P m i (i + 1) ≤ 1 := by rw [← hstay]; exact le_add_self
  rcases eq_or_ne i' i with rfl | hi₀
  · simp only [↓reduceIte]
    exact (ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top hle1) hstay.symm).symm
  · rcases eq_or_ne i' (i + 1) with rfl | hi₁
    · simp
    · simp only [hi₀, hi₁, ↓reduceIte]; by_contra hk0
      rcases canonicalStepKernel_birth_support hP m i i' hk0 with h1 | h2 <;> contradiction

private theorem canonicalStepKernel_death_formula {n : ℕ} {P : Measure (Fin (n + 1) → ℕ)}
    [IsFiniteMeasure P] (hP : IsPureDeathChain P) (m : Fin n) {i : ℕ} (hi : 1 ≤ i) (i' : ℕ) :
    canonicalStepKernel P m i i' =
      if i' = i then 1 - canonicalStepKernel P m i (i - 1)
      else if i' = i - 1 then canonicalStepKernel P m i (i - 1) else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hstay := canonicalStepKernel_death_stay_succ hP m k
  have hle1 : canonicalStepKernel P m (k + 1) k ≤ 1 := by rw [← hstay]; exact le_add_self
  rcases eq_or_ne i' (k + 1) with rfl | hi₀
  · simp only [↓reduceIte]
    exact (ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top hle1) hstay.symm).symm
  · rcases eq_or_ne i' k with rfl | hi₁
    · simp
    · by_cases hk0 : canonicalStepKernel P m (k + 1) i' = 0
      · simp [hi₀, hi₁, hk0]
      · rcases canonicalStepKernel_death_support hP m (k + 1) i' hk0 with h1 | h2 <;> omega

private theorem canonicalStepKernel_eq_of_death_prob_eq {n : ℕ}
    {PX PY : Measure (Fin (n + 1) → ℕ)} [IsFiniteMeasure PX] [IsFiniteMeasure PY]
    (hPX : IsPureDeathChain PX) (hPY : IsPureDeathChain PY)
    (hr : ∀ (m : Fin n) (i : ℕ),
      PX {ω | ω m.castSucc = i} ≠ 0 → PY {ω | ω m.castSucc = i} ≠ 0 →
        (PX[|{ω | ω m.castSucc = i}]).real {ω | ω m.succ = i - 1} =
          (PY[|{ω | ω m.castSucc = i}]).real {ω | ω m.succ = i - 1})
    (m : Fin n) (i : ℕ)
    (hXi : PX {ω | ω m.castSucc = i} ≠ 0) (hYi : PY {ω | ω m.castSucc = i} ≠ 0) (k : ℕ) :
    canonicalStepKernel PX m i k = canonicalStepKernel PY m i k := by
  cases i with
  | zero =>
    cases k with
    | zero =>
      rw [canonicalStepKernel_death_stay_zero hPX m, canonicalStepKernel_death_stay_zero hPY m]
    | succ k =>
      have hk0 : ∀ {P : Measure (Fin (n + 1) → ℕ)}, IsPureDeathChain P →
          canonicalStepKernel P m 0 (k + 1) = 0 := fun hP ↦ by
        by_contra hne
        rcases canonicalStepKernel_death_support hP m 0 (k + 1) hne with h1 | h2 <;> omega
      rw [hk0 hPX, hk0 hPY]
  | succ i =>
    have hreal := hr m (i + 1) hXi hYi
    simp only [Nat.add_sub_cancel] at hreal
    let _ : IsProbabilityMeasure (PX[|{ω | ω m.castSucc = i + 1}]) := cond_isProbabilityMeasure hXi
    let _ : IsProbabilityMeasure (PY[|{ω | ω m.castSucc = i + 1}]) := cond_isProbabilityMeasure hYi
    have heq_sub : canonicalStepKernel PX m (i + 1) i = canonicalStepKernel PY m (i + 1) i := by
      simp only [canonicalStepKernel, hXi, hYi, ↓reduceIte]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
    rw [canonicalStepKernel_death_formula hPX m (by omega) k,
      canonicalStepKernel_death_formula hPY m (by omega) k]
    simp only [Nat.add_sub_cancel, heq_sub]

private theorem fin_step_preorder {n : ℕ} {R : ℕ → ℕ → Prop}
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (f : Fin (n + 1) → ℕ) (hstep : ∀ m : Fin n, R (f m.castSucc) (f m.succ))
    (m₁ m₂ : Fin (n + 1)) (hm : m₁ ≤ m₂) : R (f m₁) (f m₂) := by
  induction hd : m₂.1 - m₁.1 generalizing m₂ with
  | zero => have hm_eq : m₁ = m₂ := Fin.ext (by omega); subst hm_eq; exact hrefl _
  | succ d ih =>
    have hm_lt : m₁.1 < m₂.1 := by omega
    let prev : Fin n := ⟨m₂.1 - 1, by omega⟩
    rw [show m₂ = prev.succ from Fin.ext (by simp [prev]; omega)]
    exact htrans _ _ _
      (ih prev.castSucc (Fin.le_def.mpr (by simp [prev]; omega)) (by simp [prev]; omega))
      (hstep prev)

end MarkovCouplingEngine

/-- **Lemma 3.1**: Let `PX` and `PY` be two
(possibly time-inhomogeneous) pure birth chains on `Fin (n + 1) → ℕ`. If `PX` stochastically
dominates `PY` at time `0` and at every step `m : Fin n` and state `i : ℕ` with positive marginal
mass under both laws the one-step birth probability of `PX` is at least that of `PY`, then `PX`
stochastically dominates `PY` as an entire process (`StochDomProc`). -/
theorem birth_process_dominance {n : ℕ}
    {PX PY : Measure (Fin (n + 1) → ℕ)} [IsProbabilityMeasure PX] [IsProbabilityMeasure PY]
    (hPX : IsPureBirthChain PX) (hPY : IsPureBirthChain PY)
    (h0 : StochDomNat PX (fun ω ↦ ω 0) PY (fun ω ↦ ω 0))
    (hr : ∀ (m : Fin n) (i : ℕ),
      PX {ω | ω m.castSucc = i} ≠ 0 → PY {ω | ω m.castSucc = i} ≠ 0 →
        (PY[|{ω | ω m.castSucc = i}]).real {ω | ω m.succ = i + 1} ≤
          (PX[|{ω | ω m.castSucc = i}]).real {ω | ω m.succ = i + 1}) :
    StochDomProc PX (fun m ω ↦ ω m) PY (fun m ω ↦ ω m) := by
  obtain ⟨π₀, hπ₀_fst, hπ₀_snd, hπ₀_ord⟩ := exists_init_coupling_of_stochDomNat h0
  let Q : Fin n → ℕ × ℕ → ℕ × ℕ → ℝ≥0∞ := fun m p q ↦
    if p.1 = p.2 then
      twoByTwoUpStep (canonicalStepKernel PX m p.1 (p.1 + 1))
        (canonicalStepKernel PY m p.1 (p.1 + 1)) p.1 q.1 q.2
    else canonicalStepKernel PX m p.1 q.1 * canonicalStepKernel PY m p.2 q.2
  have hr_enn : ∀ (m : Fin n) (i : ℕ),
      PX {ω | ω m.castSucc = i} ≠ 0 → PY {ω | ω m.castSucc = i} ≠ 0 →
        canonicalStepKernel PY m i (i + 1) ≤ canonicalStepKernel PX m i (i + 1) := by
    intro m i hXi hYi
    have hreal := hr m i hXi hYi
    simp only [canonicalStepKernel, hYi, hXi, ↓reduceIte]
    let _ : IsProbabilityMeasure (PY[|{ω | ω m.castSucc = i}]) := cond_isProbabilityMeasure hYi
    let _ : IsProbabilityMeasure (PX[|{ω | ω m.castSucc = i}]) := cond_isProbabilityMeasure hXi
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  obtain ⟨π, hπ, hord⟩ := exists_inhomMarkovCoupling hPX.1 hPY.1 π₀ Q hπ₀_fst hπ₀_snd
    (fun m i j i' hXi hYj ↦ by
      simp only [Q]; split_ifs with hij
      · subst hij; rw [tsum_twoByTwoUpStep_snd (hr_enn m i hXi hYj) i i',
          ← canonicalStepKernel_birth_formula hPX m i i']
      · rw [ENNReal.tsum_mul_left, tsum_canonicalStepKernel (P := PY) m j, mul_one])
    (fun m i j j' hXi hYj ↦ by
      simp only [Q]; split_ifs with hij
      · subst hij
        have hr1 : canonicalStepKernel PX m i (i + 1) ≤ 1 := by
          rw [← canonicalStepKernel_birth_stay hPX m i]; exact le_add_self
        rw [tsum_twoByTwoUpStep_fst (hr_enn m i hXi hYj) hr1 i j',
          ← canonicalStepKernel_birth_formula hPY m i j']
      · rw [ENNReal.tsum_mul_right, tsum_canonicalStepKernel (P := PX) m i, one_mul])
    (fun _ p ↦ p.2 ≤ p.1) (fun _ _ _ ↦ True) hπ₀_ord
    (fun m p q hp _ _ hQne ↦ by
      refine ⟨?_, trivial⟩
      by_cases hij : p.1 = p.2
      · simp only [Q, hij, ↓reduceIte, twoByTwoUpStep] at hQne
        split_ifs at hQne <;> first | exact absurd rfl hQne | omega
      · simp only [Q, hij, ↓reduceIte] at hQne
        rcases canonicalStepKernel_birth_support hPX m p.1 q.1 (left_ne_zero_of_mul hQne) with
          h1 | h1 <;>
        rcases canonicalStepKernel_birth_support hPY m p.2 q.2 (right_ne_zero_of_mul hQne) with
          h2 | h2 <;> omega)
  rw [stochDomProc_def,
    show (fun ω m ↦ ω m) = (id : (Fin (n + 1) → ℕ) → _) from rfl,
    Measure.map_id, Measure.map_id]
  exact ⟨π, hπ, by filter_upwards [hord] with z hz using hz.1⟩

/-- Coalescing coupling for two (possibly time-inhomogeneous) pure death chains `PX` and `PY` on
`Fin (n + 1) → ℕ` with `StochDomNat PX (· 0) PY (· 0)` and identical diagonal one-step death
probabilities: there exists a trajectory coupling `π` under which `z.2 m ≤ z.1 m` at all times
and the two paths remain equal forever once they meet
(`m₁ ≤ m₂ → z.1 m₁ = z.2 m₁ → z.1 m₂ = z.2 m₂`). -/
theorem death_process_coalescing_coupling {n : ℕ}
    {PX PY : Measure (Fin (n + 1) → ℕ)} [IsProbabilityMeasure PX] [IsProbabilityMeasure PY]
    (hPX : IsPureDeathChain PX) (hPY : IsPureDeathChain PY)
    (h0 : StochDomNat PX (fun ω ↦ ω 0) PY (fun ω ↦ ω 0))
    (hr : ∀ (m : Fin n) (i : ℕ),
      PX {ω | ω m.castSucc = i} ≠ 0 → PY {ω | ω m.castSucc = i} ≠ 0 →
        (PX[|{ω | ω m.castSucc = i}]).real {ω | ω m.succ = i - 1} =
          (PY[|{ω | ω m.castSucc = i}]).real {ω | ω m.succ = i - 1}) :
    ∃ π : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)),
      TauCeti.IsCoupling π PX PY ∧
        ∀ᵐ z ∂π, (∀ m : Fin (n + 1), z.2 m ≤ z.1 m) ∧
          ∀ (m₁ m₂ : Fin (n + 1)), m₁ ≤ m₂ → z.1 m₁ = z.2 m₁ → z.1 m₂ = z.2 m₂ := by
  obtain ⟨π₀, hπ₀_fst, hπ₀_snd, hπ₀_ord⟩ := exists_init_coupling_of_stochDomNat h0
  let Q : Fin n → ℕ × ℕ → ℕ × ℕ → ℝ≥0∞ := fun m p q ↦
    if p.1 = p.2 then (if q.1 = q.2 then canonicalStepKernel PX m p.1 q.1 else 0)
    else canonicalStepKernel PX m p.1 q.1 * canonicalStepKernel PY m p.2 q.2
  have hr_enn := canonicalStepKernel_eq_of_death_prob_eq hPX hPY hr
  obtain ⟨π, hπ, hord⟩ := exists_inhomMarkovCoupling hPX.1 hPY.1 π₀ Q hπ₀_fst hπ₀_snd
    (fun m i j i' hXi hYj ↦ by
      simp only [Q]; split_ifs with hij
      · subst hij; rw [tsum_eq_single i' fun k hne ↦ by simp [Ne.symm hne]]; simp
      · rw [ENNReal.tsum_mul_left, tsum_canonicalStepKernel (P := PY) m j, mul_one])
    (fun m i j j' hXi hYj ↦ by
      simp only [Q]; split_ifs with hij
      · subst hij; rw [tsum_eq_single j' fun k hne ↦ by simp [hne]]; simp [hr_enn m i hXi hYj j']
      · rw [ENNReal.tsum_mul_right, tsum_canonicalStepKernel (P := PX) m i, one_mul])
    (fun _ p ↦ p.2 ≤ p.1) (fun _ p q ↦ p.1 = p.2 → q.1 = q.2) hπ₀_ord
    (fun m p q hp _ _ hQne ↦ by
      by_cases hij : p.1 = p.2
      · by_cases hqeq : q.1 = q.2
        · exact ⟨by omega, fun _ ↦ hqeq⟩
        · simp [Q, hij, hqeq] at hQne
      · simp only [Q, hij, ↓reduceIte] at hQne
        rcases canonicalStepKernel_death_support hPX m p.1 q.1 (left_ne_zero_of_mul hQne) with
          h1 | h1 <;>
        rcases canonicalStepKernel_death_support hPY m p.2 q.2 (right_ne_zero_of_mul hQne) with
          h2 | h2 <;> exact ⟨by omega, fun h ↦ absurd h hij⟩)
  refine ⟨π, hπ, ?_⟩
  filter_upwards [hord] with z ⟨hle, hstep⟩
  refine ⟨hle, fun m₁ m₂ hm₁₂ heq₁ ↦ ?_⟩
  have h1 := hle m₁; have h2 := hle m₂
  have hmeet := fin_step_preorder (R := fun a b ↦ a = 0 → b = 0) (fun _ h ↦ h)
    (fun _ _ _ h1 h2 h0 ↦ h2 (h1 h0)) (fun m ↦ z.1 m - z.2 m)
    (fun m h0 ↦ by have hm := hle m.castSucc; have heq := hstep m (by omega); omega)
    m₁ m₂ hm₁₂ (by omega)
  omega

/-- Coalescing stochastic dominance for two (possibly time-inhomogeneous) pure death chains on
`Fin (n + 1) → ℕ` with ordered initial distributions and identical diagonal one-step death
probabilities. -/
theorem death_process_coalescing_dominance {n : ℕ}
    {PX PY : Measure (Fin (n + 1) → ℕ)} [IsProbabilityMeasure PX] [IsProbabilityMeasure PY]
    (hPX : IsPureDeathChain PX) (hPY : IsPureDeathChain PY)
    (h0 : StochDomNat PX (fun ω ↦ ω 0) PY (fun ω ↦ ω 0))
    (hr : ∀ (m : Fin n) (i : ℕ),
      PX {ω | ω m.castSucc = i} ≠ 0 → PY {ω | ω m.castSucc = i} ≠ 0 →
        (PX[|{ω | ω m.castSucc = i}]).real {ω | ω m.succ = i - 1} =
          (PY[|{ω | ω m.castSucc = i}]).real {ω | ω m.succ = i - 1}) :
    StochDomProc PX (fun m ω ↦ ω m) PY (fun m ω ↦ ω m) := by
  obtain ⟨π, hπ, hprop⟩ := death_process_coalescing_coupling hPX hPY h0 hr
  rw [stochDomProc_def,
    show (fun ω m ↦ ω m) = (id : (Fin (n + 1) → ℕ) → _) from rfl,
    Measure.map_id, Measure.map_id]
  exact ⟨π, hπ, by filter_upwards [hprop] with z hz using hz.1⟩

/-- Monotone-difference coupling for pure death chains (`main.tex` lines 631–636): if `PX` and `PY`
are pure death chains starting deterministically at `l` and `l - 1` (`1 ≤ l`), with equal diagonal
death probabilities and monotone off-diagonal death probabilities (`d_Y(i - 1) ≤ d_X(i)` for
`1 < i`), there exists a trajectory coupling `π` under which `z.2 m ≤ z.1 m` at all times and the
difference `m ↦ z.1 m - z.2 m` is antitone (taking values in `{0, 1}` and dropping from `1` to `0`
at most once). -/
theorem exists_death_process_monotone_diff_coupling {n l : ℕ} (hl : 1 ≤ l)
    {PX PY : Measure (Fin (n + 1) → ℕ)} [IsProbabilityMeasure PX] [IsProbabilityMeasure PY]
    (hPX : IsPureDeathChain PX) (hPY : IsPureDeathChain PY)
    (hX0 : ∀ᵐ ω ∂PX, ω 0 = l) (hY0 : ∀ᵐ ω ∂PY, ω 0 = l - 1)
    (hr_eq : ∀ (m : Fin n) (i : ℕ),
      PX {ω | ω m.castSucc = i} ≠ 0 → PY {ω | ω m.castSucc = i} ≠ 0 →
        (PX[|{ω | ω m.castSucc = i}]).real {ω | ω m.succ = i - 1} =
          (PY[|{ω | ω m.castSucc = i}]).real {ω | ω m.succ = i - 1})
    (hr_mono : ∀ (m : Fin n) (i : ℕ), 1 < i →
      PX {ω | ω m.castSucc = i} ≠ 0 → PY {ω | ω m.castSucc = i - 1} ≠ 0 →
        (PY[|{ω | ω m.castSucc = i - 1}]).real {ω | ω m.succ = i - 2} ≤
          (PX[|{ω | ω m.castSucc = i}]).real {ω | ω m.succ = i - 1}) :
    ∃ π : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)),
      TauCeti.IsCoupling π PX PY ∧
        ∀ᵐ z ∂π, (∀ m : Fin (n + 1), z.2 m ≤ z.1 m) ∧
          Antitone (fun m : Fin (n + 1) ↦ z.1 m - z.2 m) := by
  classical
  let π₀ : ℕ × ℕ → ℝ≥0∞ := fun p ↦ if p = (l, l - 1) then 1 else 0
  have hdet : ∀ {P : Measure (Fin (n + 1) → ℕ)} [IsProbabilityMeasure P] {c a : ℕ},
      (∀ᵐ ω ∂P, ω 0 = c) → P {ω | ω 0 = a} = if a = c then 1 else 0 := by
    intro P _ c a hae; by_cases hac : a = c
    · subst hac; simp only [↓reduceIte]
      have huniv : P {ω : Fin (n + 1) → ℕ | ω 0 = a} + P {ω | ω 0 ≠ a} = 1 := by
        rw [← measure_union (Set.disjoint_left.mpr fun _ (h1 : _ = _) (h2 : _ ≠ _) ↦ h2 h1)
          (MeasurableSet.of_discrete : MeasurableSet {ω : Fin (n + 1) → ℕ | ω 0 ≠ a}),
          show {ω : Fin (n + 1) → ℕ | ω 0 = a} ∪ {ω | ω 0 ≠ a} = Set.univ by ext ω; simp [em],
          measure_univ]
      rwa [ae_iff.mp hae, add_zero] at huniv
    · simp only [hac, ↓reduceIte]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      change ω 0 = a at hω; change ¬ ω 0 = c; rw [hω]; exact hac
  have hπ₀_fst : ∀ i : ℕ, ∑' j : ℕ, π₀ (i, j) = PX {ω | ω 0 = i} := fun i ↦ by
    rw [hdet hX0]; by_cases hil : i = l
    · subst hil; simp only [↓reduceIte]
      rw [tsum_eq_single (i - 1) fun j hne ↦ by simp [π₀, hne]]; simp [π₀]
    · simp only [hil, ↓reduceIte, tsum_eq_zero_iff]; intro j; simp [π₀, hil]
  have hπ₀_snd : ∀ j : ℕ, ∑' i : ℕ, π₀ (i, j) = PY {ω | ω 0 = j} := fun j ↦ by
    rw [hdet hY0]; by_cases hjl : j = l - 1
    · subst hjl; simp only [↓reduceIte]
      rw [tsum_eq_single l fun i hne ↦ by simp [π₀, hne]]; simp [π₀]
    · simp only [hjl, ↓reduceIte, tsum_eq_zero_iff]; intro i; simp [π₀, hjl]
  let Q : Fin n → ℕ × ℕ → ℕ × ℕ → ℝ≥0∞ := fun m p q ↦
    if p.1 = p.2 then (if q.1 = q.2 then canonicalStepKernel PX m p.1 q.1 else 0)
    else if p.1 = p.2 + 1 ∧ 1 < p.1 then
      twoByTwoDownStep (canonicalStepKernel PX m p.1 (p.1 - 1))
        (canonicalStepKernel PY m p.2 (p.2 - 1)) p.1 p.2 q.1 q.2
    else canonicalStepKernel PX m p.1 q.1 * canonicalStepKernel PY m p.2 q.2
  have hr_eq_enn := canonicalStepKernel_eq_of_death_prob_eq hPX hPY hr_eq
  have hr_mono_enn : ∀ (m : Fin n) (i : ℕ), 1 < i →
      PX {ω | ω m.castSucc = i} ≠ 0 → PY {ω | ω m.castSucc = i - 1} ≠ 0 →
        canonicalStepKernel PY m (i - 1) ((i - 1) - 1) ≤ canonicalStepKernel PX m i (i - 1) := by
    intro m i hi hXi hYi
    have hreal := hr_mono m i hi hXi hYi
    rw [show i - 2 = (i - 1) - 1 by omega] at hreal
    simp only [canonicalStepKernel, hYi, hXi, ↓reduceIte]
    let _ : IsProbabilityMeasure (PY[|{ω | ω m.castSucc = i - 1}]) := cond_isProbabilityMeasure hYi
    let _ : IsProbabilityMeasure (PX[|{ω | ω m.castSucc = i}]) := cond_isProbabilityMeasure hXi
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  obtain ⟨π, hπ, hord⟩ := exists_inhomMarkovCoupling hPX.1 hPY.1 π₀ Q hπ₀_fst hπ₀_snd
    (fun m i j i' hXi hYj ↦ by
      simp only [Q]; split_ifs with hij hstep1
      · subst hij; rw [tsum_eq_single i' fun k hne ↦ by simp [Ne.symm hne]]; simp
      · obtain ⟨hij1, hi1⟩ := hstep1; subst hij1
        have hd := hr_mono_enn m (j + 1) hi1 hXi (by simpa using hYj)
        have hform := canonicalStepKernel_death_formula hPX m (by omega : 1 ≤ j + 1) i'
        simp only [Nat.add_sub_cancel] at hd ⊢
        rw [tsum_twoByTwoDownStep_snd (i := j + 1) (j := j) hd (by omega) (by omega) i']
        simpa [Nat.add_sub_cancel] using hform.symm
      · rw [ENNReal.tsum_mul_left, tsum_canonicalStepKernel (P := PY) m j, mul_one])
    (fun m i j j' hXi hYj ↦ by
      simp only [Q]; split_ifs with hij hstep1
      · subst hij; rw [tsum_eq_single j' fun k hne ↦ by simp [hne]]; simp [hr_eq_enn m i hXi hYj j']
      · obtain ⟨hij1, hi1⟩ := hstep1; subst hij1
        have hd := hr_mono_enn m (j + 1) hi1 hXi (by simpa using hYj)
        have hform := canonicalStepKernel_death_formula hPY m (by omega : 1 ≤ j) j'
        simp only [Nat.add_sub_cancel] at hd ⊢
        have hd1 : canonicalStepKernel PX m (j + 1) j ≤ 1 := by
          rw [← canonicalStepKernel_death_stay_succ hPX m j]; exact le_add_self
        rw [tsum_twoByTwoDownStep_fst (i := j + 1) (j := j) hd hd1 (by omega) (by omega) j',
          ← hform]
      · rw [ENNReal.tsum_mul_right, tsum_canonicalStepKernel (P := PX) m i, one_mul])
    (fun _ p ↦ p.2 ≤ p.1 ∧ p.1 - p.2 ≤ 1) (fun _ p q ↦ q.1 - q.2 ≤ p.1 - p.2)
    (fun p hp ↦ by
      simp only [π₀] at hp; split_ifs at hp with hpair
      · subst hpair; dsimp; omega
      · exact absurd rfl hp)
    (fun m p q hp _ _ hQne ↦ by
      obtain ⟨hp_le, hp_diff⟩ := hp
      by_cases hij : p.1 = p.2
      · by_cases hqeq : q.1 = q.2
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
        · simp [Q, hij, hqeq] at hQne
      · by_cases hstep1 : p.1 = p.2 + 1 ∧ 1 < p.1
        · dsimp only [Q] at hQne
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
            ite_eq_left_iff.mpr (fun h ↦ absurd hstep1 h)] at hQne
          dsimp only [twoByTwoDownStep] at hQne
          obtain ⟨hp12, hp1⟩ := hstep1
          split_ifs at hQne <;>
            first | exact absurd rfl hQne | exact ⟨⟨by omega, by omega⟩, by omega⟩
        · dsimp only [Q] at hQne
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hstep1)] at hQne
          rcases canonicalStepKernel_death_support hPX m p.1 q.1 (left_ne_zero_of_mul hQne) with
            h1 | h1 <;>
          rcases canonicalStepKernel_death_support hPY m p.2 q.2 (right_ne_zero_of_mul hQne) with
            h2 | h2 <;> exact ⟨⟨by omega, by omega⟩, by omega⟩)
  refine ⟨π, hπ, ?_⟩
  filter_upwards [hord] with z ⟨hR, hstep⟩
  exact ⟨fun m ↦ (hR m).1, fin_step_preorder (R := fun a b ↦ b ≤ a) (fun _ ↦ le_rfl)
    (fun _ _ _ h1 h2 ↦ h2.trans h1) (fun m ↦ z.1 m - z.2 m) hstep⟩

end Papers.arxiv_2501_05758
