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

public import Papers.arxiv_2501_05758.MarkovCoupling

/-!
# Nonempty-Bus Monotonicity, Terminal Conditioning, and Time Reversal

Formalization of Sections 3.2, 3.3, and 3.4 of Imre Péter Tóth's paper `arXiv:2501.05758v1`:
Lemma 3.2 (`isPureBirthChain_nonemptyBusCount`, `nonemptyBusCount_birth_prob`,
`nonempty_bus_dominance_1`, `nonemptyBusCount_stochDomNat`), Lemma 3.3
(`isInhomMarkovChain_cond_terminal`), and Section 3.4 on time reversal (`revTrajectory`,
`isInhomMarkovChain_map_revTrajectory`, `isPureDeathChain_map_revTrajectory`,
`isPureBirthChain_map_revTrajectory`, `revTrajectory_step_cond_eq`,
`cond_terminal_map_revTrajectory_comm`).

## Main declarations

- `Papers.arxiv_2501_05758.isPureBirthChain_nonemptyBusCount`,
  `Papers.arxiv_2501_05758.nonemptyBusCount_birth_prob`,
  `Papers.arxiv_2501_05758.nonempty_bus_dominance_1` (Lemma 3.2),
  `Papers.arxiv_2501_05758.nonemptyBusCount_stochDomNat`
- `Papers.arxiv_2501_05758.isInhomMarkovChain_cond_terminal` (Lemma 3.3)
- `Papers.arxiv_2501_05758.revTrajectory`,
  `Papers.arxiv_2501_05758.isInhomMarkovChain_map_revTrajectory`,
  `Papers.arxiv_2501_05758.isPureDeathChain_map_revTrajectory`,
  `Papers.arxiv_2501_05758.isPureBirthChain_map_revTrajectory`,
  `Papers.arxiv_2501_05758.revTrajectory_step_cond_eq`,
  `Papers.arxiv_2501_05758.cond_terminal_map_revTrajectory_comm` (Section 3.4)

## Source correspondence

- `§3.2` (`\label{lem:nonempty_bus_dominance_1}`, Lemma 3.2): `isPureBirthChain_nonemptyBusCount`,
  `nonemptyBusCount_birth_prob`, `nonempty_bus_dominance_1`, `nonemptyBusCount_stochDomNat`.
- `§3.3` (`\label{lem:MC_conditioning}`, Lemma 3.3): `isInhomMarkovChain_cond_terminal`.
- `§3.4`: `revTrajectory`, `isInhomMarkovChain_map_revTrajectory`,
  `isPureDeathChain_map_revTrajectory`, `isPureBirthChain_map_revTrajectory`,
  `revTrajectory_step_cond_eq`, `cond_terminal_map_revTrajectory_comm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_05758

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

/-! ### Stochastic monotonicity of the number of nonempty buses (Lemma 3.2) -/

section NonemptyBusHelpers

private theorem occupiedBuses_congr_prefix {k n m t : ℕ} (htm : t ≤ m)
    {ω₁ ω₂ : BusConfig k n} (h : ∀ u : Fin n, u.1 < m → ω₁ u = ω₂ u) :
    occupiedBuses k n t ω₁ = occupiedBuses k n t ω₂ := by
  ext b; simp only [mem_occupiedBuses]
  exact ⟨fun ⟨u, hut, hu⟩ ↦ ⟨u, hut, (h u (lt_of_lt_of_le hut htm)).symm.trans hu⟩,
    fun ⟨u, hut, hu⟩ ↦ ⟨u, hut, (h u (lt_of_lt_of_le hut htm)).trans hu⟩⟩

private theorem nonemptyBusCount_congr_prefix {k n m t : ℕ} (htm : t ≤ m)
    {ω₁ ω₂ : BusConfig k n} (h : ∀ u : Fin n, u.1 < m → ω₁ u = ω₂ u) :
    nonemptyBusCount k n t ω₁ = nonemptyBusCount k n t ω₂ := by
  rw [nonemptyBusCount_def, nonemptyBusCount_def, occupiedBuses_congr_prefix htm h]

private def prefixSlice {k n : ℕ} (m : Fin n) (ω : BusConfig k n) : Fin m.1 → Fin k :=
  fun r ↦ ω ⟨r.1, lt_trans r.2 m.2⟩

private def prefixExtend {k n : ℕ} (hk : 1 ≤ k) (m : Fin n) (v : Fin m.1 → Fin k) :
    BusConfig k n :=
  fun u ↦ if h : u.1 < m.1 then v ⟨u.1, h⟩ else ⟨0, hk⟩

private theorem prefixExtend_congr {k n : ℕ} (hk : 1 ≤ k) (m : Fin n)
    {ω : BusConfig k n} (u : Fin n) (hu : u.1 < m.1) :
    prefixExtend hk m (prefixSlice m ω) u = ω u := by simp [prefixExtend, prefixSlice, hu]

private theorem card_prefixFiber_step_mem {k n : ℕ} (m : Fin n) (v : Fin m.1 → Fin k)
    (B : Finset (Fin k)) :
    #(Finset.univ.filter fun ω : BusConfig k n ↦ prefixSlice m ω = v ∧ ω m ∈ B) =
      #B * k ^ (n - m.1 - 1) := by
  let Tail := Fin (n - m.1 - 1) → Fin k
  let fwd : BusConfig k n → Fin k × Tail := fun ω ↦
    (ω m, fun t : Fin (n - m.1 - 1) ↦ ω ⟨m.1 + 1 + t.1, by omega⟩)
  let bwd : Fin k × Tail → BusConfig k n := fun p u ↦
    if hlt : u.1 < m.1 then v ⟨u.1, hlt⟩
    else if heq : u.1 = m.1 then p.1
    else p.2 ⟨u.1 - (m.1 + 1), by omega⟩
  have hcard :
      #(Finset.univ.filter fun ω : BusConfig k n ↦ prefixSlice m ω = v ∧ ω m ∈ B) =
        #(B ×ˢ (Finset.univ : Finset Tail)) := by
    refine Finset.card_bij (fun ω _ ↦ fwd ω) ?_ ?_ ?_
    · intro ω hω; exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hω).2.2, Finset.mem_univ _⟩
    · intro ω₁ hω₁ ω₂ hω₂ heq
      have hv₁ : prefixSlice m ω₁ = v := (Finset.mem_filter.mp hω₁).2.1
      have hv₂ : prefixSlice m ω₂ = v := (Finset.mem_filter.mp hω₂).2.1
      refine funext fun u ↦ ?_
      by_cases hlt : u.1 < m.1
      · exact (congrFun hv₁ ⟨u.1, hlt⟩).trans (congrFun hv₂ ⟨u.1, hlt⟩).symm
      · by_cases heqm : u.1 = m.1
        · have hum : u = m := Fin.ext heqm; subst hum; exact congrArg Prod.fst heq
        · have hidx : (⟨m.1 + 1 + (u.1 - (m.1 + 1)), by omega⟩ : Fin n) = u :=
            Fin.ext (by dsimp; omega)
          simpa only [fwd, hidx] using congrFun (congrArg Prod.snd heq) ⟨u.1 - (m.1 + 1), by omega⟩
    · intro p hp
      refine ⟨bwd p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · refine funext fun r ↦ ?_; dsimp only [prefixSlice, bwd]; rw [dite_eq_left r.2]
      · have hnotlt : ¬ m.1 < m.1 := lt_irrefl _
        simpa [bwd, hnotlt] using (Finset.mem_product.mp hp).1
      · refine Prod.ext (by simp [fwd, bwd]) (funext fun t ↦ ?_)
        have hnotlt : ¬ m.1 + 1 + t.1 < m.1 := by omega
        have hnoteq : m.1 + 1 + t.1 ≠ m.1 := by omega
        have hsub : m.1 + 1 + t.1 - (m.1 + 1) = t.1 := by omega
        simp only [fwd, bwd, hnotlt, ↓reduceDIte, hnoteq, hsub]
  simp [hcard, Tail]

private theorem card_filter_prefixSlice_and {k n : ℕ} (m : Fin n)
    (V : Finset (Fin m.1 → Fin k)) (P : BusConfig k n → Prop) [DecidablePred P] (c : ℕ)
    (hc : ∀ v ∈ V, #(Finset.univ.filter fun ω : BusConfig k n ↦ prefixSlice m ω = v ∧ P ω) = c) :
    #(Finset.univ.filter fun ω : BusConfig k n ↦ prefixSlice m ω ∈ V ∧ P ω) = #V * c := by
  have hbi : (Finset.univ.filter fun ω : BusConfig k n ↦ prefixSlice m ω ∈ V ∧ P ω) =
      V.biUnion (fun v ↦ Finset.univ.filter fun ω : BusConfig k n ↦ prefixSlice m ω = v ∧ P ω) := by
    ext ω; simp [and_left_comm]
  rw [hbi, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  · intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro ω h₁ h₂
    exact hne (((Finset.mem_filter.mp h₁).2.1).symm.trans (Finset.mem_filter.mp h₂).2.1)

private theorem busProb_cond_prefixSet_step {k n : ℕ} (hk : 1 ≤ k) (m : Fin n)
    (V : Finset (Fin m.1 → Fin k)) (i j : ℕ)
    (hVi : ∀ v ∈ V, nonemptyBusCount k n m.1 (prefixExtend hk m v) = i)
    (hVne : V.Nonempty) :
    ((busProb k n)[|{ω : BusConfig k n | prefixSlice m ω ∈ V}])
        {ω : BusConfig k n | nonemptyBusCount k n (m.1 + 1) ω = j} =
      (if j = i + 1 then (k - i : ℝ≥0∞) else if j = i then (i : ℝ≥0∞) else 0) / (k : ℝ≥0∞) := by
  classical
  let E : Set (BusConfig k n) := {ω | prefixSlice m ω ∈ V}
  let F : Set (BusConfig k n) := {ω | nonemptyBusCount k n (m.1 + 1) ω = j}
  let c : ℕ := if j = i + 1 then k - i else if j = i then i else 0
  have hcard_E : #(Finset.univ.filter fun ω : BusConfig k n ↦ ω ∈ E) =
      #V * (k * k ^ (n - m.1 - 1)) := by
    convert card_filter_prefixSlice_and m V (fun ω ↦ ω m ∈ Finset.univ)
      (k * k ^ (n - m.1 - 1)) fun v _ ↦ by
        rw [card_prefixFiber_step_mem m v Finset.univ, Finset.card_univ, Fintype.card_fin]
    simp [E]
  have hcard_EF : #(Finset.univ.filter fun ω : BusConfig k n ↦ ω ∈ E ∩ F) =
      #V * (c * k ^ (n - m.1 - 1)) := by
    convert card_filter_prefixSlice_and m V (fun ω ↦ nonemptyBusCount k n (m.1 + 1) ω = j)
      (c * k ^ (n - m.1 - 1)) (fun v hv ↦ ?_)
    · simp [E, F]
    · let occ : Finset (Fin k) := occupiedBuses k n m.1 (prefixExtend hk m v)
      have hocc_card : #occ = i := hVi v hv
      let B : Finset (Fin k) := if j = i + 1 then occᶜ else if j = i then occ else ∅
      have hB_card : #B = c := by
        simp only [B, c]; split_ifs
        · rw [Finset.card_compl, Fintype.card_fin, hocc_card]
        · exact hocc_card
        · rfl
      have hfilt_eq :
          (Finset.univ.filter fun ω : BusConfig k n ↦
            prefixSlice m ω = v ∧ nonemptyBusCount k n (m.1 + 1) ω = j) =
          Finset.univ.filter fun ω : BusConfig k n ↦ prefixSlice m ω = v ∧ ω m ∈ B := by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun hslice ↦ ?_
        have hocc_eq : occupiedBuses k n m.1 ω = occ :=
          occupiedBuses_congr_prefix le_rfl fun u hu ↦ by
            rw [← hslice]; exact (prefixExtend_congr hk m u hu).symm
        have hcnt_eq : nonemptyBusCount k n m.1 ω = i := by
          rw [nonemptyBusCount_def, hocc_eq, hocc_card]
        rw [nonemptyBusCount_succ_of_lt m.2, hcnt_eq, hocc_eq]
        by_cases hmem : ω m ∈ occ
        · simp only [hmem, ↓reduceIte, add_zero, B]
          split_ifs <;> simp_all; omega
        · simp only [hmem, ↓reduceIte, B]
          split_ifs <;> simp_all; omega
      rw [hfilt_eq, card_prefixFiber_step_mem m v B, hB_card]
  have hpow_ne : ((#V * k ^ (n - m.1 - 1) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Finset.card_pos.mpr hVne) (Nat.pow_pos hk)).ne'
  have hpow_top : ((#V * k ^ (n - m.1 - 1) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hk_ne : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  have hkn_ne : (k : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n hk_ne
  have hkn_top : (k : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top hk_top
  have hc_cast :
      (c : ℝ≥0∞) = if j = i + 1 then (k - i : ℝ≥0∞) else if j = i then (i : ℝ≥0∞) else 0 := by
    have hi_le : i ≤ k := by
      rw [← hVi _ hVne.choose_spec]; exact nonemptyBusCount_le_buses k n m.1 _
    simp only [c]; split_ifs
    · refine (ENNReal.sub_eq_of_eq_add (ENNReal.natCast_ne_top i) ?_).symm
      rw [← Nat.cast_add, Nat.sub_add_cancel hi_le]
    · rfl
    · simp
  rw [cond_apply MeasurableSet.of_discrete, busProb_apply hk E, busProb_apply hk (E ∩ F),
    hcard_E, hcard_EF, div_eq_mul_inv, div_eq_mul_inv,
    show ((#V * (c * k ^ (n - m.1 - 1)) : ℕ) : ℝ≥0∞) =
      ((#V * k ^ (n - m.1 - 1) : ℕ) : ℝ≥0∞) * (c : ℝ≥0∞) by push_cast; ring,
    show ((#V * (k * k ^ (n - m.1 - 1)) : ℕ) : ℝ≥0∞) =
      ((#V * k ^ (n - m.1 - 1) : ℕ) : ℝ≥0∞) * (k : ℝ≥0∞) by push_cast; ring,
    ENNReal.mul_inv (.inl (mul_ne_zero hpow_ne hk_ne)) (.inl (ENNReal.mul_ne_top hpow_top hk_top)),
    ENNReal.mul_inv (.inl hpow_ne) (.inl hpow_top), inv_inv]
  have hrearr :
      (((#V * k ^ (n - m.1 - 1) : ℕ) : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞) ^ n) *
        (((#V * k ^ (n - m.1 - 1) : ℕ) : ℝ≥0∞) * (c : ℝ≥0∞) * ((k : ℝ≥0∞) ^ n)⁻¹) =
      (((#V * k ^ (n - m.1 - 1) : ℕ) : ℝ≥0∞) * ((#V * k ^ (n - m.1 - 1) : ℕ) : ℝ≥0∞)⁻¹) *
        ((k : ℝ≥0∞) ^ n * ((k : ℝ≥0∞) ^ n)⁻¹) * ((c : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹) := by ring
  rw [hrearr, ENNReal.mul_inv_cancel hpow_ne hpow_top, ENNReal.mul_inv_cancel hkn_ne hkn_top,
    one_mul, one_mul, ← div_eq_mul_inv, hc_cast]

private theorem nonemptyBusCount_cond_eq {k n : ℕ} (hk : 1 ≤ k) (m : Fin n)
    (S : Set (Fin (n + 1) → ℕ)) (V : Finset (Fin m.1 → Fin k)) (i j : ℕ)
    (hpre : (fun ω (t : Fin (n + 1)) ↦ nonemptyBusCount k n t.1 ω) ⁻¹' S =
      {ω : BusConfig k n | prefixSlice m ω ∈ V})
    (hVi : ∀ v ∈ V, nonemptyBusCount k n m.1 (prefixExtend hk m v) = i) (hVne : V.Nonempty) :
    (((busProb k n).map fun ω (t : Fin (n + 1)) ↦ nonemptyBusCount k n t.1 ω)[|S])
        {z | z m.succ = j} =
      (if j = i + 1 then (k - i : ℝ≥0∞) else if j = i then (i : ℝ≥0∞) else 0) / (k : ℝ≥0∞) := by
  rw [cond_apply MeasurableSet.of_discrete, Measure.map_apply Measurable.of_discrete
      MeasurableSet.of_discrete, Measure.map_apply Measurable.of_discrete
      MeasurableSet.of_discrete, Set.preimage_inter, hpre]
  exact (cond_apply MeasurableSet.of_discrete _ _).symm.trans
    (busProb_cond_prefixSet_step hk m V i j hVi hVne)

private theorem preimage_eval_eq_prefixSlice {k n : ℕ} (hk : 1 ≤ k) (m : Fin n) (i : ℕ) :
    (fun ω (t : Fin (n + 1)) ↦ nonemptyBusCount k n t.1 ω) ⁻¹' {z | z m.castSucc = i} =
      {ω : BusConfig k n | prefixSlice m ω ∈ Finset.univ.filter fun v ↦
        nonemptyBusCount k n m.1 (prefixExtend hk m v) = i} := by
  ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rw [nonemptyBusCount_congr_prefix le_rfl fun u hu ↦ prefixExtend_congr hk m u hu]; rfl

private theorem nonempty_of_map_prefixSlice_ne_zero {k n : ℕ} (m : Fin n)
    {S : Set (Fin (n + 1) → ℕ)} {V : Finset (Fin m.1 → Fin k)}
    (hpre : (fun ω (t : Fin (n + 1)) ↦ nonemptyBusCount k n t.1 ω) ⁻¹' S =
      {ω : BusConfig k n | prefixSlice m ω ∈ V})
    (hpos : ((busProb k n).map fun ω (t : Fin (n + 1)) ↦ nonemptyBusCount k n t.1 ω) S ≠ 0) :
    V.Nonempty := by
  by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
  exact hpos (by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre, hempty]; simp)

end NonemptyBusHelpers

/-- For `1 ≤ k`, the nonempty bus count process $N^{(k)}_\bullet$ indexed by `Fin (n + 1)` under
`busProb k n` is a pure birth Markov chain (`IsPureBirthChain`). -/
theorem isPureBirthChain_nonemptyBusCount {k n : ℕ} (hk : 1 ≤ k) :
    IsPureBirthChain ((busProb k n).map fun ω (m : Fin (n + 1)) ↦ nonemptyBusCount k n m.1 ω) := by
  classical
  let φ : BusConfig k n → Fin (n + 1) → ℕ := fun ω m ↦ nonemptyBusCount k n m.1 ω
  refine ⟨fun m x j hpos ↦ ?_, fun m ↦ ?_⟩
  · let i : ℕ := x (Fin.last m.1)
    let V₁ : Finset (Fin m.1 → Fin k) := Finset.univ.filter fun v ↦
      ∀ r : Fin (m.1 + 1), nonemptyBusCount k n r.1 (prefixExtend hk m v) = x r
    let V₂ : Finset (Fin m.1 → Fin k) := Finset.univ.filter fun v ↦
      nonemptyBusCount k n m.1 (prefixExtend hk m v) = i
    have hpre_A :
        φ ⁻¹' {z | ∀ r : Fin (m.1 + 1), z (Fin.castLE (Nat.succ_le_succ m.2.le) r) = x r} =
          {ω : BusConfig k n | prefixSlice m ω ∈ V₁} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, V₁, Finset.mem_filter,
        Finset.mem_univ, true_and, φ]
      refine forall_congr' fun r ↦ ?_
      rw [nonemptyBusCount_congr_prefix (Nat.le_of_lt_succ r.2) fun u hu ↦
        prefixExtend_congr hk m u hu]; rfl
    have hV₁_ne : V₁.Nonempty := nonempty_of_map_prefixSlice_ne_zero m hpre_A hpos
    have hV₂_ne : V₂.Nonempty := by
      obtain ⟨v, hv⟩ := hV₁_ne
      exact ⟨v, Finset.mem_filter.mpr
        ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2 (Fin.last m.1)⟩⟩
    rw [nonemptyBusCount_cond_eq hk m _ V₁ i j hpre_A
        (fun v hv ↦ (Finset.mem_filter.mp hv).2 (Fin.last m.1)) hV₁_ne,
      nonemptyBusCount_cond_eq hk m _ V₂ i j (preimage_eval_eq_prefixSlice hk m i)
        (fun v hv ↦ (Finset.mem_filter.mp hv).2) hV₂_ne]
  · rw [ae_iff, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      show φ ⁻¹' {z : Fin (n + 1) → ℕ |
          ¬ (z m.succ = z m.castSucc ∨ z m.succ = z m.castSucc + 1)} = ∅ by
        ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_not, φ]
        rcases nonemptyBusCount_le_step m.2 ω with ⟨hle1, hle2⟩
        change nonemptyBusCount k n (m.1 + 1) ω = nonemptyBusCount k n m.1 ω ∨
          nonemptyBusCount k n (m.1 + 1) ω = nonemptyBusCount k n m.1 ω + 1; omega,
      measure_empty]

/-- For `1 ≤ k`, at any step `m : Fin n` and any reachable state `i : ℕ`, the one-step birth
probability of `nonemptyBusCount k n` is `1 - (i : ℝ) / k`. -/
theorem nonemptyBusCount_birth_prob {k n : ℕ} (hk : 1 ≤ k) (m : Fin n) {i : ℕ}
    (hi : ((busProb k n).map fun ω (t : Fin (n + 1)) ↦ nonemptyBusCount k n t.1 ω)
      {z | z m.castSucc = i} ≠ 0) :
    (((busProb k n).map fun ω (t : Fin (n + 1)) ↦
        nonemptyBusCount k n t.1 ω)[|{z | z m.castSucc = i}]).real
      {z | z m.succ = i + 1} = 1 - (i : ℝ) / k := by
  classical
  let V : Finset (Fin m.1 → Fin k) := Finset.univ.filter fun v ↦
    nonemptyBusCount k n m.1 (prefixExtend hk m v) = i
  have hpre := preimage_eval_eq_prefixSlice hk m i
  have hVne : V.Nonempty := nonempty_of_map_prefixSlice_ne_zero m hpre hi
  have hi_le : i ≤ k := by
    rw [← (Finset.mem_filter.mp hVne.choose_spec).2]; exact nonemptyBusCount_le_buses k n m.1 _
  rw [Measure.real, nonemptyBusCount_cond_eq hk m _ V i (i + 1) hpre
      (fun v hv ↦ (Finset.mem_filter.mp hv).2) hVne,
    ite_eq_left rfl, ENNReal.toReal_div, ENNReal.toReal_sub_of_le (Nat.cast_le.mpr hi_le)
      (ENNReal.natCast_ne_top k), ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    sub_div, div_self (by positivity : (k : ℝ) ≠ 0)]

/-- **Lemma 3.2**: For every `1 ≤ k` and `n : ℕ`, the
nonempty bus count process $N^{(k+1)}_\bullet$ stochastically dominates $N^{(k)}_\bullet$ on
`Fin (n + 1)`. -/
theorem nonempty_bus_dominance_1 {k n : ℕ} (hk : 1 ≤ k) :
    StochDomProc (n := n) (busProb (k + 1) n) (fun m ω ↦ nonemptyBusCount (k + 1) n m.1 ω)
      (busProb k n) (fun m ω ↦ nonemptyBusCount k n m.1 ω) := by
  let φX : BusConfig (k + 1) n → Fin (n + 1) → ℕ := fun ω m ↦ nonemptyBusCount (k + 1) n m.1 ω
  let φY : BusConfig k n → Fin (n + 1) → ℕ := fun ω m ↦ nonemptyBusCount k n m.1 ω
  let PX : Measure (Fin (n + 1) → ℕ) := (busProb (k + 1) n).map φX
  let PY : Measure (Fin (n + 1) → ℕ) := (busProb k n).map φY
  have hk1 : 1 ≤ k + 1 := by omega
  let _ : IsProbabilityMeasure (busProb (k + 1) n) := isProbabilityMeasure_busProb hk1
  let _ : IsProbabilityMeasure (busProb k n) := isProbabilityMeasure_busProb hk
  let _ : IsProbabilityMeasure PX := ⟨by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure PY := ⟨by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have h0 : StochDomNat PX (fun z : Fin (n + 1) → ℕ ↦ z 0) PY (fun z : Fin (n + 1) → ℕ ↦ z 0) := by
    intro i; rw [Measure.real, Measure.real,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    cases i with
    | zero =>
      rw [show φX ⁻¹' {z | 0 ≤ z 0} = Set.univ by ext; simp [φX],
        show φY ⁻¹' {z | 0 ≤ z 0} = Set.univ by ext; simp [φY], measure_univ, measure_univ]
    | succ i =>
      rw [show φX ⁻¹' {z | i + 1 ≤ z 0} = ∅ by ext; simp [φX],
        show φY ⁻¹' {z | i + 1 ≤ z 0} = ∅ by ext; simp [φY], measure_empty, measure_empty]
  have hdom : StochDomProc PX (fun m z ↦ z m) PY (fun m z ↦ z m) := by
    refine birth_process_dominance (isPureBirthChain_nonemptyBusCount hk1)
      (isPureBirthChain_nonemptyBusCount hk) h0 fun m i hXi hYi ↦ ?_
    rw [nonemptyBusCount_birth_prob hk1 m hXi, nonemptyBusCount_birth_prob hk m hYi]
    have hdiv : (i : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (i : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg i) (by positivity)
        (by exact_mod_cast Nat.le_succ k)
    linarith
  exact hdom.congr_law (by simp [PX, φX]) (by simp [PY, φY])

/-- Marginal consequence of Lemma 3.2: for every `1 ≤ k` and `m ≤ n`,
`nonemptyBusCount (k + 1) n m` stochastically dominates `nonemptyBusCount k n m`. -/
theorem nonemptyBusCount_stochDomNat {k n m : ℕ} (hk : 1 ≤ k) (hmn : m ≤ n) :
    StochDomNat (busProb (k + 1) n) (nonemptyBusCount (k + 1) n m)
      (busProb k n) (nonemptyBusCount k n m) := by
  let _ : IsProbabilityMeasure (busProb (k + 1) n) := isProbabilityMeasure_busProb (by omega)
  exact (nonempty_bus_dominance_1 hk).stochDomNat
    (fun t ↦ measurable_nonemptyBusCount (k + 1) n t.1)
    (fun t ↦ measurable_nonemptyBusCount k n t.1) ⟨m, Nat.lt_succ_of_le hmn⟩

/-! ### Conditioning a Markov chain on a terminal event (Lemma 3.3) -/

/-- **Lemma 3.3**: Conditioning a discrete-time inhomogeneous
Markov chain `P` on `Fin (n + 1) → S` on a terminal event `{ω | ω (Fin.last n) ∈ U}` of positive
`P`-mass preserves the inhomogeneous Markov property `IsInhomMarkovChain`. -/
theorem isInhomMarkovChain_cond_terminal {n : ℕ} {S : Type*}
    [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Measure (Fin (n + 1) → S)} [IsProbabilityMeasure P]
    (hP : IsInhomMarkovChain P) {U : Set S} (hU : P {ω | ω (Fin.last n) ∈ U} ≠ 0) :
    IsInhomMarkovChain (P[|{ω | ω (Fin.last n) ∈ U}]) := by
  classical
  let A : Set (Fin (n + 1) → S) := {ω | ω (Fin.last n) ∈ U}
  let _ : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hU
  obtain ⟨μ₀, K, _, hP_cyl⟩ := (isInhomMarkovChain_iff_cylinder P).mp hP
  refine isInhomMarkovChain_of_edgeProd (fun s ↦ (P A)⁻¹ * μ₀ s)
    (fun s ↦ if s ∈ U then 1 else 0) K fun ω ↦ ?_
  rw [cond_apply MeasurableSet.of_discrete]
  by_cases hωU : ω (Fin.last n) ∈ U
  · have hinter : A ∩ {ω} = {ω} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hωU)
    rw [hinter, hP_cyl ω]
    simp only [hωU, ↓reduceIte, mul_one, mul_assoc]; rfl
  · have hinter : A ∩ {ω} = ∅ := by ext z; simp [A, hωU]
    rw [hinter, measure_empty, mul_zero]; simp only [hωU, ↓reduceIte, mul_zero]

/-! ### Time reversal of finite-horizon Markov chains (Section 3.4) -/

/-- The time-reversed trajectory $\overleftarrow{\omega}_m = \omega_{n - m}$ indexed by
`m : Fin (n + 1)`. -/
def revTrajectory {n : ℕ} {S : Type*} (ω : Fin (n + 1) → S) : Fin (n + 1) → S := fun m ↦ ω m.rev

theorem revTrajectory_def {n : ℕ} {S : Type*} (ω : Fin (n + 1) → S) :
    revTrajectory ω = fun m ↦ ω m.rev := rfl

@[simp, grind =]
theorem revTrajectory_apply {n : ℕ} {S : Type*} (ω : Fin (n + 1) → S) (m : Fin (n + 1)) :
    revTrajectory ω m = ω m.rev := rfl

@[simp]
theorem revTrajectory_revTrajectory {n : ℕ} {S : Type*} (ω : Fin (n + 1) → S) :
    revTrajectory (revTrajectory ω) = ω := by ext m; simp

theorem revTrajectory_injective {n : ℕ} {S : Type*} :
    Function.Injective (revTrajectory (n := n) (S := S)) :=
  fun _ _ h ↦ by simpa using congrArg revTrajectory h

@[fun_prop]
theorem measurable_revTrajectory {n : ℕ} {S : Type*} [MeasurableSpace S] :
    Measurable (revTrajectory (n := n) (S := S)) :=
  measurable_pi_iff.mpr fun m ↦ measurable_pi_apply m.rev

/-- **Section 3.4**: The time reversal `P.map revTrajectory` of a discrete-time inhomogeneous
Markov chain `P` on `Fin (n + 1) → S` is again a discrete-time inhomogeneous Markov chain. -/
theorem isInhomMarkovChain_map_revTrajectory {n : ℕ} {S : Type*}
    [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Measure (Fin (n + 1) → S)} [IsProbabilityMeasure P] (hP : IsInhomMarkovChain P) :
    IsInhomMarkovChain (P.map revTrajectory) := by
  classical
  obtain ⟨μ₀, K, _, hP_cyl⟩ := (isInhomMarkovChain_iff_cylinder P).mp hP
  refine isInhomMarkovChain_of_edgeProd (fun _ ↦ 1) μ₀ (fun t a b ↦ K t.rev b a) fun η ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    show revTrajectory ⁻¹' {η} = {revTrajectory η} by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h, revTrajectory_revTrajectory],
        fun h ↦ by rw [h, revTrajectory_revTrajectory]⟩,
    hP_cyl (revTrajectory η), one_mul, mul_comm]
  congr 1; rw [← Equiv.prod_comp (Fin.revPerm (n := n))]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have h1 : (t.rev).castSucc.rev = t.succ := by rw [Fin.rev_castSucc, Fin.rev_rev]
  have h2 : (t.rev).succ.rev = t.castSucc := by rw [Fin.rev_succ, Fin.rev_rev]
  simp only [Fin.revPerm_apply, revTrajectory_apply, h1, h2]

private theorem revTrajectory_step_ae {n : ℕ} {P : Measure (Fin (n + 1) → ℕ)} (m : Fin n)
    (R : ℕ → ℕ → Prop) (hR : ∀ᵐ ω ∂P, R (ω m.rev.succ) (ω m.rev.castSucc)) :
    ∀ᵐ η ∂P.map revTrajectory, R (η m.castSucc) (η m.succ) := by
  rw [ae_iff, Measure.map_apply measurable_revTrajectory MeasurableSet.of_discrete,
    show revTrajectory ⁻¹' {η : Fin (n + 1) → ℕ | ¬ R (η m.castSucc) (η m.succ)} =
      {ω : Fin (n + 1) → ℕ | ¬ R (ω m.rev.succ) (ω m.rev.castSucc)} by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, revTrajectory_apply,
        Fin.rev_castSucc, Fin.rev_succ]]
  exact ae_iff.mp hR

/-- Time reversal sends pure birth chains to pure death chains (`Section 3.4`). -/
theorem isPureDeathChain_map_revTrajectory {n : ℕ}
    {P : Measure (Fin (n + 1) → ℕ)} [IsProbabilityMeasure P] (hP : IsPureBirthChain P) :
    IsPureDeathChain (P.map revTrajectory) :=
  ⟨isInhomMarkovChain_map_revTrajectory hP.1, fun m ↦
    (revTrajectory_step_ae m (fun a b ↦ a = b ∨ a = b + 1) (hP.2 m.rev)).mono
      fun _ h ↦ h.imp Eq.symm Eq.symm⟩

/-- Time reversal sends pure death chains to pure birth chains (`Section 3.4`). -/
theorem isPureBirthChain_map_revTrajectory {n : ℕ}
    {P : Measure (Fin (n + 1) → ℕ)} [IsProbabilityMeasure P] (hP : IsPureDeathChain P) :
    IsPureBirthChain (P.map revTrajectory) :=
  ⟨isInhomMarkovChain_map_revTrajectory hP.1, fun m ↦
    (revTrajectory_step_ae m (fun a b ↦ a = b ∨ a + 1 = b) (hP.2 m.rev)).mono
      fun _ h ↦ h.imp Eq.symm Eq.symm⟩

/-- **Section 3.4**: One-step transition probabilities of the time-reversed process
`P.map revTrajectory` expressed directly as forward conditional probabilities under `P`:
$P^{\mathrm{rev}, m}_{i, j} = \mathbb{P}(X_{n - m - 1} = j \mid X_{n - m} = i)$. -/
theorem revTrajectory_step_cond_eq {n : ℕ} {S : Type*}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : Measure (Fin (n + 1) → S)) (m : Fin n) (i j : S) :
    ((P.map revTrajectory)[|{η | η m.castSucc = i}]) {η | η m.succ = j} =
      (P[|{ω | ω m.rev.succ = i}]) {ω | ω m.rev.castSucc = j} := by
  have hmc : MeasurableSet {η : Fin (n + 1) → S | η m.castSucc = i} :=
    (measurableSet_singleton i).preimage (measurable_pi_apply m.castSucc)
  have hms : MeasurableSet {η : Fin (n + 1) → S | η m.succ = j} :=
    (measurableSet_singleton j).preimage (measurable_pi_apply m.succ)
  have hmr : MeasurableSet {ω : Fin (n + 1) → S | ω m.rev.succ = i} :=
    (measurableSet_singleton i).preimage (measurable_pi_apply m.rev.succ)
  rw [cond_apply hmc, cond_apply hmr,
    Measure.map_apply measurable_revTrajectory hmc,
    Measure.map_apply measurable_revTrajectory (hmc.inter hms),
    show revTrajectory ⁻¹' {η : Fin (n + 1) → S | η m.castSucc = i} =
      {ω : Fin (n + 1) → S | ω m.rev.succ = i} by ext ω; simp [Fin.rev_castSucc],
    show revTrajectory ⁻¹' ({η : Fin (n + 1) → S | η m.castSucc = i} ∩ {η | η m.succ = j}) =
      {ω : Fin (n + 1) → S | ω m.rev.succ = i} ∩ {ω | ω m.rev.castSucc = j} by
      ext ω; simp [Fin.rev_castSucc, Fin.rev_succ]]

/-- **Section 3.4**: Conditioning on the terminal state $\{X_n = x\}$ commutes with time reversal:
starting the time-reversed process at $x$ agrees with first conditioning `P` on $\{X_n = x\}$ and
then reversing time. -/
theorem cond_terminal_map_revTrajectory_comm {n : ℕ} {S : Type*}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : Measure (Fin (n + 1) → S)) (x : S) :
    (P.map revTrajectory)[|{η | η 0 = x}] =
      (P[|{ω | ω (Fin.last n) = x}]).map revTrajectory := by
  have hm₀ : MeasurableSet {η : Fin (n + 1) → S | η 0 = x} :=
    (measurableSet_singleton x).preimage (measurable_pi_apply 0)
  have hm_last : MeasurableSet {ω : Fin (n + 1) → S | ω (Fin.last n) = x} :=
    (measurableSet_singleton x).preimage (measurable_pi_apply (Fin.last n))
  ext A hA
  rw [Measure.map_apply measurable_revTrajectory hA, cond_apply hm₀, cond_apply hm_last,
    Measure.map_apply measurable_revTrajectory hm₀,
    Measure.map_apply measurable_revTrajectory (hm₀.inter hA), Set.preimage_inter,
    show revTrajectory ⁻¹' {η : Fin (n + 1) → S | η 0 = x} =
      {ω : Fin (n + 1) → S | ω (Fin.last n) = x} by ext ω; simp]

end Papers.arxiv_2501_05758
