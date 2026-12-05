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

public import PaperLib.Combinatorics.Enumerative.Touchard
public import PaperLib.Probability.RandomWalk.TreeRegeneration.Conjecture
public import Papers.arxiv_2501_05758.TimeReversal
public import Papers.arxiv_2501_05758.TrajectoryLaw

/-!
# Stochastic Dominance for Lonely Passengers (Main Theorem)

Formalization of Section 4 (`Proof of Theorem 1.1`) and the Appendix connections (Sections A.1
and A.2) of Imre Péter Tóth's paper `arXiv:2501.05758v1`:

- Time-reversed pure-death law of the conditioned nonempty-bus process $\tilde{N}^{(l,n)}_\bullet$
  and independence of its reverse jump probabilities from $l$ and $n$ (`tildeNPathLaw`,
  `isPureDeathChain_rev_tildeNPathLaw`, `rev_tildeNPathLaw_step_prob`).
- Lemma 4.2 (`nonempty_bus_dominance_2`): $\tilde{N}^{(l,n)}_\bullet \succeq
  \tilde{N}^{(l-1,n)}_\bullet$ for $1 < l \le n$.
- Lemma 4.3 (`first_passenger_lonely`): monotonicity in $l$ of the probability that passenger $1$
  travels alone under $\mathbb{P}^{\mathrm{NE}}_{l,n}$.
- Lemma 4.4 (`nonempty_bus_dominance_3`): monotone-difference coupling of
  $\tilde{N}^{(l,n)}_\bullet$ and $\tilde{N}^{(l-1,n)}_\bullet$ growing from $0$ to $1$.
- Proposition 4.5 (`L_l_n_dominance`, `tildeL_stochDomNat`):
  $\tilde{L}^{(l,n)}_\bullet \succeq \tilde{L}^{(l-1,n)}_\bullet$ for $1 < l \le n$.
- Theorem 1.1 (`lonelyCount_stochDomNat`, `lonelyCount_stochDomRV`,
  `somePassengerLonelyProb_strictMono`, `L_k_n_dominance`): for every $n > 1$ and $k \ge 1$,
  $L^{(k+1)}_n \succ L^{(k)}_n$ and $p_{n,k+1} > p_{n,k}$, together with the $n = 1$ boundary
  remark (`lonelyCount_one_eq_one`, `L_k_one_nonStrict`).
- Appendix A.1 & A.2 (`treeRegenerationDominanceConjecture_implies_eventConjecture`,
  `stirlingSecond_ratio_le_probabilistic`, `stirlingSecond_ratio_le_combinatorial`).

## Main declarations

- `Papers.arxiv_2501_05758.tildeNPathLaw`,
  `Papers.arxiv_2501_05758.isPureDeathChain_rev_tildeNPathLaw`,
  `Papers.arxiv_2501_05758.rev_tildeNPathLaw_step_prob`
- `Papers.arxiv_2501_05758.nonempty_bus_dominance_2` (Lemma 4.2)
- `Papers.arxiv_2501_05758.first_passenger_lonely` (Lemma 4.3)
- `Papers.arxiv_2501_05758.nonempty_bus_dominance_3` (Lemma 4.4)
- `Papers.arxiv_2501_05758.L_l_n_dominance`,
  `Papers.arxiv_2501_05758.tildeL_stochDomNat` (Proposition 4.5)
- `Papers.arxiv_2501_05758.lonelyCount_stochDomNat`,
  `Papers.arxiv_2501_05758.lonelyCount_stochDomRV`,
  `Papers.arxiv_2501_05758.somePassengerLonelyProb_strictMono`,
  `Papers.arxiv_2501_05758.L_k_n_dominance` (Theorem 1.1)
- `Papers.arxiv_2501_05758.stirlingSecond_ratio_le_probabilistic`,
  `Papers.arxiv_2501_05758.stirlingSecond_ratio_le_combinatorial` (Appendix A.2)

## Source correspondence

- `§4` (`\label{lem:nonempty_bus_dominance_2}`, Lemma 4.2): `tildeNPathLaw`,
  `isPureDeathChain_rev_tildeNPathLaw`, `nonempty_bus_dominance_2`.
- `§4` (`\label{lem:first_passenger_lonely}`, Lemma 4.3): `first_passenger_lonely`.
- `§4` (`\label{lem:nonempty_bus_dominance_3}`, Lemma 4.4): `rev_tildeNPathLaw_step_prob`,
  `nonempty_bus_dominance_3`.
- `§4` (`\label{prop:L_l_n_dominance}`, Proposition 4.5): `L_l_n_dominance`, `tildeL_stochDomNat`.
- `§1.1` & `§4` (`\label{thm:L_k_n_dominance}`, Theorem 1.1 & `n = 1` remark):
  `lonelyCount_stochDomNat`, `lonelyCount_stochDomRV`, `somePassengerLonelyProb_strictMono`,
  `L_k_n_dominance`, `lonelyCount_one_eq_one`, `L_k_one_nonStrict`.
- `Appendix A.1`:
  `treeRegenerationDominanceConjecture_implies_eventConjecture`.
- `Appendix A.2`:
  `stirlingSecond_ratio_le_probabilistic`, `stirlingSecond_ratio_le_combinatorial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_05758

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset

/-! ### Reverse Markov dynamics of `tildeNPath` and reverse jump probabilities -/

/-- The law of the conditioned nonempty-bus trajectory $\tilde{N}^{(l,n)}_\bullet$ on
`Fin (n + 1) → ℕ` under `noEmptyProb l n`. -/
noncomputable def tildeNPathLaw (l n : ℕ) : Measure (Fin (n + 1) → ℕ) :=
  (noEmptyProb l n).map (tildeNPath l n)

theorem tildeNPathLaw_def (l n : ℕ) :
    tildeNPathLaw l n = (noEmptyProb l n).map (tildeNPath l n) := rfl

instance instIsFiniteMeasureTildeNPathLaw (l n : ℕ) : IsFiniteMeasure (tildeNPathLaw l n) := by
  rw [tildeNPathLaw_def]; infer_instance

/-- For `1 ≤ l ≤ n`, `tildeNPathLaw l n` is a probability measure. -/
theorem isProbabilityMeasure_tildeNPathLaw {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    IsProbabilityMeasure (tildeNPathLaw l n) := by
  let _ : IsProbabilityMeasure (noEmptyProb l n) := isProbabilityMeasure_noEmptyProb hl hln
  exact ⟨by
    rw [tildeNPathLaw_def, Measure.map_apply (measurable_tildeNPath l n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- `tildeNPathLaw l n` coincides with conditioning the unconditional `l`-bus trajectory law of
`nonemptyBusCount` on `{z | z (Fin.last n) = l}`. -/
theorem tildeNPathLaw_eq_cond {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    tildeNPathLaw l n =
      ((busProb l n).map fun ω (m : Fin (n + 1)) ↦ nonemptyBusCount l n m.1 ω)[|
        {z : Fin (n + 1) → ℕ | z (Fin.last n) = l}] := by
  let φ : BusConfig l n → Fin (n + 1) → ℕ := fun ω m ↦ nonemptyBusCount l n m.1 ω
  have hpre : φ ⁻¹' {z | z (Fin.last n) = l} = {ω | nonemptyBusCount l n n ω = l} := by
    ext ω; simp [φ]
  have hinv : ∀ (π : Equiv.Perm (Fin l)) (ω : BusConfig l n), φ (π ∘ ω) = φ ω := fun π ω ↦ by
    ext m; simp [φ, nonemptyBusCount_comp_perm]
  have hcond := busProb_cond_map_nonemptyBusCount_eq_noEmptyProb hl hln le_rfl φ hinv
  have hφ_eq : (fun ω : BusConfig l n ↦ φ (Fin.castLE le_rfl ∘ ω)) = tildeNPath l n := by
    ext ω m; simp [φ, tildeNPath_apply]
  rw [hφ_eq] at hcond
  rw [tildeNPathLaw_def, ← hcond]
  ext A hA
  rw [Measure.map_apply Measurable.of_discrete hA, cond_apply MeasurableSet.of_discrete,
    cond_apply MeasurableSet.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete.inter hA),
    Set.preimage_inter, hpre]

/-- For `1 ≤ l ≤ n`, `tildeNPathLaw l n` is a pure birth Markov chain (`IsPureBirthChain`). -/
theorem isPureBirthChain_tildeNPathLaw {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    IsPureBirthChain (tildeNPathLaw l n) := by
  let P : Measure (Fin (n + 1) → ℕ) :=
    (busProb l n).map fun ω (m : Fin (n + 1)) ↦ nonemptyBusCount l n m.1 ω
  have hpb : IsPureBirthChain P := isPureBirthChain_nonemptyBusCount (n := n) hl
  have hpos : P {z : Fin (n + 1) → ℕ | z (Fin.last n) = l} ≠ 0 := by
    dsimp only [P]
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      show (fun ω (m : Fin (n + 1)) ↦ nonemptyBusCount l n m.1 ω) ⁻¹' {z | z (Fin.last n) = l} =
          noEmptyEvent l n by ext ω; simp [noEmptyEvent_def]]
    exact busProb_noEmptyEvent_ne_zero hl hln
  have hcond_eq : tildeNPathLaw l n = P[|{z : Fin (n + 1) → ℕ | z (Fin.last n) = l}] :=
    tildeNPathLaw_eq_cond hl hln
  rw [hcond_eq]
  let _ : IsProbabilityMeasure (busProb l n) := isProbabilityMeasure_busProb hl
  let _ : IsProbabilityMeasure P := ⟨by
    dsimp only [P]
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine ⟨isInhomMarkovChain_cond_terminal (U := {l}) hpb.1 hpos, fun m ↦ ?_⟩
  rw [ae_iff, cond_apply MeasurableSet.of_discrete]
  have hzero : P {z : Fin (n + 1) → ℕ | ¬ (z m.succ = z m.castSucc ∨ z m.succ = z m.castSucc + 1)} =
      0 :=
    ae_iff.mp (hpb.2 m)
  rw [measure_mono_null Set.inter_subset_right hzero, mul_zero]

/-- For `1 ≤ l ≤ n`, the time reversal `(tildeNPathLaw l n).map revTrajectory` is a pure death
Markov chain (`IsPureDeathChain`). -/
theorem isPureDeathChain_rev_tildeNPathLaw {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    IsPureDeathChain ((tildeNPathLaw l n).map revTrajectory) := by
  let _ : IsProbabilityMeasure (tildeNPathLaw l n) := isProbabilityMeasure_tildeNPathLaw hl hln
  exact isPureDeathChain_map_revTrajectory (isPureBirthChain_tildeNPathLaw hl hln)

/-- Almost surely under `(tildeNPathLaw l n).map revTrajectory`, the initial state at `0` is `l`. -/
theorem ae_rev_tildeNPathLaw_zero {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) :
    ∀ᵐ η ∂((tildeNPathLaw l n).map revTrajectory), η 0 = l := by
  let _ : IsProbabilityMeasure (noEmptyProb l n) := isProbabilityMeasure_noEmptyProb hl hln
  rw [ae_iff, Measure.map_apply measurable_revTrajectory MeasurableSet.of_discrete,
    tildeNPathLaw_def, Measure.map_apply (measurable_tildeNPath l n) MeasurableSet.of_discrete,
    noEmptyProb_def, ← uniformOn_inter_self (Set.toFinite _),
    show noEmptyEvent l n ∩
        tildeNPath l n ⁻¹' (revTrajectory ⁻¹' {η : Fin (n + 1) → ℕ | ¬ η 0 = l}) = ∅ by
      ext ω; simp only [Set.mem_inter_iff, mem_noEmptyEvent, Set.mem_preimage, Set.mem_ofPred_eq,
        revTrajectory_apply, Fin.rev_zero, tildeNPath_apply, tildeN_apply, Fin.val_last,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; exact h2 h1, measure_empty]

section ReverseJumpHelpers

private theorem stochDomNat_of_ae_eq_const {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → ℕ} {Y : Ω₂ → ℕ} {a b : ℕ} (hab : b ≤ a)
    (hX : ∀ᵐ ω ∂P₁, X ω = a) (hY : ∀ᵐ ω ∂P₂, Y ω = b) :
    StochDomNat P₁ X P₂ Y := by
  intro i
  by_cases hib : i ≤ b
  · have hge1 : 1 ≤ P₁ {ω | i ≤ X ω} := by
      have h := measure_mono_ae (s := Set.univ) (t := {ω | i ≤ X ω})
        (by filter_upwards [hX] with ω hω _ using by omega)
      rwa [measure_univ] at h
    have heq1 : P₁ {ω | i ≤ X ω} = 1 :=
      le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hge1
    rw [Measure.real, Measure.real, heq1, ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
  · have h2 : P₂ {ω | i ≤ Y ω} = 0 :=
      measure_mono_null (fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; omega) (ae_iff.mp hY)
    rw [Measure.real, h2, ENNReal.toReal_zero]
    exact ENNReal.toReal_nonneg

private def prefixConfig {l n t : ℕ} (ht : t ≤ n) (ω : BusConfig l n) : BusConfig l t :=
  fun u ↦ ω ⟨u.1, lt_of_lt_of_le u.2 ht⟩

private def suffixConfig {l n t : ℕ} (ht : t ≤ n) (ω : BusConfig l n) : Fin (n - t) → Fin l :=
  fun v ↦ ω ⟨t + v.1, by omega⟩

private def joinConfig {l n t : ℕ} (ht : t ≤ n)
    (ω₁ : BusConfig l t) (ω₂ : Fin (n - t) → Fin l) : BusConfig l n :=
  fun u ↦ if h : u.1 < t then ω₁ ⟨u.1, h⟩ else ω₂ ⟨u.1 - t, by omega⟩

private theorem joinConfig_left_inv {l n t : ℕ} (ht : t ≤ n) (ω : BusConfig l n) :
    joinConfig ht (prefixConfig ht ω) (suffixConfig ht ω) = ω := by
  ext u; dsimp only [joinConfig, prefixConfig, suffixConfig]
  split_ifs with h
  · rfl
  · have hidx : (⟨t + (u.1 - t), by omega⟩ : Fin n) = u := by
      ext
      dsimp only
      omega
    rw [hidx]

private theorem prefixConfig_joinConfig {l n t : ℕ} (ht : t ≤ n)
    (ω₁ : BusConfig l t) (ω₂ : Fin (n - t) → Fin l) :
    prefixConfig ht (joinConfig ht ω₁ ω₂) = ω₁ := by
  ext u; simp [prefixConfig, joinConfig, u.2]

private theorem suffixConfig_joinConfig {l n t : ℕ} (ht : t ≤ n)
    (ω₁ : BusConfig l t) (ω₂ : Fin (n - t) → Fin l) :
    suffixConfig ht (joinConfig ht ω₁ ω₂) = ω₂ := by
  ext v
  have h1 : ¬ t + v.1 < t := by omega
  have h2 : t + v.1 - t = v.1 := by omega
  simp [suffixConfig, joinConfig, h1, h2]

private theorem occupiedBuses_joinConfig_prefix {l n t r : ℕ} (ht : t ≤ n) (hrt : r ≤ t)
    (ω₁ : BusConfig l t) (ω₂ : Fin (n - t) → Fin l) :
    occupiedBuses l n r (joinConfig ht ω₁ ω₂) = occupiedBuses l t r ω₁ := by
  ext b; simp only [mem_occupiedBuses]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hur, rfl⟩
    have hut : u.1 < t := lt_of_lt_of_le hur hrt
    refine ⟨⟨u.1, hut⟩, hur, ?_⟩
    simp [joinConfig, hut]
  · rintro ⟨u, hur, rfl⟩
    refine ⟨⟨u.1, lt_of_lt_of_le u.2 ht⟩, hur, ?_⟩
    simp [joinConfig, u.2]

private theorem nonemptyBusCount_joinConfig_prefix {l n t r : ℕ} (ht : t ≤ n) (hrt : r ≤ t)
    (ω₁ : BusConfig l t) (ω₂ : Fin (n - t) → Fin l) :
    nonemptyBusCount l n r (joinConfig ht ω₁ ω₂) = nonemptyBusCount l t r ω₁ := by
  rw [nonemptyBusCount_def, nonemptyBusCount_def, occupiedBuses_joinConfig_prefix ht hrt]

private theorem mem_noEmptyEvent_joinConfig_iff {l n t : ℕ} (ht : t ≤ n)
    (ω₁ : BusConfig l t) (ω₂ : Fin (n - t) → Fin l) :
    joinConfig ht ω₁ ω₂ ∈ noEmptyEvent l n ↔
      occupiedBuses l t t ω₁ ∪ Finset.univ.image ω₂ = Finset.univ := by
  rw [mem_noEmptyEvent_iff_occupiedBuses_eq_univ,
    ← occupiedBuses_joinConfig_prefix ht le_rfl ω₁ ω₂]
  have hunion :
      occupiedBuses l n n (joinConfig ht ω₁ ω₂) =
        occupiedBuses l n t (joinConfig ht ω₁ ω₂) ∪ Finset.univ.image ω₂ := by
    ext b; simp only [mem_occupiedBuses, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, _, rfl⟩
      by_cases hut : u.1 < t
      · exact Or.inl ⟨u, hut, rfl⟩
      · refine Or.inr ⟨⟨u.1 - t, by omega⟩, ?_⟩
        simp [joinConfig, hut]
    · rintro (⟨u, _, rfl⟩ | ⟨v, rfl⟩)
      · exact ⟨u, u.2, rfl⟩
      · refine ⟨⟨t + v.1, by omega⟩, by omega, ?_⟩
        have h1 : ¬ t + v.1 < t := by omega
        have h2 : t + v.1 - t = v.1 := by omega
        simp [joinConfig, h1, h2]
  rw [hunion]

private theorem exists_perm_fin_image_eq {l : ℕ}
    {U V : Finset (Fin l)} (hcard : #U = #V) :
    ∃ π : Equiv.Perm (Fin l), U.image π = V := by
  classical
  have hcard' : Fintype.card U = Fintype.card V := by simpa only [Fintype.card_coe] using hcard
  have hc_compl : Fintype.card (Uᶜ : Finset (Fin l)) = Fintype.card (Vᶜ : Finset (Fin l)) := by
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]; omega
  let eU : U ≃ V := Fintype.equivOfCardEq hcard'
  let eUc : (Uᶜ : Finset (Fin l)) ≃ (Vᶜ : Finset (Fin l)) := Fintype.equivOfCardEq hc_compl
  let π : Equiv.Perm (Fin l) :=
    { toFun := fun x ↦ if hx : x ∈ U then (eU ⟨x, hx⟩).1 else (eUc ⟨x, by simp [hx]⟩).1
      invFun := fun y ↦ if hy : y ∈ V then (eU.symm ⟨y, hy⟩).1 else (eUc.symm ⟨y, by simp [hy]⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ U
        · have hy : (eU ⟨x, hx⟩).1 ∈ V := (eU ⟨x, hx⟩).2
          simp [hx, hy]
        · have hy : (eUc ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ V :=
            Finset.mem_compl.mp (eUc ⟨x, Finset.mem_compl.mpr hx⟩).2
          simp [hx, hy]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ V
        · have hx : (eU.symm ⟨y, hy⟩).1 ∈ U := (eU.symm ⟨y, hy⟩).2
          simp [hy, hx]
        · have hx : (eUc.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ U :=
            Finset.mem_compl.mp (eUc.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
          simp [hy, hx] }
  refine ⟨π, Finset.ext fun y ↦ ?_⟩
  simp only [Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    simp only [π, Equiv.coe_fn_mk, hx, ↓reduceDIte]
    exact (eU ⟨x, hx⟩).2
  · intro hy
    refine ⟨(eU.symm ⟨y, hy⟩).1, (eU.symm ⟨y, hy⟩).2, ?_⟩
    simp [π, (eU.symm ⟨y, hy⟩).2]

private theorem card_suffix_completion_eq {l n t : ℕ} {U V : Finset (Fin l)} (hcard : #U = #V) :
    #(Finset.univ.filter fun ω₂ : Fin (n - t) → Fin l ↦ U ∪ Finset.univ.image ω₂ = Finset.univ) =
      #(Finset.univ.filter fun ω₂ : Fin (n - t) → Fin l ↦
        V ∪ Finset.univ.image ω₂ = Finset.univ) := by
  obtain ⟨π, hπ⟩ := exists_perm_fin_image_eq hcard
  refine Finset.card_bij (fun ω₂ _ ↦ π ∘ ω₂) ?_ ?_ ?_
  · intro ω₂ hω₂
    rw [Finset.mem_filter] at hω₂ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hπ, ← Finset.image_image, ← Finset.image_union, hω₂.2]
    exact Finset.image_univ_of_surjective π.surjective
  · intro ω₂ ω₂' _ _ heq
    funext v; exact π.injective (congrFun heq v)
  · intro ω₂' hω₂'
    rw [Finset.mem_filter] at hω₂'
    refine ⟨π.symm ∘ ω₂', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by funext v; simp⟩
    have h1 := congrArg (Finset.image π.symm) hω₂'.2
    rw [Finset.image_union, Finset.image_image, Finset.image_univ_of_surjective π.symm.surjective]
      at h1
    have hU' : Finset.image (⇑π.symm) V = U := by
      rw [← hπ, Finset.image_image]; simp
    rw [hU'] at h1; exact h1

private theorem card_noEmpty_prefix_and {l n t i : ℕ} (ht : t ≤ n)
    (P : BusConfig l t → Prop) [DecidablePred P] :
    #(Finset.univ.filter fun ω : BusConfig l n ↦
        ω ∈ noEmptyEvent l n ∧ nonemptyBusCount l n t ω = i ∧ P (prefixConfig ht ω)) =
      #(Finset.univ.filter fun ω₁ : BusConfig l t ↦
          nonemptyBusCount l t t ω₁ = i ∧ P ω₁) *
        #(Finset.univ.filter fun ω₂ : Fin (n - t) → Fin l ↦
          (Finset.univ.filter fun b : Fin l ↦ b.1 < i) ∪ Finset.univ.image ω₂ = Finset.univ) := by
  classical
  let U₀ : Finset (Fin l) := Finset.univ.filter fun b : Fin l ↦ b.1 < i
  let S₁ : Finset (BusConfig l t) := Finset.univ.filter fun ω₁ ↦
    nonemptyBusCount l t t ω₁ = i ∧ P ω₁
  let S₂ : Finset (Fin (n - t) → Fin l) := Finset.univ.filter fun ω₂ ↦
    U₀ ∪ Finset.univ.image ω₂ = Finset.univ
  have hbi :
      (Finset.univ.filter fun ω : BusConfig l n ↦
        ω ∈ noEmptyEvent l n ∧ nonemptyBusCount l n t ω = i ∧ P (prefixConfig ht ω)) =
      S₁.biUnion fun ω₁ ↦
        (Finset.univ.filter fun ω₂ : Fin (n - t) → Fin l ↦
            occupiedBuses l t t ω₁ ∪ Finset.univ.image ω₂ = Finset.univ).image
          (fun ω₂ ↦ joinConfig ht ω₁ ω₂) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, S₁]
    refine ⟨?_, ?_⟩
    · rintro ⟨hne, hcnt, hP⟩
      refine ⟨prefixConfig ht ω, ⟨?_, hP⟩, suffixConfig ht ω, ?_, joinConfig_left_inv ht ω⟩
      · rwa [← nonemptyBusCount_joinConfig_prefix ht le_rfl (prefixConfig ht ω) (suffixConfig ht ω),
          joinConfig_left_inv]
      · rwa [← mem_noEmptyEvent_joinConfig_iff ht, joinConfig_left_inv]
    · rintro ⟨ω₁, ⟨hcnt, hP⟩, ω₂, hcomp, rfl⟩
      rw [prefixConfig_joinConfig, nonemptyBusCount_joinConfig_prefix ht le_rfl,
        mem_noEmptyEvent_joinConfig_iff]
      exact ⟨hcomp, hcnt, hP⟩
  rw [hbi, Finset.card_biUnion]
  · have hterm : ∀ ω₁ ∈ S₁,
        #((Finset.univ.filter fun ω₂ : Fin (n - t) → Fin l ↦
            occupiedBuses l t t ω₁ ∪ Finset.univ.image ω₂ = Finset.univ).image
          (fun ω₂ ↦ joinConfig ht ω₁ ω₂)) = #S₂ := by
      intro ω₁ hω₁
      rw [Finset.card_image_of_injective _ fun ω₂ ω₂' h ↦ by
        have h' := congrArg (suffixConfig ht) h
        simpa [suffixConfig_joinConfig] using h']
      have hcnt : #(occupiedBuses l t t ω₁) = i := (Finset.mem_filter.mp hω₁).2.1
      have hil : i ≤ l := hcnt ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin l)
      have hU₀_card : #U₀ = i := by
        let f : Fin i ↪ Fin l :=
          ⟨fun x ↦ ⟨x.1, lt_of_lt_of_le x.2 hil⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
        have hU₀_eq : U₀ = Finset.univ.map f := by
          ext b; simp only [U₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
          exact ⟨fun hb ↦ ⟨⟨b.1, hb⟩, Fin.ext rfl⟩, fun ⟨a, hab⟩ ↦ hab ▸ a.2⟩
        rw [hU₀_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact card_suffix_completion_eq (hcnt.trans hU₀_card.symm)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  · intro ω₁ _ ω₁' _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro _ ⟨ω₂, _, rfl⟩ ⟨ω₂', _, hjoin⟩
    have h' := congrArg (prefixConfig ht) hjoin
    rw [prefixConfig_joinConfig, prefixConfig_joinConfig] at h'
    exact hne h'.symm

private theorem card_last_step_drop_eq_first_lonely {l r : ℕ} (i : ℕ) :
    #(Finset.univ.filter fun ω₁ : BusConfig l (r + 1) ↦
        nonemptyBusCount l (r + 1) (r + 1) ω₁ = i ∧ nonemptyBusCount l (r + 1) r ω₁ = i - 1) =
      #(Finset.univ.filter fun ω₁ : BusConfig l (r + 1) ↦
        nonemptyBusCount l (r + 1) (r + 1) ω₁ = i ∧ ω₁ ∈ firstPassengerLonelyEvent l (r + 1)) := by
  let u₀ : Fin (r + 1) := ⟨0, Nat.succ_pos r⟩
  let uᵣ : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
  let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap u₀ uᵣ
  refine Finset.card_bij (fun ω₁ _ ↦ ω₁ ∘ σ) ?_ ?_ ?_
  · intro ω₁ hω₁
    obtain ⟨hcnt1, hcnt0⟩ := (Finset.mem_filter.mp hω₁).2
    have hstep := nonemptyBusCount_succ_of_lt (by omega : r < r + 1) ω₁
    rw [hcnt1, hcnt0] at hstep
    have hnotmem : ω₁ uᵣ ∉ occupiedBuses l (r + 1) r ω₁ := by
      by_contra hmem
      simp [hmem, uᵣ] at hstep
      have hpos : 1 ≤ nonemptyBusCount l (r + 1) (r + 1) ω₁ :=
        nonemptyBusCount_pos (Nat.succ_pos r) (Nat.succ_pos r) ω₁
      omega
    have hcnt_perm : nonemptyBusCount l (r + 1) (r + 1) (ω₁ ∘ σ) = i := by
      rw [nonemptyBusCount_def, ← hcnt1, nonemptyBusCount_def]
      congr 1; ext b; simp only [mem_occupiedBuses, Function.comp_apply]
      exact ⟨fun ⟨v, hv, hb⟩ ↦ ⟨σ v, (σ v).2, hb⟩,
        fun ⟨v, hv, hb⟩ ↦ ⟨σ.symm v, (σ.symm v).2, by simpa using hb⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnt_perm,
      mem_firstPassengerLonelyEvent_iff.mpr fun a b ha0 hb0 ↦ ?_⟩
    have ha : a = u₀ := Fin.ext ha0
    subst ha
    have hσ0 : σ u₀ = uᵣ := Equiv.swap_apply_left u₀ uᵣ
    have hσb_lt : (σ b).1 < r := by
      by_cases hbr : b = uᵣ
      · subst hbr
        simpa [σ, u₀, uᵣ] using hb0
      · have hb0' : b ≠ u₀ := fun h ↦ by subst h; simp [u₀] at hb0
        have hσb : σ b = b := Equiv.swap_apply_of_ne_of_ne hb0' hbr
        have hbr_lt : b.1 < r := by
          have hb_lt := b.2
          have hb_ne : b.1 ≠ r := fun h ↦ hbr (Fin.ext h)
          omega
        rw [hσb]; exact hbr_lt
    simp only [Function.comp_apply, hσ0]
    exact fun heq ↦ hnotmem (mem_occupiedBuses.mpr ⟨σ b, hσb_lt, heq.symm⟩)
  · intro ω₁ ω₁' _ _ heq
    funext u; simpa using congrFun heq (σ.symm u)
  · intro ω₁' hω₁'
    obtain ⟨hcnt1, hlon⟩ := (Finset.mem_filter.mp hω₁').2
    have hlon' := mem_firstPassengerLonelyEvent_iff.mp hlon
    have hcnt_perm : nonemptyBusCount l (r + 1) (r + 1) (ω₁' ∘ σ) = i := by
      rw [nonemptyBusCount_def, ← hcnt1, nonemptyBusCount_def]
      congr 1; ext b; simp only [mem_occupiedBuses, Function.comp_apply]
      exact ⟨fun ⟨v, hv, hb⟩ ↦ ⟨σ v, (σ v).2, hb⟩,
        fun ⟨v, hv, hb⟩ ↦ ⟨σ.symm v, (σ.symm v).2, by simpa using hb⟩⟩
    have hnotmem : (ω₁' ∘ σ) uᵣ ∉ occupiedBuses l (r + 1) r (ω₁' ∘ σ) := by
      simp only [Function.comp_apply, σ, Equiv.swap_apply_right, mem_occupiedBuses, not_exists,
        not_and]
      intro v hvr heq
      have hv0 : v ≠ u₀ := fun h ↦ by
        subst h; exact hlon' u₀ uᵣ rfl (by dsimp [uᵣ]; omega) heq.symm
      have hvr' : v ≠ uᵣ := fun h ↦ by subst h; exact lt_irrefl r hvr
      have hσv : Equiv.swap u₀ uᵣ v = v := Equiv.swap_apply_of_ne_of_ne hv0 hvr'
      rw [hσv] at heq
      have hv_pos : 0 < v.1 := by
        have hv_ne : v.1 ≠ 0 := fun h ↦ hv0 (Fin.ext h)
        omega
      exact hlon' u₀ v rfl hv_pos heq.symm
    have hstep := nonemptyBusCount_succ_of_lt (by omega : r < r + 1) (ω₁' ∘ σ)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotmem, hcnt_perm] at hstep
    refine ⟨ω₁' ∘ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnt_perm, by omega⟩, ?_⟩
    funext u; simp [σ]

end ReverseJumpHelpers

/-- **Section 4**: For any `1 ≤ l ≤ n`, any step `m : Fin n`, and
any reachable state `i : ℕ` of the time-reversed conditioned nonempty-bus process
`(tildeNPathLaw l n).map revTrajectory` at time `m.castSucc`, the one-step reverse death
probability $P^{\mathrm{rev}, m}_{i, i - 1}$ equals
`(noEmptyProb i (n - m.1)).real (firstPassengerLonelyEvent i (n - m.1))` — in particular, it is
independent of both `l` and `n`. -/
theorem rev_tildeNPathLaw_step_prob {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n) (m : Fin n) {i : ℕ}
    (hi : ((tildeNPathLaw l n).map revTrajectory) {η | η m.castSucc = i} ≠ 0) :
    (((tildeNPathLaw l n).map revTrajectory)[|{η | η m.castSucc = i}]).real
        {η | η m.succ = i - 1} =
      (noEmptyProb i (n - m.1)).real (firstPassengerLonelyEvent i (n - m.1)) := by
  classical
  let _ : IsProbabilityMeasure (noEmptyProb l n) := isProbabilityMeasure_noEmptyProb hl hln
  let r : ℕ := n - 1 - m.1
  have hr_succ : r + 1 = n - m.1 := by omega
  have hr_le : r + 1 ≤ n := by omega
  have hm_rev_cast : m.rev.castSucc.1 = r := by simp [r, Fin.val_rev]; omega
  have hm_rev_succ : m.rev.succ.1 = r + 1 := by simp [r, Fin.val_rev]; omega
  rw [Measure.real, revTrajectory_step_cond_eq, tildeNPathLaw_def,
    cond_apply MeasurableSet.of_discrete,
    Measure.map_apply (measurable_tildeNPath l n) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_tildeNPath l n)
      (MeasurableSet.of_discrete.inter MeasurableSet.of_discrete),
    Set.preimage_inter]
  have hpre1 : tildeNPath l n ⁻¹' {z : Fin (n + 1) → ℕ | z m.rev.succ = i} =
      {ω : BusConfig l n | nonemptyBusCount l n (r + 1) ω = i} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, tildeNPath_apply, tildeN_apply]
    rw [hm_rev_succ]
  have hpre2 : tildeNPath l n ⁻¹' {z : Fin (n + 1) → ℕ | z m.rev.castSucc = i - 1} =
      {ω : BusConfig l n | nonemptyBusCount l n r ω = i - 1} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, tildeNPath_apply, tildeN_apply]
    rw [hm_rev_cast]
  rw [hpre1, hpre2, ← cond_apply MeasurableSet.of_discrete, ← Measure.real]
  let C : Set (BusConfig l n) := {ω | nonemptyBusCount l n (r + 1) ω = i}
  let D : Set (BusConfig l n) := {ω | nonemptyBusCount l n r ω = i - 1}
  have hC_ne : noEmptyProb l n C ≠ 0 := by
    rwa [Measure.map_apply measurable_revTrajectory MeasurableSet.of_discrete,
      tildeNPathLaw_def, Measure.map_apply (measurable_tildeNPath l n) MeasurableSet.of_discrete,
      show tildeNPath l n ⁻¹' (revTrajectory ⁻¹' {η : Fin (n + 1) → ℕ | η m.castSucc = i}) = C by
        ext ω; simp only [C, Set.mem_preimage, Set.mem_ofPred_eq, revTrajectory_apply,
          Fin.rev_castSucc, tildeNPath_apply, tildeN_apply]; rw [hm_rev_succ]] at hi
  obtain ⟨ω₀, hω₀_ne, hω₀_C⟩ : ∃ ω₀ ∈ noEmptyEvent l n, nonemptyBusCount l n (r + 1) ω₀ = i := by
    by_contra hno; push Not at hno; apply hC_ne
    rw [noEmptyProb_def, ← uniformOn_inter_self (Set.toFinite _),
      show noEmptyEvent l n ∩ C = ∅ by
        ext ω; simp only [Set.mem_inter_iff, C, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]; exact hno ω, measure_empty]
  have hi1 : 1 ≤ i := hω₀_C ▸ nonemptyBusCount_pos (Nat.succ_pos r) (by omega : 1 ≤ n) ω₀
  have hir : i ≤ r + 1 := hω₀_C ▸ nonemptyBusCount_le_time l n (r + 1) ω₀
  have hil : i ≤ l := hω₀_C ▸ nonemptyBusCount_le_buses l n (r + 1) ω₀
  let M_C : ℕ :=
    #(Finset.univ.filter fun ω : BusConfig l n ↦ ω ∈ noEmptyEvent l n ∧ ω ∈ C)
  let M_CD : ℕ :=
    #(Finset.univ.filter fun ω : BusConfig l n ↦ ω ∈ noEmptyEvent l n ∧ ω ∈ C ∧ ω ∈ D)
  have hMC_pos : 0 < M_C := Finset.card_pos.mpr
    ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω₀_ne, hω₀_C⟩⟩
  have hcond_eq : ((noEmptyProb l n)[|C]).real D = (M_CD : ℝ) / (M_C : ℝ) := by
    have hC_real : (noEmptyProb l n).real C =
        (M_C : ℝ) / ((l.factorial * n.stirlingSecond l : ℕ) : ℝ) :=
      noEmptyProb_real_apply hl hln C
    have hCD_real : (noEmptyProb l n).real (C ∩ D) =
        (M_CD : ℝ) / ((l.factorial * n.stirlingSecond l : ℕ) : ℝ) := by
      rw [noEmptyProb_real_apply hl hln (C ∩ D)]; congr 3
    have hC_real_ne : (noEmptyProb l n).real C ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hC_ne, measure_ne_top _ _⟩
    have hdenom_ne : ((l.factorial * n.stirlingSecond l : ℕ) : ℝ) ≠ 0 := by
      intro h0; rw [hC_real, h0, div_zero] at hC_real_ne; exact hC_real_ne rfl
    rw [Measure.real, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← Measure.real, ← Measure.real, hC_real, hCD_real,
      inv_div, div_mul_div_comm,
      mul_comm ((l.factorial * n.stirlingSecond l : ℕ) : ℝ) (M_CD : ℝ),
      mul_div_mul_right _ _ hdenom_ne]
  let cSuff : ℕ := #(Finset.univ.filter fun ω₂ : Fin (n - (r + 1)) → Fin l ↦
    (Finset.univ.filter fun b : Fin l ↦ b.1 < i) ∪ Finset.univ.image ω₂ = Finset.univ)
  let P_C : ℕ :=
    #(Finset.univ.filter fun ω₁ : BusConfig l (r + 1) ↦ nonemptyBusCount l (r + 1) (r + 1) ω₁ = i)
  let P_CD : ℕ :=
    #(Finset.univ.filter fun ω₁ : BusConfig l (r + 1) ↦
        nonemptyBusCount l (r + 1) (r + 1) ω₁ = i ∧ nonemptyBusCount l (r + 1) r ω₁ = i - 1)
  have hMC_eq : M_C = P_C * cSuff := by
    have h := card_noEmpty_prefix_and (l := l) (n := n) (t := r + 1) (i := i) hr_le (fun _ ↦ True)
    simpa [M_C, C, P_C, cSuff] using h
  have hMCD_eq : M_CD = P_CD * cSuff := by
    have h := card_noEmpty_prefix_and (l := l) (n := n) (t := r + 1) (i := i) hr_le
      (fun ω₁ ↦ nonemptyBusCount l (r + 1) r ω₁ = i - 1)
    have hcongr : (Finset.univ.filter fun ω : BusConfig l n ↦
          ω ∈ noEmptyEvent l n ∧ ω ∈ C ∧ ω ∈ D) =
        Finset.univ.filter fun ω : BusConfig l n ↦
          ω ∈ noEmptyEvent l n ∧ nonemptyBusCount l n (r + 1) ω = i ∧
            nonemptyBusCount l (r + 1) r (prefixConfig hr_le ω) = i - 1 := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, C, D, Set.mem_ofPred_eq]
      rw [← nonemptyBusCount_joinConfig_prefix hr_le (Nat.le_succ r)
        (prefixConfig hr_le ω) (suffixConfig hr_le ω), joinConfig_left_inv]
    change #(Finset.univ.filter fun ω : BusConfig l n ↦
        ω ∈ noEmptyEvent l n ∧ ω ∈ C ∧ ω ∈ D) = P_CD * cSuff
    rw [hcongr]
    simpa [P_CD, cSuff] using h
  have hcSuff_ne : (cSuff : ℝ) ≠ 0 := by
    rw [hMC_eq] at hMC_pos
    exact Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_left hMC_pos).ne'
  rw [hcond_eq, hMCD_eq, hMC_eq, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hcSuff_ne]
  have hP_CD_eq : P_CD =
      #(Finset.univ.filter fun ω₁ : BusConfig l (r + 1) ↦
          nonemptyBusCount l (r + 1) (r + 1) ω₁ = i ∧
            ω₁ ∈ firstPassengerLonelyEvent l (r + 1)) :=
    card_last_step_drop_eq_first_lonely i
  rw [hP_CD_eq, ← hr_succ]
  have hcond_bus :
      ((busProb l (r + 1))[|{ω₁ : BusConfig l (r + 1) |
          nonemptyBusCount l (r + 1) (r + 1) ω₁ = i}]).real
        (firstPassengerLonelyEvent l (r + 1)) =
      (noEmptyProb i (r + 1)).real (firstPassengerLonelyEvent i (r + 1)) := by
    let g : BusConfig l (r + 1) → Bool :=
      fun ω₁ ↦ decide (ω₁ ∈ firstPassengerLonelyEvent l (r + 1))
    have hg_inv : ∀ (π : Equiv.Perm (Fin l)) (ω₁ : BusConfig l (r + 1)), g (π ∘ ω₁) = g ω₁ := by
      intro π ω₁
      simp only [g, decide_eq_decide, mem_firstPassengerLonelyEvent_iff, Function.comp_apply]
      exact forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        not_congr π.injective.eq_iff
    have hpre_g₁ : g ⁻¹' {true} = firstPassengerLonelyEvent l (r + 1) := by ext ω₁; simp [g]
    have hpre_g₂ : (fun ω₁ : BusConfig i (r + 1) ↦ g (Fin.castLE hil ∘ ω₁)) ⁻¹' {true} =
        firstPassengerLonelyEvent i (r + 1) := by
      ext ω₁
      simp only [Set.mem_preimage, Set.mem_singleton_iff, g, decide_eq_true_eq,
        mem_firstPassengerLonelyEvent_iff, Function.comp_apply]
      exact forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        not_congr (Fin.castLE_injective hil).eq_iff
    have hred := busProb_cond_real_nonemptyBusCount_eq_noEmptyProb hi1 hir hil g hg_inv true
    rwa [hpre_g₁, hpre_g₂] at hred
  rw [← hcond_bus, Measure.real, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← Measure.real, ← Measure.real,
    busProb_real_apply hl {ω₁ | nonemptyBusCount l (r + 1) (r + 1) ω₁ = i},
    busProb_real_apply hl ({ω₁ | nonemptyBusCount l (r + 1) (r + 1) ω₁ = i} ∩
      firstPassengerLonelyEvent l (r + 1))]
  have hfilt' :
      (Finset.univ.filter fun ω₁ : BusConfig l (r + 1) ↦
        ω₁ ∈ ({ω₁ | nonemptyBusCount l (r + 1) (r + 1) ω₁ = i} ∩
          firstPassengerLonelyEvent l (r + 1))) =
      Finset.univ.filter fun ω₁ : BusConfig l (r + 1) ↦
        nonemptyBusCount l (r + 1) (r + 1) ω₁ = i ∧
          ω₁ ∈ firstPassengerLonelyEvent l (r + 1) := by ext ω₁; simp
  have hPC_eq : P_C =
      #(Finset.univ.filter fun ω₁ : BusConfig l (r + 1) ↦
        ω₁ ∈ ({ω₁ | nonemptyBusCount l (r + 1) (r + 1) ω₁ = i} : Set (BusConfig l (r + 1)))) := by
    dsimp only [P_C]; congr 1
  have hln_ne : ((l : ℝ) ^ (r + 1)) ≠ 0 := by positivity
  rw [hfilt', hPC_eq, inv_div, div_mul_div_comm, mul_comm ((l : ℝ) ^ (r + 1)),
    mul_div_mul_right _ _ hln_ne]

/-! ### Stochastic dominance of conditioned nonempty buses (Lemma 4.2) -/

/-- **Lemma 4.2**: For every `1 < l` and `l ≤ n`, the
conditioned nonempty-bus process $\tilde{N}^{(l,n)}_\bullet$ under `noEmptyProb l n`
stochastically dominates $\tilde{N}^{(l-1,n)}_\bullet$ under `noEmptyProb (l - 1) n`. -/
theorem nonempty_bus_dominance_2 {l n : ℕ} (hl : 1 < l) (hln : l ≤ n) :
    StochDomProc (n := n) (noEmptyProb l n) (fun m ω ↦ tildeN l n m ω)
      (noEmptyProb (l - 1) n) (fun m ω ↦ tildeN (l - 1) n m ω) := by
  have hl1 : 1 ≤ l := by omega
  have hlm1 : 1 ≤ l - 1 := by omega
  have hlmn : l - 1 ≤ n := by omega
  let PX : Measure (Fin (n + 1) → ℕ) := (tildeNPathLaw l n).map revTrajectory
  let PY : Measure (Fin (n + 1) → ℕ) := (tildeNPathLaw (l - 1) n).map revTrajectory
  let _ : IsProbabilityMeasure (tildeNPathLaw l n) := isProbabilityMeasure_tildeNPathLaw hl1 hln
  let _ : IsProbabilityMeasure (tildeNPathLaw (l - 1) n) :=
    isProbabilityMeasure_tildeNPathLaw hlm1 hlmn
  let _ : IsProbabilityMeasure PX := ⟨by
    rw [Measure.map_apply measurable_revTrajectory MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure PY := ⟨by
    rw [Measure.map_apply measurable_revTrajectory MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have h0 : StochDomNat PX (fun η ↦ η 0) PY (fun η ↦ η 0) :=
    stochDomNat_of_ae_eq_const (by omega)
      (ae_rev_tildeNPathLaw_zero hl1 hln) (ae_rev_tildeNPathLaw_zero hlm1 hlmn)
  have hrev_dom : StochDomProc PX (fun m η ↦ η m) PY (fun m η ↦ η m) := by
    refine death_process_coalescing_dominance
      (isPureDeathChain_rev_tildeNPathLaw hl1 hln)
      (isPureDeathChain_rev_tildeNPathLaw hlm1 hlmn) h0 ?_
    intro m i hXi hYi
    rw [rev_tildeNPathLaw_step_prob hl1 hln m hXi, rev_tildeNPathLaw_step_prob hlm1 hlmn m hYi]
  have hrev_dom' : StochDomProc (tildeNPathLaw l n) (fun m ω ↦ ω m.rev)
      (tildeNPathLaw (l - 1) n) (fun m ω ↦ ω m.rev) :=
    hrev_dom.congr_law
      (by show Measure.map (fun η m ↦ η m) PX =
            Measure.map (fun ω m ↦ ω m.rev) (tildeNPathLaw l n)
          have hid : (fun η : Fin (n + 1) → ℕ ↦ fun m ↦ η m) = id := rfl
          rw [hid, Measure.map_id]; rfl)
      (by show Measure.map (fun η m ↦ η m) PY =
            Measure.map (fun ω m ↦ ω m.rev) (tildeNPathLaw (l - 1) n)
          have hid : (fun η : Fin (n + 1) → ℕ ↦ fun m ↦ η m) = id := rfl
          rw [hid, Measure.map_id]; rfl)
  have hfwd_dom : StochDomProc (tildeNPathLaw l n) (fun m z ↦ z m)
      (tildeNPathLaw (l - 1) n) (fun m z ↦ z m) :=
    (stochDomProc_comp_rev_iff (fun _ ↦ measurable_pi_apply _)
      (fun _ ↦ measurable_pi_apply _)).mp hrev_dom'
  exact hfwd_dom.congr_law
    (by have hid : (fun ω : Fin (n + 1) → ℕ ↦ fun m ↦ ω m) = id := rfl
        rw [hid, Measure.map_id, tildeNPathLaw_def]; rfl)
    (by have hid : (fun ω : Fin (n + 1) → ℕ ↦ fun m ↦ ω m) = id := rfl
        rw [hid, Measure.map_id, tildeNPathLaw_def]; rfl)

/-- Conditioned `k`-bus version of Lemma 4.2: for any
`1 < l ≤ n` and `l ≤ k`, conditioning `busProb k n` on `{nonemptyBusCount k n n = l}` gives a
nonempty-bus process stochastically dominating that conditioned on
`{nonemptyBusCount k n n = l - 1}`. -/
theorem busProb_cond_nonemptyBusCount_dominance {k l n : ℕ}
    (hl : 1 < l) (hln : l ≤ n) (hlk : l ≤ k) :
    StochDomProc (n := n)
      ((busProb k n)[|{ω | nonemptyBusCount k n n ω = l}])
      (fun m ω ↦ nonemptyBusCount k n m.1 ω)
      ((busProb k n)[|{ω | nonemptyBusCount k n n ω = l - 1}])
      (fun m ω ↦ nonemptyBusCount k n m.1 ω) := by
  let φ : BusConfig k n → Fin (n + 1) → ℕ := fun ω m ↦ nonemptyBusCount k n m.1 ω
  have hinv : ∀ (π : Equiv.Perm (Fin k)) (ω : BusConfig k n), φ (π ∘ ω) = φ ω := fun π ω ↦ by
    ext m; simp [φ, nonemptyBusCount_comp_perm]
  have h1 := busProb_cond_map_nonemptyBusCount_eq_noEmptyProb (by omega : 1 ≤ l) hln hlk φ hinv
  have h2 := busProb_cond_map_nonemptyBusCount_eq_noEmptyProb (by omega : 1 ≤ l - 1) (by omega)
    (by omega) φ hinv
  have hφ1 : (fun ω : BusConfig l n ↦ φ (Fin.castLE hlk ∘ ω)) = tildeNPath l n := by
    ext ω m; simp [φ, tildeNPath_apply, nonemptyBusCount_comp_castLE]
  have hφ2 : (fun ω : BusConfig (l - 1) n ↦ φ (Fin.castLE (by omega) ∘ ω)) =
      tildeNPath (l - 1) n := by
    ext ω m; simp [φ, tildeNPath_apply, nonemptyBusCount_comp_castLE]
  rw [hφ1] at h1; rw [hφ2] at h2
  exact (nonempty_bus_dominance_2 hl hln).congr_law h1.symm h2.symm

/-! ### Monotonicity of first-passenger loneliness (Lemma 4.3) -/

/-- **Lemma 4.3**: For any `1 < l` and `l ≤ n`, the
probability under $\mathbb{P}^{\mathrm{NE}}_{l,n}$ that the first passenger travels alone is at
least the corresponding probability under $\mathbb{P}^{\mathrm{NE}}_{l-1,n}$. -/
theorem first_passenger_lonely {l n : ℕ} (hl : 1 < l) (hln : l ≤ n) :
    (noEmptyProb (l - 1) n).real (firstPassengerLonelyEvent (l - 1) n) ≤
      (noEmptyProb l n).real (firstPassengerLonelyEvent l n) := by
  have hl1 : 1 ≤ l := by omega
  have hlm1 : 1 ≤ l - 1 := by omega
  have hlmn : l - 1 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  let _ : IsProbabilityMeasure (noEmptyProb l n) := isProbabilityMeasure_noEmptyProb hl1 hln
  let _ : IsProbabilityMeasure (noEmptyProb (l - 1) n) := isProbabilityMeasure_noEmptyProb hlm1 hlmn
  rw [noEmptyProb_real_firstPassengerLonely_eq_integral hl1 hln,
    noEmptyProb_real_firstPassengerLonely_eq_integral hlm1 hlmn]
  let S : Set (Fin (n + 1) → ℕ) :=
    {u | IsBusBirthTrajectory n u ∧ u ⟨1, Nat.succ_lt_succ hn1⟩ = 1}
  have hae1 : ∀ᵐ ω ∂(noEmptyProb l n), (fun m ↦ tildeN l n m ω) ∈ S :=
    Filter.Eventually.of_forall fun ω ↦
      ⟨isBusBirthTrajectory_tildeNPath l n ω, tildeNPath_one hn1 ω⟩
  have hae2 : ∀ᵐ ω ∂(noEmptyProb (l - 1) n), (fun m ↦ tildeN (l - 1) n m ω) ∈ S :=
    Filter.Eventually.of_forall fun ω ↦
      ⟨isBusBirthTrajectory_tildeNPath (l - 1) n ω, tildeNPath_one hn1 ω⟩
  exact (nonempty_bus_dominance_2 hl hln).integral_le_of_monotone_on
    (fun _ ↦ measurable_tildeN l n _) (fun _ ↦ measurable_tildeN (l - 1) n _)
    (monotoneOn_firstLonelyFactor hn1) hae1 hae2
    (Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        have hb : IsBusBirthTrajectory n (fun m ↦ tildeN l n m ω) :=
          isBusBirthTrajectory_tildeNPath l n ω
        rw [Real.norm_of_nonneg (firstLonelyFactor_nonneg hb)]
        exact firstLonelyFactor_le_one hb))
    (Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by
        have hb : IsBusBirthTrajectory n (fun m ↦ tildeN (l - 1) n m ω) :=
          isBusBirthTrajectory_tildeNPath (l - 1) n ω
        rw [Real.norm_of_nonneg (firstLonelyFactor_nonneg hb)]
        exact firstLonelyFactor_le_one hb))

/-! ### Monotone-difference coupling of conditioned nonempty buses (Lemma 4.4) -/

/-- **Lemma 4.4**: For any `1 < l` and `l ≤ n`, the
conditioned nonempty-bus processes $\tilde{N}^{(l,n)}_\bullet$ and $\tilde{N}^{(l-1,n)}_\bullet$
can be coupled on `Fin (n + 1) → ℕ` so that their difference grows monotonically from `0` to `1`. -/
theorem nonempty_bus_dominance_3 {l n : ℕ} (hl : 1 < l) (hln : l ≤ n) :
    ∃ π : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)),
      TauCeti.IsCoupling π (tildeNPathLaw l n) (tildeNPathLaw (l - 1) n) ∧
        ∀ᵐ z ∂π, (∀ m : Fin (n + 1), z.2 m ≤ z.1 m) ∧
          Monotone (fun m : Fin (n + 1) ↦ z.1 m - z.2 m) ∧
          z.1 0 - z.2 0 = 0 ∧ z.1 (Fin.last n) - z.2 (Fin.last n) = 1 := by
  have hl1 : 1 ≤ l := by omega
  have hlm1 : 1 ≤ l - 1 := by omega
  have hlmn : l - 1 ≤ n := by omega
  let PX : Measure (Fin (n + 1) → ℕ) := (tildeNPathLaw l n).map revTrajectory
  let PY : Measure (Fin (n + 1) → ℕ) := (tildeNPathLaw (l - 1) n).map revTrajectory
  let _ : IsProbabilityMeasure (tildeNPathLaw l n) := isProbabilityMeasure_tildeNPathLaw hl1 hln
  let _ : IsProbabilityMeasure (tildeNPathLaw (l - 1) n) :=
    isProbabilityMeasure_tildeNPathLaw hlm1 hlmn
  let _ : IsProbabilityMeasure PX := ⟨by
    rw [Measure.map_apply measurable_revTrajectory MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure PY := ⟨by
    rw [Measure.map_apply measurable_revTrajectory MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hr_eq : ∀ (m : Fin n) (i : ℕ),
      PX {η | η m.castSucc = i} ≠ 0 → PY {η | η m.castSucc = i} ≠ 0 →
        PX[|{η | η m.castSucc = i}].real {η | η m.succ = i - 1} =
          PY[|{η | η m.castSucc = i}].real {η | η m.succ = i - 1} := fun m i hXi hYi ↦ by
    rw [rev_tildeNPathLaw_step_prob hl1 hln m hXi, rev_tildeNPathLaw_step_prob hlm1 hlmn m hYi]
  have hr_mono : ∀ (m : Fin n) (i : ℕ), 1 < i →
      PX {η | η m.castSucc = i} ≠ 0 → PY {η | η m.castSucc = i - 1} ≠ 0 →
        PY[|{η | η m.castSucc = i - 1}].real {η | η m.succ = i - 2} ≤
          PX[|{η | η m.castSucc = i}].real {η | η m.succ = i - 1} := by
    intro m i hi hXi hYi
    rw [show i - 2 = i - 1 - 1 by omega,
      rev_tildeNPathLaw_step_prob hl1 hln m hXi, rev_tildeNPathLaw_step_prob hlm1 hlmn m hYi]
    have hin : i ≤ n - m.1 := by
      have hne0 : (noEmptyProb l n)
          {ω | nonemptyBusCount l n (n - m.1) ω = i} ≠ 0 := by
        rwa [Measure.map_apply measurable_revTrajectory MeasurableSet.of_discrete,
          tildeNPathLaw_def,
          Measure.map_apply (measurable_tildeNPath l n) MeasurableSet.of_discrete,
          show tildeNPath l n ⁻¹' (revTrajectory ⁻¹' {η : Fin (n + 1) → ℕ | η m.castSucc = i}) =
            {ω : BusConfig l n | nonemptyBusCount l n (n - m.1) ω = i} by
            ext ω; simp [tildeNPath_apply, tildeN_apply, Fin.val_rev]] at hXi
      obtain ⟨ω₀, _, hω₀_cnt⟩ :
          ∃ ω₀ ∈ noEmptyEvent l n, nonemptyBusCount l n (n - m.1) ω₀ = i := by
        by_contra hno; push Not at hno; apply hne0
        rw [noEmptyProb_def, ← uniformOn_inter_self (Set.toFinite _),
          show noEmptyEvent l n ∩ {ω | nonemptyBusCount l n (n - m.1) ω = i} = ∅ by
            ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and]; exact hno ω, measure_empty]
      exact hω₀_cnt ▸ nonemptyBusCount_le_time l n (n - m.1) ω₀
    exact first_passenger_lonely hi hin
  obtain ⟨π_rev, hπ_rev, hord_rev⟩ :=
    exists_death_process_monotone_diff_coupling hl1
      (isPureDeathChain_rev_tildeNPathLaw hl1 hln)
      (isPureDeathChain_rev_tildeNPathLaw hlm1 hlmn)
      (ae_rev_tildeNPathLaw_zero hl1 hln) (ae_rev_tildeNPathLaw_zero hlm1 hlmn) hr_eq hr_mono
  let fwd : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ) :=
    Prod.map revTrajectory revTrajectory
  have hrev_inv : ∀ μ : Measure (Fin (n + 1) → ℕ),
      (μ.map revTrajectory).map revTrajectory = μ := fun μ ↦ by
    rw [Measure.map_map measurable_revTrajectory measurable_revTrajectory]
    have hcomp : (revTrajectory (n := n) (S := ℕ)) ∘ revTrajectory = id :=
      funext revTrajectory_revTrajectory
    rw [hcomp, Measure.map_id]
  refine ⟨π_rev.map fwd, ⟨?_, ?_⟩, ?_⟩
  · rw [Measure.fst,
      Measure.map_map measurable_fst (measurable_revTrajectory.prodMap measurable_revTrajectory),
      show Prod.fst ∘ fwd = revTrajectory ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_revTrajectory measurable_fst,
      ← Measure.fst, hπ_rev.fst_eq, hrev_inv]
  · rw [Measure.snd,
      Measure.map_map measurable_snd (measurable_revTrajectory.prodMap measurable_revTrajectory),
      show Prod.snd ∘ fwd = revTrajectory ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_revTrajectory measurable_snd,
      ← Measure.snd, hπ_rev.snd_eq, hrev_inv]
  · have hae_x0 : ∀ᵐ w ∂π_rev, w.1 0 = l := by
      have hfst := ae_rev_tildeNPathLaw_zero hl1 hln
      rw [← hπ_rev.fst_eq, Measure.fst] at hfst
      exact (ae_map_iff measurable_fst.aemeasurable MeasurableSet.of_discrete).mp hfst
    have hae_y0 : ∀ᵐ w ∂π_rev, w.2 0 = l - 1 := by
      have hsnd := ae_rev_tildeNPathLaw_zero hlm1 hlmn
      rw [← hπ_rev.snd_eq, Measure.snd] at hsnd
      exact (ae_map_iff measurable_snd.aemeasurable MeasurableSet.of_discrete).mp hsnd
    have hae_xlast : ∀ᵐ w ∂π_rev, w.1 (Fin.last n) = 0 := by
      have hfst : ∀ᵐ η ∂(tildeNPathLaw l n).map revTrajectory, η (Fin.last n) = 0 := by
        rw [ae_iff, Measure.map_apply measurable_revTrajectory MeasurableSet.of_discrete,
          tildeNPathLaw_def,
          Measure.map_apply (measurable_tildeNPath l n) MeasurableSet.of_discrete,
          show tildeNPath l n ⁻¹'
              (revTrajectory ⁻¹' {η : Fin (n + 1) → ℕ | ¬ η (Fin.last n) = 0}) = ∅ by
            ext ω; simp, measure_empty]
      rw [← hπ_rev.fst_eq, Measure.fst] at hfst
      exact (ae_map_iff measurable_fst.aemeasurable MeasurableSet.of_discrete).mp hfst
    have hae_ylast : ∀ᵐ w ∂π_rev, w.2 (Fin.last n) = 0 := by
      have hsnd : ∀ᵐ η ∂(tildeNPathLaw (l - 1) n).map revTrajectory, η (Fin.last n) = 0 := by
        rw [ae_iff, Measure.map_apply measurable_revTrajectory MeasurableSet.of_discrete,
          tildeNPathLaw_def,
          Measure.map_apply (measurable_tildeNPath (l - 1) n) MeasurableSet.of_discrete,
          show tildeNPath (l - 1) n ⁻¹'
              (revTrajectory ⁻¹' {η : Fin (n + 1) → ℕ | ¬ η (Fin.last n) = 0}) = ∅ by
            ext ω; simp, measure_empty]
      rw [← hπ_rev.snd_eq, Measure.snd] at hsnd
      exact (ae_map_iff measurable_snd.aemeasurable MeasurableSet.of_discrete).mp hsnd
    refine (ae_map_iff (measurable_revTrajectory.prodMap measurable_revTrajectory).aemeasurable
      MeasurableSet.of_discrete).mpr ?_
    filter_upwards [hord_rev, hae_x0, hae_y0, hae_xlast, hae_ylast] with w
      ⟨hle, hant⟩ hx0 hy0 hxlast hylast
    refine ⟨fun m ↦ hle m.rev, fun a b hab ↦ hant (Fin.rev_le_rev.mpr hab), ?_, ?_⟩
    · dsimp [fwd]; simp [hxlast, hylast]
    · dsimp [fwd]; simp [hx0, hy0]; omega

/-! ### Stochastic dominance of conditioned lonely passengers (Proposition 4.5) -/

/-- **Proposition 4.5**: For any `1 < l` and `l ≤ n`, the
conditioned lonely-passenger count process $\tilde{L}^{(l,n)}_\bullet$ under `noEmptyProb l n`
stochastically dominates $\tilde{L}^{(l-1,n)}_\bullet$ under `noEmptyProb (l - 1) n`. -/
theorem L_l_n_dominance {l n : ℕ} (hl : 1 < l) (hln : l ≤ n) :
    StochDomProc (n := n) (noEmptyProb l n) (fun m ω ↦ tildeL l n m ω)
      (noEmptyProb (l - 1) n) (fun m ω ↦ tildeL (l - 1) n m ω) := by
  have hl1 : 1 ≤ l := by omega
  have hlm1 : 1 ≤ l - 1 := by omega
  have hlmn : l - 1 ≤ n := by omega
  let _ : IsProbabilityMeasure (noEmptyProb l n) := isProbabilityMeasure_noEmptyProb hl1 hln
  let _ : IsProbabilityMeasure (noEmptyProb (l - 1) n) :=
    isProbabilityMeasure_noEmptyProb hlm1 hlmn
  obtain ⟨π_N, hπ_N, hdiff_N⟩ := nonempty_bus_dominance_3 hl hln
  have hae_birth₁ : ∀ᵐ z ∂π_N, IsBusBirthTrajectory n z.1 := by
    have hfst : ∀ᵐ u ∂(tildeNPathLaw l n), IsBusBirthTrajectory n u :=
      (ae_map_iff (measurable_tildeNPath l n).aemeasurable MeasurableSet.of_discrete).mpr
        (Filter.Eventually.of_forall (isBusBirthTrajectory_tildeNPath l n))
    rw [← hπ_N.fst_eq, Measure.fst] at hfst
    exact (ae_map_iff measurable_fst.aemeasurable MeasurableSet.of_discrete).mp hfst
  have hae_birth₂ : ∀ᵐ z ∂π_N, IsBusBirthTrajectory n z.2 := by
    have hsnd : ∀ᵐ u ∂(tildeNPathLaw (l - 1) n), IsBusBirthTrajectory n u :=
      (ae_map_iff (measurable_tildeNPath (l - 1) n).aemeasurable MeasurableSet.of_discrete).mpr
        (Filter.Eventually.of_forall (isBusBirthTrajectory_tildeNPath (l - 1) n))
    rw [← hπ_N.snd_eq, Measure.snd] at hsnd
    exact (ae_map_iff measurable_snd.aemeasurable MeasurableSet.of_discrete).mp hsnd
  let π_L : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)) :=
    π_N.bind fun p ↦ condLonelyCoupling n p.1 p.2
  have hπ_L : TauCeti.IsCoupling π_L
      ((noEmptyProb l n).map (tildeLPath l n))
      ((noEmptyProb (l - 1) n).map (tildeLPath (l - 1) n)) := by
    rw [noEmptyProb_map_tildeLPath_eq_bind l n, noEmptyProb_map_tildeLPath_eq_bind (l - 1) n]
    exact isCoupling_bind_condLonelyCoupling hπ_N
  have hae_L : ∀ᵐ z ∂π_L, ∀ m : Fin (n + 1), z.2 m ≤ z.1 m := by
    rw [ae_iff, Measure.bind_apply MeasurableSet.of_discrete
        (measurable_condLonelyCoupling n).aemeasurable,
      lintegral_eq_zero_iff Measurable.of_discrete]
    filter_upwards [hdiff_N, hae_birth₁, hae_birth₂] with p ⟨hle, hmono, _, _⟩ hb₁ hb₂
    exact ae_iff.mp (ae_le_condLonelyCoupling hb₁ hb₂ hle hmono)
  have hdom : StochDomProc ((noEmptyProb l n).map (tildeLPath l n)) (fun m z ↦ z m)
      ((noEmptyProb (l - 1) n).map (tildeLPath (l - 1) n)) (fun m z ↦ z m) := by
    rw [stochDomProc_iff]
    refine ⟨π_L, ?_, hae_L⟩
    have hid : (fun ω : Fin (n + 1) → ℕ ↦ fun m ↦ ω m) = id := rfl
    rw [hid, Measure.map_id, Measure.map_id]
    exact hπ_L
  exact hdom.congr_law
    (by have hid : (fun ω : Fin (n + 1) → ℕ ↦ fun m ↦ ω m) = id := rfl
        rw [hid, Measure.map_id]; rfl)
    (by have hid : (fun ω : Fin (n + 1) → ℕ ↦ fun m ↦ ω m) = id := rfl
        rw [hid, Measure.map_id]; rfl)

/-- Terminal marginal of Proposition 4.5: for `1 < l ≤ n`,
`tildeL l n (Fin.last n)` stochastically dominates `tildeL (l - 1) n (Fin.last n)`. -/
theorem tildeL_stochDomNat {l n : ℕ} (hl : 1 < l) (hln : l ≤ n) :
    StochDomNat (noEmptyProb l n) (tildeL l n (Fin.last n))
      (noEmptyProb (l - 1) n) (tildeL (l - 1) n (Fin.last n)) := by
  let _ : IsProbabilityMeasure (noEmptyProb l n) :=
    isProbabilityMeasure_noEmptyProb (by omega) hln
  exact (L_l_n_dominance hl hln).stochDomNat
    (fun m ↦ measurable_tildeL l n m) (fun m ↦ measurable_tildeL (l - 1) n m) (Fin.last n)

/-- Transitive form of Proposition 4.5 across `1 ≤ l₁ ≤ l₂ ≤ n`: `tildeL l₂ n (Fin.last n)`
stochastically dominates `tildeL l₁ n (Fin.last n)`. -/
theorem tildeL_stochDomNat_of_le {l₁ l₂ n : ℕ} (hl₁ : 1 ≤ l₁) (hl₁₂ : l₁ ≤ l₂) (hl₂n : l₂ ≤ n) :
    StochDomNat (noEmptyProb l₂ n) (tildeL l₂ n (Fin.last n))
      (noEmptyProb l₁ n) (tildeL l₁ n (Fin.last n)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl₁₂
  revert hl₂n
  induction d with
  | zero => intro _ u; simp
  | succ d ih =>
    intro hl₂n
    have hstep := tildeL_stochDomNat (l := l₁ + d + 1) (n := n) (by omega) (by omega)
    have hprev := ih (by omega) (by omega)
    intro u
    have hstep_u := hstep u
    have h1 : l₁ + d + 1 - 1 = l₁ + d := Nat.add_sub_cancel (l₁ + d) 1
    have h2 : l₁ + d + 1 = l₁ + (d + 1) := Nat.add_assoc l₁ d 1
    rw [h1, h2] at hstep_u
    exact (hprev u).trans hstep_u

/-! ### Main Theorem (Theorem 1.1) and boundary remark (`n = 1`) -/

/-- Non-strict stochastic dominance in **Theorem 1.1**: for all
`n : ℕ` and `1 ≤ k`, `lonelyCount (k + 1) n n` stochastically dominates `lonelyCount k n n`. -/
theorem lonelyCount_stochDomNat {k n : ℕ} (hk : 1 ≤ k) :
    StochDomNat (busProb (k + 1) n) (lonelyCount (k + 1) n n)
      (busProb k n) (lonelyCount k n n) := by
  classical
  have hk1 : 1 ≤ k + 1 := by omega
  let _ : IsProbabilityMeasure (busProb (k + 1) n) := isProbabilityMeasure_busProb hk1
  let _ : IsProbabilityMeasure (busProb k n) := isProbabilityMeasure_busProb hk
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro u
    by_cases hu : u = 0 <;> simp [hu, lonelyCount_zero]
  · intro u
    let g : ℕ → ℝ := fun l ↦
      if l = 0 then (if u = 0 then 1 else 0)
      else (noEmptyProb (min l n) n).real {ω | u ≤ tildeL (min l n) n (Fin.last n) ω}
    have hg_mono : Monotone g := by
      intro l₁ l₂ hl₁₂
      by_cases hl₁0 : l₁ = 0
      · subst hl₁0
        by_cases hl₂0 : l₂ = 0
        · subst hl₂0; exact le_rfl
        · dsimp only [g]; simp only [↓reduceIte, hl₂0]
          split_ifs with hu0
          · subst hu0
            have hmin1 : 1 ≤ min l₂ n := Nat.le_min.mpr ⟨Nat.pos_of_ne_zero hl₂0, hn⟩
            let _ : IsProbabilityMeasure (noEmptyProb (min l₂ n) n) :=
              isProbabilityMeasure_noEmptyProb hmin1 (Nat.min_le_right l₂ n)
            have huniv :
                {ω : BusConfig (min l₂ n) n |
                  0 ≤ tildeL (min l₂ n) n (Fin.last n) ω} = Set.univ := by
              ext ω; simp
            rw [huniv, probReal_univ]
          · exact ENNReal.toReal_nonneg
      · have hl₂0 : l₂ ≠ 0 := by omega
        dsimp only [g]; simp only [hl₁0, hl₂0, ↓reduceIte]
        exact tildeL_stochDomNat_of_le (Nat.le_min.mpr ⟨Nat.pos_of_ne_zero hl₁0, hn⟩)
          (min_le_min_right n hl₁₂) (Nat.min_le_right l₂ n) u
    have hg_bound : ∀ l : ℕ, |g l| ≤ 1 := fun l ↦ by
      dsimp only [g]; split_ifs with hl0
      · norm_num
      · norm_num
      · have hmin1 : 1 ≤ min l n := Nat.le_min.mpr ⟨Nat.pos_of_ne_zero hl0, hn⟩
        let _ : IsProbabilityMeasure (noEmptyProb (min l n) n) :=
          isProbabilityMeasure_noEmptyProb hmin1 (Nat.min_le_right l n)
        have hnn :
            0 ≤ (noEmptyProb (min l n) n).real {ω | u ≤ tildeL (min l n) n (Fin.last n) ω} :=
          ENNReal.toReal_nonneg
        rw [abs_of_nonneg hnn]
        exact ENNReal.toReal_mono ENNReal.one_ne_top
          ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    have htotal : ∀ m : ℕ, 1 ≤ m →
        (busProb m n).real {ω | u ≤ lonelyCount m n n ω} =
          ∫ ω, g (nonemptyBusCount m n n ω) ∂(busProb m n) := fun m hm ↦ by
      let _ : IsProbabilityMeasure (busProb m n) := isProbabilityMeasure_busProb hm
      let I : Finset ℕ := Finset.Icc 1 (min m n)
      have hpart : (Set.univ : Set (BusConfig m n)) =
          ⋃ l ∈ I, {ω | nonemptyBusCount m n n ω = l} := by
        ext ω; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff, I,
          Finset.mem_Icc]
        exact ⟨nonemptyBusCount m n n ω,
          ⟨nonemptyBusCount_pos hn hn ω,
            Nat.le_min.mpr ⟨nonemptyBusCount_le_buses m n n ω, nonemptyBusCount_le_time m n n ω⟩⟩,
          rfl⟩
      have hdisj :
          (I : Set ℕ).PairwiseDisjoint
            (fun l ↦ {ω : BusConfig m n | nonemptyBusCount m n n ω = l}) :=
        fun l₁ _ l₂ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
      have hsplit_event :
          {ω : BusConfig m n | u ≤ lonelyCount m n n ω} =
            ⋃ l ∈ I, ({ω | nonemptyBusCount m n n ω = l} ∩ {ω | u ≤ lonelyCount m n n ω}) := by
        rw [← Set.iUnion₂_inter, ← hpart, Set.univ_inter]
      have hprob_sum :
          (busProb m n).real {ω | u ≤ lonelyCount m n n ω} =
            ∑ l ∈ I, (busProb m n).real {ω | nonemptyBusCount m n n ω = l} * g l := by
        rw [hsplit_event,
          measureReal_biUnion_finset (fun l₁ h₁ l₂ h₂ hne ↦
            (hdisj h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
            (fun _ _ ↦ MeasurableSet.of_discrete)]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        obtain ⟨hl1, hlmin⟩ := Finset.mem_Icc.mp hl
        have hln : l ≤ n := le_trans hlmin (Nat.min_le_right m n)
        have hlm : l ≤ m := le_trans hlmin (Nat.min_le_left m n)
        have hne0 := busProb_nonemptyBusCount_eq_ne_zero hl1 hln hlm
        have hcond_eq :
            ((busProb m n)[|{ω | nonemptyBusCount m n n ω = l}]).real
              {ω | u ≤ lonelyCount m n n ω} = g l := by
          let f : BusConfig m n → Bool := fun ω ↦ decide (u ≤ lonelyCount m n n ω)
          have hf_inv : ∀ (π : Equiv.Perm (Fin m)) (ω : BusConfig m n), f (π ∘ ω) = f ω :=
            fun π ω ↦ by simp [f, lonelyCount_comp_perm]
          have hpre₁ : f ⁻¹' {true} = {ω | u ≤ lonelyCount m n n ω} := by ext ω; simp [f]
          have hpre₂ : (fun ω : BusConfig l n ↦ f (Fin.castLE hlm ∘ ω)) ⁻¹' {true} =
              {ω | u ≤ tildeL l n (Fin.last n) ω} := by
            ext ω; simp [f, tildeL_apply, lonelyCount_comp_castLE]
          have hred := busProb_cond_real_nonemptyBusCount_eq_noEmptyProb hl1 hln hlm f hf_inv true
          rw [hpre₁, hpre₂] at hred
          have hl0 : l ≠ 0 := by omega
          dsimp only [g]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl0, Nat.min_eq_left hln]
          exact hred
        rw [← hcond_eq, Measure.real, Measure.real, Measure.real,
          cond_apply MeasurableSet.of_discrete,
          ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm ((busProb m n) _).toReal,
          mul_right_comm, inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hne0, measure_ne_top _ _⟩),
          one_mul]
      have hint_sum :
          ∫ ω, g (nonemptyBusCount m n n ω) ∂(busProb m n) =
            ∑ l ∈ I, (busProb m n).real {ω | nonemptyBusCount m n n ω = l} * g l := by
        have hint : Integrable (fun ω ↦ g (nonemptyBusCount m n n ω)) (busProb m n) :=
          Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
            (Filter.Eventually.of_forall fun ω ↦ hg_bound _)
        rw [← setIntegral_univ, hpart, integral_biUnion_finset I
          (fun _ _ ↦ MeasurableSet.of_discrete) hdisj
          (fun _ _ ↦ hint.integrableOn)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [setIntegral_congr_fun MeasurableSet.of_discrete
          (fun ω (hω : ω ∈ {ω | nonemptyBusCount m n n ω = l}) ↦ by
            dsimp only [Set.mem_ofPred_eq] at hω; rw [hω]),
          integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Measure.real]
      rw [hprob_sum, hint_sum]
    rw [htotal k hk, htotal (k + 1) hk1]
    exact (nonemptyBusCount_stochDomNat hk le_rfl).integral_le_of_monotone
      (measurable_nonemptyBusCount (k + 1) n n) (measurable_nonemptyBusCount k n n) hg_mono
      (Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun ω ↦ hg_bound _))
      (Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun ω ↦ hg_bound _))

/-- Real-valued non-strict stochastic dominance $L^{(k+1)}_n \succeq L^{(k)}_n$ for all `n : ℕ`
and `1 ≤ k`. -/
theorem lonelyCount_stochDomRV {k n : ℕ} (hk : 1 ≤ k) :
    StochDomRV (busProb (k + 1) n) (fun ω ↦ (lonelyCount (k + 1) n n ω : ℝ))
      (busProb k n) (fun ω ↦ (lonelyCount k n n ω : ℝ)) :=
  (stochDomRV_natCast_iff (busProb (k + 1) n) (lonelyCount (k + 1) n n)
    (busProb k n) (lonelyCount k n n)).mpr (lonelyCount_stochDomNat hk)

/-- Non-strict monotonicity of the probability $p_{n,k}$ that at least one passenger travels
alone: `somePassengerLonelyProb n k ≤ somePassengerLonelyProb n (k + 1)` for all `n : ℕ` and
`1 ≤ k`. -/
theorem somePassengerLonelyProb_mono {k n : ℕ} (hk : 1 ≤ k) :
    somePassengerLonelyProb n k ≤ somePassengerLonelyProb n (k + 1) := by
  have h := lonelyCount_stochDomNat (n := n) hk 1
  simpa [somePassengerLonelyProb_def, Nat.succ_le_iff] using h

/-- **Theorem 1.1 (`\label{thm:L_k_n_dominance}`, second part)**: For every `1 < n` and `1 ≤ k`,
$p_{n,k+1} > p_{n,k}$. -/
theorem somePassengerLonelyProb_strictMono {k n : ℕ} (hn : 1 < n) (hk : 1 ≤ k) :
    somePassengerLonelyProb n k < somePassengerLonelyProb n (k + 1) := by
  classical
  have hk1 : 1 ≤ k + 1 := by omega
  let _ : IsProbabilityMeasure (busProb (k + 1) n) := isProbabilityMeasure_busProb hk1
  have hle := somePassengerLonelyProb_mono (n := n) hk
  refine lt_of_le_of_ne hle ?_
  let A : Set (BusConfig k n) := {ω | 0 < lonelyCount k n n ω}
  let B : Set (BusConfig (k + 1) n) := {ω | 0 < lonelyCount (k + 1) n n ω}
  have hB_ne_zero : (busProb (k + 1) n).real B ≠ 0 := by
    let ω₁ : BusConfig (k + 1) n := fun i ↦ if i.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
    have hω₁_mem : ω₁ ∈ B := by
      refine lonelyCount_pos_of_busOccupancy_eq_one (b := ⟨0, by omega⟩) ?_
      rw [busOccupancy_def]
      have hfilt : (Finset.univ.filter fun u : Fin n ↦ u.1 < n ∧ ω₁ u = ⟨0, by omega⟩) =
          {⟨0, by omega⟩} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, u.2, true_and,
          Finset.mem_singleton, ω₁]
        split_ifs with hu0
        · simp [Fin.ext_iff, hu0]
        · simp [Fin.ext_iff, hu0]
      rw [hfilt, Finset.card_singleton]
    rw [busProb_real_apply hk1 B]
    have hcard_pos : 0 < #(Finset.univ.filter fun ω : BusConfig (k + 1) n ↦ ω ∈ B) :=
      Finset.card_pos.mpr ⟨ω₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω₁_mem⟩⟩
    positivity
  have hB_ne_one : (busProb (k + 1) n).real B ≠ 1 := by
    let ω₀ : BusConfig (k + 1) n := fun _ ↦ ⟨0, by omega⟩
    have hω₀_notMem : ω₀ ∉ B := by
      simp only [B, Set.mem_ofPred_eq, not_lt, Nat.le_zero]
      rw [lonelyCount_self_eq_card_unique_bus, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ huniq
      obtain ⟨_, hu_eq, hu⟩ := huniq
      have h0 := hu ⟨0, by omega⟩ hu_eq
      have h1 := hu ⟨1, hn⟩ hu_eq
      exact absurd (h0.trans h1.symm) (by simp [Fin.ext_iff])
    have hsub : (Finset.univ.filter fun ω : BusConfig (k + 1) n ↦ ω ∈ B) ⊂ Finset.univ :=
      ⟨Finset.subset_univ _, fun h ↦ hω₀_notMem
        (Finset.mem_filter.mp (h (Finset.mem_univ ω₀))).2⟩
    have hlt : #(Finset.univ.filter fun ω : BusConfig (k + 1) n ↦ ω ∈ B) < (k + 1) ^ n := by
      have hc := Finset.card_lt_card hsub
      simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hc
    rw [busProb_real_apply hk1 B, ne_eq, div_eq_one_iff_eq (by positivity)]
    exact ne_of_lt (by exact_mod_cast hlt)
  exact busProb_real_ne_of_ne_zero_of_ne_one_right hk A hB_ne_zero hB_ne_one

/-- **Theorem 1.1**: For every `1 < n` and `1 ≤ k`,
$L^{(k+1)}_n \succ L^{(k)}_n$ (`StrictStochDomRV`) and $p_{n,k+1} > p_{n,k}$. -/
theorem L_k_n_dominance {k n : ℕ} (hn : 1 < n) (hk : 1 ≤ k) :
    StrictStochDomRV (busProb (k + 1) n) (fun ω ↦ (lonelyCount (k + 1) n n ω : ℝ))
      (busProb k n) (fun ω ↦ (lonelyCount k n n ω : ℝ)) ∧
      somePassengerLonelyProb n k < somePassengerLonelyProb n (k + 1) := by
  let _ : IsProbabilityMeasure (busProb (k + 1) n) := isProbabilityMeasure_busProb (by omega)
  let _ : IsProbabilityMeasure (busProb k n) := isProbabilityMeasure_busProb hk
  have hstrict_prob := somePassengerLonelyProb_strictMono hn hk
  refine ⟨(strictStochDomRV_iff_exists_lt Measurable.of_discrete Measurable.of_discrete).mpr
    ⟨lonelyCount_stochDomRV hk, 1, ?_⟩, hstrict_prob⟩
  have hle_iff : ∀ (m : ℕ) (ω : BusConfig m n),
      (1 : ℝ) ≤ (lonelyCount m n n ω : ℝ) ↔ 0 < lonelyCount m n n ω := fun m ω ↦ by
    exact_mod_cast (Nat.succ_le_iff : 1 ≤ lonelyCount m n n ω ↔ 0 < lonelyCount m n n ω)
  simpa only [somePassengerLonelyProb_def, hle_iff] using hstrict_prob

/-- Remark after Theorem 1.1 (line 227): for `n = 1`, `lonelyCount k 1 1 ω = 1`
deterministically. -/
theorem lonelyCount_one_eq_one {k : ℕ} (ω : BusConfig k 1) :
    lonelyCount k 1 1 ω = 1 :=
  lonelyCount_one le_rfl ω

/-- Non-strict dominance at `n = 1` (line 227): `L^{(k+1)}_1 \succeq L^{(k)}_1` and
`p_{1, k+1} \ge p_{1, k}` for every `1 ≤ k`. -/
theorem L_k_one_nonStrict {k : ℕ} (hk : 1 ≤ k) :
    StochDomRV (busProb (k + 1) 1) (fun ω ↦ (lonelyCount (k + 1) 1 1 ω : ℝ))
      (busProb k 1) (fun ω ↦ (lonelyCount k 1 1 ω : ℝ)) ∧
      somePassengerLonelyProb 1 k ≤ somePassengerLonelyProb 1 (k + 1) :=
  ⟨lonelyCount_stochDomRV hk, somePassengerLonelyProb_mono hk⟩

/-! ### Appendix A.1 & A.2 connections -/

/-- **Appendix A.1**: László Márton Tóth's (2023) Tree Regeneration
Stochastic-Dominance Conjecture (`SimpleGraph.TreeRegenerationDominanceConjecture`) implies the
Tree Regeneration Event Conjecture (`SimpleGraph.TreeRegenerationEventConjecture`). -/
theorem treeRegenerationDominanceConjecture_implies_eventConjecture :
    SimpleGraph.TreeRegenerationDominanceConjecture →
      SimpleGraph.TreeRegenerationEventConjecture :=
  SimpleGraph.TreeRegenerationDominanceConjecture.treeRegenerationEventConjecture

/-- **Appendix A.2 (`\label{eq:Stirling_thm}`, probabilistic proof)**: For `1 ≤ k` and
`k + 1 ≤ n`, $\frac{\stirlingii{n-1}{k-1}}{\stirlingii{n}{k}} \le
\frac{\stirlingii{n-1}{k}}{\stirlingii{n}{k+1}}$ deduced from Lemma 4.3 (`first_passenger_lonely`)
and the Stirling identity `noEmptyProb_real_firstPassengerLonely_eq_stirlingSecond_div`. -/
theorem stirlingSecond_ratio_le_probabilistic {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    ((n - 1).stirlingSecond (k - 1) : ℝ) / (n.stirlingSecond k : ℝ) ≤
      ((n - 1).stirlingSecond k : ℝ) / (n.stirlingSecond (k + 1) : ℝ) := by
  rw [← noEmptyProb_real_firstPassengerLonely_eq_stirlingSecond_div hk (by omega),
    show ((n - 1).stirlingSecond k : ℝ) / (n.stirlingSecond (k + 1) : ℝ) =
      ((n - 1).stirlingSecond (k + 1 - 1) : ℝ) / (n.stirlingSecond (k + 1) : ℝ) by simp,
    ← noEmptyProb_real_firstPassengerLonely_eq_stirlingSecond_div (by omega : 1 ≤ k + 1) hkn]
  simpa [Nat.add_sub_cancel] using first_passenger_lonely (l := k + 1) (n := n) (by omega) hkn

/-- **Appendix A.2 (`\label{eq:Stirling_thm}`, Csikvári's combinatorial proof)**: For `1 ≤ k` and
`k + 1 ≤ n`, $\frac{\stirlingii{n-1}{k-1}}{\stirlingii{n}{k}} \le
\frac{\stirlingii{n-1}{k}}{\stirlingii{n}{k+1}}$ proved via real-rootedness of Touchard
polynomials and Newton's inequality (`Nat.stirlingSecond_ratio_le`). -/
theorem stirlingSecond_ratio_le_combinatorial {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    ((n - 1).stirlingSecond (k - 1) : ℝ) / (n.stirlingSecond k : ℝ) ≤
      ((n - 1).stirlingSecond k : ℝ) / (n.stirlingSecond (k + 1) : ℝ) :=
  Nat.stirlingSecond_ratio_le hk hkn

end Papers.arxiv_2501_05758
