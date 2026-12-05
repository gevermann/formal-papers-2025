/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kord Eickmeyer, Georg Schindling, "Deciding
   Sparseness of Regular Languages of Finite Trees and Infinite Words", arXiv:2507.03465,
   https://arxiv.org/abs/2507.03465. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Cslib.Probability.PMF
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.MarkovChain.ClosedClass
public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.MarkovChain.Visits
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Instances.Discrete
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Preliminaries for Regular ω-Languages, Bernoulli Measures, and Finite Markov Chains

This module formalizes the infinite-word and Markov-chain preliminaries from Section 2 of
Eickmeyer & Schindling (2025, `arXiv:2507.03465`):

* **Theorem 2.1 (`thm_omegareg`, `main.tex:305-311`)**: Staiger's characterization of ω-regular
  languages as finite unions `⋃ᵢ Uᵢ Vᵢ^ω` of regular languages, recalling
  `Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow`.
* **Bernoulli word measure (`bernoulliWordMeasure`, `main.tex:437-444`)**: the i.i.d. uniform
  product probability measure on `ℕ → α`, cylinder probabilities, and the almost-sure richness
  theorem (`bernoulliWordMeasure_not_isRich`).
* **Measurability of ω-regular languages (`measurableSet_omegaLangEvent_of_isRegular`,
  `main.tex:445-450`)**: Borel measurability of every ω-regular language via Suslin's theorem
  (`MeasureTheory.AnalyticSet.measurableSet_of_compl`) and `Cslib.ωLanguage.IsRegular.compl`,
  together with `counterexample_omegaPow_lim_formula` refuting the prose identity at
  `main.tex:445-447`.
* **Theorem 2.3 (`thm_recurrent`, `main.tex:488-491`)** and **Corollary 2.4
  (`cor_markovrecurr`, `main.tex:492-497`)**: recurrence and almost-sure infinitely often visits
  in closed communicating classes of finite-state Markov chains, built on
  `TauCeti.Probability.MarkovChain`.
-/

public section

namespace Papers.arxiv_2507_03465

open Cslib Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Computability ENNReal ProbabilityTheory

/-! ### Theorem 2.1 (`thm:omegareg`): Staiger's Decomposition of ω-Regular Languages -/

/-- **Theorem 2.1** (`thm:omegareg`, `main.tex:305-311`, cf. Staiger Thm. 3.2): an ω-language `L`
over a nonempty alphabet `α` is ω-regular if and only if it is a finite union `⨆ i, U i * (V i)^ω`
of products of regular finite-word languages `U i` and ω-powers `(V i)^ω`. -/
theorem thm_omegareg {α : Type*} [Inhabited α] (L : Cslib.ωLanguage α) :
    L.IsRegular ↔
      ∃ (k : ℕ) (U V : Fin k → Language α),
        (∀ i, (U i).IsRegular ∧ (V i).IsRegular) ∧
        L = ⨆ i, (U i) * (V i)^ω :=
  Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow L

/-! ### Bernoulli Product Measure on `Σ^ω` and Almost-Sure Richness -/

/-- The i.i.d. uniform Bernoulli probability measure `ℙ` on infinite words `ℕ → α`
(`main.tex:437-444`). -/
noncomputable def bernoulliWordMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] : Measure (ℕ → α) :=
  Measure.infinitePi (fun _ : ℕ => (Cslib.Probability.PMF.uniformOfFintype α).toMeasure)

instance instIsProbabilityMeasureBernoulliWordMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (bernoulliWordMeasure α) := by
  unfold bernoulliWordMeasure
  infer_instance

/-- The event in `ℕ → α` corresponding to an ω-language `L : Cslib.ωLanguage α`. -/
def omegaLangEvent {α : Type*} (L : Cslib.ωLanguage α) : Set (ℕ → α) :=
  { ξ : ℕ → α | (ξ : Cslib.ωSequence α) ∈ L }

@[simp]
theorem mem_omegaLangEvent {α : Type*} {L : Cslib.ωLanguage α} {ξ : ℕ → α} :
    ξ ∈ omegaLangEvent L ↔ (ξ : Cslib.ωSequence α) ∈ L := Iff.rfl

theorem omegaLangEvent_compl {α : Type*} (L : Cslib.ωLanguage α) :
    omegaLangEvent Lᶜ = (omegaLangEvent L)ᶜ := by
  ext ξ
  simp [omegaLangEvent]

theorem omegaLangEvent_iSup {α ι : Type*} (L : ι → Cslib.ωLanguage α) :
    omegaLangEvent (⨆ i, L i) = ⋃ i, omegaLangEvent (L i) := by
  ext ξ
  simp [omegaLangEvent]

/-- The cylinder set `x · Σ^ω = { ξ : ℕ → α | ξ[0..|x|) = x }` of infinite words with prefix `x`. -/
def cylinderOfPrefix {α : Type*} (x : List α) : Set (ℕ → α) :=
  { ξ : ℕ → α | ∀ i : Fin x.length, ξ i.1 = x[i] }

theorem mem_cylinderOfPrefix_iff {α : Type*} {x : List α} {ξ : ℕ → α} :
    ξ ∈ cylinderOfPrefix x ↔ ∀ i : Fin x.length, ξ i.1 = x[i] := Iff.rfl

theorem mem_cylinderOfPrefix_iff_take {α : Type*} {x : List α} {ξ : ℕ → α} :
    ξ ∈ cylinderOfPrefix x ↔ (ξ : Cslib.ωSequence α).take x.length = x := by
  have htake_len : ∀ (n : ℕ) (s : Cslib.ωSequence α), (s.take n).length = n := by
    intro n
    induction n with
    | zero => intro s; simp [Cslib.ωSequence.take]
    | succ n ih => intro s; simp [Cslib.ωSequence.take, ih]
  have htake_get : ∀ (n : ℕ) (s : Cslib.ωSequence α) (i : ℕ) (hi : i < n),
      (s.take n)[i]'(by rw [htake_len]; exact hi) = s i := by
    intro n
    induction n with
    | zero => intro _ _ hi; omega
    | succ n ih =>
      intro s i hi
      cases i with
      | zero => rfl
      | succ i =>
        simp [Cslib.ωSequence.take, Cslib.ωSequence.tail]
  constructor
  · intro h
    apply List.ext_getElem (htake_len x.length _)
    intro i hi1 hi2
    rw [htake_get x.length _ i hi2]
    exact h ⟨i, hi2⟩
  · intro h i
    have hi := htake_get x.length (ξ : Cslib.ωSequence α) i.1 i.2
    simp only [h] at hi
    exact hi.symm

theorem measurableSet_cylinderOfPrefix {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (x : List α) :
    MeasurableSet (cylinderOfPrefix x) := by
  have hEq : cylinderOfPrefix x = ⋂ i : Fin x.length, (fun ξ : ℕ → α => ξ i.1) ⁻¹' {x[i]} := by
    ext ξ
    simp [cylinderOfPrefix]
  rw [hEq]
  exact MeasurableSet.iInter fun i =>
    (MeasurableSet.of_discrete).preimage (measurable_pi_apply i.1)

theorem bernoulliWordMeasure_eval_singleton {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (i : ℕ) (a : α) :
    bernoulliWordMeasure α { ξ : ℕ → α | ξ i = a } = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  have hset : { ξ : ℕ → α | ξ i = a } = (fun ξ : ℕ → α => ξ i) ⁻¹' {a} := rfl
  rw [hset, bernoulliWordMeasure, ← Measure.map_apply (measurable_pi_apply i) .of_discrete,
    Measure.infinitePi_map_eval, PMF.toMeasure_apply_singleton _ a .of_discrete,
    Cslib.Probability.PMF.uniformOfFintype_apply]

theorem bernoulliWordMeasure_pi {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (s : Finset ℕ) (t : ℕ → Set α) :
    bernoulliWordMeasure α (Set.pi (s : Set ℕ) t) =
      ∏ i ∈ s, (Cslib.Probability.PMF.uniformOfFintype α).toMeasure (t i) := by
  rw [bernoulliWordMeasure, Measure.infinitePi_pi]
  intro _ _; exact .of_discrete

theorem bernoulliWordMeasure_cylinderOfPrefix {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (x : List α) :
    bernoulliWordMeasure α (cylinderOfPrefix x) = (Fintype.card α : ℝ≥0∞)⁻¹ ^ x.length := by
  have hpi : cylinderOfPrefix x =
      Set.pi (Finset.range x.length : Set ℕ)
        (fun i => if h : i < x.length then {x[i]'h} else Set.univ) := by
    ext ξ
    simp only [cylinderOfPrefix, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro h i hi
      simp only [hi, ↓reduceDIte, Set.mem_singleton_iff]
      exact h ⟨i, hi⟩
    · intro h i
      have hi := h i.1 i.2
      simp only [i.2, ↓reduceDIte, Set.mem_singleton_iff] at hi
      exact hi
  rw [hpi, bernoulliWordMeasure, Measure.infinitePi_pi]
  · have hprod :
        ∏ i ∈ Finset.range x.length,
          (Cslib.Probability.PMF.uniformOfFintype α).toMeasure
            (if h : i < x.length then {x[i]'h} else Set.univ) =
        ∏ _i ∈ Finset.range x.length, (Fintype.card α : ℝ≥0∞)⁻¹ := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hlt : i < x.length := Finset.mem_range.mp hi
      simp only [hlt, ↓reduceDIte, PMF.toMeasure_apply_singleton _ _ .of_discrete,
        Cslib.Probability.PMF.uniformOfFintype_apply]
    rw [hprod, Finset.prod_const, Finset.card_range]
  · intro _ _; exact .of_discrete

/-- Shifting a Bernoulli random word by `k` coordinates preserves `bernoulliWordMeasure`. -/
theorem bernoulliWordMeasure_map_shift {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (k : ℕ) :
    (bernoulliWordMeasure α).map (fun (ξ : ℕ → α) (n : ℕ) => ξ (n + k)) =
      bernoulliWordMeasure α := by
  have hmeas : Measurable (fun (ξ : ℕ → α) (n : ℕ) => ξ (n + k)) :=
    measurable_pi_iff.mpr fun n => measurable_pi_apply (n + k)
  rw [bernoulliWordMeasure]
  refine Measure.eq_infinitePi _ fun s t _ => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.pi (Finset.countable_toSet s) fun _ _ => .of_discrete)]
  let fEmb : ℕ ↪ ℕ := ⟨(· + k), add_left_injective k⟩
  have hfEmb : ∀ n, fEmb n = n + k := fun _ => rfl
  have hpre : (fun (ξ : ℕ → α) (n : ℕ) => ξ (n + k)) ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi ((s.map fEmb : Finset ℕ) : Set ℕ)
        (fun j => if k ≤ j then t (j - k) else Set.univ) := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map]
    constructor
    · rintro h _ ⟨i, hi, rfl⟩
      rw [hfEmb]
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      exact h i hi
    · intro h i hi
      have h' := h (fEmb i) ⟨i, hi, rfl⟩
      rw [hfEmb] at h'
      simpa only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] using h'
  rw [hpre, Measure.infinitePi_pi]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hfEmb]
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
  · intro _ _; exact .of_discrete

theorem bernoulliWordMeasure_cylinderOfPrefix_pos {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (x : List α) :
    0 < bernoulliWordMeasure α (cylinderOfPrefix x) := by
  rw [bernoulliWordMeasure_cylinderOfPrefix]
  have hne : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have htop : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact ENNReal.pow_pos (ENNReal.inv_pos.mpr htop) x.length

/-- A finite word `u` occurs as a factor of an ω-word `ξ` (`main.tex:1126-1129`). -/
def HasFactor {α : Type*} (u : List α) (ξ : Cslib.ωSequence α) : Prop :=
  ∃ k : ℕ, ∀ i : Fin u.length, ξ (k + i.1) = u[i]

theorem hasFactor_iff {α : Type*} {u : List α} {ξ : Cslib.ωSequence α} :
    HasFactor u ξ ↔ ∃ k : ℕ, ∀ i : Fin u.length, ξ (k + i.1) = u[i] := Iff.rfl

/-- An ω-word `ξ` is *rich* if every finite word `u : List α` occurs as a factor of `ξ`
(`main.tex:1127-1128`). -/
def IsRich {α : Type*} (ξ : Cslib.ωSequence α) : Prop :=
  ∀ u : List α, HasFactor u ξ

theorem isRich_iff {α : Type*} {ξ : Cslib.ωSequence α} :
    IsRich ξ ↔ ∀ u : List α, HasFactor u ξ := Iff.rfl

theorem isRich_drop {α : Type*} [Nonempty α] {ξ : Cslib.ωSequence α}
    (h : IsRich ξ) (m : ℕ) : IsRich (ξ.drop m) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  intro w
  obtain ⟨q, hq⟩ := h (List.replicate m a₀ ++ w)
  refine ⟨q, fun j => ?_⟩
  have hj := hq ⟨m + j.1, by simp⟩
  have hr : (List.replicate m a₀ ++ w)[m + j.1]'(by simp) = w[j] := by
    rw [List.getElem_append_right (by simp)]
    simp
  have hidx : q + (m + j.1) = q + j.1 + m := by omega
  simpa [Cslib.ωSequence.drop, hidx, hr] using hj

theorem isRich_append_of_isRich {α : Type*} (u : List α) {ζ : Cslib.ωSequence α}
    (h : IsRich ζ) : IsRich (u ++ω ζ) := by
  intro w
  obtain ⟨q, hq⟩ := h w
  refine ⟨u.length + q, fun j => ?_⟩
  have hdrop : (u ++ω ζ).drop u.length = ζ := Cslib.ωSequence.drop_append_ωSequence u ζ
  have hval : (u ++ω ζ) (u.length + q + j.1) = ζ (q + j.1) := by
    have := congrArg (fun s : Cslib.ωSequence α => s (q + j.1)) hdrop
    have hidx : q + j.1 + u.length = u.length + q + j.1 := by omega
    simpa [Cslib.ωSequence.drop, hidx] using this
  rw [hval]
  exact hq j

theorem hasFactor_iff_exists_extract {α : Type*} {u : List α} {ξ : Cslib.ωSequence α} :
    HasFactor u ξ ↔ ∃ k : ℕ, ξ.extract k (k + u.length) = u := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [Cslib.ωSequence.extract, Nat.add_sub_cancel_left]
    have h := (mem_cylinderOfPrefix_iff_take (x := u) (ξ := fun n => ξ (n + k))).mp
      (fun i => by simpa [Nat.add_comm] using hk i)
    exact h
  · rintro ⟨k, hk⟩
    refine ⟨k, fun i => ?_⟩
    rw [Cslib.ωSequence.extract, Nat.add_sub_cancel_left] at hk
    have h := (mem_cylinderOfPrefix_iff_take (x := u) (ξ := fun n => ξ (n + k))).mpr hk i
    simpa [Nat.add_comm] using h

/-- For any finite word `u`, the set of ω-words avoiding `u` as a factor has Bernoulli
measure `0`. -/
theorem bernoulliWordMeasure_avoid_factor_eq_zero {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (u : List α) :
    bernoulliWordMeasure α { ξ : ℕ → α | ¬ HasFactor u (ξ : Cslib.ωSequence α) } = 0 := by
  by_cases hu : u.length = 0
  · have hemp : { ξ : ℕ → α | ¬ HasFactor u (ξ : Cslib.ωSequence α) } = ∅ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact ⟨0, fun i => absurd i.2 (by omega)⟩
    rw [hemp, measure_empty]
  · set m : ℕ := u.length
    have hm : 0 < m := Nat.pos_of_ne_zero hu
    let μ₀ : Measure α := (Cslib.Probability.PMF.uniformOfFintype α).toMeasure
    have : IsProbabilityMeasure μ₀ := inferInstance
    let uFn : Fin m → α := fun i => u[i]
    let goodBlock : Set (Fin m → α) := ({uFn} : Set (Fin m → α))ᶜ
    let blockMap : (ℕ → α) → (ℕ → Fin m → α) := fun ξ n j => ξ (n * m + j.1)
    have hblockMeas : Measurable blockMap :=
      measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun j => measurable_pi_apply _
    let e : ℕ × Fin m ≃ ℕ :=
      { toFun := fun p => p.1 * m + p.2.1
        invFun := fun n => (n / m, ⟨n % m, Nat.mod_lt n hm⟩)
        left_inv := fun ⟨q, r⟩ => by
          apply Prod.ext
          · dsimp only
            rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.2, add_zero]
          · apply Fin.ext
            dsimp only
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
        right_inv := fun n => by
          dsimp only
          rw [mul_comm, Nat.div_add_mod] }
    have hmap : (bernoulliWordMeasure α).map blockMap =
        Measure.infinitePi (fun _ : ℕ => Measure.pi (fun _ : Fin m => μ₀)) := by
      have h1 : (bernoulliWordMeasure α).map (MeasurableEquiv.piCongrLeft (fun _ => α) e).symm =
          Measure.infinitePi (fun _ : ℕ × Fin m => μ₀) := by
        have hstep := Measure.infinitePi_map_piCongrLeft (X := fun _ => α) (μ := fun _ => μ₀) e
        rw [bernoulliWordMeasure]
        change (Measure.infinitePi (fun _ : ℕ => μ₀)).map _ = _
        rw [← hstep, Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
        simp
      have h2 := Measure.infinitePi_map_curry (X := α) (μ := fun (_ : ℕ) (_ : Fin m) => μ₀)
      have hcomp : blockMap =
          (MeasurableEquiv.curry ℕ (Fin m) α) ∘
            (MeasurableEquiv.piCongrLeft (fun _ => α) e).symm := by
        funext ξ n j
        rfl
      rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
        h1, h2]
      congr 1
      funext _
      exact Measure.infinitePi_eq_pi (fun _ => μ₀)
    have hblockProb : Measure.pi (fun _ : Fin m => μ₀) goodBlock =
        1 - (Fintype.card α : ℝ≥0∞)⁻¹ ^ m := by
      have huniv : Measure.pi (fun _ : Fin m => μ₀) Set.univ = 1 := measure_univ
      have hsing : Measure.pi (fun _ : Fin m => μ₀) {uFn} = (Fintype.card α : ℝ≥0∞)⁻¹ ^ m := by
        rw [← Set.univ_pi_singleton, Measure.pi_pi]
        simp only [μ₀, PMF.toMeasure_apply_singleton _ _ .of_discrete,
          Cslib.Probability.PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      rw [measure_compl .of_discrete (measure_ne_top _ _), huniv, hsing]
    have hle_pow : ∀ N : ℕ,
        bernoulliWordMeasure α { ξ : ℕ → α | ¬ HasFactor u (ξ : Cslib.ωSequence α) } ≤
          (1 - (Fintype.card α : ℝ≥0∞)⁻¹ ^ m) ^ N := by
      intro N
      let avoidN : Set (ℕ → α) :=
        blockMap ⁻¹' Set.pi (Finset.range N : Set ℕ) (fun _ => goodBlock)
      have hsub : { ξ : ℕ → α | ¬ HasFactor u (ξ : Cslib.ωSequence α) } ⊆ avoidN := by
        intro ξ hξ n hn
        change blockMap ξ n ≠ uFn
        intro heq
        apply hξ
        refine ⟨n * m, fun i => ?_⟩
        exact congrFun heq i
      have hmeas : MeasurableSet (Set.pi (Finset.range N : Set ℕ) (fun _ => goodBlock)) :=
        MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => .of_discrete
      calc
        bernoulliWordMeasure α { ξ : ℕ → α | ¬ HasFactor u (ξ : Cslib.ωSequence α) }
          ≤ bernoulliWordMeasure α avoidN := measure_mono hsub
        _ = ((bernoulliWordMeasure α).map blockMap)
              (Set.pi (Finset.range N : Set ℕ) (fun _ => goodBlock)) :=
            (Measure.map_apply hblockMeas hmeas).symm
        _ = (1 - (Fintype.card α : ℝ≥0∞)⁻¹ ^ m) ^ N := by
            rw [hmap, Measure.infinitePi_pi]
            · rw [Finset.prod_const, Finset.card_range, hblockProb]
            · intro _ _; exact .of_discrete
    have hlt_one : (1 : ℝ≥0∞) - (Fintype.card α : ℝ≥0∞)⁻¹ ^ m < 1 := by
      have hpos : (0 : ℝ≥0∞) < (Fintype.card α : ℝ≥0∞)⁻¹ ^ m :=
        ENNReal.pow_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)) m
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
    have htend : Tendsto (fun N : ℕ => (1 - (Fintype.card α : ℝ≥0∞)⁻¹ ^ m) ^ N)
        atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt_one
    exact le_antisymm (ge_of_tendsto' htend hle_pow) bot_le

/-- Almost every infinite word under the uniform Bernoulli measure is rich (contains every finite
word as a factor). -/
theorem bernoulliWordMeasure_not_isRich {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] :
    bernoulliWordMeasure α { ξ : ℕ → α | ¬ IsRich (ξ : Cslib.ωSequence α) } = 0 := by
  have hEq : { ξ : ℕ → α | ¬ IsRich (ξ : Cslib.ωSequence α) } =
      ⋃ u : List α, { ξ : ℕ → α | ¬ HasFactor u (ξ : Cslib.ωSequence α) } := by
    ext ξ
    simp [IsRich]
  rw [hEq]
  exact measure_iUnion_null fun u => bernoulliWordMeasure_avoid_factor_eq_zero u

/-! ### Borel Measurability of ω-Regular Languages via Suslin's Theorem -/

/-- Pull a Büchi automaton over `α` across an equivalence `e : α ≃ β`. -/
private def buchiMapAlphabet {Q α β : Type*} (na : Cslib.Automata.NA.Buchi Q α) (e : α ≃ β) :
    Cslib.Automata.NA.Buchi Q β where
  Tr q b q' := na.Tr q (e.symm b) q'
  start := na.start
  accept := na.accept

private theorem mem_language_buchiMapAlphabet {Q α β : Type*}
    (na : Cslib.Automata.NA.Buchi Q α) (e : α ≃ β) (η : ℕ → β) :
    (η : Cslib.ωSequence β) ∈ Cslib.Automata.ωAcceptor.language (buchiMapAlphabet na e) ↔
      ((fun n => e.symm (η n)) : Cslib.ωSequence α) ∈ Cslib.Automata.ωAcceptor.language na := by
  simp only [Cslib.Automata.ωAcceptor.mem_language, buchiMapAlphabet]
  constructor
  · rintro ⟨ss, ⟨hstart, htr⟩, hinf⟩
    exact ⟨ss, ⟨hstart, fun n => htr n⟩, hinf⟩
  · rintro ⟨ss, ⟨hstart, htr⟩, hinf⟩
    exact ⟨ss, ⟨hstart, fun n => htr n⟩, hinf⟩

private theorem borelSpace_of_discrete_top {γ : Type*} [TopologicalSpace γ] [DiscreteTopology γ]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] : BorelSpace γ := by
  refine ⟨le_antisymm ?_ ?_⟩
  · intro s _
    exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)
  · intro s _
    exact .of_discrete

/-- Over a finite discrete alphabet `β : Type` (universe `0`), the language accepted by any finite
Büchi automaton is an `AnalyticSet` in the space `ℕ → β`. -/
private theorem analyticSet_omegaLangEvent_buchi {Q β : Type} [Finite Q] [Finite β]
    [TopologicalSpace β] [DiscreteTopology β]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (na : Cslib.Automata.NA.Buchi Q β) :
    AnalyticSet (omegaLangEvent (Cslib.Automata.ωAcceptor.language na)) := by
  let _ : MeasurableSpace Q := ⊤
  have : DiscreteMeasurableSpace Q := ⟨fun _ => trivial⟩
  have : BorelSpace β := borelSpace_of_discrete_top
  let R : Set ((ℕ → β) × (ℕ → Q)) :=
    { p | p.2 0 ∈ na.start ∧
          (∀ n : ℕ, na.Tr (p.2 n) (p.1 n) (p.2 (n + 1))) ∧
          (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ p.2 n ∈ na.accept) }
  have hR_meas : MeasurableSet R := by
    have h1 : MeasurableSet { p : (ℕ → β) × (ℕ → Q) | p.2 0 ∈ na.start } :=
      MeasurableSet.of_discrete.preimage ((measurable_pi_apply 0).comp measurable_snd)
    have h2 : MeasurableSet { p : (ℕ → β) × (ℕ → Q) |
        ∀ n : ℕ, na.Tr (p.2 n) (p.1 n) (p.2 (n + 1)) } := by
      have hEq : { p : (ℕ → β) × (ℕ → Q) | ∀ n : ℕ, na.Tr (p.2 n) (p.1 n) (p.2 (n + 1)) } =
          ⋂ n : ℕ, (fun p : (ℕ → β) × (ℕ → Q) => (p.2 n, p.1 n, p.2 (n + 1))) ⁻¹'
            { t : Q × β × Q | na.Tr t.1 t.2.1 t.2.2 } := by
        ext p; simp
      rw [hEq]
      refine MeasurableSet.iInter fun n => MeasurableSet.of_discrete.preimage ?_
      exact ((measurable_pi_apply n).comp measurable_snd).prodMk
        (((measurable_pi_apply n).comp measurable_fst).prodMk
          ((measurable_pi_apply (n + 1)).comp measurable_snd))
    have h3 : MeasurableSet { p : (ℕ → β) × (ℕ → Q) |
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ p.2 n ∈ na.accept } := by
      have hEq : { p : (ℕ → β) × (ℕ → Q) | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ p.2 n ∈ na.accept } =
          ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n),
            (fun p : (ℕ → β) × (ℕ → Q) => p.2 n) ⁻¹' na.accept := by
        ext p; simp
      rw [hEq]
      exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
        MeasurableSet.iUnion fun _ =>
          MeasurableSet.of_discrete.preimage ((measurable_pi_apply n).comp measurable_snd)
    exact h1.inter (h2.inter h3)
  have hImg : Prod.fst '' R = omegaLangEvent (Cslib.Automata.ωAcceptor.language na) := by
    ext ξ
    simp only [Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, R, Set.mem_ofPred_eq,
      mem_omegaLangEvent, Cslib.Automata.ωAcceptor.mem_language]
    constructor
    · rintro ⟨ss, hstart, htr, hinf⟩
      exact ⟨(ss : Cslib.ωSequence Q), ⟨hstart, htr⟩, Filter.frequently_atTop.mpr hinf⟩
    · rintro ⟨ss, ⟨hstart, htr⟩, hinf⟩
      exact ⟨ss.get, hstart, htr, Filter.frequently_atTop.mp hinf⟩
  rw [← hImg]
  exact hR_meas.analyticSet_image measurable_fst

/-- **Measurability of ω-regular languages** (`main.tex:445-450`): every ω-regular language over a
finite nonempty discrete alphabet is Borel measurable (proved via Suslin's theorem
`MeasureTheory.AnalyticSet.measurableSet_of_compl` and closure under complement
`Cslib.ωLanguage.IsRegular.compl`). -/
theorem measurableSet_omegaLangEvent_of_isRegular {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {L : Cslib.ωLanguage α} (hL : L.IsRegular) :
    MeasurableSet (omegaLangEvent L) := by
  let _ : Fintype α := Fintype.ofFinite α
  let k := Fintype.card α
  have hk : 0 < k := Fintype.card_pos
  have : NeZero k := ⟨hk.ne'⟩
  let _ : Inhabited (Fin k) := ⟨⟨0, hk⟩⟩
  let e : α ≃ Fin k := Fintype.equivFin α
  obtain ⟨Q, hfin, na, rfl⟩ := hL
  let na' : Cslib.Automata.NA.Buchi Q (Fin k) := buchiMapAlphabet na e
  have hreg' : (Cslib.Automata.ωAcceptor.language na').IsRegular := ⟨Q, hfin, na', rfl⟩
  have hregCompl' : (Cslib.Automata.ωAcceptor.language na')ᶜ.IsRegular := hreg'.compl
  obtain ⟨Q₂, hfin₂, na₂, hna₂⟩ := hregCompl'
  let _ : TopologicalSpace (Fin k) := ⊥
  have : DiscreteTopology (Fin k) := ⟨rfl⟩
  have : BorelSpace (Fin k) := borelSpace_of_discrete_top
  have hA : AnalyticSet (omegaLangEvent (Cslib.Automata.ωAcceptor.language na')) :=
    analyticSet_omegaLangEvent_buchi na'
  have hAc : AnalyticSet (omegaLangEvent (Cslib.Automata.ωAcceptor.language na'))ᶜ := by
    rw [← omegaLangEvent_compl, ← hna₂]
    exact analyticSet_omegaLangEvent_buchi na₂
  have hmeas' : MeasurableSet (omegaLangEvent (Cslib.Automata.ωAcceptor.language na')) :=
    hA.measurableSet_of_compl hAc
  have hpre : omegaLangEvent (Cslib.Automata.ωAcceptor.language na) =
      (fun ξ : ℕ → α => fun n => e (ξ n)) ⁻¹'
        omegaLangEvent (Cslib.Automata.ωAcceptor.language na') := by
    ext ξ
    simp only [Set.mem_preimage, mem_omegaLangEvent]
    dsimp only [na']
    rw [mem_language_buchiMapAlphabet]
    simp
  rw [hpre]
  exact hmeas'.preimage (measurable_pi_iff.mpr fun n =>
    Measurable.of_discrete.comp (measurable_pi_apply n))

/-- Counterexample to the prose identity `U V^ω = ⋂_k ⋃_{ℓ ≥ k} { w | w_1...w_ℓ ∈ U V* }` at
`main.tex:445-447`: for `U = {[]}` and `V = {1 :: 0^m | m : ℕ}` over `Fin 2`, the word
`1 0 0 0 ...` has infinitely many prefixes in `U V*` (in fact every nonempty prefix lies in `V`),
yet does not belong to `U V^ω` because every word in `V` starts with `1`. -/
theorem counterexample_omegaPow_lim_formula :
    ∃ (U V : Language (Fin 2)) (w : Cslib.ωSequence (Fin 2)),
      (∀ k : ℕ, ∃ ℓ : ℕ, k ≤ ℓ ∧ w.take ℓ ∈ U * V∗) ∧
      w ∉ U * V^ω := by
  let U : Language (Fin 2) := 1
  let V : Language (Fin 2) := { x | ∃ m : ℕ, x = (1 : Fin 2) :: List.replicate m 0 }
  let w : Cslib.ωSequence (Fin 2) := ⟨fun n => if n = 0 then (1 : Fin 2) else 0⟩
  refine ⟨U, V, w, ?_, ?_⟩
  · intro k
    refine ⟨k + 1, by omega, ?_⟩
    have htake : w.take (k + 1) = (1 : Fin 2) :: List.replicate k 0 := by
      have hEq : w.take ((1 : Fin 2) :: List.replicate k 0).length =
          (1 : Fin 2) :: List.replicate k 0 := by
        apply (mem_cylinderOfPrefix_iff_take (x := (1 : Fin 2) :: List.replicate k 0)
          (ξ := w.get)).mp
        intro ⟨i, hi⟩
        cases i with
        | zero => simp [w]
        | succ j => simp [w]
      simpa using hEq
    rw [htake, show U * V∗ = V∗ from one_mul _]
    exact Language.mem_kstar.mpr ⟨[(1 : Fin 2) :: List.replicate k 0], by simp,
      fun y hy => by simp only [List.mem_singleton] at hy; exact ⟨k, hy⟩⟩
  · intro hw
    rw [Cslib.ωLanguage.hmul_seq_prop] at hw
    obtain ⟨k, hk1, hkw⟩ := hw
    have hk0 : k = 0 := by
      have hnil : w.take k = [] := hk1
      have hlen : (w.take k).length = 0 := by simp [hnil]
      have htake_len : ∀ (n : ℕ) (s : Cslib.ωSequence (Fin 2)), (s.take n).length = n := by
        intro n
        induction n with
        | zero => intro s; simp [Cslib.ωSequence.take]
        | succ n ih => intro s; simp [Cslib.ωSequence.take, ih]
      rw [htake_len] at hlen
      exact hlen
    subst hk0
    have hdrop0 : w.drop 0 = w := by
      cases w
      rfl
    rw [hdrop0] at hkw
    rw [Cslib.ωLanguage.omegaPow_seq_prop] at hkw
    obtain ⟨f, hmono, h0, hf⟩ := hkw
    have hpos : 0 < f 1 := by
      have := hmono (show 0 < 1 by omega)
      omega
    obtain ⟨m, hm⟩ := hf 1
    have hget0 : (w.extract (f 1) (f 2))[0]'(by rw [hm]; simp) = 1 := by
      simp [hm]
    have hval : (w.extract (f 1) (f 2))[0]'(by rw [hm]; simp) = w (f 1) := by
      have hlen : 0 < f 2 - f 1 := by
        have := hmono (show 1 < 2 by omega)
        omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
      have hex : w.extract (f 1) (f 2) =
          w (f 1) :: (w.drop (f 1)).tail.take d := by
        change (w.drop (f 1)).take (f 2 - f 1) = _
        rw [hd]
        simp [Cslib.ωSequence.take, Cslib.ωSequence.drop]
      simp [hex]
    rw [hval] at hget0
    have h0' : w (f 1) = 0 := by
      simp [w, hpos.ne']
    rw [h0'] at hget0
    exact absurd hget0 (by decide)

/-! ### Theorem 2.3 (`thm:recurrent`) and Corollary 2.4 (`cor:markovrecurr`) -/

/-- **Theorem 2.3** (`thm:recurrent`, `main.tex:488-491`, cf. Norris Thm. 1.5.6): in a finite-state
Markov chain, every state `i` belonging to a closed communicating class `C` is recurrent. -/
theorem thm_recurrent {S : Type*} [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {i₀ i : S}
    (hclosed : κ.IsClosedSet (κ.communicatingClass i₀))
    (hi : i ∈ κ.communicatingClass i₀) :
    κ.IsRecurrent i := by
  have hs : MeasurableSet (κ.communicatingClass i₀) := κ.measurableSet_communicatingClass i₀
  have : IsMarkovKernel (κ.subtype hs) :=
    (κ.isMarkovKernel_subtype_iff_isClosedSet hs).mpr hclosed
  have : ProbabilityTheory.Kernel.IsIrreducible Measure.count (κ.subtype hs) :=
    κ.isIrreducible_subtype_communicatingClass i₀
  exact (κ.isRecurrent_subtype_iff hs ⟨i, hi⟩).mp
    (Kernel.isRecurrent_of_finite (κ := κ.subtype hs) ⟨i, hi⟩)

/-- Equivalent infinitely-often visits formulation of Theorem 2.3 (`main.tex:476-479`). -/
theorem ae_infinite_visits_of_closed_class {S : Type*} [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ] {i₀ i : S}
    (hclosed : κ.IsClosedSet (κ.communicatingClass i₀))
    (hi : i ∈ κ.communicatingClass i₀) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac i) κ, {t : ℕ | ω t = i}.Infinite := by
  have hrec := thm_recurrent κ hclosed hi
  exact Kernel.ae_infinite_setOf_eq_markovChainLaw_dirac κ ((κ.isRecurrent_iff).mp hrec)

/-- **Corollary 2.4** (`cor:markovrecurr`, `main.tex:492-497`, almost-sure form): if `C` is a
closed communicating class of a finite-state Markov chain and `i ∈ C`, then almost surely every
trajectory that ever enters `C` visits `i` infinitely often. -/
theorem cor_markovrecurr_ae {S : Type*} [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) [IsFiniteMeasure ν] {i₀ i : S}
    (hclosed : κ.IsClosedSet (κ.communicatingClass i₀))
    (hi : i ∈ κ.communicatingClass i₀) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      (∃ t : ℕ, ω t ∈ κ.communicatingClass i₀) → {t : ℕ | ω t = i}.Infinite := by
  have hrec_i : κ.IsRecurrent i := thm_recurrent κ hclosed hi
  have hhit_inf : ∀ᵐ ω ∂markovChainLaw ν κ,
      hittingAfter (fun n ω => ω n) {i} 0 ω ≠ ⊤ → {t : ℕ | ω t = i}.Infinite :=
    Measure.ae_infinite_setOf_eq_of_hittingAfter_ne_top ν κ ((κ.isRecurrent_iff).mp hrec_i)
  have henter_hit : ∀ᵐ ω ∂markovChainLaw ν κ,
      (∃ t : ℕ, ω t ∈ κ.communicatingClass i₀) → hittingAfter (fun n ω => ω n) {i} 0 ω ≠ ⊤ := by
    rw [ae_iff]
    have hsub : { ω : ℕ → S | ¬ ((∃ t : ℕ, ω t ∈ κ.communicatingClass i₀) →
          hittingAfter (fun n ω => ω n) {i} 0 ω ≠ ⊤) } ⊆
        ⋃ (s : ℕ) (j : κ.communicatingClass i₀),
          { ω : ℕ → S | ω s = j.1 ∧ ∀ k : ℕ, ω (s + k) ≠ i } := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_imp, not_not] at hω
      obtain ⟨⟨s, hsC⟩, htop⟩ := hω
      rw [hittingAfter_eq_top_iff] at htop
      refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨⟨ω s, hsC⟩, rfl, fun k => ?_⟩⟩
      simpa using htop (s + k) (Nat.zero_le _)
    refine measure_mono_null hsub (measure_iUnion_null fun s => measure_iUnion_null fun j => ?_)
    let P := markovChainLaw ν κ
    let A : Set (Fin (s + 1) → S) := { w | w (Fin.last s) = j.1 }
    have hA : MeasurableSet A := .of_discrete
    let B : Set (ℕ → S) := { η : ℕ → S | ∀ k : ℕ, η k ≠ i }
    have hB : MeasurableSet B := by
      have hEq : B = ⋂ k : ℕ, (fun η : ℕ → S => η k) ⁻¹' ({i}ᶜ) := by
        ext η; simp [B]
      rw [hEq]
      exact MeasurableSet.iInter fun k =>
        MeasurableSet.of_discrete.preimage (measurable_pi_apply k)
    have hpreA : (fun (x : ℕ → S) (r : Fin (s + 1)) => x r.1) ⁻¹' A = { ω : ℕ → S | ω s = j.1 } :=
      rfl
    have hEvent : { ω : ℕ → S | ω s = j.1 ∧ ∀ k : ℕ, ω (s + k) ≠ i } =
        ((shift S)^[s] ⁻¹' B) ∩ { ω : ℕ → S | ω s = j.1 } := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, B, shift_iterate_apply]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun k => by simpa [Nat.add_comm] using h2 k, h1⟩
      · rintro ⟨h2, h1⟩
        exact ⟨h1, fun k => by simpa [Nat.add_comm] using h2 k⟩
    rw [hEvent, ← Measure.restrict_apply (hB.preimage (measurable_shift_iterate s)),
      ← Measure.map_apply (measurable_shift_iterate s) hB, ← hpreA,
      Measure.markovChainLaw_restrict_map_shift_iterate ν κ s hA, Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hB (Kernel.aemeasurable _)]
    have hzero_j : κ.markovChainKernel j.1 B = 0 := by
      rw [Kernel.markovChainKernel_apply]
      have hrec_j : κ.IsRecurrent j.1 := thm_recurrent κ hclosed j.2
      have hcomm_ji : κ.Communicates j.1 i :=
        ((κ.mem_communicatingClass_iff i₀ j.1).mp j.2).symm.trans
          ((κ.mem_communicatingClass_iff i₀ i).mp hi)
      have hae := hrec_j.ae_hittingAfter_ne_top ((κ.communicates_def j.1 i).mp hcomm_ji).1
      rw [ae_iff] at hae
      have hBsub : B ⊆ { η : ℕ → S | ¬ hittingAfter (fun n η => η n) {i} 0 η ≠ ⊤ } := by
        intro η hη
        simp only [Set.mem_ofPred_eq, not_not, hittingAfter_eq_top_iff]
        intro k _
        exact hη k
      exact measure_mono_null hBsub hae
    let μ₀ : Measure S := (P.restrict ((fun x (r : Fin (s + 1)) => x r.1) ⁻¹' A)).map
      (fun x => x s)
    change ∫⁻ y, κ.markovChainKernel y B ∂μ₀ = 0
    refine lintegral_eq_zero_iff (Kernel.measurable_coe _ hB) |>.mpr ?_
    change ∀ᵐ y ∂μ₀, κ.markovChainKernel y B = 0
    rw [ae_iff]
    have hsupp : { y : S | ¬ κ.markovChainKernel y B = 0 } ⊆ ({j.1} : Set S)ᶜ := by
      intro y hy hyj
      rw [Set.mem_singleton_iff] at hyj
      exact hy (hyj ▸ hzero_j)
    refine measure_mono_null hsupp ?_
    rw [Measure.map_apply (measurable_pi_apply s) .of_discrete,
      Measure.restrict_apply (MeasurableSet.of_discrete.preimage (measurable_pi_apply s))]
    have hemp : (fun x : ℕ → S => x s) ⁻¹' ({j.1}ᶜ) ∩
        (fun x (r : Fin (s + 1)) => x r.1) ⁻¹' A = ∅ := by
      ext x
      simp [A]
    rw [hemp, measure_empty]
  filter_upwards [henter_hit, hhit_inf] with ω h1 h2 hC
  exact h2 (h1 hC)

/-- **Corollary 2.4** (`cor:markovrecurr`, `main.tex:492-497`, conditional probability form):
if `C` is a closed communicating class and `i ∈ C`, then conditional on entering `C` (when that
event has positive probability), `i` is visited infinitely often with conditional probability
`1`. -/
theorem cor_markovrecurr {S : Type*} [Finite S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S) [IsProbabilityMeasure ν]
    {i₀ i : S} (hclosed : κ.IsClosedSet (κ.communicatingClass i₀))
    (hi : i ∈ κ.communicatingClass i₀)
    (hpos : markovChainLaw ν κ { ω : ℕ → S | ∃ t : ℕ, ω t ∈ κ.communicatingClass i₀ } ≠ 0) :
    (markovChainLaw ν κ)[{ ω : ℕ → S | {t : ℕ | ω t = i}.Infinite } |
      { ω : ℕ → S | ∃ t : ℕ, ω t ∈ κ.communicatingClass i₀ }] = 1 := by
  let P := markovChainLaw ν κ
  let E : Set (ℕ → S) := { ω | ∃ t : ℕ, ω t ∈ κ.communicatingClass i₀ }
  let F : Set (ℕ → S) := { ω | {t : ℕ | ω t = i}.Infinite }
  have hE_meas : MeasurableSet E := by
    have hEq : E = ⋃ t : ℕ, (fun ω : ℕ → S => ω t) ⁻¹' κ.communicatingClass i₀ := by
      ext ω; simp [E]
    rw [hEq]
    exact MeasurableSet.iUnion fun t =>
      MeasurableSet.of_discrete.preimage (measurable_pi_apply t)
  have hdiff : P (E \ F) = 0 := by
    have hae := cor_markovrecurr_ae κ ν hclosed hi
    rw [ae_iff] at hae
    have hsub : E \ F ⊆ { ω | ¬ ((∃ t : ℕ, ω t ∈ κ.communicatingClass i₀) →
        {t : ℕ | ω t = i}.Infinite) } := by
      rintro ω ⟨hE, hF⟩ h
      exact hF (h hE)
    exact measure_mono_null hsub hae
  have hinter : P (E ∩ F) = P E := by
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    have hcov : E ⊆ (E ∩ F) ∪ (E \ F) := fun ω hω => by
      by_cases hF : ω ∈ F
      · exact Or.inl ⟨hω, hF⟩
      · exact Or.inr ⟨hω, hF⟩
    calc
      P E ≤ P ((E ∩ F) ∪ (E \ F)) := measure_mono hcov
      _ ≤ P (E ∩ F) + P (E \ F) := measure_union_le _ _
      _ = P (E ∩ F) := by rw [hdiff, add_zero]
  rw [ProbabilityTheory.cond_apply hE_meas, hinter,
    ENNReal.inv_mul_cancel hpos (measure_ne_top P E)]

end Papers.arxiv_2507_03465
