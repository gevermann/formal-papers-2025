module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "Computation as a
   Game", arXiv:2511.00058, https://arxiv.org/abs/2511.00058. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Time
public import Mathlib.Topology.MetricSpace.Basic

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Shared Complexity, Metric-Truth, and Error-Schedule Foundations (`arXiv:2511.00058`)

This module provides shared metric embeddings of Boolean truth values (`boolToReal`, `truthReal`,
`indicator_eq_true_iff`, `indicator_eq_false_iff`), vanishing and polynomially vanishing
approximation error schedules, and finite-perturbation invariance lemmas
for `Turing.MultiTapeTM.ComputableInPolyTime`, `Cslib.Complexity.P`, and `Cslib.Complexity.NP`
across all three sections of Paul Alexander Bilokon, *"Computation as a Game"* (`arXiv:2511.00058`),
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_00058

section TruthEmbedding

/-- Real embedding `Bool → ℝ` mapping `false ↦ 0` and `true ↦ 1` so decision values inherit the
standard Euclidean metric of `ℝ` with separation `1`. -/
def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

@[simp]
theorem boolToReal_false : boolToReal false = 0 := by
  rfl

@[simp]
theorem boolToReal_true : boolToReal true = 1 := by
  rfl

/-- `boolToReal` is injective. -/
theorem boolToReal_injective : Function.Injective boolToReal := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> simp only [boolToReal_false, boolToReal_true] at h
  · rfl
  · norm_num at h
  · norm_num at h
  · rfl

/-- Exact Euclidean distance between embedded Boolean values: `0` when equal and `1` when
distinct. -/
theorem dist_boolToReal (b₁ b₂ : Bool) :
    dist (boolToReal b₁) (boolToReal b₂) = if b₁ = b₂ then 0 else 1 := by
  cases b₁ <;> cases b₂ <;> simp [boolToReal, Real.dist_eq]

/-- Any two Boolean values whose embedded distance is strictly below `1` are equal. -/
theorem eq_of_dist_boolToReal_lt_one {b₁ b₂ : Bool}
    (h : dist (boolToReal b₁) (boolToReal b₂) < 1) : b₁ = b₂ := by
  rw [dist_boolToReal] at h
  split_ifs at h with heq
  · exact heq
  · linarith

/-- Characterization of `Turing.MultiTapeTM.indicator L a = true` as membership `a ∈ L`. -/
theorem indicator_eq_true_iff {α : Type*} {L : Set α} {a : α} :
    Turing.MultiTapeTM.indicator L a = true ↔ a ∈ L :=
  (Turing.MultiTapeTM.indicator_eq_iff.mp rfl a).symm

/-- Characterization of `Turing.MultiTapeTM.indicator L a = false` as non-membership `a ∉ L`. -/
theorem indicator_eq_false_iff {α : Type*} {L : Set α} {a : α} :
    Turing.MultiTapeTM.indicator L a = false ↔ a ∉ L := by
  rw [← Bool.not_eq_true, indicator_eq_true_iff]

/-- `boolToReal b` always lies in `{0, 1}`. -/
theorem boolToReal_mem_pair (b : Bool) : boolToReal b ∈ ({0, 1} : Set ℝ) := by
  cases b <;> simp [boolToReal]

/-- Real truth value `truthReal L a ∈ {0, 1}` of an instance `a : α` for a decision problem
`L : Set α`. -/
noncomputable def truthReal {α : Type*} (L : Set α) (a : α) : ℝ :=
  boolToReal (Turing.MultiTapeTM.indicator L a)

/-- Explicit representation of `truthReal L a` via `boolToReal` and `indicator`. -/
theorem truthReal_eq {α : Type*} (L : Set α) (a : α) :
    truthReal L a = boolToReal (Turing.MultiTapeTM.indicator L a) := by
  rfl

/-- `truthReal L a = 1` when `a ∈ L`. -/
theorem truthReal_of_mem {α : Type*} {L : Set α} {a : α} (ha : a ∈ L) :
    truthReal L a = 1 := by
  unfold truthReal
  rw [indicator_eq_true_iff.mpr ha, boolToReal_true]

/-- `truthReal L a = 0` when `a ∉ L`. -/
theorem truthReal_of_notMem {α : Type*} {L : Set α} {a : α} (ha : a ∉ L) :
    truthReal L a = 0 := by
  unfold truthReal
  rw [indicator_eq_false_iff.mpr ha, boolToReal_false]

end TruthEmbedding

section ErrorSchedules

/-- An approximation error schedule `ε : ℕ → ℝ` vanishes asymptotically as input length
`n → ∞` (`main.tex:85`). -/
def IsVanishingSchedule (ε : ℕ → ℝ) : Prop :=
  Filter.Tendsto ε Filter.atTop (nhds 0)

/-- Every vanishing error schedule is eventually strictly below `1`. -/
theorem IsVanishingSchedule.exists_lt_one {ε : ℕ → ℝ} (hε : IsVanishingSchedule ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ε n < 1 := by
  rw [IsVanishingSchedule, Metric.tendsto_atTop] at hε
  obtain ⟨N₀, hN₀⟩ := hε 1 zero_lt_one
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hdist := hN₀ n hn
  rw [Real.dist_eq, sub_zero] at hdist
  exact lt_of_le_of_lt (le_abs_self (ε n)) hdist

/-- The identically zero error schedule vanishes. -/
theorem isVanishingSchedule_zero : IsVanishingSchedule (fun _ ↦ 0) :=
  tendsto_const_nhds

/-- An error schedule `ε : ℕ → ℝ` vanishes polynomially (`main.tex:182`) if `0 ≤ ε n` and
`ε n ≤ C / (n + 1) ^ m` for some `C > 0` and exponent `m ≥ 1`. -/
def IsPolyVanishingSchedule (ε : ℕ → ℝ) : Prop :=
  ∃ C > 0, ∃ m : ℕ, 1 ≤ m ∧ ∀ n : ℕ, 0 ≤ ε n ∧ ε n ≤ C / ((n : ℝ) + 1) ^ m

/-- Every polynomially vanishing error schedule converges to `0` as `n → ∞`. -/
theorem IsPolyVanishingSchedule.isVanishingSchedule {ε : ℕ → ℝ}
    (hε : IsPolyVanishingSchedule ε) : IsVanishingSchedule ε := by
  rcases hε with ⟨C, hC, m, hm, hbound⟩
  rw [IsVanishingSchedule, Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / δ)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨h0, hle⟩ := hbound n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_ge_one : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hpow : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, pow_one]
    exact le_mul_of_one_le_right (le_of_lt hn1_pos) (one_le_pow₀ hn1_ge_one)
  have hgt : C / δ < ((n : ℝ) + 1) ^ m := by
    have hcast : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hdiv : C / ((n : ℝ) + 1) ^ m < δ := by
    have hpow_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ m := pow_pos hn1_pos m
    rw [div_lt_iff₀ hpow_pos]
    rw [div_lt_iff₀ hδ] at hgt
    linarith
  exact lt_of_le_of_lt hle hdiv

/-- The zero error schedule is polynomially vanishing. -/
theorem isPolyVanishingSchedule_zero : IsPolyVanishingSchedule (fun _ ↦ 0) :=
  ⟨1, zero_lt_one, 1, le_rfl, fun n ↦ ⟨le_rfl, by positivity⟩⟩

/-- The reciprocal schedule `n ↦ 1 / (n + 1)` is polynomially vanishing. -/
theorem isPolyVanishingSchedule_inv :
    IsPolyVanishingSchedule (fun n ↦ 1 / ((n : ℝ) + 1)) := by
  refine ⟨1, zero_lt_one, 1, le_rfl, fun n ↦ ⟨by positivity, ?_⟩⟩
  rw [pow_one]

end ErrorSchedules

section FinitePerturbation

/-- There are only finitely many Boolean bitstrings of length strictly less than `N₀`. -/
theorem finite_list_length_lt (N₀ : ℕ) : {l : List Bool | l.length < N₀}.Finite := by
  induction N₀ with
  | zero =>
    exact Set.finite_empty.subset (by simp)
  | succ k ih =>
    have hsub : {l : List Bool | l.length < k + 1} ⊆
        {[]} ∪ (List.cons false '' {l : List Bool | l.length < k}) ∪
          (List.cons true '' {l : List Bool | l.length < k}) := by
      intro l hl
      cases l with
      | nil =>
        left
        left
        rfl
      | cons b tail =>
        have htail : tail.length < k := Nat.lt_of_succ_lt_succ hl
        cases b
        · left
          right
          exact ⟨tail, htail, rfl⟩
        · right
          exact ⟨tail, htail, rfl⟩
    have h0 : ({([] : List Bool)} : Set (List Bool)).Finite := Set.finite_singleton []
    exact ((h0.union (ih.image _)).union (ih.image _)).subset hsub

/-- Under any injective binary encoding `enc : α ↪ List Bool`, at most finitely many elements
have encoded length strictly less than `N₀`. -/
theorem finite_encoded_length_lt {α : Type*} (enc : α ↪ List Bool) (N₀ : ℕ) :
    {a : α | (enc a).length < N₀}.Finite :=
  (finite_list_length_lt N₀).preimage enc.injective.injOn

/-- Polynomial-time computability of Boolean predicates is invariant under modifying finitely
many inputs. -/
theorem computableInPolyTime_of_finite_ne {α : Type} {enc : α ↪ List Bool}
    {f g : α → Bool}
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g enc Turing.MultiTapeTM.encBool)
    (hfin : {a : α | f a ≠ g a}.Finite) :
    Turing.MultiTapeTM.ComputableInPolyTime f enc Turing.MultiTapeTM.encBool := by
  classical
  let S : Finset α := hfin.toFinset
  let diffMask : α → Bool := fun a ↦ f a != g a
  have hout : ∀ a ∉ S, Turing.MultiTapeTM.encBool (diffMask a) =
      Turing.MultiTapeTM.encBool false := by
    intro a ha
    have hfg : f a = g a := by
      by_contra hne
      exact ha (hfin.mem_toFinset.mpr hne)
    simp [diffMask, hfg]
  let c : ℕ := Turing.MultiTapeTM.almostConstTime enc Turing.MultiTapeTM.encBool
    diffMask S (Turing.MultiTapeTM.encBool false)
  have htime : Turing.MultiTapeTM.ComputableInTimeAndSpace diffMask enc
      Turing.MultiTapeTM.encBool (fun _ ↦ c) (fun _ ↦ 0) :=
    Turing.MultiTapeTM.computableInTimeAndSpace_almostConstTime diffMask S
      (Turing.MultiTapeTM.encBool false) hout
  have hdec : Turing.MultiTapeTM.DecidableInTimeAndSpace {a : α | diffMask a = true} enc
      (fun _ ↦ c) (fun _ ↦ 0) :=
    Turing.MultiTapeTM.decidableInTimeAndSpace_iff.mpr ⟨diffMask, htime, fun _ ↦ Iff.rfl⟩
  have hpoly_c : Cslib.PolynomiallyBounded (fun _ : ℕ ↦ c) :=
    Cslib.polynomiallyBounded_iff_le.mpr ⟨c, 0, fun _ ↦ by simp⟩
  have hmemP : {a : α | diffMask a = true} ∈ Cslib.Complexity.P enc :=
    Cslib.Complexity.mem_P_of_decidableInTimeAndSpace hpoly_c hdec
  obtain ⟨d, hd_poly, hd_iff⟩ := Cslib.Complexity.mem_P.mp hmemP
  have hd_eq : d = diffMask := by
    funext a
    have hiff := hd_iff a
    cases h1 : diffMask a <;> cases h2 : d a <;> simp_all
  rw [hd_eq] at hd_poly
  have hbne : Turing.MultiTapeTM.ComputableInPolyTime (fun a ↦ g a != diffMask a) enc
      Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bne hg hd_poly
  have hfeq : (fun a ↦ g a != diffMask a) = f := by
    funext a
    dsimp [diffMask]
    cases f a <;> cases g a <;> rfl
  rwa [hfeq] at hbne

/-- Membership in `Cslib.Complexity.P enc` is preserved under finite symmetric-difference
modifications. -/
theorem mem_P_of_finite_diff {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hB : B ∈ Cslib.Complexity.P enc)
    (hfin : {a : α | ¬ (a ∈ A ↔ a ∈ B)}.Finite) :
    A ∈ Cslib.Complexity.P enc := by
  obtain ⟨g, hg_poly, hg_iff⟩ := Cslib.Complexity.mem_P.mp hB
  have hfin_ind : {a : α | Turing.MultiTapeTM.indicator A a ≠ g a}.Finite := by
    refine hfin.subset fun a hne hiff ↦ hne ?_
    have hA := (indicator_eq_true_iff (L := A) (a := a)).symm
    have hBg := hg_iff a
    cases h1 : Turing.MultiTapeTM.indicator A a <;> cases h2 : g a <;> simp_all
  have hind_poly : Turing.MultiTapeTM.ComputableInPolyTime
      (Turing.MultiTapeTM.indicator A) enc Turing.MultiTapeTM.encBool :=
    computableInPolyTime_of_finite_ne hg_poly hfin_ind
  exact Cslib.Complexity.mem_P.mpr
    ⟨Turing.MultiTapeTM.indicator A, hind_poly, fun a ↦ (indicator_eq_true_iff).symm⟩

/-- Membership in `Cslib.Complexity.P enc` is determined by inputs of length at least `N₀`. -/
theorem mem_P_of_eventually_length {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hB : B ∈ Cslib.Complexity.P enc) {N₀ : ℕ}
    (hagree : ∀ a : α, N₀ ≤ (enc a).length → (a ∈ A ↔ a ∈ B)) :
    A ∈ Cslib.Complexity.P enc := by
  refine mem_P_of_finite_diff hB ((finite_encoded_length_lt enc N₀).subset fun a hnot ↦ ?_)
  by_contra hge
  exact hnot (hagree a (Nat.le_of_not_lt hge))

/-- Membership in `Cslib.Complexity.NP enc` is preserved under finite symmetric-difference
modifications. -/
theorem mem_NP_of_finite_diff {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hB : B ∈ Cslib.Complexity.NP enc)
    (hfin : {a : α | ¬ (a ∈ A ↔ a ∈ B)}.Finite) :
    A ∈ Cslib.Complexity.NP enc := by
  obtain ⟨p, V, hV_poly, hVer⟩ := Cslib.Complexity.mem_NP.mp hB
  have hpos_fin : {a : α | Turing.MultiTapeTM.indicator (A \ B) a ≠ false}.Finite := by
    refine hfin.subset fun a hne hiff ↦ ?_
    have hne' : Turing.MultiTapeTM.indicator (A \ B) a ≠ false := hne
    have htrue : Turing.MultiTapeTM.indicator (A \ B) a = true := by
      cases hb : Turing.MultiTapeTM.indicator (A \ B) a
      · exact False.elim (hne' hb)
      · rfl
    have hmem : a ∈ A \ B := indicator_eq_true_iff.mp htrue
    exact hmem.2 (hiff.mp hmem.1)
  have hneg_fin : {a : α | Turing.MultiTapeTM.indicator (Bᶜ ∪ A) a ≠ true}.Finite := by
    refine hfin.subset fun a hne hiff ↦ ?_
    have hne' : Turing.MultiTapeTM.indicator (Bᶜ ∪ A) a ≠ true := hne
    have hfalse : Turing.MultiTapeTM.indicator (Bᶜ ∪ A) a = false := by
      cases hb : Turing.MultiTapeTM.indicator (Bᶜ ∪ A) a
      · rfl
      · exact False.elim (hne' hb)
    have hnot : a ∉ Bᶜ ∪ A := indicator_eq_false_iff.mp hfalse
    have haB : a ∈ B := by
      by_contra hnB
      exact hnot (Or.inl hnB)
    exact hnot (Or.inr (hiff.mpr haB))
  have hpos_poly : Turing.MultiTapeTM.ComputableInPolyTime
      (Turing.MultiTapeTM.indicator (A \ B)) enc Turing.MultiTapeTM.encBool :=
    computableInPolyTime_of_finite_ne (Turing.MultiTapeTM.ComputableInPolyTime.const false)
      hpos_fin
  have hneg_poly : Turing.MultiTapeTM.ComputableInPolyTime
      (Turing.MultiTapeTM.indicator (Bᶜ ∪ A)) enc Turing.MultiTapeTM.encBool :=
    computableInPolyTime_of_finite_ne (Turing.MultiTapeTM.ComputableInPolyTime.const true)
      hneg_fin
  have hfst : Turing.MultiTapeTM.ComputableInPolyTime (fun x : α × List Bool ↦ x.1)
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encBits) enc :=
    Turing.MultiTapeTM.ComputableInPolyTime.fst enc Turing.MultiTapeTM.encBits
  have hpos_pair : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : α × List Bool ↦ Turing.MultiTapeTM.indicator (A \ B) x.1)
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.comp' hpos_poly hfst
  have hneg_pair : Turing.MultiTapeTM.ComputableInPolyTime
      (fun x : α × List Bool ↦ Turing.MultiTapeTM.indicator (Bᶜ ∪ A) x.1)
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.comp' hneg_poly hfst
  let V' : α × List Bool → Bool := fun x ↦
    Turing.MultiTapeTM.indicator (A \ B) x.1 ||
      (Turing.MultiTapeTM.indicator (Bᶜ ∪ A) x.1 && V x)
  have hV'_poly : Turing.MultiTapeTM.ComputableInPolyTime V'
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encBits) Turing.MultiTapeTM.encBool :=
    Turing.MultiTapeTM.ComputableInPolyTime.bool_or' hpos_pair
      (Turing.MultiTapeTM.ComputableInPolyTime.bool_and' hneg_pair hV_poly)
  refine Cslib.Complexity.mem_NP.mpr ⟨p, V', hV'_poly, fun a ↦ ?_⟩
  constructor
  · intro haA
    by_cases haB : a ∈ B
    · obtain ⟨w, hw_len, hw_V⟩ := (hVer a).mp haB
      refine ⟨w, hw_len, ?_⟩
      have hguard : Turing.MultiTapeTM.indicator (Bᶜ ∪ A) a = true :=
        indicator_eq_true_iff.mpr (Or.inr haA)
      simp [V', hguard, hw_V]
    · refine ⟨List.replicate (p.eval (enc a).length) false, List.length_replicate, ?_⟩
      have hpos : Turing.MultiTapeTM.indicator (A \ B) a = true :=
        indicator_eq_true_iff.mpr ⟨haA, haB⟩
      simp [V', hpos]
  · rintro ⟨w, hw_len, hw_V'⟩
    dsimp [V'] at hw_V'
    rw [Bool.or_eq_true, Bool.and_eq_true] at hw_V'
    rcases hw_V' with hpos | ⟨hguard, hw_V⟩
    · exact (indicator_eq_true_iff.mp hpos).1
    · have haB : a ∈ B := (hVer a).mpr ⟨w, hw_len, hw_V⟩
      rcases indicator_eq_true_iff.mp hguard with hnB | haA
      · exact False.elim (hnB haB)
      · exact haA

/-- Membership in `Cslib.Complexity.NP enc` is determined by inputs of length at least `N₀`. -/
theorem mem_NP_of_eventually_length {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hB : B ∈ Cslib.Complexity.NP enc) {N₀ : ℕ}
    (hagree : ∀ a : α, N₀ ≤ (enc a).length → (a ∈ A ↔ a ∈ B)) :
    A ∈ Cslib.Complexity.NP enc := by
  refine mem_NP_of_finite_diff hB ((finite_encoded_length_lt enc N₀).subset fun a hnot ↦ ?_)
  by_contra hge
  exact hnot (hagree a (Nat.le_of_not_lt hge))

end FinitePerturbation

section ConcreteBenchmarkLanguage

/-- Non-degenerate benchmark language consisting of all nonempty Boolean bitstrings. -/
def nonEmptyBitsLanguage : Set (List Bool) :=
  {l : List Bool | l ≠ []}

/-- `[true]` belongs to `nonEmptyBitsLanguage`. -/
theorem single_true_mem_nonEmptyBitsLanguage : [true] ∈ nonEmptyBitsLanguage := by
  simp [nonEmptyBitsLanguage]

/-- `[]` does not belong to `nonEmptyBitsLanguage`. -/
theorem nil_notMem_nonEmptyBitsLanguage : [] ∉ nonEmptyBitsLanguage := by
  simp [nonEmptyBitsLanguage]

/-- `nonEmptyBitsLanguage` belongs to `Cslib.Complexity.P encBits`. -/
theorem nonEmptyBitsLanguage_mem_P :
    nonEmptyBitsLanguage ∈ Cslib.Complexity.P Turing.MultiTapeTM.encBits := by
  refine Cslib.Complexity.mem_P.mpr ⟨fun l ↦ decide (l ≠ []), ?_, ?_⟩
  · exact Turing.MultiTapeTM.ComputableInPolyTime.decide_ne
      Turing.MultiTapeTM.ComputableInPolyTime.id'
      (Turing.MultiTapeTM.ComputableInPolyTime.const [])
  · intro l
    simp [nonEmptyBitsLanguage]

/-- `nonEmptyBitsLanguage` belongs to `Cslib.Complexity.NP encBits`. -/
theorem nonEmptyBitsLanguage_mem_NP :
    nonEmptyBitsLanguage ∈ Cslib.Complexity.NP Turing.MultiTapeTM.encBits :=
  Cslib.Complexity.P_subset_NP nonEmptyBitsLanguage_mem_P

end ConcreteBenchmarkLanguage

end Papers.arxiv_2511_00058
