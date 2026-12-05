module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mateusz Kula, "Center of distances and Bernstein sets",
arXiv:2502.06404 (2025-02-10), https://arxiv.org/abs/2502.06404. Original paper
copyright (c) 2025 Mateusz Kula, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
Papers/arxiv_2502_06404/README.md. -/

public import Papers.arxiv_2502_06404.CenterOfDistances
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Surjectivity of the Center of Distances Operator on `ℝ`

This module proves that the `ℚ`-linear span of any subset `S ⊆ ℝ` of cardinality `< 𝔠` has
cardinality `< 𝔠`, develops reusable `ℚ`-span avoidance lemmas for binary-tree leaf sums, and
formalizes the positive answer to Filipczak's question: for every `A ⊆ [0, ∞)` with `0 ∈ A`,
there exists `X ⊆ ℝ` with `Metric.centerOfDistances X = A`.

## Main declarations

- `Real.card_submodule_span_rat_lt_continuum`: if `#S < 𝔠` for `S : Set ℝ`, then
  `#(Submodule.span ℚ S : Set ℝ) < 𝔠`.
- `Real.exists_notMem_span_rat_of_card_lt`: any `S : Set ℝ` with `#S < 𝔠` has a real number
  outside `Submodule.span ℚ S`.
- `Real.exists_mem_notMem_span_rat_of_card_eq`: any `F : Set ℝ` of cardinality `𝔠` meets the
  complement of `Submodule.span ℚ S` whenever `#S < 𝔠`.
- `Real.eq_zero_of_smul_mem_span_rat`, `Real.sum_pair_decomp_mem_span`: `ℚ`-linear span
  elimination lemmas for finite leaf sums.
- `Real.exists_centerOfDistances_eq`: for any `A ⊆ Set.Ici (0 : ℝ)` with `0 ∈ A`, there exists
  `X : Set ℝ` such that `Metric.centerOfDistances X = A`.

## Source correspondence

- `main.tex` (`arXiv:2502.06404`, dated 2025-02-10):
  - Section 3: `Real.exists_centerOfDistances_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Real

open Set Cardinal

section SpanCardinality

/-- If `S : Set ℝ` has cardinality strictly less than `𝔠`, then its `ℚ`-linear span also has
cardinality strictly less than `𝔠`. -/
theorem card_submodule_span_rat_lt_continuum {S : Set ℝ} (hS : #S < 𝔠) :
    #(Submodule.span ℚ S : Set ℝ) < 𝔠 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · rw [Submodule.span_empty]
    have hbot : ((⊥ : Submodule ℚ ℝ) : Set ℝ) = {0} := by
      ext x
      simp
    rw [hbot, Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum
  · have : Nonempty S := hSne.to_subtype
    let f : (S →₀ ℚ) → (Submodule.span ℚ S : Set ℝ) := fun c ↦
      ⟨c.sum fun i a ↦ a • i.1, Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span i.2)⟩
    have hf : Function.Surjective f := by
      rintro ⟨x, hx⟩
      have hx' : x ∈ Submodule.span ℚ (Set.range (Subtype.val : S → ℝ)) := by
        simpa using hx
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx'
      exact ⟨c, Subtype.ext hc⟩
    have hle : #(Submodule.span ℚ S : Set ℝ) ≤ #(S →₀ ℚ) :=
      Cardinal.mk_le_of_surjective hf
    have hfin : #(S →₀ ℚ) = max #S #ℚ :=
      Cardinal.mk_finsupp_of_infinite' _ _
    have hq : #ℚ < 𝔠 :=
      (Cardinal.mk_le_aleph0 (α := ℚ)).trans_lt Cardinal.aleph0_lt_continuum
    exact hle.trans_lt (hfin ▸ max_lt hS hq)

/-- Every subset `S ⊆ ℝ` of cardinality `< 𝔠` fails to span `ℝ` over `ℚ`. -/
theorem exists_notMem_span_rat_of_card_lt {S : Set ℝ} (hS : #S < 𝔠) :
    ∃ x : ℝ, x ∉ (Submodule.span ℚ S : Set ℝ) := by
  by_contra h
  push Not at h
  have huniv : (Submodule.span ℚ S : Set ℝ) = Set.univ := Set.eq_univ_of_forall h
  have hcard : #(Submodule.span ℚ S : Set ℝ) = 𝔠 := by
    rw [huniv, Cardinal.mk_univ, Cardinal.mk_real]
  exact (card_submodule_span_rat_lt_continuum hS).ne hcard

/-- Any subset `F ⊆ ℝ` of cardinality `𝔠` contains an element outside `Submodule.span ℚ S`
whenever `#S < 𝔠`. -/
theorem exists_mem_notMem_span_rat_of_card_eq {F S : Set ℝ} (hF : #F = 𝔠) (hS : #S < 𝔠) :
    ∃ x ∈ F, x ∉ (Submodule.span ℚ S : Set ℝ) := by
  by_contra h
  push Not at h
  have hsub : F ⊆ (Submodule.span ℚ S : Set ℝ) := h
  have hle : 𝔠 ≤ #(Submodule.span ℚ S : Set ℝ) :=
    hF ▸ Cardinal.mk_le_mk_of_subset hsub
  exact not_lt_of_ge hle (card_submodule_span_rat_lt_continuum hS)

end SpanCardinality

section SpanElimination

/-- If `z ∉ V` for a `ℚ`-submodule `V` of `ℝ` and `(c : ℚ) • z ∈ V`, then `c = 0`. -/
theorem eq_zero_of_smul_mem_span_rat {V : Submodule ℚ ℝ} {z : ℝ} (hz : z ∉ (V : Set ℝ))
    {c : ℚ} (hc : c • z ∈ V) : c = 0 := by
  by_contra hc0
  apply hz
  have hinv : c⁻¹ • (c • z) ∈ V := V.smul_mem c⁻¹ hc
  rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hinv

/-- Decomposition of a paired finite sum along boolean predicates `p₀, p₁ : ι → Prop` relative to
a distinguished vector `z : ℝ` and a `ℚ`-submodule `V` of `ℝ`. -/
theorem sum_pair_decomp_mem_span {ι : Type*} [Fintype ι] {V : Submodule ℚ ℝ} {z : ℝ}
    (u₀ u₁ : ι → ℝ) (p₀ p₁ : ι → Prop)
    (h₀ : ∀ s : ι, (p₀ s → u₀ s - z ∈ V) ∧ (¬ p₀ s → u₀ s ∈ V))
    (h₁ : ∀ s : ι, (p₁ s → u₁ s - z ∈ V) ∧ (¬ p₁ s → u₁ s ∈ V)) :
    ∃ k : ℕ, k ≤ 2 * Fintype.card ι ∧
      (k = 0 ↔ ∀ s : ι, ¬ p₀ s ∧ ¬ p₁ s) ∧
      (k = 2 * Fintype.card ι ↔ ∀ s : ι, p₀ s ∧ p₁ s) ∧
      (∑ s : ι, (u₀ s + u₁ s)) - (k : ℚ) • z ∈ V := by
  classical
  let k₀ : ℕ := ∑ s : ι, if p₀ s then 1 else 0
  let k₁ : ℕ := ∑ s : ι, if p₁ s then 1 else 0
  refine ⟨k₀ + k₁, ?_, ?_, ?_, ?_⟩
  · have hk₀ : k₀ ≤ Fintype.card ι := by
      calc
        k₀ ≤ ∑ _s : ι, 1 := Finset.sum_le_sum fun s _ ↦ by split_ifs <;> omega
        _ = Fintype.card ι := by simp
    have hk₁ : k₁ ≤ Fintype.card ι := by
      calc
        k₁ ≤ ∑ _s : ι, 1 := Finset.sum_le_sum fun s _ ↦ by split_ifs <;> omega
        _ = Fintype.card ι := by simp
    omega
  · simp only [k₀, k₁, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.mem_univ,
      true_implies]
    constructor
    · rintro ⟨h0, h1⟩ s
      exact ⟨fun hp ↦ by simpa [hp] using h0 s, fun hp ↦ by simpa [hp] using h1 s⟩
    · intro h
      exact ⟨fun s ↦ by simp [(h s).1], fun s ↦ by simp [(h s).2]⟩
  · constructor
    · intro hk
      have hk₀ : k₀ ≤ Fintype.card ι := by
        calc
          k₀ ≤ ∑ _s : ι, 1 := Finset.sum_le_sum fun s _ ↦ by split_ifs <;> omega
          _ = Fintype.card ι := by simp
      have hk₁ : k₁ ≤ Fintype.card ι := by
        calc
          k₁ ≤ ∑ _s : ι, 1 := Finset.sum_le_sum fun s _ ↦ by split_ifs <;> omega
          _ = Fintype.card ι := by simp
      have h0eq : k₀ = Fintype.card ι := by omega
      have h1eq : k₁ = Fintype.card ι := by omega
      have h0all : ∀ s : ι, p₀ s := by
        by_contra hnot
        push Not at hnot
        obtain ⟨s₀, hs₀⟩ := hnot
        have hlt : k₀ < ∑ _s : ι, 1 := by
          refine Finset.sum_lt_sum (fun s _ ↦ by split_ifs <;> omega) ?_
          exact ⟨s₀, Finset.mem_univ _, by simp [hs₀]⟩
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hlt
        omega
      have h1all : ∀ s : ι, p₁ s := by
        by_contra hnot
        push Not at hnot
        obtain ⟨s₁, hs₁⟩ := hnot
        have hlt : k₁ < ∑ _s : ι, 1 := by
          refine Finset.sum_lt_sum (fun s _ ↦ by split_ifs <;> omega) ?_
          exact ⟨s₁, Finset.mem_univ _, by simp [hs₁]⟩
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hlt
        omega
      exact fun s ↦ ⟨h0all s, h1all s⟩
    · intro h
      have hk₀ : k₀ = Fintype.card ι := by
        simp [k₀, fun s ↦ (h s).1]
      have hk₁ : k₁ = Fintype.card ι := by
        simp [k₁, fun s ↦ (h s).2]
      omega
  · let r₀ : ι → ℝ := fun s ↦ if p₀ s then u₀ s - z else u₀ s
    let r₁ : ι → ℝ := fun s ↦ if p₁ s then u₁ s - z else u₁ s
    have hr₀ : ∀ s : ι, r₀ s ∈ V := fun s ↦ by
      dsimp [r₀]
      split_ifs with hs
      · exact (h₀ s).1 hs
      · exact (h₀ s).2 hs
    have hr₁ : ∀ s : ι, r₁ s ∈ V := fun s ↦ by
      dsimp [r₁]
      split_ifs with hs
      · exact (h₁ s).1 hs
      · exact (h₁ s).2 hs
    have hdecomp : (∑ s : ι, (u₀ s + u₁ s)) - ((k₀ + k₁ : ℕ) : ℚ) • z =
        ∑ s : ι, (r₀ s + r₁ s) := by
      have hpt : ∀ s : ι, u₀ s + u₁ s =
          (((if p₀ s then (1 : ℕ) else 0) + (if p₁ s then (1 : ℕ) else 0) : ℕ) : ℚ) • z +
            (r₀ s + r₁ s) := by
        intro s
        dsimp [r₀, r₁]
        split_ifs <;> simp [Rat.smul_def] <;> ring
      calc
        (∑ s : ι, (u₀ s + u₁ s)) - ((k₀ + k₁ : ℕ) : ℚ) • z
            = (∑ s : ι, ((((if p₀ s then (1 : ℕ) else 0) +
                (if p₁ s then (1 : ℕ) else 0) : ℕ) : ℚ) • z + (r₀ s + r₁ s))) -
              ((k₀ + k₁ : ℕ) : ℚ) • z := by
          refine congrArg (· - ((k₀ + k₁ : ℕ) : ℚ) • z) (Finset.sum_congr rfl fun s _ ↦ hpt s)
        _ = (∑ s : ι, (((if p₀ s then (1 : ℕ) else 0) +
                (if p₁ s then (1 : ℕ) else 0) : ℕ) : ℚ) • z) +
              (∑ s : ι, (r₀ s + r₁ s)) - ((k₀ + k₁ : ℕ) : ℚ) • z := by
          rw [Finset.sum_add_distrib]
        _ = ((k₀ + k₁ : ℕ) : ℚ) • z + (∑ s : ι, (r₀ s + r₁ s)) - ((k₀ + k₁ : ℕ) : ℚ) • z := by
          congr 2
          simp only [Rat.smul_def, ← Finset.sum_mul]
          congr 1
          push_cast [k₀, k₁]
          rw [Finset.sum_add_distrib]
        _ = ∑ s : ι, (r₀ s + r₁ s) := by ring
    rw [hdecomp]
    exact V.sum_mem fun s _ ↦ V.add_mem (hr₀ s) (hr₁ s)

end SpanElimination

section Surjectivity

private lemma card_Iic_lt_continuum {ι : Type} [LinearOrder ι]
    (hcard : ∀ α : ι, #{β : ι // β < α} < 𝔠) (α : ι) :
    #{β : ι // β ≤ α} < 𝔠 := by
  have hsub : Set.Iic α ⊆ Set.Iio α ∪ {α} := fun _ hβ ↦ lt_or_eq_of_le hβ
  have hle1 : #(Set.Iic α : Set ι) ≤ #(Set.Iio α : Set ι) + 1 :=
    (Cardinal.mk_le_mk_of_subset hsub).trans
      ((Cardinal.mk_union_le _ _).trans_eq (by rw [Cardinal.mk_singleton]))
  exact hle1.trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum (hcard α)
    (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum))

private noncomputable def survStep {ι : Type} [LinearOrder ι]
    (hcard : ∀ α : ι, #{β : ι // β < α} < 𝔠)
    (b : ι → ℝ) (α : ι) (prev : ∀ β : ι, β < α → ℝ) : ℝ :=
  let S : Set ℝ :=
    Set.range (fun β : {β : ι // β ≤ α} ↦ b β.1) ∪
      Set.range (fun β : {β : ι // β < α} ↦ prev β.1 β.2)
  have hS_le : #S < 𝔠 := by
    calc
      #S ≤ #(Set.range (fun β : {β : ι // β ≤ α} ↦ b β.1)) +
            #(Set.range (fun β : {β : ι // β < α} ↦ prev β.1 β.2)) := Cardinal.mk_union_le _ _
      _ ≤ #{β : ι // β ≤ α} + #{β : ι // β < α} :=
        add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
      _ < 𝔠 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
        (card_Iic_lt_continuum hcard α) (hcard α)
  (exists_notMem_span_rat_of_card_lt hS_le).choose

private lemma survStep_notMem {ι : Type} [LinearOrder ι]
    (hcard : ∀ α : ι, #{β : ι // β < α} < 𝔠) (b : ι → ℝ) (α : ι) (prev : ∀ β : ι, β < α → ℝ) :
    survStep hcard b α prev ∉
      (Submodule.span ℚ (Set.range (fun β : {β : ι // β ≤ α} ↦ b β.1) ∪
        Set.range (fun β : {β : ι // β < α} ↦ prev β.1 β.2)) : Set ℝ) := by
  let S : Set ℝ :=
    Set.range (fun β : {β : ι // β ≤ α} ↦ b β.1) ∪
      Set.range (fun β : {β : ι // β < α} ↦ prev β.1 β.2)
  have hS_le : #S < 𝔠 := by
    calc
      #S ≤ #{β : ι // β ≤ α} + #{β : ι // β < α} :=
        (Cardinal.mk_union_le _ _).trans (add_le_add Cardinal.mk_range_le Cardinal.mk_range_le)
      _ < 𝔠 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
        (card_Iic_lt_continuum hcard α) (hcard α)
  exact (exists_notMem_span_rat_of_card_lt hS_le).choose_spec

private lemma surv_disjoint {ι : Type} [LinearOrder ι] {b x : ι → ℝ}
    (hb_ne_zero : ∀ α : ι, b α ≠ 0)
    (hx_avoid : ∀ α : ι, x α ∉
      (Submodule.span ℚ (Set.range (fun β : {β : ι // β ≤ α} ↦ b β.1) ∪
        Set.range (fun β : {β : ι // β < α} ↦ x β.1)) : Set ℝ)) :
    Disjoint (Set.range x) (⋃ α : ι, ({x α + b α, x α - b α} : Set ℝ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨γ, rfl⟩ hz
  rw [Set.mem_iUnion] at hz
  obtain ⟨α, hα⟩ := hz
  have hpm : x γ = x α + b α ∨ x γ = x α - b α := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hα
  rcases lt_trichotomy γ α with hlt | rfl | hgt
  · apply hx_avoid α
    have hb_in : b α ∈ Submodule.span ℚ (Set.range (fun β : {β : ι // β ≤ α} ↦ b β.1) ∪
        Set.range (fun β : {β : ι // β < α} ↦ x β.1)) :=
      Submodule.subset_span (Or.inl ⟨⟨α, le_rfl⟩, rfl⟩)
    have hxγ_in : x γ ∈ Submodule.span ℚ (Set.range (fun β : {β : ι // β ≤ α} ↦ b β.1) ∪
        Set.range (fun β : {β : ι // β < α} ↦ x β.1)) :=
      Submodule.subset_span (Or.inr ⟨⟨γ, hlt⟩, rfl⟩)
    rcases hpm with h | h
    · rw [show x α = x γ - b α by linarith]
      exact Submodule.sub_mem _ hxγ_in hb_in
    · rw [show x α = x γ + b α by linarith]
      exact Submodule.add_mem _ hxγ_in hb_in
  · rcases hpm with h | h <;> exact hb_ne_zero γ (by linarith)
  · apply hx_avoid γ
    have hb_in : b α ∈ Submodule.span ℚ (Set.range (fun β : {β : ι // β ≤ γ} ↦ b β.1) ∪
        Set.range (fun β : {β : ι // β < γ} ↦ x β.1)) :=
      Submodule.subset_span (Or.inl ⟨⟨α, hgt.le⟩, rfl⟩)
    have hxα_in : x α ∈ Submodule.span ℚ (Set.range (fun β : {β : ι // β ≤ γ} ↦ b β.1) ∪
        Set.range (fun β : {β : ι // β < γ} ↦ x β.1)) :=
      Submodule.subset_span (Or.inr ⟨⟨α, hgt⟩, rfl⟩)
    rcases hpm with h | h
    · rw [h]
      exact Submodule.add_mem _ hxα_in hb_in
    · rw [h]
      exact Submodule.sub_mem _ hxα_in hb_in

private lemma surv_mem_pair_span {ι : Type} [LinearOrder ι] (b x : ι → ℝ) (γ : ι)
    {u : ℝ} {β : ι} (hu : u ∈ ({x β + b β, x β - b β} : Set ℝ)) (hβγ : β ≤ γ) :
    let Vγ := Submodule.span ℚ (Set.range (fun δ : {δ : ι // δ ≤ γ} ↦ b δ.1) ∪
      Set.range (fun δ : {δ : ι // δ < γ} ↦ x δ.1))
    (β = γ → u - x γ ∈ Vγ) ∧ (β ≠ γ → u ∈ Vγ) := by
  intro Vγ
  have hpm : u = x β + b β ∨ u = x β - b β := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hu
  have hb_in : b β ∈ Vγ := Submodule.subset_span (Or.inl ⟨⟨β, hβγ⟩, rfl⟩)
  constructor
  · rintro rfl
    rcases hpm with rfl | rfl
    · simpa using hb_in
    · simpa using Vγ.neg_mem hb_in
  · intro hneβ
    have hx_in : x β ∈ Vγ :=
      Submodule.subset_span (Or.inr ⟨⟨β, lt_of_le_of_ne hβγ hneβ⟩, rfl⟩)
    rcases hpm with rfl | rfl
    · exact Vγ.add_mem hx_in hb_in
    · exact Vγ.sub_mem hx_in hb_in

private lemma surv_gamma_eq_alpha {ι : Type} [LinearOrder ι] {b x : ι → ℝ}
    (hx_avoid : ∀ α : ι, x α ∉
      (Submodule.span ℚ (Set.range (fun β : {β : ι // β ≤ α} ↦ b β.1) ∪
        Set.range (fun β : {β : ι // β < α} ↦ x β.1)) : Set ℝ))
    {leaves : Type} [Fintype leaves] {α : ι} {u₀ u₁ : leaves → ℝ} {α₀ α₁ : leaves → ι}
    (hα₀ : ∀ f : leaves, u₀ f ∈ ({x (α₀ f) + b (α₀ f), x (α₀ f) - b (α₀ f)} : Set ℝ))
    (hα₁ : ∀ f : leaves, u₁ f ∈ ({x (α₁ f) + b (α₁ f), x (α₁ f) - b (α₁ f)} : Set ℝ))
    (hsum_eq : (((2 * Fintype.card leaves : ℕ) : ℚ) • x α) = ∑ f : leaves, (u₀ f + u₁ f)) :
    let S_idx : Finset ι := insert α (Finset.univ.image α₀ ∪ Finset.univ.image α₁)
    S_idx.sup' ⟨α, Finset.mem_insert_self _ _⟩ id = α := by
  classical
  let S_idx : Finset ι := insert α (Finset.univ.image α₀ ∪ Finset.univ.image α₁)
  have hS_ne : S_idx.Nonempty := ⟨α, Finset.mem_insert_self _ _⟩
  let γ : ι := S_idx.sup' hS_ne id
  change γ = α
  by_contra hne
  have hαγ : α ≤ γ := Finset.le_sup' id (Finset.mem_insert_self α _)
  have hlt : α < γ := lt_of_le_of_ne hαγ (Ne.symm hne)
  have hα₀γ : ∀ f : leaves, α₀ f ≤ γ := fun f ↦
    Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ f))))
  have hα₁γ : ∀ f : leaves, α₁ f ≤ γ := fun f ↦
    Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ f))))
  let Vγ := Submodule.span ℚ (Set.range (fun β : {β : ι // β ≤ γ} ↦ b β.1) ∪
    Set.range (fun β : {β : ι // β < γ} ↦ x β.1))
  obtain ⟨k, _, hk0, _, hsub⟩ := sum_pair_decomp_mem_span u₀ u₁
    (fun f ↦ α₀ f = γ) (fun f ↦ α₁ f = γ)
    (fun f ↦ surv_mem_pair_span b x γ (hα₀ f) (hα₀γ f))
    (fun f ↦ surv_mem_pair_span b x γ (hα₁ f) (hα₁γ f))
  have hLHS : ∑ f : leaves, (u₀ f + u₁ f) ∈ Vγ := by
    rw [← hsum_eq]
    exact Vγ.smul_mem _ (Submodule.subset_span (Or.inr ⟨⟨α, hlt⟩, rfl⟩))
  have hkz : (k : ℚ) • x γ ∈ Vγ := by
    have h1 : (k : ℚ) • x γ = ∑ f : leaves, (u₀ f + u₁ f) -
        ((∑ f : leaves, (u₀ f + u₁ f)) - (k : ℚ) • x γ) := by ring
    rw [h1]
    exact Vγ.sub_mem hLHS hsub
  have hk_zero : k = 0 :=
    Nat.cast_eq_zero.mp (eq_zero_of_smul_mem_span_rat (hx_avoid γ) hkz)
  have hnone : ∀ f : leaves, α₀ f ≠ γ ∧ α₁ f ≠ γ := hk0.mp hk_zero
  obtain ⟨δ, hδ, hγδ⟩ := Finset.exists_mem_eq_sup' hS_ne id
  have hγ_mem : γ ∈ S_idx := by simpa [γ, hγδ] using hδ
  simp only [S_idx, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hγ_mem
  rcases hγ_mem with hγα | ⟨f, hf⟩ | ⟨f, hf⟩
  · exact hne hγα
  · exact (hnone f).1 hf
  · exact (hnone f).2 hf

private lemma surv_backward {ι : Type} [LinearOrder ι] {A : Set ℝ} (hA : A ⊆ Set.Ici 0)
    {b x : ι → ℝ} (hb_mem : ∀ α : ι, b α ∈ Set.Ici (0 : ℝ) \ A) (hb_pos : ∀ α : ι, 0 < b α)
    (hx_avoid : ∀ α : ι, x α ∉
      (Submodule.span ℚ (Set.range (fun β : {β : ι // β ≤ α} ↦ b β.1) ∪
        Set.range (fun β : {β : ι // β < α} ↦ x β.1)) : Set ℝ))
    (hCY : Disjoint (Set.range x) (⋃ α : ι, ({x α + b α, x α - b α} : Set ℝ)))
    {a : ℝ} (ha : a ∈ A) :
    a ∈ Metric.centerOfDistances
      ((avgOpOmega (Set.range x) (⋃ α : ι, ({x α + b α, x α - b α} : Set ℝ)))ᶜ) := by
  classical
  let C : Set ℝ := Set.range x
  let Y : Set ℝ := ⋃ α : ι, ({x α + b α, x α - b α} : Set ℝ)
  let X : Set ℝ := (avgOpOmega C Y)ᶜ
  rw [Metric.mem_centerOfDistances_real_iff]
  refine ⟨hA ha, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨z, hzX, hzplus, hzminus⟩ := hnot
  have hzplus_avg : z + a ∈ avgOpOmega C Y := by simpa [X] using hzplus
  have hzminus_avg : z - a ∈ avgOpOmega C Y := by simpa [X] using hzminus
  have hz_in_C : z ∈ C := by
    by_contra hzC
    apply hzX
    rw [← avgOp_avgOpOmega hCY, mem_avgOp_iff]
    exact ⟨⟨z + a, hzplus_avg, z - a, hzminus_avg, by ring⟩, hzC⟩
  obtain ⟨α, rfl⟩ := hz_in_C
  obtain ⟨n₀, hn₀⟩ := mem_avgOpOmega_iff.mp hzminus_avg
  obtain ⟨n₁, hn₁⟩ := mem_avgOpOmega_iff.mp hzplus_avg
  let n := max n₀ n₁
  obtain ⟨d₀, hd₀_root, hd₀_mid, hd₀_leaf, _, _⟩ :=
    exists_binaryTree_of_mem_avgOpIter hCY (avgOpIter_mono hCY (le_max_left n₀ n₁) hn₀)
  obtain ⟨d₁, hd₁_root, hd₁_mid, hd₁_leaf, hd₁_avoid, _⟩ :=
    exists_binaryTree_of_mem_avgOpIter hCY (avgOpIter_mono hCY (le_max_right n₀ n₁) hn₁)
  let leaves := Fin n → Bool
  let u₀ : leaves → ℝ := fun f ↦ d₀ ⟨List.ofFn f, (List.length_ofFn (f := f)).le⟩
  let u₁ : leaves → ℝ := fun f ↦ d₁ ⟨List.ofFn f, (List.length_ofFn (f := f)).le⟩
  have hu₀_mem : ∀ f : leaves, u₀ f ∈ Y := fun f ↦ hd₀_leaf (List.ofFn f) List.length_ofFn
  have hu₁_mem : ∀ f : leaves, u₁ f ∈ Y := fun f ↦ hd₁_leaf (List.ofFn f) List.length_ofFn
  choose α₀ hα₀ using fun f : leaves ↦ Set.mem_iUnion.mp (hu₀_mem f)
  choose α₁ hα₁ using fun f : leaves ↦ Set.mem_iUnion.mp (hu₁_mem f)
  have hsum_eq : (((2 * Fintype.card leaves : ℕ) : ℚ) • x α) = ∑ f : leaves, (u₀ f + u₁ f) := by
    have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    have h0' : (2 : ℝ) ^ n * (x α - a) = ∑ f : leaves, u₀ f := by
      rw [← hd₀_root, eq_average_sum_of_binaryTree n d₀ hd₀_mid]
      change (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n * ∑ f : leaves, u₀ f) = ∑ f : leaves, u₀ f
      field_simp
    have h1' : (2 : ℝ) ^ n * (x α + a) = ∑ f : leaves, u₁ f := by
      rw [← hd₁_root, eq_average_sum_of_binaryTree n d₁ hd₁_mid]
      change (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n * ∑ f : leaves, u₁ f) = ∑ f : leaves, u₁ f
      field_simp
    rw [Rat.smul_def, show Fintype.card leaves = 2 ^ n by simp [leaves]]
    push_cast
    rw [Finset.sum_add_distrib]
    linarith
  let S_idx : Finset ι := insert α (Finset.univ.image α₀ ∪ Finset.univ.image α₁)
  let γ : ι := S_idx.sup' ⟨α, Finset.mem_insert_self _ _⟩ id
  have hγ_eq_α : γ = α := surv_gamma_eq_alpha hx_avoid hα₀ hα₁ hsum_eq
  have hα₀γ : ∀ f : leaves, α₀ f ≤ γ := fun f ↦
    Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ f))))
  have hα₁γ : ∀ f : leaves, α₁ f ≤ γ := fun f ↦
    Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ f))))
  let Vγ := Submodule.span ℚ (Set.range (fun β : {β : ι // β ≤ γ} ↦ b β.1) ∪
    Set.range (fun β : {β : ι // β < γ} ↦ x β.1))
  obtain ⟨k, _, _, hkfull, hsub⟩ := sum_pair_decomp_mem_span u₀ u₁
    (fun f ↦ α₀ f = γ) (fun f ↦ α₁ f = γ)
    (fun f ↦ surv_mem_pair_span b x γ (hα₀ f) (hα₀γ f))
    (fun f ↦ surv_mem_pair_span b x γ (hα₁ f) (hα₁γ f))
  have hdiff_mem : (((2 * Fintype.card leaves : ℤ) - (k : ℤ)) : ℚ) • x γ ∈ Vγ := by
    have h1 : (((2 * Fintype.card leaves : ℤ) - (k : ℤ)) : ℚ) • x γ =
        (∑ f : leaves, (u₀ f + u₁ f)) - (k : ℚ) • x γ := by
      rw [← hsum_eq, hγ_eq_α]
      simp [sub_smul]
    exact h1 ▸ hsub
  have hk_eq : k = 2 * Fintype.card leaves := by
    have hcoef := eq_zero_of_smul_mem_span_rat (hx_avoid γ) hdiff_mem
    have hz : ((2 * Fintype.card leaves : ℕ) : ℚ) = (k : ℚ) := by
      simpa using sub_eq_zero.mp hcoef
    exact (Nat.cast_injective hz).symm
  have hall := hkfull.mp hk_eq
  have hd₁_pair : ∀ (s : List Bool) (hs : s.length = n),
      d₁ ⟨s, hs.le⟩ = x γ - b γ ∨ d₁ ⟨s, hs.le⟩ = x γ + b γ := by
    intro s hs
    let f : leaves := fun i ↦ s[i.1]'(hs.symm ▸ i.2)
    have hf_list : List.ofFn f = s :=
      List.ext_getElem (by simp [hs]) fun i _ _ ↦ by simp [f]
    have hmem := hα₁ f
    rw [(hall f).2] at hmem
    have hu_eq : u₁ f = d₁ ⟨s, hs.le⟩ := by dsimp [u₁]; congr 2
    rw [hu_eq] at hmem
    rcases hmem with hmem | hmem
    · exact Or.inr hmem
    · exact Or.inl (by simpa [Set.mem_singleton_iff] using hmem)
  have hxγC : x γ ∈ C := ⟨γ, rfl⟩
  have hd₁_const := binaryTree_const_of_subset_pair hxγC hd₁_mid hd₁_pair hd₁_avoid
  have hxγ_root : d₁ ⟨[], Nat.zero_le n⟩ = x γ + a := by rw [hd₁_root, hγ_eq_α]
  rcases hd₁_const with hleft | hright
  · have : x γ + a = x γ - b γ := hxγ_root.symm.trans (hleft ⟨[], Nat.zero_le n⟩)
    have : 0 < b γ := hb_pos γ
    have : 0 ≤ a := hA ha
    linarith
  · have hab : a = b γ := by
      have : x γ + a = x γ + b γ := hxγ_root.symm.trans (hright ⟨[], Nat.zero_le n⟩)
      linarith
    exact (hb_mem γ).2 (hab ▸ ha)

/-- For any subset `A ⊆ [0, ∞)` with `0 ∈ A`, there exists a subset `X ⊆ ℝ` whose center of
distances equals `A`. -/
theorem exists_centerOfDistances_eq {A : Set ℝ} (hA0 : (0 : ℝ) ∈ A) (hA : A ⊆ Set.Ici 0) :
    ∃ X : Set ℝ, Metric.centerOfDistances X = A := by
  classical
  let B : Set ℝ := Set.Ici (0 : ℝ) \ A
  let κ : Cardinal.{0} := #B
  have hκ : κ ≤ 𝔠 := (Cardinal.mk_set_le B).trans_eq Cardinal.mk_real
  let ι : Type := κ.ord.ToType
  have hι_card : #ι = κ := Cardinal.mk_ord_toType κ
  have hcard_lt : ∀ α : ι, #{β : ι // β < α} < 𝔠 := fun α ↦
    (Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_le
      (by simpa [ι] using hκ)
  obtain ⟨e⟩ := Cardinal.eq.mp hι_card
  let b : ι → ℝ := fun α ↦ (e α).1
  have hb_mem : ∀ α : ι, b α ∈ B := fun α ↦ (e α).2
  have hb_surj : ∀ r ∈ B, ∃ α : ι, b α = r := fun r hr ↦ ⟨e.symm ⟨r, hr⟩, by simp [b]⟩
  have hb_ne_zero : ∀ α : ι, b α ≠ 0 := fun α h0 ↦ (hb_mem α).2 (h0 ▸ hA0)
  have hb_pos : ∀ α : ι, 0 < b α := fun α ↦ lt_of_le_of_ne (hb_mem α).1 (hb_ne_zero α).symm
  let x : ι → ℝ := WellFoundedLT.fix (survStep hcard_lt b)
  have hx_avoid : ∀ α : ι, x α ∉
      (Submodule.span ℚ (Set.range (fun β : {β : ι // β ≤ α} ↦ b β.1) ∪
        Set.range (fun β : {β : ι // β < α} ↦ x β.1)) : Set ℝ) := fun α ↦ by
    rw [show x α = survStep hcard_lt b α (fun β _ ↦ x β) from
      WellFoundedLT.fix_eq (survStep hcard_lt b) α]
    exact survStep_notMem hcard_lt b α (fun β _ ↦ x β)
  let C : Set ℝ := Set.range x
  let Y : Set ℝ := ⋃ α : ι, ({x α + b α, x α - b α} : Set ℝ)
  let X : Set ℝ := (avgOpOmega C Y)ᶜ
  have hCY : Disjoint C Y := surv_disjoint hb_ne_zero hx_avoid
  have hCX : C ⊆ X := fun z hzC hz_avg ↦ Set.disjoint_left.mp (disjoint_avgOpOmega hCY) hzC hz_avg
  refine ⟨X, ?_⟩
  ext a
  constructor
  · intro ha
    rw [Metric.mem_centerOfDistances_real_iff] at ha
    by_contra haA
    obtain ⟨α, hα⟩ := hb_surj a ⟨ha.1, haA⟩
    have hplus : x α + a ∉ X := by
      rw [Set.notMem_compl_iff]
      exact subset_avgOpOmega C Y (Set.mem_iUnion.mpr ⟨α, by simp [hα]⟩)
    have hminus : x α - a ∉ X := by
      rw [Set.notMem_compl_iff]
      exact subset_avgOpOmega C Y (Set.mem_iUnion.mpr ⟨α, by simp [hα]⟩)
    rcases ha.2 (x α) (hCX ⟨α, rfl⟩) with h1 | h2
    · exact hplus h1
    · exact hminus h2
  · exact fun ha ↦ surv_backward hA hb_mem hb_pos hx_avoid hCY ha

end Surjectivity

end Real
