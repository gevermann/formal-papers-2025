/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Amorino, Arnaud Gloter,
   "Factorization by extremal privacy mechanisms: new insights into efficiency",
   arXiv:2507.21769 (v2), https://arxiv.org/abs/2507.21769v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21769.Defs
public import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
public import Mathlib.Analysis.Convex.Extreme
import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Discrete Factorization Lemma and Fisher Information Data-Processing Chain

Formalization of the discrete factorization lemma (`lem : factorisation cas fini`) and the
associated Fisher information data-processing chain (`eq: fact on Fisher`) from Amorino and Gloter,
*Factorization by extremal privacy mechanisms: new insights into efficiency* (`arXiv:2507.21769v2`):

1. **Hyperrectangle `[1, exp α]^d` and Minkowski–Carathéodory representation**: compactness and
   convexity of `discreteHyperrect d α`, characterization of its extreme points as the staircase
   pattern columns `Set.range (staircaseVec d α)`, equality with the convex hull of staircase
   patterns (`discreteHyperrect_eq_convexHull_staircaseVec`), and explicit nonnegative convex
   weights (`exists_weights_of_mem_discreteHyperrect`).
2. **Discrete factorization lemma (`lem : factorisation cas fini`)**: automatic nonnegativity of
   `α` for any discrete `α`-LDP mechanism on a nonempty finite input space
   (`IsDiscreteAlphaLDP.nonneg_alpha`), followed by the exact decomposition `q = compKernel q₁ q₂`
   into an extremal `α`-LDP mechanism `q₁ x β = ω β * r_β(x)` with sub-probability weights
   `exp (-α) ≤ ∑ β, ω β ≤ 1` and a discrete Markov post-processing kernel `q₂`, stated both on
   `Fin d` (`discrete_factorization_fin`) and on any `[Fintype 𝒳] [Nonempty 𝒳]`
   (`discrete_factorization`).
3. **Kernel composition associativity and Fisher DPI (`eq: fact on Fisher`)**: associativity of
   discrete kernel composition (`discrete_compKernel_assoc`), compatibility with
   `ProbabilityTheory.Kernel` composition (`discreteKernelToKernel_compKernel`,
   `bind_discreteKernelToKernel_compKernel`), and the resulting Fisher information inequality
   `fisherInfo (q ∘ P) θ₀ ≤ fisherInfo (q₁ ∘ P) θ₀` via `HasScoreAt.fisherInfo_comp_le`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_21769.IsDiscreteAlphaLDP.nonneg_alpha`
- `Papers.arxiv_2507_21769.discreteHyperrect`,
  `Papers.arxiv_2507_21769.extremePoints_discreteHyperrect`,
  `Papers.arxiv_2507_21769.discreteHyperrect_eq_convexHull_staircaseVec`,
  `Papers.arxiv_2507_21769.exists_weights_of_mem_discreteHyperrect`
- `Papers.arxiv_2507_21769.discrete_factorization_fin`,
  `Papers.arxiv_2507_21769.discrete_factorization`
- `Papers.arxiv_2507_21769.discrete_compKernel_assoc`,
  `Papers.arxiv_2507_21769.discreteKernelToKernel_compKernel`,
  `Papers.arxiv_2507_21769.bind_discreteKernelToKernel_compKernel`,
  `Papers.arxiv_2507_21769.fisherInfo_compKernel_eq`,
  `Papers.arxiv_2507_21769.fisherInfo_compKernel_le`,
  `Papers.arxiv_2507_21769.toReal_fisherInfo_compKernel_le`

## Source correspondence

Corresponds to `FactorizationFisher.tex`:
- Subsection 3.1, Lemma `\ref{lem : factorisation cas fini}` (`L663–741`) and remarks (`L743–762`),
  including `\eqref{eq : qxz convex hull}` (`L702`), `\eqref{eq: def omega beta 4.5}` (`L705`),
  `\eqref{eq: constraint factorisation 4.55}` (`L709`), `\eqref{eq: cond q1 4.6}` (`L713`),
  `\eqref{eq: mass omega beta}` (`L722`), and `\eqref{eq: 4.75}` (`L735`).
- Subsection 3.2, `\eqref{eq: fact on Fisher}` (`L840–847`).
-/

public section

namespace Papers.arxiv_2507_21769

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators Topology Papers.arxiv_2507_21769

/-! ### Nonnegativity of `α` and the Staircase Hyperrectangle `[1, exp α]^d` -/

section DiscreteHyperrectangle

/-- For any discrete `α`-LDP mechanism on a nonempty finite input space `𝒳`, `0 ≤ α` follows
automatically from row-sum normalization and `q x z ≤ exp α * q x z`. -/
theorem IsDiscreteAlphaLDP.nonneg_alpha {𝒳 𝒵 : Type*} [Nonempty 𝒳] [Fintype 𝒵]
    {q : 𝒳 → 𝒵 → ℝ} {α : ℝ} (hq : IsDiscreteAlphaLDP q α) : 0 ≤ α := by
  obtain ⟨x⟩ := ‹Nonempty 𝒳›
  have hsum : ∑ z : 𝒵, q x z = 1 := hq.sum_eq_one x
  have hpos_ex : ∃ z : 𝒵, 0 < q x z := by
    by_contra hle
    push Not at hle
    have hsum_le : ∑ z : 𝒵, q x z ≤ 0 := Finset.sum_nonpos fun z _ ↦ hle z
    linarith
  obtain ⟨z, hz⟩ := hpos_ex
  have hmul : q x z ≤ Real.exp α * q x z := hq.le_exp_mul x x z
  have hexp : 1 ≤ Real.exp α := by
    calc (1 : ℝ) = q x z / q x z := (div_self hz.ne').symm
      _ ≤ (Real.exp α * q x z) / q x z := div_le_div_of_nonneg_right hmul hz.le
      _ = Real.exp α := mul_div_cancel_right₀ _ hz.ne'
  exact Real.one_le_exp_iff.mp hexp

/-- The discrete hyperrectangle `[1, exp α]^d ⊆ ℝ^d` (`L628`, `L679-681`). -/
noncomputable def discreteHyperrect (d : ℕ) (α : ℝ) : Set (Fin d → ℝ) :=
  { v | ∀ j : Fin d, v j ∈ Set.Icc 1 (Real.exp α) }

/-- Definitional equality for `discreteHyperrect`. -/
lemma discreteHyperrect_def (d : ℕ) (α : ℝ) :
    discreteHyperrect d α = { v | ∀ j : Fin d, v j ∈ Set.Icc 1 (Real.exp α) } := by
  rfl

/-- Coordinatewise membership characterization for `discreteHyperrect`. -/
@[simp]
lemma mem_discreteHyperrect_iff {d : ℕ} {α : ℝ} {v : Fin d → ℝ} :
    v ∈ discreteHyperrect d α ↔ ∀ j : Fin d, 1 ≤ v j ∧ v j ≤ Real.exp α := by
  rfl

private lemma discreteHyperrect_eq_univ_pi (d : ℕ) (α : ℝ) :
    discreteHyperrect d α = Set.univ.pi (fun _ : Fin d ↦ Set.Icc 1 (Real.exp α)) := by
  ext v
  simp only [mem_discreteHyperrect_iff, Set.mem_univ_pi, Set.mem_Icc]

/-- The hyperrectangle `[1, exp α]^d` is compact in `Fin d → ℝ`. -/
theorem isCompact_discreteHyperrect (d : ℕ) (α : ℝ) : IsCompact (discreteHyperrect d α) := by
  rw [discreteHyperrect_eq_univ_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The hyperrectangle `[1, exp α]^d` is convex in `Fin d → ℝ`. -/
theorem convex_discreteHyperrect (d : ℕ) (α : ℝ) : Convex ℝ (discreteHyperrect d α) := by
  rw [discreteHyperrect_eq_univ_pi]
  exact convex_pi fun _ _ ↦ convex_Icc 1 (Real.exp α)

/-- For `0 ≤ α`, the extreme points of `[1, exp α]^d` are precisely the staircase pattern
columns `staircaseVec d α β` (`L628`). -/
theorem extremePoints_discreteHyperrect {d : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    (discreteHyperrect d α).extremePoints ℝ = Set.range (staircaseVec d α) := by
  rw [discreteHyperrect_eq_univ_pi, extremePoints_pi]
  simp_rw [Set.extremePoints_Icc (Real.one_le_exp hα)]
  ext v
  constructor
  · intro hv
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_const] at hv
    let S : Set (Fin d) := { j : Fin d | v j = Real.exp α }
    obtain ⟨β, hβ⟩ := (staircasePosSet_bijective d).2 S
    refine ⟨β, funext fun j ↦ ?_⟩
    rw [staircaseVec_def]
    by_cases hj : j ∈ S
    · have hj_pos : j ∈ staircasePosSet d β := by rwa [hβ]
      have hbit : dyadicBit d β j = true := mem_staircasePosSet.mp hj_pos
      simp only [hbit, ↓reduceIte]
      exact hj.symm
    · have hj_not : j ∉ staircasePosSet d β := by rwa [hβ]
      have hbit : dyadicBit d β j = false := by
        cases hb : dyadicBit d β j with
        | false => rfl
        | true => exact absurd (mem_staircasePosSet.mpr hb) hj_not
      simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      exact ((hv j).resolve_right hj).symm
  · rintro ⟨β, rfl⟩ j _
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using staircaseVec_mem_pair d α β j

/-- Minkowski–Carathéodory theorem for `[1, exp α]^d`: for `0 ≤ α`, `discreteHyperrect d α` equals
the convex hull of the staircase pattern columns `Set.range (staircaseVec d α)` (`L681-685`). -/
theorem discreteHyperrect_eq_convexHull_staircaseVec (d : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    discreteHyperrect d α = convexHull ℝ (Set.range (staircaseVec d α)) := by
  rw [← extremePoints_discreteHyperrect hα]
  exact ((isCompact_discreteHyperrect d α).convexHull_extremePoints
    (convex_discreteHyperrect d α)).symm

/-- Every vector `v ∈ [1, exp α]^d` (`0 ≤ α`) is a convex combination of the staircase pattern
columns `staircaseVec d α β` (`L681-688`). -/
theorem exists_weights_of_mem_discreteHyperrect {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {v : Fin d → ℝ} (hv : v ∈ discreteHyperrect d α) :
    ∃ c : Fin (2 ^ d) → ℝ,
      (∀ β, 0 ≤ c β) ∧ ∑ β, c β = 1 ∧ ∀ j, v j = ∑ β, c β * staircaseVec d α β j := by
  rw [discreteHyperrect_eq_convexHull_staircaseVec d hα] at hv
  obtain ⟨ι, hι, w, z, hw_nn, hw_sum, hz_mem, hz_sum⟩ :=
    mem_convexHull_iff_exists_fintype.mp hv
  let g : ι → Fin (2 ^ d) := fun i ↦ Classical.choose (hz_mem i)
  have hg : ∀ i, staircaseVec d α (g i) = z i := fun i ↦ Classical.choose_spec (hz_mem i)
  let c : Fin (2 ^ d) → ℝ := fun β ↦ ∑ i : ι, if g i = β then w i else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · intro β
    exact Finset.sum_nonneg fun i _ ↦ by
      split_ifs
      · exact hw_nn i
      · exact le_rfl
  · calc ∑ β : Fin (2 ^ d), c β
        = ∑ β : Fin (2 ^ d), ∑ i : ι, (if g i = β then w i else 0) := rfl
      _ = ∑ i : ι, ∑ β : Fin (2 ^ d), (if g i = β then w i else 0) := Finset.sum_comm
      _ = ∑ i : ι, w i := Finset.sum_congr rfl fun i _ ↦ by simp
      _ = 1 := hw_sum
  · intro j
    have hv_j : v j = (∑ i : ι, w i • z i) j := congrFun hz_sum.symm j
    rw [hv_j]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i : ι, w i * z i j
        = ∑ i : ι, ∑ β : Fin (2 ^ d), (if g i = β then w i * staircaseVec d α β j else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [hg i]
      _ = ∑ β : Fin (2 ^ d), ∑ i : ι, (if g i = β then w i * staircaseVec d α β j else 0) :=
          Finset.sum_comm
      _ = ∑ β : Fin (2 ^ d), c β * staircaseVec d α β j := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp

end DiscreteHyperrectangle

/-! ### Discrete Factorization Lemma (`lem : factorisation cas fini`) -/

section DiscreteFactorization

private noncomputable def discreteMinMass {d : ℕ} [NeZero d] {𝒵 : Type*}
    (q : Fin d → 𝒵 → ℝ) (z : 𝒵) : ℝ :=
  Finset.univ.inf' ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩ (fun x : Fin d ↦ q x z)

private noncomputable def discreteNormRatio {d : ℕ} [NeZero d] {𝒵 : Type*}
    (q : Fin d → 𝒵 → ℝ) (z : 𝒵) (x : Fin d) : ℝ :=
  if 0 < discreteMinMass q z then q x z / discreteMinMass q z else 1

private lemma discreteMinMass_le {d : ℕ} [NeZero d] {𝒵 : Type*}
    (q : Fin d → 𝒵 → ℝ) (x : Fin d) (z : 𝒵) :
    discreteMinMass q z ≤ q x z :=
  Finset.inf'_le _ (Finset.mem_univ x)

private lemma discreteMinMass_nonneg {d : ℕ} [NeZero d] {𝒵 : Type*} [Fintype 𝒵]
    {q : Fin d → 𝒵 → ℝ} {α : ℝ} (hq : IsDiscreteAlphaLDP q α) (z : 𝒵) :
    0 ≤ discreteMinMass q z :=
  Finset.le_inf' _ _ fun x _ ↦ hq.nonneg x z

private lemma exists_eq_discreteMinMass {d : ℕ} [NeZero d] {𝒵 : Type*}
    (q : Fin d → 𝒵 → ℝ) (z : 𝒵) :
    ∃ x₀ : Fin d, q x₀ z = discreteMinMass q z := by
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf'
    ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩ (fun x : Fin d ↦ q x z)
  exact ⟨x₀, hx₀.symm⟩

private lemma mul_discreteNormRatio_eq {d : ℕ} [NeZero d] {𝒵 : Type*} [Fintype 𝒵]
    {q : Fin d → 𝒵 → ℝ} {α : ℝ} (hq : IsDiscreteAlphaLDP q α) (x : Fin d) (z : 𝒵) :
    discreteMinMass q z * discreteNormRatio q z x = q x z := by
  rw [discreteNormRatio]
  split_ifs with hpos
  · exact mul_div_cancel₀ _ hpos.ne'
  · have hm0 : discreteMinMass q z = 0 :=
      le_antisymm (le_of_not_gt hpos) (discreteMinMass_nonneg hq z)
    obtain ⟨x₀, hx₀⟩ := exists_eq_discreteMinMass q z
    have hqx₀ : q x₀ z = 0 := hx₀.trans hm0
    rw [hm0, zero_mul, hq.eq_zero_of_eq_zero hqx₀ x]

private lemma discreteNormRatio_mem_discreteHyperrect {d : ℕ} [NeZero d] {𝒵 : Type*} [Fintype 𝒵]
    {q : Fin d → 𝒵 → ℝ} {α : ℝ} (hq : IsDiscreteAlphaLDP q α) (z : 𝒵) :
    discreteNormRatio q z ∈ discreteHyperrect d α := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have hα : 0 ≤ α := hq.nonneg_alpha
  intro j
  rw [discreteNormRatio]
  split_ifs with hpos
  · refine ⟨?_, ?_⟩
    · exact (one_le_div hpos).mpr (discreteMinMass_le q j z)
    · obtain ⟨x₀, hx₀⟩ := exists_eq_discreteMinMass q z
      have hle : q j z ≤ Real.exp α * discreteMinMass q z := by
        simpa [hx₀] using hq.le_exp_mul j x₀ z
      exact (div_le_iff₀ hpos).mpr hle
  · exact ⟨le_rfl, Real.one_le_exp hα⟩

/-- **Discrete Factorization Lemma (`lem : factorisation cas fini`, `Fin d` form)**:
every discrete `α`-LDP mechanism `q : Fin d → 𝒵 → ℝ` (`d ≥ 1`) factors as `compKernel q₁ q₂ = q`,
where `q₁` is an extremal `α`-LDP mechanism `q₁ x β = ω β * staircaseVec d α β x`, `ω` is a
sub-probability distribution with `exp (-α) ≤ ∑ β, ω β ≤ 1`, and `q₂` is a discrete Markov
kernel (`L663-741`). -/
theorem discrete_factorization_fin {d : ℕ} [NeZero d] {𝒵 : Type*} [Fintype 𝒵]
    {q : Fin d → 𝒵 → ℝ} {α : ℝ} (hq : IsDiscreteAlphaLDP q α) :
    ∃ (ω : Fin (2 ^ d) → ℝ) (q₁ : Fin d → Fin (2 ^ d) → ℝ) (q₂ : Fin (2 ^ d) → 𝒵 → ℝ),
      IsDiscreteAlphaLDP q₁ α ∧
      IsDiscreteExtremal q₁ α ∧
      IsDiscreteMarkovKernel q₂ ∧
      compKernel q₁ q₂ = q ∧
      ((∀ β, 0 ≤ ω β) ∧ Real.exp (-α) ≤ ∑ β, ω β ∧ ∑ β, ω β ≤ 1) ∧
      (∀ x β, q₁ x β = ω β * staircaseVec d α β x) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have : Nonempty 𝒵 := hq.nonempty_codomain
  have hα : 0 ≤ α := hq.nonneg_alpha
  have hweights : ∀ z : 𝒵, ∃ c : Fin (2 ^ d) → ℝ,
      (∀ β, 0 ≤ c β) ∧ ∑ β, c β = 1 ∧
        ∀ x, discreteNormRatio q z x = ∑ β, c β * staircaseVec d α β x :=
    fun z ↦ exists_weights_of_mem_discreteHyperrect hα
      (discreteNormRatio_mem_discreteHyperrect hq z)
  let c : 𝒵 → Fin (2 ^ d) → ℝ := fun z ↦ Classical.choose (hweights z)
  have hc_nn : ∀ z β, 0 ≤ c z β := fun z ↦ (Classical.choose_spec (hweights z)).1
  have hc_eq : ∀ z x, discreteNormRatio q z x = ∑ β, c z β * staircaseVec d α β x :=
    fun z ↦ (Classical.choose_spec (hweights z)).2.2
  have hq_repr : ∀ x z, q x z = ∑ β, (discreteMinMass q z * c z β) * staircaseVec d α β x := by
    intro x z
    calc q x z = discreteMinMass q z * discreteNormRatio q z x :=
          (mul_discreteNormRatio_eq hq x z).symm
      _ = discreteMinMass q z * ∑ β, c z β * staircaseVec d α β x := by rw [hc_eq z x]
      _ = ∑ β, (discreteMinMass q z * c z β) * staircaseVec d α β x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          ring
  let ω : Fin (2 ^ d) → ℝ := fun β ↦ ∑ z : 𝒵, discreteMinMass q z * c z β
  have hω_nn : ∀ β, 0 ≤ ω β := fun β ↦
    Finset.sum_nonneg fun z _ ↦ mul_nonneg (discreteMinMass_nonneg hq z) (hc_nn z β)
  let q₁ : Fin d → Fin (2 ^ d) → ℝ := fun x β ↦ ω β * staircaseVec d α β x
  have hq₁_sum : ∀ x : Fin d, ∑ β : Fin (2 ^ d), q₁ x β = 1 := fun x ↦ by
    calc ∑ β : Fin (2 ^ d), q₁ x β
        = ∑ β : Fin (2 ^ d), (∑ z : 𝒵, discreteMinMass q z * c z β) * staircaseVec d α β x := rfl
      _ = ∑ β : Fin (2 ^ d), ∑ z : 𝒵, (discreteMinMass q z * c z β) * staircaseVec d α β x := by
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_mul _ _ _
      _ = ∑ z : 𝒵, ∑ β : Fin (2 ^ d), (discreteMinMass q z * c z β) * staircaseVec d α β x :=
          Finset.sum_comm
      _ = ∑ z : 𝒵, q x z := Finset.sum_congr rfl fun z _ ↦ (hq_repr x z).symm
      _ = 1 := hq.sum_eq_one x
  have hq₁_markov : IsDiscreteMarkovKernel q₁ := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x β ↦ ?_, hq₁_sum⟩
    have hvec_nn : 0 ≤ staircaseVec d α β x := by
      linarith [(staircaseVec_mem_Icc hα β x).1]
    exact mul_nonneg (hω_nn β) hvec_nn
  have hq₁_ldp : IsDiscreteAlphaLDP q₁ α := by
    refine ⟨hq₁_markov, fun x x' β ↦ ?_⟩
    have hx_le : staircaseVec d α β x ≤ Real.exp α := (staircaseVec_mem_Icc hα β x).2
    have hx'_ge : 1 ≤ staircaseVec d α β x' := (staircaseVec_mem_Icc hα β x').1
    have hvec_le : staircaseVec d α β x ≤ Real.exp α * staircaseVec d α β x' := by
      calc staircaseVec d α β x ≤ Real.exp α := hx_le
        _ = Real.exp α * 1 := (mul_one _).symm
        _ ≤ Real.exp α * staircaseVec d α β x' :=
            mul_le_mul_of_nonneg_left hx'_ge (Real.exp_pos α).le
    calc q₁ x β = ω β * staircaseVec d α β x := rfl
      _ ≤ ω β * (Real.exp α * staircaseVec d α β x') :=
          mul_le_mul_of_nonneg_left hvec_le (hω_nn β)
      _ = Real.exp α * q₁ x' β := by dsimp only [q₁]; ring
  have hq₁_ext : IsDiscreteExtremal q₁ α := isDiscreteExtremal_of_mul_staircaseVec hω_nn
  have hω_mass : Real.exp (-α) ≤ ∑ β, ω β ∧ ∑ β, ω β ≤ 1 := by
    let x₀ : Fin d := ⟨0, NeZero.pos d⟩
    have hsum₀ : ∑ β : Fin (2 ^ d), ω β * staircaseVec d α β x₀ = 1 := hq₁_sum x₀
    have hlower : Real.exp (-α) ≤ ∑ β, ω β := by
      have h1 : 1 ≤ (∑ β : Fin (2 ^ d), ω β) * Real.exp α := by
        calc (1 : ℝ) = ∑ β : Fin (2 ^ d), ω β * staircaseVec d α β x₀ := hsum₀.symm
          _ ≤ ∑ β : Fin (2 ^ d), ω β * Real.exp α :=
              Finset.sum_le_sum fun β _ ↦
                mul_le_mul_of_nonneg_left (staircaseVec_mem_Icc hα β x₀).2 (hω_nn β)
          _ = (∑ β : Fin (2 ^ d), ω β) * Real.exp α := (Finset.sum_mul _ _ _).symm
      calc Real.exp (-α) = 1 * Real.exp (-α) := (one_mul _).symm
        _ ≤ ((∑ β : Fin (2 ^ d), ω β) * Real.exp α) * Real.exp (-α) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-α)).le
        _ = (∑ β : Fin (2 ^ d), ω β) * (Real.exp α * Real.exp (-α)) := mul_assoc _ _ _
        _ = ∑ β : Fin (2 ^ d), ω β := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hupper : ∑ β, ω β ≤ 1 := by
      calc ∑ β : Fin (2 ^ d), ω β = ∑ β : Fin (2 ^ d), ω β * 1 := by simp
        _ ≤ ∑ β : Fin (2 ^ d), ω β * staircaseVec d α β x₀ :=
            Finset.sum_le_sum fun β _ ↦
              mul_le_mul_of_nonneg_left (staircaseVec_mem_Icc hα β x₀).1 (hω_nn β)
        _ = 1 := hsum₀
    exact ⟨hlower, hupper⟩
  let q₂ : Fin (2 ^ d) → 𝒵 → ℝ :=
    fun β z ↦ if 0 < ω β then discreteMinMass q z * c z β / ω β else (Fintype.card 𝒵 : ℝ)⁻¹
  have hq₂_markov : IsDiscreteMarkovKernel q₂ := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun β z ↦ ?_, fun β ↦ ?_⟩
    · dsimp only [q₂]
      split_ifs
      · exact div_nonneg (mul_nonneg (discreteMinMass_nonneg hq z) (hc_nn z β)) (hω_nn β)
      · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · dsimp only [q₂]
      split_ifs with hpos
      · calc ∑ z : 𝒵, discreteMinMass q z * c z β / ω β
            = (∑ z : 𝒵, discreteMinMass q z * c z β) / ω β := (Finset.sum_div _ _ _).symm
          _ = ω β / ω β := rfl
          _ = 1 := div_self hpos.ne'
      · have hcard : (Fintype.card 𝒵 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp [hcard]
  have hmul_q₂ : ∀ β z, ω β * q₂ β z = discreteMinMass q z * c z β := by
    intro β z
    dsimp only [q₂]
    split_ifs with hpos
    · exact mul_div_cancel₀ _ hpos.ne'
    · have hω0 : ω β = 0 := le_antisymm (le_of_not_gt hpos) (hω_nn β)
      have hterm0 : discreteMinMass q z * c z β = 0 := by
        have hsum_zero : ∑ z' : 𝒵, discreteMinMass q z' * c z' β = 0 := hω0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦
          mul_nonneg (discreteMinMass_nonneg hq z') (hc_nn z' β)).mp hsum_zero z
          (Finset.mem_univ z)
      rw [hω0, zero_mul, hterm0]
  have hcomp : compKernel q₁ q₂ = q := by
    funext x z
    rw [compKernel_apply]
    calc ∑ β : Fin (2 ^ d), q₁ x β * q₂ β z
        = ∑ β : Fin (2 ^ d), (ω β * q₂ β z) * staircaseVec d α β x := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          dsimp only [q₁]
          ring
      _ = ∑ β : Fin (2 ^ d), (discreteMinMass q z * c z β) * staircaseVec d α β x := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [hmul_q₂ β z]
      _ = q x z := (hq_repr x z).symm
  exact ⟨ω, q₁, q₂, hq₁_ldp, hq₁_ext, hq₂_markov, hcomp, ⟨hω_nn, hω_mass⟩, fun _ _ ↦ rfl⟩

/-- **Discrete Factorization Lemma (`lem : factorisation cas fini`, general finite type)**:
every discrete `α`-LDP mechanism `q : 𝒳 → 𝒵 → ℝ` on a nonempty finite space `𝒳` factors as
`compKernel q₁ q₂ = q`, where `q₁` is an extremal `α`-LDP mechanism with representation
`q₁ x β = ω β * staircaseVec (Fintype.card 𝒳) α β (Fintype.equivFin 𝒳 x)`, `ω` satisfies
`exp (-α) ≤ ∑ β, ω β ≤ 1`, and `q₂` is a discrete Markov kernel (`L663-741`). -/
theorem discrete_factorization {𝒳 𝒵 : Type*} [Fintype 𝒳] [Nonempty 𝒳] [Fintype 𝒵]
    {q : 𝒳 → 𝒵 → ℝ} {α : ℝ} (hq : IsDiscreteAlphaLDP q α) :
    ∃ (ω : Fin (2 ^ Fintype.card 𝒳) → ℝ)
      (q₁ : 𝒳 → Fin (2 ^ Fintype.card 𝒳) → ℝ)
      (q₂ : Fin (2 ^ Fintype.card 𝒳) → 𝒵 → ℝ),
      IsDiscreteAlphaLDP q₁ α ∧
      IsDiscreteExtremal q₁ α ∧
      IsDiscreteMarkovKernel q₂ ∧
      compKernel q₁ q₂ = q ∧
      ((∀ β, 0 ≤ ω β) ∧ Real.exp (-α) ≤ ∑ β, ω β ∧ ∑ β, ω β ≤ 1) ∧
      (∀ x β, q₁ x β = ω β * staircaseVec (Fintype.card 𝒳) α β (Fintype.equivFin 𝒳 x)) := by
  let d := Fintype.card 𝒳
  have : NeZero d := ⟨Fintype.card_ne_zero⟩
  let e : 𝒳 ≃ Fin d := Fintype.equivFin 𝒳
  let q' : Fin d → 𝒵 → ℝ := fun j z ↦ q (e.symm j) z
  have hq' : IsDiscreteAlphaLDP q' α :=
    ⟨fun j ↦ hq.1 (e.symm j), fun j j' z ↦ hq.le_exp_mul (e.symm j) (e.symm j') z⟩
  obtain ⟨ω, q₁', q₂, hq₁'_ldp, hq₁'_ext, hq₂_markov, hcomp', hω_props, hrepr'⟩ :=
    discrete_factorization_fin hq'
  let q₁ : 𝒳 → Fin (2 ^ d) → ℝ := fun x β ↦ q₁' (e x) β
  have hq₁_ldp : IsDiscreteAlphaLDP q₁ α :=
    ⟨fun x ↦ hq₁'_ldp.1 (e x), fun x x' β ↦ hq₁'_ldp.le_exp_mul (e x) (e x') β⟩
  have hq₁_ext : IsDiscreteExtremal q₁ α := by
    intro β x x'
    rcases hq₁'_ext β (e x) (e x') with h0 | hpos
    · left
      intro u
      exact h0 (e u)
    · right
      exact hpos
  have hcomp : compKernel q₁ q₂ = q := by
    funext x z
    calc compKernel q₁ q₂ x z = compKernel q₁' q₂ (e x) z := by
          simp only [compKernel_apply, q₁]
      _ = q' (e x) z := congrFun (congrFun hcomp' (e x)) z
      _ = q x z := by simp [q']
  exact ⟨ω, q₁, q₂, hq₁_ldp, hq₁_ext, hq₂_markov, hcomp, hω_props, fun x β ↦ hrepr' (e x) β⟩

end DiscreteFactorization

/-! ### Kernel Composition Associativity and Fisher Data-Processing (`eq: fact on Fisher`) -/

section DiscreteFisherDPI

/-- Algebraic associativity of discrete Markov kernel composition (`compKernel`). -/
theorem discrete_compKernel_assoc {𝒳 𝒵 𝒲 𝒴 : Type*} [Fintype 𝒵] [Fintype 𝒲]
    (q₁ : 𝒳 → 𝒵 → ℝ) (q₂ : 𝒵 → 𝒲 → ℝ) (q₃ : 𝒲 → 𝒴 → ℝ) :
    compKernel (compKernel q₁ q₂) q₃ = compKernel q₁ (compKernel q₂ q₃) := by
  funext x y
  simp only [compKernel_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- `discreteKernelToKernel` intertwines discrete kernel composition `compKernel` with
`ProbabilityTheory.Kernel.comp`. -/
theorem discreteKernelToKernel_compKernel {𝒳 𝒵 𝒲 : Type*}
    [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [Fintype 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [Fintype 𝒲] [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    {q₁ : 𝒳 → 𝒵 → ℝ} {q₂ : 𝒵 → 𝒲 → ℝ} {q : 𝒳 → 𝒲 → ℝ}
    (hq₁ : IsDiscreteMarkovKernel q₁) (hq₂ : IsDiscreteMarkovKernel q₂)
    (hq : IsDiscreteMarkovKernel q) (hcomp : compKernel q₁ q₂ = q) :
    discreteKernelToKernel hq = discreteKernelToKernel hq₂ ∘ₖ discreteKernelToKernel hq₁ := by
  have := Fintype.ofFinite 𝒳
  refine Kernel.ext fun x ↦ ?_
  rw [Kernel.comp_apply, discreteKernelToKernel_apply, discreteKernelToKernel_apply,
    bind_discreteKernelToKernel_eq (hq₁.nonneg x) hq₂]
  have hfun : (fun w ↦ ∑ z : 𝒵, q₁ x z * q₂ z w) = q x := by
    funext w
    rw [← compKernel_apply q₁ q₂ x w, hcomp]
  rw [hfun]

/-- Associativity of pushing a measure `P₀` through a factored discrete channel
`q = compKernel q₁ q₂` (`(q₂ ∘ q₁) ∘ P₀ = q₂ ∘ (q₁ ∘ P₀)`). -/
theorem bind_discreteKernelToKernel_compKernel {𝒳 𝒵 𝒲 : Type*}
    [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [Fintype 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [Fintype 𝒲] [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    {q₁ : 𝒳 → 𝒵 → ℝ} {q₂ : 𝒵 → 𝒲 → ℝ} {q : 𝒳 → 𝒲 → ℝ}
    (hq₁ : IsDiscreteMarkovKernel q₁) (hq₂ : IsDiscreteMarkovKernel q₂)
    (hq : IsDiscreteMarkovKernel q) (hcomp : compKernel q₁ q₂ = q) (P₀ : Measure 𝒳) :
    discreteKernelToKernel hq ∘ₘ P₀ =
      discreteKernelToKernel hq₂ ∘ₘ (discreteKernelToKernel hq₁ ∘ₘ P₀) := by
  rw [discreteKernelToKernel_compKernel hq₁ hq₂ hq hcomp]
  have hcoe : (⇑(discreteKernelToKernel hq₂ ∘ₖ discreteKernelToKernel hq₁) : 𝒳 → Measure 𝒲) =
      fun x ↦ discreteKernelToKernel hq₂ ∘ₘ discreteKernelToKernel hq₁ x :=
    funext (Kernel.comp_apply (discreteKernelToKernel hq₂) (discreteKernelToKernel hq₁))
  rw [hcoe]
  exact (Measure.bind_bind (discreteKernelToKernel hq₁).aemeasurable
    (discreteKernelToKernel hq₂).aemeasurable).symm

/-- Equality of Fisher information for `q ∘ P` and `q₂ ∘ (q₁ ∘ P)` when `q = compKernel q₁ q₂`
(`eq: fact on Fisher`, L855–861). -/
theorem fisherInfo_compKernel_eq {𝒳 𝒵 𝒲 : Type*}
    [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [Fintype 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [Fintype 𝒲] [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    {q₁ : 𝒳 → 𝒵 → ℝ} {q₂ : 𝒵 → 𝒲 → ℝ} {q : 𝒳 → 𝒲 → ℝ}
    (hq₁ : IsDiscreteMarkovKernel q₁) (hq₂ : IsDiscreteMarkovKernel q₂)
    (hq : IsDiscreteMarkovKernel q) (hcomp : compKernel q₁ q₂ = q)
    (P : ℝ → Measure 𝒳) (θ₀ : ℝ) :
    fisherInfo (fun t ↦ discreteKernelToKernel hq ∘ₘ P t) θ₀ =
      fisherInfo (fun t ↦ discreteKernelToKernel hq₂ ∘ₘ (discreteKernelToKernel hq₁ ∘ₘ P t)) θ₀ :=
  fisherInfo_congr_nhds (Eventually.of_forall fun t ↦
    bind_discreteKernelToKernel_compKernel hq₁ hq₂ hq hcomp (P t))

private lemma fisherInfo_comp_bind_le_aux' {𝒳 𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (K₁ : Kernel 𝒳 𝒵) (K₂ : Kernel 𝒵 𝒲) [IsMarkovKernel K₂]
    {P : ℝ → Measure 𝒳} {P' : ℝ → Measure 𝒲} {θ₀ : ℝ}
    (h_eq : P' = fun t ↦ K₂ ∘ₘ (K₁ ∘ₘ P t))
    {u₁ : Lp ℝ 2 (K₁ ∘ₘ P θ₀)} (hP₁ : HasScoreAt (fun t ↦ K₁ ∘ₘ P t) θ₀ u₁)
    {ucomp : Lp ℝ 2 (P' θ₀)} (hPcomp : HasScoreAt P' θ₀ ucomp) :
    fisherInfo P' θ₀ ≤ fisherInfo (fun t ↦ K₁ ∘ₘ P t) θ₀ := by
  subst h_eq
  exact hP₁.fisherInfo_comp_le hPcomp

private lemma fisherInfo_comp_bind_le_aux {𝒳 𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    (K : Kernel 𝒳 𝒲) (K₁ : Kernel 𝒳 𝒵) (K₂ : Kernel 𝒵 𝒲) [IsMarkovKernel K₂]
    {P : ℝ → Measure 𝒳} {θ₀ : ℝ}
    (heq : ∀ t, K ∘ₘ P t = K₂ ∘ₘ (K₁ ∘ₘ P t))
    {u₁ : Lp ℝ 2 (K₁ ∘ₘ P θ₀)} (hP₁ : HasScoreAt (fun t ↦ K₁ ∘ₘ P t) θ₀ u₁)
    {ucomp : Lp ℝ 2 (K ∘ₘ P θ₀)} (hPcomp : HasScoreAt (fun t ↦ K ∘ₘ P t) θ₀ ucomp) :
    fisherInfo (fun t ↦ K ∘ₘ P t) θ₀ ≤ fisherInfo (fun t ↦ K₁ ∘ₘ P t) θ₀ :=
  fisherInfo_comp_bind_le_aux' K₁ K₂ (funext heq) hP₁ hPcomp

/-- **Fisher Information Data-Processing Chain for Factored Channels (`eq: fact on Fisher`)**:
for a factored discrete Markov channel `compKernel q₁ q₂ = q`, if the intermediate privatized model
`q₁ ∘ P` and the full privatized model `q ∘ P` admit parametric scores at `θ₀`, then
`fisherInfo (q ∘ P) θ₀ ≤ fisherInfo (q₁ ∘ P) θ₀` (`L855-861`). -/
theorem fisherInfo_compKernel_le {𝒳 𝒵 𝒲 : Type*}
    [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [Fintype 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [Fintype 𝒲] [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    {q₁ : 𝒳 → 𝒵 → ℝ} {q₂ : 𝒵 → 𝒲 → ℝ} {q : 𝒳 → 𝒲 → ℝ}
    (hq₁ : IsDiscreteMarkovKernel q₁) (hq₂ : IsDiscreteMarkovKernel q₂)
    (hq : IsDiscreteMarkovKernel q) (hcomp : compKernel q₁ q₂ = q)
    {P : ℝ → Measure 𝒳} {θ₀ : ℝ}
    {u₁ : Lp ℝ 2 (discreteKernelToKernel hq₁ ∘ₘ P θ₀)}
    (hP₁ : HasScoreAt (fun t ↦ discreteKernelToKernel hq₁ ∘ₘ P t) θ₀ u₁)
    {ucomp : Lp ℝ 2 (discreteKernelToKernel hq ∘ₘ P θ₀)}
    (hPcomp : HasScoreAt (fun t ↦ discreteKernelToKernel hq ∘ₘ P t) θ₀ ucomp) :
    fisherInfo (fun t ↦ discreteKernelToKernel hq ∘ₘ P t) θ₀ ≤
      fisherInfo (fun t ↦ discreteKernelToKernel hq₁ ∘ₘ P t) θ₀ :=
  fisherInfo_comp_bind_le_aux (discreteKernelToKernel hq) (discreteKernelToKernel hq₁)
    (discreteKernelToKernel hq₂)
    (fun t ↦ bind_discreteKernelToKernel_compKernel hq₁ hq₂ hq hcomp (P t)) hP₁ hPcomp

/-- Real-valued version of the Fisher information data-processing inequality
`(fisherInfo (q ∘ P) θ₀).toReal ≤ (fisherInfo (q₁ ∘ P) θ₀).toReal` (`eq: fact on Fisher`,
L855–861). -/
theorem toReal_fisherInfo_compKernel_le {𝒳 𝒵 𝒲 : Type*}
    [Finite 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [Fintype 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [Fintype 𝒲] [MeasurableSpace 𝒲] [MeasurableSingletonClass 𝒲]
    {q₁ : 𝒳 → 𝒵 → ℝ} {q₂ : 𝒵 → 𝒲 → ℝ} {q : 𝒳 → 𝒲 → ℝ}
    (hq₁ : IsDiscreteMarkovKernel q₁) (hq₂ : IsDiscreteMarkovKernel q₂)
    (hq : IsDiscreteMarkovKernel q) (hcomp : compKernel q₁ q₂ = q)
    {P : ℝ → Measure 𝒳} {θ₀ : ℝ}
    {u₁ : Lp ℝ 2 (discreteKernelToKernel hq₁ ∘ₘ P θ₀)}
    (hP₁ : HasScoreAt (fun t ↦ discreteKernelToKernel hq₁ ∘ₘ P t) θ₀ u₁)
    {ucomp : Lp ℝ 2 (discreteKernelToKernel hq ∘ₘ P θ₀)}
    (hPcomp : HasScoreAt (fun t ↦ discreteKernelToKernel hq ∘ₘ P t) θ₀ ucomp) :
    (fisherInfo (fun t ↦ discreteKernelToKernel hq ∘ₘ P t) θ₀).toReal ≤
      (fisherInfo (fun t ↦ discreteKernelToKernel hq₁ ∘ₘ P t) θ₀).toReal :=
  ENNReal.toReal_mono hP₁.fisherInfo_ne_top
    (fisherInfo_compKernel_le hq₁ hq₂ hq hcomp hP₁ hPcomp)

end DiscreteFisherDPI

end Papers.arxiv_2507_21769
