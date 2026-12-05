module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Sauermann, Zixuan Xu, "Improved lower
   bound for hypercube edge slicing", arXiv:2510.16592, https://arxiv.org/abs/2510.16592.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import PaperLib.Probability.Combinatorics.MagnitudeSpread
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2510_16592.MatrixDecomposition

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Data.Nat.Choose.Central
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Probabilistic Preliminaries for Hypercube Edge Slicing

This module formalizes the probabilistic definitions and anti-concentration inequalities from
Section 3 and Appendix A of Sauermann and Xu ("Improved lower bound for hypercube edge slicing",
`arXiv:2510.16592`) under standard Lean axioms.

## Main declarations

* `muP`: biased sign measure on `Fin n → Bool` with expectations `p i` (`|p i| ≤ 1`).
* `ContainsScales`: `s` pairwise disjoint blocks with `100`-decaying `ℓ₂`-norms down to `δ`.
* `uniformBoolCube_scale_magnitude_interval`: Paley–Zygmund interval bound
  `P(1/5 ≤ |⟨x, u⟩| ≤ 5) ≥ 1/5` for unit vectors `u`.
* `flipVec`, `exists_at_most_one_sign_flip_on_scales`: block-sign flip and uniqueness on good
  scales.
* `many_scale_anticoncentration`: bound `exp (-s / 100)` for `s ≥ 100` scales of size `10 * δ`.
* `chernoff_hoeffding`: two-sided Chernoff–Hoeffding tail bound.
* `biased_erdos_littlewood_offord`: bound `10 / √m` under `muP p` with `|p i| ≤ 1 / 2`.

## Source correspondence

* `μ_p` (`main.tex`): `muP`, `muP_def`, `instIsProbabilityMeasureMuP`,
  `muP_zero_eq_uniformBoolCubeMeasure`, `iIndepFun_bangSignVec_muP`, `integral_bangSignVec_muP`,
  `integral_dotProduct_bangSignVec_muP`.
* Scale families (`main.tex`): `ContainsScales`, `containsScales_def`, `containsScales_iff`,
  `ContainsScales.prefix_of_le`, `containsScales_of_decomp_row`,
  `exists_matrix_decomposition_containsScales`.
* Scale interval, flips, anti-concentration (`main.tex`, `appendix.tex`):
  `uniformBoolCube_scale_magnitude_interval`, `flipVec`,
  `exists_at_most_one_sign_flip_on_scales`, `many_scale_anticoncentration`, `chernoff_hoeffding`,
  `biased_erdos_littlewood_offord`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_16592

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

/-! ### Helper Lemmas on Finite Boolean Cubes -/

section Helpers

private lemma measurableSpace_pi_bool_eq_top {ι : Type*} [Finite ι] :
    (MeasurableSpace.pi : MeasurableSpace (ι → Bool)) = ⊤ :=
  eq_top_iff.mpr fun s _ ↦ Set.Countable.measurableSet (Set.to_countable s)

private lemma measurable_of_pi_bool {ι β : Type*} [Finite ι] [MeasurableSpace β]
    (f : (ι → Bool) → β) : Measurable f := by
  rw [measurableSpace_pi_bool_eq_top]; exact measurable_from_top

private lemma measureReal_eq_of_singleton_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : α, μ.real {x} = ν.real {x}) : μ = ν := by
  ext s _
  have hfin : s.Finite := Set.toFinite s
  have hU : s = ⋃ x ∈ hfin.toFinset, ({x} : Set α) := by ext x; simp
  have hdisj : (↑hfin.toFinset : Set α).PairwiseDisjoint (fun x ↦ ({x} : Set α)) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  rw [hU, measure_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x),
    measure_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := h x; rw [measureReal_def, measureReal_def] at hx
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ {x}) (measure_ne_top ν {x})).mp hx

private lemma coe_projIcc_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (Set.projIcc 0 1 zero_le_one x : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)

end Helpers

/-! ### Section 1: The Biased Sign Cube Distribution `muP` -/

section MuP

/-- The biased sign distribution on `Fin n → Bool` whose `i`-th coordinate equals `true` (`+1`)
with probability `(1 + p i) / 2` and `false` (`-1`) with probability `(1 - p i) / 2` (clamped
to `[0, 1]` via `Set.projIcc`). -/
noncomputable def muP {n : ℕ} (p : Fin n → ℝ) : Measure (Fin n → Bool) :=
  ProbabilityTheory.biasedSignCubeMeasure (Fin n)
    (fun i ↦ Set.projIcc 0 1 zero_le_one ((1 + p i) / 2))

/-- Definitional unfolding of `muP`. -/
theorem muP_def {n : ℕ} (p : Fin n → ℝ) :
    muP p = ProbabilityTheory.biasedSignCubeMeasure (Fin n)
      (fun i ↦ Set.projIcc 0 1 zero_le_one ((1 + p i) / 2)) := rfl

/-- `muP p` is a probability measure on `Fin n → Bool`. -/
instance instIsProbabilityMeasureMuP {n : ℕ} (p : Fin n → ℝ) :
    IsProbabilityMeasure (muP p) := by
  rw [muP_def]; infer_instance

private lemma projIcc_one_add_div_two {x : ℝ} (hx : |x| ≤ 1) :
    (Set.projIcc 0 1 zero_le_one ((1 + x) / 2) : ℝ) = (1 + x) / 2 := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  exact coe_projIcc_of_mem ⟨by linarith, by linarith⟩

/-- At `p = 0`, `muP 0` equals the uniform Boolean cube probability measure. -/
theorem muP_zero_eq_uniformBoolCubeMeasure (n : ℕ) :
    muP (0 : Fin n → ℝ) = ProbabilityTheory.uniformBoolCubeMeasure (Fin n) := by
  refine measureReal_eq_of_singleton_eq fun x ↦ ?_
  rw [muP_def, ProbabilityTheory.biasedSignCubeMeasure_real_singleton,
    ProbabilityTheory.uniformBoolCubeMeasure_real_singleton]
  have hprod : ∏ i : Fin n,
      (if x i then (Set.projIcc 0 1 zero_le_one ((1 + (0 : Fin n → ℝ) i) / 2) : ℝ)
        else 1 - (Set.projIcc 0 1 zero_le_one ((1 + (0 : Fin n → ℝ) i) / 2) : ℝ)) =
      ∏ _i : Fin n, (2 : ℝ)⁻¹ := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [projIcc_one_add_div_two (x := (0 : Fin n → ℝ) i) (by simp)]
    cases x i
    · simp; norm_num
    · simp
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

/-- The coordinate projections `x ↦ x i` are mutually independent under `muP p`. -/
theorem iIndepFun_eval_muP {n : ℕ} (p : Fin n → ℝ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin n) (x : Fin n → Bool) ↦ x i) (muP p) :=
  ProbabilityTheory.iIndepFun_eval_biasedSignCubeMeasure (Fin n) _

/-- The `Matrix.bangSignVec` coordinate random variables `x ↦ (Matrix.bangSignVec x i : ℝ)` are
mutually independent under `muP p`. -/
theorem iIndepFun_bangSignVec_muP {n : ℕ} (p : Fin n → ℝ) :
    ProbabilityTheory.iIndepFun
      (fun (i : Fin n) (x : Fin n → Bool) ↦ (Matrix.bangSignVec x i : ℝ)) (muP p) :=
  ProbabilityTheory.iIndepFun_bangSignVec_biasedSignCubeMeasure (Fin n) _

/-- Each `Matrix.bangSignVec` coordinate is integrable under `muP p`. -/
theorem integrable_bangSignVec_muP {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    Integrable (fun x : Fin n → Bool ↦ (Matrix.bangSignVec x i : ℝ)) (muP p) :=
  ProbabilityTheory.integrable_bangSignVec_biasedSignCubeMeasure _ i

/-- When `|p i| ≤ 1` for all `i`, the `i`-th coordinate of `Matrix.bangSignVec` under `muP p` has
expectation `p i`. -/
theorem integral_bangSignVec_muP {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, |p i| ≤ 1) (i : Fin n) :
    ∫ x, (Matrix.bangSignVec x i : ℝ) ∂muP p = p i := by
  rw [muP_def, ProbabilityTheory.integral_bangSignVec_biasedSignCubeMeasure,
    projIcc_one_add_div_two (hp i)]; ring

/-- When `|p i| ≤ 1` for all `i`, the inner product `∑ i, Matrix.bangSignVec x i * v i` under
`muP p` has expectation `∑ i, p i * v i`. -/
theorem integral_dotProduct_bangSignVec_muP {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, |p i| ≤ 1)
    (v : Fin n → ℝ) :
    ∫ x, (∑ i : Fin n, Matrix.bangSignVec x i * v i) ∂muP p = ∑ i : Fin n, p i * v i := by
  rw [integral_finsetSum _ fun i _ ↦ (integrable_bangSignVec_muP p i).mul_const (v i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_mul_const, integral_bangSignVec_muP hp i]

/-- Real singleton mass under `muP p` when `∀ i, |p i| ≤ 1`. -/
theorem muP_real_singleton {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, |p i| ≤ 1) (x : Fin n → Bool) :
    (muP p).real {x} = ∏ i : Fin n, if x i then (1 + p i) / 2 else (1 - p i) / 2 := by
  rw [muP_def, ProbabilityTheory.biasedSignCubeMeasure_real_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [projIcc_one_add_div_two (hp i)]
  cases x i
  · simp; ring
  · simp

end MuP

/-! ### Section 2: Vectors Containing Many Scales -/

section Scales

/-- A vector `v : ι → ℝ` contains `s` scales of size at least `δ` if `0 < s`, `0 < δ`, and there
exist pairwise disjoint finite index sets `I : Fin s → Finset ι` whose `ℓ₂`-norms satisfy
`δ ≤ ‖v|_{I_{s-1}}‖₂` and `100 * ‖v|_{I_{h+1}}‖₂ ≤ ‖v|_{I_h}‖₂` for all `h + 1 < s`. -/
def ContainsScales {ι : Type*} (v : ι → ℝ) (s : ℕ) (δ : ℝ) : Prop :=
  ∃ hs : 0 < s, 0 < δ ∧ ∃ I : Fin s → Finset ι,
    (∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂)) ∧
    δ ≤ Real.sqrt (∑ j ∈ I ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩, v j ^ 2) ∧
    ∀ (h : ℕ) (hh : h + 1 < s),
      100 * Real.sqrt (∑ j ∈ I ⟨h + 1, hh⟩, v j ^ 2) ≤
        Real.sqrt (∑ j ∈ I ⟨h, Nat.lt_of_succ_lt hh⟩, v j ^ 2)

/-- Definitional unfolding of `ContainsScales`. -/
theorem containsScales_def {ι : Type*} (v : ι → ℝ) (s : ℕ) (δ : ℝ) :
    ContainsScales v s δ =
      (∃ hs : 0 < s, 0 < δ ∧ ∃ I : Fin s → Finset ι,
        (∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂)) ∧
        δ ≤ Real.sqrt (∑ j ∈ I ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩, v j ^ 2) ∧
        ∀ (h : ℕ) (hh : h + 1 < s),
          100 * Real.sqrt (∑ j ∈ I ⟨h + 1, hh⟩, v j ^ 2) ≤
            Real.sqrt (∑ j ∈ I ⟨h, Nat.lt_of_succ_lt hh⟩, v j ^ 2)) := rfl

/-- Characterization of `ContainsScales`. -/
theorem containsScales_iff {ι : Type*} (v : ι → ℝ) (s : ℕ) (δ : ℝ) :
    ContainsScales v s δ ↔
      ∃ hs : 0 < s, 0 < δ ∧ ∃ I : Fin s → Finset ι,
        (∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂)) ∧
        δ ≤ Real.sqrt (∑ j ∈ I ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩, v j ^ 2) ∧
        ∀ (h : ℕ) (hh : h + 1 < s),
          100 * Real.sqrt (∑ j ∈ I ⟨h + 1, hh⟩, v j ^ 2) ≤
            Real.sqrt (∑ j ∈ I ⟨h, Nat.lt_of_succ_lt hh⟩, v j ^ 2) := Iff.rfl

/-- Number of scales in `ContainsScales` is positive. -/
theorem ContainsScales.pos {ι : Type*} {v : ι → ℝ} {s : ℕ} {δ : ℝ}
    (h : ContainsScales v s δ) : 0 < s := h.1

/-- Scale threshold `δ` in `ContainsScales` is positive. -/
theorem ContainsScales.delta_pos {ι : Type*} {v : ι → ℝ} {s : ℕ} {δ : ℝ}
    (h : ContainsScales v s δ) : 0 < δ := h.2.1

/-- Monotonicity of `ContainsScales` in the threshold `δ`. -/
theorem ContainsScales.mono {ι : Type*} {v : ι → ℝ} {s : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ) (hv : ContainsScales v s δ) : ContainsScales v s δ' := by
  rcases hv with ⟨hs, _, I, hdisj, hlast, hstep⟩
  exact ⟨hs, hδ', I, hdisj, hle.trans hlast, hstep⟩

private lemma scale_norm_ge_pow_mul {ι : Type*} {v : ι → ℝ} {s : ℕ} {I : Fin s → Finset ι}
    (hstep : ∀ (h : ℕ) (hh : h + 1 < s),
      100 * Real.sqrt (∑ j ∈ I ⟨h + 1, hh⟩, v j ^ 2) ≤
        Real.sqrt (∑ j ∈ I ⟨h, Nat.lt_of_succ_lt hh⟩, v j ^ 2))
    {r t : Fin s} (hrt : r ≤ t) :
    (100 : ℝ) ^ (t.1 - r.1) * Real.sqrt (∑ j ∈ I t, v j ^ 2) ≤
      Real.sqrt (∑ j ∈ I r, v j ^ 2) := by
  rcases r with ⟨r, hr⟩; rcases t with ⟨t, ht⟩; change r ≤ t at hrt
  have hmain : ∀ d : ℕ, ∀ htd : r + d < s,
      (100 : ℝ) ^ d * Real.sqrt (∑ j ∈ I ⟨r + d, htd⟩, v j ^ 2) ≤
        Real.sqrt (∑ j ∈ I ⟨r, hr⟩, v j ^ 2) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro htd
      have hsucc : r + d + 1 < s := by simpa [Nat.add_assoc] using htd
      rw [show (⟨r + (d + 1), htd⟩ : Fin s) = ⟨r + d + 1, hsucc⟩ from
        Fin.ext (Nat.add_assoc r d 1).symm]
      calc (100 : ℝ) ^ (d + 1) * Real.sqrt (∑ j ∈ I ⟨r + d + 1, hsucc⟩, v j ^ 2)
          = (100 : ℝ) ^ d * (100 * Real.sqrt (∑ j ∈ I ⟨r + d + 1, hsucc⟩, v j ^ 2)) := by
              rw [pow_succ, mul_assoc]
        _ ≤ (100 : ℝ) ^ d * Real.sqrt (∑ j ∈ I ⟨r + d, Nat.lt_of_succ_lt hsucc⟩, v j ^ 2) :=
            mul_le_mul_of_nonneg_left (hstep (r + d) hsucc) (by positivity)
        _ ≤ Real.sqrt (∑ j ∈ I ⟨r, hr⟩, v j ^ 2) := ih (Nat.lt_of_succ_lt hsucc)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrt
  simpa [Nat.add_sub_cancel_left] using hmain d ht

/-- **Scale amplification**: truncating an `s`-scale family of size `δ` to its first `s'`
(`0 < s' ≤ s`) scales amplifies the minimum scale size to `100 ^ (s - s') * δ`. -/
theorem ContainsScales.prefix_of_le {ι : Type*} {v : ι → ℝ} {s s' : ℕ} {δ : ℝ}
    (hs's : s' ≤ s) (hs' : 0 < s') (hv : ContainsScales v s δ) :
    ContainsScales v s' (100 ^ (s - s') * δ) := by
  rcases hv with ⟨hs, hδ, I, hdisj, hlast, hstep⟩
  refine ⟨hs', mul_pos (by positivity) hδ, fun h ↦ I ⟨h.1, lt_of_lt_of_le h.2 hs's⟩,
    fun h₁ h₂ hne ↦ hdisj _ _ (fun h ↦ hne (Fin.ext (Fin.mk.inj h))), ?_,
    fun h hh ↦ hstep h (lt_of_lt_of_le hh hs's)⟩
  let r : Fin s := ⟨s' - 1, lt_of_lt_of_le (Nat.sub_lt hs' zero_lt_one) hs's⟩
  let t : Fin s := ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩
  have hdec := scale_norm_ge_pow_mul hstep (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hs's 1) : r ≤ t)
  rw [show t.1 - r.1 = s - s' by dsimp [r, t]; omega] at hdec
  exact (mul_le_mul_of_nonneg_left hlast (by positivity)).trans hdec

/-- Transporting `ContainsScales` along an equivalence `e : ι ≃ ι'`. -/
theorem ContainsScales.equiv {ι ι' : Type*} {v : ι → ℝ} {s : ℕ} {δ : ℝ}
    (hv : ContainsScales v s δ) (e : ι ≃ ι') :
    ContainsScales (fun j ↦ v (e.symm j)) s δ := by
  rcases hv with ⟨hs, hδ, I, hdisj, hlast, hstep⟩
  have hsum : ∀ h : Fin s, ∑ j ∈ (I h).map e.toEmbedding, v (e.symm j) ^ 2 =
      ∑ j ∈ I h, v j ^ 2 := fun h ↦ by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  refine ⟨hs, hδ, fun h ↦ (I h).map e.toEmbedding, fun h₁ h₂ hne ↦ ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro j hj1 hj2
    rcases Finset.mem_map.mp hj1 with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_map.mp hj2 with ⟨i₂, hi₂, heq⟩
    exact Finset.disjoint_left.mp (hdisj h₁ h₂ hne) hi₁ (e.injective heq ▸ hi₂)
  · simpa [hsum] using hlast
  · intro h hh; simpa [hsum] using hstep h hh

/-- Restricting a scale family supported inside `N₂ : Finset ι` to the subtype `↥N₂`. -/
theorem containsScales_restrict_of_subset {ι : Type*} {v : ι → ℝ} {s : ℕ}
    {δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (N₂ : Finset ι) (I : Fin s → Finset ι)
    (hsub : ∀ h, I h ⊆ N₂) (hdisj : ∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂))
    (hlast : δ ≤ Real.sqrt (∑ j ∈ I ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩, v j ^ 2))
    (hstep : ∀ (h : ℕ) (hh : h + 1 < s),
      100 * Real.sqrt (∑ j ∈ I ⟨h + 1, hh⟩, v j ^ 2) ≤
        Real.sqrt (∑ j ∈ I ⟨h, Nat.lt_of_succ_lt hh⟩, v j ^ 2)) :
    ContainsScales (fun j : ↥N₂ ↦ v j.1) s δ := by
  classical
  have hsum : ∀ h : Fin s, ∑ j ∈ (I h).subtype (· ∈ N₂), v j.1 ^ 2 = ∑ j ∈ I h, v j ^ 2 :=
    fun h ↦ Finset.sum_bij (fun j _ ↦ j.1) (fun _ hj ↦ Finset.mem_subtype.mp hj)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun j hj ↦ ⟨⟨j, hsub h hj⟩, Finset.mem_subtype.mpr hj, rfl⟩) (fun _ _ ↦ rfl)
  refine ⟨hs, hδ, fun h ↦ (I h).subtype (· ∈ N₂), fun h₁ h₂ hne ↦ ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro j hj1 hj2
    exact Finset.disjoint_left.mp (hdisj h₁ h₂ hne)
      (Finset.mem_subtype.mp hj1) (Finset.mem_subtype.mp hj2)
  · simpa [hsum] using hlast
  · intro h hh; simpa [hsum] using hstep h hh

/-- Bridge from `exists_matrix_decomposition_with_scales`: every row `i ∈ K₂` of `A'` has
`⌈250 * Real.log n⌉₊` scales of size `100` supported inside `N₂`. -/
theorem containsScales_of_decomp_row {n : ℕ} (hn : 2 ≤ n) (N₂ : Finset (Fin n))
    (a' : Fin n → ℝ)
    (hK₂ : ∃ I : Fin ⌈250 * Real.log (n : ℝ)⌉₊ → Finset (Fin n),
      (∀ h, I h ⊆ N₂) ∧
      (∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂)) ∧
      100 ≤ Real.sqrt (∑ j ∈ I ⟨⌈250 * Real.log (n : ℝ)⌉₊ - 1,
        Nat.sub_lt (zero_lt_scaleCount hn) zero_lt_one⟩, a' j ^ 2) ∧
      ∀ (h : ℕ) (hh : h + 1 < ⌈250 * Real.log (n : ℝ)⌉₊),
        100 * Real.sqrt (∑ j ∈ I ⟨h + 1, hh⟩, a' j ^ 2) ≤
          Real.sqrt (∑ j ∈ I ⟨h, Nat.lt_of_succ_lt hh⟩, a' j ^ 2)) :
    ContainsScales (fun j : ↥N₂ ↦ a' j.1) ⌈250 * Real.log (n : ℝ)⌉₊ 100 ∧
      ContainsScales a' ⌈250 * Real.log (n : ℝ)⌉₊ 100 := by
  rcases hK₂ with ⟨I, hsub, hdisj, hlast, hstep⟩
  exact ⟨containsScales_restrict_of_subset (zero_lt_scaleCount hn) (by norm_num) N₂ I
    hsub hdisj hlast hstep, ⟨zero_lt_scaleCount hn, by norm_num, I, hdisj, hlast, hstep⟩⟩

/-- Existence form of the matrix decomposition directly phrasing the `K₂` property in terms of
`ContainsScales` both on `↥N₂` and on `Fin n`. -/
theorem exists_matrix_decomposition_containsScales {k n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : ∀ i j, A i j ≠ 0) :
    ∃ (K₁ K₂ : Finset (Fin k)) (N₁ N₂ : Finset (Fin n)) (A' : Matrix (Fin k) (Fin n) ℝ),
      Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = Finset.univ ∧
      Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = Finset.univ ∧
      (N₂.card : ℝ) ≤ (n : ℝ) / 2 ∧
      IsRowRescaling A A' ∧
      (∀ i : Fin k, Real.sqrt (∑ j ∈ N₁, A' i j ^ 2) = 1) ∧
      (∀ j ∈ N₁, Real.sqrt (∑ i ∈ K₁, A' i j ^ 2) ≤
        (10 : ℝ) ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) ∧
      (∀ i ∈ K₂,
        ContainsScales (fun j : ↥N₂ ↦ A' i j.1) ⌈250 * Real.log (n : ℝ)⌉₊ 100 ∧
        ContainsScales (fun j : Fin n ↦ A' i j) ⌈250 * Real.log (n : ℝ)⌉₊ 100) := by
  obtain ⟨K₁, K₂, N₁, N₂, A', hK_disj, hK_union, hN_disj, hN_union, hN₂_card, hresc,
    hrow, hcol, hK₂⟩ := exists_matrix_decomposition_with_scales hn A hA
  exact ⟨K₁, K₂, N₁, N₂, A', hK_disj, hK_union, hN_disj, hN_union, hN₂_card, hresc,
    hrow, hcol, fun i hi ↦ containsScales_of_decomp_row hn N₂ (A' i) (hK₂ i hi)⟩

end Scales

/-! ### Section 3: Fourth-Moment Interval Bound on the Uniform Boolean Cube -/

section ScaleMagnitudeInterval

private lemma rademacher_pow_integral {ι : Type*} [Fintype ι] (i : ι) (k : ℕ) :
    ∫ x : ι → Bool, (Matrix.bangSignVec x i : ℝ) ^ k ∂
        ProbabilityTheory.uniformBoolCubeMeasure ι =
      if Even k then 1 else 0 := by
  have hfun : (fun x : ι → Bool ↦ (Matrix.bangSignVec x i : ℝ) ^ k) =
      fun x ↦ if x i then (1 : ℝ) ^ k else (-1 : ℝ) ^ k := by
    ext x; by_cases h : x i <;> simp [h, Matrix.bangSignVec_apply]
  rw [hfun, ProbabilityTheory.integral_ite_eval_uniformBoolCubeMeasure, one_pow, smul_eq_mul]
  rcases Nat.even_or_odd k with hk | hk
  · simp [hk, hk.neg_one_pow]; norm_num
  · simp [Nat.not_even_iff_odd.mpr hk, hk.neg_one_pow]

private lemma rademacher_indepFun_block {ι : Type*} [Fintype ι] (u : ι → ℝ) {s : Finset ι}
    {a : ι} (ha : a ∉ s) :
    IndepFun (fun x : ι → Bool ↦ ∑ i ∈ s, (Matrix.bangSignVec x i : ℝ) * u i)
      (fun x : ι → Bool ↦ (Matrix.bangSignVec x a : ℝ))
      (ProbabilityTheory.uniformBoolCubeMeasure ι) := by
  let X : ι → (ι → Bool) → ℝ := fun i x ↦ (Matrix.bangSignVec x i : ℝ)
  have hX_ind : iIndepFun X (ProbabilityTheory.uniformBoolCubeMeasure ι) := by
    let f : Bool → ℝ := fun b ↦ if b then 1 else -1
    have h := (ProbabilityTheory.iIndepFun_eval_uniformBoolCubeMeasure ι).comp (fun _ ↦ f)
      (fun _ ↦ Measurable.of_discrete)
    have heq : (fun i ↦ f ∘ (fun x : ι → Bool ↦ x i)) = X := by
      ext i x; simp [f, X, Matrix.bangSignVec_apply]
    rwa [heq] at h
  exact TauCeti.Probability.indepFun_of_measurable_blockSigma (Z := X)
    (hX_ind.precomp Subtype.val_injective) (fun i _ ↦ measurable_of_pi_bool _)
    (Set.disjoint_singleton_right.mpr ha)
    (Finset.measurable_sum s fun i hi ↦
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) hi).mul_const _)
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (Set.mem_singleton a))

private lemma rademacher_sum_sq_integral {ι : Type*} [Fintype ι] (u : ι → ℝ) (s : Finset ι) :
    ∫ x : ι → Bool, (∑ i ∈ s, (Matrix.bangSignVec x i : ℝ) * u i) ^ 2 ∂
        ProbabilityTheory.uniformBoolCubeMeasure ι =
      ∑ i ∈ s, u i ^ 2 := by
  classical
  let μ := ProbabilityTheory.uniformBoolCubeMeasure ι
  let X : ι → (ι → Bool) → ℝ := fun i x ↦ (Matrix.bangSignVec x i : ℝ)
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    let S : (ι → Bool) → ℝ := fun x ↦ ∑ i ∈ s, X i x * u i
    have hind := rademacher_indepFun_block u ha
    have h1 : ∫ x, X a x ∂μ = 0 := by
      simpa [X, μ] using (rademacher_pow_integral a 1).trans (by norm_num [Nat.even_iff])
    have h2 : ∫ x, X a x ^ 2 ∂μ = 1 :=
      (rademacher_pow_integral a 2).trans (by norm_num [Nat.even_iff])
    have hcross : ∫ x, S x * X a x ∂μ = 0 := by
      rw [hind.integral_fun_mul_eq_mul_integral
        Integrable.of_finite.aestronglyMeasurable Integrable.of_finite.aestronglyMeasurable,
        h1, mul_zero]
    have hfun : (fun x ↦ (∑ i ∈ insert a s, X i x * u i) ^ 2) =
        fun x ↦ (S x ^ 2 + (2 * u a) * (S x * X a x)) + u a ^ 2 * X a x ^ 2 := by
      ext x; rw [Finset.sum_insert ha]; change (X a x * u a + S x) ^ 2 = _; ring
    change ∫ x, (∑ i ∈ insert a s, X i x * u i) ^ 2 ∂μ = _
    rw [hfun, integral_add .of_finite .of_finite, integral_add .of_finite .of_finite,
      integral_const_mul, integral_const_mul, hcross, h2, mul_zero, add_zero, mul_one,
      Finset.sum_insert ha]
    have ih' : ∫ x, S x ^ 2 ∂μ = ∑ i ∈ s, u i ^ 2 := ih
    linarith

private lemma rademacher_sum_four_integral_le {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (s : Finset ι) :
    ∫ x : ι → Bool, (∑ i ∈ s, (Matrix.bangSignVec x i : ℝ) * u i) ^ 4 ∂
        ProbabilityTheory.uniformBoolCubeMeasure ι ≤
      3 * (∑ i ∈ s, u i ^ 2) ^ 2 := by
  classical
  let μ := ProbabilityTheory.uniformBoolCubeMeasure ι
  let X : ι → (ι → Bool) → ℝ := fun i x ↦ (Matrix.bangSignVec x i : ℝ)
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    let S : (ι → Bool) → ℝ := fun x ↦ ∑ i ∈ s, X i x * u i
    have hind := rademacher_indepFun_block u ha
    have hind_mul : ∀ p q : ℕ, ∫ x, S x ^ p * X a x ^ q ∂μ =
        (∫ x, S x ^ p ∂μ) * ∫ x, X a x ^ q ∂μ := fun p q ↦ by
      have hm := (hind.comp (measurable_id.pow_const p)
        (measurable_id.pow_const q)).integral_fun_mul_eq_mul_integral
        Integrable.of_finite.aestronglyMeasurable Integrable.of_finite.aestronglyMeasurable
      exact hm
    have h1 : ∫ x, X a x ∂μ = 0 := by
      simpa [X, μ] using (rademacher_pow_integral a 1).trans (by norm_num [Nat.even_iff])
    have h2 : ∫ x, X a x ^ 2 ∂μ = 1 :=
      (rademacher_pow_integral a 2).trans (by norm_num [Nat.even_iff])
    have h3 : ∫ x, X a x ^ 3 ∂μ = 0 :=
      (rademacher_pow_integral a 3).trans (by norm_num [Nat.even_iff])
    have h4 : ∫ x, X a x ^ 4 ∂μ = 1 :=
      (rademacher_pow_integral a 4).trans (by norm_num [Nat.even_iff])
    have h31 : ∫ x, S x ^ 3 * X a x ∂μ = 0 := by
      simpa using (hind_mul 3 1).trans (by simp [h1])
    have h22 : ∫ x, S x ^ 2 * X a x ^ 2 ∂μ = ∑ i ∈ s, u i ^ 2 := by
      rw [hind_mul 2 2, h2, rademacher_sum_sq_integral u s, mul_one]
    have h13 : ∫ x, S x * X a x ^ 3 ∂μ = 0 := by
      simpa using (hind_mul 1 3).trans (by rw [h3, mul_zero])
    have hfun : (fun x ↦ (∑ i ∈ insert a s, X i x * u i) ^ 4) =
        fun x ↦ (((S x ^ 4 + (4 * u a) * (S x ^ 3 * X a x)) +
          (6 * u a ^ 2) * (S x ^ 2 * X a x ^ 2)) +
          (4 * u a ^ 3) * (S x * X a x ^ 3)) + u a ^ 4 * X a x ^ 4 := by
      ext x; rw [Finset.sum_insert ha]; change (X a x * u a + S x) ^ 4 = _; ring
    change ∫ x, (∑ i ∈ insert a s, X i x * u i) ^ 4 ∂μ ≤ _
    rw [hfun, integral_add .of_finite .of_finite, integral_add .of_finite .of_finite,
      integral_add .of_finite .of_finite, integral_add .of_finite .of_finite,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      h31, h22, h13, h4, mul_zero, add_zero, mul_one, Finset.sum_insert ha]
    have ih' : ∫ x, S x ^ 4 ∂μ ≤ 3 * (∑ i ∈ s, u i ^ 2) ^ 2 := ih
    nlinarith [show 0 ≤ u a ^ 4 by positivity]

/-- General `Fintype` form of the scale-magnitude interval bound: for any unit vector `u : ι → ℝ`,
`P(1 / 5 ≤ |⟨x, u⟩| ≤ 5) ≥ 1 / 5` under `uniformBoolCubeMeasure ι`. -/
theorem uniformBoolCube_scale_magnitude_interval_fintype {ι : Type*} [Fintype ι]
    {u : ι → ℝ} (hu : ∑ i : ι, u i ^ 2 = 1) :
    (1 / 5 : ℝ) ≤ (ProbabilityTheory.uniformBoolCubeMeasure ι).real
      {x : ι → Bool | 1 / 5 ≤ |∑ i : ι, Matrix.bangSignVec x i * u i| ∧
        |∑ i : ι, Matrix.bangSignVec x i * u i| ≤ 5} := by
  let μ := ProbabilityTheory.uniformBoolCubeMeasure ι
  let Y : (ι → Bool) → ℝ := fun x ↦ ∑ i : ι, Matrix.bangSignVec x i * u i
  let Z : (ι → Bool) → ℝ := fun x ↦ Y x ^ 2
  have hZ_int1 : ∫ x, Z x ∂μ = 1 := by
    simpa [Z, Y, μ, hu] using rademacher_sum_sq_integral u Finset.univ
  have hZ_int2 : ∫ x, Z x ^ 2 ∂μ ≤ 3 := by
    rw [show (fun x ↦ Z x ^ 2) = fun x ↦ Y x ^ 4 by ext x; dsimp [Z]; ring]
    simpa [Y, μ, hu] using rademacher_sum_four_integral_le u Finset.univ
  have hZ_Lp : MemLp Z 2 μ := MemLp.of_discrete
  have hZ_nn : 0 ≤ᵐ[μ] Z := ae_of_all _ fun _ ↦ sq_nonneg _
  have hZ_pos : 0 < ∫ x, Z x ∂μ := by rw [hZ_int1]; exact zero_lt_one
  have hpz := ProbabilityTheory.paley_zygmund_ge hZ_Lp hZ_nn hZ_pos (θ := 1 / 25)
    (by norm_num) (by norm_num)
  rw [hZ_int1, mul_one, one_pow, mul_one] at hpz
  have hpz' : (192 / 625 : ℝ) ≤ μ.real {x | 1 / 25 ≤ Z x} := by
    have hsq_pos := ProbabilityTheory.integral_sq_pos_of_integral_pos hZ_Lp hZ_pos
    exact ((show (192 / 625 : ℝ) = (1 - 1 / 25 : ℝ) ^ 2 / 3 by norm_num).symm ▸
      div_le_div_of_nonneg_left (by norm_num) hsq_pos hZ_int2).trans hpz
  have hmarkov : μ.real {x | 25 ≤ Z x} ≤ 1 / 25 := by
    have hm := mul_meas_ge_le_integral_of_nonneg hZ_nn Integrable.of_finite (25 : ℝ)
    rw [hZ_int1] at hm; rwa [le_div_iff₀' (by norm_num : (0 : ℝ) < 25)]
  have hsub : {x | (1 / 25 : ℝ) ≤ Z x} ⊆
      {x | (1 / 5 : ℝ) ≤ |Y x| ∧ |Y x| ≤ 5} ∪ {x | (25 : ℝ) ≤ Z x} := by
    intro x hx; by_cases hx25 : 25 ≤ Z x
    · exact Or.inr hx25
    · refine Or.inl ⟨?_, ?_⟩
      · have hsq : (1 / 5 : ℝ) ^ 2 ≤ |Y x| ^ 2 := by
          rw [sq_abs]; exact (by norm_num : (1 / 5 : ℝ) ^ 2 ≤ 1 / 25).trans hx
        nlinarith [abs_nonneg (Y x)]
      · have hle : |Y x| ^ 2 ≤ 5 ^ 2 := by
          rw [sq_abs]; exact (not_le.mp hx25).le.trans (by norm_num)
        nlinarith [abs_nonneg (Y x)]
  have hunion : μ.real {x | (1 / 25 : ℝ) ≤ Z x} ≤
      μ.real {x | (1 / 5 : ℝ) ≤ |Y x| ∧ |Y x| ≤ 5} + μ.real {x | (25 : ℝ) ≤ Z x} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  change (1 / 5 : ℝ) ≤ μ.real {x | (1 / 5 : ℝ) ≤ |Y x| ∧ |Y x| ≤ 5}
  linarith

/-- For a unit vector `u : Fin n → ℝ`, a uniformly random sign vector `x : Fin n → Bool`
satisfies `1 / 5 ≤ |∑ i, Matrix.bangSignVec x i * u i| ≤ 5` with probability at least `1 / 5`. -/
theorem uniformBoolCube_scale_magnitude_interval {n : ℕ} {u : Fin n → ℝ}
    (hu : ∑ i : Fin n, u i ^ 2 = 1) :
    (1 / 5 : ℝ) ≤ (ProbabilityTheory.uniformBoolCubeMeasure (Fin n)).real
      {x : Fin n → Bool | 1 / 5 ≤ |∑ i : Fin n, Matrix.bangSignVec x i * u i| ∧
        |∑ i : Fin n, Matrix.bangSignVec x i * u i| ≤ 5} :=
  uniformBoolCube_scale_magnitude_interval_fintype hu

end ScaleMagnitudeInterval

/-! ### Section 4: Block Sign Flipping and Many-Scale Anti-Concentration -/

section ManyScaleAntiConcentration

/-- Given pairwise disjoint scale blocks `I : Fin s → Finset ι`, a base vector `y : ι → Bool`,
and block signs `ε : Fin s → Bool`, `flipVec I y ε` flips the coordinates of `y` inside each
block `I r` whenever `ε r = false`. -/
noncomputable def flipVec {ι : Type*} {s : ℕ} (I : Fin s → Finset ι)
    (y : ι → Bool) (ε : Fin s → Bool) (j : ι) : Bool := by
  classical
  exact if h : ∃ r : Fin s, j ∈ I r then (if ε h.choose then y j else !y j) else y j

/-- Definitional unfolding of `flipVec`. -/
theorem flipVec_def {ι : Type*} {s : ℕ} (I : Fin s → Finset ι)
    (y : ι → Bool) (ε : Fin s → Bool) (j : ι) :
    flipVec I y ε j = by
      classical
      exact if h : ∃ r : Fin s, j ∈ I r then (if ε h.choose then y j else !y j) else y j := rfl

/-- On coordinates `j ∈ I r` of a pairwise disjoint block family `I`, `flipVec I y ε j` flips
`y j` according to `ε r`. -/
theorem flipVec_mem {ι : Type*} {s : ℕ} {I : Fin s → Finset ι}
    (hdisj : ∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂))
    (y : ι → Bool) (ε : Fin s → Bool) {r : Fin s} {j : ι} (hj : j ∈ I r) :
    flipVec I y ε j = if ε r then y j else !y j := by
  classical
  have hex : ∃ r', j ∈ I r' := ⟨r, hj⟩
  rw [flipVec_def, dite_eq_left_of_eq_true (eq_true hex)]
  have huniq : hex.choose = r :=
    by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj _ _ hne) hex.choose_spec hj
  rw [huniq]

/-- Outside `⋃ r, I r`, `flipVec I y ε j` agrees with `y j`. -/
theorem flipVec_notMem {ι : Type*} {s : ℕ} (I : Fin s → Finset ι)
    (y : ι → Bool) (ε : Fin s → Bool) {j : ι} (hj : ∀ r : Fin s, j ∉ I r) :
    flipVec I y ε j = y j := by
  classical
  rw [flipVec_def, dite_eq_right_of_eq_false (eq_false (not_exists.mpr hj))]

private lemma bangSignVec_cond_not (c x : Bool) :
    (if (if c then x else !x) then (1 : ℝ) else -1) =
      (if c then (1 : ℝ) else -1) * (if x then (1 : ℝ) else -1) := by
  cases c <;> cases x <;> norm_num

private lemma dotProduct_flipVec_eq {ι : Type*} [Fintype ι] {s : ℕ} (v : ι → ℝ)
    {I : Fin s → Finset ι} (hdisj : ∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂))
    (y : ι → Bool) (ε : Fin s → Bool) :
    ∑ i : ι, Matrix.bangSignVec (flipVec I y ε) i * v i =
      (∑ r : Fin s, Matrix.bangSignVec ε r * ∑ j ∈ I r, Matrix.bangSignVec y j * v j) +
        by classical exact ∑ j ∈ Finset.univ \ (Finset.univ.biUnion I),
          Matrix.bangSignVec y j * v j := by
  classical
  let U : Finset ι := Finset.univ.biUnion I
  rw [← Finset.sum_sdiff (Finset.subset_univ U), add_comm]
  congr 1
  · rw [Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ hdisj r₁ r₂ hne]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Matrix.bangSignVec_apply, flipVec_mem hdisj y ε hj,
      Matrix.bangSignVec_apply, Matrix.bangSignVec_apply, bangSignVec_cond_not]; ring
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjU : j ∉ U := (Finset.mem_sdiff.mp hj).2
    rw [Matrix.bangSignVec_apply, flipVec_notMem I y ε fun r hr ↦
      hjU (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hr⟩), ← Matrix.bangSignVec_apply]

private lemma sum_erase_min_le_div_three {s : ℕ} (Z : Fin s → ℝ) :
    ∀ k : ℕ, ∀ S : Finset (Fin s), S.card = k →
      ∀ hS : S.Nonempty,
        (∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ < r₂ → 4 * |Z r₂| ≤ |Z r₁|) →
        3 * ∑ r ∈ S.erase (S.min' hS), |Z r| ≤ |Z (S.min' hS)| := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard hS hrat
    let q : Fin s := S.min' hS
    by_cases hemp : (S.erase q).Nonempty
    · have ih' := ih (S.erase q).card (hcard ▸ Finset.card_erase_lt_of_mem (Finset.min'_mem S hS))
        (S.erase q) rfl hemp (fun r₁ hr₁ r₂ hr₂ ↦
          hrat r₁ (Finset.mem_of_mem_erase hr₁) r₂ (Finset.mem_of_mem_erase hr₂))
      let q' : Fin s := (S.erase q).min' hemp
      have hq'mem : q' ∈ S.erase q := Finset.min'_mem (S.erase q) hemp
      have h4 : 4 * |Z q'| ≤ |Z q| :=
        hrat q (Finset.min'_mem S hS) q' (Finset.mem_of_mem_erase hq'mem)
          (lt_of_le_of_ne (Finset.min'_le S q' (Finset.mem_of_mem_erase hq'mem))
            (Finset.ne_of_mem_erase hq'mem).symm)
      have hsplit : ∑ r ∈ S.erase q, |Z r| = |Z q'| + ∑ r ∈ (S.erase q).erase q', |Z r| :=
        (Finset.add_sum_erase (S.erase q) (fun r ↦ |Z r|) hq'mem).symm
      change 3 * ∑ r ∈ S.erase q, |Z r| ≤ |Z q|
      rw [hsplit]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      change 3 * ∑ r ∈ S.erase q, |Z r| ≤ |Z q|
      rw [hemp, Finset.sum_empty, mul_zero]; exact abs_nonneg _

/-- General `Fintype` form of the super-increasing uniqueness lemma on good scales: if `R`
satisfies geometric decay with factor `4` and lower bound `2 * δ`, then at most one choice of signs
`ε` on `R` (with `ε` fixed outside `R`) can bring `⟨flipVec I y ε, v⟩` within `δ` of `b`. -/
theorem exists_at_most_one_sign_flip_on_scales_fintype {ι : Type*} [Fintype ι] {s : ℕ}
    (v : ι → ℝ) (I : Fin s → Finset ι)
    (hdisj : ∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂))
    (y : ι → Bool) (R : Finset (Fin s)) {δ : ℝ} (hδ : 0 < δ) (b : ℝ)
    (h_ratio : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ < r₂ →
      4 * |∑ j ∈ I r₂, Matrix.bangSignVec y j * v j| ≤
        |∑ j ∈ I r₁, Matrix.bangSignVec y j * v j|)
    (h_large : ∀ r ∈ R, 2 * δ ≤ |∑ j ∈ I r, Matrix.bangSignVec y j * v j|)
    {ε ε' : Fin s → Bool} (hagree : ∀ r, r ∉ R → ε r = ε' r)
    (hε : |∑ i : ι, Matrix.bangSignVec (flipVec I y ε) i * v i - b| ≤ δ)
    (hε' : |∑ i : ι, Matrix.bangSignVec (flipVec I y ε') i * v i - b| ≤ δ) :
    ε = ε' := by
  classical
  by_contra hne
  let Z : Fin s → ℝ := fun r ↦ ∑ j ∈ I r, Matrix.bangSignVec y j * v j
  let S : Finset (Fin s) := R.filter (fun r ↦ ε r ≠ ε' r)
  have hS_ne : S.Nonempty := by
    rw [Finset.filter_nonempty_iff]; by_contra hemp; push Not at hemp
    exact hne (funext fun r ↦ if hr : r ∈ R then hemp r hr else hagree r hr)
  let q : Fin s := S.min' hS_ne
  have hqS : q ∈ S := Finset.min'_mem S hS_ne
  have hdiff_upper :
      |∑ r ∈ S, ((Matrix.bangSignVec ε r : ℝ) - Matrix.bangSignVec ε' r) * Z r| ≤ 2 * δ := by
    have hsum_eq :
        ∑ r ∈ S, ((Matrix.bangSignVec ε r : ℝ) - Matrix.bangSignVec ε' r) * Z r =
          (∑ i : ι, Matrix.bangSignVec (flipVec I y ε) i * v i - b) -
            (∑ i : ι, Matrix.bangSignVec (flipVec I y ε') i * v i - b) := by
      rw [dotProduct_flipVec_eq v hdisj y ε, dotProduct_flipVec_eq v hdisj y ε']
      have hS_eq :
          ∑ r ∈ S, ((Matrix.bangSignVec ε r : ℝ) - Matrix.bangSignVec ε' r) * Z r =
            ∑ r : Fin s, ((Matrix.bangSignVec ε r : ℝ) - Matrix.bangSignVec ε' r) * Z r := by
        refine Finset.sum_subset (Finset.subset_univ S) fun r _ hrS ↦ ?_
        have hreq : ε r = ε' r := if hrR : r ∈ R then
          by_contra fun hd ↦ hrS (Finset.mem_filter.mpr ⟨hrR, hd⟩) else hagree r hrR
        rw [Matrix.bangSignVec_apply, Matrix.bangSignVec_apply, hreq, sub_self, zero_mul]
      rw [hS_eq]; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    rw [hsum_eq]; exact (abs_sub _ _).trans (by linarith)
  have hcoeff : ∀ r ∈ S, |(Matrix.bangSignVec ε r : ℝ) - Matrix.bangSignVec ε' r| = 2 := by
    intro r hr; have hrne : ε r ≠ ε' r := (Finset.mem_filter.mp hr).2
    cases h1 : ε r <;> cases h2 : ε' r <;> simp_all [Matrix.bangSignVec_apply] <;> norm_num
  have htail_le : 3 * ∑ r ∈ S.erase q, |Z r| ≤ |Z q| :=
    sum_erase_min_le_div_three Z S.card S rfl hS_ne
      (fun r₁ hr₁ r₂ hr₂ ↦
        h_ratio r₁ (Finset.mem_filter.mp hr₁).1 r₂ (Finset.mem_filter.mp hr₂).1)
  have htail_abs :
      |∑ r ∈ S.erase q, ((Matrix.bangSignVec ε r : ℝ) - Matrix.bangSignVec ε' r) * Z r| ≤
        2 / 3 * |Z q| := by
    calc |∑ r ∈ S.erase q, ((Matrix.bangSignVec ε r : ℝ) - Matrix.bangSignVec ε' r) * Z r|
        ≤ ∑ r ∈ S.erase q, |((Matrix.bangSignVec ε r : ℝ) - Matrix.bangSignVec ε' r) * Z r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = 2 * ∑ r ∈ S.erase q, |Z r| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r hr ↦ by
            rw [abs_mul, hcoeff r (Finset.mem_of_mem_erase hr)]
      _ ≤ 2 / 3 * |Z q| := by linarith
  have hsplit :
      ∑ r ∈ S, ((Matrix.bangSignVec ε r : ℝ) - Matrix.bangSignVec ε' r) * Z r =
        ((Matrix.bangSignVec ε q : ℝ) - Matrix.bangSignVec ε' q) * Z q +
          ∑ r ∈ S.erase q, ((Matrix.bangSignVec ε r : ℝ) - Matrix.bangSignVec ε' r) * Z r :=
    (Finset.add_sum_erase S _ hqS).symm
  have hrev := abs_sub_abs_le_abs_add
    (((Matrix.bangSignVec ε q : ℝ) - Matrix.bangSignVec ε' q) * Z q)
    (∑ r ∈ S.erase q, ((Matrix.bangSignVec ε r : ℝ) - Matrix.bangSignVec ε' r) * Z r)
  rw [← hsplit, abs_mul, hcoeff q hqS] at hrev
  have hZq_ge : 2 * δ ≤ |Z q| := h_large q (Finset.mem_filter.mp hqS).1
  linarith

/-- For fixed `v : Fin n → ℝ`, disjoint blocks `I : Fin s → Finset (Fin n)`, and a set
`R : Finset (Fin s)` of good scales on which `|Z r|` decays by factors of `4` and exceeds `2 * δ`,
at most one sign assignment `ε` on `R` (agreeing outside `R`) satisfies
`|∑ i, Matrix.bangSignVec (flipVec I y ε) i * v i - b| ≤ δ`. -/
theorem exists_at_most_one_sign_flip_on_scales {n s : ℕ} (v : Fin n → ℝ)
    (I : Fin s → Finset (Fin n)) (hdisj : ∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂))
    (y : Fin n → Bool) (R : Finset (Fin s)) {δ : ℝ} (hδ : 0 < δ) (b : ℝ)
    (h_ratio : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ < r₂ →
      4 * |∑ j ∈ I r₂, Matrix.bangSignVec y j * v j| ≤
        |∑ j ∈ I r₁, Matrix.bangSignVec y j * v j|)
    (h_large : ∀ r ∈ R,
      2 * δ ≤ |∑ j ∈ I r, Matrix.bangSignVec y j * v j|)
    {ε ε' : Fin s → Bool} (hagree : ∀ r, r ∉ R → ε r = ε' r)
    (hε : |∑ i : Fin n, Matrix.bangSignVec (flipVec I y ε) i * v i - b| ≤ δ)
    (hε' : |∑ i : Fin n, Matrix.bangSignVec (flipVec I y ε') i * v i - b| ≤ δ) :
    ε = ε' :=
  exists_at_most_one_sign_flip_on_scales_fintype v I hdisj y R hδ b h_ratio h_large hagree hε hε'

private lemma map_flipVec_uniformBoolCubeMeasure {ι : Type*} [Fintype ι] {s : ℕ}
    (I : Fin s → Finset ι) (ε : Fin s → Bool) :
    (ProbabilityTheory.uniformBoolCubeMeasure ι).map (fun y ↦ flipVec I y ε) =
      ProbabilityTheory.uniformBoolCubeMeasure ι := by
  classical
  let f : ι → Bool → Bool := fun j b ↦ flipVec I (fun _ ↦ b) ε j
  have hfun : (fun y : ι → Bool ↦ flipVec I y ε) = fun y j ↦ f j (y j) := rfl
  have hmp_coord : ∀ j : ι,
      (Measure.uniformOfFinset (Finset.univ : Finset Bool)).map (f j) =
        Measure.uniformOfFinset (Finset.univ : Finset Bool) := by
    intro j
    have hbij : Function.Bijective (f j) := by
      dsimp [f, flipVec]; split_ifs
      · exact Function.bijective_id
      · exact Bool.involutive_not.bijective
      · exact Function.bijective_id
    refine measureReal_eq_of_singleton_eq fun b ↦ ?_
    obtain ⟨a, ha, ha_uniq⟩ := hbij.existsUnique b
    have hset : f j ⁻¹' {b} = ({a} : Set Bool) := by
      ext c; exact ⟨fun hc ↦ ha_uniq c hc, fun hc ↦ hc ▸ ha⟩
    rw [measureReal_def, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      hset, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
      measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
  rw [hfun, ProbabilityTheory.uniformBoolCubeMeasure_def,
    Measure.pi_map_pi fun _ ↦ (measurable_of_countable _).aemeasurable]
  congr 1; funext j; exact hmp_coord j

private lemma iIndepFun_disjoint_blocks_uniformBoolCube {ι : Type*} [Fintype ι] {s : ℕ}
    (I : Fin s → Finset ι) (hdisj : ∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂))
    {β : Fin s → Type*} [∀ r, MeasurableSpace (β r)]
    (g : ∀ r : Fin s, (↥(I r) → Bool) → β r) (hg : ∀ r, Measurable (g r)) :
    iIndepFun (fun r (y : ι → Bool) ↦ g r (fun j : ↥(I r) ↦ y j.1))
      (ProbabilityTheory.uniformBoolCubeMeasure ι) := by
  let μ := ProbabilityTheory.uniformBoolCubeMeasure ι
  let e : (Σ r : Fin s, ↥(I r)) ↪ ι :=
    ⟨fun p ↦ p.2.1, fun ⟨r₁, ⟨j₁, hj₁⟩⟩ ⟨r₂, ⟨j₂, hj₂⟩⟩ heq ↦ by
      dsimp only at heq; subst heq
      have hr : r₁ = r₂ := by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj r₁ r₂ hne) hj₁ hj₂
      subst hr; rfl⟩
  let Φ : (ι → Bool) → (∀ r : Fin s, ↥(I r) → Bool) := fun y r j ↦ y j.1
  have hΦ : MeasurePreserving Φ μ
      (Measure.pi fun r : Fin s ↦ ProbabilityTheory.uniformBoolCubeMeasure ↥(I r)) := by
    have hmp1 := TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : ι ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) e
    have hmp2 := TauCeti.measurePreserving_piCurry (X := fun _ _ ↦ Bool)
      (fun (r : Fin s) (_ : ↥(I r)) ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
    have hcomp_eq : (⇑(MeasurableEquiv.piCurry (X := fun _ _ ↦ Bool)) ∘
        fun (x : ι → Bool) (p : (r : Fin s) × ↥(I r)) ↦ x (e p)) = Φ := rfl
    simpa only [ProbabilityTheory.uniformBoolCubeMeasure_def, μ, hcomp_eq] using hmp2.comp hmp1
  let f_r : ∀ r : Fin s, (ι → Bool) → (↥(I r) → Bool) := fun r y j ↦ y j.1
  change iIndepFun (fun r ↦ g r ∘ f_r r) μ
  rw [iIndepFun_iff_map_fun_eq_pi_map fun r ↦
    ((hg r).comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)).aemeasurable]
  have hcomp : (fun y : ι → Bool ↦ fun r : Fin s ↦ (g r ∘ f_r r) y) =
      (fun w : (∀ r : Fin s, ↥(I r) → Bool) ↦ fun r : Fin s ↦ (g r ∘ fun f ↦ f r) w) ∘ Φ := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_iff.mpr fun r ↦ (hg r).comp (measurable_pi_apply r))
      hΦ.measurable, hΦ.map_eq]
  dsimp only [Function.comp_def]
  rw [Measure.pi_map_pi (fun r ↦ (hg r).aemeasurable)]
  congr 1; funext r
  have hmp_r : MeasurePreserving (f_r r) μ (ProbabilityTheory.uniformBoolCubeMeasure ↥(I r)) :=
    TauCeti.measurePreserving_pi_comp_embedding _ ⟨Subtype.val, Subtype.val_injective⟩
  rw [← hmp_r.map_eq, Measure.map_map (hg r)
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)]
  rfl

private lemma many_scale_numeric_hoeffding {s : ℕ} (hs : 100 ≤ s) :
    2 * Real.exp (-2 * ((11 / 60 : ℝ) * (s : ℝ)) ^ 2 / (s : ℝ)) ≤
      Real.exp (-(s : ℝ) / 20) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hs_ge : (100 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp ((31 / 1800 : ℝ) * (s : ℝ)) :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by linarith))
  rw [show -2 * ((11 / 60 : ℝ) * (s : ℝ)) ^ 2 / (s : ℝ) = -(121 / 1800 : ℝ) * (s : ℝ) by
    field_simp; ring]
  calc 2 * Real.exp (-(121 / 1800 : ℝ) * (s : ℝ))
      ≤ Real.exp ((31 / 1800 : ℝ) * (s : ℝ)) * Real.exp (-(121 / 1800 : ℝ) * (s : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_ge2 (Real.exp_pos _).le
    _ = Real.exp (-(s : ℝ) / 20) := by rw [← Real.exp_add]; congr 1; ring

private lemma many_scale_numeric_combine {s : ℕ} (hs : 100 ≤ s) :
    (2 : ℝ) ^ (-(s : ℝ) / 60) + Real.exp (-(s : ℝ) / 20) ≤ Real.exp (-(s : ℝ) / 100) := by
  have hs_ge : (100 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hexp_a : (23 / 20 : ℝ) ≤ Real.exp ((s : ℝ) * (Real.log 2 / 60 - 1 / 100)) :=
    (by linarith [Real.add_one_le_exp (3 / 20 : ℝ)] : (23 / 20 : ℝ) ≤ Real.exp (3 / 20)).trans
      (Real.exp_le_exp.mpr (by nlinarith))
  have hterm1 : Real.exp (-(s : ℝ) * (Real.log 2 / 60 - 1 / 100)) ≤ (20 / 23 : ℝ) := by
    rw [show -(s : ℝ) * (Real.log 2 / 60 - 1 / 100) =
        -((s : ℝ) * (Real.log 2 / 60 - 1 / 100)) by ring, Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 23 / 20) hexp_a
    norm_num at hinv; exact hinv
  have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
    have hpow : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by
      gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [← Real.exp_nat_mul, mul_one] at hpow; norm_num at hpow ⊢; exact hpow
  have hterm2 : Real.exp (-(s : ℝ) / 25) ≤ (1 / 16 : ℝ) := by
    rw [neg_div, Real.exp_neg]
    have hexp_b : (16 : ℝ) ≤ Real.exp ((s : ℝ) / 25) :=
      hexp4.trans (Real.exp_le_exp.mpr (by linarith : (4 : ℝ) ≤ (s : ℝ) / 25))
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 16) hexp_b
    norm_num at hinv; exact hinv
  rw [show (2 : ℝ) ^ (-(s : ℝ) / 60) = Real.exp (-(s : ℝ) / 100) *
        Real.exp (-(s : ℝ) * (Real.log 2 / 60 - 1 / 100)) by
      rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]; congr 1; ring,
    show Real.exp (-(s : ℝ) / 20) = Real.exp (-(s : ℝ) / 100) * Real.exp (-(s : ℝ) / 25) by
      rw [← Real.exp_add]; congr 1; ring, ← mul_add]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (by linarith)

private lemma cond_eps_many_scale_le {ι : Type*} [Fintype ι] {s : ℕ} (v : ι → ℝ)
    (I : Fin s → Finset ι) (hdisj : ∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂))
    (y : ι → Bool) (R : Finset (Fin s)) {δ : ℝ} (hδ : 0 < δ) (b : ℝ)
    (h_ratio : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ < r₂ →
      4 * |∑ j ∈ I r₂, Matrix.bangSignVec y j * v j| ≤
        |∑ j ∈ I r₁, Matrix.bangSignVec y j * v j|)
    (h_large : ∀ r ∈ R, 2 * δ ≤ |∑ j ∈ I r, Matrix.bangSignVec y j * v j|) :
    (ProbabilityTheory.uniformBoolCubeMeasure (Fin s)).real
        {ε : Fin s → Bool | |∑ i : ι, Matrix.bangSignVec (flipVec I y ε) i * v i - b| ≤ δ} ≤
      (2 : ℝ) ^ (-(R.card : ℝ)) := by
  classical
  let με := ProbabilityTheory.uniformBoolCubeMeasure (Fin s)
  let E_eps : Set (Fin s → Bool) :=
    {ε | |∑ i : ι, Matrix.bangSignVec (flipVec I y ε) i * v i - b| ≤ δ}
  let p : Fin s → Prop := (· ∈ R)
  let eR := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin s ↦ Bool) p
  have hmpR := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin s ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) p
  let μ1 : Measure ({r : Fin s // p r} → Bool) :=
    @Measure.pi {r : Fin s // p r} (fun _ ↦ Bool) (Subtype.fintype p) _
      (fun _ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  let μ2 : Measure ({r : Fin s // ¬ p r} → Bool) :=
    @Measure.pi {r : Fin s // ¬ p r} (fun _ ↦ Bool) (Subtype.fintype (fun r ↦ ¬ p r)) _
      (fun _ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool))
  let B : Set (({r : Fin s // p r} → Bool) × ({r : Fin s // ¬ p r} → Bool)) := eR.symm ⁻¹' E_eps
  have hB_meas : MeasurableSet B :=
    (by rw [measurableSpace_pi_bool_eq_top]; trivial : MeasurableSet E_eps).preimage
      eR.symm.measurable
  have hB_eq : με.real E_eps = (μ1.prod μ2).real B := by
    have hpre : eR ⁻¹' B = E_eps := by ext ε; simp [B]
    have hmp := hmpR.measure_preimage hB_meas.nullMeasurableSet
    rw [← hpre, measureReal_def, measureReal_def]
    simpa only [με, ProbabilityTheory.uniformBoolCubeMeasure_def] using congrArg ENNReal.toReal hmp
  rw [hB_eq, ← integral_indicator_one hB_meas, integral_prod_symm _ Integrable.of_finite]
  have hinner : ∀ η₂ : {r : Fin s // ¬ p r} → Bool,
      ∫ η₁ : {r : Fin s // p r} → Bool,
        B.indicator (1 : ({r : Fin s // p r} → Bool) × ({r : Fin s // ¬ p r} → Bool) → ℝ)
          (η₁, η₂) ∂μ1 ≤ (2 : ℝ) ^ (-(R.card : ℝ)) := by
    intro η₂
    let S₁ : Set ({r : Fin s // p r} → Bool) := {η₁ | (η₁, η₂) ∈ B}
    have hind : (fun η₁ ↦
        B.indicator (1 : ({r : Fin s // p r} → Bool) × ({r : Fin s // ¬ p r} → Bool) → ℝ)
          (η₁, η₂)) = S₁.indicator (1 : ({r : Fin s // p r} → Bool) → ℝ) :=
      funext fun η₁ ↦ by by_cases h : (η₁, η₂) ∈ B <;> simp [S₁, h]
    rw [hind, integral_indicator_one (by rw [measurableSpace_pi_bool_eq_top]; trivial)]
    have hsub : S₁.Subsingleton := by
      intro η₁ hη₁ η₁' hη₁'
      have heq := exists_at_most_one_sign_flip_on_scales_fintype v I hdisj y R hδ b
        h_ratio h_large (fun r hr ↦ by
          simp [eR, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hr, p])
        hη₁ hη₁'
      ext ⟨r, hr⟩
      simpa [eR, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hr, p]
        using congrFun heq r
    rcases hsub.eq_empty_or_singleton with h_empty | ⟨η₀, h_sing⟩
    · rw [h_empty, measureReal_empty]; exact Real.rpow_nonneg (by norm_num) _
    · have hμ1_eq : μ1 = ProbabilityTheory.uniformBoolCubeMeasure {r : Fin s // p r} := by
        simp only [μ1, ProbabilityTheory.uniformBoolCubeMeasure_def]
        congr 1; exact Subsingleton.elim _ _
      rw [h_sing, hμ1_eq, ProbabilityTheory.uniformBoolCubeMeasure_real_singleton,
        show Fintype.card {r : Fin s // p r} = R.card from Fintype.card_coe R,
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    ∫ η₂, ∫ η₁, B.indicator (1 : ({r : Fin s // p r} → Bool) ×
          ({r : Fin s // ¬ p r} → Bool) → ℝ) (η₁, η₂) ∂μ1 ∂μ2
        ≤ ∫ _η₂ : {r : Fin s // ¬ p r} → Bool, (2 : ℝ) ^ (-(R.card : ℝ)) ∂μ2 :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦
            Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (integrable_const _) (ae_of_all _ hinner)
    _ = (2 : ℝ) ^ (-(R.card : ℝ)) := by simp [probReal_univ]

/-- General `Fintype` form of the many-scale anti-concentration inequality: if `0 < δ`,
`100 ≤ s`, and `v : ι → ℝ` contains `s` scales of size at least `10 * δ`, then for any `b : ℝ`,
`P(|⟨x, v⟩ - b| ≤ δ) ≤ exp (-s / 100)` under `uniformBoolCubeMeasure ι`. -/
theorem many_scale_anticoncentration_fintype {ι : Type*} [Fintype ι] {s : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hs : 100 ≤ s) {v : ι → ℝ} (hv : ContainsScales v s (10 * δ)) (b : ℝ) :
    (ProbabilityTheory.uniformBoolCubeMeasure ι).real
        {x : ι → Bool | |∑ i : ι, Matrix.bangSignVec x i * v i - b| ≤ δ} ≤
      Real.exp (-(s : ℝ) / 100) := by
  classical
  rcases hv with ⟨hs_pos, _, I, hdisj, hlast, hstep⟩
  let μ := ProbabilityTheory.uniformBoolCubeMeasure ι
  let με := ProbabilityTheory.uniformBoolCubeMeasure (Fin s)
  let σ : Fin s → ℝ := fun r ↦ Real.sqrt (∑ j ∈ I r, v j ^ 2)
  have hσ_decay : ∀ {r₁ r₂ : Fin s}, r₁ < r₂ → 100 * σ r₂ ≤ σ r₁ := fun {r₁ r₂} hr ↦ by
    have hpow : (100 : ℝ) ≤ (100 : ℝ) ^ (r₂.1 - r₁.1) :=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.sub_pos_of_lt hr))
    exact (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)).trans
      (scale_norm_ge_pow_mul hstep hr.le)
  have hσ_ge_10δ : ∀ r : Fin s, 10 * δ ≤ σ r := fun r ↦ by
    let last : Fin s := ⟨s - 1, Nat.sub_lt hs_pos zero_lt_one⟩
    calc 10 * δ ≤ σ last := hlast
      _ ≤ (100 : ℝ) ^ (last.1 - r.1) * σ last :=
          le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num))
      _ ≤ σ r := scale_norm_ge_pow_mul hstep (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt r.2) : r ≤ last)
  have hσ_pos : ∀ r : Fin s, 0 < σ r := fun r ↦ lt_of_lt_of_le (by positivity) (hσ_ge_10δ r)
  let Z : (ι → Bool) → Fin s → ℝ := fun y r ↦ ∑ j ∈ I r, Matrix.bangSignVec y j * v j
  let R : (ι → Bool) → Finset (Fin s) := fun y ↦
    Finset.univ.filter fun r : Fin s ↦ σ r / 5 ≤ |Z y r| ∧ |Z y r| ≤ 5 * σ r
  let X : Fin s → (ι → Bool) → ℝ := fun r y ↦ if r ∈ R y then 1 else 0
  have hX_ind : iIndepFun X μ := by
    let g : ∀ r : Fin s, (↥(I r) → Bool) → ℝ := fun r w ↦
      let val := ∑ j : ↥(I r), Matrix.bangSignVec w j * v j.1
      if σ r / 5 ≤ |val| ∧ |val| ≤ 5 * σ r then 1 else 0
    have hfun : X = fun r y ↦ g r (fun j : ↥(I r) ↦ y j.1) := by
      ext r y
      have hsum_eq : ∑ j : ↥(I r), Matrix.bangSignVec (fun k : ↥(I r) ↦ y k.1) j * v j.1 =
          ∑ j ∈ I r, Matrix.bangSignVec y j * v j := by
        rw [← Finset.sum_coe_sort (I r)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.bangSignVec_apply]
      dsimp only [X, R, Z, g]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsum_eq]
    rw [hfun]
    exact iIndepFun_disjoint_blocks_uniformBoolCube I hdisj g (fun r ↦ measurable_of_pi_bool _)
  have hR_prob : ∀ r : Fin s, (1 / 5 : ℝ) ≤ μ.real {y | r ∈ R y} := fun r ↦ by
    let u : ↥(I r) → ℝ := fun j ↦ v j.1 / σ r
    have hu_norm : ∑ j : ↥(I r), u j ^ 2 = 1 := by
      have hsum : ∑ j : ↥(I r), v j.1 ^ 2 = σ r ^ 2 := by
        rw [Finset.sum_coe_sort (I r) (fun j ↦ v j ^ 2)]
        exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
      simp_rw [u, div_pow, ← Finset.sum_div, hsum, div_self (pow_ne_zero 2 (hσ_pos r).ne')]
    have hmp_r : MeasurePreserving (fun y : ι → Bool ↦ fun j : ↥(I r) ↦ y j.1) μ
        (ProbabilityTheory.uniformBoolCubeMeasure ↥(I r)) :=
      TauCeti.measurePreserving_pi_comp_embedding _ ⟨Subtype.val, Subtype.val_injective⟩
    let T : Set (↥(I r) → Bool) :=
      {w | 1 / 5 ≤ |∑ j : ↥(I r), Matrix.bangSignVec w j * u j| ∧
        |∑ j : ↥(I r), Matrix.bangSignVec w j * u j| ≤ 5}
    have hpre : (fun y : ι → Bool ↦ fun j : ↥(I r) ↦ y j.1) ⁻¹' T = {y | r ∈ R y} := by
      ext y
      have hsum : ∑ j : ↥(I r), Matrix.bangSignVec (fun k : ↥(I r) ↦ y k.1) j * u j =
          Z y r / σ r := by
        rw [Finset.sum_div, ← Finset.sum_coe_sort (I r) fun j ↦ Matrix.bangSignVec y j * v j / σ r]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [u, Matrix.bangSignVec_apply]; ring
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, R, Finset.mem_filter, Finset.mem_univ,
        true_and, hsum, abs_div, abs_of_pos (hσ_pos r), le_div_iff₀ (hσ_pos r),
        div_le_iff₀ (hσ_pos r)]
      rw [one_div, inv_mul_eq_div]
    rw [← hpre, measureReal_def, ← Measure.map_apply hmp_r.measurable
        (by rw [measurableSpace_pi_bool_eq_top]; trivial), hmp_r.map_eq, ← measureReal_def]
    exact uniformBoolCube_scale_magnitude_interval_fintype hu_norm
  have hmean_ge : (s : ℝ) / 5 ≤ ∫ y, (∑ r : Fin s, X r y) ∂μ := by
    rw [integral_finsetSum _ fun r _ ↦ Integrable.of_finite]
    have hterm : ∀ r : Fin s, (1 / 5 : ℝ) ≤ ∫ y, X r y ∂μ := fun r ↦ by
      have hind : X r = {y : ι → Bool | r ∈ R y}.indicator (1 : (ι → Bool) → ℝ) :=
        funext fun y ↦ by by_cases hy : r ∈ R y <;> simp [X, hy]
      rw [hind, integral_indicator_one (by rw [measurableSpace_pi_bool_eq_top]; trivial)]
      exact hR_prob r
    calc (s : ℝ) / 5 = ∑ _r : Fin s, (1 / 5 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ r : Fin s, ∫ y, X r y ∂μ := Finset.sum_le_sum fun r _ ↦ hterm r
  let BadY : Set (ι → Bool) := {y | ((R y).card : ℝ) < (s : ℝ) / 60}
  have hBadY_meas : MeasurableSet BadY := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hBadY_le : μ.real BadY ≤ Real.exp (-(s : ℝ) / 20) := by
    have hsub : BadY ⊆
        {y | (11 / 60 : ℝ) * (s : ℝ) ≤ |∑ r : Fin s, X r y - ∫ y', (∑ r : Fin s, X r y') ∂μ|} := by
      intro y hy
      have hcard : ∑ r : Fin s, X r y = ((R y).card : ℝ) := by simp [X]
      have hy' : ((R y).card : ℝ) < (s : ℝ) / 60 := hy
      exact (by linarith : (11 / 60 : ℝ) * (s : ℝ) ≤
        (∫ y', (∑ r : Fin s, X r y') ∂μ) - ∑ r : Fin s, X r y).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)
    have hhoef := hX_ind.measureReal_abs_fintype_sum_sub_integral_ge_le_of_mem_Icc
      (a := fun _ ↦ (0 : ℝ)) (b := fun _ ↦ (1 : ℝ))
      (fun r ↦ (measurable_of_pi_bool (X r)).aemeasurable)
      (fun r ↦ ae_of_all _ fun y ↦ by by_cases hy : r ∈ R y <;> simp [X, hy])
      (by positivity : (0 : ℝ) ≤ (11 / 60 : ℝ) * (s : ℝ))
    simp only [sub_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hhoef
    exact ((measureReal_mono hsub).trans hhoef).trans (many_scale_numeric_hoeffding hs)
  let E : Set (ι → Bool) := {x | |∑ i : ι, Matrix.bangSignVec x i * v i - b| ≤ δ}
  let A : Set ((ι → Bool) × (Fin s → Bool)) := {p | flipVec I p.1 p.2 ∈ E}
  have hA_meas : MeasurableSet A :=
    (by rw [measurableSpace_pi_bool_eq_top]; trivial : MeasurableSet E).preimage
      Measurable.of_discrete
  have hprod_eq : (μ.prod με).real A = μ.real E := by
    rw [← integral_indicator_one hA_meas, integral_prod_symm _ Integrable.of_finite]
    have hinner : ∀ ε : Fin s → Bool,
        ∫ y : ι → Bool, A.indicator (1 : (ι → Bool) × (Fin s → Bool) → ℝ) (y, ε) ∂μ = μ.real E :=
      fun ε ↦ by
        have hind : (fun y ↦ A.indicator (1 : (ι → Bool) × (Fin s → Bool) → ℝ) (y, ε)) =
            ((fun y ↦ flipVec I y ε) ⁻¹' E).indicator (1 : (ι → Bool) → ℝ) :=
          funext fun y ↦ by by_cases hy : flipVec I y ε ∈ E <;> simp [A, hy]
        rw [hind, integral_indicator_one (by rw [measurableSpace_pi_bool_eq_top]; trivial),
          measureReal_def, ← Measure.map_apply (measurable_of_pi_bool _)
            (by rw [measurableSpace_pi_bool_eq_top]; trivial),
          map_flipVec_uniformBoolCubeMeasure, ← measureReal_def]
    simp_rw [hinner, integral_const, probReal_univ, one_smul]
  have hprod_le : (μ.prod με).real A ≤ μ.real BadY + (2 : ℝ) ^ (-(s : ℝ) / 60) := by
    rw [← integral_indicator_one hA_meas, integral_prod _ Integrable.of_finite]
    have hsplit_y : ∀ y : ι → Bool,
        ∫ ε : Fin s → Bool, A.indicator (1 : (ι → Bool) × (Fin s → Bool) → ℝ) (y, ε) ∂με ≤
          BadY.indicator (1 : (ι → Bool) → ℝ) y + (2 : ℝ) ^ (-(s : ℝ) / 60) := fun y ↦ by
      have hind : (fun ε ↦ A.indicator (1 : (ι → Bool) × (Fin s → Bool) → ℝ) (y, ε)) =
          {ε : Fin s → Bool | (y, ε) ∈ A}.indicator (1 : (Fin s → Bool) → ℝ) :=
        funext fun ε ↦ by by_cases h : (y, ε) ∈ A <;> simp [h]
      rw [hind, integral_indicator_one (by rw [measurableSpace_pi_bool_eq_top]; trivial)]
      by_cases hy : y ∈ BadY
      · simp only [Set.indicator_of_mem hy, Pi.one_apply]
        linarith [show με.real {ε | (y, ε) ∈ A} ≤ 1 from measureReal_le_one,
          show (0 : ℝ) ≤ (2 : ℝ) ^ (-(s : ℝ) / 60) from Real.rpow_nonneg (by norm_num) _]
      · simp only [Set.indicator_of_notMem hy, zero_add]
        have hy_ge : (s : ℝ) / 60 ≤ ((R y).card : ℝ) := not_lt.mp hy
        have hcond := cond_eps_many_scale_le v I hdisj y (R y) hδ b
          (fun r₁ hr₁ r₂ hr₂ hlt ↦ by
            have h1 := (Finset.mem_filter.mp hr₁).2.1
            have h2 := (Finset.mem_filter.mp hr₂).2.2
            linarith [hσ_decay hlt])
          (fun r hr ↦ by linarith [(Finset.mem_filter.mp hr).2.1, hσ_ge_10δ r])
        refine hcond.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        rw [neg_div]; linarith
    calc ∫ y, ∫ ε, A.indicator (1 : (ι → Bool) × (Fin s → Bool) → ℝ) (y, ε) ∂με ∂μ
        ≤ ∫ y, (BadY.indicator (1 : (ι → Bool) → ℝ) y + (2 : ℝ) ^ (-(s : ℝ) / 60)) ∂μ :=
            integral_mono Integrable.of_finite Integrable.of_finite hsplit_y
      _ = μ.real BadY + (2 : ℝ) ^ (-(s : ℝ) / 60) := by
            rw [integral_add Integrable.of_finite (integrable_const _),
              integral_indicator_one hBadY_meas, integral_const, probReal_univ, one_smul]
  rw [← hprod_eq]
  exact hprod_le.trans (by linarith [hBadY_le, many_scale_numeric_combine hs])

/-- **Many-scale anti-concentration**: if `0 < δ`, `100 ≤ s`, and `v : Fin n → ℝ` contains `s`
scales of size at least `10 * δ`, then for any `b : ℝ`,
`(uniformBoolCubeMeasure (Fin n)).real {x | |∑ i, Matrix.bangSignVec x i * v i - b| ≤ δ} ≤`
`exp (-s / 100)`. -/
theorem many_scale_anticoncentration {n s : ℕ} {δ : ℝ} (hδ : 0 < δ) (hs : 100 ≤ s)
    {v : Fin n → ℝ} (hv : ContainsScales v s (10 * δ)) (b : ℝ) :
    (ProbabilityTheory.uniformBoolCubeMeasure (Fin n)).real
        {x : Fin n → Bool | |∑ i : Fin n, Matrix.bangSignVec x i * v i - b| ≤ δ} ≤
      Real.exp (-(s : ℝ) / 100) :=
  many_scale_anticoncentration_fintype hδ hs hv b

end ManyScaleAntiConcentration

/-! ### Section 5: Chernoff–Hoeffding Inequality -/

section ChernoffHoeffding

/-- **Chernoff–Hoeffding inequality**: if `X : ι → Ω → ℝ` are independent random variables almost
surely taking values in `[a i, b i]`, then for every `t > 0`,
`P(|∑ i, X i - E[∑ i, X i]| ≥ t) ≤ 2 * exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2)`. -/
theorem chernoff_hoeffding {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun X P)
    (hmeas : ∀ i : ι, AEMeasurable (X i) P) {a b : ι → ℝ}
    (hbdd : ∀ i : ι, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (a i) (b i)) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |∑ i : ι, X i ω - ∫ ω', (∑ i : ι, X i ω') ∂P|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i : ι, (b i - a i) ^ 2) := by
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with hemp | ⟨i₀, -⟩
  · have huniv : ∀ i : ι, False := fun i ↦ by
      have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
      rw [hemp] at hi; exact Finset.notMem_empty i hi
    have hzero : ∀ ω : Ω, ∑ i : ι, X i ω = 0 := fun ω ↦
      Finset.sum_eq_zero fun i _ ↦ (huniv i).elim
    have hset : {ω | t ≤ |∑ i : ι, X i ω - ∫ ω', (∑ i : ι, X i ω') ∂P|} = ∅ := by
      ext ω; simp [hzero, ht.not_ge]
    rw [hset, measureReal_empty]; positivity
  · exact h_indep.measureReal_abs_fintype_sum_sub_integral_ge_le_of_mem_Icc hmeas hbdd ht.le

end ChernoffHoeffding

/-! ### Section 6: Biased Erdős–Littlewood–Offord Theorem -/

section LittlewoodOfford

private lemma bangSignVec_sum_sub_pos_of_ssubset {ι : Type*} [Fintype ι] {v : ι → ℝ} {t : ℝ}
    (ht : 0 < t) {M : Finset ι} (hvM : ∀ i, i ∈ M ↔ t ≤ |v i|) {x₁ x₂ : ι → Bool}
    (hsub : Finset.univ.filter (fun i : M ↦ if 0 < v i.1 then x₁ i.1 else !x₁ i.1) ⊂
      Finset.univ.filter (fun i : M ↦ if 0 < v i.1 then x₂ i.1 else !x₂ i.1))
    (hagree : ∀ i, i ∉ M → x₁ i = x₂ i) :
    2 * t ≤ (∑ i : ι, Matrix.bangSignVec x₂ i * v i) -
      ∑ i : ι, Matrix.bangSignVec x₁ i * v i := by
  classical
  let A := Finset.univ.filter (fun i : M ↦ if 0 < v i.1 then x₁ i.1 else !x₁ i.1)
  let B := Finset.univ.filter (fun i : M ↦ if 0 < v i.1 then x₂ i.1 else !x₂ i.1)
  change A ⊂ B at hsub
  have hdiff : (∑ i : ι, Matrix.bangSignVec x₂ i * v i) -
      (∑ i : ι, Matrix.bangSignVec x₁ i * v i) =
      ∑ i : M, (Matrix.bangSignVec x₂ i.1 - Matrix.bangSignVec x₁ i.1) * v i.1 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ M)]
    have hzero : ∑ i ∈ Finset.univ.filter (· ∉ M),
        (Matrix.bangSignVec x₂ i * v i - Matrix.bangSignVec x₁ i * v i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Matrix.bangSignVec_apply, Matrix.bangSignVec_apply,
          hagree i (Finset.mem_filter.mp hi).2, sub_self]
    have hM_eq : Finset.univ.filter (fun i : ι ↦ i ∈ M) = M := by ext i; simp
    rw [hzero, add_zero, hM_eq, ← Finset.sum_coe_sort M]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff]
  have hterm : ∀ i : M,
      ((Matrix.bangSignVec x₂ i.1 : ℝ) - Matrix.bangSignVec x₁ i.1) * v i.1 =
        if i ∈ B \ A then 2 * |v i.1| else 0 := by
    intro i
    have hvi_ge : t ≤ |v i.1| := (hvM i.1).mp i.2
    have hvi_ne : v i.1 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hvi_ge; linarith
    have hiAB : i ∈ A → i ∈ B := fun h ↦ hsub.subset h
    by_cases hpos : 0 < v i.1
    · have hiA : i ∈ A ↔ x₁ i.1 = true := by simp [A, hpos]
      have hiB : i ∈ B ↔ x₂ i.1 = true := by simp [B, hpos]
      cases hx₁ : x₁ i.1 <;> cases hx₂ : x₂ i.1
      · simp [hiA, hiB, hx₁, hx₂, Matrix.bangSignVec_apply]
      · simp only [Finset.mem_sdiff, hiA, hiB, hx₁, hx₂, Bool.false_eq_true, not_false_eq_true,
          and_self, ↓reduceIte, Matrix.bangSignVec_apply, abs_of_pos hpos]; ring
      · exact absurd (hiAB (hiA.mpr hx₁)) (by simp [hiB, hx₂])
      · simp [hiA, hiB, hx₁, hx₂, Matrix.bangSignVec_apply]
    · have hneg : v i.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hvi_ne
      have hiA : i ∈ A ↔ x₁ i.1 = false := by simp [A, hpos]
      have hiB : i ∈ B ↔ x₂ i.1 = false := by simp [B, hpos]
      cases hx₁ : x₁ i.1 <;> cases hx₂ : x₂ i.1
      · simp [hiA, hiB, hx₁, hx₂, Matrix.bangSignVec_apply]
      · exact absurd (hiAB (hiA.mpr hx₁)) (by simp [hiB, hx₂])
      · simp only [Finset.mem_sdiff, hiA, hiB, hx₁, hx₂, Bool.true_eq_false, Bool.false_eq_true,
          not_false_eq_true, and_self, ↓reduceIte, Matrix.bangSignVec_apply, abs_of_neg hneg]; ring
      · simp [hiA, hiB, hx₁, hx₂, Matrix.bangSignVec_apply]
  simp_rw [hterm]
  obtain ⟨i₀, hi₀B, hi₀A⟩ := (Finset.ssubset_iff_of_subset hsub.subset).mp hsub
  have hi₀ : i₀ ∈ B \ A := Finset.mem_sdiff.mpr ⟨hi₀B, hi₀A⟩
  have hsingle : 2 * t ≤ if i₀ ∈ B \ A then 2 * |v i₀.1| else 0 := by
    rw [ite_eq_left hi₀]; linarith [(hvM i₀.1).mp i₀.2]
  exact hsingle.trans (Finset.single_le_sum (f := fun i : M ↦
    if i ∈ B \ A then 2 * |v i.1| else 0) (fun i _ ↦ by split_ifs <;> positivity)
    (Finset.mem_univ i₀))

/-- Uniform (`p = 0`) Erdős–Littlewood–Offord inequality for any finite index type `ι`:
if `0 < t` and `m = #{i : ι | t ≤ |v i|}`, then
`(uniformBoolCubeMeasure ι).real {x | |∑ i, Matrix.bangSignVec x i * v i - b| < t} ≤`
`1 / √(m + 1)`. -/
theorem uniform_erdos_littlewood_offord_fintype {ι : Type*} [Fintype ι] (v : ι → ℝ) {t : ℝ}
    (ht : 0 < t) (b : ℝ) :
    let m : ℕ := (Finset.univ.filter fun i : ι ↦ t ≤ |v i|).card
    (ProbabilityTheory.uniformBoolCubeMeasure ι).real
        {x : ι → Bool | |∑ i : ι, Matrix.bangSignVec x i * v i - b| < t} ≤
      1 / Real.sqrt ((m : ℝ) + 1) := by
  classical
  let M : Finset ι := Finset.univ.filter fun i : ι ↦ t ≤ |v i|
  have hvM : ∀ i, i ∈ M ↔ t ≤ |v i| := fun i ↦ by simp [M]
  let T : Finset (ι → Bool) :=
    Finset.univ.filter fun x ↦ |∑ i : ι, Matrix.bangSignVec x i * v i - b| < t
  let outside : (ι → Bool) → ({i : ι // i ∉ M} → Bool) := fun x i ↦ x i.1
  let toSubset : (ι → Bool) → Finset M := fun x ↦
    Finset.univ.filter fun i : M ↦ if 0 < v i.1 then x i.1 else !x i.1
  have hfiber : ∀ y : {i : ι // i ∉ M} → Bool,
      (T.filter fun x ↦ outside x = y).card ≤ M.card.choose (M.card / 2) := by
    intro y
    let Ty := T.filter fun x ↦ outside x = y
    have hinj : Set.InjOn toSubset (Ty : Set (ι → Bool)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      ext i
      by_cases hi : i ∈ M
      · have him := Finset.ext_iff.mp heq ⟨i, hi⟩
        simp only [toSubset, Finset.mem_filter, Finset.mem_univ, true_and] at him
        split_ifs at him
        · exact Bool.eq_iff_iff.mpr him
        · exact Bool.not_inj (Bool.eq_iff_iff.mpr him)
      · exact congrFun ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
          ⟨i, hi⟩
    have hanti :
        IsAntichain (· ⊆ ·) ((Ty.image toSubset : Finset (Finset M)) : Set (Finset M)) := by
      intro A hA B hB hne hAB
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        T, Ty] at hA hB
      obtain ⟨x₁, ⟨⟨_, hx₁⟩, hy₁⟩, rfl⟩ := hA
      obtain ⟨x₂, ⟨⟨_, hx₂⟩, hy₂⟩, rfl⟩ := hB
      have h2t := bangSignVec_sum_sub_pos_of_ssubset ht hvM (lt_of_le_of_ne hAB hne)
        (fun i hi ↦ congrFun (hy₁.trans hy₂.symm) ⟨i, hi⟩)
      have hlt : |(∑ i : ι, Matrix.bangSignVec x₂ i * v i) -
          ∑ i : ι, Matrix.bangSignVec x₁ i * v i| < 2 * t := by
        rw [show (∑ i : ι, Matrix.bangSignVec x₂ i * v i) -
            ∑ i : ι, Matrix.bangSignVec x₁ i * v i =
            (∑ i : ι, Matrix.bangSignVec x₂ i * v i - b) -
              (∑ i : ι, Matrix.bangSignVec x₁ i * v i - b) by ring]
        exact (abs_sub _ _).trans_lt (by linarith)
      linarith [le_abs_self ((∑ i : ι, Matrix.bangSignVec x₂ i * v i) -
        ∑ i : ι, Matrix.bangSignVec x₁ i * v i)]
    rw [← Finset.card_image_of_injOn hinj]
    simpa [Fintype.card_coe] using hanti.sperner
  have hT_le : T.card ≤ 2 ^ (Fintype.card ι - M.card) * M.card.choose (M.card / 2) := by
    calc T.card = ∑ y : {i : ι // i ∉ M} → Bool, (T.filter fun x ↦ outside x = y).card := by
          rw [← Finset.card_eq_sum_card_fiberwise (fun x _ ↦ Finset.mem_univ (outside x))]
      _ ≤ ∑ _y : {i : ι // i ∉ M} → Bool, M.card.choose (M.card / 2) :=
          Finset.sum_le_sum fun y _ ↦ hfiber y
      _ = 2 ^ (Fintype.card ι - M.card) * M.card.choose (M.card / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul,
            Fintype.card_subtype_compl, Fintype.card_coe]
  have hcount : Real.sqrt ((M.card : ℝ) + 1) * (T.card : ℝ) ≤ 2 ^ Fintype.card ι := by
    have h1 : (T.card : ℝ) ≤ 2 ^ (Fintype.card ι - M.card) * (M.card.choose (M.card / 2) : ℝ) := by
      exact_mod_cast hT_le
    calc Real.sqrt ((M.card : ℝ) + 1) * (T.card : ℝ)
        ≤ Real.sqrt ((M.card : ℝ) + 1) *
            (2 ^ (Fintype.card ι - M.card) * (M.card.choose (M.card / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = 2 ^ (Fintype.card ι - M.card) *
          ((M.card.choose (M.card / 2) : ℝ) * Real.sqrt ((M.card : ℝ) + 1)) := by ring
      _ ≤ 2 ^ (Fintype.card ι - M.card) * 2 ^ M.card :=
          mul_le_mul_of_nonneg_left (Nat.choose_middle_mul_sqrt_le_two_pow M.card) (by positivity)
      _ = 2 ^ Fintype.card ι := by rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_univ M)]
  have hevent : {x : ι → Bool | |∑ i : ι, Matrix.bangSignVec x i * v i - b| < t} =
      (T : Set (ι → Bool)) := by ext x; simp [T]
  rw [hevent, ProbabilityTheory.uniformBoolCubeMeasure_real_finset,
    div_le_div_iff₀ (by positivity) (by positivity)]
  simpa [one_mul, mul_comm] using hcount

private noncomputable def coupledSign {n : ℕ} (p : Fin n → ℝ) (fix coin : Fin n → Bool)
    (i : Fin n) : Bool :=
  if fix i then decide (0 ≤ p i) else coin i

private lemma coupled_coord_prob (p : ℝ) (b : Bool) :
    (∑ fc : Bool × Bool,
      if (if fc.1 then decide (0 ≤ p) else fc.2) = b then
        (if fc.1 then |p| else 1 - |p|) * (2⁻¹ : ℝ)
      else 0) = if b then (1 + p) / 2 else (1 - p) / 2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases h0 : 0 ≤ p
  · cases b <;> simp [h0, abs_of_nonneg h0] <;> ring
  · cases b <;> simp [h0, abs_of_neg (not_le.mp h0)] <;> ring

private lemma map_coupledSign_eq_muP {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, |p i| ≤ 1) :
    let q : Fin n → unitInterval := fun i ↦ Set.projIcc 0 1 zero_le_one |p i|
    let μ_fix : Measure (Fin n → Bool) := ProbabilityTheory.biasedSignCubeMeasure (Fin n) q
    let μ_coin : Measure (Fin n → Bool) := ProbabilityTheory.uniformBoolCubeMeasure (Fin n)
    (μ_fix.prod μ_coin).map (fun r ↦ coupledSign p r.1 r.2) = muP p := by
  intro q μ_fix μ_coin
  have hq : ∀ i, (q i : ℝ) = |p i| := fun i ↦ coe_projIcc_of_mem ⟨abs_nonneg _, hp i⟩
  refine measureReal_eq_of_singleton_eq fun x ↦ ?_
  let S_pre : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
    Finset.univ.filter fun r ↦ coupledSign p r.1 r.2 = x
  have hpre : ((fun r : (Fin n → Bool) × (Fin n → Bool) ↦ coupledSign p r.1 r.2) ⁻¹' {x}) =
      (S_pre : Set ((Fin n → Bool) × (Fin n → Bool))) := by ext r; simp [S_pre]
  have hfin_sum : (μ_fix.prod μ_coin).real (S_pre : Set _) =
      ∑ r ∈ S_pre, (μ_fix.prod μ_coin).real {r} := by
    have hU : (S_pre : Set _) = ⋃ r ∈ S_pre, ({r} : Set _) := by ext r; simp
    rw [measureReal_def, hU, measure_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
      (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton x),
    ← measureReal_def, hpre, hfin_sum]
  let e : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
    ⟨fun r i ↦ (r.1 i, r.2 i), fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2),
      fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  let F : Fin n → Bool × Bool → ℝ := fun i fc ↦
    if (if fc.1 then decide (0 ≤ p i) else fc.2) = x i then
      (if fc.1 then |p i| else 1 - |p i|) * (2⁻¹ : ℝ) else 0
  have hterm : ∀ r : (Fin n → Bool) × (Fin n → Bool),
      (μ_fix.prod μ_coin).real {r} =
        ∏ i : Fin n, (if r.1 i then |p i| else 1 - |p i|) * (2⁻¹ : ℝ) := fun r ↦ by
    rw [show ({r} : Set ((Fin n → Bool) × (Fin n → Bool))) = {r.1} ×ˢ {r.2} by
        ext ⟨a, b⟩; simp [Prod.ext_iff],
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, ProbabilityTheory.biasedSignCubeMeasure_real_singleton,
      ProbabilityTheory.uniformBoolCubeMeasure_real_singleton, ← inv_pow,
      ← Finset.card_univ (α := Fin n), ← Finset.prod_const (b := (2⁻¹ : ℝ)) (s := Finset.univ),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [hq i]
  have hsum : ∑ r ∈ S_pre, (μ_fix.prod μ_coin).real {r} =
      ∑ r : (Fin n → Bool) × (Fin n → Bool), ∏ i : Fin n, F i (e r i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : coupledSign p r.1 r.2 = x
    · have hcond : ∀ i, (if (e r i).1 then decide (0 ≤ p i) else (e r i).2) = x i :=
        fun i ↦ congrFun hr i
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h), hterm r]
      exact Finset.prod_congr rfl fun i _ ↦ by
        dsimp [F]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hcond i) h)]; rfl
    · obtain ⟨i₀, hi₀⟩ : ∃ i, (if (e r i).1 then decide (0 ≤ p i) else (e r i).2) ≠ x i := by
        by_contra hall; push Not at hall; exact hr (funext hall)
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hr),
        Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr (fun hc ↦ absurd hc hi₀))]
  rw [hsum, Equiv.sum_comp e (fun z : Fin n → Bool × Bool ↦ ∏ i : Fin n, F i (z i)),
    ← Fintype.prod_sum F, muP_real_singleton hp]
  exact Finset.prod_congr rfl fun i _ ↦ coupled_coord_prob (p i) (x i)

private lemma chebyshev_unfixed_bad_le {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, |p i| ≤ 1 / 2)
    (M : Finset (Fin n)) (hm : 1 ≤ M.card) :
    let q : Fin n → unitInterval := fun i ↦ Set.projIcc 0 1 zero_le_one |p i|
    let μ_fix : Measure (Fin n → Bool) := ProbabilityTheory.biasedSignCubeMeasure (Fin n) q
    μ_fix.real {fix : Fin n → Bool | ((M.filter fun i ↦ fix i = false).card : ℝ) <
      (M.card : ℝ) / 4} ≤ 4 / (M.card : ℝ) := by
  classical
  intro q μ_fix
  have hm_pos : (0 : ℝ) < (M.card : ℝ) := by exact_mod_cast hm
  let X : Fin n → (Fin n → Bool) → ℝ := fun i fix ↦ if fix i = false then 1 else 0
  let S : (Fin n → Bool) → ℝ := ∑ i ∈ M, X i
  have hX_ind : iIndepFun X μ_fix :=
    (ProbabilityTheory.iIndepFun_eval_biasedSignCubeMeasure (Fin n) q).comp
      (fun _ (b : Bool) ↦ if b = false then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
  have hq_val : ∀ i, (q i : ℝ) = |p i| :=
    fun i ↦ coe_projIcc_of_mem ⟨abs_nonneg _, (hp i).trans (by norm_num)⟩
  have hX_mean : ∀ i, ∫ fix, X i fix ∂μ_fix = 1 - |p i| := fun i ↦ by
    let g : Bool → ℝ := fun b ↦ if b = false then 1 else 0
    have hev := measurePreserving_eval (fun j : Fin n ↦ bernoulliMeasure true false (q j)) i
    have hint : ∫ fix, g (fix i) ∂μ_fix = ∫ b : Bool, g b ∂bernoulliMeasure true false (q i) := by
      conv_rhs => rw [← hev.map_eq]
      exact (integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_countable g).aestronglyMeasurable).symm
    change ∫ fix, g (fix i) ∂μ_fix = 1 - |p i|
    rw [hint, ProbabilityTheory.integral_bernoulliMeasure]; simp [g, hq_val i]
  have hS_apply : ∀ fix, S fix = ((M.filter fun i ↦ fix i = false).card : ℝ) := fun fix ↦ by
    simp only [S, X, Finset.sum_apply, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  have hS_mean : (M.card : ℝ) / 2 ≤ ∫ fix, S fix ∂μ_fix := by
    have hsum_fn : S = fun fix ↦ ∑ i ∈ M, X i fix := by ext fix; simp [S, Finset.sum_apply]
    rw [hsum_fn, integral_finsetSum _ fun i _ ↦ Integrable.of_finite]
    calc (M.card : ℝ) / 2 = ∑ _i ∈ M, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ i ∈ M, ∫ fix, X i fix ∂μ_fix := Finset.sum_le_sum fun i _ ↦ by
            rw [hX_mean i]; linarith [hp i]
  have hS_var : Var[S; μ_fix] ≤ (M.card : ℝ) / 4 := by
    rw [show S = ∑ i ∈ M, X i from rfl, ProbabilityTheory.IndepFun.variance_sum
      (fun i _ ↦ MemLp.of_discrete) (fun i _ j _ hij ↦ hX_ind.indepFun hij)]
    calc ∑ i ∈ M, Var[X i; μ_fix] ≤ ∑ _i ∈ M, (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hbd := ProbabilityTheory.variance_le_sub_mul_sub (μ := μ_fix) (a := (0 : ℝ)) (b := 1)
            (ae_of_all _ fun fix ↦ by
              by_cases h : fix i = false <;> simp only [X, h, ↓reduceIte, Set.mem_Icc] <;> norm_num)
            (measurable_of_pi_bool (X i)).aemeasurable
          exact hbd.trans (by nlinarith [sq_nonneg (∫ fix, X i fix ∂μ_fix - 1 / 2)])
      _ = (M.card : ℝ) / 4 := by simp [div_eq_mul_inv]
  have hsub : {fix : Fin n → Bool | ((M.filter fun i ↦ fix i = false).card : ℝ) < (M.card : ℝ) / 4}
      ⊆ {fix | (M.card : ℝ) / 4 ≤ |S fix - ∫ fix', S fix' ∂μ_fix|} := by
    intro fix hfix
    dsimp only [Set.mem_ofPred_eq] at hfix ⊢
    rw [← hS_apply fix] at hfix
    exact (by linarith : (M.card : ℝ) / 4 ≤ (∫ fix', S fix' ∂μ_fix) - S fix).trans
      (by rw [abs_sub_comm]; exact le_abs_self _)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (μ := μ_fix) (X := S)
    MemLp.of_discrete (by positivity : (0 : ℝ) < (M.card : ℝ) / 4)
  have hcheb_real : μ_fix.real {fix | (M.card : ℝ) / 4 ≤ |S fix - ∫ fix', S fix' ∂μ_fix|} ≤
      Var[S; μ_fix] / ((M.card : ℝ) / 4) ^ 2 := by
    rw [measureReal_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg S μ_fix) (sq_nonneg _))]
  calc μ_fix.real {fix | ((M.filter fun i ↦ fix i = false).card : ℝ) < (M.card : ℝ) / 4}
      ≤ Var[S; μ_fix] / ((M.card : ℝ) / 4) ^ 2 := (measureReal_mono hsub).trans hcheb_real
    _ ≤ ((M.card : ℝ) / 4) / ((M.card : ℝ) / 4) ^ 2 :=
        div_le_div_of_nonneg_right hS_var (sq_nonneg _)
    _ = 4 / (M.card : ℝ) := by field_simp [hm_pos.ne']

/-- **Biased Erdős–Littlewood–Offord theorem**: for `v, p : Fin n → ℝ` with `∀ i, |p i| ≤ 1 / 2`,
`0 < t`, and `m = #{i | t ≤ |v i|} ≥ 1`, for any `b : ℝ`,
`(muP p).real {x | |∑ i, Matrix.bangSignVec x i * v i - b| < t} ≤ 10 / √m`. -/
theorem biased_erdos_littlewood_offord {n : ℕ} (v p : Fin n → ℝ) (hp : ∀ i, |p i| ≤ 1 / 2)
    {t : ℝ} (ht : 0 < t)
    (hm : 1 ≤ (Finset.univ.filter fun i : Fin n ↦ t ≤ |v i|).card) (b : ℝ) :
    (muP p).real {x : Fin n → Bool | |∑ i : Fin n, Matrix.bangSignVec x i * v i - b| < t} ≤
      10 / Real.sqrt ((Finset.univ.filter fun i : Fin n ↦ t ≤ |v i|).card : ℝ) := by
  classical
  let M : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ t ≤ |v i|
  let m : ℕ := M.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp1 : ∀ i, |p i| ≤ 1 := fun i ↦ (hp i).trans (by norm_num)
  let q : Fin n → unitInterval := fun i ↦ Set.projIcc 0 1 zero_le_one |p i|
  let μ_fix : Measure (Fin n → Bool) := ProbabilityTheory.biasedSignCubeMeasure (Fin n) q
  let μ_coin : Measure (Fin n → Bool) := ProbabilityTheory.uniformBoolCubeMeasure (Fin n)
  let E : Set (Fin n → Bool) := {x | |∑ i : Fin n, Matrix.bangSignVec x i * v i - b| < t}
  let A : Set ((Fin n → Bool) × (Fin n → Bool)) := {r | coupledSign p r.1 r.2 ∈ E}
  have hE_eq : (muP p).real E = (μ_fix.prod μ_coin).real A := by
    rw [← map_coupledSign_eq_muP hp1, measureReal_def,
      Measure.map_apply Measurable.of_discrete (by rw [measurableSpace_pi_bool_eq_top]; trivial),
      ← measureReal_def]
    rfl
  let BadFix : Set (Fin n → Bool) :=
    {fix | ((M.filter fun i ↦ fix i = false).card : ℝ) < (m : ℝ) / 4}
  have hBadFix_meas : MeasurableSet BadFix := by rw [measurableSpace_pi_bool_eq_top]; trivial
  have hBadFix_le : μ_fix.real BadFix ≤ 4 / (m : ℝ) := chebyshev_unfixed_bad_le p hp M hm
  have hA_meas : MeasurableSet A :=
    (by rw [measurableSpace_pi_bool_eq_top]; trivial : MeasurableSet E).preimage
      Measurable.of_discrete
  have hprod_le : (μ_fix.prod μ_coin).real A ≤ 4 / (m : ℝ) + 2 / Real.sqrt (m : ℝ) := by
    rw [← integral_indicator_one hA_meas, integral_prod _ Integrable.of_finite]
    have hsplit : ∀ fix : Fin n → Bool,
        ∫ coin : Fin n → Bool,
          A.indicator (1 : (Fin n → Bool) × (Fin n → Bool) → ℝ) (fix, coin) ∂μ_coin ≤
            BadFix.indicator (1 : (Fin n → Bool) → ℝ) fix + 2 / Real.sqrt (m : ℝ) := by
      intro fix
      have hind : (fun coin ↦ A.indicator (1 : (Fin n → Bool) × (Fin n → Bool) → ℝ) (fix, coin)) =
          {coin : Fin n → Bool | (fix, coin) ∈ A}.indicator (1 : (Fin n → Bool) → ℝ) :=
        funext fun coin ↦ by by_cases h : (fix, coin) ∈ A <;> simp [h]
      rw [hind, integral_indicator_one (by rw [measurableSpace_pi_bool_eq_top]; trivial)]
      by_cases hfix : fix ∈ BadFix
      · simp only [Set.indicator_of_mem hfix, Pi.one_apply]
        linarith [show μ_coin.real {coin | (fix, coin) ∈ A} ≤ 1 from measureReal_le_one,
          show (0 : ℝ) ≤ 2 / Real.sqrt (m : ℝ) by positivity]
      · simp only [Set.indicator_of_notMem hfix, zero_add]
        have hS_ge : (m : ℝ) / 4 ≤ ((M.filter fun i ↦ fix i = false).card : ℝ) := not_lt.mp hfix
        let Unfix : Finset (Fin n) := Finset.univ.filter fun i ↦ fix i = false
        let b' : ℝ := b - ∑ i ∈ Finset.univ.filter fun i ↦ fix i = true,
          Matrix.bangSignVec (fun j ↦ decide (0 ≤ p j)) i * v i
        have hsum_split : ∀ coin : Fin n → Bool,
            ∑ i : Fin n, Matrix.bangSignVec (coupledSign p fix coin) i * v i - b =
              (∑ i : ↥Unfix, Matrix.bangSignVec (fun j : ↥Unfix ↦ coin j.1) i * v i.1) - b' := by
          intro coin
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ fix i = false)]
          have hnot_eq : Finset.univ.filter (fun i : Fin n ↦ ¬ fix i = false) =
              Finset.univ.filter (fun i : Fin n ↦ fix i = true) := by ext i; cases fix i <;> simp
          have h1 : ∑ i ∈ Unfix, Matrix.bangSignVec (coupledSign p fix coin) i * v i =
              ∑ i : ↥Unfix, Matrix.bangSignVec (fun j : ↥Unfix ↦ coin j.1) i * v i.1 := by
            rw [← Finset.sum_coe_sort Unfix]
            exact Finset.sum_congr rfl fun i _ ↦ by
              simp [coupledSign, (Finset.mem_filter.mp i.2).2, Matrix.bangSignVec_apply]
          have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ fix i = true),
              Matrix.bangSignVec (coupledSign p fix coin) i * v i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ fix i = true),
                Matrix.bangSignVec (fun j ↦ decide (0 ≤ p j)) i * v i :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Matrix.bangSignVec_apply, Matrix.bangSignVec_apply, coupledSign,
                ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hi).2 h]
          rw [hnot_eq, h1, h2]; dsimp [b']; ring
        have hmp_u : MeasurePreserving (fun coin : Fin n → Bool ↦ fun j : ↥Unfix ↦ coin j.1) μ_coin
            (ProbabilityTheory.uniformBoolCubeMeasure ↥Unfix) :=
          TauCeti.measurePreserving_pi_comp_embedding _ ⟨Subtype.val, Subtype.val_injective⟩
        let T_u : Set (↥Unfix → Bool) :=
          {w | |∑ i : ↥Unfix, Matrix.bangSignVec w i * v i.1 - b'| < t}
        have hpre_u : (fun coin : Fin n → Bool ↦ fun j : ↥Unfix ↦ coin j.1) ⁻¹' T_u =
            {coin | (fix, coin) ∈ A} := by
          ext coin; simp only [Set.mem_preimage, Set.mem_ofPred_eq, T_u, A, E, hsum_split]
        have heq_u : μ_coin.real {coin | (fix, coin) ∈ A} =
            (ProbabilityTheory.uniformBoolCubeMeasure ↥Unfix).real T_u := by
          rw [← hpre_u, measureReal_def, ← Measure.map_apply hmp_u.measurable
            (by rw [measurableSpace_pi_bool_eq_top]; trivial), hmp_u.map_eq, ← measureReal_def]
        have hcard_eq : (Finset.univ.filter fun i : ↥Unfix ↦ t ≤ |v i.1|).card =
            (M.filter fun i ↦ fix i = false).card :=
          Finset.card_bij (fun i _ ↦ i.1)
            (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, (Finset.mem_filter.mp i.2).2⟩)
            (fun _ _ _ _ heq ↦ Subtype.ext heq)
            (fun i hi ↦ ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hi).2⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩, rfl⟩)
        have hbound_le :
            1 / Real.sqrt (((Finset.univ.filter fun i : ↥Unfix ↦ t ≤ |v i.1|).card : ℝ) + 1) ≤
              2 / Real.sqrt (m : ℝ) := by
          rw [hcard_eq]
          have hsqrt_ge : Real.sqrt (m : ℝ) / 2 ≤
              Real.sqrt (((M.filter fun i ↦ fix i = false).card : ℝ) + 1) := by
            have h1 : Real.sqrt ((m : ℝ) / 4) = Real.sqrt (m : ℝ) / 2 := by
              rw [Real.sqrt_div hm_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
            rw [← h1]; exact Real.sqrt_le_sqrt (by linarith)
          calc 1 / Real.sqrt (((M.filter fun i ↦ fix i = false).card : ℝ) + 1)
              ≤ 1 / (Real.sqrt (m : ℝ) / 2) := one_div_le_one_div_of_le (by positivity) hsqrt_ge
            _ = 2 / Real.sqrt (m : ℝ) := by ring
        rw [heq_u]
        exact (uniform_erdos_littlewood_offord_fintype (fun i : ↥Unfix ↦ v i.1) ht b').trans
          hbound_le
    calc
      ∫ fix, ∫ coin, A.indicator (1 : (Fin n → Bool) × (Fin n → Bool) → ℝ)
            (fix, coin) ∂μ_coin ∂μ_fix
          ≤ ∫ fix, (BadFix.indicator (1 : (Fin n → Bool) → ℝ) fix +
              2 / Real.sqrt (m : ℝ)) ∂μ_fix :=
            integral_mono Integrable.of_finite Integrable.of_finite hsplit
      _ = μ_fix.real BadFix + 2 / Real.sqrt (m : ℝ) := by
            rw [integral_add Integrable.of_finite (integrable_const _),
              integral_indicator_one hBadFix_meas, integral_const, probReal_univ, one_smul]
      _ ≤ 4 / (m : ℝ) + 2 / Real.sqrt (m : ℝ) := add_le_add hBadFix_le le_rfl
  have hsqrt_le_m : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsq : Real.sqrt (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by rw [Real.sq_sqrt hm_pos.le]; nlinarith
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  have h4_le : 4 / (m : ℝ) ≤ 4 / Real.sqrt (m : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hm_pos) hsqrt_le_m
  have h6_le : 4 / Real.sqrt (m : ℝ) + 2 / Real.sqrt (m : ℝ) ≤ 10 / Real.sqrt (m : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_pos.mpr hm_pos).le
  rw [hE_eq]; exact hprod_le.trans (by linarith)

end LittlewoodOfford

end Papers.arxiv_2510_16592

end
