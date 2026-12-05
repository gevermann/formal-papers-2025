module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbe De Prins, Guy Van der Sande, Peter
   Bienstman, Thomas Van Vaerenbergh, "A More Convex Ising Formulation of Max-3-Cut Using
   Higher-Order Spin Interactions", arXiv:2508.00565 (v1), https://arxiv.org/abs/2508.00565v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00565.Formulations
public import Mathlib.Topology.ContinuousOn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Analog Energy Landscapes for Max-3-Cut Ising Formulations

Formalizes the continuous spin energy landscape theorems from Section 3 and Appendices B and C
of Robbe De Prins, Guy Van der Sande, Peter Bienstman, and Thomas Van Vaerenbergh,
"A More Convex Ising Formulation of Max-3-Cut Using Higher-Order Spin Interactions"
(`arXiv:2508.00565v1`).

## Main declarations

- `Papers.arxiv_2508_00565.singleIsingEnergy`, `singleHoEnergy`, `singleRescaledIsingEnergy`:
  Single-vertex continuous energy landscapes on $\mathbb{R}^3$ (Section 3, Figs. 1–2, Appendix B).
- `Papers.arxiv_2508_00565.hoEnergy_segment_eq_neg_two_mul`: Any single-spin-flip edge between
  valid higher-order triplets forms a constant-energy (`-2 A`) barrier-free segment inside
  `[-1, 1]^3` (Fig. 1(d)).
- `Papers.arxiv_2508_00565.exists_singleIsingEnergy_ge_neg_half_of_continuous`: Any continuous
  path in `[-1, 1]^3` between two distinct one-hot ground states crosses an energy barrier of at
  least `A / 2` (Fig. 1(c)).
- `Papers.arxiv_2508_00565.singleIsingEnergy_smul_allDown_lt_quboValid_iff` and
  `Papers.arxiv_2508_00565.singleRescaledIsingEnergy_smul_allDown_lt_quboValid_iff`: Exact
  homogeneous-amplitude phase transitions at `s = 1 / 2` (Fig. 2(a)) and `s = 3 / 10`
  (Fig. 6(a)).
- `Papers.arxiv_2508_00565.hoEnergy_twoNodeGraph_smul_diff_color` (and the remaining three
  cases of Eq. 9) and `Papers.arxiv_2508_00565.hoEnergy_twoNodeGraph_smul_diff_color_lt_all`:
  Exact 4-case homogeneous-amplitude energy evaluation and universal Max-3-Cut ground-state
  dominance for all `B / A > 0` and `s ≠ 0` on two connected vertices (Appendix C, Eq. 9).
- `Papers.arxiv_2508_00565.isingEnergy_twoNodeGraph_smul_both_allDown_lt_diff_quboValid_iff`:
  Exact two-vertex Ising switching threshold `s*(B/A) = (2 A + B) / (4 A + B)`, equal to `3 / 5`
  at `B = A` and strictly increasing in `B / A` (Section 3, Fig. 3(a), Appendix C, Figs. 7–8).

## Source correspondence

- `main.tex` (,
  , , Eq. 9).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_00565

open Finset SimpleGraph

section SingleVertexLandscapes

/-- Single-vertex quadratic Ising energy on continuous spin triplet `x : Fin 3 → ℝ`
(Section 3, Figs. 1–2). -/
noncomputable def singleIsingEnergy (A : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (A / 4) * offDiagPairSum x + (A / 2) * ∑ i : Fin 3, x i

/-- Single-vertex higher-order Ising energy on continuous spin triplet `x : Fin 3 → ℝ`
(Section 3, Figs. 1–2). -/
def singleHoEnergy (A : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  A * offDiagPairSum x

/-- Single-vertex rescaled Ising energy on continuous spin triplet `x : Fin 3 → ℝ`
(Appendix B, Eq. 7). -/
noncomputable def singleRescaledIsingEnergy (A : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (A / 4) * offDiagPairSum x + (3 / 10 : ℝ) * A * ∑ i : Fin 3, x i

lemma singleIsingEnergy_def (A : ℝ) (x : Fin 3 → ℝ) :
    singleIsingEnergy A x = (A / 4) * offDiagPairSum x + (A / 2) * ∑ i : Fin 3, x i := by
  unfold singleIsingEnergy; rfl

lemma singleHoEnergy_def (A : ℝ) (x : Fin 3 → ℝ) :
    singleHoEnergy A x = A * offDiagPairSum x := by
  unfold singleHoEnergy; rfl

lemma singleRescaledIsingEnergy_def (A : ℝ) (x : Fin 3 → ℝ) :
    singleRescaledIsingEnergy A x =
      (A / 4) * offDiagPairSum x + (3 / 10 : ℝ) * A * ∑ i : Fin 3, x i := by
  unfold singleRescaledIsingEnergy; rfl

private lemma bot_unit_edgeFinset (inst : Fintype ↑(⊥ : SimpleGraph Unit).edgeSet) :
    @SimpleGraph.edgeFinset Unit ⊥ inst = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
  rw [mem_edgeFinset] at he
  simp at he

private lemma bot_unit_degree (u : Unit)
    (inst : Fintype ↑((⊥ : SimpleGraph Unit).neighborSet u)) :
    @SimpleGraph.degree Unit ⊥ u inst = 0 := by
  simp

/-- `singleIsingEnergy` coincides with `isingEnergy` on an isolated single-vertex graph. -/
theorem singleIsingEnergy_eq_isingEnergy_unit (A B : ℝ) (x : Fin 3 → ℝ) :
    singleIsingEnergy A x = isingEnergy (⊥ : SimpleGraph Unit) A B (fun _ ↦ x) := by
  rw [singleIsingEnergy_def, isingEnergy_def, bot_unit_edgeFinset]
  simp_rw [bot_unit_degree]
  simp [Finset.mul_sum]

/-- `singleHoEnergy` coincides with `hoEnergy` on an isolated single-vertex graph. -/
theorem singleHoEnergy_eq_hoEnergy_unit (A B : ℝ) (x : Fin 3 → ℝ) :
    singleHoEnergy A x = hoEnergy (⊥ : SimpleGraph Unit) A B (fun _ ↦ x) := by
  rw [singleHoEnergy_def, hoEnergy_def, bot_unit_edgeFinset]
  simp

/-- `singleRescaledIsingEnergy` coincides with `rescaledIsingEnergy` on an isolated
single-vertex graph. -/
theorem singleRescaledIsingEnergy_eq_rescaledIsingEnergy_unit (A B : ℝ) (x : Fin 3 → ℝ) :
    singleRescaledIsingEnergy A x =
      rescaledIsingEnergy (⊥ : SimpleGraph Unit) A B (fun _ ↦ x) := by
  rw [singleRescaledIsingEnergy_def, rescaledIsingEnergy_def, bot_unit_edgeFinset]
  simp_rw [bot_unit_degree]
  simp [Finset.mul_sum]
  ring

/-- Along any single-spin-flip segment
`(1 - θ) • hoValidTriplet c₁ b₁ + θ • hoValidTriplet c₂ (!b₁)` (`c₁ ≠ c₂`, `θ ∈ [0, 1]`),
the path remains inside `[-1, 1]^3` and maintains constant ground-state energy `-2 A` with zero
energy barrier (Section 3, Fig. 1(d)). -/
theorem hoEnergy_segment_eq_neg_two_mul (A : ℝ) {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂)
    (b₁ : Bool) (θ : ℝ) :
    singleHoEnergy A (fun i ↦ (1 - θ) * hoValidTriplet c₁ b₁ i +
      θ * hoValidTriplet c₂ (!b₁) i) = -2 * A := by
  rw [singleHoEnergy_def, offDiagPairSum_expand]
  fin_cases c₁ <;> fin_cases c₂ <;> cases b₁ <;> simp at hne <;>
    simp [hoValidTriplet_def] <;> ring

/-- Every point on the single-spin-flip segment between valid higher-order triplets lies inside
the unit spin cube `[-1, 1]^3` for `θ ∈ [0, 1]`. -/
theorem segment_mem_cube {c₁ c₂ : Fin 3} (b₁ : Bool) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (i : Fin 3) :
    (1 - θ) * hoValidTriplet c₁ b₁ i + θ * hoValidTriplet c₂ (!b₁) i ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 : hoValidTriplet c₁ b₁ i ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases (isSpinScalar_iff _).mp
      ((isSpinTriplet_iff _).mp (isSpinTriplet_hoValidTriplet c₁ b₁) i) with h | h <;> simp [h]
  have h2 : hoValidTriplet c₂ (!b₁) i ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases (isSpinScalar_iff _).mp
      ((isSpinTriplet_iff _).mp (isSpinTriplet_hoValidTriplet c₂ (!b₁)) i) with h | h <;> simp [h]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- At each valid one-hot corner `quboValidTriplet c`, the single-vertex quadratic Ising energy
equals `-A` (Section 3, Fig. 1(c)). -/
theorem singleIsingEnergy_quboValidTriplet (A : ℝ) (c : Fin 3) :
    singleIsingEnergy A (quboValidTriplet c) = -A := by
  rw [singleIsingEnergy_def, offDiagPairSum_quboValidTriplet, Fin.sum_univ_three]
  fin_cases c <;> simp <;> ring

private lemma singleIsingEnergy_ge_neg_half_of_coord_zero {A : ℝ} (hA : 0 < A)
    {x : Fin 3 → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1)
    {c : Fin 3} (hzero : x c = 0) :
    -A / 2 ≤ singleIsingEnergy A x := by
  rw [singleIsingEnergy_def, offDiagPairSum_expand, Fin.sum_univ_three]
  have h01 : 0 ≤ (x 0 + 1) * (x 1 + 1) :=
    mul_nonneg (by linarith [(hx 0).1]) (by linarith [(hx 1).1])
  have h12 : 0 ≤ (x 1 + 1) * (x 2 + 1) :=
    mul_nonneg (by linarith [(hx 1).1]) (by linarith [(hx 2).1])
  have h20 : 0 ≤ (x 2 + 1) * (x 0 + 1) :=
    mul_nonneg (by linarith [(hx 2).1]) (by linarith [(hx 0).1])
  have hcore : -1 ≤ x 0 * x 1 + x 1 * x 2 + x 2 * x 0 + x 0 + x 1 + x 2 := by
    fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hzero
    · rw [hzero]; linarith
    · rw [hzero]; linarith
    · rw [hzero]; linarith
  have heq_alg :
      (A / 4) * (2 * (x 0 * x 1 + x 1 * x 2 + x 2 * x 0)) + (A / 2) * (x 0 + x 1 + x 2) =
        (A / 2) * (x 0 * x 1 + x 1 * x 2 + x 2 * x 0 + x 0 + x 1 + x 2) := by ring
  rw [heq_alg]
  nlinarith

/-- Any continuous path in `[-1, 1]^3` connecting two distinct valid one-hot ground states of the
single-vertex quadratic Ising landscape (`A > 0`) must reach energy at least `-A / 2 > -A`,
proving the presence of an unavoidable energy barrier of height at least `A / 2`
(Section 3, Fig. 1(c)). -/
theorem exists_singleIsingEnergy_ge_neg_half_of_continuous {A : ℝ} (hA : 0 < A)
    {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) {γ : ℝ → Fin 3 → ℝ}
    (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hcube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, γ t i ∈ Set.Icc (-1 : ℝ) 1)
    (h0 : γ 0 = quboValidTriplet c₁) (h1 : γ 1 = quboValidTriplet c₂) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, -A / 2 ≤ singleIsingEnergy A (γ t) := by
  let g : ℝ → ℝ := fun t ↦ γ t c₁
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuous_apply c₁).comp_continuousOn hcont
  have hg0 : g 0 = 1 := by simp [g, h0]
  have hg1 : g 1 = -1 := by simp [g, h1, quboValidTriplet_of_ne hne]
  have hzero : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := by
    rw [hg0, hg1]; norm_num
  obtain ⟨t₀, ht₀, hgt₀⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg_cont hzero
  exact ⟨t₀, ht₀, singleIsingEnergy_ge_neg_half_of_coord_zero hA (hcube t₀ ht₀) hgt₀⟩

/-- Homogeneous-amplitude Ising energy along `s • allDownTriplet` (`↓ ↓ ↓`, Fig. 2(a)). -/
theorem singleIsingEnergy_smul_allDown (A s : ℝ) :
    singleIsingEnergy A (fun i ↦ s * allDownTriplet i) = (3 * A / 2) * s * (s - 1) := by
  rw [singleIsingEnergy_def, offDiagPairSum_expand, Fin.sum_univ_three]
  simp; ring

/-- Homogeneous-amplitude Ising energy along valid one-hot rays `s • quboValidTriplet c`
(Fig. 2(a)). -/
theorem singleIsingEnergy_smul_quboValid (A s : ℝ) (c : Fin 3) :
    singleIsingEnergy A (fun i ↦ s * quboValidTriplet c i) = -(A / 2) * s * (s + 1) := by
  rw [singleIsingEnergy_def, offDiagPairSum_expand, Fin.sum_univ_three]
  fin_cases c <;> simp <;> ring

/-- Homogeneous-amplitude Ising energy along two-up rays `s • (-quboValidTriplet c)`
(Fig. 2(a)). -/
theorem singleIsingEnergy_smul_twoUp (A s : ℝ) (c : Fin 3) :
    singleIsingEnergy A (fun i ↦ s * (-quboValidTriplet c i)) = -(A / 2) * s * (s - 1) := by
  rw [singleIsingEnergy_def, offDiagPairSum_expand, Fin.sum_univ_three]
  fin_cases c <;> simp <;> ring

/-- Homogeneous-amplitude Ising energy along `s • allUpTriplet` (`↑ ↑ ↑`, Fig. 2(a)). -/
theorem singleIsingEnergy_smul_allUp (A s : ℝ) :
    singleIsingEnergy A (fun i ↦ s * allUpTriplet i) = (3 * A / 2) * s * (s + 1) := by
  rw [singleIsingEnergy_def, offDiagPairSum_expand, Fin.sum_univ_three]
  simp; ring

/-- Exact amplitude threshold `s = 1 / 2` for the single-vertex quadratic Ising landscape:
for `A > 0` and `0 < s`, the invalid all-down state `↓ ↓ ↓` has strictly lower energy than the
valid one-hot states iff `s < 1 / 2` (Section 3, Fig. 2(a)). -/
theorem singleIsingEnergy_smul_allDown_lt_quboValid_iff {A s : ℝ} (hA : 0 < A) (hs : 0 < s)
    (c : Fin 3) :
    singleIsingEnergy A (fun i ↦ s * allDownTriplet i) <
      singleIsingEnergy A (fun i ↦ s * quboValidTriplet c i) ↔ s < 1 / 2 := by
  rw [singleIsingEnergy_smul_allDown, singleIsingEnergy_smul_quboValid]
  have hdiff :
      (3 * A / 2) * s * (s - 1) - -(A / 2) * s * (s + 1) = A * s * (2 * s - 1) := by ring
  constructor
  · intro h
    have hneg : A * s * (2 * s - 1) < 0 := by linarith
    have hAs : 0 < A * s := mul_pos hA hs
    by_contra hge
    push Not at hge
    nlinarith
  · intro hs2
    have hAs : 0 < A * s := mul_pos hA hs
    have h2s : 2 * s - 1 < 0 := by linarith
    have hneg : A * s * (2 * s - 1) < 0 := mul_neg_of_pos_of_neg hAs h2s
    linarith

/-- Homogeneous-amplitude higher-order Ising energy along valid rays `s • hoValidTriplet c b`
(Section 3, Fig. 2(b)). -/
theorem singleHoEnergy_smul_hoValid (A s : ℝ) (c : Fin 3) (b : Bool) :
    singleHoEnergy A (fun i ↦ s * hoValidTriplet c b i) = -2 * A * s ^ 2 := by
  rw [singleHoEnergy_def, offDiagPairSum_expand]
  fin_cases c <;> cases b <;> simp [hoValidTriplet_def] <;> ring

/-- Homogeneous-amplitude higher-order Ising energy along invalid rays `s • (±1, ±1, ±1)`
(Section 3, Fig. 2(b)). -/
theorem singleHoEnergy_smul_invalid (A s : ℝ) {t : Fin 3 → ℝ}
    (ht : t = allUpTriplet ∨ t = allDownTriplet) :
    singleHoEnergy A (fun i ↦ s * t i) = 6 * A * s ^ 2 := by
  rw [singleHoEnergy_def, offDiagPairSum_expand]
  rcases ht with rfl | rfl <;> simp <;> ring

/-- For the single-vertex higher-order Ising landscape (`A > 0`), valid states strictly dominate
invalid states across ALL nonzero spin amplitudes `s ≠ 0` (Section 3, Fig. 2(b)). -/
theorem singleHoEnergy_smul_hoValid_lt_invalid {A s : ℝ} (hA : 0 < A) (hs : s ≠ 0)
    (c : Fin 3) (b : Bool) {t : Fin 3 → ℝ} (ht : t = allUpTriplet ∨ t = allDownTriplet) :
    singleHoEnergy A (fun i ↦ s * hoValidTriplet c b i) <
      singleHoEnergy A (fun i ↦ s * t i) := by
  rw [singleHoEnergy_smul_hoValid, singleHoEnergy_smul_invalid A s ht]
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  nlinarith

/-- Homogeneous-amplitude rescaled Ising energy along `s • allDownTriplet`
(Appendix B, Fig. 6(a)). -/
theorem singleRescaledIsingEnergy_smul_allDown (A s : ℝ) :
    singleRescaledIsingEnergy A (fun i ↦ s * allDownTriplet i) =
      (3 * A / 2) * s ^ 2 - (9 * A / 10) * s := by
  rw [singleRescaledIsingEnergy_def, offDiagPairSum_expand, Fin.sum_univ_three]
  simp; ring

/-- Homogeneous-amplitude rescaled Ising energy along valid one-hot rays `s • quboValidTriplet c`
(Appendix B, Fig. 6(a)). -/
theorem singleRescaledIsingEnergy_smul_quboValid (A s : ℝ) (c : Fin 3) :
    singleRescaledIsingEnergy A (fun i ↦ s * quboValidTriplet c i) =
      -(A / 2) * s ^ 2 - (3 * A / 10) * s := by
  rw [singleRescaledIsingEnergy_def, offDiagPairSum_expand, Fin.sum_univ_three]
  fin_cases c <;> simp <;> ring

/-- Rescaling linear Ising terms by `0.6 = 3 / 5` shifts the single-vertex amplitude switching
threshold from `s = 1 / 2` to `s = 3 / 10` (Appendix B, Fig. 6(a)). -/
theorem singleRescaledIsingEnergy_smul_allDown_lt_quboValid_iff {A s : ℝ} (hA : 0 < A)
    (hs : 0 < s) (c : Fin 3) :
    singleRescaledIsingEnergy A (fun i ↦ s * allDownTriplet i) <
      singleRescaledIsingEnergy A (fun i ↦ s * quboValidTriplet c i) ↔ s < 3 / 10 := by
  rw [singleRescaledIsingEnergy_smul_allDown, singleRescaledIsingEnergy_smul_quboValid]
  have hdiff :
      ((3 * A / 2) * s ^ 2 - (9 * A / 10) * s) - (-(A / 2) * s ^ 2 - (3 * A / 10) * s) =
        A * s * (2 * s - 3 / 5) := by ring
  constructor
  · intro h
    have hneg : A * s * (2 * s - 3 / 5) < 0 := by linarith
    have hAs : 0 < A * s := mul_pos hA hs
    by_contra hge
    push Not at hge
    nlinarith
  · intro hs3
    have hAs : 0 < A * s := mul_pos hA hs
    have h2s : 2 * s - 3 / 5 < 0 := by linarith
    have hneg : A * s * (2 * s - 3 / 5) < 0 := mul_neg_of_pos_of_neg hAs h2s
    linarith

end SingleVertexLandscapes

section TwoConnectedVerticesLandscapes

/-- Graph consisting of two connected vertices `0, 1 : Fin 2` joined by a single edge
(Section 3, Fig. 3, and Appendix C). -/
abbrev twoNodeGraph : SimpleGraph (Fin 2) := ⊤

private lemma twoNodeGraph_edgeFinset : twoNodeGraph.edgeFinset = {s(0, 1)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v <;> decide

private lemma twoNodeGraph_degree (v : Fin 2) : twoNodeGraph.degree v = 1 := by
  fin_cases v <;> decide

/-- Case 1 of Eq. 9 (Appendix C): homogeneous-amplitude higher-order Ising energy for two
connected vertices assigned distinct valid colors (`color 1 ≠ color 2`). -/
theorem hoEnergy_twoNodeGraph_smul_diff_color (A B s : ℝ) {c₀ c₁ : Fin 3} (hne : c₀ ≠ c₁)
    (b₀ b₁ : Bool) :
    hoEnergy twoNodeGraph A B
      (fun v i ↦ s * (if v = 0 then hoValidTriplet c₀ b₀ i else hoValidTriplet c₁ b₁ i)) =
      -4 * A * s ^ 2 - 2 * B * s ^ 4 := by
  rw [hoEnergy_def, Fin.sum_univ_two, twoNodeGraph_edgeFinset, Finset.sum_singleton]
  simp only [↓reduceIte, one_ne_zero, Sym2.lift_mk]
  have hv₀ : offDiagPairSum (fun i ↦ s * hoValidTriplet c₀ b₀ i) = -2 * s ^ 2 := by
    rw [offDiagPairSum_expand]
    fin_cases c₀ <;> cases b₀ <;> simp [hoValidTriplet_def] <;> ring
  have hv₁ : offDiagPairSum (fun i ↦ s * hoValidTriplet c₁ b₁ i) = -2 * s ^ 2 := by
    rw [offDiagPairSum_expand]
    fin_cases c₁ <;> cases b₁ <;> simp [hoValidTriplet_def] <;> ring
  have he : hoEdgePairSum (fun i ↦ s * hoValidTriplet c₀ b₀ i)
      (fun i ↦ s * hoValidTriplet c₁ b₁ i) = -2 * s ^ 4 := by
    rw [hoEdgePairSum_def, offDiagPairSum_expand]
    fin_cases c₀ <;> fin_cases c₁ <;> cases b₀ <;> cases b₁ <;> simp at hne <;>
      simp [hoValidTriplet_def] <;> ring
  rw [hv₀, hv₁, he]
  ring

/-- Case 2 of Eq. 9 (Appendix C): homogeneous-amplitude higher-order Ising energy for two
connected vertices assigned the same valid color (`color 1 = color 2`). -/
theorem hoEnergy_twoNodeGraph_smul_same_color (A B s : ℝ) (c : Fin 3) (b₀ b₁ : Bool) :
    hoEnergy twoNodeGraph A B
      (fun v i ↦ s * (if v = 0 then hoValidTriplet c b₀ i else hoValidTriplet c b₁ i)) =
      -4 * A * s ^ 2 + 6 * B * s ^ 4 := by
  rw [hoEnergy_def, Fin.sum_univ_two, twoNodeGraph_edgeFinset, Finset.sum_singleton]
  simp only [↓reduceIte, one_ne_zero, Sym2.lift_mk]
  have hv₀ : offDiagPairSum (fun i ↦ s * hoValidTriplet c b₀ i) = -2 * s ^ 2 := by
    rw [offDiagPairSum_expand]
    fin_cases c <;> cases b₀ <;> simp [hoValidTriplet_def] <;> ring
  have hv₁ : offDiagPairSum (fun i ↦ s * hoValidTriplet c b₁ i) = -2 * s ^ 2 := by
    rw [offDiagPairSum_expand]
    fin_cases c <;> cases b₁ <;> simp [hoValidTriplet_def] <;> ring
  have he : hoEdgePairSum (fun i ↦ s * hoValidTriplet c b₀ i)
      (fun i ↦ s * hoValidTriplet c b₁ i) = 6 * s ^ 4 := by
    rw [hoEdgePairSum_def, offDiagPairSum_expand]
    fin_cases c <;> cases b₀ <;> cases b₁ <;> simp [hoValidTriplet_def] <;> ring
  rw [hv₀, hv₁, he]
  ring

/-- Case 3 of Eq. 9 (Appendix C): homogeneous-amplitude higher-order Ising energy when
vertex `0` has a valid color and vertex `1` has an undefined color (`allUpTriplet` or
`allDownTriplet`). -/
theorem hoEnergy_twoNodeGraph_smul_valid_invalid (A B s : ℝ) (c : Fin 3) (b : Bool)
    {t : Fin 3 → ℝ} (ht : t = allUpTriplet ∨ t = allDownTriplet) :
    hoEnergy twoNodeGraph A B
      (fun v i ↦ s * (if v = 0 then hoValidTriplet c b i else t i)) =
      4 * A * s ^ 2 - 2 * B * s ^ 4 := by
  rw [hoEnergy_def, Fin.sum_univ_two, twoNodeGraph_edgeFinset, Finset.sum_singleton]
  simp only [↓reduceIte, one_ne_zero, Sym2.lift_mk]
  have hv₀ : offDiagPairSum (fun i ↦ s * hoValidTriplet c b i) = -2 * s ^ 2 := by
    rw [offDiagPairSum_expand]
    fin_cases c <;> cases b <;> simp [hoValidTriplet_def] <;> ring
  have hv₁ : offDiagPairSum (fun i ↦ s * t i) = 6 * s ^ 2 := by
    rw [offDiagPairSum_expand]
    rcases ht with rfl | rfl <;> simp <;> ring
  have he : hoEdgePairSum (fun i ↦ s * hoValidTriplet c b i) (fun i ↦ s * t i) = -2 * s ^ 4 := by
    rw [hoEdgePairSum_def, offDiagPairSum_expand]
    rcases ht with rfl | rfl <;> fin_cases c <;> cases b <;>
      simp [hoValidTriplet_def] <;> ring
  rw [hv₀, hv₁, he]
  ring

/-- Case 4 of Eq. 9 (Appendix C): homogeneous-amplitude higher-order Ising energy when both
vertices have undefined colors (`allUpTriplet` or `allDownTriplet`). -/
theorem hoEnergy_twoNodeGraph_smul_both_invalid (A B s : ℝ) {t₀ t₁ : Fin 3 → ℝ}
    (ht₀ : t₀ = allUpTriplet ∨ t₀ = allDownTriplet)
    (ht₁ : t₁ = allUpTriplet ∨ t₁ = allDownTriplet) :
    hoEnergy twoNodeGraph A B (fun v i ↦ s * (if v = 0 then t₀ i else t₁ i)) =
      12 * A * s ^ 2 + 6 * B * s ^ 4 := by
  rw [hoEnergy_def, Fin.sum_univ_two, twoNodeGraph_edgeFinset, Finset.sum_singleton]
  simp only [↓reduceIte, one_ne_zero, Sym2.lift_mk]
  have hv₀ : offDiagPairSum (fun i ↦ s * t₀ i) = 6 * s ^ 2 := by
    rw [offDiagPairSum_expand]
    rcases ht₀ with rfl | rfl <;> simp <;> ring
  have hv₁ : offDiagPairSum (fun i ↦ s * t₁ i) = 6 * s ^ 2 := by
    rw [offDiagPairSum_expand]
    rcases ht₁ with rfl | rfl <;> simp <;> ring
  have he : hoEdgePairSum (fun i ↦ s * t₀ i) (fun i ↦ s * t₁ i) = 6 * s ^ 4 := by
    rw [hoEdgePairSum_def, offDiagPairSum_expand]
    rcases ht₀ with rfl | rfl <;> rcases ht₁ with rfl | rfl <;> simp <;> ring
  rw [hv₀, hv₁, he]
  ring

/-- Universal ground-state optimality of the Max-3-Cut configuration on two connected vertices
for the higher-order Ising formulation (Appendix C, Eq. 9): for ALL `A > 0`, `B > 0` (any
`B / A > 0`), and ALL nonzero amplitudes `s ≠ 0`, the distinct-color energy `-4 A s^2 - 2 B s^4`
is strictly less than every competing homogeneous-amplitude state. -/
theorem hoEnergy_twoNodeGraph_smul_diff_color_lt_all {A B s : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hs : s ≠ 0) {σ : Fin 2 → Fin 3 → ℝ} (hσ : IsSpinConfig σ)
    (hnot_diff : ¬ ∃ (c₀ c₁ : Fin 3) (b₀ b₁ : Bool),
      c₀ ≠ c₁ ∧ σ 0 = hoValidTriplet c₀ b₀ ∧ σ 1 = hoValidTriplet c₁ b₁) :
    -4 * A * s ^ 2 - 2 * B * s ^ 4 < hoEnergy twoNodeGraph A B (fun v i ↦ s * σ v i) := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hs4 : 0 < s ^ 4 := by positivity
  have hσ0 : IsSpinTriplet (σ 0) := (isSpinTriplet_iff _).mpr ((isSpinConfig_iff σ).mp hσ 0)
  have hσ1 : IsSpinTriplet (σ 1) := (isSpinTriplet_iff _).mpr ((isSpinConfig_iff σ).mp hσ 1)
  by_cases hv0 : IsHoValidTriplet (σ 0) <;> by_cases hv1 : IsHoValidTriplet (σ 1)
  · rcases (isHoValidTriplet_iff _).mp hv0 with ⟨c₀, b₀, hc₀⟩
    rcases (isHoValidTriplet_iff _).mp hv1 with ⟨c₁, b₁, hc₁⟩
    have hceq : c₀ = c₁ := by
      by_contra hne
      exact hnot_diff ⟨c₀, c₁, b₀, b₁, hne, hc₀, hc₁⟩
    subst hceq
    have hfun : (fun v i ↦ s * σ v i) =
        (fun v i ↦ s * (if v = 0 then hoValidTriplet c₀ b₀ i else hoValidTriplet c₀ b₁ i)) := by
      ext v i; fin_cases v <;> simp [hc₀, hc₁]
    rw [hfun, hoEnergy_twoNodeGraph_smul_same_color]
    nlinarith
  · rcases (isHoValidTriplet_iff _).mp hv0 with ⟨c₀, b₀, hc₀⟩
    have hinv1 := (isHoValidTriplet_iff_ne_allUp_allDown hσ1).not.mp hv1
    push Not at hinv1
    have ht1 : σ 1 = allUpTriplet ∨ σ 1 = allDownTriplet := by
      by_cases hup : σ 1 = allUpTriplet
      · exact Or.inl hup
      · exact Or.inr (hinv1 hup)
    have hfun : (fun v i ↦ s * σ v i) =
        (fun v i ↦ s * (if v = 0 then hoValidTriplet c₀ b₀ i else σ 1 i)) := by
      ext v i; fin_cases v <;> simp [hc₀]
    rw [hfun, hoEnergy_twoNodeGraph_smul_valid_invalid A B s c₀ b₀ ht1]
    nlinarith
  · rcases (isHoValidTriplet_iff _).mp hv1 with ⟨c₁, b₁, hc₁⟩
    have hinv0 := (isHoValidTriplet_iff_ne_allUp_allDown hσ0).not.mp hv0
    push Not at hinv0
    have ht0 : σ 0 = allUpTriplet ∨ σ 0 = allDownTriplet := by
      by_cases hup : σ 0 = allUpTriplet
      · exact Or.inl hup
      · exact Or.inr (hinv0 hup)
    have hswap : hoEnergy twoNodeGraph A B (fun v i ↦ s * σ v i) =
        hoEnergy twoNodeGraph A B
          (fun v i ↦ s * (if v = 0 then hoValidTriplet c₁ b₁ i else σ 0 i)) := by
      rw [hoEnergy_def, hoEnergy_def, Fin.sum_univ_two, Fin.sum_univ_two, twoNodeGraph_edgeFinset,
        Finset.sum_singleton, Finset.sum_singleton]
      simp only [↓reduceIte, one_ne_zero, Sym2.lift_mk, hc₁]
      rw [hoEdgePairSum_symm]
      ring
    rw [hswap, hoEnergy_twoNodeGraph_smul_valid_invalid A B s c₁ b₁ ht0]
    nlinarith
  · have hinv0 := (isHoValidTriplet_iff_ne_allUp_allDown hσ0).not.mp hv0
    have hinv1 := (isHoValidTriplet_iff_ne_allUp_allDown hσ1).not.mp hv1
    push Not at hinv0 hinv1
    have ht0 : σ 0 = allUpTriplet ∨ σ 0 = allDownTriplet := by
      by_cases hup : σ 0 = allUpTriplet
      · exact Or.inl hup
      · exact Or.inr (hinv0 hup)
    have ht1 : σ 1 = allUpTriplet ∨ σ 1 = allDownTriplet := by
      by_cases hup : σ 1 = allUpTriplet
      · exact Or.inl hup
      · exact Or.inr (hinv1 hup)
    have hfun : (fun v i ↦ s * σ v i) =
        (fun v i ↦ s * (if v = 0 then σ 0 i else σ 1 i)) := by
      ext v i; fin_cases v <;> simp
    rw [hfun, hoEnergy_twoNodeGraph_smul_both_invalid A B s ht0 ht1]
    nlinarith

/-- Homogeneous-amplitude quadratic Ising energy on two connected vertices when both triplets
are in the invalid all-down state `↓ ↓ ↓` (Section 3, Fig. 3(a), and Appendix C). -/
theorem isingEnergy_twoNodeGraph_smul_both_allDown (A B s : ℝ) :
    isingEnergy twoNodeGraph A B (fun _ i ↦ s * allDownTriplet i) =
      (3 / 4 : ℝ) * (4 * A + B) * s ^ 2 - (3 / 2 : ℝ) * (2 * A + B) * s := by
  rw [isingEnergy_def, Fin.sum_univ_two, twoNodeGraph_edgeFinset, Finset.sum_singleton]
  simp only [twoNodeGraph_degree, Nat.cast_one, mul_one, Sym2.lift_mk, Fin.sum_univ_three,
    allDownTriplet_apply]
  rw [offDiagPairSum_expand]
  simp; ring

/-- Homogeneous-amplitude quadratic Ising energy on two connected vertices when the two triplets
are valid one-hot states of distinct colors (`c₀ ≠ c₁`, Max-3-Cut solution, Fig. 3(a)). -/
theorem isingEnergy_twoNodeGraph_smul_diff_quboValid (A B s : ℝ) {c₀ c₁ : Fin 3}
    (hne : c₀ ≠ c₁) :
    isingEnergy twoNodeGraph A B
      (fun v i ↦ s * (if v = 0 then quboValidTriplet c₀ i else quboValidTriplet c₁ i)) =
      -(A + B / 4) * s ^ 2 - (A + B / 2) * s := by
  rw [isingEnergy_def, Fin.sum_univ_two, twoNodeGraph_edgeFinset, Finset.sum_singleton]
  simp only [twoNodeGraph_degree, Nat.cast_one, mul_one, ↓reduceIte, one_ne_zero, Sym2.lift_mk,
    Fin.sum_univ_three]
  rw [offDiagPairSum_expand, offDiagPairSum_expand]
  fin_cases c₀ <;> fin_cases c₁ <;> simp at hne <;> simp <;> ring

/-- Exact switching threshold `s*(B/A) = (2 A + B) / (4 A + B)` for two connected vertices
under the quadratic Ising formulation (Section 3, Fig. 3(a), and Appendix C): for `A > 0`,
`B > 0`, and `0 < s`, the invalid `↓ ↓ ↓` configuration has strictly lower energy than the
valid Max-3-Cut configuration iff `s < (2 A + B) / (4 A + B)`. -/
theorem isingEnergy_twoNodeGraph_smul_both_allDown_lt_diff_quboValid_iff {A B s : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) {c₀ c₁ : Fin 3} (hne : c₀ ≠ c₁) :
    isingEnergy twoNodeGraph A B (fun _ i ↦ s * allDownTriplet i) <
      isingEnergy twoNodeGraph A B
        (fun v i ↦ s * (if v = 0 then quboValidTriplet c₀ i else quboValidTriplet c₁ i)) ↔
      s < (2 * A + B) / (4 * A + B) := by
  rw [isingEnergy_twoNodeGraph_smul_both_allDown,
    isingEnergy_twoNodeGraph_smul_diff_quboValid A B s hne]
  have hden : 0 < 4 * A + B := by linarith
  have hdiff :
      ((3 / 4 : ℝ) * (4 * A + B) * s ^ 2 - (3 / 2 : ℝ) * (2 * A + B) * s) -
        (-(A + B / 4) * s ^ 2 - (A + B / 2) * s) =
        s * ((4 * A + B) * s - (2 * A + B)) := by ring
  constructor
  · intro h
    have hneg : s * ((4 * A + B) * s - (2 * A + B)) < 0 := by linarith
    by_contra hge
    push Not at hge
    have hfac : 2 * A + B ≤ s * (4 * A + B) := (div_le_iff₀ hden).mp hge
    nlinarith
  · intro hs_lt
    have hfac : s * (4 * A + B) < 2 * A + B := (lt_div_iff₀ hden).mp hs_lt
    have hneg : s * ((4 * A + B) * s - (2 * A + B)) < 0 :=
      mul_neg_of_pos_of_neg hs (by linarith)
    linarith

/-- At `B / A = 1` (`B = A`), the two-vertex quadratic Ising ground-state switching amplitude
equals `3 / 5 = 0.6` (Section 3, Fig. 3(a)). -/
theorem isingSwitchAmplitude_eq_at_one {A : ℝ} (hA : A ≠ 0) :
    (2 * A + A) / (4 * A + A) = (3 / 5 : ℝ) := by
  have h5A : 5 * A ≠ 0 := mul_ne_zero (by norm_num) hA
  calc
    (2 * A + A) / (4 * A + A) = (3 * A) / (5 * A) := by ring
    _ = 3 / 5 := mul_div_mul_right 3 5 hA

/-- Increasing the interaction ratio `r = B / A > 0` strictly increases the switching amplitude
`(2 + r) / (4 + r)`, enlarging the small-amplitude region where the invalid `↓ ↓ ↓` state
is the ground state (Appendix C, Figs. 7–8). -/
theorem isingSwitchAmplitude_strictMono {r₁ r₂ : ℝ} (hr₁ : -4 < r₁) (hr₁₂ : r₁ < r₂) :
    (2 + r₁) / (4 + r₁) < (2 + r₂) / (4 + r₂) := by
  have hd₁ : 0 < 4 + r₁ := by linarith
  have hd₂ : 0 < 4 + r₂ := by linarith
  rw [div_lt_div_iff₀ hd₁ hd₂]
  nlinarith

/-- Homogeneous-amplitude rescaled Ising energy on two connected vertices when both triplets
are in the invalid all-down state `↓ ↓ ↓` (Appendix B, Fig. 6(b)). -/
theorem rescaledIsingEnergy_twoNodeGraph_smul_both_allDown (A B s : ℝ) :
    rescaledIsingEnergy twoNodeGraph A B (fun _ i ↦ s * allDownTriplet i) =
      (3 / 4 : ℝ) * (4 * A + B) * s ^ 2 - (9 / 10 : ℝ) * (2 * A + B) * s := by
  rw [rescaledIsingEnergy_def, Fin.sum_univ_two, twoNodeGraph_edgeFinset, Finset.sum_singleton]
  simp only [twoNodeGraph_degree, Nat.cast_one, mul_one, Sym2.lift_mk, Fin.sum_univ_three,
    allDownTriplet_apply]
  rw [offDiagPairSum_expand]
  simp; ring

/-- Homogeneous-amplitude rescaled Ising energy on two connected vertices when the two
triplets are valid one-hot states of distinct colors (`c₀ ≠ c₁`, Appendix B, Fig. 6(b)). -/
theorem rescaledIsingEnergy_twoNodeGraph_smul_diff_quboValid (A B s : ℝ) {c₀ c₁ : Fin 3}
    (hne : c₀ ≠ c₁) :
    rescaledIsingEnergy twoNodeGraph A B
      (fun v i ↦ s * (if v = 0 then quboValidTriplet c₀ i else quboValidTriplet c₁ i)) =
      -(A + B / 4) * s ^ 2 - (3 / 5 : ℝ) * (A + B / 2) * s := by
  rw [rescaledIsingEnergy_def, Fin.sum_univ_two, twoNodeGraph_edgeFinset, Finset.sum_singleton]
  simp only [twoNodeGraph_degree, Nat.cast_one, mul_one, ↓reduceIte, one_ne_zero, Sym2.lift_mk,
    Fin.sum_univ_three]
  rw [offDiagPairSum_expand, offDiagPairSum_expand]
  fin_cases c₀ <;> fin_cases c₁ <;> simp at hne <;> simp <;> ring

/-- Exact switching threshold `s*_res(B/A) = (3 / 5) * ((2 A + B) / (4 A + B))` for two
connected vertices under the rescaled Ising formulation (Appendix B, Fig. 6(b)). -/
theorem rescaledIsingEnergy_twoNodeGraph_smul_both_allDown_lt_diff_quboValid_iff {A B s : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) {c₀ c₁ : Fin 3} (hne : c₀ ≠ c₁) :
    rescaledIsingEnergy twoNodeGraph A B (fun _ i ↦ s * allDownTriplet i) <
      rescaledIsingEnergy twoNodeGraph A B
        (fun v i ↦ s * (if v = 0 then quboValidTriplet c₀ i else quboValidTriplet c₁ i)) ↔
      s < (3 / 5 : ℝ) * ((2 * A + B) / (4 * A + B)) := by
  rw [rescaledIsingEnergy_twoNodeGraph_smul_both_allDown,
    rescaledIsingEnergy_twoNodeGraph_smul_diff_quboValid A B s hne]
  have hden : 0 < 4 * A + B := by linarith
  have hdiff :
      ((3 / 4 : ℝ) * (4 * A + B) * s ^ 2 - (9 / 10 : ℝ) * (2 * A + B) * s) -
        (-(A + B / 4) * s ^ 2 - (3 / 5 : ℝ) * (A + B / 2) * s) =
        s * ((4 * A + B) * s - (3 / 5 : ℝ) * (2 * A + B)) := by ring
  constructor
  · intro h
    have hneg : s * ((4 * A + B) * s - (3 / 5 : ℝ) * (2 * A + B)) < 0 := by linarith
    by_contra hge
    push Not at hge
    have hfac : (3 / 5 : ℝ) * (2 * A + B) ≤ s * (4 * A + B) := by
      have hdiv : (3 / 5 : ℝ) * (2 * A + B) / (4 * A + B) ≤ s := by
        simpa [mul_div_assoc] using hge
      exact (div_le_iff₀ hden).mp hdiv
    nlinarith
  · intro hs_lt
    have hdiv : s < (3 / 5 : ℝ) * (2 * A + B) / (4 * A + B) := by
      simpa [mul_div_assoc] using hs_lt
    have hfac : s * (4 * A + B) < (3 / 5 : ℝ) * (2 * A + B) := (lt_div_iff₀ hden).mp hdiv
    have hneg : s * ((4 * A + B) * s - (3 / 5 : ℝ) * (2 * A + B)) < 0 :=
      mul_neg_of_pos_of_neg hs (by linarith)
    linarith

/-- Rescaling the linear Ising terms by `0.6 = 3 / 5` strictly lowers the two-vertex
switching threshold from `(2 A + B) / (4 A + B)` to `(3 / 5) * ((2 A + B) / (4 A + B))`,
destabilizing the invalid `↓ ↓ ↓` ground state (Appendix B, Fig. 6(b)). -/
theorem rescaledIsingSwitchAmplitude_lt_isingSwitchAmplitude {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) :
    (3 / 5 : ℝ) * ((2 * A + B) / (4 * A + B)) < (2 * A + B) / (4 * A + B) := by
  have hpos : 0 < (2 * A + B) / (4 * A + B) := div_pos (by linarith) (by linarith)
  linarith

end TwoConnectedVerticesLandscapes

end Papers.arxiv_2508_00565
