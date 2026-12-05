module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Hewitt, Giovanni Pantuso, "Production
   Planning Under Demand and Endogenous Supply Uncertainty", arXiv:2506.23780 (v1),
   https://arxiv.org/abs/2506.23780v1, DOI: https://doi.org/10.1287/ijoc.2023.0067. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2506_23780.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Endogenous Distribution Mapping, Combinatorics, and Non-Vacuity

Formalizes the endogenous production-level-to-distribution mapping, binary distribution selection
uniqueness, combinatorial cardinality identity `|D_p| = ∏_{f ∈ F} |L_{pf}|`, concrete two-facility
two-level tree instance from Section 3.2 (Figure 1 and Table 1), and baseline zero-production
feasibility (`0 ≤ v^*_{PP-DESUP}`) under standard Lean axioms.

## Main declarations

- **Endogenous level-to-distribution mapping**:
  `Papers.arxiv_2506_23780.PPDesup.activeLevel`,
  `Papers.arxiv_2506_23780.PPDesup.activeDist`,
  `Papers.arxiv_2506_23780.PPDesup.deltaOfY`,
  `Papers.arxiv_2506_23780.PPDesup.delta_eq_deltaOfY`,
  `Papers.arxiv_2506_23780.PPDesup.one_le_card_sub_sum_levelOf_activeDist_of_ne`,
  `Papers.arxiv_2506_23780.PPDesup.levelTupleEquiv`,
  `Papers.arxiv_2506_23780.PPDesup.card_dist_eq_prod_card_level`.
- **Two-facility two-level example & baseline non-vacuity**:
  `Papers.arxiv_2506_23780.PPDesup.zero_mem_feasibleObjSet`,
  `Papers.arxiv_2506_23780.PPDesup.zero_le_optVal`,
  `Papers.arxiv_2506_23780.fig1Example`,
  `Papers.arxiv_2506_23780.regular_fig1Example`,
  `Papers.arxiv_2506_23780.disjointLevelIntervals_fig1Example`,
  `Papers.arxiv_2506_23780.card_dist_fig1Example`.

## Source correspondence

Corresponds to `preprint.tex` (`arXiv:2506.23780v1`) and
`fig1.tex`: Section 3.2, Figure 1, Table 1, Constraints `\eqref{eq:model:c3}` and
`\eqref{eq:model:c4}`, and the exclusion penalty used in Section 4.3.

## Formalization Notes

None for Section 3.
-/

public section

namespace Papers.arxiv_2506_23780

open Optimization

namespace PPDesup

section LevelAndDistMapping

variable {P F : Type*} {L : P → F → Type*} {D : P → Type*} {S : ∀ p : P, D p → Type*}
variable (I : PPDesup P F L D S)

/-- Selected production level `l ∈ L p f` where `y_{pfl} = 1`. -/
noncomputable def activeLevel (y : ∀ p f, L p f → ℝ) (p : P) (f : F) [Nonempty (L p f)] :
    L p f :=
  Classical.epsilon (fun l : L p f ↦ y p f l = 1)

lemma activeLevel_def (y : ∀ p f, L p f → ℝ) (p : P) (f : F) [Nonempty (L p f)] :
    activeLevel y p f = Classical.epsilon (fun l : L p f ↦ y p f l = 1) := by
  rfl

/-- On a binary simplex vector `y p f`, `activeLevel` satisfies `y p f (activeLevel y p f) = 1`. -/
theorem activeLevel_spec {p : P} {f : F} [Fintype (L p f)] [Nonempty (L p f)]
    {y : ∀ p f, L p f → ℝ} (hSum : ∑ l : L p f, y p f l = 1)
    (hBin : ∀ l : L p f, IsBinary (y p f l)) :
    y p f (activeLevel y p f) = 1 :=
  Classical.epsilon_spec (existsUnique_eq_one_of_sum_eq_one_of_isBinary hSum hBin).exists

/-- Uniqueness characterization of `activeLevel` for binary simplex choices. -/
theorem activeLevel_eq_iff {p : P} {f : F} [Fintype (L p f)] [Nonempty (L p f)]
    {y : ∀ p f, L p f → ℝ} (hSum : ∑ l : L p f, y p f l = 1)
    (hBin : ∀ l : L p f, IsBinary (y p f l)) {l : L p f} :
    activeLevel y p f = l ↔ y p f l = 1 :=
  ⟨fun hEq ↦ hEq ▸ activeLevel_spec hSum hBin, fun hl ↦
    (existsUnique_eq_one_of_sum_eq_one_of_isBinary hSum hBin).unique
      (activeLevel_spec hSum hBin) hl⟩

/-- If `y p f = y' p f` pointwise, then `activeLevel y p f = activeLevel y' p f`. -/
theorem activeLevel_congr {y y' : ∀ p f, L p f → ℝ} {p : P} {f : F} [Nonempty (L p f)]
    (hEq : ∀ l : L p f, y p f l = y' p f l) :
    activeLevel y p f = activeLevel y' p f := by
  simp only [activeLevel_def, hEq]

/-- Under `IsFirstStageFeasible x y`, allocation `x p f` lies in the closed volume interval
`[L_{p, f, activeLevel y p f}, U_{p, f, activeLevel y p f}]` of the active production level. -/
theorem mem_activeLevel_Icc_of_isFirstStageFeasible [Fintype P] [∀ p f, Fintype (L p f)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}
    (hFeas : I.IsFirstStageFeasible x y) (p : P) (f : F) [Nonempty (L p f)] :
    x p f ∈ Set.Icc (I.lower p f (activeLevel y p f)) (I.upper p f (activeLevel y p f)) := by
  have hl := activeLevel_spec (hFeas.level_sum_eq_one p f) (hFeas.y_binary p f)
  have hLo : ∑ l : L p f, I.lower p f l * y p f l = I.lower p f (activeLevel y p f) :=
    sum_mul_eq_of_eq_one_of_sum_eq_one_of_isBinary (I.lower p f)
      (hFeas.level_sum_eq_one p f) (hFeas.y_binary p f) hl
  have hHi : ∑ l : L p f, I.upper p f l * y p f l = I.upper p f (activeLevel y p f) :=
    sum_mul_eq_of_eq_one_of_sum_eq_one_of_isBinary (I.upper p f)
      (hFeas.level_sum_eq_one p f) (hFeas.y_binary p f) hl
  exact ⟨hLo ▸ hFeas.lower_le_x p f, hHi ▸ hFeas.x_le_upper p f⟩

/-- Under `DisjointLevelIntervals`, if two first-stage feasible solutions share the same allocation
`x p f`, then they select the exact same production level `y p f = y' p f`. -/
theorem eq_y_of_eq_x_of_disjointLevelIntervals [Fintype P] [∀ p f, Fintype (L p f)]
    (hDisj : I.DisjointLevelIntervals) {x x' : P → F → ℝ} {y y' : ∀ p f, L p f → ℝ}
    (hFeas : I.IsFirstStageFeasible x y) (hFeas' : I.IsFirstStageFeasible x' y')
    {p : P} {f : F} (hx : x p f = x' p f) (l : L p f) :
    y p f l = y' p f l := by
  have hNe : Nonempty (L p f) := ⟨l⟩
  have hMem1 := I.mem_activeLevel_Icc_of_isFirstStageFeasible hFeas p f
  have hMem2 := I.mem_activeLevel_Icc_of_isFirstStageFeasible hFeas' p f
  rw [← hx] at hMem2
  have hActEq : activeLevel y p f = activeLevel y' p f := by
    by_contra hne
    exact Set.disjoint_left.mp (I.disjointLevelIntervals_iff.mp hDisj p f hne) hMem1 hMem2
  have hl1 := activeLevel_spec (hFeas.level_sum_eq_one p f) (hFeas.y_binary p f)
  have hl2 := activeLevel_spec (hFeas'.level_sum_eq_one p f) (hFeas'.y_binary p f)
  by_cases hEq : l = activeLevel y p f
  · rw [hEq, hl1, hActEq, hl2]
  · have hEq' : l ≠ activeLevel y' p f := hActEq ▸ hEq
    rw [eq_zero_of_ne_of_eq_one_of_sum_eq_one_of_isBinary
          (hFeas.level_sum_eq_one p f) (hFeas.y_binary p f) hl1 hEq,
        eq_zero_of_ne_of_eq_one_of_sum_eq_one_of_isBinary
          (hFeas'.level_sum_eq_one p f) (hFeas'.y_binary p f) hl2 hEq']

/-- Endogenous distribution `d(\bar y) ∈ D p` enforced by production-level choices `y`. -/
noncomputable def activeDist (y : ∀ p f, L p f → ℝ) (p : P) [Nonempty (D p)] : D p :=
  Classical.epsilon (fun d : D p ↦ ∀ f : F, y p f (I.levelOf p f d) = 1)

lemma activeDist_def (y : ∀ p f, L p f → ℝ) (p : P) [Nonempty (D p)] :
    I.activeDist y p =
      Classical.epsilon (fun d : D p ↦ ∀ f : F, y p f (I.levelOf p f d) = 1) := by
  rfl

/-- If the level-tuple map `d ↦ (f ↦ l(p, f, d))` is bijective and `y` is a binary simplex
family for product `p`, then `activeDist I y p` matches `y p f` at every facility `f`. -/
theorem levelOf_activeDist_eq_one {p : P} [∀ f, Fintype (L p f)] [Nonempty (D p)]
    {y : ∀ p f, L p f → ℝ}
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hSum : ∀ f : F, ∑ l : L p f, y p f l = 1)
    (hBin : ∀ (f : F) (l : L p f), IsBinary (y p f l)) (f : F) :
    y p f (I.levelOf p f (I.activeDist y p)) = 1 := by
  have hChoice : ∀ f' : F, ∃ l : L p f', y p f' l = 1 :=
    fun f' ↦ (existsUnique_eq_one_of_sum_eq_one_of_isBinary (hSum f') (hBin f')).exists
  choose l hl using hChoice
  obtain ⟨d, hd⟩ := hBij.surjective l
  have hEx : ∃ d : D p, ∀ f' : F, y p f' (I.levelOf p f' d) = 1 := by
    refine ⟨d, fun f' ↦ ?_⟩
    have hEq : I.levelOf p f' d = l f' := congrFun hd f'
    rw [hEq]
    exact hl f'
  exact Classical.epsilon_spec hEx f

/-- Uniqueness characterization of `activeDist`: under bijectivity of `d ↦ (f ↦ l(p, f, d))` and
binary simplex choices `y`, `I.activeDist y p = d ↔ ∀ f, y p f (I.levelOf p f d) = 1`. -/
theorem activeDist_eq_iff {p : P} [∀ f, Fintype (L p f)] [Nonempty (D p)]
    {y : ∀ p f, L p f → ℝ}
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hSum : ∀ f : F, ∑ l : L p f, y p f l = 1)
    (hBin : ∀ (f : F) (l : L p f), IsBinary (y p f l)) {d : D p} :
    I.activeDist y p = d ↔ ∀ f : F, y p f (I.levelOf p f d) = 1 := by
  refine ⟨fun hEq f ↦ hEq ▸ I.levelOf_activeDist_eq_one hBij hSum hBin f, fun hd ↦ ?_⟩
  apply hBij.injective
  ext f
  have h1 : y p f (I.levelOf p f (I.activeDist y p)) = 1 :=
    I.levelOf_activeDist_eq_one hBij hSum hBin f
  have h2 : y p f (I.levelOf p f d) = 1 := hd f
  exact (existsUnique_eq_one_of_sum_eq_one_of_isBinary (hSum f) (hBin f)).unique h1 h2

/-- Under `activeDist`, `∑ f, y p f (I.levelOf p f (I.activeDist y p)) = |F|`. -/
theorem sum_levelOf_activeDist_eq_card [Fintype F] {p : P} [∀ f, Fintype (L p f)] [Nonempty (D p)]
    {y : ∀ p f, L p f → ℝ}
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hSum : ∀ f : F, ∑ l : L p f, y p f l = 1)
    (hBin : ∀ (f : F) (l : L p f), IsBinary (y p f l)) :
    ∑ f : F, y p f (I.levelOf p f (I.activeDist y p)) = (Fintype.card F : ℝ) := by
  calc
    ∑ f : F, y p f (I.levelOf p f (I.activeDist y p)) = ∑ _ : F, (1 : ℝ) :=
      Finset.sum_congr rfl fun f _ ↦ I.levelOf_activeDist_eq_one hBij hSum hBin f
    _ = (Fintype.card F : ℝ) := by simp

/-- Nonnegativity of the cut penalty `|F| - ∑ f, y p f (I.levelOf p f d)` for any vector
`y` bounded above by `1`. -/
theorem card_sub_sum_levelOf_nonneg [Fintype F] (y : ∀ p f, L p f → ℝ) (p : P) (d : D p)
    (hLe : ∀ (f : F) (l : L p f), y p f l ≤ 1) :
    0 ≤ (Fintype.card F : ℝ) - ∑ f : F, y p f (I.levelOf p f d) := by
  have hSumLe : ∑ f : F, y p f (I.levelOf p f d) ≤ (Fintype.card F : ℝ) := by
    calc
      ∑ f : F, y p f (I.levelOf p f d) ≤ ∑ _ : F, (1 : ℝ) :=
        Finset.sum_le_sum fun f _ ↦ hLe f (I.levelOf p f d)
      _ = (Fintype.card F : ℝ) := by simp
  linarith

/-- If `y'` and `y` are valid binary simplex level choices for product `p` that differ on at least
one pair `(f, l)`, then `1 ≤ |F| - ∑ f, y' p f (I.levelOf p f (I.activeDist y p))`. -/
theorem one_le_card_sub_sum_levelOf_activeDist_of_ne [Fintype F] {p : P} [∀ f, Fintype (L p f)]
    [Nonempty (D p)] {y y' : ∀ p f, L p f → ℝ}
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hSum : ∀ f : F, ∑ l : L p f, y p f l = 1)
    (hBin : ∀ (f : F) (l : L p f), IsBinary (y p f l))
    (hSum' : ∀ f : F, ∑ l : L p f, y' p f l = 1)
    (hBin' : ∀ (f : F) (l : L p f), IsBinary (y' p f l))
    (hNe : ∃ (f : F) (l : L p f), y' p f l ≠ y p f l) :
    1 ≤ (Fintype.card F : ℝ) - ∑ f : F, y' p f (I.levelOf p f (I.activeDist y p)) := by
  rcases hNe with ⟨f₀, l₀, hne⟩
  have hActY : y p f₀ (I.levelOf p f₀ (I.activeDist y p)) = 1 :=
    I.levelOf_activeDist_eq_one hBij hSum hBin f₀
  have hZeroY' : y' p f₀ (I.levelOf p f₀ (I.activeDist y p)) = 0 := by
    by_cases hEq : l₀ = I.levelOf p f₀ (I.activeDist y p)
    · rw [hEq] at hne
      exact (hBin' f₀ _).eq_zero_of_ne_one (hActY ▸ hne)
    · by_contra hNotZero
      have hOneY' : y' p f₀ (I.levelOf p f₀ (I.activeDist y p)) = 1 :=
        (hBin' f₀ _).eq_one_of_ne_zero hNotZero
      have hZeroY'l0 : y' p f₀ l₀ = 0 :=
        eq_zero_of_ne_of_eq_one_of_sum_eq_one_of_isBinary (hSum' f₀) (hBin' f₀) hOneY' hEq
      have hZeroYl0 : y p f₀ l₀ = 0 :=
        eq_zero_of_ne_of_eq_one_of_sum_eq_one_of_isBinary (hSum f₀) (hBin f₀) hActY hEq
      exact hne (hZeroY'l0.trans hZeroYl0.symm)
  have hBound : ∀ f : F, y' p f (I.levelOf p f (I.activeDist y p)) ≤ 1 :=
    fun f ↦ (hBin' f _).le_one
  have hSumLe : ∑ f : F, y' p f (I.levelOf p f (I.activeDist y p)) ≤ (Fintype.card F : ℝ) - 1 := by
    classical
    calc
      ∑ f : F, y' p f (I.levelOf p f (I.activeDist y p))
          = y' p f₀ (I.levelOf p f₀ (I.activeDist y p)) +
              ∑ f ∈ Finset.univ.erase f₀, y' p f (I.levelOf p f (I.activeDist y p)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f₀)]
      _ ≤ 0 + ∑ _ ∈ Finset.univ.erase f₀, (1 : ℝ) := by
            rw [hZeroY']
            exact add_le_add le_rfl (Finset.sum_le_sum fun f _ ↦ hBound f)
      _ = (Fintype.card F : ℝ) - 1 := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ f₀), Finset.card_univ]
            have hPos : 1 ≤ Fintype.card F := Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨f₀⟩)
            rw [Nat.cast_sub hPos, Nat.cast_one, zero_add]
  linarith

/-- `activeDist` depends only on `y p`. -/
theorem activeDist_congr {p : P} [Nonempty (D p)] {y y' : ∀ p f, L p f → ℝ}
    (hEq : ∀ (f : F) (l : L p f), y p f l = y' p f l) :
    I.activeDist y p = I.activeDist y' p := by
  simp only [activeDist_def, hEq]

/-- Canonical binary distribution indicator `\delta(y)_{pd}` induced by level choices `y`. -/
noncomputable def deltaOfY (y : ∀ p f, L p f → ℝ) (p : P) (d : D p) : ℝ :=
  @ite ℝ (d = @activeDist _ _ _ _ _ I y p ⟨d⟩) (Classical.propDecidable _) 1 0

lemma deltaOfY_def (y : ∀ p f, L p f → ℝ) (p : P) (d : D p) :
    I.deltaOfY y p d =
      @ite ℝ (d = @activeDist _ _ _ _ _ I y p ⟨d⟩) (Classical.propDecidable _) 1 0 := by
  rfl

@[simp, grind =]
lemma deltaOfY_apply (y : ∀ p f, L p f → ℝ) (p : P) [Nonempty (D p)] (d : D p) :
    I.deltaOfY y p d = @ite ℝ (d = I.activeDist y p) (Classical.propDecidable _) 1 0 := by
  rfl

/-- `deltaOfY` is binary-valued (`0` or `1`). -/
theorem isBinary_deltaOfY (y : ∀ p f, L p f → ℝ) (p : P) (d : D p) :
    IsBinary (I.deltaOfY y p d) := by
  rw [deltaOfY_def]
  exact @isBinary_ite _ (Classical.propDecidable _)

/-- For nonempty finite `D p`, `∑ d, I.deltaOfY y p d = 1`. -/
theorem sum_deltaOfY_eq_one {p : P} [Fintype (D p)] [hNe : Nonempty (D p)]
    (y : ∀ p f, L p f → ℝ) :
    ∑ d : D p, I.deltaOfY y p d = 1 := by
  rw [Finset.sum_eq_single (I.activeDist y p)]
  · rw [deltaOfY_apply]
    split_ifs with h
    · rfl
    · exact False.elim (h rfl)
  · intro d _ hne
    rw [deltaOfY_apply]
    split_ifs with h
    · exact False.elim (hne h)
    · rfl
  · intro hNotMem
    exact False.elim (hNotMem (Finset.mem_univ _))

/-- Linking inequality `|F| \delta(y)_{pd} ≤ ∑ f, y_{p, f, l(p, f, d)}` for `deltaOfY`. -/
theorem card_mul_deltaOfY_le_sum_y [Fintype F] {p : P} [∀ f, Fintype (L p f)]
    [hNe : Nonempty (D p)] {y : ∀ p f, L p f → ℝ}
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hSum : ∀ f : F, ∑ l : L p f, y p f l = 1)
    (hBin : ∀ (f : F) (l : L p f), IsBinary (y p f l)) (d : D p) :
    (Fintype.card F : ℝ) * I.deltaOfY y p d ≤ ∑ f : F, y p f (I.levelOf p f d) := by
  rw [deltaOfY_apply]
  split_ifs with hEq
  · rw [mul_one, hEq, I.sum_levelOf_activeDist_eq_card hBij hSum hBin]
  · rw [mul_zero]
    exact Finset.sum_nonneg fun f _ ↦ (hBin f _).nonneg

/-- Binary simplex level choices `y` together with bijectivity of `levelOf` and the distribution
linking constraints uniquely force `δ = I.deltaOfY y`. -/
theorem delta_eq_deltaOfY [Fintype F] {p : P} [∀ f, Fintype (L p f)] [Fintype (D p)]
    [Nonempty (D p)] {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (hSumY : ∀ f : F, ∑ l : L p f, y p f l = 1)
    (hBinY : ∀ (f : F) (l : L p f), IsBinary (y p f l))
    (hSumD : ∑ d : D p, δ p d = 1) (hBinD : ∀ d : D p, IsBinary (δ p d))
    (hLink : ∀ d : D p, (Fintype.card F : ℝ) * δ p d ≤ ∑ f : F, y p f (I.levelOf p f d))
    (d : D p) :
    δ p d = I.deltaOfY y p d := by
  classical
  obtain ⟨d₀, hd₀⟩ := (existsUnique_eq_one_of_sum_eq_one_of_isBinary hSumD hBinD).exists
  have hAllOne : ∀ f : F, y p f (I.levelOf p f d₀) = 1 := by
    have hCardLe : (Fintype.card F : ℝ) ≤ ∑ f : F, y p f (I.levelOf p f d₀) := by
      simpa [hd₀] using hLink d₀
    have hTermLe : ∀ f : F, y p f (I.levelOf p f d₀) ≤ 1 := fun f ↦ (hBinY f _).le_one
    intro f
    by_contra hNotOne
    have hZero : y p f (I.levelOf p f d₀) = 0 := (hBinY f _).eq_zero_of_ne_one hNotOne
    have hLt : ∑ f' : F, y p f' (I.levelOf p f' d₀) < (Fintype.card F : ℝ) := by
      have hRest :
          ∑ f' ∈ Finset.univ.erase f, y p f' (I.levelOf p f' d₀) ≤
            ∑ _ ∈ Finset.univ.erase f, (1 : ℝ) :=
        Finset.sum_le_sum fun f' _ ↦ hTermLe f'
      have hSplit :
          ∑ f' : F, y p f' (I.levelOf p f' d₀) =
            y p f (I.levelOf p f d₀) +
              ∑ f' ∈ Finset.univ.erase f, y p f' (I.levelOf p f' d₀) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ f)).symm
      rw [hSplit, hZero, zero_add]
      have hCard : (∑ _ ∈ Finset.univ.erase f, (1 : ℝ)) = (Fintype.card F : ℝ) - 1 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ]
        have hPos : 1 ≤ Fintype.card F := Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨f⟩)
        rw [Nat.cast_sub hPos, Nat.cast_one]
      linarith
    linarith
  have hAct : I.activeDist y p = d₀ :=
    (I.activeDist_eq_iff hBij hSumY hBinY).mpr hAllOne
  rw [deltaOfY_apply, hAct]
  split_ifs with hEq
  · exact hEq ▸ hd₀
  · exact eq_zero_of_ne_of_eq_one_of_sum_eq_one_of_isBinary hSumD hBinD hd₀ hEq

/-- Equivalence `D p ≃ ∀ f, L p f` exhibiting the bijection between facility production-level
combinations and distributions `D p`. -/
noncomputable def levelTupleEquiv (p : P)
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d)) :
    D p ≃ ∀ f : F, L p f :=
  Equiv.ofBijective _ hBij

@[simp]
lemma levelTupleEquiv_apply (p : P)
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))
    (d : D p) (f : F) :
    I.levelTupleEquiv p hBij d f = I.levelOf p f d := by
  rfl

/-- Cardinality of `D p` equals `∏ f, |L p f|`. -/
theorem card_dist_eq_prod_card_level [Fintype F] (p : P) [∀ f, Fintype (L p f)] [Fintype (D p)]
    (hBij : Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d)) :
    Fintype.card (D p) = ∏ f : F, Fintype.card (L p f) := by
  classical
  rw [Fintype.card_congr (I.levelTupleEquiv p hBij), Fintype.card_pi]

end LevelAndDistMapping

section NonVacuityOfModel

variable {P F : Type*} {L : P → F → Type*} {D : P → Type*} {S : ∀ p : P, D p → Type*}

/-- Any instance satisfying nonnegative capacities, nonnegative demands, zero production levels,
and bijective level-to-distribution maps admits a feasible zero-production solution with objective
`0`. -/
theorem zero_mem_feasibleObjSet [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] {I : PPDesup P F L D S}
    (hCap : ∀ f : F, 0 ≤ I.cap f)
    (hDem : ∀ (p : P) (d : D p) (s : S p d), 0 ≤ I.demand p d s)
    (hZeroL : ∀ (p : P) (f : F), ∃ l : L p f, I.lower p f l = 0 ∧ I.upper p f l = 0)
    (hBij : ∀ p : P, Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d)) :
    (0 : ℝ) ∈ I.feasibleObjSet := by
  classical
  choose l₀ hl₀ using hZeroL
  let y : ∀ p f, L p f → ℝ := fun p f l ↦ if l = l₀ p f then 1 else 0
  have hSumY (p : P) (f : F) : ∑ l : L p f, y p f l = 1 := by
    simp [y]
  have hBinY (p : P) (f : F) (l : L p f) : IsBinary (y p f l) := by
    dsimp [y]; exact isBinary_ite _
  have hNonemptyD : ∀ p : P, Nonempty (D p) := fun p ↦ by
    obtain ⟨d, _⟩ := (hBij p).surjective (fun f ↦ l₀ p f)
    exact ⟨d⟩
  let δ : ∀ p, D p → ℝ := I.deltaOfY y
  rw [I.mem_feasibleObjSet_iff]
  refine ⟨0, y, δ, 0, 0, 0, ?_, by simp [obj_apply]⟩
  rw [I.isFeasible_iff]
  refine ⟨fun f ↦ by simp [hCap f], hSumY,
    fun p f ↦ by simp [y, (hl₀ p f).1, (hl₀ p f).2],
    fun p ↦ I.sum_deltaOfY_eq_one (hNe := hNonemptyD p) y,
    fun p d ↦ I.card_mul_deltaOfY_le_sum_y (hNe := ⟨d⟩) (hBij p) (hSumY p) (hBinY p) d,
    fun p d s ↦ by simp,
    fun p d s ↦ by simpa using hDem p d s,
    fun p d s ↦ by simp,
    fun p f ↦ by simp,
    hBinY,
    fun p d ↦ I.isBinary_deltaOfY y p d,
    fun p d s ↦ by simp⟩

/-- Under `Regular`, `0 ∈ I.feasibleObjSet` and `0 ≤ I.optVal`. -/
theorem zero_le_optVal [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] {I : PPDesup P F L D S}
    (hReg : I.Regular) :
    0 ≤ I.optVal := by
  rw [I.optVal_def]
  exact le_csSup I.bddAbove_feasibleObjSet
    (zero_mem_feasibleObjSet hReg.cap_nonneg hReg.demand_nonneg hReg.zero_level
      hReg.level_bijective)

end NonVacuityOfModel

end PPDesup

section Fig1Example

/-- Concrete instance realizing the two-facility (`F_1, F_2`), two-production-level
(`{L_A, L_B}` and `{L_C, L_D}`), four-distribution (`d_1, …, d_4`), two-scenario-per-distribution
structure of Figure 1 and Table 1, with disjoint production intervals `[0, 0]` and `[10, 20]` and
strictly positive economic margins. -/
noncomputable def fig1Example :
    PPDesup (Fin 1) (Fin 2) (fun _ _ ↦ Fin 2) (fun _ ↦ Fin 2 × Fin 2) (fun _ _ ↦ Fin 2) where
  cap := fun _ ↦ 30
  cost := fun _ f ↦ if f.val = 0 then 60 else 70
  price := fun _ ↦ 150
  discountPrice := fun _ ↦ 20
  lower := fun _ _ l ↦ if l.val = 0 then 0 else 10
  upper := fun _ _ l ↦ if l.val = 0 then 0 else 20
  levelOf := fun _ f d ↦ if f.val = 0 then d.1 else d.2
  prob := fun _ _ _ ↦ 1 / 2
  yield := fun _ f d s ↦
    if f.val = 0 then
      (if d.1.val = 0 then 1 / 2 else 9 / 10) - (if s.val = 0 then 0 else 1 / 10)
    else
      (if d.2.val = 0 then 3 / 5 else 4 / 5) - (if s.val = 0 then 0 else 1 / 10)
  demand := fun _ _ s ↦ if s.val = 0 then 12 else 25

@[simp] lemma fig1Example_cap (f : Fin 2) : fig1Example.cap f = 30 := by rfl
@[simp] lemma fig1Example_cost (p : Fin 1) (f : Fin 2) :
    fig1Example.cost p f = if f.val = 0 then 60 else 70 := by rfl
@[simp] lemma fig1Example_price (p : Fin 1) : fig1Example.price p = 150 := by rfl
@[simp] lemma fig1Example_discountPrice (p : Fin 1) : fig1Example.discountPrice p = 20 := by rfl
@[simp] lemma fig1Example_lower (p : Fin 1) (f l : Fin 2) :
    fig1Example.lower p f l = if l.val = 0 then 0 else 10 := by rfl
@[simp] lemma fig1Example_upper (p : Fin 1) (f l : Fin 2) :
    fig1Example.upper p f l = if l.val = 0 then 0 else 20 := by rfl
@[simp] lemma fig1Example_levelOf (p : Fin 1) (f : Fin 2) (d : Fin 2 × Fin 2) :
    fig1Example.levelOf p f d = if f.val = 0 then d.1 else d.2 := by rfl
@[simp] lemma fig1Example_prob (p : Fin 1) (d : Fin 2 × Fin 2) (s : Fin 2) :
    fig1Example.prob p d s = 1 / 2 := by rfl
@[simp] lemma fig1Example_yield (p : Fin 1) (f : Fin 2) (d : Fin 2 × Fin 2) (s : Fin 2) :
    fig1Example.yield p f d s =
      if f.val = 0 then
        (if d.1.val = 0 then 1 / 2 else 9 / 10) - (if s.val = 0 then 0 else 1 / 10)
      else
        (if d.2.val = 0 then 3 / 5 else 4 / 5) - (if s.val = 0 then 0 else 1 / 10) := by rfl
@[simp] lemma fig1Example_demand (p : Fin 1) (d : Fin 2 × Fin 2) (s : Fin 2) :
    fig1Example.demand p d s = if s.val = 0 then 12 else 25 := by rfl

/-- `fig1Example` satisfies all standing `PPDesup.Regular` hypotheses. -/
theorem regular_fig1Example : fig1Example.Regular := by
  rw [fig1Example.regular_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; dsimp [fig1Example]; norm_num
  · intro p d s; dsimp [fig1Example]; norm_num
  · intro p d; simp [fig1Example]
  · intro p f d s
    fin_cases f <;> fin_cases s <;>
      rcases d with ⟨l1, l2⟩ <;> fin_cases l1 <;> fin_cases l2 <;>
      dsimp [fig1Example] <;> norm_num
  · intro p d s; fin_cases s <;> dsimp [fig1Example] <;> norm_num
  · intro p; dsimp [fig1Example]; norm_num
  · intro p; dsimp [fig1Example]; norm_num
  · intro p f; fin_cases f <;> dsimp [fig1Example] <;> norm_num
  · intro p f l; fin_cases l <;> dsimp [fig1Example] <;> norm_num
  · intro p f; exact ⟨0, by dsimp [fig1Example]; constructor <;> rfl⟩
  · intro p
    refine ⟨?_, ?_⟩
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
      have h0 := congrFun hEq 0
      have h1 := congrFun hEq 1
      dsimp [fig1Example] at h0 h1
      exact Prod.ext h0 h1
    · intro tup
      refine ⟨(tup 0, tup 1), ?_⟩
      ext f
      fin_cases f <;> rfl

/-- `fig1Example` satisfies `PPDesup.DisjointLevelIntervals` (`[0, 0] ∩ [10, 20] = ∅`). -/
theorem disjointLevelIntervals_fig1Example : fig1Example.DisjointLevelIntervals := by
  rw [fig1Example.disjointLevelIntervals_iff]
  intro p f l l' hne
  rw [Set.disjoint_left]
  intro x hx1 hx2
  fin_cases l <;> fin_cases l'
  · exact hne rfl
  · dsimp [fig1Example] at hx1 hx2; linarith [hx1.2, hx2.1]
  · dsimp [fig1Example] at hx1 hx2; linarith [hx1.1, hx2.2]
  · exact hne rfl

/-- In `fig1Example`, the distribution set has cardinality `4 = 2 × 2`, matching Table 1. -/
theorem card_dist_fig1Example : Fintype.card (Fin 2 × Fin 2) = 4 := by
  rw [fig1Example.card_dist_eq_prod_card_level 0 (regular_fig1Example.level_bijective 0)]
  simp

end Fig1Example

end Papers.arxiv_2506_23780
