module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "A note on
   limsup sets of annuli", arXiv:2502.09807, https://arxiv.org/abs/2502.09807v1, DOI:
   https://doi.org/10.1112/mtk.70023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.RectangleMassTransference
public import Papers.arxiv_2502_09807.WangWuMTP

import Mathlib.Data.Nat.Nth

/-!
# Shifted Mass Transference Principle for Rectangles

Formalizes Theorem 3.4 (`\label{shifted mtprr}`, `main.tex:479-522`) of Mumtaz Hussain and Benjamin
Ward, *A note on limsup sets of annuli* (`arXiv:2502.09807`, *Mathematika*, DOI `10.1112/mtk.70023`)
on general products `(prodSet X, prodMeasure μ)` of bounded locally compact `δ_j`-Ahlfors-regular
probability spaces (`IsAhlforsProbFactor (X j) (μ j) (δ j)`), combining Lemma 3.2
(`measure_limsup_prodRect_eq`) with Theorem 3.3 (`le_dimH_ball_inter_prodSet_prodRectPow_limsup`).
Also provides finite-level family variants and the `[0, 1]^d` Lebesgue specializations used in
Section 4 (`RectangularAnnuli.lean`).

## Main declarations

- `Papers.arxiv_2502_09807.le_dimH_ball_inter_prodSet_shiftedProdRectPow_limsup`,
  `Papers.arxiv_2502_09807.le_dimH_prodSet_inter_shiftedProdRectPow_limsup`,
  `Papers.arxiv_2502_09807.le_dimH_shiftedProdRectPow_limsup`
- `Papers.arxiv_2502_09807.le_dimH_ball_inter_prodSet_shiftedProdRectLimsup`,
  `Papers.arxiv_2502_09807.le_dimH_prodSet_inter_shiftedProdRectLimsup`
- `Papers.arxiv_2502_09807.le_dimH_ball_inter_shiftedRectLimsup`,
  `Papers.arxiv_2502_09807.le_dimH_shiftedRectLimsup`

## Source correspondence

- `main.tex` (`arXiv:2502.09807`, Subsection 3.1):
  - Theorem `\label{shifted mtprr}` (lines 479–522):
    `le_dimH_shiftedProdRectPow_limsup`, `le_dimH_prodSet_inter_shiftedProdRectPow_limsup`,
    `le_dimH_ball_inter_prodSet_shiftedProdRectPow_limsup`,
    `le_dimH_ball_inter_prodSet_shiftedProdRectLimsup`,
    `le_dimH_prodSet_inter_shiftedProdRectLimsup`,
    `le_dimH_ball_inter_shiftedRectLimsup`, `le_dimH_shiftedRectLimsup`.

## Formalization Notes

- As in Theorem `\label{MTPRR}` (`main.tex:408`), Theorem `\label{shifted mtprr}` (`main.tex:490`)
  retains an unbound parameter `κ` from Wang and Wu (*Math. Ann.* 381 (2021), Theorem 3.4); under
  full measure `\eqref{full measure rectangle}`, Proposition 3.1 of Wang and Wu sets `κ = 0`
  (`weightedWangWuDim δ a t`; see `not_le_dimH_prodRectPow_limsup_of_kappa_pos` for `κ > 0`).
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09807

/-! ### Theorem 3.4: Shifted Mass Transference Principle for Rectangles -/

section GeneralShiftedRectanglesMTP

private lemma measure_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} {X₀ : Set α} (hcompl : μ₀ X₀ᶜ = 0) (S : Set α) :
    μ₀ (X₀ ∩ S) = μ₀ S := by
  refine le_antisymm (measure_mono inter_subset_right) ?_
  have hsub : S ⊆ (X₀ ∩ S) ∪ X₀ᶜ := fun z hz ↦ by
    by_cases hzX : z ∈ X₀ <;> [exact Or.inl ⟨hzX, hz⟩; exact Or.inr hzX]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hcompl, add_zero]))

/-- Key measure-transfer step in the proof of Theorem 3.4 (`main.tex:508-520`): under coordinatewise
bounded relative shifts `d_j(0, γ_i^{(j)}) r_i^{-a_j} ≤ C`, Lemma 3.2 (`measure_limsup_prodRect_eq`)
transfers full `prodMeasure μ`-measure from `limsup_i R(x_i, r_i^a)` to
`limsup_i R(x_i + γ_i, r_i^a)`. -/
lemma fullMeasure_shifted_prodRectPow {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    [∀ j, AddCommGroup (E j)] [∀ j, IsIsometricVAdd (E j) (E j)]
    (hd : 1 ≤ d) {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ a : Fin d → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (ha : ∀ j, 0 < a j)
    {x γ : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X) (hxγ : ∀ i, x i + γ i ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ)
      (Filter.limsup (fun i ↦ prodRectPow (x i) (r i) a) Filter.atTop) =
      (prodMeasure μ) (prodSet X))
    (hshift : ∀ j : Fin d, ∃ C : ℝ, ∀ᶠ i in Filter.atTop,
      dist (0 : E j) (γ i j) * (r i) ^ (-a j) ≤ C) :
    (prodMeasure μ)
      (Filter.limsup (fun i ↦ prodRectPow (x i + γ i) (r i) a) Filter.atTop) =
      (prodMeasure μ) (prodSet X) := by
  classical
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  have : IsProbabilityMeasure (prodMeasure μ) := isProbabilityMeasure_prodMeasure hX
  have hX_one : (prodMeasure μ) (prodSet X) = 1 := by
    rw [prodSet_def, prodMeasure_pi]
    exact Finset.prod_eq_one fun j _ ↦ (hX j).measure_eq_one
  choose C_coord hC_coord using hshift
  let K : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty C_coord)
  have hK1 : 1 ≤ K := le_max_left _ _
  choose c₁ c₂ R₀ hreg using fun j ↦ (hX j).exists_isAhlforsRegularUpTo
  have hex_rfac : ∀ j : Fin d, ∃ rj : ℝ, 0 < rj ∧ ENNReal.ofReal rj < R₀ j := fun j ↦ by
    obtain ⟨rj, -, hrj0, hrjR⟩ := ENNReal.lt_iff_exists_real_btwn.mp (hreg j).R₀_pos
    exact ⟨rj, ENNReal.ofReal_pos.mp hrj0, hrjR⟩
  choose r_fac hr_fac_pos hr_fac_lt using hex_rfac
  have hpow_tend : ∀ j : Fin d, Filter.Tendsto (fun i ↦ (r i) ^ (a j)) Filter.atTop (𝓝 0) :=
    fun j ↦ by
      simpa [Function.comp_def, Real.zero_rpow (ha j).ne'] using
        ((Real.continuous_rpow_const (ha j).le).tendsto 0).comp hr_tend
  have hK_ev : ∀ᶠ i in Filter.atTop,
      (∀ j : Fin d, dist (0 : E j) (γ i j) ≤ K * (r i) ^ (a j)) ∧
      (∀ j : Fin d, (K + 1) * (r i) ^ (a j) < r_fac j) := by
    have h1 : ∀ᶠ i in Filter.atTop,
        ∀ j : Fin d, dist (0 : E j) (γ i j) ≤ K * (r i) ^ (a j) := by
      rw [Filter.eventually_all]; intro j
      refine (hC_coord j).mono fun i hi ↦ ?_
      have hra_pos : 0 < (r i) ^ (a j) := Real.rpow_pos_of_pos (hr_pos i) (a j)
      rw [Real.rpow_neg (hr_pos i).le, ← div_eq_mul_inv, div_le_iff₀ hra_pos] at hi
      exact hi.trans (mul_le_mul_of_nonneg_right
        ((Finset.le_sup' C_coord (Finset.mem_univ j)).trans (le_max_right _ _)) hra_pos.le)
    have h2 : ∀ᶠ i in Filter.atTop, ∀ j : Fin d, (K + 1) * (r i) ^ (a j) < r_fac j := by
      rw [Filter.eventually_all]; intro j
      exact ((hpow_tend j).const_mul (K + 1)).eventually
        (gt_mem_nhds (by simpa using hr_fac_pos j))
    exact h1.and h2
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hK_ev
  let rBig : ℕ → Fin d → ℝ := fun i j ↦ (K + 1) * (r i) ^ (a j)
  let U : ℕ → ∀ j, Set (E j) := fun i j ↦
    if i < M₀ then Metric.ball (x i j) (rBig i j)
    else Metric.ball (x i j + γ i j) ((r i) ^ (a j))
  let c_fac : Fin d → ℝ := fun j ↦ (c₂ j / c₁ j) * (2 * (K + 1)) ^ δ j
  let c_max : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty c_fac)
  have hc_ge1 : 1 ≤ c_max := le_max_left _ _
  have hc_pos : 0 < c_max := one_pos.trans_le hc_ge1
  have hcassels := measure_limsup_prodRect_eq hX
    (x := x) (fun i j _ ↦ mem_prodSet_iff.mp (hx i) j)
    (r := rBig) (fun i j ↦ mul_pos (by linarith) (Real.rpow_pos_of_pos (hr_pos i) (a j)))
    (fun j ↦ by simpa [rBig] using (hpow_tend j).const_mul (K + 1))
    (U := U) (fun i j ↦ by dsimp only [U]; split_ifs <;> exact Metric.isOpen_ball.measurableSet)
    (fun i j z hz ↦ by
      dsimp only [U] at hz; split_ifs at hz with hi
      · exact hz
      · push Not at hi
        rw [Metric.mem_ball] at hz ⊢
        have hshift_ij : dist (x i j + γ i j) (x i j) ≤ K * (r i) ^ (a j) := by
          have heq : dist (x i j + γ i j) (x i j) = dist (0 : E j) (γ i j) := by
            simpa [dist_comm] using dist_add_left (x i j) (γ i j) 0
          rw [heq]; exact (hM₀ i hi).1 j
        dsimp only [rBig]; linarith [dist_triangle z (x i j + γ i j) (x i j)])
    ⟨c_max, hc_pos, fun i j ↦ by
      dsimp only [U]; split_ifs with hi
      · calc (μ j) (Metric.ball (x i j) (rBig i j))
            = ENNReal.ofReal 1 * (μ j) (Metric.ball (x i j) (rBig i j)) := by simp
          _ ≤ ENNReal.ofReal c_max * (μ j) (Metric.ball (x i j) (rBig i j)) := by gcongr
      · push Not at hi
        let rad : ℝ := (r i) ^ (a j)
        have hrad_pos : 0 < rad := Real.rpow_pos_of_pos (hr_pos i) (a j)
        have hkR₀ : ENNReal.ofReal ((K + 1) * rad) < R₀ j :=
          (ENNReal.ofReal_le_ofReal ((hM₀ i hi).2 j).le).trans_lt (hr_fac_lt j)
        have hhalfR₀ : ENNReal.ofReal (rad / 2) < R₀ j :=
          (ENNReal.ofReal_le_ofReal (by nlinarith)).trans_lt hkR₀
        have hcompl_j := (hX j).measure_compl_eq_zero
        have hup : (μ j) (Metric.ball (x i j) (rBig i j)) ≤
            ENNReal.ofReal (c₂ j * ((K + 1) * rad) ^ δ j) := by
          refine (measure_mono Metric.ball_subset_closedBall).trans ?_
          rw [← measure_inter_eq_of_compl_null hcompl_j]
          exact (hreg j).measure_inter_closedBall_le (mem_prodSet_iff.mp (hx i) j)
            (mul_pos (by linarith) hrad_pos) hkR₀
        have hlow : ENNReal.ofReal (c₁ j * (rad / 2) ^ δ j) ≤
            (μ j) (Metric.ball (x i j + γ i j) rad) := by
          refine ((hreg j).le_measure_inter_closedBall (mem_prodSet_iff.mp (hxγ i) j)
            (half_pos hrad_pos) hhalfR₀).trans ?_
          rw [measure_inter_eq_of_compl_null hcompl_j]
          exact measure_mono (Metric.closedBall_subset_ball (half_lt_self hrad_pos))
        have halg : c₂ j * ((K + 1) * rad) ^ δ j = c_fac j * (c₁ j * (rad / 2) ^ δ j) := by
          dsimp only [c_fac]
          rw [show (K + 1) * rad = (2 * (K + 1)) * (rad / 2) by ring,
            Real.mul_rpow (by positivity) (half_pos hrad_pos).le]
          field_simp [(hreg j).c₁_pos.ne']
        have hcfac_le : c_fac j ≤ c_max :=
          (Finset.le_sup' c_fac (Finset.mem_univ j)).trans (le_max_right _ _)
        calc (μ j) (Metric.ball (x i j) (rBig i j))
            ≤ ENNReal.ofReal (c_fac j * (c₁ j * (rad / 2) ^ δ j)) := hup.trans_eq (by rw [halg])
          _ ≤ ENNReal.ofReal (c_max * (c₁ j * (rad / 2) ^ δ j)) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcfac_le
                (mul_nonneg (hreg j).c₁_pos.le (Real.rpow_pos_of_pos (half_pos hrad_pos) _).le))
          _ = ENNReal.ofReal c_max * ENNReal.ofReal (c₁ j * (rad / 2) ^ δ j) :=
              ENNReal.ofReal_mul hc_pos.le
          _ ≤ ENNReal.ofReal c_max * (μ j) (Metric.ball (x i j + γ i j) rad) := by gcongr⟩
  have hsub_big : Filter.limsup (fun i ↦ prodRectPow (x i) (r i) a) Filter.atTop ⊆
      Filter.limsup (fun i ↦ prodRect (x i) (rBig i)) Filter.atTop :=
    Filter.limsup_le_limsup (Eventually.of_forall fun i z hz ↦
      mem_prodRect_iff.mpr fun j ↦ (mem_prodRectPow_iff.mp hz j).trans_le
        (le_mul_of_one_le_left (Real.rpow_pos_of_pos (hr_pos i) (a j)).le (by linarith)))
  have hsub_sh : Filter.limsup (fun i ↦ Set.univ.pi (U i)) Filter.atTop ⊆
      Filter.limsup (fun i ↦ prodRectPow (x i + γ i) (r i) a) Filter.atTop :=
    Filter.limsup_le_limsup ((Filter.eventually_ge_atTop M₀).mono fun i hi z hz ↦
      mem_prodRectPow_iff.mpr fun j ↦ by
        have hj := hz j (Set.mem_univ j)
        dsimp only [U] at hj
        rwa [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hi), Metric.mem_ball] at hj)
  refine le_antisymm ((prob_le_one (μ := prodMeasure μ)).trans_eq hX_one.symm) ?_
  calc (prodMeasure μ) (prodSet X)
      = (prodMeasure μ) (Filter.limsup (fun i ↦ prodRectPow (x i) (r i) a) Filter.atTop) :=
        hfull.symm
    _ ≤ (prodMeasure μ) (Filter.limsup (fun i ↦ prodRect (x i) (rBig i)) Filter.atTop) :=
        measure_mono hsub_big
    _ = (prodMeasure μ) (Filter.limsup (fun i ↦ Set.univ.pi (U i)) Filter.atTop) := hcassels
    _ ≤ (prodMeasure μ)
          (Filter.limsup (fun i ↦ prodRectPow (x i + γ i) (r i) a) Filter.atTop) :=
        measure_mono hsub_sh

/-- **Theorem 3.4 (`\label{shifted mtprr}`, `main.tex:479-522`, local ball sequence form)**:
on a product `(prodSet X, prodMeasure μ)` of bounded locally compact `δ_j`-Ahlfors-regular
probability spaces equipped with isometric additive group translations, if `0 < a j`, `0 ≤ t j`,
`x i ∈ prodSet X`, `x i + γ i ∈ prodSet X`, `0 < r i` with `r i → 0`,
`(prodMeasure μ) (limsup_i prodRectPow (x i) (r i) a) = (prodMeasure μ) (prodSet X)`, and
`limsup_{i → ∞} d_j(0, γ_i^{(j)}) r_i^{-a_j} < ∞` for every `j`, then every ball centered at
`z ∈ prodSet X` (`0 < r₀`) satisfies
`ENNReal.ofReal (weightedWangWuDim δ a t) ≤
  dimH (Metric.ball z r₀ ∩ prodSet X ∩ limsup_i prodRectPow (x i + γ i) (r i) (a + t))`. -/
theorem le_dimH_ball_inter_prodSet_shiftedProdRectPow_limsup {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    [∀ j, AddCommGroup (E j)] [∀ j, IsIsometricVAdd (E j) (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ a t : Fin d → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    {x γ : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X) (hxγ : ∀ i, x i + γ i ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ)
      (Filter.limsup (fun i ↦ prodRectPow (x i) (r i) a) Filter.atTop) =
      (prodMeasure μ) (prodSet X))
    (hshift : ∀ j : Fin d, ∃ C : ℝ, ∀ᶠ i in Filter.atTop,
      dist (0 : E j) (γ i j) * (r i) ^ (-a j) ≤ C)
    {z : ∀ j, E j} (hz : z ∈ prodSet X) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ENNReal.ofReal (weightedWangWuDim δ a t) ≤
      dimH (Metric.ball z r₀ ∩ prodSet X ∩
        Filter.limsup (fun i ↦ prodRectPow (x i + γ i) (r i) (a + t)) Filter.atTop) := by
  by_cases hd : d = 0
  · subst hd; rw [weightedWangWuDim_zero_dim]; simp
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  exact le_dimH_ball_inter_prodSet_prodRectPow_limsup hX ha ht hxγ hr_pos hr_tend
    (fullMeasure_shifted_prodRectPow hd1 hX ha hx hxγ hr_pos hr_tend hfull hshift) hz hr₀

/-- **Theorem 3.4 (`\label{shifted mtprr}`, `main.tex:479-522`, `prodSet X`-inter sequence form)**:
`ENNReal.ofReal (weightedWangWuDim δ a t) ≤
  dimH (prodSet X ∩ limsup_i prodRectPow (x i + γ i) (r i) (a + t))`. -/
theorem le_dimH_prodSet_inter_shiftedProdRectPow_limsup {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    [∀ j, AddCommGroup (E j)] [∀ j, IsIsometricVAdd (E j) (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ a t : Fin d → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    {x γ : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X) (hxγ : ∀ i, x i + γ i ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ)
      (Filter.limsup (fun i ↦ prodRectPow (x i) (r i) a) Filter.atTop) =
      (prodMeasure μ) (prodSet X))
    (hshift : ∀ j : Fin d, ∃ C : ℝ, ∀ᶠ i in Filter.atTop,
      dist (0 : E j) (γ i j) * (r i) ^ (-a j) ≤ C) :
    ENNReal.ofReal (weightedWangWuDim δ a t) ≤
      dimH (prodSet X ∩
        Filter.limsup (fun i ↦ prodRectPow (x i + γ i) (r i) (a + t)) Filter.atTop) := by
  obtain ⟨R_bdd, hR_bdd⟩ := (isBounded_prodSet_of_factors hX).subset_ball (x 0)
  let R : ℝ := max R_bdd 1
  have hsub : prodSet X ⊆ Metric.ball (x 0) R :=
    hR_bdd.trans (Metric.ball_subset_ball (le_max_left _ _))
  simpa only [inter_eq_right.mpr hsub] using le_dimH_ball_inter_prodSet_shiftedProdRectPow_limsup
    hX ha ht hx hxγ hr_pos hr_tend hfull hshift (hx 0) (r₀ := R)
    (lt_of_lt_of_le one_pos (le_max_right R_bdd 1))

/-- **Theorem 3.4 (`\label{shifted mtprr}`, `main.tex:479-522`, global sequence form)**: direct
formalization of the headline shifted rectangle-to-rectangle mass transference theorem on general
product Ahlfors-regular probability spaces `(prodSet X, prodMeasure μ)`:
`ENNReal.ofReal (weightedWangWuDim δ a t) ≤
  dimH (limsup_i prodRectPow (x i + γ i) (r i) (a + t))`. -/
theorem le_dimH_shiftedProdRectPow_limsup {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    [∀ j, AddCommGroup (E j)] [∀ j, IsIsometricVAdd (E j) (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ a t : Fin d → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    {x γ : ℕ → ∀ j, E j} (hx : ∀ i, x i ∈ prodSet X) (hxγ : ∀ i, x i + γ i ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ)
      (Filter.limsup (fun i ↦ prodRectPow (x i) (r i) a) Filter.atTop) =
      (prodMeasure μ) (prodSet X))
    (hshift : ∀ j : Fin d, ∃ C : ℝ, ∀ᶠ i in Filter.atTop,
      dist (0 : E j) (γ i j) * (r i) ^ (-a j) ≤ C) :
    ENNReal.ofReal (weightedWangWuDim δ a t) ≤
      dimH (Filter.limsup (fun i ↦ prodRectPow (x i + γ i) (r i) (a + t)) Filter.atTop) :=
  (le_dimH_prodSet_inter_shiftedProdRectPow_limsup hX ha ht hx hxγ hr_pos hr_tend hfull
    hshift).trans (dimH_mono inter_subset_right)

/-- **Theorem 3.4 (`\label{shifted mtprr}`, `main.tex:479-522`, local ball + family form)**:
finite-level family counterpart of `le_dimH_ball_inter_prodSet_shiftedProdRectPow_limsup` on
general product Ahlfors-regular probability spaces `(prodSet X, prodMeasure μ)`. -/
theorem le_dimH_ball_inter_prodSet_shiftedProdRectLimsup {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    [∀ j, AddCommGroup (E j)] [∀ j, IsIsometricVAdd (E j) (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ a t : Fin d → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    {J : ℕ → Set (∀ j, E j)} (hJ_fin : ∀ k, (J k).Finite)
    (hJ_ne : ∀ᶠ k in Filter.atTop, (J k).Nonempty)
    (hy_X : ∀ k, ∀ y ∈ J k, y ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ) (prodSet X \
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j))) Filter.atTop) = 0)
    {γ : ℕ → (∀ j, E j) → (∀ j, E j)}
    (hγ_X : ∀ k, ∀ y ∈ J k, y + γ k y ∈ prodSet X)
    (hγ_shift : ∀ j : Fin d, ∃ C : ℝ, ∀ᶠ k in Filter.atTop,
      ∀ y ∈ J k, dist (0 : E j) (γ k y j) ≤ C * (r k) ^ (a j))
    {z : ∀ j, E j} (hz : z ∈ prodSet X) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ENNReal.ofReal (weightedWangWuDim δ a t) ≤
      dimH (Metric.ball z r₀ ∩ prodSet X ∩
        Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect (y + γ k y) (fun j ↦ (r k) ^ (a j + t j)))
          Filter.atTop) := by
  classical
  by_cases hd : d = 0
  · subst hd; rw [weightedWangWuDim_zero_dim]; simp
  have : ∀ k : ℕ, Finite (J k) := fun k ↦ (hJ_fin k).to_subtype
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  have : IsProbabilityMeasure (prodMeasure μ) := isProbabilityMeasure_prodMeasure hX
  have : ∀ j, SecondCountableTopology (E j) :=
    fun j ↦ UniformSpace.secondCountable_of_separable (E j)
  have hinf : Infinite (Σ k : ℕ, J k) := by
    refine Infinite.of_injective
      (fun m : ℕ ↦
        let k := (Filter.eventually_atTop.mp hJ_ne).choose + m
        have hk : (J k).Nonempty :=
          (Filter.eventually_atTop.mp hJ_ne).choose_spec k (Nat.le_add_right _ _)
        (⟨k, ⟨hk.some, hk.some_mem⟩⟩ : Σ k : ℕ, J k))
      fun m₁ m₂ h ↦ ?_
    have hk_eq : (Filter.eventually_atTop.mp hJ_ne).choose + m₁ =
        (Filter.eventually_atTop.mp hJ_ne).choose + m₂ := congrArg Sigma.fst h
    omega
  let e : ℕ ≃ Σ k : ℕ, J k := (Classical.choice (nonempty_denumerable (Σ k : ℕ, J k))).eqv.symm
  let kSeq : ℕ → ℕ := fun m ↦ (e m).1
  let ySeq : ℕ → ∀ j, E j := fun m ↦ (e m).2.1
  have hkSeq_tend : Filter.Tendsto kSeq Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro N
    let S_fin : Finset (Σ k : ℕ, J k) :=
      (Finset.range N).biUnion fun k ↦
        (hJ_fin k).toFinset.attach.image fun y ↦
          (⟨k, ⟨y.1, (hJ_fin k).mem_toFinset.mp y.2⟩⟩ : Σ k : ℕ, J k)
    refine ⟨S_fin.sup (fun p ↦ e.symm p) + 1, fun m hm ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hmem : e m ∈ S_fin :=
      Finset.mem_biUnion.mpr ⟨kSeq m, Finset.mem_range.mpr hlt,
        Finset.mem_image.mpr ⟨⟨(e m).2.1, (hJ_fin _).mem_toFinset.mpr (e m).2.2⟩,
          Finset.mem_attach _ _, by ext <;> rfl⟩⟩
    have hle : m ≤ S_fin.sup (fun p ↦ e.symm p) := by
      simpa using Finset.le_sup (f := fun p ↦ e.symm p) hmem
    omega
  have hlimsup_seq : ∀ (b : Fin d → ℝ) (sh : ℕ → (∀ j, E j) → (∀ j, E j)),
      Filter.limsup (fun m ↦ prodRectPow (ySeq m + sh (kSeq m) (ySeq m)) (r (kSeq m)) b)
        Filter.atTop =
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect (y + sh k y) (fun j ↦ (r k) ^ b j))
        Filter.atTop := by
    intro b sh; ext w
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.mem_limsup_iff_frequently_mem]
    simp only [Set.mem_iUnion, exists_prop, prodRectPow_def]
    constructor
    · intro hfreq; rw [Filter.frequently_atTop] at hfreq ⊢; intro N
      obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
        (hkSeq_tend.eventually (Filter.eventually_ge_atTop N))
      obtain ⟨m, hm, hwm⟩ := hfreq M₁
      exact ⟨kSeq m, hM₁ m hm, ySeq m, (e m).2.2, hwm⟩
    · intro hfreq; rw [Filter.frequently_atTop] at hfreq ⊢; intro M
      obtain ⟨k, hkN, y, hyJ, hwy⟩ := hfreq ((Finset.range M).sup kSeq + 1)
      let m : ℕ := e.symm ⟨k, ⟨y, hyJ⟩⟩
      have hk_eq : kSeq m = k := by dsimp [kSeq, m]; rw [Equiv.apply_symm_apply]
      have hy_eq : ySeq m = y := by dsimp [ySeq, m]; rw [Equiv.apply_symm_apply]
      have hm_ge : M ≤ m := by
        by_contra hlt; push Not at hlt
        have hle : k ≤ (Finset.range M).sup kSeq := by
          rw [← hk_eq]; exact Finset.le_sup (Finset.mem_range.mpr hlt)
        omega
      exact ⟨m, hm_ge, by rwa [hk_eq, hy_eq]⟩
  have hfull_seq : (prodMeasure μ)
      (Filter.limsup (fun m ↦ prodRectPow (ySeq m) (r (kSeq m)) a) Filter.atTop) =
      (prodMeasure μ) (prodSet X) := by
    have h0 := hlimsup_seq a (fun _ _ ↦ 0)
    simp only [add_zero] at h0
    rw [h0]
    let W₀ := Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j))) Filter.atTop
    have hX1 : (prodMeasure μ) (prodSet X) = 1 := by
      rw [prodSet_def, prodMeasure_pi]
      exact Finset.prod_eq_one fun j _ ↦ (hX j).measure_eq_one
    refine le_antisymm ((prob_le_one (μ := prodMeasure μ)).trans_eq hX1.symm) ?_
    have hsub : prodSet X ⊆ W₀ ∪ (prodSet X \ W₀) := fun w hw ↦ by
      by_cases hwW : w ∈ W₀ <;> [exact Or.inl hwW; exact Or.inr ⟨hw, hwW⟩]
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq (by rw [hfull, add_zero])
  have hshift_seq : ∀ j : Fin d, ∃ C : ℝ, ∀ᶠ m in Filter.atTop,
      dist (0 : E j) (γ (kSeq m) (ySeq m) j) * (r (kSeq m)) ^ (-a j) ≤ C := fun j ↦ by
    obtain ⟨C, hC⟩ := hγ_shift j
    refine ⟨C, (hkSeq_tend.eventually hC).mono fun m hm ↦ ?_⟩
    have hra : 0 < (r (kSeq m)) ^ (a j) := Real.rpow_pos_of_pos (hr_pos _) (a j)
    rw [Real.rpow_neg (hr_pos _).le, ← div_eq_mul_inv, div_le_iff₀ hra]
    exact hm (ySeq m) (e m).2.2
  have hres := le_dimH_ball_inter_prodSet_shiftedProdRectPow_limsup hX ha ht
    (x := ySeq) (γ := fun m ↦ γ (kSeq m) (ySeq m)) (r := fun m ↦ r (kSeq m))
    (fun m ↦ hy_X (kSeq m) (ySeq m) (e m).2.2)
    (fun m ↦ hγ_X (kSeq m) (ySeq m) (e m).2.2)
    (fun m ↦ hr_pos (kSeq m)) (hr_tend.comp hkSeq_tend) hfull_seq hshift_seq hz hr₀
  rwa [hlimsup_seq (a + t) γ] at hres

/-- **Theorem 3.4 (`\label{shifted mtprr}`, `main.tex:479-522`, global `prodSet X` family form)**:
global counterpart of `le_dimH_ball_inter_prodSet_shiftedProdRectLimsup` on `prodSet X`. -/
theorem le_dimH_prodSet_inter_shiftedProdRectLimsup {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    [∀ j, AddCommGroup (E j)] [∀ j, IsIsometricVAdd (E j) (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ a t : Fin d → ℝ}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    {J : ℕ → Set (∀ j, E j)} (hJ_fin : ∀ k, (J k).Finite)
    (hJ_ne : ∀ᶠ k in Filter.atTop, (J k).Nonempty)
    (hy_X : ∀ k, ∀ y ∈ J k, y ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ) (prodSet X \
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j))) Filter.atTop) = 0)
    {γ : ℕ → (∀ j, E j) → (∀ j, E j)}
    (hγ_X : ∀ k, ∀ y ∈ J k, y + γ k y ∈ prodSet X)
    (hγ_shift : ∀ j : Fin d, ∃ C : ℝ, ∀ᶠ k in Filter.atTop,
      ∀ y ∈ J k, dist (0 : E j) (γ k y j) ≤ C * (r k) ^ (a j)) :
    ENNReal.ofReal (weightedWangWuDim δ a t) ≤
      dimH (prodSet X ∩
        Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect (y + γ k y) (fun j ↦ (r k) ^ (a j + t j)))
          Filter.atTop) := by
  let z₀ : ∀ j, E j := fun j ↦ (hX j).nonempty.some
  have hz₀ : z₀ ∈ prodSet X := mem_prodSet_iff.mpr fun j ↦ (hX j).nonempty.some_mem
  obtain ⟨R_bdd, hR_bdd⟩ := (isBounded_prodSet_of_factors hX).subset_ball z₀
  let R : ℝ := max R_bdd 1
  have hsub : prodSet X ⊆ Metric.ball z₀ R :=
    hR_bdd.trans (Metric.ball_subset_ball (le_max_left _ _))
  simpa only [inter_eq_right.mpr hsub] using le_dimH_ball_inter_prodSet_shiftedProdRectLimsup
    hX ha ht hJ_fin hJ_ne hy_X hr_pos hr_tend hfull hγ_X hγ_shift hz₀ (r₀ := R)
    (lt_of_lt_of_le one_pos (le_max_right R_bdd 1))

/-! ### Specialization to `[0, 1]^d` with Lebesgue Measure -/

/-- **Theorem 3.4 (`\label{shifted mtprr}`, `main.tex:479-522`, `[0, 1]^d` local ball form)**:
specialization of `le_dimH_ball_inter_prodSet_shiftedProdRectLimsup` to
`(X_j, μ_j, δ_j) = ([0, 1], volume.restrict [0, 1], 1)`. -/
theorem le_dimH_ball_inter_shiftedRectLimsup {d : ℕ} (hd : 1 ≤ d)
    {a t : Fin d → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {J : ℕ → Set (Fin d → ℝ)} (hJ_fin : ∀ k, (J k).Finite)
    (hJ_ne : ∀ᶠ k in Filter.atTop, (J k).Nonempty)
    (hy_Icc : ∀ k, ∀ y ∈ J k, y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : volume (Set.Icc (0 : Fin d → ℝ) 1 \
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i)))
        Filter.atTop) = 0)
    {γ : ℕ → (Fin d → ℝ) → (Fin d → ℝ)}
    (hγ_Icc : ∀ k, ∀ y ∈ J k, y + γ k y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hγ_shift : ∀ j : Fin d, ∃ C : ℝ, ∀ᶠ k in Filter.atTop,
      ∀ y ∈ J k, |γ k y j| ≤ C * (r k) ^ (a j))
    {x₀ : Fin d → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1) :
    ENNReal.ofReal (wangWuDim a t) ≤
      dimH (Metric.ball x₀ r₀ ∩
        Filter.limsup (fun k ↦ ⋃ y ∈ J k, openAxisRect (y + γ k y) (fun i ↦ (r k) ^ (a i + t i)))
          Filter.atTop) := by
  let _ := hd
  let X_fac : Fin d → Set ℝ := fun _ ↦ Set.Icc 0 1
  let μ_fac : Fin d → Measure ℝ := fun _ ↦ (volume : Measure ℝ).restrict (Set.Icc 0 1)
  have hrect_eq : ∀ (y : Fin d → ℝ) (R : Fin d → ℝ), prodRect y R = openAxisRect y R := by
    intro y R; ext z; simp [mem_prodRect_iff, mem_openAxisRect_iff, Real.dist_eq]
  have hfull_fac : (prodMeasure μ_fac) (prodSet X_fac \
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun i ↦ (r k) ^ (a i))) Filter.atTop) = 0 := by
    simp_rw [hrect_eq]
    rw [prodMeasure_unitInterval_eq, prodSet_unitInterval_eq,
      Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null inter_subset_left hfull
  have hshift_fac : ∀ j : Fin d, ∃ C : ℝ, ∀ᶠ k in Filter.atTop,
      ∀ y ∈ J k, dist (0 : ℝ) (γ k y j) ≤ C * (r k) ^ (a j) := fun j ↦ by
    obtain ⟨C, hC⟩ := hγ_shift j
    exact ⟨C, hC.mono fun k hk y hy ↦ by simpa [Real.dist_eq] using hk y hy⟩
  have hres := le_dimH_ball_inter_prodSet_shiftedProdRectLimsup
    (X := X_fac) (μ := μ_fac) (δ := fun _ ↦ 1)
    (fun _ ↦ isAhlforsProbFactor_unitInterval) ha ht hJ_fin hJ_ne
    (fun k y hy ↦ by rw [prodSet_unitInterval_eq]; exact hy_Icc k y hy)
    hr_pos hr_tend hfull_fac
    (fun k y hy ↦ by rw [prodSet_unitInterval_eq]; exact hγ_Icc k y hy)
    hshift_fac
    (by rw [prodSet_unitInterval_eq]; exact hB_sub (Metric.mem_ball_self hr₀)) hr₀
  rw [weightedWangWuDim_one, prodSet_unitInterval_eq, inter_eq_left.mpr hB_sub] at hres
  simpa only [hrect_eq] using hres

/-- **Theorem 3.4 (`\label{shifted mtprr}`, `main.tex:479-522`, `[0, 1]^d` global form)**:
global counterpart of `le_dimH_ball_inter_shiftedRectLimsup` on `[0, 1]^d`. -/
theorem le_dimH_shiftedRectLimsup {d : ℕ} (hd : 1 ≤ d)
    {a t : Fin d → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {J : ℕ → Set (Fin d → ℝ)} (hJ_fin : ∀ k, (J k).Finite)
    (hJ_ne : ∀ᶠ k in Filter.atTop, (J k).Nonempty)
    (hy_Icc : ∀ k, ∀ y ∈ J k, y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : volume (Set.Icc (0 : Fin d → ℝ) 1 \
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, openAxisRect y (fun i ↦ (r k) ^ (a i)))
        Filter.atTop) = 0)
    {γ : ℕ → (Fin d → ℝ) → (Fin d → ℝ)}
    (hγ_Icc : ∀ k, ∀ y ∈ J k, y + γ k y ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hγ_shift : ∀ j : Fin d, ∃ C : ℝ, ∀ᶠ k in Filter.atTop,
      ∀ y ∈ J k, |γ k y j| ≤ C * (r k) ^ (a j)) :
    ENNReal.ofReal (wangWuDim a t) ≤
      dimH (Set.Icc (0 : Fin d → ℝ) 1 ∩
        Filter.limsup (fun k ↦ ⋃ y ∈ J k, openAxisRect (y + γ k y) (fun i ↦ (r k) ^ (a i + t i)))
          Filter.atTop) := by
  have hB_sub : Metric.ball (fun _ : Fin d ↦ (1 / 2 : ℝ)) (1 / 2) ⊆ Set.Icc (0 : Fin d → ℝ) 1 := by
    intro x hx
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hx
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · have hi := abs_lt.mp (by simpa [Real.dist_eq] using hx i)
        simp only [Pi.zero_apply, Pi.one_apply]; linarith
  exact (le_dimH_ball_inter_shiftedRectLimsup hd ha ht hJ_fin hJ_ne hy_Icc hr_pos hr_tend
    hfull hγ_Icc hγ_shift (by norm_num) hB_sub).trans
    (dimH_mono (inter_subset_inter_left _ hB_sub))

end GeneralShiftedRectanglesMTP

end Papers.arxiv_2502_09807
