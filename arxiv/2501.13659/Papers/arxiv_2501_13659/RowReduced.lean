module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnupriya Anupindi, Peter Kritzer,
   "Reduced digital nets", arXiv:2501.13659, https://arxiv.org/abs/2501.13659. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13659.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quality Parameters and Structure of Row-Reduced Digital Nets

This module formalizes Section 2.1 and Section 2.2 of Anupindi and Kritzer,
*Reduced digital nets* (`arXiv:2501.13659v1`):
- Theorem 1 (`\label{AKth:main_result_row_red}`, `\eqref{AKeq:rho_row_CT}`): sharp two-sided bounds
  on the linear independence parameter `ρ_m` and upper bound `min(m, max(t, w_s))` on the minimal
  quality parameter of row-reduced digital nets;
- Section 2.1 (`\eqref{AKeq:MM_product}`, Remark 1 `\eqref{AKeq:rep_val_rowred}`, Remark 2):
  column-row outer product decomposition `X A = ∑_j ξ_j a_j`, grid quantization of row-reduced
  coordinates to multiples of `b^{-(m - min(m, w_j))}`, and `b^{m - min(m, w_j)}`-periodicity of
  column-reduced coordinates;
- Corollary 1: quality parameter bounds for coordinate
  projections of row-reduced digital nets.

## Main declarations

- `Papers.arxiv_2501_13659.linearIndepParam_rowReduceMatrices_bounds`,
  `Papers.arxiv_2501_13659.minQualityParam_rowReduceMatrices_le`:
  Theorem 1.
- `Papers.arxiv_2501_13659.nodeMatrix_mul_eq_sum_outer`,
  `Papers.arxiv_2501_13659.rowReduce_coord_mem_grid`,
  `Papers.arxiv_2501_13659.colReduce_coord_periodic`:
  matrix-matrix outer-product expansion and structural properties in Remarks 1 and 2.
- `Papers.arxiv_2501_13659.linearIndepParam_proj_rowReduceMatrices_bounds`,
  `Papers.arxiv_2501_13659.projMinQualityParam_rowReduceMatrices_le`:
  Corollary 1.

## Source correspondence

- `Row_red_250123_arXiv.tex`:
  Theorem 1 (`\label{AKth:main_result_row_red}`, `\eqref{AKeq:rho_row_CT}`),
  Section 2.1 (`\eqref{AKeq:MM_product}`, Remark 1 `\eqref{AKeq:rep_val_rowred}`, Remark 2),
  and Corollary 1.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2501_13659

/-! ### 1. Quality parameter bounds for row-reduced digital nets (Theorem 1) -/

/-- Monotone-weight form of Theorem 1: if `C` generates a digital `(t, m, s)`-net over `ZMod b`
and `w : Fin s → ℕ` is monotone with last entry `wLast`, then `ρ_m` of `rowReduceMatrices w C`
lies between `max 0 (m - max t (w wLast))` and `max 0 (m - w wLast)`. -/
theorem linearIndepParam_rowReduceMatrices_bounds_of_monotone {b t m s : ℕ} [hp : Fact b.Prime]
    (hs : 1 ≤ s) {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)}
    (hC : QMC.IsTMSNet b t m s (QMC.digitalNetPoint b m s C))
    (w : Fin s → ℕ) (hw : Monotone w) :
    let wLast : Fin s := ⟨s - 1, by omega⟩
    max 0 (m - max t (w wLast)) ≤ QMC.linearIndepParam (rowReduceMatrices w C) ∧
      QMC.linearIndepParam (rowReduceMatrices w C) ≤ max 0 (m - w wLast) := by
  intro wLast
  have htm : t ≤ m := hC.le
  have hrhoC : m - t ≤ QMC.linearIndepParam C :=
    (QMC.isTMSNet_digitalNetPoint_iff hs htm C).1 hC
  by_cases hwm : m ≤ w wLast
  · have hrho0 : QMC.linearIndepParam (rowReduceMatrices w C) = 0 := by
      by_contra hne
      have hd1 : 1 ≤ QMC.linearIndepParam (rowReduceMatrices w C) := by omega
      have hlin := (QMC.isLinearIndepRows_iff_le_linearIndepParam hs
        (rowReduceMatrices w C) 1).2 hd1
      let dv : Fin s → ℕ := Pi.single wLast 1
      have hsum : ∑ j : Fin s, dv j = 1 := by simp [dv]
      obtain ⟨_, hli⟩ := hlin dv hsum
      have h0 := hli.ne_zero ⟨wLast, ⟨0, by simp [dv]⟩⟩
      apply h0
      ext r
      simp [rowReduceMatrices_apply, rowReduceMatrix_apply, hwm]
    rw [hrho0]
    have h0_left : max 0 (m - max t (w wLast)) = 0 := by
      simp [Nat.sub_eq_zero_of_le (hwm.trans (le_max_right _ _))]
    have h0_right : max 0 (m - w wLast) = 0 := by simp [Nat.sub_eq_zero_of_le hwm]
    rw [h0_left, h0_right]
    simp
  · have hw_lt : w wLast < m := by omega
    have hlow : max 0 (m - max t (w wLast)) ≤ QMC.linearIndepParam (rowReduceMatrices w C) := by
      simp only [Nat.zero_max]
      rw [← QMC.isLinearIndepRows_iff_le_linearIndepParam hs]
      let d := m - max t (w wLast)
      have hd_le_t : d ≤ m - t := by omega
      have hlinC : QMC.IsLinearIndepRows C d :=
        (QMC.isLinearIndepRows_iff_le_linearIndepParam hs C d).2 (hd_le_t.trans hrhoC)
      intro dv hdv
      obtain ⟨hdv_m, hliC⟩ := hlinC dv hdv
      refine ⟨hdv_m, ?_⟩
      have hrow_eq : (fun (p : (j : Fin s) × Fin (dv j)) (r : Fin m) ↦
          rowReduceMatrices w C p.1 ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (hdv_m p.1)⟩ r) =
          (fun (p : (j : Fin s) × Fin (dv j)) (r : Fin m) ↦
            C p.1 ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (hdv_m p.1)⟩ r) := by
        ext p r
        have hp_le_d : dv p.1 ≤ d :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.1)).trans hdv.le
        have hwj : w p.1 ≤ w wLast := hw (by simp [wLast, Fin.le_def]; omega)
        have hmin : min m (w p.1) = w p.1 := Nat.min_eq_right (by omega)
        have hilt : p.2.1 < m - min m (w p.1) := by omega
        simp [rowReduceMatrices_apply, rowReduceMatrix_apply, hilt]
      rw [hrow_eq]
      exact hliC
    have hhigh : QMC.linearIndepParam (rowReduceMatrices w C) ≤ max 0 (m - w wLast) := by
      simp only [Nat.zero_max]
      by_contra hgt
      let d := QMC.linearIndepParam (rowReduceMatrices w C)
      have hlin := (QMC.isLinearIndepRows_iff_le_linearIndepParam hs
        (rowReduceMatrices w C) d).2 le_rfl
      let dv : Fin s → ℕ := Pi.single wLast d
      have hsum : ∑ j : Fin s, dv j = d := by simp [dv]
      obtain ⟨_, hli⟩ := hlin dv hsum
      have hi_lt : m - w wLast < dv wLast := by simp only [dv, Pi.single_eq_same]; omega
      have h0 := hli.ne_zero ⟨wLast, ⟨m - w wLast, hi_lt⟩⟩
      apply h0
      ext r
      have hmin : min m (w wLast) = w wLast := Nat.min_eq_right hw_lt.le
      simp [rowReduceMatrices_apply, rowReduceMatrix_apply, hmin]
    exact ⟨hlow, hhigh⟩

/-- Theorem 1 (`\label{AKth:main_result_row_red}`, `\eqref{AKeq:rho_row_CT}`): for a digital
`(t, m, s)`-net over `ZMod b` (`[Fact b.Prime]`) and reduction indices `0 = w_0 ≤ … ≤ w_{s-1}`,
the linear independence parameter of the row-reduced matrices satisfies
`max(0, m - max(t, w_{s-1})) ≤ ρ_m(C̃) ≤ max(0, m - w_{s-1})`. -/
theorem linearIndepParam_rowReduceMatrices_bounds {b t m s : ℕ} [hp : Fact b.Prime]
    (hs : 1 ≤ s) {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)}
    (hC : QMC.IsTMSNet b t m s (QMC.digitalNetPoint b m s C))
    (w : Fin s → ℕ) (hw : IsReductionIndices w) :
    let wLast : Fin s := ⟨s - 1, by omega⟩
    max 0 (m - max t (w wLast)) ≤ QMC.linearIndepParam (rowReduceMatrices w C) ∧
      QMC.linearIndepParam (rowReduceMatrices w C) ≤ max 0 (m - w wLast) := by
  rw [isReductionIndices_iff] at hw
  exact linearIndepParam_rowReduceMatrices_bounds_of_monotone hs hC w hw.2

/-- Theorem 1 quality parameter bound: the minimal quality
parameter `t̃` of the row-reduced digital net satisfies `t̃ ≤ min(m, max(t, w_{s-1}))`. -/
theorem minQualityParam_rowReduceMatrices_le {b t m s : ℕ} [hp : Fact b.Prime]
    (hs : 1 ≤ s) {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)}
    (hC : QMC.IsTMSNet b t m s (QMC.digitalNetPoint b m s C))
    (w : Fin s → ℕ) (hw : IsReductionIndices w) :
    let wLast : Fin s := ⟨s - 1, by omega⟩
    QMC.minQualityParam b m s (QMC.digitalNetPoint b m s (rowReduceMatrices w C)) ≤
      min m (max t (w wLast)) := by
  intro wLast
  rw [QMC.minQualityParam_digitalNetPoint hs]
  have hlow := (linearIndepParam_rowReduceMatrices_bounds hs hC w hw).1
  dsimp only [wLast] at hlow ⊢
  simp only [Nat.zero_max] at hlow
  omega

/-! ### 2. Outer-product expansion and coordinate structure (Section 2.1, Remarks 1–2) -/

/-- Equation `\eqref{AKeq:MM_product}`: the `N × τ` matrix-matrix product `X A` decomposes as the
sum over `j ∈ Fin s` of the rank-one outer products `ξ_j a_j` of the `j`-th column of `X` and
the `j`-th row of `A`. -/
theorem nodeMatrix_mul_eq_sum_outer {N s τ : ℕ} (x : Fin N → Fin s → ℝ)
    (A : Matrix (Fin s) (Fin τ) ℝ) :
    nodeMatrix x * A = ∑ j : Fin s, Matrix.of fun (k : Fin N) (l : Fin τ) ↦ x k j * A j l := by
  ext k l
  simp [Matrix.mul_apply, Matrix.sum_apply]

private lemma base_digits_sum_lt {b : ℕ} (hb : 1 < b) :
    ∀ (n : ℕ) (d : ℕ → ℕ), (∀ u < n, d u < b) → ∑ u ∈ Finset.range n, d u * b ^ u < b ^ n
  | 0, _, _ => by simp
  | n + 1, d, hd => by
    rw [Finset.sum_range_succ]
    have hhead : d n ≤ b - 1 := Nat.le_pred_of_lt (hd n (Nat.lt_succ_self n))
    have htail := base_digits_sum_lt hb n d (fun u hu ↦ hd u (Nat.lt_succ_of_lt hu))
    calc (∑ u ∈ Finset.range n, d u * b ^ u) + d n * b ^ n
        < b ^ n + (b - 1) * b ^ n :=
          Nat.add_lt_add_of_lt_of_le htail (Nat.mul_le_mul_right _ hhead)
      _ = b ^ (n + 1) := by
          cases b with
          | zero => omega
          | succ b' => simp [pow_succ]; ring

/-- Remark 1 (`\eqref{AKeq:rep_val_rowred}`): every coordinate generated by a row-reduced matrix
`rowReduceMatrix w C` lies in the grid `{a / b^{m - min(m, w)} : 0 ≤ a < b^{m - min(m, w)}}`. -/
theorem rowReduce_coord_mem_grid {b m : ℕ} (hb : 1 < b) (w : ℕ)
    (C : Matrix (Fin m) (Fin m) (ZMod b)) (k : ℕ) :
    ∃ a : ℕ, a < b ^ (m - min m w) ∧
      QMC.digitalNetCoord b m (rowReduceMatrix w C) k =
        (a : ℝ) / (b : ℝ) ^ (m - min m w) := by
  have : NeZero b := ⟨by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨0, by simp, by simp [QMC.digitalNetCoord_def]⟩
  let r := m - min m w
  have hr_le : r ≤ m := Nat.sub_le m _
  let a : ℕ := ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < r),
    (((rowReduceMatrix w C).mulVec (QMC.digitVec b m k) i).val) * b ^ (r - 1 - i.1)
  have hval_lt : ∀ i : Fin m,
      (((rowReduceMatrix w C).mulVec (QMC.digitVec b m k) i).val) < b :=
    fun i ↦ ZMod.val_lt _
  have ha_lt : a < b ^ r := by
    have hbij : a = ∑ l ∈ (Finset.range r).attach,
        (((rowReduceMatrix w C).mulVec (QMC.digitVec b m k)
          ⟨l.1, lt_of_lt_of_le (Finset.mem_range.1 l.2) hr_le⟩).val) *
          b ^ (r - 1 - l.1) := by
      dsimp only [a]
      symm
      refine Finset.sum_bij
        (fun (l : ↥(Finset.range r)) _ ↦
          (⟨l.1, lt_of_lt_of_le (Finset.mem_range.1 l.2) hr_le⟩ : Fin m))
        ?_ ?_ ?_ ?_
      · intro l _
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 l.2⟩
      · intro l₁ _ l₂ _ h
        exact Subtype.ext (Fin.ext_iff.1 h)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.1, Finset.mem_range.2 hi⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
      · intro _ _; rfl
    have hrev : a = ∑ u ∈ Finset.range r,
        (((rowReduceMatrix w C).mulVec (QMC.digitVec b m k)
          ⟨r - 1 - u, by omega⟩).val) * b ^ u := by
      rw [hbij]
      refine Finset.sum_bij (fun l _ ↦ r - 1 - l.1) ?_ ?_ ?_ ?_
      · intro l _
        have hlr := Finset.mem_range.1 l.2
        exact Finset.mem_range.2 (by omega)
      · intro l₁ _ l₂ _ h
        have h1 := Finset.mem_range.1 l₁.2
        have h2 := Finset.mem_range.1 l₂.2
        exact Subtype.ext (by omega)
      · intro u hu
        have hur := Finset.mem_range.1 hu
        refine ⟨⟨r - 1 - u, Finset.mem_range.2 (by omega)⟩, Finset.mem_attach _ _, ?_⟩
        dsimp only
        omega
      · intro l _
        have hlr : l.1 < m - min m w := Finset.mem_range.1 l.2
        have hidx : (⟨r - 1 - (r - 1 - l.1), by have := hm_pos; omega⟩ : Fin m) =
            ⟨l.1, lt_of_lt_of_le hlr hr_le⟩ := Fin.ext (by dsimp only [r]; omega)
        rw [hidx]
    rw [hrev]
    exact base_digits_sum_lt hb r
      (fun u ↦ (((rowReduceMatrix w C).mulVec (QMC.digitVec b m k)
        ⟨r - 1 - u, by have := hm_pos; omega⟩).val))
      (fun _ _ ↦ hval_lt _)
  refine ⟨a, ha_lt, ?_⟩
  rw [QMC.digitalNetCoord_def]
  have hbpos : (0 : ℝ) < b := by positivity
  have hbr_ne : (b : ℝ) ^ r ≠ 0 := by positivity
  rw [eq_div_iff hbr_ne]
  have hsplit : ∑ i : Fin m,
      ((((rowReduceMatrix w C).mulVec (QMC.digitVec b m k) i).val : ℝ) / (b : ℝ) ^ (i.1 + 1)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < r),
        ((((rowReduceMatrix w C).mulVec (QMC.digitVec b m k) i).val : ℝ) /
          (b : ℝ) ^ (i.1 + 1)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hrow0 : ((rowReduceMatrix w C).mulVec (QMC.digitVec b m k)) i = 0 := by
      simp [Matrix.mulVec_apply, dotProduct, rowReduceMatrix_apply, r, hi]
    simp [hrow0]
  rw [hsplit, Finset.sum_mul]
  dsimp only [a]
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hexp : (b : ℝ) ^ r = (b : ℝ) ^ (i.1 + 1) * (b : ℝ) ^ (r - 1 - i.1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hexp, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- Remark 2 (Section 2.1): for a column-reduced matrix `colReduceMatrix w C`, the `k`-th
coordinate depends only on `k mod b^{m - min(m, w)}`, producing `b^{min(m, w)}` identical
blocks of length `b^{m - min(m, w)}`. -/
theorem colReduce_coord_periodic {b m : ℕ} (hb : 1 < b) (w : ℕ)
    (C : Matrix (Fin m) (Fin m) (ZMod b)) (k : ℕ) :
    QMC.digitalNetCoord b m (colReduceMatrix w C) k =
      QMC.digitalNetCoord b m (colReduceMatrix w C) (k % b ^ (m - min m w)) := by
  have : NeZero b := ⟨by omega⟩
  rw [QMC.digitalNetCoord_def, QMC.digitalNetCoord_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 3
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, colReduceMatrix_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs with hr
  · congr 1
    rw [QMC.digitVec_apply, QMC.digitVec_apply]
    congr 1
    rw [QMC.digit_def, QMC.digit_def]
    have hexp : b ^ (m - min m w) = b ^ r.1 * (b * b ^ (m - min m w - r.1 - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hexp, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  · rw [zero_mul, zero_mul]

/-! ### 3. Quality parameters of projections of row-reduced digital nets (Corollary 1) -/

private lemma projMatrices_rowReduceMatrices_eq {m s : ℕ} {R : Type*} [Zero R]
    (w : Fin s → ℕ) (C : Fin s → Matrix (Fin m) (Fin m) R) (u : Finset (Fin s)) :
    QMC.projMatrices (rowReduceMatrices w C) u =
      rowReduceMatrices (fun i : Fin u.card ↦ w (u.orderEmbOfFin rfl i))
        (QMC.projMatrices C u) := by
  ext i a r
  simp [QMC.projMatrices_apply, rowReduceMatrices_apply, rowReduceMatrix_apply]

/-- Corollary 1 (`\label{AKlem:t_value_red_proj}`, linear independence bounds): for every
nonempty subset `u ⊆ Fin s` with maximum element `uMax = u.max' hu`,
`max(0, m - max(w uMax, t_u)) ≤ ρ_m((C̃_j)_{j ∈ u}) ≤ max(0, m - w uMax)`. -/
theorem linearIndepParam_proj_rowReduceMatrices_bounds {b m s : ℕ} [hp : Fact b.Prime]
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)} {tProj : Finset (Fin s) → ℕ}
    (hC : IsProjectedDigitalNet b m s tProj C)
    (w : Fin s → ℕ) (hw : IsReductionIndices w)
    (u : Finset (Fin s)) (hu : u.Nonempty) :
    let uMax : Fin s := u.max' hu
    max 0 (m - max (w uMax) (tProj u)) ≤
      QMC.linearIndepParam (QMC.projMatrices (rowReduceMatrices w C) u) ∧
    QMC.linearIndepParam (QMC.projMatrices (rowReduceMatrices w C) u) ≤
      max 0 (m - w uMax) := by
  intro uMax
  rw [isProjectedDigitalNet_iff] at hC
  rw [isReductionIndices_iff] at hw
  have hucard : 1 ≤ u.card := Finset.Nonempty.card_pos hu
  have hnet_u : QMC.IsTMSNet b (tProj u) m u.card
      (QMC.digitalNetPoint b m u.card (QMC.projMatrices C u)) := by
    rw [← QMC.digitalNetPoint_projMatrices]
    exact hC.2 u hu
  let wu : Fin u.card → ℕ := fun i ↦ w (u.orderEmbOfFin rfl i)
  have hwu_mono : Monotone wu := hw.2.comp (u.orderEmbOfFin rfl).monotone
  have hlast_eq : wu ⟨u.card - 1, by omega⟩ = w uMax := by
    dsimp only [wu, uMax]
    congr 1
    exact Finset.orderEmbOfFin_last rfl hucard
  rw [projMatrices_rowReduceMatrices_eq]
  have hbds := linearIndepParam_rowReduceMatrices_bounds_of_monotone hucard hnet_u wu hwu_mono
  dsimp only at hbds
  rw [hlast_eq, Nat.max_comm (tProj u) (w uMax)] at hbds
  exact hbds

/-- Corollary 1 (`\label{AKlem:t_value_red_proj}`, minimal quality parameter bound): for every
nonempty subset `u ⊆ Fin s`, the minimal quality parameter `t̃_u` of the coordinate projection of
the row-reduced digital net onto `u` satisfies `t̃_u ≤ min(m, max(w uMax, t_u))`. -/
theorem projMinQualityParam_rowReduceMatrices_le {b m s : ℕ} [hp : Fact b.Prime]
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)} {tProj : Finset (Fin s) → ℕ}
    (hC : IsProjectedDigitalNet b m s tProj C)
    (w : Fin s → ℕ) (hw : IsReductionIndices w)
    (u : Finset (Fin s)) (hu : u.Nonempty) :
    let uMax : Fin s := u.max' hu
    projMinQualityParam b m s (QMC.digitalNetPoint b m s (rowReduceMatrices w C)) u ≤
      min m (max (w uMax) (tProj u)) := by
  intro uMax
  have hucard : 1 ≤ u.card := Finset.Nonempty.card_pos hu
  rw [projMinQualityParam_def, QMC.digitalNetPoint_projMatrices,
    QMC.minQualityParam_digitalNetPoint hucard]
  have hlow := (linearIndepParam_proj_rowReduceMatrices_bounds hC w hw u hu).1
  dsimp only [uMax] at hlow ⊢
  simp only [Nat.zero_max] at hlow
  omega

end Papers.arxiv_2501_13659
