module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
public import Papers.arxiv_2505_02336.PisotRoots
public import Papers.arxiv_2505_02336.Symbolic

import Papers.arxiv_2505_02336.GeneralDimension
import Papers.arxiv_2505_02336.OverlapBounds

/-!
# Joint Spectral Finiteness for Moving-Hole Adjacency Matrices

Joint spectral radius evaluation and Lagarias–Wang finiteness property for the De Bruijn adjacency
matrix family of base-`b` moving-hole open dynamical systems (`arXiv:2505.02336`). For `3 ≤ b` and
`2 ≤ m`, `Matrix.jointSpectralRadius (adjacencyMatrixSet b m) = poRoot b m`, the family satisfies
`Matrix.HasJointSpectralFiniteness`, every positive-period periodic progressively overlapping
sequence realizes `poRoot b m` (while periodic totally distinct sequences realize `tdRoot b m`),
and infinitely many non-constant finite blocks realize the joint spectral radius.

## Main declarations

* `MovingHole.adjacencyMatrixSet`, `MovingHole.mem_adjacencyMatrixSet_iff`,
  `MovingHole.finite_adjacencyMatrixSet`, `MovingHole.isBounded_adjacencyMatrixSet`,
  `MovingHole.nonempty_adjacencyMatrixSet_iff`, `MovingHole.nonempty_adjacencyMatrixSet`,
  `MovingHole.zero_notMem_adjacencyMatrixSet`,
  `MovingHole.zero_one_entries_of_mem_adjacencyMatrixSet`: De Bruijn adjacency matrix family.
* `MovingHole.jointSpectralRadius_adjacencyMatrixSet_le`,
  `MovingHole.perronRoot_prod_periodic_po_eq_pow`, `MovingHole.perronRoot_prod_periodic_po`,
  `MovingHole.perronRoot_prod_periodic_td`, `MovingHole.jointSpectralRadius_adjacencyMatrixSet`,
  `MovingHole.hasJointSpectralFiniteness_adjacencyMatrixSet`,
  `MovingHole.finiteness_and_periodic_po_jointSpectralRadius`: joint spectral radius, periodic
  PO/TD Perron root evaluations, and Lagarias–Wang finiteness property.
* `MovingHole.isProgressivelyOverlapping_subword`, `MovingHole.periodic_subword`,
  `MovingHole.exists_periodic_isProgressivelyOverlapping`,
  `MovingHole.exists_nonconst_periodic_isProgressivelyOverlapping`,
  `MovingHole.exists_mem_adjacencyMatrixSet_perronRoot_lt_jointSpectralRadius`,
  `MovingHole.infinite_nonconst_realizing_blocks_adjacencyMatrixSet`,
  `MovingHole.infinite_realizing_blocks_adjacencyMatrixSet`: periodic PO witnesses, strict-gap
  generator witness, and infinitude of realizing finite blocks.

## Source correspondence

- `Revision-Kong-Sun-Wang-2025.tex`:
  Subsection 1.3, Theorem `\label{thm:finiteness property}`,
  and Section 6 proof.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Matrix Topology Matrix.Norms.Operator

namespace MovingHole

/-! ### 1. Adjacency matrix family `adjacencyMatrixSet` -/

section AdjacencyMatrixSet
/-- The family `\mathcal{A} = \{A_d : d ∈ D_b^m\}` of De Bruijn transition matrices associated with
all length-`m` base-`b` forbidden blocks. -/
def adjacencyMatrixSet (b m : ℕ) :
    Set (Matrix (Fin (m - 1) → Fin b) (Fin (m - 1) → Fin b) ℝ) :=
  Set.range (transitionMatrix (b := b) (m := m))
theorem adjacencyMatrixSet_def (b m : ℕ) :
    adjacencyMatrixSet b m = Set.range (transitionMatrix (b := b) (m := m)) := rfl
@[simp, grind =]
theorem mem_adjacencyMatrixSet_iff {b m : ℕ}
    (A : Matrix (Fin (m - 1) → Fin b) (Fin (m - 1) → Fin b) ℝ) :
    A ∈ adjacencyMatrixSet b m ↔ ∃ d : Fin m → Fin b, transitionMatrix d = A := Iff.rfl
/-- Every transition matrix `transitionMatrix d` belongs to `adjacencyMatrixSet b m`. -/
theorem transitionMatrix_mem_adjacencyMatrixSet {b m : ℕ} (d : Fin m → Fin b) :
    transitionMatrix d ∈ adjacencyMatrixSet b m := ⟨d, rfl⟩
/-- `adjacencyMatrixSet b m` is finite for all `b, m : ℕ`. -/
theorem finite_adjacencyMatrixSet (b m : ℕ) : (adjacencyMatrixSet b m).Finite :=
  Set.finite_range (transitionMatrix (b := b) (m := m))
/-- `adjacencyMatrixSet b m` is bounded in the `L^∞` operator norm bornology for all `b, m : ℕ`. -/
theorem isBounded_adjacencyMatrixSet (b m : ℕ) :
    Bornology.IsBounded (adjacencyMatrixSet b m) := (finite_adjacencyMatrixSet b m).isBounded
/-- `adjacencyMatrixSet b m` is nonempty if and only if `1 ≤ b` or `m = 0`. -/
theorem nonempty_adjacencyMatrixSet_iff (b m : ℕ) :
    (adjacencyMatrixSet b m).Nonempty ↔ 1 ≤ b ∨ m = 0 := by
  rw [adjacencyMatrixSet_def, Set.range_nonempty_iff_nonempty]
  refine ⟨fun ⟨d⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inr rfl
    · exact Or.inl (Nat.one_le_of_lt (d ⟨0, hm⟩).isLt)
  · rcases h with hb | rfl
    · exact ⟨fun _ ↦ ⟨0, hb⟩⟩
    · exact ⟨Fin.elim0⟩
/-- For `1 ≤ b`, `adjacencyMatrixSet b m` is nonempty for every `m : ℕ`. -/
theorem nonempty_adjacencyMatrixSet {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    (adjacencyMatrixSet b m).Nonempty := (nonempty_adjacencyMatrixSet_iff b m).mpr (Or.inl hb)
/-- Every matrix in `adjacencyMatrixSet b m` has nonnegative entries. -/
theorem entry_nonneg_of_mem_adjacencyMatrixSet {b m : ℕ}
    {A : Matrix (Fin (m - 1) → Fin b) (Fin (m - 1) → Fin b) ℝ}
    (hA : A ∈ adjacencyMatrixSet b m) (u v : Fin (m - 1) → Fin b) : 0 ≤ A u v := by
  obtain ⟨d, rfl⟩ := hA; exact transitionMatrix_apply_nonneg d u v
/-- For `2 ≤ m`, every matrix in `adjacencyMatrixSet b m` is a binary (`0`–`1`) matrix. -/
theorem zero_one_entries_of_mem_adjacencyMatrixSet {b m : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin (m - 1) → Fin b) (Fin (m - 1) → Fin b) ℝ}
    (hA : A ∈ adjacencyMatrixSet b m) (u v : Fin (m - 1) → Fin b) : A u v = 0 ∨ A u v = 1 := by
  obtain ⟨d, rfl⟩ := hA; exact transitionMatrix_apply_eq_zero_or_one hm d u v
/-- For `2 ≤ b` and `1 ≤ m`, the zero matrix does not belong to `adjacencyMatrixSet b m`. -/
theorem zero_notMem_adjacencyMatrixSet {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    (0 : Matrix (Fin (m - 1) → Fin b) (Fin (m - 1) → Fin b) ℝ) ∉ adjacencyMatrixSet b m := by
  rintro ⟨d, hd⟩; have hpos := entryL1Norm_prod_transitionMatrix_pos hb hm (fun _ ↦ d) 1
  simp [hd] at hpos
end AdjacencyMatrixSet

/-! ### 2. Joint spectral radius evaluation and Lagarias–Wang finiteness property -/

section JointSpectralFiniteness
private lemma tendsto_const_rpow_inv_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ c ^ (k : ℝ)⁻¹) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    (Real.continuousAt_const_rpow hc.ne').tendsto.comp tendsto_inv_atTop_nhds_zero_nat

private lemma list_ofFn_succ_mul_periodic {α : Type*} {n : ℕ} {g : ℕ → α}
    (hg : Function.Periodic g n) (k : ℕ) :
    (List.ofFn fun i : Fin ((k + 1) * n) ↦ g i.1) =
      (List.ofFn fun i : Fin (k * n) ↦ g i.1) ++ (List.ofFn fun i : Fin n ↦ g i.1) := by
  refine List.ext_getElem (by simp [Nat.succ_mul]) fun i hi1 hi2 ↦ ?_
  by_cases hik : i < k * n
  · rw [List.getElem_append_left (by simp [hik])]; simp
  · have hle : k * n ≤ i := Nat.le_of_not_lt hik
    rw [List.getElem_append_right (by simp [hle])]; simp only [List.getElem_ofFn, List.length_ofFn]
    conv_lhs => rw [show i = (i - k * n) + k * n by omega]
    exact hg.nat_mul k (i - k * n)

private lemma prod_transitionMatrix_mul_period {b m n : ℕ} {ω : ℕ → Fin m → Fin b}
    (hper : Function.Periodic ω n) (k : ℕ) :
    (List.ofFn fun i : Fin (k * n) ↦ transitionMatrix (ω i.1)).prod =
      ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod) ^ k := by
  induction k with
  | zero =>
    have h0 : (List.ofFn fun i : Fin (0 * n) ↦ transitionMatrix (ω i.1)) = [] :=
      List.eq_nil_of_length_eq_zero (by simp)
    rw [h0, List.prod_nil, pow_zero]
  | succ k ih =>
    have hg : Function.Periodic (fun t ↦ transitionMatrix (ω t)) n := hper.comp transitionMatrix
    rw [list_ofFn_succ_mul_periodic hg k, List.prod_append, ih, pow_succ]

private lemma perronRoot_prod_periodic_eq_pow_of_card_bounds {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (n : ℕ) {ω : ℕ → Fin m → Fin b} (hper : Function.Periodic ω n)
    {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hbnd : ∀ k : ℕ,
      C⁻¹ * r ^ k ≤ ((survivorWords ω k).card : ℝ) ∧ ((survivorWords ω k).card : ℝ) ≤ C * r ^ k) :
    Matrix.perronRoot ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod) = r ^ n := by
  have : Nonempty (Fin (m - 1) → Fin b) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  set P : Matrix (Fin (m - 1) → Fin b) (Fin (m - 1) → Fin b) ℝ :=
    (List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod
  have hlimP : Tendsto (fun k : ℕ ↦ (P ^ k).entryL1Norm ^ (k : ℝ)⁻¹)
      atTop (𝓝 (Matrix.perronRoot P)) := by
    rw [← Matrix.jointSpectralRadius_singleton P]
    exact (Matrix.tendsto_jointSpectralRadius_entryL1Norm ({P} : Set _)).congr fun k ↦ by
      rw [Matrix.jointProductEntryL1Sup_singleton]
  let c₁ : ℝ := C⁻¹ * r ^ (m - 1); let c₂ : ℝ := C * r ^ (m - 1)
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hlow : Tendsto (fun k : ℕ ↦ c₁ ^ (k : ℝ)⁻¹ * r ^ n) atTop (𝓝 (r ^ n)) := by
    simpa using (tendsto_const_rpow_inv_nat hc₁).mul tendsto_const_nhds
  have hupp : Tendsto (fun k : ℕ ↦ c₂ ^ (k : ℝ)⁻¹ * r ^ n) atTop (𝓝 (r ^ n)) := by
    simpa using (tendsto_const_rpow_inv_nat hc₂).mul tendsto_const_nhds
  have hpow_r : ∀ k : ℕ, 1 ≤ k → ((r ^ n) ^ k) ^ (k : ℝ)⁻¹ = r ^ n := fun k hk ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (pow_nonneg hr.le n),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hent : ∀ k : ℕ, c₁ * (r ^ n) ^ k ≤ (P ^ k).entryL1Norm ∧
      (P ^ k).entryL1Norm ≤ c₂ * (r ^ n) ^ k := fun k ↦ by
    rw [← prod_transitionMatrix_mul_period hper k,
      ← card_survivorWords_add_eq_entryL1Norm_prod (by omega) ω (k * n)]
    have hpow : r ^ (k * n + (m - 1)) = r ^ (m - 1) * (r ^ n) ^ k := by
      rw [pow_add, Nat.mul_comm k n, pow_mul, mul_comm]
    exact ⟨by simpa [c₁, hpow, mul_assoc] using (hbnd (k * n + (m - 1))).1,
      by simpa [c₂, hpow, mul_assoc] using (hbnd (k * n + (m - 1))).2⟩
  refine tendsto_nhds_unique hlimP (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_) <;>
    filter_upwards [eventually_ge_atTop 1] with k hk
  · have hrp := Real.rpow_le_rpow (by positivity) (hent k).1 (by positivity : 0 ≤ (k : ℝ)⁻¹)
    rwa [Real.mul_rpow hc₁.le (by positivity), hpow_r k hk] at hrp
  · have hrp := Real.rpow_le_rpow (Matrix.entryL1Norm_nonneg _) (hent k).2
      (by positivity : 0 ≤ (k : ℝ)⁻¹)
    rwa [Real.mul_rpow hc₂.le (by positivity), hpow_r k hk] at hrp

/-- Upper bound `Matrix.jointSpectralRadius (adjacencyMatrixSet b m) ≤ poRoot b m` (`3 ≤ b`,
`2 ≤ m`). -/
theorem jointSpectralRadius_adjacencyMatrixSet_le {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    Matrix.jointSpectralRadius (adjacencyMatrixSet b m) ≤ poRoot b m := by
  classical
  have : Nonempty (Fin (m - 1) → Fin b) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  obtain ⟨C, hC1, hbnd⟩ := exists_entryL1Norm_prod_transitionMatrix_bounds hb hm
  have hC_pos : 0 < C := zero_lt_one.trans hC1; have hr_pos : 0 < poRoot b m := poRoot_pos hb hm
  let F := Finset.univ.image (transitionMatrix (b := b) (m := m))
  have hF_coe : (F : Set (Matrix (Fin (m - 1) → Fin b) (Fin (m - 1) → Fin b) ℝ)) =
      adjacencyMatrixSet b m := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, adjacencyMatrixSet_def]
  have hF_ne : F.Nonempty :=
    ⟨transitionMatrix (fun _ ↦ ⟨0, by omega⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hsup_le : ∀ k : ℕ,
      Matrix.jointProductEntryL1Sup (adjacencyMatrixSet b m) k ≤ C * (poRoot b m) ^ k := fun k ↦ by
    rw [← hF_coe, Matrix.jointProductEntryL1Sup_finset_eq_sup' hF_ne k]
    refine Finset.sup'_le _ _ fun f hf ↦ ?_
    choose w hw using fun i : Fin k ↦
      Finset.mem_image.mp (Fintype.mem_piFinset.mp hf i) |>.imp fun _ h ↦ h.2
    let ω : ℕ → Fin m → Fin b := fun t ↦ if ht : t < k then w ⟨t, ht⟩ else fun _ ↦ ⟨0, by omega⟩
    rw [show f = fun i : Fin k ↦ transitionMatrix (ω i.1) from
      funext fun i ↦ by simp [ω, i.isLt, hw i]]
    exact (hbnd ω k).2
  have hupp : Tendsto (fun k : ℕ ↦ C ^ (k : ℝ)⁻¹ * poRoot b m) atTop (𝓝 (poRoot b m)) := by
    simpa using (tendsto_const_rpow_inv_nat hC_pos).mul tendsto_const_nhds
  refine le_of_tendsto_of_tendsto
    (Matrix.tendsto_jointSpectralRadius_entryL1Norm (adjacencyMatrixSet b m)) hupp ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hrp := Real.rpow_le_rpow (Matrix.jointProductEntryL1Sup_nonneg (adjacencyMatrixSet b m) k)
    (hsup_le k) (by positivity : 0 ≤ (k : ℝ)⁻¹)
  rwa [Real.mul_rpow hC_pos.le (pow_nonneg hr_pos.le k), ← Real.rpow_natCast,
    ← Real.rpow_mul hr_pos.le, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
    Real.rpow_one] at hrp
/-- For `3 ≤ b`, `2 ≤ m`, and any `n`-periodic progressively overlapping sequence `ω`, the Perron
root of the `n`-step transition-matrix product equals `(poRoot b m) ^ n`. -/
theorem perronRoot_prod_periodic_po_eq_pow {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    (n : ℕ) {ω : ℕ → Fin m → Fin b}
    (hper : Function.Periodic ω n) (hpo : IsProgressivelyOverlapping ω) :
    Matrix.perronRoot ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod) =
      (poRoot b m) ^ n := by
  obtain ⟨C₂, hC₂, hpo_bnd, _⟩ := exists_card_survivorWords_bounds_po_td hb hm
  exact perronRoot_prod_periodic_eq_pow_of_card_bounds hb hm n hper
    (poRoot_pos hb hm) (zero_lt_one.trans hC₂) (hpo_bnd ω hpo)
/-- For `3 ≤ b`, `2 ≤ m`, `1 ≤ n`, and any `n`-periodic progressively overlapping sequence `ω`, the
`n`-th root of the Perron root of the `n`-step transition-matrix product equals `poRoot b m`. -/
theorem perronRoot_prod_periodic_po {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {n : ℕ} (hn : 1 ≤ n) {ω : ℕ → Fin m → Fin b}
    (hper : Function.Periodic ω n) (hpo : IsProgressivelyOverlapping ω) :
    Matrix.perronRoot ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod) ^
        (1 / (n : ℝ)) = poRoot b m := by
  rw [perronRoot_prod_periodic_po_eq_pow hb hm n hper hpo, ← Real.rpow_natCast,
    ← Real.rpow_mul (poRoot_pos hb hm).le, one_div,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
/-- For `3 ≤ b`, `2 ≤ m`, `1 ≤ n`, and any `n`-periodic totally distinct sequence `ω`, the `n`-th
root of the Perron root of the `n`-step transition-matrix product equals `tdRoot b m`. -/
theorem perronRoot_prod_periodic_td {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m)
    {n : ℕ} (hn : 1 ≤ n) {ω : ℕ → Fin m → Fin b}
    (hper : Function.Periodic ω n) (htd : IsTotallyDistinct ω) :
    Matrix.perronRoot ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod) ^
        (1 / (n : ℝ)) = tdRoot b m := by
  obtain ⟨C₂, hC₂, _, htd_bnd⟩ := exists_card_survivorWords_bounds_po_td hb hm
  have hpow := perronRoot_prod_periodic_eq_pow_of_card_bounds hb hm n hper
    (tdRoot_pos hb hm) (zero_lt_one.trans hC₂) (htd_bnd ω htd)
  rw [hpow, ← Real.rpow_natCast, ← Real.rpow_mul (tdRoot_pos hb hm).le, one_div,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

private lemma finiteness_aux {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    Matrix.jointSpectralRadius (adjacencyMatrixSet b m) = poRoot b m ∧
      Matrix.HasJointSpectralFiniteness (adjacencyMatrixSet b m) := by
  let ω₀ : ℕ → Fin m → Fin b := fun _ _ ↦ ⟨0, by omega⟩
  have hpo₀ : IsProgressivelyOverlapping ω₀ :=
    (isProgressivelyOverlapping_iff ω₀).mpr fun _ _ _ _ ↦ rfl
  have hperron : Matrix.perronRoot (transitionMatrix (ω₀ 0)) = poRoot b m := by
    simpa [ω₀] using perronRoot_prod_periodic_po_eq_pow hb hm 1 (fun _ ↦ rfl) hpo₀
  have h := Matrix.hasJointSpectralFiniteness_of_mem_le_perronRoot
    (isBounded_adjacencyMatrixSet b m) ⟨ω₀ 0, rfl⟩
    (hperron.symm ▸ jointSpectralRadius_adjacencyMatrixSet_le hb hm)
  exact ⟨h.1.trans hperron, h.2⟩
/-- For `3 ≤ b` and `2 ≤ m`, `Matrix.jointSpectralRadius (adjacencyMatrixSet b m) = poRoot b m`. -/
theorem jointSpectralRadius_adjacencyMatrixSet {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    Matrix.jointSpectralRadius (adjacencyMatrixSet b m) = poRoot b m := (finiteness_aux hb hm).1
/-- For `3 ≤ b` and `2 ≤ m`, `adjacencyMatrixSet b m` satisfies the Lagarias–Wang finiteness
property. -/
theorem hasJointSpectralFiniteness_adjacencyMatrixSet {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    Matrix.HasJointSpectralFiniteness (adjacencyMatrixSet b m) := (finiteness_aux hb hm).2
/-- For `3 ≤ b` and `2 ≤ m`, `adjacencyMatrixSet b m` has the Lagarias–Wang finiteness property,
and every positive-period periodic progressively overlapping sequence realizes both
`Matrix.jointSpectralRadius (adjacencyMatrixSet b m)` and `poRoot b m`. -/
theorem finiteness_and_periodic_po_jointSpectralRadius {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    Matrix.HasJointSpectralFiniteness (adjacencyMatrixSet b m) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ ω : ℕ → Fin m → Fin b,
        Function.Periodic ω n → IsProgressivelyOverlapping ω →
          Matrix.jointSpectralRadius (adjacencyMatrixSet b m) =
              Matrix.perronRoot
                ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod) ^ (1 / (n : ℝ)) ∧
            Matrix.perronRoot
                ((List.ofFn fun i : Fin n ↦ transitionMatrix (ω i.1)).prod) ^ (1 / (n : ℝ)) =
              poRoot b m := by
  refine ⟨hasJointSpectralFiniteness_adjacencyMatrixSet hb hm, fun n hn ω hper hpo ↦ ?_⟩
  have h1 := perronRoot_prod_periodic_po hb hm hn hper hpo
  exact ⟨(jointSpectralRadius_adjacencyMatrixSet hb hm).trans h1.symm, h1⟩
end JointSpectralFiniteness

/-! ### 3. Periodic progressively overlapping witnesses and infinitely many realizing blocks -/

section RealizingBlocks
/-- For any `d : ℕ → Fin b`, `fun k ↦ subword d k m` is progressively overlapping. -/
theorem isProgressivelyOverlapping_subword {b m : ℕ} (d : ℕ → Fin b) :
    IsProgressivelyOverlapping (fun k ↦ subword d k m) := by
  rw [isProgressivelyOverlapping_iff]; intro k hk i hi
  simp only [subword_apply]; exact congrArg d (by omega)
/-- If `d : ℕ → α` is `n`-periodic, then `fun k ↦ subword d k m` is also `n`-periodic. -/
theorem periodic_subword {α : Type*} {m n : ℕ} {d : ℕ → α} (hd : Function.Periodic d n) :
    Function.Periodic (fun k ↦ subword d k m) n := fun k ↦ by
  ext j; simp only [subword_apply]
  rw [show k + n + j.1 = (k + j.1) + n by omega, hd (k + j.1)]
/-- For `1 ≤ b` and every `n : ℕ`, there exists an `n`-periodic progressively overlapping sequence
`ω : ℕ → Fin m → Fin b`. -/
theorem exists_periodic_isProgressivelyOverlapping {b m : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    ∃ ω : ℕ → Fin m → Fin b, Function.Periodic ω n ∧ IsProgressivelyOverlapping ω :=
  ⟨fun k ↦ subword (fun _ ↦ ⟨0, hb⟩) k m, periodic_subword (fun _ ↦ rfl),
    isProgressivelyOverlapping_subword _⟩
/-- For `2 ≤ b`, `1 ≤ m`, and every `n ≥ 2`, there exists an `n`-periodic progressively overlapping
sequence `ω : ℕ → Fin m → Fin b` with `ω 0 ≠ ω 1` and minimal positive period `n`. -/
theorem exists_nonconst_periodic_isProgressivelyOverlapping {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ ω : ℕ → Fin m → Fin b,
      Function.Periodic ω n ∧ IsProgressivelyOverlapping ω ∧ ω 0 ≠ ω 1 ∧
        ∀ p : ℕ, 1 ≤ p → p < n → ¬ Function.Periodic ω p := by
  let d : ℕ → Fin b := fun t ↦ if t % n = 0 then ⟨1, hb⟩ else ⟨0, by omega⟩
  have hd : Function.Periodic d n := fun t ↦ by simp [d, Nat.add_mod_right]
  let ω : ℕ → Fin m → Fin b := fun k ↦ subword d k m
  have hne : ∀ p : ℕ, 1 ≤ p → p < n → ω p ≠ ω 0 := fun p hp1 hpn heq ↦ by
    have hv := congrArg Fin.val (congr_fun heq ⟨0, hm⟩)
    simp only [ω, subword_apply, Nat.add_zero, d, Nat.zero_mod, ↓reduceIte,
      Nat.mod_eq_of_lt hpn, show p ≠ 0 by omega] at hv; omega
  exact ⟨ω, periodic_subword hd, isProgressivelyOverlapping_subword d,
    (hne 1 le_rfl (by omega)).symm, fun p hp1 hpn hper_p ↦ hne p hp1 hpn hper_p.eq⟩
/-- For `3 ≤ b` and `2 ≤ m`, there exists `A ∈ adjacencyMatrixSet b m` with
`Matrix.perronRoot A = tdRoot b m < Matrix.jointSpectralRadius (adjacencyMatrixSet b m)`. -/
theorem exists_mem_adjacencyMatrixSet_perronRoot_lt_jointSpectralRadius {b m : ℕ}
    (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ∃ A ∈ adjacencyMatrixSet b m,
      Matrix.perronRoot A = tdRoot b m ∧
        Matrix.perronRoot A < Matrix.jointSpectralRadius (adjacencyMatrixSet b m) := by
  let d : Fin m → Fin b := fun p ↦ if p.1 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let ω : ℕ → Fin m → Fin b := fun _ ↦ d
  have htd : IsTotallyDistinct ω :=
    (isTotallyDistinct_iff ω).mpr fun k _ ↦ (isTotallyDistinctAt_iff ω k).mpr fun j hj1 _ ↦
      ⟨0, by omega, fun heq ↦ by
        have hv := congrArg Fin.val heq; simp [ω, d, show j ≠ 0 by omega] at hv⟩
  have hperron : Matrix.perronRoot (transitionMatrix d) = tdRoot b m := by
    simpa [ω] using perronRoot_prod_periodic_td hb hm le_rfl (fun _ ↦ rfl) htd
  refine ⟨transitionMatrix d, transitionMatrix_mem_adjacencyMatrixSet d, hperron, ?_⟩
  rw [hperron, jointSpectralRadius_adjacencyMatrixSet hb hm]; exact tdRoot_lt_poRoot hb hm
/-- For `3 ≤ b` and `2 ≤ m`, the set of non-constant positive-length finite blocks `⟨n, w⟩` in
`D_b^m` realizing `Matrix.jointSpectralRadius (adjacencyMatrixSet b m)` is infinite. -/
theorem infinite_nonconst_realizing_blocks_adjacencyMatrixSet {b m : ℕ}
    (hb : 3 ≤ b) (hm : 2 ≤ m) :
    {bw : Σ n : {n : ℕ // 1 ≤ n}, (Fin n.1 → Fin m → Fin b) |
      (∃ i j : Fin bw.1.1, bw.2 i ≠ bw.2 j) ∧
        Matrix.perronRoot ((List.ofFn fun i : Fin bw.1.1 ↦ transitionMatrix (bw.2 i)).prod) ^
            (1 / (bw.1.1 : ℝ)) =
          Matrix.jointSpectralRadius (adjacencyMatrixSet b m)}.Infinite := by
  have hex : ∀ k : ℕ, ∃ ω : ℕ → Fin m → Fin b,
      Function.Periodic ω (k + 2) ∧ IsProgressivelyOverlapping ω ∧ ω 0 ≠ ω 1 := fun k ↦ by
    obtain ⟨ω, hper, hpo, hne, _⟩ := exists_nonconst_periodic_isProgressivelyOverlapping
      (b := b) (m := m) (by omega) (by omega) (n := k + 2) (by omega)
    exact ⟨ω, hper, hpo, hne⟩
  choose ω hper hpo hne using hex
  let φ : ℕ → Σ n : {n : ℕ // 1 ≤ n}, (Fin n.1 → Fin m → Fin b) :=
    fun k ↦ ⟨⟨k + 2, by omega⟩, fun i ↦ ω k i.1⟩
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦ by
    have hv := congrArg (fun x ↦ x.1.1) h; dsimp [φ] at hv; omega
  refine Set.infinite_of_injective_forall_mem hφ_inj fun k ↦ ?_
  simp only [Set.mem_ofPred_eq, φ]; refine ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, hne k⟩, ?_⟩
  rw [perronRoot_prod_periodic_po hb hm (by omega) (hper k) (hpo k),
    jointSpectralRadius_adjacencyMatrixSet hb hm]
/-- For `3 ≤ b` and `2 ≤ m`, the set of positive-length finite blocks `⟨n, w⟩` in `D_b^m` realizing
`Matrix.jointSpectralRadius (adjacencyMatrixSet b m)` is infinite. -/
theorem infinite_realizing_blocks_adjacencyMatrixSet {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    {bw : Σ n : {n : ℕ // 1 ≤ n}, (Fin n.1 → Fin m → Fin b) |
      Matrix.perronRoot ((List.ofFn fun i : Fin bw.1.1 ↦ transitionMatrix (bw.2 i)).prod) ^
          (1 / (bw.1.1 : ℝ)) =
        Matrix.jointSpectralRadius (adjacencyMatrixSet b m)}.Infinite := by
  refine Set.Infinite.mono ?_ (infinite_nonconst_realizing_blocks_adjacencyMatrixSet hb hm)
  exact fun _ h ↦ h.2
end RealizingBlocks

end MovingHole
