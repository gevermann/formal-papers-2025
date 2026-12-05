module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglai Wang, Bryn Davies, Marc
   Martí-Sabaté, "Edge modes in modulated metamaterials based on the three-gap theorem",
   arXiv:2501.05402 (v1), https://arxiv.org/abs/2501.05402. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05402.SpringChain

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-System Eigenmodes, Universal Eigenvalues, and Edge Localisation

Simplicity of Dirichlet eigenvalues, normalized eigenmodes, universal eigenvalues, the
localisation factor `α(ω)`, and the edge-localisation criterion for periodic spring chains
(`arXiv:2501.05402v1`, Section 3.1).

## Indexing convention

The paper uses 1-based vector indexing `v₁, ..., v_m`, whereas Lean uses 0-based `Fin m`:
- Left-boundary displacement `v₁` corresponds to `v ⟨0, _⟩`.
- Right-boundary displacement `v_m` corresponds to `v ⟨m - 1, _⟩` (so `v^n_{nN-1}` in the
  `(n * N - 1)`-dimensional multi-cell system `K_n` corresponds to `v ⟨n * N - 2, _⟩`).
- In the block ansatz for `K_n`, index `i = q * N + r` with `r < N - 1` lies in unit cell `q`
  and carries `α^q * v₀ r`, while inter-cell junction positions `i = (q + 1) * N - 1` carry `0`.

## Main declarations

- `springMatrix_eigenvector_boundary_ne_zero`, `springMatrix_eigenspace_dim_one`,
  `injective_eigenvalues_springMatrix`, `charpoly_roots_nodup_springMatrix`,
  `charpoly_roots_card_springMatrix`, `prop_simple_eval`: simplicity of all eigenvalues of
  `springMatrix hN d m` and `multiCellMatrix hN d n`.
- `IsNormalizedMode`, `exists_isNormalizedMode`, `exists_isNormalizedMode_springMatrix`,
  `isNormalizedMode_unique_up_to_sign`: sup-norm `1` modes and uniqueness up to sign.
- `IsUniversalEigenvalue`, `IsLeftEdgeLocalised`, `IsRightEdgeLocalised`, `IsLocalisedMode`:
  universal eigenvalues and edge-localisation predicates.
- `localisationFactor`, `blockAnsatz`, `charpoly_unitCell_dvd_multiCell`, `prop_fixed_K_modes`,
  `normalizedMode_multiCell_boundary_abs`, `thm_alpha1`, `remark_left_edge_of_abs_lt_one`,
  `remark_right_edge_of_abs_gt_one`, `delocalised_boundary_bounds_of_abs_eq_one`: explicit
  block-diagonal eigenvector construction, characteristic polynomial divisibility, exact boundary
  scaling, and the `|α(ω)| ≠ 1` localisation characterization.

## Source correspondence

- `main.tex`, Section 3.1 (`\label{gen:finite}`,
  `\label{simple eval}`, `\label{fixed_eval_def}`, `\label{fixed K-modes}`, `\label{thm:alpha1}`,
  and the edge-localisation remark).
-/

public section

namespace Papers.arxiv_2501_05402

open scoped BigOperators Matrix Filter Topology

section SimpleEigenvalues

private lemma springMatrix_eigenvector_eq_zero_of_first_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} {v : Fin m → ℝ}
    (hv : springMatrix hN d m *ᵥ v = μ • v) (hv0 : v ⟨0, hm⟩ = 0) :
    v = 0 := by
  have hrec : ∀ k : ℕ, (hk : k < m) → v ⟨k, hk⟩ = 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => exact hv0
      | succ k =>
        have hk_lt : k < m := Nat.lt_of_succ_lt hk
        have ihk : v ⟨k, hk_lt⟩ = 0 := ih k (Nat.lt_succ_self k) hk_lt
        have hrow := congrFun hv ⟨k, hk_lt⟩
        rw [springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, ihk, mul_zero, mul_zero,
          add_zero, dite_eq_left hk] at hrow
        have hprev :
            (if hk0 : 0 < k then -(1 / periodicDist hN d k) * v ⟨k - 1, by omega⟩ else 0) =
              0 := by
          by_cases hk0 : 0 < k
          · have hlt : k - 1 < k + 1 := by omega
            rw [dite_eq_left hk0, ih (k - 1) hlt (by omega), mul_zero]
          · exact dite_eq_right hk0
        rw [hprev, zero_add] at hrow
        have hcoeff : -(1 / periodicDist hN d (k + 1)) ≠ 0 :=
          neg_ne_zero.mpr (one_div_pos.mpr (periodicDist_pos hN hd (k + 1))).ne'
        exact (mul_eq_zero.mp hrow).resolve_left hcoeff
  ext i
  exact hrec i.1 i.isLt

private lemma springMatrix_eigenvector_eq_zero_of_last_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} {v : Fin m → ℝ}
    (hv : springMatrix hN d m *ᵥ v = μ • v) (hv_last : v ⟨m - 1, by omega⟩ = 0) :
    v = 0 := by
  have hrec : ∀ t : ℕ, (ht : t < m) → v ⟨m - 1 - t, by omega⟩ = 0 := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero => simpa using hv_last
      | succ t =>
        have ht_lt : t < m := Nat.lt_of_succ_lt ht
        have iht : v ⟨m - 1 - t, by omega⟩ = 0 := ih t (Nat.lt_succ_self t) ht_lt
        let k : ℕ := m - 1 - t
        have hk_pos : 0 < k := by dsimp [k]; omega
        have hk_lt : k < m := by dsimp [k]; omega
        have hrow := congrFun hv ⟨k, hk_lt⟩
        rw [springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
        have hk_idx : (⟨k, hk_lt⟩ : Fin m) = ⟨m - 1 - t, by omega⟩ := rfl
        rw [hk_idx, iht, mul_zero, mul_zero, add_zero, dite_eq_left hk_pos] at hrow
        have hnext :
            (if hk1 : k + 1 < m then
              -(1 / periodicDist hN d (k + 1)) * v ⟨k + 1, hk1⟩ else 0) = 0 := by
          by_cases hk1 : k + 1 < m
          · have ht1 : 0 < t := by dsimp [k] at hk1; omega
            have hlt : t - 1 < t + 1 := by omega
            have hk1_idx : (⟨k + 1, hk1⟩ : Fin m) = ⟨m - 1 - (t - 1), by omega⟩ :=
              Fin.ext (by dsimp [k]; omega)
            rw [dite_eq_left hk1, hk1_idx, ih (t - 1) hlt (by omega), mul_zero]
          · exact dite_eq_right hk1
        rw [hnext, add_zero] at hrow
        have hcoeff : -(1 / periodicDist hN d k) ≠ 0 :=
          neg_ne_zero.mpr (one_div_pos.mpr (periodicDist_pos hN hd k)).ne'
        have hval := (mul_eq_zero.mp hrow).resolve_left hcoeff
        have hidx : (⟨k - 1, by omega⟩ : Fin m) = ⟨m - 1 - (t + 1), by omega⟩ :=
          Fin.ext (by dsimp [k]; omega)
        rwa [hidx] at hval
  ext i
  have hi := hrec (m - 1 - i.1) (by omega)
  have hidx : (⟨m - 1 - (m - 1 - i.1), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
  rwa [hidx] at hi

/-- Any nonzero eigenvector of `springMatrix hN d m` (`1 ≤ m`) is nonzero at both boundary
indices `0` and `m - 1`. -/
theorem springMatrix_eigenvector_boundary_ne_zero {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} {v : Fin m → ℝ}
    (hv_ne : v ≠ 0) (hv : springMatrix hN d m *ᵥ v = μ • v) :
    v ⟨0, hm⟩ ≠ 0 ∧ v ⟨m - 1, by omega⟩ ≠ 0 :=
  ⟨fun h0 ↦ hv_ne (springMatrix_eigenvector_eq_zero_of_first_eq_zero hN hd hm hv h0),
    fun hlast ↦ hv_ne (springMatrix_eigenvector_eq_zero_of_last_eq_zero hN hd hm hv hlast)⟩

/-- Every eigenspace of `springMatrix hN d m` (`1 ≤ m`) is one-dimensional: any `μ`-eigenvector
`w` is a scalar multiple `(w 0 / v 0) • v` of any nonzero `μ`-eigenvector `v`. -/
theorem springMatrix_eigenspace_dim_one {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} {v w : Fin m → ℝ}
    (hv_ne : v ≠ 0) (hv : springMatrix hN d m *ᵥ v = μ • v)
    (hw : springMatrix hN d m *ᵥ w = μ • w) :
    w = (w ⟨0, hm⟩ / v ⟨0, hm⟩) • v := by
  have hv0 : v ⟨0, hm⟩ ≠ 0 := (springMatrix_eigenvector_boundary_ne_zero hN hd hm hv_ne hv).1
  let c : ℝ := w ⟨0, hm⟩ / v ⟨0, hm⟩
  let u : Fin m → ℝ := w - c • v
  have hu_eig : springMatrix hN d m *ᵥ u = μ • u := by
    dsimp [u]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hw, hv, smul_comm, smul_sub]
  have hu0 : u ⟨0, hm⟩ = 0 := by
    dsimp [u, c]
    rw [div_mul_cancel₀ _ hv0, sub_self]
  exact sub_eq_zero.mp (springMatrix_eigenvector_eq_zero_of_first_eq_zero hN hd hm hu_eig hu0)

/-- The ordered eigenvalue map of `springMatrix hN d m` is injective
(all eigenvalues are simple). -/
theorem injective_eigenvalues_springMatrix {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (m : ℕ) :
    Function.Injective (springMatrix_isHermitian hN d m).eigenvalues := by
  intro i j hij
  by_contra hne
  have hm : 1 ≤ m := by have := i.isLt; omega
  let hH := springMatrix_isHermitian hN d m
  let vi : Fin m → ℝ := ⇑(hH.eigenvectorBasis i)
  let vj : Fin m → ℝ := ⇑(hH.eigenvectorBasis j)
  have hvi_ne : vi ≠ 0 := by
    intro h0
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i
    have hzero : hH.eigenvectorBasis i = 0 := PiLp.ext fun k ↦ congrFun h0 k
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hmul_j : springMatrix hN d m *ᵥ vj = hH.eigenvalues i • vj := by
    rw [hij]; exact hH.mulVec_eigenvectorBasis j
  have hcol := springMatrix_eigenspace_dim_one hN hd hm hvi_ne
    (hH.mulVec_eigenvectorBasis i) hmul_j
  let c : ℝ := vj ⟨0, hm⟩ / vi ⟨0, hm⟩
  have hvec : hH.eigenvectorBasis j = c • hH.eigenvectorBasis i :=
    PiLp.ext fun k ↦ by simpa [vi, vj, c] using congrFun hcol k
  have horth : inner ℝ (hH.eigenvectorBasis i) (hH.eigenvectorBasis j) = 0 :=
    hH.eigenvectorBasis.orthonormal.2 hne
  rw [hvec, inner_smul_right, real_inner_self_eq_norm_sq,
    hH.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one] at horth
  have hnorm_j := hH.eigenvectorBasis.orthonormal.1 j
  rw [hvec, horth, zero_smul, norm_zero] at hnorm_j
  exact zero_ne_one hnorm_j

/-- The characteristic polynomial of `springMatrix hN d m` has no repeated roots. -/
theorem charpoly_roots_nodup_springMatrix {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (m : ℕ) :
    (springMatrix hN d m).charpoly.roots.Nodup := by
  rw [(springMatrix_isHermitian hN d m).roots_charpoly_eq_eigenvalues]
  exact Multiset.Nodup.map
    (fun _ _ h ↦ injective_eigenvalues_springMatrix hN hd m (by simpa using h))
    Finset.univ.nodup

/-- The characteristic polynomial of `springMatrix hN d m` has `m` real roots counted with
multiplicity. -/
theorem charpoly_roots_card_springMatrix {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (m : ℕ) :
    (springMatrix hN d m).charpoly.roots.card = m := by
  rw [(springMatrix_isHermitian hN d m).roots_charpoly_eq_eigenvalues, Multiset.card_map]
  simp

/-- Simplicity of eigenvalues for the multi-cell matrix `K_n = multiCellMatrix hN d n`: it has
`n * N - 1` distinct real eigenvalues, and its characteristic polynomial has `n * N - 1` simple
roots. -/
theorem prop_simple_eval {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) (n : ℕ) :
    (Finset.univ.image (springMatrix_isHermitian hN d (n * N - 1)).eigenvalues).card =
        n * N - 1 ∧
      (multiCellMatrix hN d n).charpoly.roots.Nodup ∧
      (multiCellMatrix hN d n).charpoly.roots.card = n * N - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (injective_eigenvalues_springMatrix hN hd (n * N - 1)),
      Finset.card_fin]
  · rw [multiCellMatrix_def]; exact charpoly_roots_nodup_springMatrix hN hd (n * N - 1)
  · rw [multiCellMatrix_def]; exact charpoly_roots_card_springMatrix hN d (n * N - 1)

end SimpleEigenvalues

section NormalizedModes

/-- A normalized `ωSq`-mode of an `m × m` real matrix `A`: an eigenvector `v` satisfying
`A *ᵥ v = ωSq • v` with `sup_j |v j| = 1`. -/
def IsNormalizedMode {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (ωSq : ℝ) (v : Fin m → ℝ) : Prop :=
  A *ᵥ v = ωSq • v ∧ (∀ j : Fin m, |v j| ≤ 1) ∧ ∃ j : Fin m, |v j| = 1

/-- Definitional characterization of `IsNormalizedMode`. -/
@[simp]
theorem isNormalizedMode_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (ωSq : ℝ)
    (v : Fin m → ℝ) :
    IsNormalizedMode A ωSq v ↔
      A *ᵥ v = ωSq • v ∧ (∀ j : Fin m, |v j| ≤ 1) ∧ ∃ j : Fin m, |v j| = 1 := by
  rw [IsNormalizedMode]

/-- Equivalent formulation of `IsNormalizedMode` using `Finset.sup'` for `1 ≤ m`. -/
theorem isNormalizedMode_iff_sup' {m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin m) (Fin m) ℝ)
    (ωSq : ℝ) (v : Fin m → ℝ) :
    IsNormalizedMode A ωSq v ↔
      A *ᵥ v = ωSq • v ∧
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ |v j|) = 1 := by
  rw [isNormalizedMode_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hle, j₀, hj₀⟩
    exact le_antisymm (Finset.sup'_le _ _ fun j _ ↦ hle j)
      (hj₀ ▸ Finset.le_sup' (fun j ↦ |v j|) (Finset.mem_univ j₀))
  · intro hsup
    refine ⟨fun j ↦ hsup ▸ Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ j), ?_⟩
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ |v j|)
    exact ⟨j₀, hj₀.symm.trans hsup⟩

/-- Eigenvector equation of a normalized mode. -/
theorem IsNormalizedMode.mulVec {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {ωSq : ℝ}
    {v : Fin m → ℝ} (hv : IsNormalizedMode A ωSq v) : A *ᵥ v = ωSq • v :=
  hv.1

/-- Entrywise sup-norm bound of a normalized mode. -/
theorem IsNormalizedMode.abs_le_one {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {ωSq : ℝ}
    {v : Fin m → ℝ} (hv : IsNormalizedMode A ωSq v) (j : Fin m) : |v j| ≤ 1 :=
  hv.2.1 j

/-- Any normalized mode is a nonzero vector. -/
theorem IsNormalizedMode.ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {ωSq : ℝ}
    {v : Fin m → ℝ} (hv : IsNormalizedMode A ωSq v) : v ≠ 0 := by
  intro h0
  obtain ⟨j, hj⟩ := hv.2.2
  rw [h0, Pi.zero_apply, abs_zero] at hj
  exact zero_ne_one hj

/-- Negation preserves normalized modes. -/
theorem IsNormalizedMode.neg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {ωSq : ℝ}
    {v : Fin m → ℝ} (hv : IsNormalizedMode A ωSq v) : IsNormalizedMode A ωSq (-v) := by
  refine ⟨?_, fun j ↦ ?_, ?_⟩
  · rw [Matrix.mulVec_neg, hv.1, smul_neg]
  · simpa using hv.2.1 j
  · obtain ⟨j, hj⟩ := hv.2.2
    exact ⟨j, by simpa using hj⟩

/-- Every eigenvalue `ωSq ∈ spectrum ℝ A` admits a normalized mode. -/
theorem exists_isNormalizedMode {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {ωSq : ℝ}
    (hω : ωSq ∈ spectrum ℝ A) :
    ∃ v : Fin m → ℝ, IsNormalizedMode A ωSq v := by
  obtain ⟨u, hu_ne, hu⟩ := (mem_spectrum_real_iff_exists_mulVec A ωSq).mp hω
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu_ne
  let hs : (Finset.univ : Finset (Fin m)).Nonempty := ⟨j₀, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hs (fun j ↦ |u j|)
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (abs_pos.mpr hj₀) (Finset.le_sup' (fun j ↦ |u j|) (Finset.mem_univ j₀))
  refine ⟨M⁻¹ • u, ?_, fun j ↦ ?_, ?_⟩
  · rw [Matrix.mulVec_smul, hu, smul_comm]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
    have hle : |u j| ≤ M := Finset.le_sup' (fun k ↦ |u k|) (Finset.mem_univ j)
    calc
      M⁻¹ * |u j| ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM_pos.le)
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  · obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ |u j|)
    refine ⟨j₁, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos), ← hj₁]
    exact inv_mul_cancel₀ hM_pos.ne'

/-- Every eigenvalue of `springMatrix hN d m` admits a normalized mode. -/
theorem exists_isNormalizedMode_springMatrix {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    {m : ℕ} {ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (springMatrix hN d m)) :
    ∃ v : Fin m → ℝ, IsNormalizedMode (springMatrix hN d m) ωSq v :=
  exists_isNormalizedMode hω

/-- A normalized `ωSq`-mode of `springMatrix hN d m` is unique up to sign. -/
theorem isNormalizedMode_unique_up_to_sign {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {m : ℕ} {ωSq : ℝ} {v w : Fin m → ℝ}
    (hv : IsNormalizedMode (springMatrix hN d m) ωSq v)
    (hw : IsNormalizedMode (springMatrix hN d m) ωSq w) :
    w = v ∨ w = -v := by
  obtain ⟨j₀, hj₀⟩ := hv.2.2
  obtain ⟨j₁, hj₁⟩ := hw.2.2
  have hm : 1 ≤ m := by have := j₀.isLt; omega
  let c : ℝ := w ⟨0, hm⟩ / v ⟨0, hm⟩
  have hcol : w = c • v := springMatrix_eigenspace_dim_one hN hd hm hv.ne_zero hv.1 hw.1
  have hc_le : |c| ≤ 1 := by
    have h0 := hw.abs_le_one j₀
    rw [hcol, Pi.smul_apply, smul_eq_mul, abs_mul, hj₀, mul_one] at h0
    exact h0
  have hle_c : 1 ≤ |c| := by
    have h1 : |w j₁| = |c| * |v j₁| := by rw [hcol, Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [hj₁] at h1
    nlinarith [hv.abs_le_one j₁, abs_nonneg c]
  rcases (abs_eq (zero_le_one' ℝ)).mp (le_antisymm hc_le hle_c) with hc1 | hc1
  · left; simpa [c, hc1] using hcol
  · right; simpa [c, hc1] using hcol

/-- An eigenvalue `ωSq` is universal if it belongs to `spectrum ℝ (multiCellMatrix hN d n)` for
every `n ≥ 1`. -/
def IsUniversalEigenvalue {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ωSq ∈ spectrum ℝ (multiCellMatrix hN d n)

/-- Definitional characterization of `IsUniversalEigenvalue`. -/
@[simp]
theorem isUniversalEigenvalue_iff {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) :
    IsUniversalEigenvalue hN d ωSq ↔
      ∀ n : ℕ, 1 ≤ n → ωSq ∈ spectrum ℝ (multiCellMatrix hN d n) := by
  rw [IsUniversalEigenvalue]

/-- A universal eigenvalue `ωSq` is localised at the left edge (`j = 0`) if for every sequence
of normalized `ωSq`-modes `v_n` of `multiCellMatrix hN d n`, the right-boundary entry
`v_n (n * N - 2)` tends to `0` as `n → ∞`. -/
def IsLeftEdgeLocalised {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) : Prop :=
  IsUniversalEigenvalue hN d ωSq ∧
    ∀ v : ∀ n : ℕ, 1 ≤ n → Fin (n * N - 1) → ℝ,
      (∀ n (hn : 1 ≤ n), IsNormalizedMode (multiCellMatrix hN d n) ωSq (v n hn)) →
      Filter.Tendsto
        (fun n ↦ if hn : 1 ≤ n then
          v n hn ⟨n * N - 2, by have := Nat.mul_le_mul hn hN; omega⟩ else 0)
        Filter.atTop (𝓝 0)

/-- Definitional characterization of `IsLeftEdgeLocalised`. -/
theorem isLeftEdgeLocalised_iff {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) :
    IsLeftEdgeLocalised hN d ωSq ↔
      IsUniversalEigenvalue hN d ωSq ∧
        ∀ v : ∀ n : ℕ, 1 ≤ n → Fin (n * N - 1) → ℝ,
          (∀ n (hn : 1 ≤ n), IsNormalizedMode (multiCellMatrix hN d n) ωSq (v n hn)) →
          Filter.Tendsto
            (fun n ↦ if hn : 1 ≤ n then
              v n hn ⟨n * N - 2, by have := Nat.mul_le_mul hn hN; omega⟩ else 0)
            Filter.atTop (𝓝 0) := by
  rw [IsLeftEdgeLocalised]

/-- A universal eigenvalue `ωSq` is localised at the right edge (`j = nN - 1`) if for every
sequence of normalized `ωSq`-modes `v_n` of `multiCellMatrix hN d n`, the left-boundary entry
`v_n 0` tends to `0` as `n → ∞`. -/
def IsRightEdgeLocalised {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) : Prop :=
  IsUniversalEigenvalue hN d ωSq ∧
    ∀ v : ∀ n : ℕ, 1 ≤ n → Fin (n * N - 1) → ℝ,
      (∀ n (hn : 1 ≤ n), IsNormalizedMode (multiCellMatrix hN d n) ωSq (v n hn)) →
      Filter.Tendsto
        (fun n ↦ if hn : 1 ≤ n then
          v n hn ⟨0, by have := Nat.mul_le_mul hn hN; omega⟩ else 0)
        Filter.atTop (𝓝 0)

/-- Definitional characterization of `IsRightEdgeLocalised`. -/
theorem isRightEdgeLocalised_iff {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) :
    IsRightEdgeLocalised hN d ωSq ↔
      IsUniversalEigenvalue hN d ωSq ∧
        ∀ v : ∀ n : ℕ, 1 ≤ n → Fin (n * N - 1) → ℝ,
          (∀ n (hn : 1 ≤ n), IsNormalizedMode (multiCellMatrix hN d n) ωSq (v n hn)) →
          Filter.Tendsto
            (fun n ↦ if hn : 1 ≤ n then
              v n hn ⟨0, by have := Nat.mul_le_mul hn hN; omega⟩ else 0)
            Filter.atTop (𝓝 0) := by
  rw [IsRightEdgeLocalised]

/-- A universal eigenvalue `ωSq` is edge-localised if for every sequence of normalized
`ωSq`-modes `v_n` of `multiCellMatrix hN d n`, either `v_n 0 → 0` or `v_n (n * N - 2) → 0` as
`n → ∞`. -/
def IsLocalisedMode {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) : Prop :=
  IsUniversalEigenvalue hN d ωSq ∧
    ∀ v : ∀ n : ℕ, 1 ≤ n → Fin (n * N - 1) → ℝ,
      (∀ n (hn : 1 ≤ n), IsNormalizedMode (multiCellMatrix hN d n) ωSq (v n hn)) →
      Filter.Tendsto
          (fun n ↦ if hn : 1 ≤ n then
            v n hn ⟨0, by have := Nat.mul_le_mul hn hN; omega⟩ else 0)
          Filter.atTop (𝓝 0) ∨
        Filter.Tendsto
          (fun n ↦ if hn : 1 ≤ n then
            v n hn ⟨n * N - 2, by have := Nat.mul_le_mul hn hN; omega⟩ else 0)
          Filter.atTop (𝓝 0)

/-- Definitional characterization of `IsLocalisedMode`. -/
theorem isLocalisedMode_iff {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) :
    IsLocalisedMode hN d ωSq ↔
      IsUniversalEigenvalue hN d ωSq ∧
        ∀ v : ∀ n : ℕ, 1 ≤ n → Fin (n * N - 1) → ℝ,
          (∀ n (hn : 1 ≤ n), IsNormalizedMode (multiCellMatrix hN d n) ωSq (v n hn)) →
          Filter.Tendsto
              (fun n ↦ if hn : 1 ≤ n then
                v n hn ⟨0, by have := Nat.mul_le_mul hn hN; omega⟩ else 0)
              Filter.atTop (𝓝 0) ∨
            Filter.Tendsto
              (fun n ↦ if hn : 1 ≤ n then
                v n hn ⟨n * N - 2, by have := Nat.mul_le_mul hn hN; omega⟩ else 0)
              Filter.atTop (𝓝 0) := by
  rw [IsLocalisedMode]

private lemma tendsto_abs_eq_of_unique_sign {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ}
    {v w : ∀ n : ℕ, 1 ≤ n → Fin (n * N - 1) → ℝ}
    (hv : ∀ n (hn : 1 ≤ n), IsNormalizedMode (multiCellMatrix hN d n) ωSq (v n hn))
    (hw : ∀ n (hn : 1 ≤ n), IsNormalizedMode (multiCellMatrix hN d n) ωSq (w n hn))
    (idx : ∀ n : ℕ, 1 ≤ n → Fin (n * N - 1))
    (hlim : Filter.Tendsto (fun n ↦ if hn : 1 ≤ n then v n hn (idx n hn) else 0)
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n ↦ if hn : 1 ≤ n then w n hn (idx n hn) else 0)
      Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero] at hlim ⊢
  dsimp only [Function.comp_def] at hlim ⊢
  refine hlim.congr fun n ↦ ?_
  by_cases hn : 1 ≤ n
  · rw [dite_eq_left hn, dite_eq_left hn]
    have hvn := hv n hn
    have hwn := hw n hn
    rw [multiCellMatrix_def] at hvn hwn
    rcases isNormalizedMode_unique_up_to_sign hN hd hvn hwn with h_eq | h_neg
    · rw [h_eq]
    · rw [h_neg, Pi.neg_apply, abs_neg]
  · rw [dite_eq_right hn, dite_eq_right hn]

private lemma exists_normalized_mode_seq {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ)
    (huniv : IsUniversalEigenvalue hN d ωSq) :
    ∃ v : ∀ n : ℕ, 1 ≤ n → Fin (n * N - 1) → ℝ,
      ∀ n (hn : 1 ≤ n), IsNormalizedMode (multiCellMatrix hN d n) ωSq (v n hn) := by
  classical
  have hmem : ∀ n (hn : 1 ≤ n),
      ∃ u : Fin (n * N - 1) → ℝ, IsNormalizedMode (multiCellMatrix hN d n) ωSq u := by
    intro n hn
    have hspec := huniv n hn
    rw [multiCellMatrix_def] at hspec ⊢
    exact exists_isNormalizedMode_springMatrix hN hspec
  exact ⟨fun n hn ↦ (hmem n hn).choose, fun n hn ↦ (hmem n hn).choose_spec⟩

/-- `IsLeftEdgeLocalised` holds iff it holds for at least one sequence of normalized modes. -/
theorem isLeftEdgeLocalised_iff_exists {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (ωSq : ℝ) :
    IsLeftEdgeLocalised hN d ωSq ↔
      IsUniversalEigenvalue hN d ωSq ∧
        ∃ v : ∀ n : ℕ, 1 ≤ n → Fin (n * N - 1) → ℝ,
          (∀ n (hn : 1 ≤ n), IsNormalizedMode (multiCellMatrix hN d n) ωSq (v n hn)) ∧
          Filter.Tendsto
            (fun n ↦ if hn : 1 ≤ n then
              v n hn ⟨n * N - 2, by have := Nat.mul_le_mul hn hN; omega⟩ else 0)
            Filter.atTop (𝓝 0) := by
  rw [isLeftEdgeLocalised_iff]
  constructor
  · rintro ⟨huniv, hall⟩
    obtain ⟨v, hv⟩ := exists_normalized_mode_seq hN d ωSq huniv
    exact ⟨huniv, v, hv, hall v hv⟩
  · rintro ⟨huniv, v, hv, hlim⟩
    exact ⟨huniv, fun w hw ↦
      tendsto_abs_eq_of_unique_sign hN hd hv hw
        (fun n hn ↦ ⟨n * N - 2, by have := Nat.mul_le_mul hn hN; omega⟩) hlim⟩

/-- `IsRightEdgeLocalised` holds iff it holds for at least one sequence of normalized modes. -/
theorem isRightEdgeLocalised_iff_exists {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (ωSq : ℝ) :
    IsRightEdgeLocalised hN d ωSq ↔
      IsUniversalEigenvalue hN d ωSq ∧
        ∃ v : ∀ n : ℕ, 1 ≤ n → Fin (n * N - 1) → ℝ,
          (∀ n (hn : 1 ≤ n), IsNormalizedMode (multiCellMatrix hN d n) ωSq (v n hn)) ∧
          Filter.Tendsto
            (fun n ↦ if hn : 1 ≤ n then
              v n hn ⟨0, by have := Nat.mul_le_mul hn hN; omega⟩ else 0)
            Filter.atTop (𝓝 0) := by
  rw [isRightEdgeLocalised_iff]
  constructor
  · rintro ⟨huniv, hall⟩
    obtain ⟨v, hv⟩ := exists_normalized_mode_seq hN d ωSq huniv
    exact ⟨huniv, v, hv, hall v hv⟩
  · rintro ⟨huniv, v, hv, hlim⟩
    exact ⟨huniv, fun w hw ↦
      tendsto_abs_eq_of_unique_sign hN hd hv hw
        (fun n hn ↦ ⟨0, by have := Nat.mul_le_mul hn hN; omega⟩) hlim⟩

/-- A universal eigenvalue is edge-localised iff it is left-edge localised or right-edge
localised. -/
theorem isLocalisedMode_iff_left_or_right {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (ωSq : ℝ) :
    IsLocalisedMode hN d ωSq ↔ IsLeftEdgeLocalised hN d ωSq ∨ IsRightEdgeLocalised hN d ωSq := by
  rw [isLocalisedMode_iff, isLeftEdgeLocalised_iff, isRightEdgeLocalised_iff]
  constructor
  · rintro ⟨huniv, hall⟩
    obtain ⟨v, hv⟩ := exists_normalized_mode_seq hN d ωSq huniv
    rcases hall v hv with hright | hleft
    · exact Or.inr ⟨huniv, fun w hw ↦ tendsto_abs_eq_of_unique_sign hN hd hv hw
        (fun n hn ↦ ⟨0, by have := Nat.mul_le_mul hn hN; omega⟩) hright⟩
    · exact Or.inl ⟨huniv, fun w hw ↦ tendsto_abs_eq_of_unique_sign hN hd hv hw
        (fun n hn ↦ ⟨n * N - 2, by have := Nat.mul_le_mul hn hN; omega⟩) hleft⟩
  · rintro (⟨huniv, hleft⟩ | ⟨huniv, hright⟩)
    · exact ⟨huniv, fun v hv ↦ Or.inr (hleft v hv)⟩
    · exact ⟨huniv, fun v hv ↦ Or.inl (hright v hv)⟩

/-- `IsLocalisedMode` holds iff it holds for at least one sequence of normalized modes. -/
theorem isLocalisedMode_iff_exists {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) (ωSq : ℝ) :
    IsLocalisedMode hN d ωSq ↔
      IsUniversalEigenvalue hN d ωSq ∧
        ∃ v : ∀ n : ℕ, 1 ≤ n → Fin (n * N - 1) → ℝ,
          (∀ n (hn : 1 ≤ n), IsNormalizedMode (multiCellMatrix hN d n) ωSq (v n hn)) ∧
          (Filter.Tendsto
              (fun n ↦ if hn : 1 ≤ n then
                v n hn ⟨0, by have := Nat.mul_le_mul hn hN; omega⟩ else 0)
              Filter.atTop (𝓝 0) ∨
            Filter.Tendsto
              (fun n ↦ if hn : 1 ≤ n then
                v n hn ⟨n * N - 2, by have := Nat.mul_le_mul hn hN; omega⟩ else 0)
              Filter.atTop (𝓝 0)) := by
  rw [isLocalisedMode_iff_left_or_right hN hd,
    isLeftEdgeLocalised_iff_exists hN hd, isRightEdgeLocalised_iff_exists hN hd]
  constructor
  · rintro (⟨huniv, v, hv, hlim⟩ | ⟨huniv, v, hv, hlim⟩)
    · exact ⟨huniv, v, hv, Or.inr hlim⟩
    · exact ⟨huniv, v, hv, Or.inl hlim⟩
  · rintro ⟨huniv, v, hv, hlim | hlim⟩
    · exact Or.inr ⟨huniv, v, hv, hlim⟩
    · exact Or.inl ⟨huniv, v, hv, hlim⟩

end NormalizedModes

section UniversalAndLocalisation

/-- The localisation factor `α(ω) = -(d_0 / d_{N-1}) * (v_{N-1} / v_1)` of an eigenvalue
`ωSq` of `unitCellMatrix hN d`, returning `0` when `ωSq` is not in the spectrum. -/
noncomputable def localisationFactor {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (ωSq : ℝ) : ℝ :=
  @dite ℝ (∃ v : Fin (N - 1) → ℝ, v ≠ 0 ∧ unitCellMatrix hN d *ᵥ v = ωSq • v)
    (Classical.propDecidable _)
    (fun h ↦
      let v := h.choose;
      -(d ⟨0, by omega⟩ / d ⟨N - 1, by omega⟩) * (v ⟨N - 2, by omega⟩ / v ⟨0, by omega⟩))
    (fun _ ↦ 0)

/-- `localisationFactor hN d ωSq` equals `-(d_0 / d_{N-1}) * (v_{N-1} / v_1)` for any nonzero
`ωSq`-eigenvector `v` of `unitCellMatrix hN d`. -/
theorem localisationFactor_eq_of_eigenvector {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} {v : Fin (N - 1) → ℝ} (hv_ne : v ≠ 0)
    (hv : unitCellMatrix hN d *ᵥ v = ωSq • v) :
    localisationFactor hN d ωSq =
      -(d ⟨0, by omega⟩ / d ⟨N - 1, by omega⟩) * (v ⟨N - 2, by omega⟩ / v ⟨0, by omega⟩) := by
  have hex : ∃ w : Fin (N - 1) → ℝ, w ≠ 0 ∧ unitCellMatrix hN d *ᵥ w = ωSq • w :=
    ⟨v, hv_ne, hv⟩
  rw [localisationFactor, dite_eq_left hex]
  dsimp only
  let w := hex.choose
  obtain ⟨hw_ne, hw⟩ := hex.choose_spec
  have hv' : springMatrix hN d (N - 1) *ᵥ v = ωSq • v := by
    rw [← unitCellMatrix_def]; exact hv
  have hw' : springMatrix hN d (N - 1) *ᵥ w = ωSq • w := by
    rw [← unitCellMatrix_def]; exact hw
  have hbd_v := springMatrix_eigenvector_boundary_ne_zero hN hd (by omega : 1 ≤ N - 1) hv_ne hv'
  have hbd_w := springMatrix_eigenvector_boundary_ne_zero hN hd (by omega : 1 ≤ N - 1) hw_ne hw'
  have hcol := springMatrix_eigenspace_dim_one hN hd (by omega : 1 ≤ N - 1) hw_ne hw' hv'
  let c : ℝ := v ⟨0, by omega⟩ / w ⟨0, by omega⟩
  have hc_ne : c ≠ 0 := div_ne_zero hbd_v.1 hbd_w.1
  have hv0 : v ⟨0, by omega⟩ = c * w ⟨0, by omega⟩ := by
    simpa [c] using congrFun hcol ⟨0, by omega⟩
  have hv_last : v ⟨N - 2, by omega⟩ = c * w ⟨N - 2, by omega⟩ := by
    simpa [c] using congrFun hcol ⟨N - 2, by omega⟩
  rw [hv_last, hv0, mul_div_mul_left _ _ hc_ne]

/-- Off the spectrum of `unitCellMatrix hN d`, `localisationFactor` evaluates to `0`. -/
theorem localisationFactor_eq_zero_of_notMem_spectrum {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ)
    {ωSq : ℝ} (hω : ωSq ∉ spectrum ℝ (unitCellMatrix hN d)) :
    localisationFactor hN d ωSq = 0 := by
  have hnot : ¬ ∃ v : Fin (N - 1) → ℝ, v ≠ 0 ∧ unitCellMatrix hN d *ᵥ v = ωSq • v := by
    rwa [← mem_spectrum_real_iff_exists_mulVec]
  rw [localisationFactor, dite_eq_right hnot]

/-- For every eigenvalue `ωSq ∈ spectrum ℝ (unitCellMatrix hN d)`, `localisationFactor hN d ωSq`
is nonzero. -/
theorem localisationFactor_ne_zero {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    {ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d)) :
    localisationFactor hN d ωSq ≠ 0 := by
  obtain ⟨v, hv_ne, hv⟩ := (mem_spectrum_real_iff_exists_mulVec _ _).mp hω
  rw [localisationFactor_eq_of_eigenvector hN hd hv_ne hv]
  rw [unitCellMatrix_def] at hv
  have hbd := springMatrix_eigenvector_boundary_ne_zero hN hd (by omega : 1 ≤ N - 1) hv_ne hv
  have hidx : (⟨N - 1 - 1, by omega⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hv_last : v ⟨N - 2, by omega⟩ ≠ 0 := hidx ▸ hbd.2
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (hd _).ne' (hd _).ne'))
    (div_ne_zero hv_last hbd.1)

/-- The block-diagonal ansatz vector in `Fin (n * N - 1) → ℝ` built from a unit-cell mode `v₀`
and scaling factor `α`: cell `q` carries `α ^ q * v₀`, separated by `0` at junctions
`(q + 1) * N - 1`. -/
def blockAnsatz {N : ℕ} (_hN : 2 ≤ N) (n : ℕ) (α : ℝ) (v₀ : Fin (N - 1) → ℝ) :
    Fin (n * N - 1) → ℝ :=
  fun i : Fin (n * N - 1) ↦
    if hr : (i : ℕ) % N < N - 1 then
      α ^ ((i : ℕ) / N) * v₀ ⟨(i : ℕ) % N, hr⟩
    else 0

/-- Definitional equation for `blockAnsatz`. -/
theorem blockAnsatz_def {N : ℕ} (hN : 2 ≤ N) (n : ℕ) (α : ℝ) (v₀ : Fin (N - 1) → ℝ) :
    blockAnsatz hN n α v₀ = fun i : Fin (n * N - 1) ↦
      if hr : (i : ℕ) % N < N - 1 then
        α ^ ((i : ℕ) / N) * v₀ ⟨(i : ℕ) % N, hr⟩
      else 0 := by
  ext i
  rw [blockAnsatz]

/-- Evaluation of `blockAnsatz` inside a unit-cell block (`i % N < N - 1`). -/
theorem blockAnsatz_apply_lt {N : ℕ} (hN : 2 ≤ N) {n : ℕ} (α : ℝ) (v₀ : Fin (N - 1) → ℝ)
    {i : Fin (n * N - 1)} (hr : (i : ℕ) % N < N - 1) :
    blockAnsatz hN n α v₀ i = α ^ ((i : ℕ) / N) * v₀ ⟨(i : ℕ) % N, hr⟩ := by
  rw [blockAnsatz_def]
  dsimp only
  exact dite_eq_left hr

/-- Evaluation of `blockAnsatz` at an inter-cell junction (`i % N = N - 1`). -/
theorem blockAnsatz_apply_junction {N : ℕ} (hN : 2 ≤ N) {n : ℕ} (α : ℝ) (v₀ : Fin (N - 1) → ℝ)
    {i : Fin (n * N - 1)} (hr : ¬ ((i : ℕ) % N < N - 1)) :
    blockAnsatz hN n α v₀ i = 0 := by
  rw [blockAnsatz_def]
  dsimp only
  exact dite_eq_right hr

/-- `blockAnsatz hN n α v₀` is nonzero whenever `1 ≤ n` and `v₀` is a nonzero eigenvector of
`unitCellMatrix hN d`. -/
theorem blockAnsatz_ne_zero {N : ℕ} (hN : 2 ≤ N) {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    {v₀ : Fin (N - 1) → ℝ} (hv₀ : v₀ ⟨0, by omega⟩ ≠ 0) :
    blockAnsatz hN n α v₀ ≠ 0 := by
  intro h0
  have h2 : 2 ≤ n * N := by nlinarith
  have hi := congrFun h0 ⟨0, by omega⟩
  rw [blockAnsatz_apply_lt hN α v₀ (by simp; omega), Pi.zero_apply] at hi
  simp only [Nat.zero_div, pow_zero, one_mul, Nat.zero_mod] at hi
  exact hv₀ hi

private lemma mul_add_div_cancel_right {N : ℕ} (hN : 0 < N) (q r : ℕ) (hr : r < N) :
    (q * N + r) / N = q := by
  rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hr, add_zero]

private lemma mul_add_mod_cancel_right (N q r : ℕ) (hr : r < N) : (q * N + r) % N = r := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma periodicDist_mod_eq {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (k : ℕ) :
    periodicDist hN d k = periodicDist hN d (k % N) := by
  rw [periodicDist_def, periodicDist_def]
  exact congrArg d (Fin.ext (Nat.mod_mod k N).symm)

private lemma periodicDist_add_one_mod {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℝ) (k : ℕ) :
    periodicDist hN d (k + 1) = periodicDist hN d (k % N + 1) := by
  rw [periodicDist_def, periodicDist_def]
  exact congrArg d
    (Fin.ext (by dsimp only; rw [Nat.add_mod k 1 N, Nat.add_mod (k % N) 1 N, Nat.mod_mod]))

/-- The explicit block ansatz built from a nonzero `ωSq`-eigenvector `v₀` of `unitCellMatrix hN d`
with `α = -(d_0 / d_{N-1}) * (v₀_{N-1} / v₀_1)` is an `ωSq`-eigenvector of
`multiCellMatrix hN d n`. -/
theorem blockAnsatz_mulVec {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i)
    (n : ℕ) {ωSq : ℝ} {v₀ : Fin (N - 1) → ℝ} (hv₀_ne : v₀ ≠ 0)
    (hv₀ : unitCellMatrix hN d *ᵥ v₀ = ωSq • v₀) :
    let α : ℝ :=
      -(d ⟨0, by omega⟩ / d ⟨N - 1, by omega⟩) * (v₀ ⟨N - 2, by omega⟩ / v₀ ⟨0, by omega⟩)
    multiCellMatrix hN d n *ᵥ blockAnsatz hN n α v₀ = ωSq • blockAnsatz hN n α v₀ := by
  intro α
  rcases n with _ | m
  · ext i; exact absurd i.isLt (by simp)
  have hv₀' := hv₀
  rw [unitCellMatrix_def] at hv₀'
  have hbd := springMatrix_eigenvector_boundary_ne_zero hN hd (by omega : 1 ≤ N - 1) hv₀_ne hv₀'
  ext i
  have hi_lt : i.1 < (m + 1) * N - 1 := i.isLt
  have hN_pos : 0 < N := by omega
  have hdiv_mod : i.1 / N * N + i.1 % N = i.1 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i.1 N
  have hmod_lt : i.1 % N < N := Nat.mod_lt i.1 hN_pos
  have hq_lt : i.1 / N < m + 1 := by
    by_contra hge
    have hmul : (m + 1) * N ≤ i.1 / N * N := Nat.mul_le_mul_right N (Nat.le_of_not_lt hge)
    omega
  have hnr : m * N + (N - 1) = (m + 1) * N - 1 := by
    rw [Nat.add_mul m 1 N, one_mul]; omega
  rw [multiCellMatrix_def, springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hr : i.1 % N < N - 1
  · let r : Fin (N - 1) := ⟨i.1 % N, hr⟩
    have hrow := congrFun hv₀' r
    rw [springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have hleft :
        (if hi0 : 0 < i.1 then
          -(1 / periodicDist hN d i.1) * blockAnsatz hN (m + 1) α v₀ ⟨i.1 - 1, by omega⟩ else 0) =
          α ^ (i.1 / N) *
            (if hr0 : 0 < r.1 then
              -(1 / periodicDist hN d r.1) * v₀ ⟨r.1 - 1, by omega⟩ else 0) := by
      by_cases hr0 : 0 < r.1
      · have hr0' : 0 < i.1 % N := hr0
        have hi0 : 0 < i.1 := by omega
        have hpred : i.1 - 1 = (i.1 / N) * N + (i.1 % N - 1) := by omega
        have hpred_div : (i.1 - 1) / N = i.1 / N :=
          hpred ▸ mul_add_div_cancel_right hN_pos (i.1 / N) (i.1 % N - 1) (by omega)
        have hpred_mod : (i.1 - 1) % N = i.1 % N - 1 :=
          hpred ▸ mul_add_mod_cancel_right N (i.1 / N) (i.1 % N - 1) (by omega)
        have hpred_lt : (i.1 - 1) % N < N - 1 := by rw [hpred_mod]; omega
        rw [dite_eq_left hi0, dite_eq_left hr0, blockAnsatz_apply_lt hN α v₀ hpred_lt]
        have hfin : (⟨(i.1 - 1) % N, hpred_lt⟩ : Fin (N - 1)) = ⟨r.1 - 1, by omega⟩ :=
          Fin.ext (by dsimp [r]; exact hpred_mod)
        rw [hpred_div, hfin, periodicDist_mod_eq hN d i.1]
        dsimp [r]; ring
      · rw [dite_eq_right hr0, mul_zero]
        by_cases hi0 : 0 < i.1
        · have hr0_eq : i.1 % N = 0 := by dsimp [r] at hr0; omega
          have hq_pos : 0 < i.1 / N := by
            by_contra hq0
            have hq_eq : i.1 / N = 0 := Nat.eq_zero_of_not_pos hq0
            rw [hq_eq, zero_mul, zero_add] at hdiv_mod
            omega
          have hqm : i.1 / N * N = (i.1 / N - 1) * N + N := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hq_pos]
          have hpred_eq : i.1 - 1 = (i.1 / N - 1) * N + (N - 1) := by omega
          have hpred_mod : (i.1 - 1) % N = N - 1 :=
            hpred_eq ▸ mul_add_mod_cancel_right N (i.1 / N - 1) (N - 1) (by omega)
          have hpred_not : ¬ ((i.1 - 1) % N < N - 1) := by rw [hpred_mod]; omega
          rw [dite_eq_left hi0, blockAnsatz_apply_junction hN α v₀ hpred_not, mul_zero]
        · exact dite_eq_right hi0
    have hdiag :
        (1 / periodicDist hN d i.1 + 1 / periodicDist hN d (i.1 + 1)) *
            blockAnsatz hN (m + 1) α v₀ i =
          α ^ (i.1 / N) *
            ((1 / periodicDist hN d r.1 + 1 / periodicDist hN d (r.1 + 1)) * v₀ r) := by
      rw [blockAnsatz_apply_lt hN α v₀ hr, periodicDist_mod_eq hN d i.1,
        periodicDist_add_one_mod hN d i.1]
      dsimp [r]; ring
    have hright :
        (if hi1 : i.1 + 1 < (m + 1) * N - 1 then
          -(1 / periodicDist hN d (i.1 + 1)) *
            blockAnsatz hN (m + 1) α v₀ ⟨i.1 + 1, hi1⟩ else 0) =
          α ^ (i.1 / N) *
            (if hr1 : r.1 + 1 < N - 1 then
              -(1 / periodicDist hN d (r.1 + 1)) * v₀ ⟨r.1 + 1, hr1⟩ else 0) := by
      by_cases hr1 : r.1 + 1 < N - 1
      · have hr1' : i.1 % N + 1 < N - 1 := hr1
        have hi1 : i.1 + 1 < (m + 1) * N - 1 := by
          have hmul : (i.1 / N) * N ≤ m * N := Nat.mul_le_mul_right N (by omega)
          omega
        have hsucc : i.1 + 1 = (i.1 / N) * N + (i.1 % N + 1) := by omega
        have hsucc_div : (i.1 + 1) / N = i.1 / N :=
          hsucc ▸ mul_add_div_cancel_right hN_pos (i.1 / N) (i.1 % N + 1) (by omega)
        have hsucc_mod : (i.1 + 1) % N = i.1 % N + 1 :=
          hsucc ▸ mul_add_mod_cancel_right N (i.1 / N) (i.1 % N + 1) (by omega)
        have hsucc_lt : (i.1 + 1) % N < N - 1 := by rw [hsucc_mod]; exact hr1'
        rw [dite_eq_left hi1, dite_eq_left hr1, blockAnsatz_apply_lt hN α v₀ hsucc_lt]
        have hfin : (⟨(i.1 + 1) % N, hsucc_lt⟩ : Fin (N - 1)) = ⟨r.1 + 1, hr1⟩ :=
          Fin.ext (by dsimp [r]; exact hsucc_mod)
        rw [hsucc_div, hfin, periodicDist_add_one_mod hN d i.1]
        dsimp [r]; ring
      · rw [dite_eq_right hr1, mul_zero]
        by_cases hi1 : i.1 + 1 < (m + 1) * N - 1
        · have hr1_eq : i.1 % N + 1 = N - 1 := by dsimp [r] at hr1; omega
          have hsucc : i.1 + 1 = (i.1 / N) * N + (N - 1) := by omega
          have hsucc_mod : (i.1 + 1) % N = N - 1 :=
            hsucc ▸ mul_add_mod_cancel_right N (i.1 / N) (N - 1) (by omega)
          have hsucc_not : ¬ ((i.1 + 1) % N < N - 1) := by rw [hsucc_mod]; omega
          rw [dite_eq_left hi1, blockAnsatz_apply_junction hN α v₀ hsucc_not, mul_zero]
        · exact dite_eq_right hi1
    rw [hleft, hdiag, hright, blockAnsatz_apply_lt hN α v₀ hr, ← mul_add, ← mul_add, hrow]
    ring
  · have hr_eq : i.1 % N = N - 1 := by omega
    have hq1_lt : i.1 / N + 1 < m + 1 := by
      by_contra hge
      have hmul : m * N ≤ (i.1 / N) * N := Nat.mul_le_mul_right N (by omega)
      omega
    have hi0 : 0 < i.1 := by omega
    have hi_succ : i.1 + 1 = (i.1 / N + 1) * N := by
      have := Nat.add_mul (i.1 / N) 1 N
      omega
    have hi1 : i.1 + 1 < (m + 1) * N - 1 := by
      have hmul : (i.1 / N + 1) * N ≤ m * N := Nat.mul_le_mul_right N (by omega)
      have hsub : m * N ≤ (m + 1) * N - 2 := by
        have := Nat.add_mul m 1 N
        omega
      omega
    have hpred : i.1 - 1 = (i.1 / N) * N + (N - 2) := by omega
    have hpred_div : (i.1 - 1) / N = i.1 / N :=
      hpred ▸ mul_add_div_cancel_right hN_pos (i.1 / N) (N - 2) (by omega)
    have hpred_mod : (i.1 - 1) % N = N - 2 :=
      hpred ▸ mul_add_mod_cancel_right N (i.1 / N) (N - 2) (by omega)
    have hpred_lt : (i.1 - 1) % N < N - 1 := by rw [hpred_mod]; omega
    have hsucc_div : (i.1 + 1) / N = i.1 / N + 1 := hi_succ ▸ Nat.mul_div_left _ hN_pos
    have hsucc_mod : (i.1 + 1) % N = 0 := hi_succ ▸ Nat.mul_mod_left _ N
    have hsucc_lt : (i.1 + 1) % N < N - 1 := by rw [hsucc_mod]; omega
    rw [dite_eq_left hi0, dite_eq_left hi1, blockAnsatz_apply_junction hN α v₀ hr,
      blockAnsatz_apply_lt hN α v₀ hpred_lt, blockAnsatz_apply_lt hN α v₀ hsucc_lt]
    have hpred_fin : (⟨(i.1 - 1) % N, hpred_lt⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩ :=
      Fin.ext hpred_mod
    have hsucc_fin : (⟨(i.1 + 1) % N, hsucc_lt⟩ : Fin (N - 1)) = ⟨0, by omega⟩ :=
      Fin.ext hsucc_mod
    have hd_i : periodicDist hN d i.1 = d ⟨N - 1, by omega⟩ := by
      rw [periodicDist_def]; exact congrArg d (Fin.ext hr_eq)
    have hd_i1 : periodicDist hN d (i.1 + 1) = d ⟨0, by omega⟩ := by
      rw [periodicDist_def]; exact congrArg d (Fin.ext hsucc_mod)
    rw [hpred_div, hsucc_div, hpred_fin, hsucc_fin, hd_i, hd_i1, mul_zero, mul_zero, add_zero]
    dsimp [α]
    rw [pow_succ']
    field_simp [(hd _).ne', hbd.1]
    ring

/-- Every eigenvalue of `unitCellMatrix hN d` belongs to `spectrum ℝ (multiCellMatrix hN d n)`
for every `1 ≤ n`. -/
theorem mem_spectrum_multiCell_of_mem_spectrum_unitCell {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d))
    {n : ℕ} (hn : 1 ≤ n) :
    ωSq ∈ spectrum ℝ (multiCellMatrix hN d n) := by
  obtain ⟨v₀, hv₀_ne, hv₀⟩ := (mem_spectrum_real_iff_exists_mulVec _ _).mp hω
  have hv₀' := hv₀
  rw [unitCellMatrix_def] at hv₀'
  have hbd := springMatrix_eigenvector_boundary_ne_zero hN hd (by omega : 1 ≤ N - 1) hv₀_ne hv₀'
  let α : ℝ :=
    -(d ⟨0, by omega⟩ / d ⟨N - 1, by omega⟩) * (v₀ ⟨N - 2, by omega⟩ / v₀ ⟨0, by omega⟩)
  rw [mem_spectrum_real_iff_exists_mulVec]
  exact ⟨blockAnsatz hN n α v₀, blockAnsatz_ne_zero hN hn α hbd.1,
    blockAnsatz_mulVec hN hd n hv₀_ne hv₀⟩

/-- Every eigenvalue of the single unit-cell matrix `K = unitCellMatrix hN d` is universal. -/
theorem prop_fixed_K_modes {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) {ωSq : ℝ}
    (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d)) :
    IsUniversalEigenvalue hN d ωSq :=
  fun _ hn ↦ mem_spectrum_multiCell_of_mem_spectrum_unitCell hN hd hω hn

/-- The characteristic polynomial of `K = unitCellMatrix hN d` divides the characteristic
polynomial of `K_n = multiCellMatrix hN d n` for all `n ≥ 1`. -/
theorem charpoly_unitCell_dvd_multiCell {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {n : ℕ} (hn : 1 ≤ n) :
    (unitCellMatrix hN d).charpoly ∣ (multiCellMatrix hN d n).charpoly := by
  let hH := springMatrix_isHermitian hN d (N - 1)
  rw [unitCellMatrix_def, hH.charpoly_eq]
  have hdvd : ∀ i : Fin (N - 1),
      (Polynomial.X - Polynomial.C (hH.eigenvalues i)) ∣ (multiCellMatrix hN d n).charpoly := by
    intro i
    rw [Polynomial.dvd_iff_isRoot, ← mem_spectrum_real_iff_isRoot_charpoly]
    have hmem : hH.eigenvalues i ∈ spectrum ℝ (unitCellMatrix hN d) := by
      rw [unitCellMatrix_def]; exact hH.eigenvalues_mem_spectrum_real i
    exact mem_spectrum_multiCell_of_mem_spectrum_unitCell hN hd hmem hn
  have hcop : ((Finset.univ : Finset (Fin (N - 1))) : Set (Fin (N - 1))).Pairwise fun i j ↦
      IsCoprime (Polynomial.X - Polynomial.C (hH.eigenvalues i))
        (Polynomial.X - Polynomial.C (hH.eigenvalues j)) := by
    intro i _ j _ hij
    have hne : hH.eigenvalues j - hH.eigenvalues i ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hij (injective_eigenvalues_springMatrix hN hd (N - 1) h.symm)
    refine ⟨Polynomial.C (hH.eigenvalues j - hH.eigenvalues i)⁻¹,
      -Polynomial.C (hH.eigenvalues j - hH.eigenvalues i)⁻¹, ?_⟩
    calc
      Polynomial.C (hH.eigenvalues j - hH.eigenvalues i)⁻¹ *
            (Polynomial.X - Polynomial.C (hH.eigenvalues i)) +
          -Polynomial.C (hH.eigenvalues j - hH.eigenvalues i)⁻¹ *
            (Polynomial.X - Polynomial.C (hH.eigenvalues j))
        = Polynomial.C ((hH.eigenvalues j - hH.eigenvalues i)⁻¹ *
            (hH.eigenvalues j - hH.eigenvalues i)) := by
          rw [Polynomial.C_mul, Polynomial.C_sub]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hne, Polynomial.C_1]
  exact Finset.prod_dvd_of_coprime hcop fun i _ ↦ hdvd i

/-- Entrywise sup-norm upper bound `|blockAnsatz hN n α v₀ i| ≤ max 1 (|α| ^ (n - 1))` when `v₀`
satisfies `∀ j, |v₀ j| ≤ 1`. -/
theorem blockAnsatz_abs_le {N : ℕ} (hN : 2 ≤ N) {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    {v₀ : Fin (N - 1) → ℝ} (hv₀ : ∀ j : Fin (N - 1), |v₀ j| ≤ 1) (i : Fin (n * N - 1)) :
    |blockAnsatz hN n α v₀ i| ≤ max 1 (|α| ^ (n - 1)) := by
  by_cases hr : (i : ℕ) % N < N - 1
  · rw [blockAnsatz_apply_lt hN α v₀ hr, abs_mul, abs_pow]
    have hq_le : i.1 / N ≤ n - 1 := by
      have hi := i.isLt
      have hdiv_mod : i.1 / N * N + i.1 % N = i.1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod i.1 N
      have hq_lt : i.1 / N < n := by
        by_contra hge
        have hmul : n * N ≤ (i.1 / N) * N := Nat.mul_le_mul_right N (Nat.le_of_not_lt hge)
        omega
      omega
    have hpow : |α| ^ (i.1 / N) ≤ max 1 (|α| ^ (n - 1)) := by
      rcases le_or_gt |α| 1 with hle | hgt
      · exact (pow_le_one₀ (abs_nonneg α) hle).trans (le_max_left _ _)
      · exact (pow_le_pow_right₀ hgt.le hq_le).trans (le_max_right _ _)
    calc
      |α| ^ (i.1 / N) * |v₀ ⟨i.1 % N, hr⟩| ≤ |α| ^ (i.1 / N) * 1 :=
        mul_le_mul_of_nonneg_left (hv₀ ⟨i.1 % N, hr⟩) (pow_nonneg (abs_nonneg α) _)
      _ ≤ max 1 (|α| ^ (n - 1)) := by simpa using hpow
  · rw [blockAnsatz_apply_junction hN α v₀ hr, abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)

/-- If `v₀` attains `|v₀ j₀| = 1`, then `blockAnsatz hN n α v₀` attains `max 1 (|α| ^ (n - 1))`
for all `n ≥ 1`. -/
theorem exists_blockAnsatz_abs_eq {N : ℕ} (hN : 2 ≤ N) {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    {v₀ : Fin (N - 1) → ℝ} (hv₀ : ∃ j : Fin (N - 1), |v₀ j| = 1) :
    ∃ i : Fin (n * N - 1), |blockAnsatz hN n α v₀ i| = max 1 (|α| ^ (n - 1)) := by
  obtain ⟨j₀, hj₀⟩ := hv₀
  have hN_pos : 0 < N := by omega
  rcases le_or_gt (|α| ^ (n - 1)) 1 with hle | hgt
  · have hi0_lt : j₀.1 < n * N - 1 := by
      have : N - 1 ≤ n * N - 1 := Nat.sub_le_sub_right (Nat.le_mul_of_pos_left N hn) 1
      omega
    refine ⟨⟨j₀.1, hi0_lt⟩, ?_⟩
    have hmod : j₀.1 % N = j₀.1 := Nat.mod_eq_of_lt (by omega)
    have hdiv : j₀.1 / N = 0 := Nat.div_eq_of_lt (by omega)
    have hr : j₀.1 % N < N - 1 := by rw [hmod]; exact j₀.isLt
    rw [blockAnsatz_apply_lt hN α v₀ hr, hdiv, pow_zero, one_mul, max_eq_left hle]
    have hfin : (⟨j₀.1 % N, hr⟩ : Fin (N - 1)) = j₀ := Fin.ext hmod
    rw [hfin, hj₀]
  · have hnr : (n - 1) * N + (N - 1) = n * N - 1 := by
      have : (n - 1) * N + N = n * N := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
      omega
    refine ⟨⟨(n - 1) * N + j₀.1, by omega⟩, ?_⟩
    have hmod : ((n - 1) * N + j₀.1) % N = j₀.1 :=
      mul_add_mod_cancel_right N (n - 1) j₀.1 (by omega)
    have hdiv : ((n - 1) * N + j₀.1) / N = n - 1 :=
      mul_add_div_cancel_right hN_pos (n - 1) j₀.1 (by omega)
    have hr : ((n - 1) * N + j₀.1) % N < N - 1 := by rw [hmod]; exact j₀.isLt
    rw [blockAnsatz_apply_lt hN α v₀ hr, hdiv, abs_mul, abs_pow]
    have hfin : (⟨((n - 1) * N + j₀.1) % N, hr⟩ : Fin (N - 1)) = j₀ := Fin.ext hmod
    rw [hfin, hj₀, mul_one, max_eq_right hgt.le]

/-- Exact boundary amplitudes of any normalized `ωSq`-mode `vₙ` of `multiCellMatrix hN d n` in
terms of a normalized `ωSq`-mode `v₀` of `unitCellMatrix hN d` and `α = localisationFactor`. -/
theorem normalizedMode_multiCell_boundary_abs {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} {v₀ : Fin (N - 1) → ℝ}
    (hv₀ : IsNormalizedMode (unitCellMatrix hN d) ωSq v₀) {n : ℕ} (hn : 1 ≤ n)
    {vₙ : Fin (n * N - 1) → ℝ} (hvₙ : IsNormalizedMode (multiCellMatrix hN d n) ωSq vₙ) :
    |vₙ ⟨0, by have := Nat.mul_le_mul hn hN; omega⟩| =
        |v₀ ⟨0, by omega⟩| / max 1 (|localisationFactor hN d ωSq| ^ (n - 1)) ∧
      |vₙ ⟨n * N - 2, by have := Nat.mul_le_mul hn hN; omega⟩| =
        (|localisationFactor hN d ωSq| ^ (n - 1) * |v₀ ⟨N - 2, by omega⟩|) /
          max 1 (|localisationFactor hN d ωSq| ^ (n - 1)) := by
  let α : ℝ := localisationFactor hN d ωSq
  have hα_eq := localisationFactor_eq_of_eigenvector hN hd hv₀.ne_zero hv₀.1
  let M : ℝ := max 1 (|α| ^ (n - 1))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let u : Fin (n * N - 1) → ℝ := M⁻¹ • blockAnsatz hN n α v₀
  have hu_norm : IsNormalizedMode (multiCellMatrix hN d n) ωSq u := by
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · dsimp [u, α]
      rw [Matrix.mulVec_smul, hα_eq, blockAnsatz_mulVec hN hd n hv₀.ne_zero hv₀.1, smul_comm]
    · dsimp [u]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      calc
        M⁻¹ * |blockAnsatz hN n α v₀ i| ≤ M⁻¹ * M :=
          mul_le_mul_of_nonneg_left (blockAnsatz_abs_le hN hn α hv₀.2.1 i)
            (inv_nonneg.mpr hM_pos.le)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    · obtain ⟨i₀, hi₀⟩ := exists_blockAnsatz_abs_eq hN hn α hv₀.2.2
      refine ⟨i₀, ?_⟩
      dsimp [u]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos), hi₀]
      exact inv_mul_cancel₀ hM_pos.ne'
  have hvn' := hvₙ
  have hu' := hu_norm
  rw [multiCellMatrix_def] at hvn' hu'
  have habs_eq : ∀ i : Fin (n * N - 1), |vₙ i| = |u i| := fun i ↦ by
    rcases isNormalizedMode_unique_up_to_sign hN hd hu' hvn' with hpos | hneg
    · rw [hpos]
    · rw [hneg, Pi.neg_apply, abs_neg]
  refine ⟨?_, ?_⟩
  · rw [habs_eq]
    dsimp [u]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos),
      blockAnsatz_apply_lt hN α v₀ (by simp; omega)]
    simp only [Nat.zero_div, pow_zero, one_mul, Nat.zero_mod, ← div_eq_inv_mul]
    rfl
  · rw [habs_eq]
    dsimp [u]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
    have hN_pos : 0 < N := by omega
    have hdecomp : n * N - 2 = (n - 1) * N + (N - 2) := by
      have : (n - 1) * N + N = n * N := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
      omega
    have hmod : (n * N - 2) % N = N - 2 :=
      hdecomp ▸ mul_add_mod_cancel_right N (n - 1) (N - 2) (by omega)
    have hdiv : (n * N - 2) / N = n - 1 :=
      hdecomp ▸ mul_add_div_cancel_right hN_pos (n - 1) (N - 2) (by omega)
    have hr : (n * N - 2) % N < N - 1 := by rw [hmod]; omega
    rw [blockAnsatz_apply_lt hN α v₀ hr, hdiv, abs_mul, abs_pow]
    have hfin : (⟨(n * N - 2) % N, hr⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩ := Fin.ext hmod
    rw [hfin, ← div_eq_inv_mul]

private lemma tendsto_sub_one_atTop :
    Filter.Tendsto (fun n : ℕ ↦ n - 1) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun _ hn ↦ by omega⟩

/-- If `ωSq ∈ spectrum ℝ (unitCellMatrix hN d)` has `|localisationFactor hN d ωSq| < 1`, then
`ωSq` is localised at the left edge (`j = 0`, so `v^n_{nN - 1} → 0`). -/
theorem remark_left_edge_of_abs_lt_one {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d))
    (hlt : |localisationFactor hN d ωSq| < 1) :
    IsLeftEdgeLocalised hN d ωSq := by
  have hω' := hω
  rw [unitCellMatrix_def] at hω'
  obtain ⟨v₀, hv₀⟩ := exists_isNormalizedMode_springMatrix hN hω'
  rw [← unitCellMatrix_def] at hv₀
  refine ⟨prop_fixed_K_modes hN hd hω, fun v hv ↦ ?_⟩
  rw [tendsto_zero_iff_abs_tendsto_zero]
  dsimp only [Function.comp_def]
  have hpow :
      Filter.Tendsto
        (fun n : ℕ ↦ |localisationFactor hN d ωSq| ^ (n - 1) * |v₀ ⟨N - 2, by omega⟩|)
        Filter.atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hlt).comp tendsto_sub_one_atTop
    simpa [Function.comp_def, zero_mul] using ht.mul_const |v₀ ⟨N - 2, by omega⟩|
  refine hpow.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [dite_eq_left hn]
  have hbd := (normalizedMode_multiCell_boundary_abs hN hd hv₀ hn (hv n hn)).2
  rw [max_eq_left (pow_le_one₀ (abs_nonneg _) hlt.le), div_one] at hbd
  exact hbd.symm

/-- If `ωSq ∈ spectrum ℝ (unitCellMatrix hN d)` has `1 < |localisationFactor hN d ωSq|`, then
`ωSq` is localised at the right edge (`j = nN - 1`, so `v^n_1 → 0`). -/
theorem remark_right_edge_of_abs_gt_one {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d))
    (hgt : 1 < |localisationFactor hN d ωSq|) :
    IsRightEdgeLocalised hN d ωSq := by
  have hω' := hω
  rw [unitCellMatrix_def] at hω'
  obtain ⟨v₀, hv₀⟩ := exists_isNormalizedMode_springMatrix hN hω'
  rw [← unitCellMatrix_def] at hv₀
  refine ⟨prop_fixed_K_modes hN hd hω, fun v hv ↦ ?_⟩
  rw [tendsto_zero_iff_abs_tendsto_zero]
  dsimp only [Function.comp_def]
  have hinv_lt : |localisationFactor hN d ωSq|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  have hpow :
      Filter.Tendsto
        (fun n : ℕ ↦ |v₀ ⟨0, by omega⟩| * (|localisationFactor hN d ωSq|⁻¹) ^ (n - 1))
        Filter.atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (abs_nonneg _)) hinv_lt).comp
      tendsto_sub_one_atTop
    simpa [Function.comp_def, mul_zero] using tendsto_const_nhds.mul ht
  refine hpow.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [dite_eq_left hn]
  have hbd := (normalizedMode_multiCell_boundary_abs hN hd hv₀ hn (hv n hn)).1
  rw [max_eq_right (one_le_pow₀ hgt.le), div_eq_mul_inv, ← inv_pow] at hbd
  exact hbd.symm

/-- Exact characterization of left-edge localisation for `ωSq ∈ spectrum ℝ (unitCellMatrix hN d)`:
`IsLeftEdgeLocalised hN d ωSq ↔ |localisationFactor hN d ωSq| < 1`. -/
theorem isLeftEdgeLocalised_iff_abs_lt_one {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d)) :
    IsLeftEdgeLocalised hN d ωSq ↔ |localisationFactor hN d ωSq| < 1 := by
  refine ⟨fun hleft ↦ ?_, remark_left_edge_of_abs_lt_one hN hd hω⟩
  by_contra hge
  have h1 : 1 ≤ |localisationFactor hN d ωSq| := le_of_not_gt hge
  have hω' := hω
  rw [unitCellMatrix_def] at hω'
  obtain ⟨v₀, hv₀⟩ := exists_isNormalizedMode_springMatrix hN hω'
  rw [← unitCellMatrix_def] at hv₀
  have hv₀' := hv₀.1
  rw [unitCellMatrix_def] at hv₀'
  have hbd0 := springMatrix_eigenvector_boundary_ne_zero hN hd (by omega : 1 ≤ N - 1)
    hv₀.ne_zero hv₀'
  have hidx : (⟨N - 1 - 1, by omega⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hv_last_ne : v₀ ⟨N - 2, by omega⟩ ≠ 0 := hidx ▸ hbd0.2
  obtain ⟨v, hv⟩ := exists_normalized_mode_seq hN d ωSq (prop_fixed_K_modes hN hd hω)
  have hlim := ((isLeftEdgeLocalised_iff hN d ωSq).mp hleft).2 v hv
  rw [tendsto_zero_iff_abs_tendsto_zero] at hlim
  dsimp only [Function.comp_def] at hlim
  have heq : Filter.Tendsto (fun n : ℕ ↦ |if hn : 1 ≤ n then
      v n hn ⟨n * N - 2, by have := Nat.mul_le_mul hn hN; omega⟩ else 0|)
      Filter.atTop (𝓝 |v₀ ⟨N - 2, by omega⟩|) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [dite_eq_left hn]
    have hbd := (normalizedMode_multiCell_boundary_abs hN hd hv₀ hn (hv n hn)).2
    have hpow_ge : 1 ≤ |localisationFactor hN d ωSq| ^ (n - 1) := one_le_pow₀ h1
    have hpow_ne : |localisationFactor hN d ωSq| ^ (n - 1) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one hpow_ge).ne'
    rw [max_eq_right hpow_ge, mul_div_cancel_left₀ _ hpow_ne] at hbd
    exact hbd.symm
  exact (abs_pos.mpr hv_last_ne).ne' (tendsto_nhds_unique heq hlim)

/-- Exact characterization of right-edge localisation for `ωSq ∈ spectrum ℝ (unitCellMatrix hN d)`:
`IsRightEdgeLocalised hN d ωSq ↔ 1 < |localisationFactor hN d ωSq|`. -/
theorem isRightEdgeLocalised_iff_abs_gt_one {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d)) :
    IsRightEdgeLocalised hN d ωSq ↔ 1 < |localisationFactor hN d ωSq| := by
  refine ⟨fun hright ↦ ?_, remark_right_edge_of_abs_gt_one hN hd hω⟩
  by_contra hle
  have h1 : |localisationFactor hN d ωSq| ≤ 1 := le_of_not_gt hle
  have hω' := hω
  rw [unitCellMatrix_def] at hω'
  obtain ⟨v₀, hv₀⟩ := exists_isNormalizedMode_springMatrix hN hω'
  rw [← unitCellMatrix_def] at hv₀
  have hv₀' := hv₀.1
  rw [unitCellMatrix_def] at hv₀'
  have hv_first_ne : v₀ ⟨0, by omega⟩ ≠ 0 :=
    (springMatrix_eigenvector_boundary_ne_zero hN hd (by omega : 1 ≤ N - 1)
      hv₀.ne_zero hv₀').1
  obtain ⟨v, hv⟩ := exists_normalized_mode_seq hN d ωSq (prop_fixed_K_modes hN hd hω)
  have hlim := ((isRightEdgeLocalised_iff hN d ωSq).mp hright).2 v hv
  rw [tendsto_zero_iff_abs_tendsto_zero] at hlim
  dsimp only [Function.comp_def] at hlim
  have heq : Filter.Tendsto (fun n : ℕ ↦ |if hn : 1 ≤ n then
      v n hn ⟨0, by have := Nat.mul_le_mul hn hN; omega⟩ else 0|)
      Filter.atTop (𝓝 |v₀ ⟨0, by omega⟩|) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [dite_eq_left hn]
    have hbd := (normalizedMode_multiCell_boundary_abs hN hd hv₀ hn (hv n hn)).1
    rw [max_eq_left (pow_le_one₀ (abs_nonneg _) h1), div_one] at hbd
    exact hbd.symm
  exact (abs_pos.mpr hv_first_ne).ne' (tendsto_nhds_unique heq hlim)

/-- When `|localisationFactor hN d ωSq| = 1`, every normalized `ωSq`-mode of
`multiCellMatrix hN d n` (`1 ≤ n`) has constant boundary magnitudes matching
`unitCellMatrix hN d`. -/
theorem delocalised_boundary_bounds_of_abs_eq_one {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ}
    (hd : ∀ i, 0 < d i) {ωSq : ℝ} (habs : |localisationFactor hN d ωSq| = 1)
    {v₀ : Fin (N - 1) → ℝ} (hv₀ : IsNormalizedMode (unitCellMatrix hN d) ωSq v₀)
    {n : ℕ} (hn : 1 ≤ n) {vₙ : Fin (n * N - 1) → ℝ}
    (hvₙ : IsNormalizedMode (multiCellMatrix hN d n) ωSq vₙ) :
    |vₙ ⟨0, by have := Nat.mul_le_mul hn hN; omega⟩| = |v₀ ⟨0, by omega⟩| ∧
      |vₙ ⟨n * N - 2, by have := Nat.mul_le_mul hn hN; omega⟩| = |v₀ ⟨N - 2, by omega⟩| := by
  have h := normalizedMode_multiCell_boundary_abs hN hd hv₀ hn hvₙ
  simpa [habs] using h

/-- For any eigenvalue `ωSq ∈ spectrum ℝ (unitCellMatrix hN d)`, the `ωSq`-mode is edge-localised
if and only if `|localisationFactor hN d ωSq| ≠ 1`. -/
theorem thm_alpha1 {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) {ωSq : ℝ}
    (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d)) :
    IsLocalisedMode hN d ωSq ↔ |localisationFactor hN d ωSq| ≠ 1 := by
  rw [isLocalisedMode_iff_left_or_right hN hd,
    isLeftEdgeLocalised_iff_abs_lt_one hN hd hω,
    isRightEdgeLocalised_iff_abs_gt_one hN hd hω]
  exact ne_iff_lt_or_gt.symm

end UniversalAndLocalisation

end Papers.arxiv_2501_05402
