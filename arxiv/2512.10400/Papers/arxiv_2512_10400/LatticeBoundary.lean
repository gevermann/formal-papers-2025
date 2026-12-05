module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Downing, Jesper Lykke Jacobsen,
   Rongvoram Nivesvivat, Sylvain Ribault, Hubert Saleur, "Reflecting boundary conditions in
   critical loop models", arXiv:2512.10400 (v3), https://arxiv.org/abs/2512.10400. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_10400/README.md.
-/

public import PaperLib.Algebra.TemperleyLieb.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import TauCeti.Algebra.TemperleyLieb.JonesWenzl

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.NoncommProd

/-!
# Temperley–Lieb Transfer Matrices and Lattice Boundary Conditions

This module formalizes Section 5 (`sec:latt`, *Boundary conditions in lattice loop models*) of
*Reflecting boundary conditions in critical loop models* (`arXiv:2512.10400v3`), using
`TauCeti.TemperleyLieb` and `PaperLib.Algebra.TemperleyLieb.Basic`.

## Main declarations

* `Papers.arxiv_2512_10400.loopWeight`: contractible-loop weight `-2 * cos(π β^2)`.
* `Papers.arxiv_2512_10400.tlLeftIncl`, `Papers.arxiv_2512_10400.tlRightIncl`: canonical
  leftmost and rightmost strand embeddings `TemperleyLieb R δ S →ₐ[R] TemperleyLieb R δ M`.
* `Papers.arxiv_2512_10400.leftProj`, `Papers.arxiv_2512_10400.rightProj`: left and right
  Jones–Wenzl boundary projectors on `S` boundary sites in an `M`-site chain, including
  centrality (`commute_jonesWenzl`, `commute_leftProj_tlLeftIncl`,
  `commute_rightProj_tlRightIncl`) and explicit `S = 3` formulas (`jonesWenzl_three`,
  `leftProj_three`, `rightProj_three`).
* `Papers.arxiv_2512_10400.evenProd`, `Papers.arxiv_2512_10400.oddProd`,
  `Papers.arxiv_2512_10400.freeTransferMatrix`,
  `Papers.arxiv_2512_10400.reflLeftTransferMatrix`,
  `Papers.arxiv_2512_10400.reflTwoBdyTransferMatrix`: Temperley–Lieb transfer matrices for
  free, one-sided reflecting, and two-sided reflecting boundary conditions on `2 * N` sites.
* `Papers.arxiv_2512_10400.hexCriticalWeight`,
  `Papers.arxiv_2512_10400.hexSpecialWeight`: hexagonal-lattice dilute-phase critical and
  special monomer weights `K_c < K_s`.
* `Papers.arxiv_2512_10400.pottsQ`, `Papers.arxiv_2512_10400.pottsTriangleEuler`,
  `Papers.arxiv_2512_10400.pottsTriangleLoopWeights`,
  `Papers.arxiv_2512_10400.pottsTriangleClusterWeights`: `Q = n^2` Potts cluster parameters,
  `S = 3` triangle Euler relation, loop/cluster weight correspondence, and coupling identities.

## Indexing convention

The source paper indexes generators on `2 * N` sites by `1, 2, ..., 2 * N - 1`, whereas
`TauCeti.TemperleyLieb R δ (2 * N)` indexes generators by `j : Fin (2 * N - 1)` (`0`-indexed).
Thus 1-indexed generator `e_i` corresponds to `e δ ⟨i - 1, _⟩` (`i = (j : ℕ) + 1`).

## Source correspondence

Items correspond to `diag_bdy.tex` (`Section 5`, lines 1475–1939):
* Lines 1487, 1492, 1910 (`\eqref{nwp}`): `loopWeight`, `loopWeight_dense_bounds`,
  `loopWeight_dilute_bounds`, `loopWeight_dilute_strict_bounds`, `loopWeight_of_sq_eq_two`.
* Lines 1497–1499 (`T_1`): `evenProd`, `oddProd`, `freeTransferMatrix`,
  `strandReflect_freeTransferMatrix`.
* Lines 1500–1505 (`T_S`, `P_S` central idempotent): `tlLeftIncl`, `leftProj`, `leftProj_one`,
  `leftProj_two`, `isIdempotentElem_leftProj`, `e_mul_leftProj_eq_zero`, `leftProj_mul_e_eq_zero`,
  `commute_leftProj_e_of_le`, `commute_jonesWenzl`, `commute_leftProj_tlLeftIncl`,
  `commute_rightProj_tlRightIncl`, `tlLeftIncl_eq_leftProj_of_e_mul_eq_zero`,
  `reflLeftTransferMatrix`, `reflLeftTransferMatrix_one`, `leftProj_mul_reflLeftTransferMatrix`,
  `commute_leftProj_evenProd_of_odd`, `commute_leftProj_oddProd_of_even`,
  `reflLeftTransferMatrix_mul_leftProj_ne_self_example`.
* Lines 1506–1511 (`\eqref{TS1S2}`, `T_{S_1, S_2}`, `P^{right}_{S_2}`): `tlRightIncl`, `rightProj`,
  `commute_leftProj_rightProj`, `reflTwoBdyTransferMatrix`, `reflTwoBdyTransferMatrix_one_right`,
  `leftProj_mul_reflTwoBdyTransferMatrix`, `rightProj_mul_reflTwoBdyTransferMatrix`,
  `strandReflect_reflTwoBdyTransferMatrix`.
* Lines 1517–1553 (`Q = n^2`, `\eqref{bulk-edge}` `\check{R}_i = 1 + e_i`): `pottsQ`, and bulk
  edge interactions `(1 + e_i)` in `evenProd`/`oddProd` of `T_{S,S}`.
* Lines 1721–1746 (`S = 3` boundary triangle Hamiltonian and coupling equations):
  `pottsTriangle_coupling_identities`, `pottsTriangle_boltzmann_eq_exp`.
* Lines 1827–1846 (Euler relation, `P^{left}_3`, `S = 3` loop/cluster weights):
  `jonesWenzl_three`, `leftProj_three`, `rightProj_three`, `pottsTriangleEuler`,
  `pottsTriangleLoopWeights`, `pottsTriangleClusterWeights`, `pottsTriangleEuler_clusterWeights_eq`,
  `pottsTriangleClusterWeights_eq_invEuler_loopWeights`, `pottsTriangle_coupling_identities`.
* Lines 1910–1913 (`K_c`, `K_s`): `hexCriticalWeight`, `hexSpecialWeight`,
  `hexCriticalWeight_pos`, `hexSpecialWeight_pos`, `hexCriticalWeight_lt_hexSpecialWeight`,
  `hexCriticalWeight_lt_hexSpecialWeight_dilute`, `hexCriticalWeight_lt_hexSpecialWeight_dense`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_10400

open Ring (inverse)
open TauCeti TauCeti.TemperleyLieb

/-! ### 1. Contractible-loop weight and dense / dilute parameter regimes -/

section LoopWeight

/-- Contractible-loop weight `-2 * Complex.cos (π * β ^ 2)` in terms of `β : ℂ`. -/
noncomputable def loopWeight (β : ℂ) : ℂ := -2 * Complex.cos (↑Real.pi * β ^ 2)

/-- Unapplied definitional equation for `loopWeight`. -/
theorem loopWeight_def : loopWeight = fun β ↦ -2 * Complex.cos (↑Real.pi * β ^ 2) := by rfl

/-- Pointwise evaluation of `loopWeight`. -/
@[simp] theorem loopWeight_apply (β : ℂ) :
    loopWeight β = -2 * Complex.cos (↑Real.pi * β ^ 2) := by rfl

/-- Negating `β` leaves `loopWeight` unchanged. -/
theorem loopWeight_neg (β : ℂ) : loopWeight (-β) = loopWeight β := by simp

/-- When `β ^ 2 = (x : ℂ)` for `x : ℝ`, `loopWeight β` equals `-2 * Real.cos (Real.pi * x)`
coerced to `ℂ`. -/
theorem loopWeight_eq_ofReal_of_sq_eq {β : ℂ} {x : ℝ} (hx : β ^ 2 = (x : ℂ)) :
    loopWeight β = ↑(-2 * Real.cos (Real.pi * x)) := by
  simp only [loopWeight_apply, hx]; norm_cast

/-- Real contractible-loop weight evaluated at `β : ℝ`. -/
theorem loopWeight_ofReal (β : ℝ) :
    loopWeight (β : ℂ) = ↑(-2 * Real.cos (Real.pi * β ^ 2)) :=
  loopWeight_eq_ofReal_of_sq_eq (by push_cast; rfl)

/-- In the dense phase `0 < β ^ 2 < 1` (`x = β ^ 2`), the loop weight lies in `(-2, 2)`. -/
theorem loopWeight_dense_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -2 < -2 * Real.cos (Real.pi * x) ∧ -2 * Real.cos (Real.pi * x) < 2 := by
  have hpi0 : 0 < Real.pi * x := mul_pos Real.pi_pos hx0
  have hpi1 : Real.pi * x < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hx1
  have hlt : Real.cos (Real.pi * x) < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos (Set.left_mem_Icc.2 Real.pi_pos.le) ⟨hpi0.le, hpi1.le⟩ hpi0
  have hgt : -1 < Real.cos (Real.pi * x) := by
    simpa [Real.cos_pi] using
      Real.strictAntiOn_cos ⟨hpi0.le, hpi1.le⟩ (Set.right_mem_Icc.2 Real.pi_pos.le) hpi1
  exact ⟨by linarith, by linarith⟩

/-- In the dilute phase `1 < β ^ 2 ≤ 2` (`x = β ^ 2`), the loop weight lies in `[-2, 2)`. -/
theorem loopWeight_dilute_bounds {x : ℝ} (hx1 : 1 < x) (hx2 : x ≤ 2) :
    -2 ≤ -2 * Real.cos (Real.pi * x) ∧ -2 * Real.cos (Real.pi * x) < 2 := by
  have hsub0 : 0 < Real.pi * x - Real.pi := by
    have : Real.pi < Real.pi * x := lt_mul_of_one_lt_right Real.pi_pos hx1; linarith
  have hsubpi : Real.pi * x - Real.pi ≤ Real.pi := by
    have : Real.pi * x ≤ Real.pi * 2 := mul_le_mul_of_nonneg_left hx2 Real.pi_pos.le; linarith
  have hlt : Real.cos (Real.pi * x - Real.pi) < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos (Set.left_mem_Icc.2 Real.pi_pos.le) ⟨hsub0.le, hsubpi⟩ hsub0
  have hcos_eq : Real.cos (Real.pi * x) = -Real.cos (Real.pi * x - Real.pi) := by
    rw [Real.cos_sub_pi, neg_neg]
  have hle1 : Real.cos (Real.pi * x) ≤ 1 := Real.cos_le_one _
  exact ⟨by linarith, by linarith⟩

/-- In the strict interior `1 < β ^ 2 < 2` of the dilute phase, the loop weight lies in `(-2, 2)`.
-/
theorem loopWeight_dilute_strict_bounds {x : ℝ} (hx1 : 1 < x) (hx2 : x < 2) :
    -2 < -2 * Real.cos (Real.pi * x) ∧ -2 * Real.cos (Real.pi * x) < 2 := by
  have hbd := loopWeight_dilute_bounds hx1 hx2.le
  have hsubpi : Real.pi * x - Real.pi < Real.pi := by
    have : Real.pi * x < Real.pi * 2 := mul_lt_mul_of_pos_left hx2 Real.pi_pos; linarith
  have hsub0 : 0 ≤ Real.pi * x - Real.pi := by
    have : Real.pi ≤ Real.pi * x := le_mul_of_one_le_right Real.pi_pos.le hx1.le; linarith
  have hgt : -1 < Real.cos (Real.pi * x - Real.pi) := by
    simpa [Real.cos_pi] using
      Real.strictAntiOn_cos ⟨hsub0, hsubpi.le⟩ (Set.right_mem_Icc.2 Real.pi_pos.le) hsubpi
  have hcos_eq : Real.cos (Real.pi * x) = -Real.cos (Real.pi * x - Real.pi) := by
    rw [Real.cos_sub_pi, neg_neg]
  exact ⟨by linarith, hbd.2⟩

/-- At the upper endpoint `β ^ 2 = 2` of the dilute phase, `loopWeight β = -2`. -/
theorem loopWeight_of_sq_eq_two {β : ℂ} (hβ : β ^ 2 = 2) : loopWeight β = -2 := by
  rw [loopWeight_eq_ofReal_of_sq_eq (β := β) (x := 2) (by simpa using hβ),
    mul_comm Real.pi 2, Real.cos_two_pi]
  norm_num

end LoopWeight

/-! ### 2. Left and right strand embeddings and Jones–Wenzl boundary projectors -/

section BoundaryProjectors

/-- Canonical leftmost strand embedding `TemperleyLieb R δ S →ₐ[R] TemperleyLieb R δ M` for
`S ≤ M`, mapping each generator `e δ i` (`i : Fin (S - 1)`) to `e δ ⟨i, _⟩`. -/
def tlLeftIncl {R : Type*} [CommSemiring R] (δ : R) (S M : ℕ) (hSM : S ≤ M) :
    TemperleyLieb R δ S →ₐ[R] TemperleyLieb R δ M :=
  lift (fun i : Fin (S - 1) ↦ e δ ⟨i, by omega⟩) (fun _ ↦ e_mul_self _)
    (fun hadj ↦ e_mul_e_mul_e (by simpa using hadj))
    (fun hdist ↦ (commute_e (by simpa using hdist)).eq)

/-- Unapplied definitional description of `tlLeftIncl`. -/
theorem tlLeftIncl_def {R : Type*} [CommSemiring R] (δ : R) (S M : ℕ) (hSM : S ≤ M) :
    tlLeftIncl δ S M hSM =
      lift (fun i : Fin (S - 1) ↦ e δ ⟨i, by omega⟩) (fun _ ↦ e_mul_self _)
        (fun hadj ↦ e_mul_e_mul_e (by simpa using hadj))
        (fun hdist ↦ (commute_e (by simpa using hdist)).eq) := by rfl

/-- `tlLeftIncl` maps each generator `e δ i` to `e δ ⟨i, _⟩`. -/
@[simp]
theorem tlLeftIncl_e {R : Type*} [CommSemiring R] (δ : R) (S M : ℕ) (hSM : S ≤ M)
    (i : Fin (S - 1)) : tlLeftIncl δ S M hSM (e δ i) = e δ ⟨i, by omega⟩ :=
  lift_e _ _ _ _ i

/-- `tlLeftIncl` preserves the canonical augmentation `aug`. -/
@[simp]
theorem aug_tlLeftIncl {R : Type*} [CommSemiring R] (δ : R) (S M : ℕ) (hSM : S ≤ M)
    (x : TemperleyLieb R δ S) : aug (tlLeftIncl δ S M hSM x) = aug x := by
  induction x using TemperleyLieb.induction <;> simp [*]

/-- `tlLeftIncl` on `M ≤ M` is the identity algebra map. -/
@[simp]
theorem tlLeftIncl_refl_apply {R : Type*} [CommSemiring R] (δ : R) (M : ℕ)
    (x : TemperleyLieb R δ M) : tlLeftIncl δ M M le_rfl x = x := by
  induction x using TemperleyLieb.induction <;> simp [*]

/-- Composing two leftmost embeddings yields the composite leftmost embedding. -/
theorem tlLeftIncl_tlLeftIncl {R : Type*} [CommSemiring R] (δ : R) {S₁ S₂ M : ℕ}
    (h₁ : S₁ ≤ S₂) (h₂ : S₂ ≤ M) (x : TemperleyLieb R δ S₁) :
    tlLeftIncl δ S₂ M h₂ (tlLeftIncl δ S₁ S₂ h₁ x) = tlLeftIncl δ S₁ M (h₁.trans h₂) x := by
  induction x using TemperleyLieb.induction <;> simp [*]

/-- One-step leftmost embedding `S + 1 ≤ S + 2` agrees with `strandIncl`. -/
theorem tlLeftIncl_succ_eq_strandIncl {R : Type*} [CommSemiring R] (δ : R) (S : ℕ)
    (x : TemperleyLieb R δ (S + 1)) :
    tlLeftIncl δ (S + 1) (S + 2) (Nat.le_succ _) x = strandIncl x := by
  induction x using TemperleyLieb.induction with
  | e _ => simp; rfl
  | algebraMap _ => simp
  | add _ _ hx hy => simp [hx, hy]
  | mul _ _ hx hy => simp [hx, hy]

/-- Canonical rightmost strand embedding `TemperleyLieb R δ S →ₐ[R] TemperleyLieb R δ M` for
`S ≤ M`, obtained by composing `tlLeftIncl` with horizontal strand reflection `strandReflect`. -/
def tlRightIncl {R : Type*} [CommSemiring R] (δ : R) (S M : ℕ) (hSM : S ≤ M) :
    TemperleyLieb R δ S →ₐ[R] TemperleyLieb R δ M :=
  (strandReflect R δ M).toAlgHom.comp (tlLeftIncl δ S M hSM)

/-- Unapplied definitional description of `tlRightIncl`. -/
theorem tlRightIncl_def {R : Type*} [CommSemiring R] (δ : R) (S M : ℕ) (hSM : S ≤ M) :
    tlRightIncl δ S M hSM = (strandReflect R δ M).toAlgHom.comp (tlLeftIncl δ S M hSM) := by rfl

/-- Pointwise evaluation of `tlRightIncl` as horizontal reflection of `tlLeftIncl`. -/
@[simp]
theorem tlRightIncl_apply {R : Type*} [CommSemiring R] (δ : R) (S M : ℕ) (hSM : S ≤ M)
    (x : TemperleyLieb R δ S) :
    tlRightIncl δ S M hSM x = strandReflect R δ M (tlLeftIncl δ S M hSM x) := by rfl

/-- `tlRightIncl` sends generator `e δ i` (`i : Fin (S - 1)`) to `e δ ⟨M - 2 - i, _⟩`. -/
theorem tlRightIncl_e {R : Type*} [CommSemiring R] (δ : R) (S M : ℕ) (hSM : S ≤ M)
    (i : Fin (S - 1)) :
    tlRightIncl δ S M hSM (e δ i) = e δ ⟨M - 2 - (i : ℕ), by omega⟩ := by
  simp only [tlRightIncl_apply, tlLeftIncl_e, strandReflect_e]
  congr 1; ext; simp [Fin.val_rev]; omega

/-- `tlRightIncl` preserves the canonical augmentation `aug`. -/
theorem aug_tlRightIncl {R : Type*} [CommSemiring R] (δ : R) (S M : ℕ) (hSM : S ≤ M)
    (x : TemperleyLieb R δ S) : aug (tlRightIncl δ S M hSM x) = aug x := by simp

/-- Any generator `e δ i` with `S ≤ (i : ℕ)` (`0`-indexed, 1-indexed `S + 1 ≤ i_paper`)
commutes with the entire leftmost subalgebra image `tlLeftIncl`. -/
theorem commute_tlLeftIncl_e_of_le {R : Type*} [CommSemiring R] (δ : R) {S M : ℕ}
    (hSM : S ≤ M) {i : Fin (M - 1)} (hSi : S ≤ (i : ℕ)) (x : TemperleyLieb R δ S) :
    Commute (tlLeftIncl δ S M hSM x) (e δ i) := by
  induction x using TemperleyLieb.induction with
  | e k => rw [tlLeftIncl_e]; exact commute_e (Or.inl (by simp; omega))
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r (e δ i)
  | add _ _ hx hy => rw [map_add]; exact hx.add_left hy
  | mul _ _ hx hy => rw [map_mul]; exact hx.mul_left hy

/-- Any generator `e δ i` with `(i : ℕ) + S + 2 ≤ M` (or `S ≤ 1`) commutes with the entire
rightmost subalgebra image `tlRightIncl`. -/
theorem commute_tlRightIncl_e {R : Type*} [CommSemiring R] (δ : R) {S M : ℕ}
    (hSM : S ≤ M) {i : Fin (M - 1)} (hiS : S ≤ 1 ∨ (i : ℕ) + S + 2 ≤ M)
    (x : TemperleyLieb R δ S) : Commute (tlRightIncl δ S M hSM x) (e δ i) := by
  induction x using TemperleyLieb.induction with
  | e k => rw [tlRightIncl_e]; exact commute_e (Or.inr (by simp; omega))
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r (e δ i)
  | add _ _ hx hy => rw [map_add]; exact hx.add_left hy
  | mul _ _ hx hy => rw [map_mul]; exact hx.mul_left hy

/-- Disjoint leftmost and rightmost subalgebras (`S₁ + S₂ ≤ M`) commute elementwise. -/
theorem commute_tlLeftIncl_tlRightIncl {R : Type*} [CommSemiring R] (δ : R) {S₁ S₂ M : ℕ}
    (h₁ : S₁ ≤ M) (h₂ : S₂ ≤ M) (hsum : S₁ + S₂ ≤ M)
    (x : TemperleyLieb R δ S₁) (y : TemperleyLieb R δ S₂) :
    Commute (tlLeftIncl δ S₁ M h₁ x) (tlRightIncl δ S₂ M h₂ y) := by
  induction y using TemperleyLieb.induction with
  | e k => rw [tlRightIncl_e]; exact commute_tlLeftIncl_e_of_le δ h₁ (by simp; omega) x
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
  | add _ _ hy₁ hy₂ => rw [map_add]; exact hy₁.add_right hy₂
  | mul _ _ hy₁ hy₂ => rw [map_mul]; exact hy₁.mul_right hy₂

/-- Left Jones–Wenzl boundary projector `P_S^{left}` on the first `S` sites of an `M`-site
chain. -/
noncomputable def leftProj {R : Type*} [CommRing R] (δ : R) (S M : ℕ) (hSM : S ≤ M) :
    TemperleyLieb R δ M := tlLeftIncl δ S M hSM (jonesWenzl δ S)

/-- Unapplied definitional description of `leftProj`. -/
theorem leftProj_def {R : Type*} [CommRing R] (δ : R) (S M : ℕ) (hSM : S ≤ M) :
    leftProj δ S M hSM = tlLeftIncl δ S M hSM (jonesWenzl δ S) := by rfl

/-- Right Jones–Wenzl boundary projector `P_S^{right}` on the last `S` sites of an `M`-site
chain. -/
noncomputable def rightProj {R : Type*} [CommRing R] (δ : R) (S M : ℕ) (hSM : S ≤ M) :
    TemperleyLieb R δ M := tlRightIncl δ S M hSM (jonesWenzl δ S)

/-- Unapplied definitional description of `rightProj`. -/
theorem rightProj_def {R : Type*} [CommRing R] (δ : R) (S M : ℕ) (hSM : S ≤ M) :
    rightProj δ S M hSM = tlRightIncl δ S M hSM (jonesWenzl δ S) := by rfl

/-- `rightProj` is the horizontal reflection of `leftProj`. -/
theorem rightProj_eq_strandReflect_leftProj {R : Type*} [CommRing R] (δ : R) (S M : ℕ)
    (hSM : S ≤ M) : rightProj δ S M hSM = strandReflect R δ M (leftProj δ S M hSM) := by rfl

/-- Horizontal reflection of `rightProj` recovers `leftProj`. -/
@[simp] theorem strandReflect_rightProj {R : Type*} [CommRing R] (δ : R) (S M : ℕ)
    (hSM : S ≤ M) : strandReflect R δ M (rightProj δ S M hSM) = leftProj δ S M hSM := by
  rw [rightProj_eq_strandReflect_leftProj, strandReflect_strandReflect]

/-- Horizontal reflection of `leftProj` is `rightProj`. -/
@[simp] theorem strandReflect_leftProj {R : Type*} [CommRing R] (δ : R) (S M : ℕ)
    (hSM : S ≤ M) : strandReflect R δ M (leftProj δ S M hSM) = rightProj δ S M hSM := by rfl

/-- On zero sites, `leftProj` is `1`. -/
@[simp] theorem leftProj_zero {R : Type*} [CommRing R] (δ : R) (M : ℕ) (h0M : 0 ≤ M) :
    leftProj δ 0 M h0M = 1 := by rw [leftProj_def, jonesWenzl_zero, map_one]

/-- On zero sites, `rightProj` is `1`. -/
@[simp] theorem rightProj_zero {R : Type*} [CommRing R] (δ : R) (M : ℕ) (h0M : 0 ≤ M) :
    rightProj δ 0 M h0M = 1 := by rw [rightProj_eq_strandReflect_leftProj, leftProj_zero, map_one]

/-- On `S = 1` site (corresponding to a free boundary), `leftProj` is `1`. -/
@[simp] theorem leftProj_one {R : Type*} [CommRing R] (δ : R) (M : ℕ) (h1M : 1 ≤ M) :
    leftProj δ 1 M h1M = 1 := by rw [leftProj_def, jonesWenzl_one, map_one]

/-- On `S = 1` site (corresponding to a free boundary), `rightProj` is `1`. -/
@[simp] theorem rightProj_one {R : Type*} [CommRing R] (δ : R) (M : ℕ) (h1M : 1 ≤ M) :
    rightProj δ 1 M h1M = 1 := by rw [rightProj_eq_strandReflect_leftProj, leftProj_one, map_one]

/-- On `S = 2` sites, `leftProj δ 2 M h = 1 - inverse δ • e δ ⟨0, _⟩`. -/
theorem leftProj_two {R : Type*} [CommRing R] (δ : R) (M : ℕ) (h2M : 2 ≤ M) :
    leftProj δ 2 M h2M = 1 - inverse δ • e δ ⟨0, by omega⟩ := by
  rw [leftProj_def, jonesWenzl_two, map_sub, map_smul, map_one, tlLeftIncl_e]; rfl

/-- On `S = 2` sites, `rightProj δ 2 M h = 1 - inverse δ • e δ ⟨M - 2, _⟩`. -/
theorem rightProj_two {R : Type*} [CommRing R] (δ : R) (M : ℕ) (h2M : 2 ≤ M) :
    rightProj δ 2 M h2M = 1 - inverse δ • e δ ⟨M - 2, by omega⟩ := by
  rw [rightProj_eq_strandReflect_leftProj, leftProj_two, map_sub, map_smul, map_one,
    strandReflect_e]
  have hrev : (⟨0, by omega⟩ : Fin (M - 1)).rev = ⟨M - 2, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  rw [hrev]

/-- Explicit `S = 3` Jones–Wenzl projector formula
`P_3 = 1 - δ / (δ² - 1) (e₁ + e₂) + 1 / (δ² - 1) (e₁ e₂ + e₂ e₁)` when `δ` and `δ ^ 2 - 1`
are units. -/
theorem jonesWenzl_three {R : Type*} [CommRing R] (δ : R) (h1 : IsUnit δ)
    (h2 : IsUnit (δ ^ 2 - 1)) :
    jonesWenzl δ 3 =
      1 - (δ * inverse (δ ^ 2 - 1)) • (e δ ⟨0, by decide⟩ + e δ ⟨1, by decide⟩) +
        inverse (δ ^ 2 - 1) •
          (e δ ⟨0, by decide⟩ * e δ ⟨1, by decide⟩ + e δ ⟨1, by decide⟩ * e δ ⟨0, by decide⟩) := by
  have hunit : ∀ k ∈ Finset.Icc 1 3, IsUnit (qInt R δ k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · simp [qInt_one]
    · simpa [qInt_two] using h1
    · simpa [qInt_three] using h2
  let e0 : TemperleyLieb R δ 3 := e δ ⟨0, by decide⟩
  let e1 : TemperleyLieb R δ 3 := e δ ⟨1, by decide⟩
  let P : TemperleyLieb R δ 3 :=
    1 - (δ * inverse (δ ^ 2 - 1)) • (e0 + e1) + inverse (δ ^ 2 - 1) • (e0 * e1 + e1 * e0)
  have haug : aug P = 1 := by simp [P, e0, e1]
  have hinv : (δ ^ 2 - 1) * inverse (δ ^ 2 - 1) = 1 := by
    rw [mul_comm, Ring.inverse_mul_cancel _ h2]
  have hc0 : (1 : R) - δ * inverse (δ ^ 2 - 1) * δ + inverse (δ ^ 2 - 1) = 0 := by
    linear_combination -hinv
  have hc1 : -(δ * inverse (δ ^ 2 - 1)) + inverse (δ ^ 2 - 1) * δ = 0 := by ring
  have he00 : e0 * e0 = δ • e0 := e_mul_self _
  have he11 : e1 * e1 = δ • e1 := e_mul_self _
  have he010 : e0 * e1 * e0 = e0 := e_mul_e_mul_e (Or.inl rfl)
  have he101 : e1 * e0 * e1 = e1 := e_mul_e_mul_e (Or.inr rfl)
  have hmul : ∀ i : Fin 2, e δ i * P = 0 := by
    intro i
    fin_cases i
    · calc
        e0 * P
            = (1 - δ * inverse (δ ^ 2 - 1) * δ + inverse (δ ^ 2 - 1)) • e0 +
                (-(δ * inverse (δ ^ 2 - 1)) + inverse (δ ^ 2 - 1) * δ) • (e0 * e1) := by
              simp only [P, mul_add, mul_sub, mul_one, mul_smul_comm, smul_add, smul_smul,
                ← mul_assoc, he00, he010, smul_mul_assoc]
              module
        _ = 0 := by rw [hc0, hc1, zero_smul, zero_smul, add_zero]
    · calc
        e1 * P
            = (1 - δ * inverse (δ ^ 2 - 1) * δ + inverse (δ ^ 2 - 1)) • e1 +
                (-(δ * inverse (δ ^ 2 - 1)) + inverse (δ ^ 2 - 1) * δ) • (e1 * e0) := by
              simp only [P, mul_add, mul_sub, mul_one, mul_smul_comm, smul_add, smul_smul,
                ← mul_assoc, he11, he101, smul_mul_assoc]
              module
        _ = 0 := by rw [hc0, hc1, zero_smul, zero_smul, add_zero]
  exact (eq_jonesWenzl_of_e_mul_eq_zero hunit haug hmul).symm

/-- On `S = 3` sites, `leftProj δ 3 M h3M` expands explicitly when `δ` and `δ ^ 2 - 1` are
units. -/
theorem leftProj_three {R : Type*} [CommRing R] (δ : R) (M : ℕ) (h3M : 3 ≤ M)
    (h1 : IsUnit δ) (h2 : IsUnit (δ ^ 2 - 1)) :
    leftProj δ 3 M h3M =
      1 - (δ * inverse (δ ^ 2 - 1)) • (e δ ⟨0, by omega⟩ + e δ ⟨1, by omega⟩) +
        inverse (δ ^ 2 - 1) •
          (e δ ⟨0, by omega⟩ * e δ ⟨1, by omega⟩ + e δ ⟨1, by omega⟩ * e δ ⟨0, by omega⟩) := by
  rw [leftProj_def, jonesWenzl_three δ h1 h2]
  simp only [map_add, map_sub, map_smul, map_mul, map_one, tlLeftIncl_e]

/-- On `S = 3` sites, `rightProj δ 3 M h3M` expands explicitly on the rightmost two bonds when
`δ` and `δ ^ 2 - 1` are units. -/
theorem rightProj_three {R : Type*} [CommRing R] (δ : R) (M : ℕ) (h3M : 3 ≤ M)
    (h1 : IsUnit δ) (h2 : IsUnit (δ ^ 2 - 1)) :
    rightProj δ 3 M h3M =
      1 - (δ * inverse (δ ^ 2 - 1)) • (e δ ⟨M - 2, by omega⟩ + e δ ⟨M - 3, by omega⟩) +
        inverse (δ ^ 2 - 1) •
          (e δ ⟨M - 2, by omega⟩ * e δ ⟨M - 3, by omega⟩ +
            e δ ⟨M - 3, by omega⟩ * e δ ⟨M - 2, by omega⟩) := by
  rw [rightProj_eq_strandReflect_leftProj, leftProj_three δ M h3M h1 h2]
  simp only [map_add, map_sub, map_smul, map_mul, map_one, strandReflect_e]
  have hrev0 : (⟨0, by omega⟩ : Fin (M - 1)).rev = ⟨M - 2, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  have hrev1 : (⟨1, by omega⟩ : Fin (M - 1)).rev = ⟨M - 3, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  rw [hrev0, hrev1]

/-- `leftProj` has augmentation `1`. -/
@[simp] theorem aug_leftProj {R : Type*} [CommRing R] (δ : R) (S M : ℕ) (hSM : S ≤ M) :
    aug (leftProj δ S M hSM) = 1 := by rw [leftProj_def, aug_tlLeftIncl, aug_jonesWenzl]

/-- `rightProj` has augmentation `1`. -/
@[simp] theorem aug_rightProj {R : Type*} [CommRing R] (δ : R) (S M : ℕ) (hSM : S ≤ M) :
    aug (rightProj δ S M hSM) = 1 := by rw [rightProj_def, aug_tlRightIncl, aug_jonesWenzl]

/-- `leftProj` is idempotent whenever `[1]_δ, ..., [S]_δ` are units in `R`. -/
theorem isIdempotentElem_leftProj {R : Type*} [CommRing R] (δ : R) {S M : ℕ} (hSM : S ≤ M)
    (hunit : ∀ k ∈ Finset.Icc 1 S, IsUnit (qInt R δ k)) :
    IsIdempotentElem (leftProj δ S M hSM) :=
  (isIdempotentElem_jonesWenzl hunit).map (tlLeftIncl δ S M hSM)

/-- `rightProj` is idempotent whenever `[1]_δ, ..., [S]_δ` are units in `R`. -/
theorem isIdempotentElem_rightProj {R : Type*} [CommRing R] (δ : R) {S M : ℕ} (hSM : S ≤ M)
    (hunit : ∀ k ∈ Finset.Icc 1 S, IsUnit (qInt R δ k)) :
    IsIdempotentElem (rightProj δ S M hSM) :=
  (isIdempotentElem_leftProj δ hSM hunit).map (strandReflect R δ M)

/-- Left multiplication of `e δ i` (`0`-indexed `i < S - 1`, 1-indexed `1 ≤ i_paper ≤ S - 1`)
with `leftProj δ S M h` vanishes when `[1]_δ, ..., [S]_δ` are units. -/
theorem e_mul_leftProj_eq_zero {R : Type*} [CommRing R] (δ : R) {S M : ℕ} (hSM : S ≤ M)
    (hunit : ∀ k ∈ Finset.Icc 1 S, IsUnit (qInt R δ k)) {i : Fin (M - 1)}
    (hi : (i : ℕ) < S - 1) : e δ i * leftProj δ S M hSM = 0 := by
  have hi' : e δ i = tlLeftIncl δ S M hSM (e δ ⟨i, hi⟩) := by rw [tlLeftIncl_e]
  rw [hi', leftProj_def, ← map_mul, e_mul_jonesWenzl hunit ⟨i, hi⟩, map_zero]

/-- Right multiplication of `leftProj δ S M h` with `e δ i` (`0`-indexed `i < S - 1`) vanishes
when `[1]_δ, ..., [S]_δ` are units. -/
theorem leftProj_mul_e_eq_zero {R : Type*} [CommRing R] (δ : R) {S M : ℕ} (hSM : S ≤ M)
    (hunit : ∀ k ∈ Finset.Icc 1 S, IsUnit (qInt R δ k)) {i : Fin (M - 1)}
    (hi : (i : ℕ) < S - 1) : leftProj δ S M hSM * e δ i = 0 := by
  have hi' : e δ i = tlLeftIncl δ S M hSM (e δ ⟨i, hi⟩) := by rw [tlLeftIncl_e]
  rw [hi', leftProj_def, ← map_mul, jonesWenzl_mul_e hunit ⟨i, hi⟩, map_zero]

/-- Left multiplication of `e δ i` (`0`-indexed `M - S ≤ i`) with `rightProj δ S M h` vanishes
when `[1]_δ, ..., [S]_δ` are units. -/
theorem e_mul_rightProj_eq_zero {R : Type*} [CommRing R] (δ : R) {S M : ℕ} (hSM : S ≤ M)
    (hunit : ∀ k ∈ Finset.Icc 1 S, IsUnit (qInt R δ k)) {i : Fin (M - 1)}
    (hi : M - S ≤ (i : ℕ)) : e δ i * rightProj δ S M hSM = 0 := by
  have hrev : (i.rev : ℕ) < S - 1 := by have := i.isLt; simp [Fin.val_rev]; omega
  rw [show e δ i = strandReflect R δ M (e δ i.rev) by simp, rightProj_eq_strandReflect_leftProj,
    ← map_mul, e_mul_leftProj_eq_zero δ hSM hunit hrev, map_zero]

/-- Right multiplication of `rightProj δ S M h` with `e δ i` (`0`-indexed `M - S ≤ i`) vanishes
when `[1]_δ, ..., [S]_δ` are units. -/
theorem rightProj_mul_e_eq_zero {R : Type*} [CommRing R] (δ : R) {S M : ℕ} (hSM : S ≤ M)
    (hunit : ∀ k ∈ Finset.Icc 1 S, IsUnit (qInt R δ k)) {i : Fin (M - 1)}
    (hi : M - S ≤ (i : ℕ)) : rightProj δ S M hSM * e δ i = 0 := by
  have hrev : (i.rev : ℕ) < S - 1 := by have := i.isLt; simp [Fin.val_rev]; omega
  rw [show e δ i = strandReflect R δ M (e δ i.rev) by simp, rightProj_eq_strandReflect_leftProj,
    ← map_mul, leftProj_mul_e_eq_zero δ hSM hunit hrev, map_zero]

/-- `leftProj δ S M h` commutes with `e δ i` having `0`-indexed `S ≤ (i : ℕ)` (1-indexed
`S + 1 ≤ i_paper`). -/
theorem commute_leftProj_e_of_le {R : Type*} [CommRing R] (δ : R) {S M : ℕ} (hSM : S ≤ M)
    {i : Fin (M - 1)} (hSi : S ≤ (i : ℕ)) : Commute (leftProj δ S M hSM) (e δ i) :=
  commute_tlLeftIncl_e_of_le δ hSM hSi (jonesWenzl δ S)

/-- `rightProj δ S M h` commutes with `e δ i` having `S ≤ 1` or `(i : ℕ) + S + 2 ≤ M`. -/
theorem commute_rightProj_e {R : Type*} [CommRing R] (δ : R) {S M : ℕ} (hSM : S ≤ M)
    {i : Fin (M - 1)} (hiS : S ≤ 1 ∨ (i : ℕ) + S + 2 ≤ M) :
    Commute (rightProj δ S M hSM) (e δ i) :=
  commute_tlRightIncl_e δ hSM hiS (jonesWenzl δ S)

/-- Left and right Jones–Wenzl projectors commute whenever `S₁ + S₂ ≤ M`. -/
theorem commute_leftProj_rightProj {R : Type*} [CommRing R] (δ : R) {S₁ S₂ M : ℕ}
    (h₁ : S₁ ≤ M) (h₂ : S₂ ≤ M) (hsum : S₁ + S₂ ≤ M) :
    Commute (leftProj δ S₁ M h₁) (rightProj δ S₂ M h₂) :=
  commute_tlLeftIncl_tlRightIncl δ h₁ h₂ hsum (jonesWenzl δ S₁) (jonesWenzl δ S₂)

/-- `jonesWenzl δ S` is central in `TemperleyLieb R δ S` whenever `[1]_δ, ..., [S]_δ` are
units. -/
theorem commute_jonesWenzl {R : Type*} [CommRing R] (δ : R) {S : ℕ}
    (hunit : ∀ k ∈ Finset.Icc 1 S, IsUnit (qInt R δ k)) (x : TemperleyLieb R δ S) :
    Commute (jonesWenzl δ S) x :=
  (jonesWenzl_mul hunit x).trans (mul_jonesWenzl hunit x).symm

/-- `leftProj δ S M hSM` commutes with the entire embedded subalgebra `tlLeftIncl δ S M hSM`
whenever `[1]_δ, ..., [S]_δ` are units. -/
theorem commute_leftProj_tlLeftIncl {R : Type*} [CommRing R] (δ : R) {S M : ℕ} (hSM : S ≤ M)
    (hunit : ∀ k ∈ Finset.Icc 1 S, IsUnit (qInt R δ k)) (x : TemperleyLieb R δ S) :
    Commute (leftProj δ S M hSM) (tlLeftIncl δ S M hSM x) :=
  (commute_jonesWenzl δ hunit x).map (tlLeftIncl δ S M hSM)

/-- `rightProj δ S M hSM` commutes with the entire embedded subalgebra `tlRightIncl δ S M hSM`
whenever `[1]_δ, ..., [S]_δ` are units. -/
theorem commute_rightProj_tlRightIncl {R : Type*} [CommRing R] (δ : R) {S M : ℕ} (hSM : S ≤ M)
    (hunit : ∀ k ∈ Finset.Icc 1 S, IsUnit (qInt R δ k)) (x : TemperleyLieb R δ S) :
    Commute (rightProj δ S M hSM) (tlRightIncl δ S M hSM x) :=
  (commute_jonesWenzl δ hunit x).map (tlRightIncl δ S M hSM)

/-- Characterization of `P_S` inside the leftmost subalgebra: any element `x` on `S` sites
satisfying `aug x = 1` and `e_i * tlLeftIncl x = 0` for all `i < S - 1` embeds to `leftProj` when
`[1]_δ, ..., [S]_δ` are units. -/
theorem tlLeftIncl_eq_leftProj_of_e_mul_eq_zero {R : Type*} [CommRing R] (δ : R) {S M : ℕ}
    (hSM : S ≤ M) (hunit : ∀ k ∈ Finset.Icc 1 S, IsUnit (qInt R δ k))
    {x : TemperleyLieb R δ S} (hx : aug x = 1)
    (hxe : ∀ i : Fin (M - 1), (i : ℕ) < S - 1 → e δ i * tlLeftIncl δ S M hSM x = 0) :
    tlLeftIncl δ S M hSM x = leftProj δ S M hSM := by
  have hmul_left : ∀ y : TemperleyLieb R δ S,
      tlLeftIncl δ S M hSM y * tlLeftIncl δ S M hSM x = aug y • tlLeftIncl δ S M hSM x := by
    intro y
    induction y using TemperleyLieb.induction with
    | e k => rw [tlLeftIncl_e, aug_e, zero_smul]; exact hxe ⟨k, by omega⟩ k.isLt
    | algebraMap r => simp [AlgHom.commutes, Algebra.smul_def]
    | add _ _ hy₁ hy₂ => simp [map_add, add_mul, add_smul, hy₁, hy₂]
    | mul _ _ hy₁ hy₂ =>
      simp only [map_mul, mul_assoc, hy₂, mul_smul_comm, hy₁, smul_smul, mul_comm]
  have h1 := hmul_left (jonesWenzl δ S)
  rw [aug_jonesWenzl, one_smul, ← leftProj_def] at h1
  have h2 : leftProj δ S M hSM * tlLeftIncl δ S M hSM x = leftProj δ S M hSM := by
    rw [leftProj_def, ← map_mul, jonesWenzl_mul hunit, hx, one_smul]
  exact h1.symm.trans h2

end BoundaryProjectors

/-! ### 3. Transfer matrices for free and reflecting boundary conditions -/

section TransferMatrices

private def tlSiteFactor {R : Type*} [CommSemiring R] (δ : R) (M i : ℕ) :
    TemperleyLieb R δ M :=
  if h : 1 ≤ i ∧ i < M then 1 + e δ ⟨i - 1, by omega⟩ else 1

private theorem tlSiteFactor_of_mem {R : Type*} [CommSemiring R] (δ : R) {M i : ℕ}
    (hi : 1 ≤ i ∧ i < M) : tlSiteFactor δ M i = 1 + e δ ⟨i - 1, by omega⟩ := by
  unfold tlSiteFactor; split_ifs; rfl

private theorem tlSiteFactor_of_not_mem {R : Type*} [CommSemiring R] (δ : R) {M i : ℕ}
    (hi : ¬(1 ≤ i ∧ i < M)) : tlSiteFactor δ M i = 1 := by
  unfold tlSiteFactor; split_ifs; rfl

private theorem commute_tlSiteFactor_of_parity {R : Type*} [CommSemiring R] (δ : R)
    (M : ℕ) {i j : ℕ} (hpar : i % 2 = j % 2) :
    Commute (tlSiteFactor δ M i) (tlSiteFactor δ M j) := by
  by_cases hi : 1 ≤ i ∧ i < M
  · by_cases hj : 1 ≤ j ∧ j < M
    · rw [tlSiteFactor_of_mem δ hi, tlSiteFactor_of_mem δ hj]
      by_cases hij : i = j
      · subst hij; exact Commute.refl _
      · have hdist : (i - 1) + 2 ≤ j - 1 ∨ (j - 1) + 2 ≤ i - 1 := by omega
        exact (Commute.one_left _).add_left
          ((Commute.one_right _).add_right (commute_e (by simpa using hdist)))
    · rw [tlSiteFactor_of_not_mem δ hj]; exact Commute.one_right _
  · rw [tlSiteFactor_of_not_mem δ hi]; exact Commute.one_left _

private theorem parity_pairwise {R : Type*} [CommSemiring R] (δ : R) (M a b r : ℕ) :
    (((Finset.Icc a b).filter fun i ↦ i % 2 = r ∧ 1 ≤ i ∧ i < M) : Set ℕ).Pairwise
      (Function.onFun Commute (tlSiteFactor δ M)) := by
  intro i hi j hj _
  simp only [Finset.mem_coe, Finset.mem_filter] at hi hj
  exact commute_tlSiteFactor_of_parity δ M (hi.2.1.trans hj.2.1.symm)

private def parityProd {R : Type*} [CommSemiring R] (δ : R) (M a b r : ℕ) :
    TemperleyLieb R δ M :=
  ((Finset.Icc a b).filter fun i ↦ i % 2 = r ∧ 1 ≤ i ∧ i < M).noncommProd
    (tlSiteFactor δ M) (parity_pairwise δ M a b r)

/-- Product `∏ (1 + e_i)` over even 1-indexed generator labels `i ∈ [a, b]` with `1 ≤ i < M`,
where `e_i` denotes the `0`-indexed generator `e δ ⟨i - 1, _⟩`. -/
def evenProd {R : Type*} [CommSemiring R] (δ : R) (M a b : ℕ) : TemperleyLieb R δ M :=
  parityProd δ M a b 0

/-- Product `∏ (1 + e_i)` over odd 1-indexed generator labels `i ∈ [a, b]` with `1 ≤ i < M`,
where `e_i` denotes the `0`-indexed generator `e δ ⟨i - 1, _⟩`. -/
def oddProd {R : Type*} [CommSemiring R] (δ : R) (M a b : ℕ) : TemperleyLieb R δ M :=
  parityProd δ M a b 1

private theorem noncommProd_bij_id {R : Type*} [CommSemiring R] {δ : R} {M : ℕ}
    (s t : Finset ℕ) (g : ℕ → TemperleyLieb R δ M) (ι : ℕ → ℕ)
    (hcomm₁ : (s : Set ℕ).Pairwise (Function.onFun Commute fun a ↦ g (ι a)))
    (hcomm₂ : (t : Set ℕ).Pairwise (Function.onFun Commute g))
    (hi : ∀ a ∈ s, ι a ∈ t) (h_inj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, ι a₁ = ι a₂ → a₁ = a₂)
    (h_surj : ∀ b ∈ t, ∃ a ∈ s, ι a = b) :
    s.noncommProd (fun a ↦ g (ι a)) hcomm₁ = t.noncommProd g hcomm₂ := by
  classical
  induction s using Finset.cons_induction generalizing t with
  | empty =>
    have ht : t = ∅ := by
      ext b; simp only [Finset.notMem_empty]
      exact ⟨fun hb ↦ by obtain ⟨a, ha, -⟩ := h_surj b hb; exact Finset.notMem_empty a ha,
        False.elim⟩
    subst ht; exact Finset.noncommProd_empty _ _
  | cons a s ha_not ih =>
    have ha_mem : a ∈ Finset.cons a s ha_not := Finset.mem_cons_self _ _
    have hb0 : ι a ∈ t := hi a ha_mem
    rw [Finset.noncommProd_cons, ← Finset.mul_noncommProd_erase t hb0 g hcomm₂]
    refine congrArg (_ * ·) (ih (t.erase (ι a))
      (hcomm₁.mono (Finset.coe_subset.2 (Finset.subset_cons _)))
      (hcomm₂.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
      (fun x hx ↦ Finset.mem_erase.2 ⟨fun heq ↦ ha_not (by
        have := h_inj x (Finset.mem_cons_of_mem hx) a ha_mem heq; subst this; exact hx),
        hi x (Finset.mem_cons_of_mem hx)⟩)
      (fun x₁ hx₁ x₂ hx₂ ↦ h_inj x₁ (Finset.mem_cons_of_mem hx₁) x₂ (Finset.mem_cons_of_mem hx₂))
      (fun b hb ↦ by
        obtain ⟨hb_ne, hb_t⟩ := Finset.mem_erase.1 hb
        obtain ⟨x, hx, rfl⟩ := h_surj b hb_t
        rcases Finset.mem_cons.1 hx with rfl | hx'
        · exact absurd rfl hb_ne
        · exact ⟨x, hx', rfl⟩))

private theorem parityProd_eq_one_of_lt {R : Type*} [CommSemiring R] (δ : R) (M a b r : ℕ)
    (hab : b < a) : parityProd δ M a b r = 1 := by
  have h : (Finset.Icc a b).filter (fun i ↦ i % 2 = r ∧ 1 ≤ i ∧ i < M) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [parityProd]
  exact (Finset.noncommProd_congr h (fun _ _ ↦ rfl) _).trans (Finset.noncommProd_empty _ _)

private theorem parityProd_step_two {R : Type*} [CommSemiring R] (δ : R) {M a b r : ℕ}
    (hab : a ≤ b) (hpar : a % 2 = r) (ha1 : 1 ≤ a) (haM : a < M) :
    parityProd δ M a b r = (1 + e δ ⟨a - 1, by omega⟩) * parityProd δ M (a + 2) b r := by
  classical
  let s := (Finset.Icc a b).filter fun i ↦ i % 2 = r ∧ 1 ≤ i ∧ i < M
  let s' := (Finset.Icc (a + 2) b).filter fun i ↦ i % 2 = r ∧ 1 ≤ i ∧ i < M
  have hs : s = insert a s' := by
    ext i; simp only [s, s', Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]; omega
  have ha_not : a ∉ s' := by simp [s']
  rw [parityProd, parityProd]
  refine (Finset.noncommProd_congr hs (fun _ _ ↦ rfl) (parity_pairwise δ M a b r)).trans ?_
  refine (Finset.noncommProd_insert_of_notMem s' a (tlSiteFactor δ M) _ ha_not).trans ?_
  rw [tlSiteFactor_of_mem δ ⟨ha1, haM⟩]

private theorem parityProd_step_skip {R : Type*} [CommSemiring R] (δ : R) {M a b r : ℕ}
    (hne : a % 2 ≠ r) : parityProd δ M a b r = parityProd δ M (a + 1) b r := by
  have hs : (Finset.Icc a b).filter (fun i ↦ i % 2 = r ∧ 1 ≤ i ∧ i < M) =
      (Finset.Icc (a + 1) b).filter (fun i ↦ i % 2 = r ∧ 1 ≤ i ∧ i < M) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, hr, h3, h4⟩ ↦ ⟨⟨by obtain rfl | hlt := eq_or_lt_of_le h1 <;> omega, h2⟩,
      hr, h3, h4⟩, fun ⟨⟨h1, h2⟩, hr, h3, h4⟩ ↦ ⟨⟨by omega, h2⟩, hr, h3, h4⟩⟩
  rw [parityProd, parityProd]
  exact Finset.noncommProd_congr hs (fun _ _ ↦ rfl) _

/-- Skipping an odd lower endpoint in `evenProd δ M a b`. -/
theorem evenProd_step_odd {R : Type*} [CommSemiring R] (δ : R) {M a b : ℕ}
    (hodd : a % 2 = 1) : evenProd δ M a b = evenProd δ M (a + 1) b :=
  parityProd_step_skip δ (by omega)

/-- Skipping an even lower endpoint in `oddProd δ M a b`. -/
theorem oddProd_step_even {R : Type*} [CommSemiring R] (δ : R) {M a b : ℕ}
    (heven : a % 2 = 0) : oddProd δ M a b = oddProd δ M (a + 1) b :=
  parityProd_step_skip δ (by omega)

/-- `evenProd` equals `1` when `b < a`. -/
theorem evenProd_eq_one_of_lt {R : Type*} [CommSemiring R] (δ : R) (M : ℕ) {a b : ℕ}
    (hab : b < a) : evenProd δ M a b = 1 :=
  parityProd_eq_one_of_lt δ M a b 0 hab

/-- `oddProd` equals `1` when `b < a`. -/
theorem oddProd_eq_one_of_lt {R : Type*} [CommSemiring R] (δ : R) (M : ℕ) {a b : ℕ}
    (hab : b < a) : oddProd δ M a b = 1 :=
  parityProd_eq_one_of_lt δ M a b 1 hab

/-- Splitting off the first even factor `a` from `evenProd δ M a b`. -/
theorem evenProd_step_two {R : Type*} [CommSemiring R] (δ : R) {M a b : ℕ}
    (hab : a ≤ b) (heven : a % 2 = 0) (ha1 : 1 ≤ a) (haM : a < M) :
    evenProd δ M a b = (1 + e δ ⟨a - 1, by omega⟩) * evenProd δ M (a + 2) b :=
  parityProd_step_two δ hab heven ha1 haM

/-- Splitting off the first odd factor `a` from `oddProd δ M a b`. -/
theorem oddProd_step_two {R : Type*} [CommSemiring R] (δ : R) {M a b : ℕ}
    (hab : a ≤ b) (hodd : a % 2 = 1) (haM : a < M) :
    oddProd δ M a b = (1 + e δ ⟨a - 1, by omega⟩) * oddProd δ M (a + 2) b :=
  parityProd_step_two δ hab hodd (by omega) haM

private theorem commute_tlLeftIncl_parityProd_of_le {R : Type*} [CommSemiring R] (δ : R)
    {S M a b r : ℕ} (hSM : S ≤ M) (hSa : S + 1 ≤ a) (x : TemperleyLieb R δ S) :
    Commute (tlLeftIncl δ S M hSM x) (parityProd δ M a b r) := by
  refine Finset.noncommProd_commute _ _ _ _ fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi
  rw [tlSiteFactor_of_mem δ ⟨hi.2.2.1, hi.2.2.2⟩]
  exact (Commute.one_right _).add_right (commute_tlLeftIncl_e_of_le δ hSM (by simp; omega) x)

/-- Every element in `tlLeftIncl` on `S` sites commutes with `evenProd δ M a b` if `S + 1 ≤ a`. -/
theorem commute_tlLeftIncl_evenProd_of_le {R : Type*} [CommSemiring R] (δ : R) {S M a b : ℕ}
    (hSM : S ≤ M) (hSa : S + 1 ≤ a) (x : TemperleyLieb R δ S) :
    Commute (tlLeftIncl δ S M hSM x) (evenProd δ M a b) :=
  commute_tlLeftIncl_parityProd_of_le δ hSM hSa x

/-- Every element in `tlLeftIncl` on `S` sites commutes with `oddProd δ M a b` if `S + 1 ≤ a`. -/
theorem commute_tlLeftIncl_oddProd_of_le {R : Type*} [CommSemiring R] (δ : R) {S M a b : ℕ}
    (hSM : S ≤ M) (hSa : S + 1 ≤ a) (x : TemperleyLieb R δ S) :
    Commute (tlLeftIncl δ S M hSM x) (oddProd δ M a b) :=
  commute_tlLeftIncl_parityProd_of_le δ hSM hSa x

/-- `leftProj δ S M h` commutes with `evenProd δ M a b` when `S + 1 ≤ a`. -/
theorem commute_leftProj_evenProd_of_le {R : Type*} [CommRing R] (δ : R) {S M a b : ℕ}
    (hSM : S ≤ M) (hSa : S + 1 ≤ a) : Commute (leftProj δ S M hSM) (evenProd δ M a b) :=
  commute_tlLeftIncl_evenProd_of_le δ hSM hSa (jonesWenzl δ S)

/-- `leftProj δ S M h` commutes with `oddProd δ M a b` when `S + 1 ≤ a`. -/
theorem commute_leftProj_oddProd_of_le {R : Type*} [CommRing R] (δ : R) {S M a b : ℕ}
    (hSM : S ≤ M) (hSa : S + 1 ≤ a) : Commute (leftProj δ S M hSM) (oddProd δ M a b) :=
  commute_tlLeftIncl_oddProd_of_le δ hSM hSa (jonesWenzl δ S)

private theorem commute_rightProj_parityProd_of_le {R : Type*} [CommRing R] (δ : R)
    {S M a b r : ℕ} (hSM : S ≤ M) (hbS : S ≤ 1 ∨ b + S + 1 ≤ M) :
    Commute (rightProj δ S M hSM) (parityProd δ M a b r) := by
  refine Finset.noncommProd_commute _ _ _ _ fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi
  rw [tlSiteFactor_of_mem δ ⟨hi.2.2.1, hi.2.2.2⟩]
  refine (Commute.one_right _).add_right (commute_rightProj_e δ hSM ?_)
  rcases hbS with hS1 | hbd
  · exact Or.inl hS1
  · exact Or.inr (by simp; omega)

/-- `rightProj δ S M h` commutes with `evenProd δ M a b` when `S ≤ 1` or `b + S + 1 ≤ M`. -/
theorem commute_rightProj_evenProd_of_le {R : Type*} [CommRing R] (δ : R) {S M a b : ℕ}
    (hSM : S ≤ M) (hbS : S ≤ 1 ∨ b + S + 1 ≤ M) :
    Commute (rightProj δ S M hSM) (evenProd δ M a b) :=
  commute_rightProj_parityProd_of_le δ hSM hbS

/-- `rightProj δ S M h` commutes with `oddProd δ M a b` when `S ≤ 1` or `b + S + 1 ≤ M`. -/
theorem commute_rightProj_oddProd_of_le {R : Type*} [CommRing R] (δ : R) {S M a b : ℕ}
    (hSM : S ≤ M) (hbS : S ≤ 1 ∨ b + S + 1 ≤ M) :
    Commute (rightProj δ S M hSM) (oddProd δ M a b) :=
  commute_rightProj_parityProd_of_le δ hSM hbS

/-- Free-boundary transfer matrix `T_1` on `2 * N` sites:
`∏_{i even, 2 ≤ i ≤ 2N-2} (1 + e_i) * ∏_{i odd, 1 ≤ i ≤ 2N-1} (1 + e_i)`. -/
def freeTransferMatrix {R : Type*} [CommSemiring R] (δ : R) (N : ℕ) :
    TemperleyLieb R δ (2 * N) :=
  evenProd δ (2 * N) 2 (2 * N - 2) * oddProd δ (2 * N) 1 (2 * N - 1)

/-- Unapplied definitional description of `freeTransferMatrix`. -/
theorem freeTransferMatrix_def {R : Type*} [CommSemiring R] (δ : R) (N : ℕ) :
    freeTransferMatrix δ N =
      evenProd δ (2 * N) 2 (2 * N - 2) * oddProd δ (2 * N) 1 (2 * N - 1) := by rfl

/-- One-sided reflecting transfer matrix `T_S` on `2 * N` sites with left boundary parameter `S`. -/
noncomputable def reflLeftTransferMatrix {R : Type*} [CommRing R] (δ : R) (S N : ℕ)
    (hSN : S ≤ 2 * N) : TemperleyLieb R δ (2 * N) :=
  leftProj δ S (2 * N) hSN * evenProd δ (2 * N) (2 * ((S + 1) / 2)) (2 * N - 2) *
    oddProd δ (2 * N) (1 + 2 * (S / 2)) (2 * N - 1)

/-- Unapplied definitional description of `reflLeftTransferMatrix`. -/
theorem reflLeftTransferMatrix_def {R : Type*} [CommRing R] (δ : R) (S N : ℕ)
    (hSN : S ≤ 2 * N) :
    reflLeftTransferMatrix δ S N hSN =
      leftProj δ S (2 * N) hSN * evenProd δ (2 * N) (2 * ((S + 1) / 2)) (2 * N - 2) *
        oddProd δ (2 * N) (1 + 2 * (S / 2)) (2 * N - 1) := by rfl

/-- Two-sided reflecting transfer matrix `T_{S₁, S₂}` on `2 * N` sites with left boundary `S₁`
and right boundary `S₂`. -/
noncomputable def reflTwoBdyTransferMatrix {R : Type*} [CommRing R] (δ : R) (S₁ S₂ N : ℕ)
    (h₁ : S₁ ≤ 2 * N) (h₂ : S₂ ≤ 2 * N) : TemperleyLieb R δ (2 * N) :=
  leftProj δ S₁ (2 * N) h₁ * rightProj δ S₂ (2 * N) h₂ *
    evenProd δ (2 * N) (2 * ((S₁ + 1) / 2)) (2 * N - 2 * ((S₂ + 1) / 2)) *
    oddProd δ (2 * N) (1 + 2 * (S₁ / 2)) (2 * N - 1 - 2 * (S₂ / 2))

/-- Unapplied definitional description of `reflTwoBdyTransferMatrix`. -/
theorem reflTwoBdyTransferMatrix_def {R : Type*} [CommRing R] (δ : R) (S₁ S₂ N : ℕ)
    (h₁ : S₁ ≤ 2 * N) (h₂ : S₂ ≤ 2 * N) :
    reflTwoBdyTransferMatrix δ S₁ S₂ N h₁ h₂ =
      leftProj δ S₁ (2 * N) h₁ * rightProj δ S₂ (2 * N) h₂ *
        evenProd δ (2 * N) (2 * ((S₁ + 1) / 2)) (2 * N - 2 * ((S₂ + 1) / 2)) *
        oddProd δ (2 * N) (1 + 2 * (S₁ / 2)) (2 * N - 1 - 2 * (S₂ / 2)) := by rfl

/-- At `S = 1`, `reflLeftTransferMatrix` agrees with `freeTransferMatrix`. -/
theorem reflLeftTransferMatrix_one {R : Type*} [CommRing R] (δ : R) (N : ℕ) (h1N : 1 ≤ 2 * N) :
    reflLeftTransferMatrix δ 1 N h1N = freeTransferMatrix δ N := by
  rw [reflLeftTransferMatrix_def, freeTransferMatrix_def, leftProj_one]; norm_num

/-- At `S₂ = 1`, `T_{S₁, 1}` agrees with `reflLeftTransferMatrix`. -/
theorem reflTwoBdyTransferMatrix_one_right {R : Type*} [CommRing R] (δ : R) (S₁ N : ℕ)
    (h₁ : S₁ ≤ 2 * N) (h₂ : 1 ≤ 2 * N) :
    reflTwoBdyTransferMatrix δ S₁ 1 N h₁ h₂ = reflLeftTransferMatrix δ S₁ N h₁ := by
  rw [reflTwoBdyTransferMatrix_def, reflLeftTransferMatrix_def, rightProj_one]; norm_num

/-- Left multiplication by `leftProj` absorbs `reflLeftTransferMatrix` (`P_S * T_S = T_S`)
whenever `[1]_δ, ..., [S]_δ` are units. -/
theorem leftProj_mul_reflLeftTransferMatrix {R : Type*} [CommRing R] (δ : R) (S N : ℕ)
    (hSN : S ≤ 2 * N) (hunit : ∀ k ∈ Finset.Icc 1 S, IsUnit (qInt R δ k)) :
    leftProj δ S (2 * N) hSN * reflLeftTransferMatrix δ S N hSN =
      reflLeftTransferMatrix δ S N hSN := by
  rw [reflLeftTransferMatrix_def, ← mul_assoc, ← mul_assoc,
    (isIdempotentElem_leftProj δ hSN hunit).eq]

/-- Left multiplication by `leftProj` absorbs `reflTwoBdyTransferMatrix` whenever
`[1]_δ, ..., [S₁]_δ` are units. -/
theorem leftProj_mul_reflTwoBdyTransferMatrix {R : Type*} [CommRing R] (δ : R) (S₁ S₂ N : ℕ)
    (h₁ : S₁ ≤ 2 * N) (h₂ : S₂ ≤ 2 * N) (hunit : ∀ k ∈ Finset.Icc 1 S₁, IsUnit (qInt R δ k)) :
    leftProj δ S₁ (2 * N) h₁ * reflTwoBdyTransferMatrix δ S₁ S₂ N h₁ h₂ =
      reflTwoBdyTransferMatrix δ S₁ S₂ N h₁ h₂ := by
  rw [reflTwoBdyTransferMatrix_def, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    (isIdempotentElem_leftProj δ h₁ hunit).eq]

/-- Left multiplication by `rightProj` absorbs `reflTwoBdyTransferMatrix` when `S₁ + S₂ ≤ 2 * N`
and `[1]_δ, ..., [S₂]_δ` are units. -/
theorem rightProj_mul_reflTwoBdyTransferMatrix {R : Type*} [CommRing R] (δ : R) (S₁ S₂ N : ℕ)
    (h₁ : S₁ ≤ 2 * N) (h₂ : S₂ ≤ 2 * N) (hsum : S₁ + S₂ ≤ 2 * N)
    (hunit : ∀ k ∈ Finset.Icc 1 S₂, IsUnit (qInt R δ k)) :
    rightProj δ S₂ (2 * N) h₂ * reflTwoBdyTransferMatrix δ S₁ S₂ N h₁ h₂ =
      reflTwoBdyTransferMatrix δ S₁ S₂ N h₁ h₂ := by
  calc rightProj δ S₂ (2 * N) h₂ * reflTwoBdyTransferMatrix δ S₁ S₂ N h₁ h₂
      = (rightProj δ S₂ (2 * N) h₂ * leftProj δ S₁ (2 * N) h₁) * rightProj δ S₂ (2 * N) h₂ *
          evenProd δ (2 * N) (2 * ((S₁ + 1) / 2)) (2 * N - 2 * ((S₂ + 1) / 2)) *
          oddProd δ (2 * N) (1 + 2 * (S₁ / 2)) (2 * N - 1 - 2 * (S₂ / 2)) := by
        rw [reflTwoBdyTransferMatrix_def]; simp only [mul_assoc]
    _ = leftProj δ S₁ (2 * N) h₁ * (rightProj δ S₂ (2 * N) h₂ * rightProj δ S₂ (2 * N) h₂) *
          evenProd δ (2 * N) (2 * ((S₁ + 1) / 2)) (2 * N - 2 * ((S₂ + 1) / 2)) *
          oddProd δ (2 * N) (1 + 2 * (S₁ / 2)) (2 * N - 1 - 2 * (S₂ / 2)) := by
        rw [(commute_leftProj_rightProj δ h₁ h₂ hsum).symm.eq]; simp only [mul_assoc]
    _ = reflTwoBdyTransferMatrix δ S₁ S₂ N h₁ h₂ := by
        rw [(isIdempotentElem_rightProj δ h₂ hunit).eq, reflTwoBdyTransferMatrix_def]

/-- For odd `S ≥ 1`, `leftProj` commutes with the `evenProd` factor in `reflLeftTransferMatrix`. -/
theorem commute_leftProj_evenProd_of_odd {R : Type*} [CommRing R] (δ : R) {S N : ℕ}
    (hSN : S ≤ 2 * N) (hodd : S % 2 = 1) :
    Commute (leftProj δ S (2 * N) hSN)
      (evenProd δ (2 * N) (2 * ((S + 1) / 2)) (2 * N - 2)) :=
  commute_leftProj_evenProd_of_le δ hSN (by omega)

/-- For even `S`, `leftProj` commutes with the `oddProd` factor in `reflLeftTransferMatrix`. -/
theorem commute_leftProj_oddProd_of_even {R : Type*} [CommRing R] (δ : R) {S N : ℕ}
    (hSN : S ≤ 2 * N) (heven : S % 2 = 0) :
    Commute (leftProj δ S (2 * N) hSN) (oddProd δ (2 * N) (1 + 2 * (S / 2)) (2 * N - 1)) :=
  commute_leftProj_oddProd_of_le δ hSN (by omega)

private theorem strandReflect_parityProd {R : Type*} [CommSemiring R] (δ : R)
    (N a₁ b₁ a₂ b₂ r : ℕ)
    (hlo : ∀ i, a₁ ≤ i → i ≤ b₁ → i % 2 = r → 1 ≤ i → i < 2 * N → a₂ ≤ 2 * N - i)
    (hhi : ∀ i, a₁ ≤ i → i ≤ b₁ → i % 2 = r → 1 ≤ i → i < 2 * N → 2 * N - i ≤ b₂)
    (hlo' : ∀ j, a₂ ≤ j → j ≤ b₂ → j % 2 = r → 1 ≤ j → j < 2 * N → a₁ ≤ 2 * N - j)
    (hhi' : ∀ j, a₂ ≤ j → j ≤ b₂ → j % 2 = r → 1 ≤ j → j < 2 * N → 2 * N - j ≤ b₁) :
    strandReflect R δ (2 * N) (parityProd δ (2 * N) a₁ b₁ r) =
      parityProd δ (2 * N) a₂ b₂ r := by
  let s := (Finset.Icc a₁ b₁).filter fun i ↦ i % 2 = r ∧ 1 ≤ i ∧ i < 2 * N
  let t := (Finset.Icc a₂ b₂).filter fun i ↦ i % 2 = r ∧ 1 ≤ i ∧ i < 2 * N
  have h_eq : ∀ i ∈ s, strandReflect R δ (2 * N) (tlSiteFactor δ (2 * N) i) =
      tlSiteFactor δ (2 * N) (2 * N - i) := by
    intro i hi; simp only [s, Finset.mem_filter, Finset.mem_Icc] at hi
    rw [tlSiteFactor_of_mem δ ⟨hi.2.2.1, hi.2.2.2⟩, tlSiteFactor_of_mem δ ⟨by omega, by omega⟩,
      map_add, map_one, strandReflect_e]
    congr 2; ext; simp [Fin.val_rev]; omega
  rw [parityProd, parityProd, Finset.map_noncommProd]
  refine (Finset.noncommProd_congr rfl h_eq _).trans
    (noncommProd_bij_id s t (tlSiteFactor δ (2 * N)) (fun i ↦ 2 * N - i) ?_ ?_ ?_ ?_ ?_)
  · intro x hx y hy hxy; dsimp only [Function.onFun]; rw [← h_eq x hx, ← h_eq y hy]
    exact (parity_pairwise δ (2 * N) a₁ b₁ r hx hy hxy).map (strandReflect R δ (2 * N))
  · exact parity_pairwise δ (2 * N) a₂ b₂ r
  · intro i hi; simp only [s, t, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    rcases hi with ⟨⟨h1, h2⟩, hpar, hi1, hiM⟩
    exact ⟨⟨hlo i h1 h2 hpar hi1 hiM, hhi i h1 h2 hpar hi1 hiM⟩, by omega, by omega, by omega⟩
  · intro x₁ hx₁ x₂ hx₂ heq; simp only [s, Finset.mem_filter, Finset.mem_Icc] at hx₁ hx₂; omega
  · intro j hj; simp only [s, t, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    rcases hj with ⟨⟨h1, h2⟩, hpar, hj1, hjM⟩
    exact ⟨2 * N - j, ⟨⟨hlo' j h1 h2 hpar hj1 hjM, hhi' j h1 h2 hpar hj1 hjM⟩,
      by omega, by omega, by omega⟩, by omega⟩

/-- Horizontal strand reflection swaps `S₁` and `S₂` in `T_{S₁, S₂}` when `S₁ + S₂ ≤ 2 * N`. -/
theorem strandReflect_reflTwoBdyTransferMatrix {R : Type*} [CommRing R] (δ : R) (S₁ S₂ N : ℕ)
    (h₁ : S₁ ≤ 2 * N) (h₂ : S₂ ≤ 2 * N) (hsum : S₁ + S₂ ≤ 2 * N) :
    strandReflect R δ (2 * N) (reflTwoBdyTransferMatrix δ S₁ S₂ N h₁ h₂) =
      reflTwoBdyTransferMatrix δ S₂ S₁ N h₂ h₁ := by
  rw [reflTwoBdyTransferMatrix_def, reflTwoBdyTransferMatrix_def, map_mul, map_mul, map_mul,
    strandReflect_leftProj, strandReflect_rightProj,
    (commute_leftProj_rightProj δ h₂ h₁ (by omega)).eq]
  have heven :
      strandReflect R δ (2 * N)
          (evenProd δ (2 * N) (2 * ((S₁ + 1) / 2)) (2 * N - 2 * ((S₂ + 1) / 2))) =
        evenProd δ (2 * N) (2 * ((S₂ + 1) / 2)) (2 * N - 2 * ((S₁ + 1) / 2)) :=
    strandReflect_parityProd δ N _ _ _ _ 0 (fun _ _ _ _ _ _ ↦ by omega)
      (fun _ _ _ _ _ _ ↦ by omega) (fun _ _ _ _ _ _ ↦ by omega) (fun _ _ _ _ _ _ ↦ by omega)
  have hodd :
      strandReflect R δ (2 * N)
          (oddProd δ (2 * N) (1 + 2 * (S₁ / 2)) (2 * N - 1 - 2 * (S₂ / 2))) =
        oddProd δ (2 * N) (1 + 2 * (S₂ / 2)) (2 * N - 1 - 2 * (S₁ / 2)) :=
    strandReflect_parityProd δ N _ _ _ _ 1 (fun _ _ _ _ _ _ ↦ by omega)
      (fun _ _ _ _ _ _ ↦ by omega) (fun _ _ _ _ _ _ ↦ by omega) (fun _ _ _ _ _ _ ↦ by omega)
  rw [heven, hodd]

/-- Horizontal strand reflection leaves `freeTransferMatrix` invariant. -/
theorem strandReflect_freeTransferMatrix {R : Type*} [CommRing R] (δ : R) (N : ℕ) :
    strandReflect R δ (2 * N) (freeTransferMatrix δ N) = freeTransferMatrix δ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [freeTransferMatrix_def, evenProd_eq_one_of_lt, oddProd_eq_one_of_lt]
  · have h := strandReflect_reflTwoBdyTransferMatrix δ 1 1 N (by omega) (by omega) (by omega)
    rwa [reflTwoBdyTransferMatrix_one_right, reflLeftTransferMatrix_one] at h

/-- Counterexample showing right multiplication by `P_S` does not generally fix `T_S` for
`S ≥ 2`: at `δ = 1`, `S = 2`, `N = 2` (`4` sites), `T_2 * P_2 ≠ T_2` because `P_2` does not
commute with the adjacent bulk factor `(1 + e_2)`. -/
theorem reflLeftTransferMatrix_mul_leftProj_ne_self_example :
    reflLeftTransferMatrix (1 : ℤ) 2 2 (by decide) * leftProj (1 : ℤ) 2 4 (by decide) ≠
      reflLeftTransferMatrix (1 : ℤ) 2 2 (by decide) := by
  let m0 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let m1 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let f : Fin (4 - 1) → Matrix (Fin 2) (Fin 2) ℤ
    | ⟨0, _⟩ => m0
    | ⟨1, _⟩ => m1
    | ⟨2, _⟩ => m0
  let φ : TemperleyLieb ℤ 1 4 →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
    lift f
      (fun i ↦ by fin_cases i <;> decide)
      (fun {i j} h ↦ by fin_cases i <;> fin_cases j <;> simp at h <;> decide)
      (fun {i j} h ↦ by fin_cases i <;> fin_cases j <;> simp at h <;> decide)
  intro hEq
  have hφ := congrArg φ hEq
  have hP2 : leftProj (1 : ℤ) 2 4 (by decide) = 1 - e (1 : ℤ) ⟨0, by decide⟩ := by
    rw [leftProj_two, Ring.inverse_one, Algebra.smul_def, map_one, one_mul]
  have heven : evenProd (1 : ℤ) 4 2 2 = 1 + e (1 : ℤ) ⟨1, by decide⟩ := by
    rw [evenProd_step_two (1 : ℤ) (by decide) (by decide) (by decide) (by decide),
      evenProd_eq_one_of_lt _ _ (by decide), mul_one]
  have hodd : oddProd (1 : ℤ) 4 3 3 = 1 + e (1 : ℤ) ⟨2, by decide⟩ := by
    rw [oddProd_step_two (1 : ℤ) (by decide) (by decide) (by decide),
      oddProd_eq_one_of_lt _ _ (by decide), mul_one]
  rw [reflLeftTransferMatrix_def, show 2 * ((2 + 1) / 2) = 2 from rfl,
    show 1 + 2 * (2 / 2) = 3 from rfl, heven, hodd, hP2] at hφ
  simp only [map_mul, map_sub, map_add, map_one, φ, lift_e] at hφ
  revert hφ
  decide

end TransferMatrices

/-! ### 4. Dilute-phase critical and special weights on the hexagonal lattice -/

section HexagonalWeights

/-- Critical monomer weight `K_c(n) = (2 + √(2 - n))^(-1/2)` on the hexagonal lattice. -/
noncomputable def hexCriticalWeight (n : ℝ) : ℝ := (2 + Real.sqrt (2 - n)) ^ (-(1 / 2 : ℝ))

/-- Unapplied definitional equation for `hexCriticalWeight`. -/
theorem hexCriticalWeight_def :
    hexCriticalWeight = fun n ↦ (2 + Real.sqrt (2 - n)) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Pointwise evaluation of `hexCriticalWeight`. -/
@[simp] theorem hexCriticalWeight_apply (n : ℝ) :
    hexCriticalWeight n = (2 + Real.sqrt (2 - n)) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Special boundary monomer weight `K_s(n) = (2 - n)^(-1/4)` on the hexagonal lattice. -/
noncomputable def hexSpecialWeight (n : ℝ) : ℝ := (2 - n) ^ (-(1 / 4 : ℝ))

/-- Unapplied definitional equation for `hexSpecialWeight`. -/
theorem hexSpecialWeight_def :
    hexSpecialWeight = fun n ↦ (2 - n) ^ (-(1 / 4 : ℝ)) := by rfl

/-- Pointwise evaluation of `hexSpecialWeight`. -/
@[simp] theorem hexSpecialWeight_apply (n : ℝ) :
    hexSpecialWeight n = (2 - n) ^ (-(1 / 4 : ℝ)) := by rfl

/-- The critical monomer weight `K_c(n)` equals `1 / √(2 + √(2 - n))` for every `n : ℝ`. -/
theorem hexCriticalWeight_eq_inv_sqrt (n : ℝ) :
    hexCriticalWeight n = (Real.sqrt (2 + Real.sqrt (2 - n)))⁻¹ := by
  have hpos : 0 ≤ 2 + Real.sqrt (2 - n) := by positivity
  rw [hexCriticalWeight_apply, Real.rpow_neg hpos, ← Real.sqrt_eq_rpow]

/-- The special boundary weight `K_s(n)` equals `1 / √(√(2 - n))` for `n < 2`. -/
theorem hexSpecialWeight_eq_inv_sqrt_sqrt {n : ℝ} (hn : n < 2) :
    hexSpecialWeight n = (Real.sqrt (Real.sqrt (2 - n)))⁻¹ := by
  have hpos : 0 < 2 - n := sub_pos.2 hn
  rw [hexSpecialWeight_apply, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le]
  norm_num

/-- The critical monomer weight `K_c(n)` is strictly positive for all `n : ℝ`. -/
theorem hexCriticalWeight_pos (n : ℝ) : 0 < hexCriticalWeight n :=
  Real.rpow_pos_of_pos (by positivity) _

/-- The special boundary weight `K_s(n)` is strictly positive for all `n < 2`. -/
theorem hexSpecialWeight_pos {n : ℝ} (hn : n < 2) : 0 < hexSpecialWeight n :=
  Real.rpow_pos_of_pos (sub_pos.2 hn) _

/-- The critical weight `K_c(n)` is strictly smaller than `K_s(n)` for every `n < 2`
(covering the dense and dilute loop-model intervals `-2 ≤ n < 2`). -/
theorem hexCriticalWeight_lt_hexSpecialWeight {n : ℝ} (hn : n < 2) :
    hexCriticalWeight n < hexSpecialWeight n := by
  rw [hexCriticalWeight_eq_inv_sqrt, hexSpecialWeight_eq_inv_sqrt_sqrt hn]
  have hsq : 0 < Real.sqrt (2 - n) := Real.sqrt_pos.2 (sub_pos.2 hn)
  exact inv_strictAnti₀ (Real.sqrt_pos.2 hsq)
    (Real.sqrt_lt_sqrt hsq.le (by linarith))

/-- Throughout the dilute phase `1 < β ^ 2 ≤ 2` (`n = -2 cos(π β ^ 2)`), `K_c(n) < K_s(n)`. -/
theorem hexCriticalWeight_lt_hexSpecialWeight_dilute {x : ℝ} (hx1 : 1 < x) (hx2 : x ≤ 2) :
    hexCriticalWeight (-2 * Real.cos (Real.pi * x)) <
      hexSpecialWeight (-2 * Real.cos (Real.pi * x)) :=
  hexCriticalWeight_lt_hexSpecialWeight (loopWeight_dilute_bounds hx1 hx2).2

/-- Throughout the dense phase `0 < β ^ 2 < 1` (`n = -2 cos(π β ^ 2)`), `K_c(n) < K_s(n)`. -/
theorem hexCriticalWeight_lt_hexSpecialWeight_dense {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    hexCriticalWeight (-2 * Real.cos (Real.pi * x)) <
      hexSpecialWeight (-2 * Real.cos (Real.pi * x)) :=
  hexCriticalWeight_lt_hexSpecialWeight (loopWeight_dense_bounds hx0 hx1).2

end HexagonalWeights

/-! ### 5. `S = 3` Potts Boltzmann weights, Euler relation, and coupling constants -/

section PottsBoundaryWeights

/-- Potts cluster parameter `Q = n ^ 2` associated with loop weight `n`. -/
def pottsQ {R : Type*} [CommRing R] (n : R) : R := n ^ 2

/-- Unapplied definitional equation for `pottsQ`. -/
theorem pottsQ_def {R : Type*} [CommRing R] : (pottsQ : R → R) = fun n ↦ n ^ 2 := by rfl

/-- Pointwise evaluation of `pottsQ`. -/
@[simp] theorem pottsQ_apply {R : Type*} [CommRing R] (n : R) : pottsQ n = n ^ 2 := by rfl

/-- Euler relation `(a₀, a₁, a₂, a₃) = (c₀, n⁻¹ c₁, n⁻¹ c₂, n⁻² c₃)` relating loop weights
`a_k` and Fortuin–Kasteleyn cluster weights `c_k` on an `S = 3` boundary triangle. -/
noncomputable def pottsTriangleEuler {R : Type*} [CommRing R] (n c₀ c₁ c₂ c₃ : R) :
    R × R × R × R :=
  (c₀, inverse n * c₁, inverse n * c₂, inverse (n ^ 2) * c₃)

/-- Unapplied definitional equation for `pottsTriangleEuler`. -/
theorem pottsTriangleEuler_def {R : Type*} [CommRing R] :
    (pottsTriangleEuler : R → R → R → R → R → R × R × R × R) =
      fun n c₀ c₁ c₂ c₃ ↦ (c₀, inverse n * c₁, inverse n * c₂, inverse (n ^ 2) * c₃) := by
  rfl

/-- Pointwise evaluation of `pottsTriangleEuler`. -/
@[simp] theorem pottsTriangleEuler_apply {R : Type*} [CommRing R] (n c₀ c₁ c₂ c₃ : R) :
    pottsTriangleEuler n c₀ c₁ c₂ c₃ =
      (c₀, inverse n * c₁, inverse n * c₂, inverse (n ^ 2) * c₃) := by
  rfl

/-- Loop-weight tuple `(a₀, a₁, a₂, a₃) = (-n / (n² - 1), 1, 1 / (n² - 1), -n / (n² - 1))` read
off from the `S = 3` Jones–Wenzl projector `P_3`. -/
noncomputable def pottsTriangleLoopWeights {R : Type*} [CommRing R] (n : R) : R × R × R × R :=
  (-(n * inverse (n ^ 2 - 1)), 1, inverse (n ^ 2 - 1), -(n * inverse (n ^ 2 - 1)))

/-- Unapplied definitional equation for `pottsTriangleLoopWeights`. -/
theorem pottsTriangleLoopWeights_def {R : Type*} [CommRing R] :
    (pottsTriangleLoopWeights : R → R × R × R × R) =
      fun n ↦
        (-(n * inverse (n ^ 2 - 1)), 1, inverse (n ^ 2 - 1), -(n * inverse (n ^ 2 - 1))) := by
  rfl

/-- Pointwise evaluation of `pottsTriangleLoopWeights`. -/
@[simp] theorem pottsTriangleLoopWeights_apply {R : Type*} [CommRing R] (n : R) :
    pottsTriangleLoopWeights n =
      (-(n * inverse (n ^ 2 - 1)), 1, inverse (n ^ 2 - 1), -(n * inverse (n ^ 2 - 1))) := by
  rfl

/-- Normalized Fortuin–Kasteleyn cluster weights `(c₀, c₁, c₂, c₃) = (1, 1 - Q, -1, Q)` for the
`S = 3` Potts boundary triangle normalized by `c₀ = 1`. -/
def pottsTriangleClusterWeights {R : Type*} [CommRing R] (Q : R) : R × R × R × R :=
  (1, 1 - Q, -1, Q)

/-- Unapplied definitional equation for `pottsTriangleClusterWeights`. -/
theorem pottsTriangleClusterWeights_def {R : Type*} [CommRing R] :
    (pottsTriangleClusterWeights : R → R × R × R × R) = fun Q ↦ (1, 1 - Q, -1, Q) := by
  rfl

/-- Pointwise evaluation of `pottsTriangleClusterWeights`. -/
@[simp] theorem pottsTriangleClusterWeights_apply {R : Type*} [CommRing R] (Q : R) :
    pottsTriangleClusterWeights Q = (1, 1 - Q, -1, Q) := by
  rfl

/-- When `IsUnit n`, `pottsTriangleEuler n` is left-inverse to `(a₀, n * a₁, n * a₂, n ^ 2 * a₃)`.
-/
theorem pottsTriangleEuler_inv_left {R : Type*} [CommRing R] {n : R} (hn : IsUnit n)
    (a₀ a₁ a₂ a₃ : R) :
    pottsTriangleEuler n a₀ (n * a₁) (n * a₂) (n ^ 2 * a₃) = (a₀, a₁, a₂, a₃) := by
  have hn1 : inverse n * n = 1 := Ring.inverse_mul_cancel n hn
  have hn2 : inverse (n ^ 2) * n ^ 2 = 1 := Ring.inverse_mul_cancel (n ^ 2) (hn.pow 2)
  simp only [pottsTriangleEuler_apply, ← mul_assoc, hn1, hn2, one_mul]

/-- When `IsUnit n`, `(a₀, n * a₁, n * a₂, n ^ 2 * a₃)` recovers `(c₀, c₁, c₂, c₃)` from
`a = pottsTriangleEuler n c₀ c₁ c₂ c₃`. -/
theorem pottsTriangleEuler_inv_right {R : Type*} [CommRing R] {n : R} (hn : IsUnit n)
    (c₀ c₁ c₂ c₃ : R) :
    let a := pottsTriangleEuler n c₀ c₁ c₂ c₃
    (a.1, n * a.2.1, n * a.2.2.1, n ^ 2 * a.2.2.2) = (c₀, c₁, c₂, c₃) := by
  have hn1 : n * inverse n = 1 := by rw [mul_comm, Ring.inverse_mul_cancel n hn]
  have hn2 : n ^ 2 * inverse (n ^ 2) = 1 := by
    rw [mul_comm, Ring.inverse_mul_cancel (n ^ 2) (hn.pow 2)]
  simp only [pottsTriangleEuler_apply, ← mul_assoc, hn1, hn2, one_mul]

/-- Forward Euler correspondence on the `S = 3` boundary triangle: when `n` and `n ^ 2 - 1` are
units, scaling `pottsTriangleClusterWeights (pottsQ n)` by `-(n * inverse (n ^ 2 - 1))` and
applying `pottsTriangleEuler n` produces `pottsTriangleLoopWeights n`. -/
theorem pottsTriangleEuler_clusterWeights_eq {R : Type*} [CommRing R] {n : R}
    (hn : IsUnit n) (hden : IsUnit (n ^ 2 - 1)) :
    let c := (-(n * inverse (n ^ 2 - 1))) • pottsTriangleClusterWeights (pottsQ n)
    pottsTriangleEuler n c.1 c.2.1 c.2.2.1 c.2.2.2 = pottsTriangleLoopWeights n := by
  have hn1 : inverse n * n = 1 := Ring.inverse_mul_cancel n hn
  have hn2 : inverse (n ^ 2) * n ^ 2 = 1 := Ring.inverse_mul_cancel (n ^ 2) (hn.pow 2)
  have hden1 : (n ^ 2 - 1) * inverse (n ^ 2 - 1) = 1 := by
    rw [mul_comm, Ring.inverse_mul_cancel (n ^ 2 - 1) hden]
  simp only [pottsQ_apply, pottsTriangleClusterWeights_apply, pottsTriangleEuler_apply,
    pottsTriangleLoopWeights_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨mul_one _, ?_, ?_, ?_⟩
  · calc
      inverse n * (-(n * inverse (n ^ 2 - 1)) * (1 - n ^ 2))
          = (inverse n * n) * ((n ^ 2 - 1) * inverse (n ^ 2 - 1)) := by ring
      _ = 1 := by rw [hn1, hden1, mul_one]
  · calc
      inverse n * (-(n * inverse (n ^ 2 - 1)) * -1)
          = (inverse n * n) * inverse (n ^ 2 - 1) := by ring
      _ = inverse (n ^ 2 - 1) := by rw [hn1, one_mul]
  · calc
      inverse (n ^ 2) * (-(n * inverse (n ^ 2 - 1)) * n ^ 2)
          = (inverse (n ^ 2) * n ^ 2) * -(n * inverse (n ^ 2 - 1)) := by ring
      _ = -(n * inverse (n ^ 2 - 1)) := by rw [hn2, one_mul]

/-- Reverse Euler correspondence on the `S = 3` boundary triangle: when `n` and `n ^ 2 - 1` are
units, scaling `pottsTriangleLoopWeights n` by `-((n ^ 2 - 1) * inverse n)` and inverting the
Euler map recovers `pottsTriangleClusterWeights (pottsQ n)`. -/
theorem pottsTriangleClusterWeights_eq_invEuler_loopWeights {R : Type*} [CommRing R] {n : R}
    (hn : IsUnit n) (hden : IsUnit (n ^ 2 - 1)) :
    let a := (-((n ^ 2 - 1) * inverse n)) • pottsTriangleLoopWeights n
    (a.1, n * a.2.1, n * a.2.2.1, n ^ 2 * a.2.2.2) = pottsTriangleClusterWeights (pottsQ n) := by
  have hn1 : n * inverse n = 1 := by rw [mul_comm, Ring.inverse_mul_cancel n hn]
  have hden1 : (n ^ 2 - 1) * inverse (n ^ 2 - 1) = 1 := by
    rw [mul_comm, Ring.inverse_mul_cancel (n ^ 2 - 1) hden]
  simp only [pottsTriangleLoopWeights_apply, pottsQ_apply, pottsTriangleClusterWeights_apply,
    Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      -((n ^ 2 - 1) * inverse n) * -(n * inverse (n ^ 2 - 1))
          = ((n ^ 2 - 1) * inverse (n ^ 2 - 1)) * (n * inverse n) := by ring
      _ = 1 := by rw [hden1, hn1, mul_one]
  · calc
      n * (-((n ^ 2 - 1) * inverse n) * 1) = (n * inverse n) * (1 - n ^ 2) := by ring
      _ = 1 - n ^ 2 := by rw [hn1, one_mul]
  · calc
      n * (-((n ^ 2 - 1) * inverse n) * inverse (n ^ 2 - 1))
          = -(((n ^ 2 - 1) * inverse (n ^ 2 - 1)) * (n * inverse n)) := by ring
      _ = -1 := by rw [hden1, hn1, mul_one]
  · calc
      n ^ 2 * (-((n ^ 2 - 1) * inverse n) * -(n * inverse (n ^ 2 - 1)))
          = n ^ 2 * (((n ^ 2 - 1) * inverse (n ^ 2 - 1)) * (n * inverse n)) := by ring
      _ = n ^ 2 := by rw [hden1, hn1, mul_one, mul_one]

/-- Coupling-constant identities for the normalized `S = 3` Potts triangle cluster weights
`(c₀, c₁, c₂, c₃) = pottsTriangleClusterWeights Q`: `c₀ = 1`, `1 + c₁ = 2 - Q`, `1 + c₂ = 0`,
and `1 + c₁ + 2 * c₂ + c₃ = 0`, corresponding to `exp K₁ = 2 - Q`, `exp K₂ = 0`, and
`exp (K₃ + 2 K₂ + K₁) = 0`. -/
theorem pottsTriangle_coupling_identities {R : Type*} [CommRing R] (Q : R)
    {c₀ c₁ c₂ c₃ : R} (hc : (c₀, c₁, c₂, c₃) = pottsTriangleClusterWeights Q) :
    c₀ = 1 ∧ 1 + c₁ = 2 - Q ∧ 1 + c₂ = 0 ∧ 1 + c₁ + 2 * c₂ + c₃ = 0 := by
  simp only [pottsTriangleClusterWeights_apply, Prod.mk.injEq] at hc
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> ring

/-- Spin-configuration identity relating the `S = 3` boundary-triangle local Hamiltonian
`K₁ δ_{σᵢ,σⱼ} + K₂ (δ_{σᵢ,σₖ} + δ_{σⱼ,σₖ}) + K₃ δ_{σᵢ,σⱼ,σₖ}` to the Boltzmann cluster weights
`c₀ + c₁ δ_{σᵢ,σⱼ} + c₂ (δ_{σᵢ,σₖ} + δ_{σⱼ,σₖ}) + c₃ δ_{σᵢ,σⱼ,σₖ}` under the coupling equations
`1 = c₀`, `exp K₁ = 1 + c₁`, `exp K₂ = 1 + c₂`, and `exp (K₃ + 2 K₂ + K₁) = 1 + c₁ + 2 c₂ + c₃`. -/
theorem pottsTriangle_boltzmann_eq_exp {α : Type*} [DecidableEq α]
    {K₁ K₂ K₃ c₀ c₁ c₂ c₃ : ℂ} (h₀ : 1 = c₀) (h₁ : Complex.exp K₁ = 1 + c₁)
    (h₂ : Complex.exp K₂ = 1 + c₂)
    (h₃ : Complex.exp (K₃ + 2 * K₂ + K₁) = 1 + c₁ + 2 * c₂ + c₃) (σᵢ σⱼ σₖ : α) :
    Complex.exp
        ((if σᵢ = σⱼ then K₁ else 0) +
          K₂ * ((if σᵢ = σₖ then 1 else 0) + (if σⱼ = σₖ then 1 else 0)) +
          (if σᵢ = σⱼ ∧ σⱼ = σₖ then K₃ else 0)) =
      c₀ + (if σᵢ = σⱼ then c₁ else 0) +
        c₂ * ((if σᵢ = σₖ then 1 else 0) + (if σⱼ = σₖ then 1 else 0)) +
        (if σᵢ = σⱼ ∧ σⱼ = σₖ then c₃ else 0) := by
  by_cases h12 : σᵢ = σⱼ <;> by_cases h13 : σᵢ = σₖ <;> by_cases h23 : σⱼ = σₖ
  · simp only [eq_true h12, eq_true h13, eq_true h23, ↓reduceIte, and_self]
    rw [show K₁ + K₂ * (1 + 1) + K₃ = K₃ + 2 * K₂ + K₁ by ring, h₃, ← h₀]
    ring
  · exact absurd (h12.symm.trans h13) h23
  · exact absurd (h12.trans h23) h13
  · simp only [eq_true h12, eq_false h13, eq_false h23, ↓reduceIte, and_false, mul_zero, add_zero]
    rw [h₁, ← h₀]
  · exact absurd (h13.trans h23.symm) h12
  · simp only [eq_false h12, eq_true h13, eq_false h23, ↓reduceIte, false_and, mul_one, add_zero,
      zero_add]
    rw [h₂, ← h₀]
  · simp only [eq_false h12, eq_false h13, eq_true h23, ↓reduceIte, false_and, mul_one, zero_add,
      add_zero]
    rw [h₂, ← h₀]
  · simp only [eq_false h12, eq_false h13, eq_false h23, ↓reduceIte, false_and, mul_zero, add_zero,
      Complex.exp_zero, h₀]

end PottsBoundaryWeights

end Papers.arxiv_2512_10400
