module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Shkolnikov, Peter Petrov, "$PSL_2$
   tropicalization and lines on surfaces", arXiv:2503.10182, https://arxiv.org/abs/2503.10182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2503_10182.ResultantCorank
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable

/-!
# Bihomogeneous Vertical Resultants, Discriminants, and Corank-2 Consequences

This module develops vertical resultants and discriminants for bihomogeneous forms, projective root
counting over $\mathbb{C}$, and corank-2 consequences of simple-root vertical resultants and
discriminants.

All results are proved under standard Lean axioms.

## Main definitions

* `bihomogToPolyU`, `bihomogFiber`, `bihomogRevU`: polynomial representation in `u`, fiber
  specialization, and `u`-variable reversal of a bihomogeneous form.
* `bihomogVRes`, `bihomogVDisc`: vertical resultant and vertical discriminant of bihomogeneous
  forms as homogeneous binary forms in `u`.

## Main results

* `natDegree_binFormRes_bihomogToPolyU_le`, `natDegree_binFormDisc_bihomogToPolyU_le`: degree
  bounds for vertical resultants and discriminants.
* `bihomogVRes_map`, `bihomogVDisc_map`: ring homomorphism functoriality.
* `binFormEval_bihomogVRes`, `binFormEval_bihomogVDisc`: exact specialization at arbitrary
  `(u₀, u₁)`.
* `card_binFormRoots_eq_of_binFormDisc_ne_zero`,
  `binFormDisc_ne_zero_of_natDegree_eq_of_squarefree`: projective root counting over $\mathbb{C}$.
* `card_common_roots_le_one_of_binFormDisc_bihomogVRes_ne_zero`,
  `card_roots_ge_sub_one_of_binFormDisc_bihomogVDisc_ne_zero`: corank-2 fiber root bounds.
-/

open Polynomial Matrix

namespace Papers.arxiv_2503_10182

public section

/-! ### Definitions and Basic API -/

/-- View a bidegree-`(m, d)` bihomogeneous form as a degree-`d` binary form over `R[X]`,
dehomogenizing in the first pair of variables `(u₀, u₁)`. -/
noncomputable def bihomogToPolyU {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) : Fin (d + 1) → R[X] :=
  fun j ↦ toPoly (fun i ↦ G i j)

/-- Fiber of a bidegree-`(m, d)` bihomogeneous form `G` at `(u₀, u₁)`. -/
def bihomogFiber {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) (u₀ u₁ : R) : Fin (d + 1) → R :=
  fun j ↦ binFormEval (fun i ↦ G i j) u₀ u₁

/-- Reversing the first pair of variables `(u₀, u₁) ↦ (u₁, u₀)` in a bihomogeneous form. -/
def bihomogRevU {R : Type*} {m d : ℕ} (G : Fin (m + 1) → Fin (d + 1) → R) :
    Fin (m + 1) → Fin (d + 1) → R :=
  fun i j ↦ G i.rev j

/-- Vertical resultant of two bihomogeneous forms `G₁` and `G₂`, viewed as a homogeneous binary
form of degree `m₁ * d₂ + m₂ * d₁` in `(u₀, u₁)`. -/
noncomputable def bihomogVRes {R : Type*} [CommRing R] {m₁ d₁ m₂ d₂ : ℕ}
    (G₁ : Fin (m₁ + 1) → Fin (d₁ + 1) → R) (G₂ : Fin (m₂ + 1) → Fin (d₂ + 1) → R) :
    Fin (m₁ * d₂ + m₂ * d₁ + 1) → R :=
  polyToBinForm (m₁ * d₂ + m₂ * d₁) (binFormRes (bihomogToPolyU G₁) (bihomogToPolyU G₂))

/-- Vertical discriminant of a bidegree-`(m, d)` bihomogeneous form `G`, viewed as a homogeneous
binary form of degree `m * (2 * d - 2)` in `(u₀, u₁)`. -/
noncomputable def bihomogVDisc {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) : Fin (m * (2 * d - 2) + 1) → R :=
  polyToBinForm (m * (2 * d - 2)) (binFormDisc d (bihomogToPolyU G))

@[simp]
theorem bihomogToPolyU_apply {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) (j : Fin (d + 1)) :
    bihomogToPolyU G j = toPoly (fun i ↦ G i j) := by
  unfold bihomogToPolyU; rfl

@[simp]
theorem bihomogFiber_apply {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) (u₀ u₁ : R) (j : Fin (d + 1)) :
    bihomogFiber G u₀ u₁ j = binFormEval (fun i ↦ G i j) u₀ u₁ := by
  unfold bihomogFiber; rfl

@[simp]
theorem bihomogRevU_apply {R : Type*} {m d : ℕ} (G : Fin (m + 1) → Fin (d + 1) → R)
    (i : Fin (m + 1)) (j : Fin (d + 1)) :
    bihomogRevU G i j = G i.rev j := by
  unfold bihomogRevU; rfl

theorem bihomogVRes_def {R : Type*} [CommRing R] {m₁ d₁ m₂ d₂ : ℕ}
    (G₁ : Fin (m₁ + 1) → Fin (d₁ + 1) → R) (G₂ : Fin (m₂ + 1) → Fin (d₂ + 1) → R) :
    bihomogVRes G₁ G₂ = polyToBinForm (m₁ * d₂ + m₂ * d₁)
      (binFormRes (bihomogToPolyU G₁) (bihomogToPolyU G₂)) := by
  unfold bihomogVRes; rfl

@[simp]
theorem bihomogVRes_apply {R : Type*} [CommRing R] {m₁ d₁ m₂ d₂ : ℕ}
    (G₁ : Fin (m₁ + 1) → Fin (d₁ + 1) → R) (G₂ : Fin (m₂ + 1) → Fin (d₂ + 1) → R)
    (k : Fin (m₁ * d₂ + m₂ * d₁ + 1)) :
    bihomogVRes G₁ G₂ k = (binFormRes (bihomogToPolyU G₁) (bihomogToPolyU G₂)).coeff k.1 := by
  rw [bihomogVRes_def, polyToBinForm_apply]

theorem bihomogVDisc_def {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) :
    bihomogVDisc G = polyToBinForm (m * (2 * d - 2)) (binFormDisc d (bihomogToPolyU G)) := by
  unfold bihomogVDisc; rfl

@[simp]
theorem bihomogVDisc_apply {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) (k : Fin (m * (2 * d - 2) + 1)) :
    bihomogVDisc G k = (binFormDisc d (bihomogToPolyU G)).coeff k.1 := by
  rw [bihomogVDisc_def, polyToBinForm_apply]

/-! ### Homogenized Evaluation of Polynomial Matrices and Determinants -/

private lemma evalBin_eq_range {R : Type*} [CommRing R] (k : ℕ) (p : R[X]) (u₀ u₁ : R) :
    binFormEval (polyToBinForm k p) u₀ u₁ =
      ∑ r ∈ Finset.range (k + 1), p.coeff r * u₀ ^ r * u₁ ^ (k - r) := by
  simp only [binFormEval_def, polyToBinForm_apply]
  exact Fin.sum_univ_eq_sum_range (fun r ↦ p.coeff r * u₀ ^ r * u₁ ^ (k - r)) (k + 1)

private lemma evalBin_zero {R : Type*} [CommRing R] (k : ℕ) (u₀ u₁ : R) :
    binFormEval (polyToBinForm k (0 : R[X])) u₀ u₁ = 0 := by
  simp [evalBin_eq_range]

private lemma evalBin_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (k : ℕ)
    (f : ι → R[X]) (u₀ u₁ : R) :
    binFormEval (polyToBinForm k (∑ i ∈ s, f i)) u₀ u₁ =
      ∑ i ∈ s, binFormEval (polyToBinForm k (f i)) u₀ u₁ := by
  simp only [evalBin_eq_range]
  have h1 : ∀ r, (∑ i ∈ s, f i).coeff r * u₀ ^ r * u₁ ^ (k - r) =
      ∑ i ∈ s, (f i).coeff r * u₀ ^ r * u₁ ^ (k - r) := fun r ↦ by
    rw [← lcoeff_apply, map_sum, Finset.sum_mul, Finset.sum_mul]; rfl
  simp_rw [h1]
  exact Finset.sum_comm

private lemma evalBin_C_mul {R : Type*} [CommRing R] (k : ℕ) (c : R) (p : R[X]) (u₀ u₁ : R) :
    binFormEval (polyToBinForm k (C c * p)) u₀ u₁ =
      c * binFormEval (polyToBinForm k p) u₀ u₁ := by
  simp only [evalBin_eq_range, coeff_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma evalBin_zsmul {R : Type*} [CommRing R] (k : ℕ) (c : ℤ) (p : R[X]) (u₀ u₁ : R) :
    binFormEval (polyToBinForm k (c • p)) u₀ u₁ =
      c • binFormEval (polyToBinForm k p) u₀ u₁ := by
  rw [zsmul_eq_mul, zsmul_eq_mul, show (c : R[X]) = C (c : R) by simp, evalBin_C_mul]

private lemma evalBin_mul {R : Type*} [CommRing R] {k₁ k₂ : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ k₁) (hq : q.natDegree ≤ k₂) (u₀ u₁ : R) :
    binFormEval (polyToBinForm (k₁ + k₂) (p * q)) u₀ u₁ =
      binFormEval (polyToBinForm k₁ p) u₀ u₁ * binFormEval (polyToBinForm k₂ q) u₀ u₁ := by
  rw [evalBin_eq_range, evalBin_eq_range, evalBin_eq_range, Finset.sum_mul_sum,
    ← Finset.sum_product']
  have h1 : ∀ n ∈ Finset.range (k₁ + k₂ + 1),
      (p * q).coeff n * u₀ ^ n * u₁ ^ (k₁ + k₂ - n) =
        ∑ x ∈ (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter (fun x ↦ x.1 + x.2 = n),
          p.coeff x.1 * u₀ ^ x.1 * u₁ ^ (k₁ - x.1) *
            (q.coeff x.2 * u₀ ^ x.2 * u₁ ^ (k₂ - x.2)) := by
    intro n _
    rw [coeff_mul, Finset.sum_mul, Finset.sum_mul]
    have hsub : (Finset.range (k₁ + 1) ×ˢ Finset.range (k₂ + 1)).filter (fun x ↦ x.1 + x.2 = n) ⊆
        Finset.antidiagonal n := fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢; exact hx.2
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      have hsub_eq : k₁ + k₂ - (x.1 + x.2) = (k₁ - x.1) + (k₂ - x.2) := by lia
      rw [← hx.2, hsub_eq, pow_add, pow_add]; ring
    · intro x hx hnot
      simp only [Finset.mem_antidiagonal] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hx, and_true,
        not_and, not_lt] at hnot
      by_cases hlt : x.1 < k₁ + 1
      · have hx2 : k₂ < x.2 := by have := hnot hlt; lia
        rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt hx2), mul_zero, zero_mul, zero_mul]
      · have hx1 : k₁ < x.1 := by lia
        rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hx1), zero_mul, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ ↦ x.1 + x.2)
    (fun x hx ↦ by simp only [Finset.mem_product, Finset.mem_range] at hx ⊢; lia) _

private lemma evalBin_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (f : ι → R[X]) (hf : ∀ i ∈ s, (f i).natDegree ≤ k i) (u₀ u₁ : R) :
    binFormEval (polyToBinForm (∑ i ∈ s, k i) (∏ i ∈ s, f i)) u₀ u₁ =
      ∏ i ∈ s, binFormEval (polyToBinForm (k i) (f i)) u₀ u₁ := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalBin_eq_range]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hdeg : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, k i :=
      (natDegree_prod_le s f).trans
        (Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [evalBin_mul (hf a (Finset.mem_insert_self a s)) hdeg,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma natDegree_det_le_sum_cols {R : Type*} [CommRing R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R[X]) (k : Fin N → ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ k j) : M.det.natDegree ≤ ∑ j : Fin N, k j := by
  rw [Matrix.det_apply]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  have hz : ∀ (c : ℤ) (p : R[X]), (c • p).natDegree ≤ p.natDegree := fun c p ↦ by
    rw [zsmul_eq_mul]; exact natDegree_mul_le.trans (by simp)
  exact (hz _ _).trans <| (natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun j _ ↦ hM (σ j) j)

private lemma evalBin_det {R : Type*} [CommRing R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R[X]) (k : Fin N → ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ k j) (u₀ u₁ : R) :
    binFormEval (polyToBinForm (∑ j : Fin N, k j) M.det) u₀ u₁ =
      (Matrix.of fun i j ↦ binFormEval (polyToBinForm (k j) (M i j)) u₀ u₁).det := by
  rw [Matrix.det_apply, evalBin_sum, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, evalBin_zsmul,
    evalBin_prod Finset.univ k (fun j ↦ M (σ j) j) (fun j _ ↦ hM (σ j) j)]
  simp

private lemma natDegree_coeff_bihomog_le {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) (r : ℕ) :
    ((toPoly (bihomogToPolyU G)).coeff r).natDegree ≤ m := by
  rw [coeff_toPoly]; split_ifs with hr
  · simpa using natDegree_toPoly_le (fun i ↦ G i ⟨r, hr⟩)
  · simp

private lemma evalBin_coeff_bihomog {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) (r : ℕ) (u₀ u₁ : R) :
    binFormEval (polyToBinForm m ((toPoly (bihomogToPolyU G)).coeff r)) u₀ u₁ =
      (toPoly (bihomogFiber G u₀ u₁)).coeff r := by
  rw [coeff_toPoly, coeff_toPoly]; split_ifs with hr
  · simp [bihomogToPolyU_apply, bihomogFiber_apply]
  · exact evalBin_zero m u₀ u₁

private lemma sylvester_bihomog_deg {R : Type*} [CommRing R] {m₁ d₁ m₂ d₂ : ℕ}
    (f g : (R[X])[X]) (hf : ∀ r, (f.coeff r).natDegree ≤ m₁)
    (hg : ∀ r, (g.coeff r).natDegree ≤ m₂) (i j : Fin (d₁ + d₂)) :
    (sylvester f g d₁ d₂ i j).natDegree ≤ j.addCases (fun _ ↦ m₂) (fun _ ↦ m₁) := by
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j₂ =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

/-- Degree bound for the vertical resultant polynomial in `u`. -/
theorem natDegree_binFormRes_bihomogToPolyU_le {R : Type*} [CommRing R] {m₁ d₁ m₂ d₂ : ℕ}
    (G₁ : Fin (m₁ + 1) → Fin (d₁ + 1) → R) (G₂ : Fin (m₂ + 1) → Fin (d₂ + 1) → R) :
    (binFormRes (bihomogToPolyU G₁) (bihomogToPolyU G₂)).natDegree ≤ m₁ * d₂ + m₂ * d₁ := by
  rw [binFormRes_def, resultant]
  let k : Fin (d₁ + d₂) → ℕ := fun j ↦ j.addCases (fun _ ↦ m₂) (fun _ ↦ m₁)
  have hsum : ∑ j : Fin (d₁ + d₂), k j = m₁ * d₂ + m₂ * d₁ := by
    simp [k, Fin.sum_univ_add, mul_comm, add_comm]
  rw [← hsum]
  exact natDegree_det_le_sum_cols _ k (sylvester_bihomog_deg _ _
    (natDegree_coeff_bihomog_le G₁) (natDegree_coeff_bihomog_le G₂))

/-- Degree bound for the vertical discriminant polynomial in `u`. -/
theorem natDegree_binFormDisc_bihomogToPolyU_le {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) :
    (binFormDisc d (bihomogToPolyU G)).natDegree ≤ m * (2 * d - 2) := by
  rw [binFormDisc_def, homogDisc_def, resultant]
  let k : Fin ((d - 1) + (d - 1)) → ℕ := fun _ ↦ m
  have hsum : ∑ j : Fin ((d - 1) + (d - 1)), k j = m * (2 * d - 2) := by
    simp only [k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [mul_comm]; congr 1; lia
  rw [← hsum]
  refine natDegree_det_le_sum_cols _ k (fun i j ↦ ?_)
  refine (sylvester_bihomog_deg (m₁ := m) (m₂ := m) _ _
    (fun r ↦ ?_) (fun r ↦ ?_) i j).trans ?_
  · rw [coeff_eulerDeriv0, mul_comm, show (r : R[X]) + 1 = C ((r : R) + 1) by simp]
    exact (natDegree_C_mul_le _ _).trans (natDegree_coeff_bihomog_le G _)
  · rw [coeff_eulerDeriv1, show (d : R[X]) - (r : R[X]) = C ((d : R) - (r : R)) by simp]
    exact (natDegree_C_mul_le _ _).trans (natDegree_coeff_bihomog_le G _)
  · dsimp only [k]; unfold Fin.addCases; split_ifs <;> simp

@[simp]
theorem toPoly_bihomogVRes {R : Type*} [CommRing R] {m₁ d₁ m₂ d₂ : ℕ}
    (G₁ : Fin (m₁ + 1) → Fin (d₁ + 1) → R) (G₂ : Fin (m₂ + 1) → Fin (d₂ + 1) → R) :
    toPoly (bihomogVRes G₁ G₂) = binFormRes (bihomogToPolyU G₁) (bihomogToPolyU G₂) :=
  toPoly_polyToBinForm (natDegree_binFormRes_bihomogToPolyU_le G₁ G₂)

@[simp]
theorem toPoly_bihomogVDisc {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) :
    toPoly (bihomogVDisc G) = binFormDisc d (bihomogToPolyU G) :=
  toPoly_polyToBinForm (natDegree_binFormDisc_bihomogToPolyU_le G)

/-- Ring homomorphism functoriality of `bihomogVRes`. -/
theorem bihomogVRes_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m₁ d₁ m₂ d₂ : ℕ}
    (G₁ : Fin (m₁ + 1) → Fin (d₁ + 1) → R) (G₂ : Fin (m₂ + 1) → Fin (d₂ + 1) → R) :
    φ ∘ bihomogVRes G₁ G₂ =
      bihomogVRes (fun i j ↦ φ (G₁ i j)) (fun i j ↦ φ (G₂ i j)) := by
  ext k
  have h1 : (Polynomial.mapRingHom φ ∘ bihomogToPolyU G₁) =
      bihomogToPolyU (fun i j ↦ φ (G₁ i j)) := by ext j r; simp [bihomogToPolyU_apply]
  have h2 : (Polynomial.mapRingHom φ ∘ bihomogToPolyU G₂) =
      bihomogToPolyU (fun i j ↦ φ (G₂ i j)) := by ext j r; simp [bihomogToPolyU_apply]
  simp only [Function.comp_apply, bihomogVRes_apply, ← coeff_map,
    ← Polynomial.coe_mapRingHom, binFormRes_map, h1, h2]

/-- Ring homomorphism functoriality of `bihomogVDisc`. -/
theorem bihomogVDisc_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) :
    φ ∘ bihomogVDisc G = bihomogVDisc (fun i j ↦ φ (G i j)) := by
  ext k
  have h1 : (Polynomial.mapRingHom φ ∘ bihomogToPolyU G) =
      bihomogToPolyU (fun i j ↦ φ (G i j)) := by ext j r; simp [bihomogToPolyU_apply]
  simp only [Function.comp_apply, bihomogVDisc_apply, ← coeff_map,
    ← Polynomial.coe_mapRingHom, binFormDisc_map, h1]

/-- Evaluation of the vertical resultant at any `(u₀, u₁)` equals the resultant of the fibers. -/
theorem binFormEval_bihomogVRes {R : Type*} [CommRing R] {m₁ d₁ m₂ d₂ : ℕ}
    (G₁ : Fin (m₁ + 1) → Fin (d₁ + 1) → R) (G₂ : Fin (m₂ + 1) → Fin (d₂ + 1) → R)
    (u₀ u₁ : R) :
    binFormEval (bihomogVRes G₁ G₂) u₀ u₁ =
      binFormRes (bihomogFiber G₁ u₀ u₁) (bihomogFiber G₂ u₀ u₁) := by
  let k : Fin (d₁ + d₂) → ℕ := fun j ↦ j.addCases (fun _ ↦ m₂) (fun _ ↦ m₁)
  have hsum : ∑ j : Fin (d₁ + d₂), k j = m₁ * d₂ + m₂ * d₁ := by
    simp [k, Fin.sum_univ_add, mul_comm, add_comm]
  have hcast : ∀ {a b : ℕ}, a = b → ∀ p : R[X],
      binFormEval (polyToBinForm a p) u₀ u₁ = binFormEval (polyToBinForm b p) u₀ u₁ := by
    rintro a _ rfl p; rfl
  rw [bihomogVRes_def, binFormRes_def, binFormRes_def, resultant, resultant, ← hsum,
    evalBin_det _ k (sylvester_bihomog_deg _ _
      (natDegree_coeff_bihomog_le G₁) (natDegree_coeff_bihomog_le G₂))]
  congr 1
  ext i j
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Matrix.of_apply, sylvester, Fin.addCases_left]
    rw [hcast (show k (Fin.castAdd d₂ j₁) = m₂ from Fin.addCases_left _)]
    split_ifs
    · exact evalBin_coeff_bihomog G₂ _ u₀ u₁
    · exact evalBin_zero m₂ u₀ u₁
  | right j₂ =>
    simp only [Matrix.of_apply, sylvester, Fin.addCases_right]
    rw [hcast (show k (Fin.natAdd d₁ j₂) = m₁ from Fin.addCases_right _)]
    split_ifs
    · exact evalBin_coeff_bihomog G₁ _ u₀ u₁
    · exact evalBin_zero m₁ u₀ u₁

/-- Evaluation of the vertical discriminant at any `(u₀, u₁)` equals the fiber discriminant. -/
theorem binFormEval_bihomogVDisc {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) (u₀ u₁ : R) :
    binFormEval (bihomogVDisc G) u₀ u₁ = binFormDisc d (bihomogFiber G u₀ u₁) := by
  let k : Fin ((d - 1) + (d - 1)) → ℕ := fun _ ↦ m
  have hsum : ∑ j : Fin ((d - 1) + (d - 1)), k j = m * (2 * d - 2) := by
    simp only [k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [mul_comm]; congr 1; lia
  rw [bihomogVDisc_def, binFormDisc_def, binFormDisc_def, homogDisc_def, homogDisc_def,
    resultant, resultant, ← hsum]
  have hM : ∀ i j : Fin ((d - 1) + (d - 1)),
      (sylvester (eulerDeriv0 (toPoly (bihomogToPolyU G)))
        (eulerDeriv1 d (toPoly (bihomogToPolyU G))) (d - 1) (d - 1) i j).natDegree ≤ k j := by
    intro i j
    refine (sylvester_bihomog_deg (m₁ := m) (m₂ := m) (d₁ := d - 1) (d₂ := d - 1) _ _
      (fun r ↦ ?_) (fun r ↦ ?_) i j).trans ?_
    · rw [coeff_eulerDeriv0, mul_comm, show (r : R[X]) + 1 = C ((r : R) + 1) by simp]
      exact (natDegree_C_mul_le _ _).trans (natDegree_coeff_bihomog_le G _)
    · rw [coeff_eulerDeriv1, show (d : R[X]) - (r : R[X]) = C ((d : R) - (r : R)) by simp]
      exact (natDegree_C_mul_le _ _).trans (natDegree_coeff_bihomog_le G _)
    · dsimp only [k]; unfold Fin.addCases; split_ifs <;> simp
  rw [evalBin_det _ k hM]
  congr 1
  ext i j
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Matrix.of_apply, sylvester, Fin.addCases_left, k]
    split_ifs
    · rw [coeff_eulerDeriv1, coeff_eulerDeriv1,
        show (d : R[X]) - ((i - j₁ : ℕ) : R[X]) = C ((d : R) - ((i - j₁ : ℕ) : R)) by simp,
        evalBin_C_mul, evalBin_coeff_bihomog]
    · exact evalBin_zero m u₀ u₁
  | right j₂ =>
    simp only [Matrix.of_apply, sylvester, Fin.addCases_right, k]
    split_ifs
    · rw [coeff_eulerDeriv0, coeff_eulerDeriv0, mul_comm _ (((i - j₂ : ℕ) : R[X]) + 1),
        show ((i - j₂ : ℕ) : R[X]) + 1 = C (((i - j₂ : ℕ) : R) + 1) by simp,
        evalBin_C_mul, evalBin_coeff_bihomog, mul_comm]
    · exact evalBin_zero m u₀ u₁

private lemma bihomogFiber_smul {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) (c u₀ u₁ : R) :
    bihomogFiber G (c * u₀) (c * u₁) = fun j ↦ c ^ m * bihomogFiber G u₀ u₁ j := by
  ext j; simp [bihomogFiber_apply, binFormEval_smul]

private lemma bihomogFiber_revU {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) (u₀ u₁ : R) :
    bihomogFiber (bihomogRevU G) u₀ u₁ = bihomogFiber G u₁ u₀ := by
  ext j
  have hrev : (fun i ↦ bihomogRevU G i j) = binFormRev (fun i ↦ G i j) := by ext i; simp
  rw [bihomogFiber_apply, bihomogFiber_apply, hrev, binFormEval_rev]

private lemma binFormEval_toPoly_C {R : Type*} [CommRing R] {D : ℕ} (H : Fin (D + 1) → R) :
    binFormEval (C ∘ H) X 1 = toPoly H := by
  rw [binFormEval_one, toPoly_def, toPoly_def, ← coe_evalRingHom, map_sum]
  simp [coe_evalRingHom]

private lemma bihomogVRes_revU {R : Type*} [CommRing R] {m₁ d₁ m₂ d₂ : ℕ}
    (G₁ : Fin (m₁ + 1) → Fin (d₁ + 1) → R) (G₂ : Fin (m₂ + 1) → Fin (d₂ + 1) → R) :
    bihomogVRes (bihomogRevU G₁) (bihomogRevU G₂) = binFormRev (bihomogVRes G₁ G₂) := by
  have hpoly : toPoly (bihomogVRes (bihomogRevU G₁) (bihomogRevU G₂)) =
      toPoly (binFormRev (bihomogVRes G₁ G₂)) := by
    rw [← binFormEval_toPoly_C, ← binFormEval_toPoly_C, bihomogVRes_map, binFormEval_bihomogVRes]
    have h1 := bihomogFiber_revU (fun i j ↦ C (G₁ i j)) X (1 : R[X])
    have h2 := bihomogFiber_revU (fun i j ↦ C (G₂ i j)) X (1 : R[X])
    change binFormRes (bihomogFiber (bihomogRevU fun i j ↦ C (G₁ i j)) X 1)
      (bihomogFiber (bihomogRevU fun i j ↦ C (G₂ i j)) X 1) = _
    rw [h1, h2, ← binFormEval_bihomogVRes, ← bihomogVRes_map, ← binFormEval_rev]
    congr 1; ext k; simp
  rw [← polyToBinForm_toPoly (bihomogVRes (bihomogRevU G₁) (bihomogRevU G₂)), hpoly,
    polyToBinForm_toPoly]

private lemma bihomogVDisc_revU {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) :
    bihomogVDisc (bihomogRevU G) = binFormRev (bihomogVDisc G) := by
  have hpoly : toPoly (bihomogVDisc (bihomogRevU G)) = toPoly (binFormRev (bihomogVDisc G)) := by
    rw [← binFormEval_toPoly_C, ← binFormEval_toPoly_C, bihomogVDisc_map, binFormEval_bihomogVDisc]
    have h1 := bihomogFiber_revU (fun i j ↦ C (G i j)) X (1 : R[X])
    change binFormDisc d (bihomogFiber (bihomogRevU fun i j ↦ C (G i j)) X 1) = _
    rw [h1, ← binFormEval_bihomogVDisc, ← bihomogVDisc_map, ← binFormEval_rev]
    congr 1; ext k; simp
  rw [← polyToBinForm_toPoly (bihomogVDisc (bihomogRevU G)), hpoly, polyToBinForm_toPoly]

/-! ### Projective Root Counting over `ℂ` -/

private lemma isCoprime_X_sub_C {K : Type*} [Field K] {a b : K} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) :=
  ⟨C (b - a)⁻¹, -C (b - a)⁻¹, by
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have h1 : C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b) =
        C ((b - a)⁻¹ * (b - a)) := by simp only [map_mul, map_sub]; ring
    rw [h1, inv_mul_cancel₀ hne, map_one]⟩

private noncomputable def projPtFin (r : ℂ) : Projectivization ℂ (Fin 2 → ℂ) :=
  Projectivization.mk ℂ (![r, 1] : Fin 2 → ℂ)
    (fun h ↦ (one_ne_zero (α := ℂ)) (by simpa using congr_fun h 1))

private noncomputable def projPtInf : Projectivization ℂ (Fin 2 → ℂ) :=
  Projectivization.mk ℂ (![1, 0] : Fin 2 → ℂ)
    (fun h ↦ (one_ne_zero (α := ℂ)) (by simpa using congr_fun h 0))

private lemma projPtFin_injective : Function.Injective projPtFin := by
  intro r₁ r₂ h
  unfold projPtFin at h
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨c, hc⟩ := h
  have h1 : (c : ℂ) = 1 := by
    simpa [Units.smul_def, Pi.smul_apply, smul_eq_mul] using congr_fun hc 1
  simpa [Units.smul_def, Pi.smul_apply, smul_eq_mul, h1] using (congr_fun hc 0).symm

private lemma projPtFin_ne_inf (r : ℂ) : projPtFin r ≠ projPtInf := by
  intro h
  unfold projPtFin projPtInf at h
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨c, hc⟩ := h
  have h1 := congr_fun hc 1
  simp [Pi.smul_apply] at h1

private lemma projPt_eq_inf_or_fin (p : Projectivization ℂ (Fin 2 → ℂ)) :
    p = projPtInf ∨ ∃ r : ℂ, p = projPtFin r := by
  by_cases h1 : p.rep 1 = 0
  · left
    have h0 : p.rep 0 ≠ 0 := fun h0 ↦ p.rep_ne_zero (by ext i; fin_cases i <;> assumption)
    rw [← Projectivization.mk_rep p, projPtInf, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (p.rep 0) h0, by ext i; fin_cases i <;> simp [Units.smul_def, h1]⟩
  · right
    refine ⟨p.rep 0 / p.rep 1, ?_⟩
    rw [← Projectivization.mk_rep p, projPtFin, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (p.rep 1) h1,
      by ext i; fin_cases i <;> simp [Units.smul_def, mul_div_cancel₀ _ h1]⟩

private lemma projPtFin_mem_binFormRoots {d : ℕ} (H : Fin (d + 1) → ℂ) (r : ℂ) :
    projPtFin r ∈ binFormRoots H ↔ (toPoly H).eval r = 0 := by
  rw [projPtFin, binFormEval_mk_eq_zero_iff]
  simp

private lemma projPtInf_mem_binFormRoots {d : ℕ} (H : Fin (d + 1) → ℂ) :
    projPtInf ∈ binFormRoots H ↔ H (Fin.last d) = 0 := by
  rw [projPtInf, binFormEval_mk_eq_zero_iff]
  simp

private lemma binFormRoots_smul {d : ℕ} (H : Fin (d + 1) → ℂ) {c : ℂ} (hc : c ≠ 0) :
    binFormRoots (fun j ↦ c * H j) = binFormRoots H := by
  ext p
  simp only [mem_binFormRoots, binFormEval_def]
  have hsum : ∑ k : Fin (d + 1), c * H k * p.rep 0 ^ k.1 * p.rep 1 ^ (d - k.1) =
      c * ∑ k : Fin (d + 1), H k * p.rep 0 ^ k.1 * p.rep 1 ^ (d - k.1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, mul_eq_zero, or_iff_right hc]

private lemma coeff_toPoly_last {R : Type*} [CommRing R] {d : ℕ} (H : Fin (d + 1) → R) :
    (toPoly H).coeff d = H (Fin.last d) := by
  simpa using coeff_toPoly_fin H (Fin.last d)

private lemma binFormRoots_eq_image_of_ne_zero {d : ℕ} {H : Fin (d + 1) → ℂ} (hH : H ≠ 0) :
    binFormRoots H =
      (projPtFin '' ((toPoly H).roots.toFinset : Set ℂ)) ∪
        (if (toPoly H).natDegree < d then {projPtInf} else ∅) := by
  have hp0 : toPoly H ≠ 0 := mt (toPoly_eq_zero_iff H).mp hH
  have hinf : projPtInf ∈ binFormRoots H ↔ (toPoly H).natDegree < d := by
    rw [projPtInf_mem_binFormRoots]
    constructor
    · intro hlast
      refine lt_of_le_of_ne (natDegree_toPoly_le H) fun hdeg ↦ ?_
      have hlc := leadingCoeff_ne_zero.mpr hp0
      rw [leadingCoeff, hdeg, coeff_toPoly_last] at hlc
      exact hlc hlast
    · intro hlt
      have := coeff_eq_zero_of_natDegree_lt hlt
      rwa [coeff_toPoly_last] at this
  ext p
  rcases projPt_eq_inf_or_fin p with rfl | ⟨r, rfl⟩
  · simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset]
    have hnot : ¬ ∃ x ∈ (toPoly H).roots, projPtFin x = projPtInf :=
      fun ⟨x, _, hx⟩ ↦ projPtFin_ne_inf x hx
    rw [or_iff_right hnot, hinf]
    split_ifs with hlt <;> simp [hlt]
  · simp only [projPtFin_mem_binFormRoots, Set.mem_union, Set.mem_image, Finset.mem_coe,
      Multiset.mem_toFinset, mem_roots hp0, IsRoot]
    have hnot : projPtFin r ∉ (if (toPoly H).natDegree < d then ({projPtInf} : Set _) else ∅) := by
      split_ifs <;> simp [projPtFin_ne_inf]
    rw [or_iff_left hnot]
    exact ⟨fun hr ↦ ⟨r, hr, rfl⟩, fun ⟨x, hx, hxr⟩ ↦ projPtFin_injective hxr ▸ hx⟩

private lemma ncard_binFormRoots_of_ne_zero {d : ℕ} {H : Fin (d + 1) → ℂ} (hH : H ≠ 0) :
    (binFormRoots H).ncard =
      (toPoly H).roots.toFinset.card + if (toPoly H).natDegree < d then 1 else 0 := by
  rw [binFormRoots_eq_image_of_ne_zero hH]
  set S : Set (Projectivization ℂ (Fin 2 → ℂ)) :=
    projPtFin '' ((toPoly H).roots.toFinset : Set ℂ)
  have hSfin : S.Finite := (toPoly H).roots.toFinset.finite_toSet.image projPtFin
  have hScard : S.ncard = (toPoly H).roots.toFinset.card := by
    rw [Set.ncard_image_of_injective _ projPtFin_injective, Set.ncard_coe_finset]
  split_ifs with hlt
  · have hdisj : Disjoint S {projPtInf} := Set.disjoint_singleton_right.mpr
      fun ⟨r, _, hr⟩ ↦ projPtFin_ne_inf r hr
    rw [Set.ncard_union_eq hdisj hSfin (Set.finite_singleton _), hScard, Set.ncard_singleton]
  · rw [Set.union_empty, hScard, add_zero]

private lemma squarefree_iff_roots_nodup_complex {p : ℂ[X]} (hp : p ≠ 0) :
    Squarefree p ↔ p.roots.Nodup := by
  constructor
  · intro hsq
    exact Polynomial.nodup_roots (PerfectField.separable_iff_squarefree.mpr hsq)
  · intro hnodup
    rw [← PerfectField.separable_iff_squarefree]
    by_contra hnot
    let g : ℂ[X] := EuclideanDomain.gcd p p.derivative
    have hg_dvd_p : g ∣ p := EuclideanDomain.gcd_dvd_left p p.derivative
    have hg_dvd_p' : g ∣ p.derivative := EuclideanDomain.gcd_dvd_right p p.derivative
    have hg_ne : g ≠ 0 := fun h0 ↦ hp (zero_dvd_iff.mp (h0 ▸ hg_dvd_p))
    have hg_nunit : ¬ IsUnit g := by
      rintro ⟨u, hu⟩
      apply hnot
      refine ⟨↑u⁻¹ * EuclideanDomain.gcdA p p.derivative,
        ↑u⁻¹ * EuclideanDomain.gcdB p p.derivative, ?_⟩
      have hbez : g = p * EuclideanDomain.gcdA p p.derivative +
          p.derivative * EuclideanDomain.gcdB p p.derivative :=
        EuclideanDomain.gcd_eq_gcd_ab p p.derivative
      calc ↑u⁻¹ * EuclideanDomain.gcdA p p.derivative * p +
            ↑u⁻¹ * EuclideanDomain.gcdB p p.derivative * p.derivative
          = ↑u⁻¹ * (p * EuclideanDomain.gcdA p p.derivative +
              p.derivative * EuclideanDomain.gcdB p p.derivative) := by ring
        _ = ↑u⁻¹ * (u : ℂ[X]) := by rw [← hbez, hu]
        _ = 1 := Units.inv_mul u
    have hg_deg : 0 < g.degree := Polynomial.degree_pos_of_ne_zero_of_nonunit hg_ne hg_nunit
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g hg_deg.ne'
    have hrp : (X - C r) ∣ p := (dvd_iff_isRoot.mpr hr).trans hg_dvd_p
    have hrp' : (X - C r) ∣ p.derivative := (dvd_iff_isRoot.mpr hr).trans hg_dvd_p'
    obtain ⟨q, hq⟩ := hrp
    have hrq : (X - C r) ∣ q := by
      rw [hq, derivative_mul, derivative_X_sub_C, one_mul] at hrp'
      exact (dvd_add_left (dvd_mul_right (X - C r) q.derivative)).mp hrp'
    obtain ⟨q₁, rfl⟩ := hrq
    have hsq_dvd : (X - C r) ^ 2 ∣ p := ⟨q₁, by rw [hq, sq, mul_assoc]⟩
    have hmult : 2 ≤ p.roots.count r := by
      rw [count_roots, Polynomial.le_rootMultiplicity_iff hp]
      exact hsq_dvd
    have hle1 : p.roots.count r ≤ 1 := by
      rw [Multiset.count_eq_of_nodup hnodup]
      split_ifs <;> lia
    lia

private lemma nodup_of_toFinset_card_eq {α : Type*} [DecidableEq α] {s : Multiset α}
    (h : s.toFinset.card = s.card) : s.Nodup := by
  rw [Multiset.card_toFinset] at h
  have hdedup : s.dedup = s := Multiset.eq_of_le_of_card_le (Multiset.dedup_le s) h.ge
  rw [← hdedup]
  exact Multiset.nodup_dedup s

/-- A complex degree-`d` binary form (`d ≥ 2`) with nonzero homogeneous discriminant has exactly `d`
distinct projective roots. -/
theorem card_binFormRoots_eq_of_binFormDisc_ne_zero {d : ℕ} (hd : 2 ≤ d)
    (H : Fin (d + 1) → ℂ) (hdisc : binFormDisc d H ≠ 0) :
    (binFormRoots H).ncard = d := by
  rw [binFormDisc_def, homogDisc_ne_zero_iff hd (natDegree_toPoly_le H)] at hdisc
  rcases hdisc with ⟨hdeg, hsq⟩
  have hp0 : toPoly H ≠ 0 := hsq.ne_zero
  have hH0 : H ≠ 0 := mt (toPoly_eq_zero_iff H).mpr hp0
  have hnodup : (toPoly H).roots.Nodup := (squarefree_iff_roots_nodup_complex hp0).mp hsq
  have hcard : (toPoly H).roots.toFinset.card = (toPoly H).natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits (toPoly H))]
  rw [ncard_binFormRoots_of_ne_zero hH0, hcard]
  rcases hdeg with h | h
  · simp [h]
  · simp [h]; lia

/-- A complex degree-`d` binary form (`d ≥ 2`) whose dehomogenization is squarefree of exact degree
`d` has nonzero homogeneous discriminant. -/
theorem binFormDisc_ne_zero_of_natDegree_eq_of_squarefree {d : ℕ} (hd : 2 ≤ d)
    (H : Fin (d + 1) → ℂ) (hdeg : (toPoly H).natDegree = d) (hsq : Squarefree (toPoly H)) :
    binFormDisc d H ≠ 0 := by
  rw [binFormDisc_def, homogDisc_ne_zero_iff hd (natDegree_toPoly_le H)]
  exact ⟨Or.inl hdeg, hsq⟩

private lemma binFormDisc_rev_ne_zero {d : ℕ} (hd : 2 ≤ d) (H : Fin (d + 1) → ℂ)
    (hdisc : binFormDisc d H ≠ 0) : binFormDisc d (binFormRev H) ≠ 0 := by
  have hH0 : H ≠ 0 := by
    intro h; subst h
    rw [binFormDisc_def, homogDisc_ne_zero_iff hd (natDegree_toPoly_le _)] at hdisc
    exact hdisc.2.ne_zero (by simp [toPoly_eq_zero_iff])
  have hRev0 : binFormRev H ≠ 0 := fun h ↦ hH0 (by ext k; simpa using congr_fun h k.rev)
  have hcardH : (binFormRoots H).ncard = d :=
    card_binFormRoots_eq_of_binFormDisc_ne_zero hd H hdisc
  let swapLin : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (Equiv.swap (0 : Fin 2) 1)
  let swapProj : Projectivization ℂ (Fin 2 → ℂ) ≃ Projectivization ℂ (Fin 2 → ℂ) :=
    { toFun := Projectivization.map swapLin.toLinearMap swapLin.injective
      invFun := Projectivization.map swapLin.toLinearMap swapLin.injective
      left_inv := fun p ↦ by
        induction p using Projectivization.ind with | h v hv =>
        simp only [Projectivization.map_mk]; congr 1; ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by
        induction p using Projectivization.ind with | h v hv =>
        simp only [Projectivization.map_mk]; congr 1; ext i; fin_cases i <;> rfl }
  have himg : swapProj '' binFormRoots H = binFormRoots (binFormRev H) := by
    ext p
    induction p using Projectivization.ind with | h v hv =>
    constructor
    · rintro ⟨q, hq, hEq⟩
      rw [← hEq]
      induction q using Projectivization.ind with | h w hw =>
      simp only [swapProj, Equiv.coe_fn_mk, Projectivization.map_mk]
      rw [binFormEval_mk_eq_zero_iff] at hq ⊢
      simpa [swapLin, binFormEval_rev] using hq
    · intro hp
      refine ⟨swapProj (Projectivization.mk ℂ v hv), ?_, swapProj.apply_symm_apply _⟩
      simp only [swapProj, Equiv.coe_fn_mk, Projectivization.map_mk]
      rw [binFormEval_mk_eq_zero_iff] at hp ⊢
      simpa [swapLin, binFormEval_rev] using hp
  have hcardRev : (binFormRoots (binFormRev H)).ncard = d := by
    rw [← himg, Set.ncard_image_of_injective _ swapProj.injective, hcardH]
  rw [ncard_binFormRoots_of_ne_zero hRev0] at hcardRev
  have hp0 : toPoly (binFormRev H) ≠ 0 := mt (toPoly_eq_zero_iff _).mp hRev0
  have hroots_card : (toPoly (binFormRev H)).roots.card = (toPoly (binFormRev H)).natDegree :=
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _)).symm
  have hle : (toPoly (binFormRev H)).roots.toFinset.card ≤ (toPoly (binFormRev H)).natDegree := by
    rw [← hroots_card]; exact Multiset.toFinset_card_le _
  have hdeg_le : (toPoly (binFormRev H)).natDegree ≤ d := natDegree_toPoly_le _
  rw [binFormDisc_def, homogDisc_ne_zero_iff hd hdeg_le]
  split_ifs at hcardRev with hlt
  · exact ⟨Or.inr (by lia), (squarefree_iff_roots_nodup_complex hp0).mpr
      (nodup_of_toFinset_card_eq (by lia))⟩
  · exact ⟨Or.inl (by lia), (squarefree_iff_roots_nodup_complex hp0).mpr
      (nodup_of_toFinset_card_eq (by lia))⟩

/-! ### Corank-2 Consequences for Bihomogeneous Resultants and Discriminants -/

private lemma toPoly_bihomogFiber_one {R : Type*} [CommRing R] {m d : ℕ}
    (G : Fin (m + 1) → Fin (d + 1) → R) (a : R) :
    toPoly (bihomogFiber G a 1) = (toPoly (bihomogToPolyU G)).map (evalRingHom a) := by
  rw [toPoly_map]; congr 1; ext j; simp [bihomogFiber_apply, bihomogToPolyU_apply]

private lemma not_sq_sub_dvd_of_squarefree {K : Type*} [Field K] {f : K[X]}
    (hf : Squarefree f) (a : K) : ¬ (X - C a) ^ 2 ∣ f := by
  intro hdvd
  rw [sq] at hdvd
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (hf (X - C a) hdvd)
  simp at hdeg

private lemma subsingleton_common_roots_at_one
    {m₁ d₁ m₂ d₂ : ℕ} (hm₁ : 1 ≤ m₁) (hd₁ : 1 ≤ d₁) (hm₂ : 1 ≤ m₂) (hd₂ : 1 ≤ d₂)
    (G₁ : Fin (m₁ + 1) → Fin (d₁ + 1) → ℂ) (G₂ : Fin (m₂ + 1) → Fin (d₂ + 1) → ℂ)
    (hdisc : binFormDisc (m₁ * d₂ + m₂ * d₁) (bihomogVRes G₁ G₂) ≠ 0) (a : ℂ) :
    (binFormRoots (bihomogFiber G₁ a 1) ∩ binFormRoots (bihomogFiber G₂ a 1)).Subsingleton := by
  have hD : 2 ≤ m₁ * d₂ + m₂ * d₁ := by
    have h1 : 1 ≤ m₁ * d₂ := Nat.mul_pos (by lia) (by lia)
    have h2 : 1 ≤ m₂ * d₁ := Nat.mul_pos (by lia) (by lia)
    lia
  rw [binFormDisc_def, toPoly_bihomogVRes,
    homogDisc_ne_zero_iff hD (natDegree_binFormRes_bihomogToPolyU_le G₁ G₂)] at hdisc
  have hndvd : ¬ (X - C a) ^ 2 ∣ binFormRes (bihomogToPolyU G₁) (bihomogToPolyU G₂) :=
    not_sq_sub_dvd_of_squarefree hdisc.2 a
  intro x hx y hy
  by_contra hxy
  set H₁ := bihomogFiber G₁ a 1
  set H₂ := bihomogFiber G₂ a 1
  set P₁ := toPoly (bihomogToPolyU G₁)
  set P₂ := toPoly (bihomogToPolyU G₂)
  have hp1 : P₁.map (evalRingHom a) = toPoly H₁ := (toPoly_bihomogFiber_one G₁ a).symm
  have hp2 : P₂.map (evalRingHom a) = toPoly H₂ := (toPoly_bihomogFiber_one G₂ a).symm
  have hsub : ∀ r : ℂ, projPtFin r ∈ binFormRoots H₁ ∩ binFormRoots H₂ →
      (X - C r) ∣ toPoly H₁ ∧ (X - C r) ∣ toPoly H₂ := fun r hr ↦ by
    rw [Set.mem_inter_iff, projPtFin_mem_binFormRoots, projPtFin_mem_binFormRoots] at hr
    exact ⟨dvd_iff_isRoot.mpr hr.1, dvd_iff_isRoot.mpr hr.2⟩
  have hdeg_lt : ∀ {d : ℕ} (hd : 1 ≤ d) (H : Fin (d + 1) → ℂ),
      H (Fin.last d) = 0 → (toPoly H).natDegree ≤ d - 1 := fun hd H hlast ↦ by
    refine Nat.le_sub_one_of_lt (lt_of_le_of_ne (natDegree_toPoly_le H) fun hdeg ↦ ?_)
    by_cases h0 : toPoly H = 0
    · simp [h0] at hdeg; lia
    · have hlc := leadingCoeff_ne_zero.mpr h0
      rw [leadingCoeff, hdeg, coeff_toPoly_last] at hlc
      exact hlc hlast
  have hcase_inf_fin : ∀ r : ℂ, projPtInf ∈ binFormRoots H₁ ∩ binFormRoots H₂ →
      projPtFin r ∈ binFormRoots H₁ ∩ binFormRoots H₂ → False := by
    intro r hinf hfin
    rw [Set.mem_inter_iff, projPtInf_mem_binFormRoots, projPtInf_mem_binFormRoots] at hinf
    have hd₁_le := hdeg_lt hd₁ H₁ hinf.1
    have hd₂_le := hdeg_lt hd₂ H₂ hinf.2
    obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := hsub r hfin
    apply hndvd
    rw [binFormRes_def, resultant]
    apply sq_sub_dvd_det_of_corank_ge_two _ a
    have hmap : (sylvester P₁ P₂ d₁ d₂).map (evalRingHom a) =
        sylvester (toPoly H₁) (toPoly H₂) d₁ d₂ := by
      rw [← hp1, ← hp2, sylvester_map_map]; rfl
    rw [hmap]
    refine sylvester_corank_ge_two_of_common_factor (natDegree_toPoly_le H₁)
      (natDegree_toPoly_le H₂) (by lia) hq₁ hq₂ ?_ ?_
    · intro hq₁0
      have hdeg := congr_arg natDegree hq₁
      rw [natDegree_mul (X_sub_C_ne_zero r) hq₁0, natDegree_X_sub_C] at hdeg; lia
    · intro hq₂0
      have hdeg := congr_arg natDegree hq₂
      rw [natDegree_mul (X_sub_C_ne_zero r) hq₂0, natDegree_X_sub_C] at hdeg; lia
  rcases projPt_eq_inf_or_fin x with rfl | ⟨r₁, rfl⟩
  · rcases projPt_eq_inf_or_fin y with rfl | ⟨r₂, rfl⟩
    · exact hxy rfl
    · exact hcase_inf_fin r₂ hx hy
  · rcases projPt_eq_inf_or_fin y with rfl | ⟨r₂, rfl⟩
    · exact hcase_inf_fin r₁ hy hx
    · have hrne : r₁ ≠ r₂ := fun h ↦ hxy (by rw [h])
      obtain ⟨hd11, hd12⟩ := hsub r₁ hx
      obtain ⟨hd21, hd22⟩ := hsub r₂ hy
      have hcop := isCoprime_X_sub_C hrne
      have hgdeg : 2 ≤ ((X - C r₁) * (X - C r₂)).natDegree := by
        rw [natDegree_mul (X_sub_C_ne_zero r₁) (X_sub_C_ne_zero r₂),
          natDegree_X_sub_C, natDegree_X_sub_C]
      apply hndvd
      rw [binFormRes_def]
      exact sq_sub_dvd_resultant_of_common_factor P₁ P₂ a (by lia)
        (hp1 ▸ natDegree_toPoly_le H₁) (hp2 ▸ natDegree_toPoly_le H₂) hgdeg
        (hp1 ▸ hcop.mul_dvd hd11 hd21) (hp2 ▸ hcop.mul_dvd hd12 hd22)

private lemma ncard_le_one_of_subsingleton {α : Type*} {s : Set α} (hs : s.Subsingleton) :
    s.ncard ≤ 1 := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp

/-- If the vertical resultant of two bihomogeneous forms has nonzero homogeneous discriminant,
then for every nonzero `(u₀, u₁) ∈ ℂ²`, the two fibers have at most one common projective root. -/
theorem card_common_roots_le_one_of_binFormDisc_bihomogVRes_ne_zero
    {m₁ d₁ m₂ d₂ : ℕ} (hm₁ : 1 ≤ m₁) (hd₁ : 1 ≤ d₁) (hm₂ : 1 ≤ m₂) (hd₂ : 1 ≤ d₂)
    (G₁ : Fin (m₁ + 1) → Fin (d₁ + 1) → ℂ) (G₂ : Fin (m₂ + 1) → Fin (d₂ + 1) → ℂ)
    (hdisc : binFormDisc (m₁ * d₂ + m₂ * d₁) (bihomogVRes G₁ G₂) ≠ 0)
    (u₀ u₁ : ℂ) (hu : (u₀, u₁) ≠ (0, 0)) :
    (binFormRoots (bihomogFiber G₁ u₀ u₁) ∩ binFormRoots (bihomogFiber G₂ u₀ u₁)).ncard ≤ 1 := by
  refine ncard_le_one_of_subsingleton ?_
  by_cases hu₁ : u₁ = 0
  · subst hu₁
    have hu₀ : u₀ ≠ 0 := fun h ↦ hu (by simp [h])
    have hD : 2 ≤ m₁ * d₂ + m₂ * d₁ := by
      have h1 : 1 ≤ m₁ * d₂ := Nat.mul_pos (by lia) (by lia)
      have h2 : 1 ≤ m₂ * d₁ := Nat.mul_pos (by lia) (by lia)
      lia
    have hdisc_rev : binFormDisc (m₁ * d₂ + m₂ * d₁)
        (bihomogVRes (bihomogRevU G₁) (bihomogRevU G₂)) ≠ 0 := by
      rw [bihomogVRes_revU]; exact binFormDisc_rev_ne_zero hD _ hdisc
    have hf1 : bihomogFiber G₁ u₀ 0 = fun j ↦ u₀ ^ m₁ * bihomogFiber (bihomogRevU G₁) 0 1 j := by
      rw [bihomogFiber_revU]
      simpa using bihomogFiber_smul G₁ u₀ 1 0
    have hf2 : bihomogFiber G₂ u₀ 0 = fun j ↦ u₀ ^ m₂ * bihomogFiber (bihomogRevU G₂) 0 1 j := by
      rw [bihomogFiber_revU]
      simpa using bihomogFiber_smul G₂ u₀ 1 0
    rw [hf1, hf2, binFormRoots_smul _ (pow_ne_zero _ hu₀), binFormRoots_smul _ (pow_ne_zero _ hu₀)]
    exact subsingleton_common_roots_at_one hm₁ hd₁ hm₂ hd₂
      (bihomogRevU G₁) (bihomogRevU G₂) hdisc_rev 0
  · have hf1 : bihomogFiber G₁ u₀ u₁ = fun j ↦ u₁ ^ m₁ * bihomogFiber G₁ (u₀ / u₁) 1 j := by
      simpa [mul_div_cancel₀ _ hu₁] using bihomogFiber_smul G₁ u₁ (u₀ / u₁) 1
    have hf2 : bihomogFiber G₂ u₀ u₁ = fun j ↦ u₁ ^ m₂ * bihomogFiber G₂ (u₀ / u₁) 1 j := by
      simpa [mul_div_cancel₀ _ hu₁] using bihomogFiber_smul G₂ u₁ (u₀ / u₁) 1
    rw [hf1, hf2, binFormRoots_smul _ (pow_ne_zero _ hu₁), binFormRoots_smul _ (pow_ne_zero _ hu₁)]
    exact subsingleton_common_roots_at_one hm₁ hd₁ hm₂ hd₂ G₁ G₂ hdisc (u₀ / u₁)

private lemma pow_sub_one_dvd_derivative {K : Type*} [Field K] (p : K[X]) (r : K) (k : ℕ)
    (hdvd : (X - C r) ^ k ∣ p) : (X - C r) ^ (k - 1) ∣ p.derivative := by
  cases k with
  | zero => simp
  | succ k =>
    rcases hdvd with ⟨q, rfl⟩
    rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one, pow_succ]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

private lemma card_roots_ge_sub_one_at_one {m d : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d)
    (G : Fin (m + 1) → Fin (d + 1) → ℂ)
    (hdisc : binFormDisc (m * (2 * d - 2)) (bihomogVDisc G) ≠ 0) (a : ℂ) :
    bihomogFiber G a 1 ≠ 0 ∧ d - 1 ≤ (binFormRoots (bihomogFiber G a 1)).ncard := by
  have hD : 2 ≤ m * (2 * d - 2) := by
    calc 2 ≤ 1 * (2 * d - 2) := by lia
      _ ≤ m * (2 * d - 2) := Nat.mul_le_mul_right _ hm
  rw [binFormDisc_def, toPoly_bihomogVDisc,
    homogDisc_ne_zero_iff hD (natDegree_binFormDisc_bihomogToPolyU_le G)] at hdisc
  have hndvd : ¬ (X - C a) ^ 2 ∣ binFormDisc d (bihomogToPolyU G) :=
    not_sq_sub_dvd_of_squarefree hdisc.2 a
  set H := bihomogFiber G a 1
  set P := toPoly (bihomogToPolyU G)
  set p := toPoly H
  have hP_eval : P.map (evalRingHom a) = p := (toPoly_bihomogFiber_one G a).symm
  have hno_cor : ¬ ∃ v w : Fin ((d - 1) + (d - 1)) → ℂ, LinearIndependent ℂ ![v, w] ∧
      sylvester (eulerDeriv0 p) (eulerDeriv1 d p) (d - 1) (d - 1) *ᵥ v = 0 ∧
      sylvester (eulerDeriv0 p) (eulerDeriv1 d p) (d - 1) (d - 1) *ᵥ w = 0 := by
    intro hker
    apply hndvd
    rw [binFormDisc_def, homogDisc_def, resultant]
    apply sq_sub_dvd_det_of_corank_ge_two _ a
    have hmap : (sylvester (eulerDeriv0 P) (eulerDeriv1 d P) (d - 1) (d - 1)).map
        (evalRingHom a) = sylvester (eulerDeriv0 p) (eulerDeriv1 d p) (d - 1) (d - 1) := by
      rw [← hP_eval, eulerDeriv0_map, eulerDeriv1_map, sylvester_map_map]; rfl
    rwa [hmap]
  have hp0 : p ≠ 0 := by
    intro hp0
    apply hno_cor
    exact sylvester_corank_ge_two_of_common_factor
      (natDegree_eulerDeriv0_le (natDegree_toPoly_le H))
      (natDegree_eulerDeriv1_le (natDegree_toPoly_le H)) (by lia)
      (g := 1) (p₁ := 0) (q₁ := 0) (by simp [eulerDeriv0_def, hp0])
      (by simp [eulerDeriv1_def, hp0]) (by simp) (by simp)
  have hH0 : H ≠ 0 := mt (toPoly_eq_zero_iff H).mpr hp0
  refine ⟨hH0, ?_⟩
  by_contra hlt
  push Not at hlt
  have hcard_le : (binFormRoots H).ncard ≤ d - 2 := by lia
  rw [ncard_binFormRoots_of_ne_zero hH0] at hcard_le
  change p.roots.toFinset.card + (if p.natDegree < d then 1 else 0) ≤ d - 2 at hcard_le
  set s := p.roots.toFinset
  set g : ℂ[X] := ∏ r ∈ s, (X - C r) ^ (p.roots.count r - 1)
  have hg_ne : g ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _).ne_zero
  have hg_deg : g.natDegree = ∑ r ∈ s, (p.roots.count r - 1) := by
    rw [natDegree_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hg_sum : g.natDegree + s.card = p.natDegree := by
    rw [hg_deg, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    have h1 : ∑ r ∈ s, (p.roots.count r - 1 + 1) = ∑ r ∈ s, p.roots.count r :=
      Finset.sum_congr rfl fun r hr ↦ by
        have hpos : 0 < p.roots.count r := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
        lia
    rw [h1, Multiset.toFinset_sum_count_eq,
      ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)]
  have hpair : Set.Pairwise (s : Set ℂ)
      (fun r₁ r₂ ↦ IsCoprime ((X - C r₁) ^ (p.roots.count r₁ - 1))
        ((X - C r₂) ^ (p.roots.count r₂ - 1))) :=
    fun r₁ _ r₂ _ hne ↦ ((isCoprime_X_sub_C hne).pow_left).pow_right
  have hg_dvd_p : g ∣ p := Finset.prod_dvd_of_coprime hpair fun r _ ↦ by
    rw [count_roots]; exact (pow_dvd_pow _ (Nat.sub_le _ 1)).trans (pow_rootMultiplicity_dvd p r)
  have hg_dvd_p' : g ∣ p.derivative := Finset.prod_dvd_of_coprime hpair fun r _ ↦
    pow_sub_one_dvd_derivative p r (p.roots.count r)
      (by rw [count_roots]; exact pow_rootMultiplicity_dvd p r)
  have hg_dvd_0 : g ∣ eulerDeriv0 p := by rwa [eulerDeriv0_def]
  have hg_dvd_1 : g ∣ eulerDeriv1 d p := by
    rw [eulerDeriv1_def]
    exact dvd_sub (dvd_mul_of_dvd_right hg_dvd_p _) (dvd_mul_of_dvd_right hg_dvd_p' _)
  rcases hg_dvd_0 with ⟨q₀, hq₀⟩
  rcases hg_dvd_1 with ⟨q₁, hq₁⟩
  apply hno_cor
  refine sylvester_corank_ge_two_of_common_factor
    (natDegree_eulerDeriv0_le (natDegree_toPoly_le H))
    (natDegree_eulerDeriv1_le (natDegree_toPoly_le H)) (by lia) hq₀ hq₁ ?_ ?_
  · intro hq₀0
    have hdeg := congr_arg natDegree hq₀
    rw [natDegree_mul hg_ne hq₀0] at hdeg
    by_cases hlt_d : p.natDegree < d
    · simp only [hlt_d, ↓reduceIte] at hcard_le
      have h0le : (eulerDeriv0 p).natDegree ≤ p.natDegree := by
        rw [eulerDeriv0_def]; exact (natDegree_derivative_le p).trans (Nat.sub_le _ 1)
      lia
    · simp only [hlt_d, ↓reduceIte, add_zero] at hcard_le
      have hpeq : p.natDegree = d := le_antisymm (natDegree_toPoly_le H) (by lia)
      have h0le := natDegree_eulerDeriv0_le (natDegree_toPoly_le H)
      lia
  · intro hq₁0
    have hdeg := congr_arg natDegree hq₁
    rw [natDegree_mul hg_ne hq₁0] at hdeg
    by_cases hlt_d : p.natDegree < d
    · simp only [hlt_d, ↓reduceIte] at hcard_le
      have h1le := natDegree_eulerDeriv1_le_natDegree d p
      lia
    · simp only [hlt_d, ↓reduceIte, add_zero] at hcard_le
      have hpeq : p.natDegree = d := le_antisymm (natDegree_toPoly_le H) (by lia)
      have h1le := natDegree_eulerDeriv1_le (natDegree_toPoly_le H)
      lia

/-- If the vertical discriminant of a bidegree-`(m, d)` bihomogeneous form (`m ≥ 1`, `d ≥ 2`) has
nonzero homogeneous discriminant, then every fiber over a nonzero `(u₀, u₁) ∈ ℂ²` is nonzero and
has at least `d - 1` distinct projective roots. -/
theorem card_roots_ge_sub_one_of_binFormDisc_bihomogVDisc_ne_zero
    {m d : ℕ} (hm : 1 ≤ m) (hd : 2 ≤ d)
    (G : Fin (m + 1) → Fin (d + 1) → ℂ)
    (hdisc : binFormDisc (m * (2 * d - 2)) (bihomogVDisc G) ≠ 0)
    (u₀ u₁ : ℂ) (hu : (u₀, u₁) ≠ (0, 0)) :
    bihomogFiber G u₀ u₁ ≠ 0 ∧ d - 1 ≤ (binFormRoots (bihomogFiber G u₀ u₁)).ncard := by
  have hscale : ∀ {c : ℂ} (hc : c ≠ 0) (H H' : Fin (d + 1) → ℂ),
      (H = fun j ↦ c * H' j) → (H' ≠ 0 ∧ d - 1 ≤ (binFormRoots H').ncard) →
      H ≠ 0 ∧ d - 1 ≤ (binFormRoots H).ncard := fun hc H H' heq ⟨hne, hcard⟩ ↦ by
    refine ⟨fun h0 ↦
      hne (by ext j; exact (mul_eq_zero.mp (congr_fun (heq.symm.trans h0) j)).resolve_left hc),
      by rwa [heq, binFormRoots_smul _ hc]⟩
  by_cases hu₁ : u₁ = 0
  · subst hu₁
    have hu₀ : u₀ ≠ 0 := fun h ↦ hu (by simp [h])
    have hD : 2 ≤ m * (2 * d - 2) := by
      calc 2 ≤ 1 * (2 * d - 2) := by lia
        _ ≤ m * (2 * d - 2) := Nat.mul_le_mul_right _ hm
    have hdisc_rev : binFormDisc (m * (2 * d - 2)) (bihomogVDisc (bihomogRevU G)) ≠ 0 := by
      rw [bihomogVDisc_revU]; exact binFormDisc_rev_ne_zero hD _ hdisc
    exact hscale (pow_ne_zero m hu₀) _ _
      (by rw [bihomogFiber_revU]; simpa using bihomogFiber_smul G u₀ 1 0)
      (card_roots_ge_sub_one_at_one hm hd (bihomogRevU G) hdisc_rev 0)
  · exact hscale (pow_ne_zero m hu₁) _ _
      (by simpa [mul_div_cancel₀ _ hu₁] using bihomogFiber_smul G u₁ (u₀ / u₁) 1)
      (card_roots_ge_sub_one_at_one hm hd G hdisc (u₀ / u₁))

end

end Papers.arxiv_2503_10182
