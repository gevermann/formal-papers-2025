module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugce Pekacar Calci, Serhat Emirhan Soycan,
   "Rings with $\Delta$-quasipolarity Property", arXiv:2509.13885 (v1),
   https://arxiv.org/abs/2509.13885.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Jacobson.DeltaRadical.Dorroh
public import Papers.arxiv_2509_13885.StructuralProperties

/-!
# Dorroh Extensions, Polynomial/Matrix Obstructions, and the Rings $H_{(s,t)}(R)$

This module formalizes Theorem 2.24 through Theorem 2.27 of Section 2 of Tugce Pekacar Calci and
Serhat Emirhan Soycan, *"Rings with $\Delta$-quasipolarity Property"* (`arXiv:2509.13885v1`):
descent and ascent of $\Delta$-quasipolarity across general Dorroh extensions $D(R, V)$,
non-$\Delta$-quasipolarity of polynomial rings $R[X]$ and matrix rings $M_n(R)$ ($n \ge 2$),
and the subring $H_{(s,t)}(R) \subseteq M_3(R)$ together with its unit group, $\Delta$-radical
characterization, and equivalence $H_{(s,t)}(R)$ is $\Delta$-quasipolar iff $R$ is
$\Delta$-quasipolar.

## Main declarations

* `Papers.arxiv_2509_13885.DorrohExt`,
  `Papers.arxiv_2509_13885.claim_2_24_delta_subset`,
  `Papers.arxiv_2509_13885.theorem_2_24_1_descent`,
  `Papers.arxiv_2509_13885.theorem_2_24_2_ascent`.
* `Papers.arxiv_2509_13885.proposition_2_25_1_polynomial`,
  `Papers.arxiv_2509_13885.proposition_2_25_2_matrix`.
* `Papers.arxiv_2509_13885.hstSubring`, `Papers.arxiv_2509_13885.mem_hstSubring_iff`,
  `Papers.arxiv_2509_13885.hstMk`,
  `Papers.arxiv_2509_13885.isUnit_hstSubring_iff`,
  `Papers.arxiv_2509_13885.lemma_2_26_mem_deltaRadical_hstSubring_iff`,
  `Papers.arxiv_2509_13885.theorem_2_27_isDeltaQuasipolarRing_hstSubring_iff`.
* `Papers.arxiv_2509_13885.dorroh_nonvacuity`,
  `Papers.arxiv_2509_13885.hstSubring_nonvacuity`.

## Source correspondence

* `Rings_with__Delta_-quasipolarity_Property.tex`
  (`arXiv:2509.13885v1`):
  * Section 2, Theorem 2.24 & Claim (lines 392–424): `DorrohExt`, `claim_2_24_delta_subset`,
    `theorem_2_24_1_descent`, `theorem_2_24_2_ascent`.
  * Section 2, Proposition 2.25 (lines 430–440): `proposition_2_25_1_polynomial`,
    `proposition_2_25_2_matrix`.
  * Section 2, Definition of $H_{(s,t)}(R)$ (lines 474–482): `hstSubring`, `mem_hstSubring_iff`,
    `hstMk`, `isUnit_hstSubring_iff`.
  * Section 2, Lemma 2.26 (`\label{Hst}`, lines 483–501):
    `lemma_2_26_mem_deltaRadical_hstSubring_iff`.
  * Section 2, Theorem 2.27 (lines 503–523): `theorem_2_27_isDeltaQuasipolarRing_hstSubring_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_13885

open PaperLib
open scoped Polynomial

/-! ### Theorem 2.24: Dorroh Extensions $D(R, V)$ -/

section DorrohExtensions

/-- The Dorroh extension $D(R, V) = R \oplus V$ of a unital ring `R` by a non-unital
`(R, R)`-bimodule ring `V`. -/
abbrev DorrohExt (R V : Type*) :=
  Ring.DorrohExtension R V

variable {R V : Type*} [Ring R] [NonUnitalRing V] [Module R V] [Module Rᵐᵒᵖ V]
  [SMulCommClass R Rᵐᵒᵖ V] [Ring.IsDorrohBimodule R V]

/-- **Claim in Theorem 2.24**: when `V` is right quasi-regular
(`∀ v : V, ∃ w : V, v + w + v * w = 0`), every pair `(r, v)` with `r ∈ deltaRadical R` belongs to
`deltaRadical (DorrohExt R V)` ($D(\Delta(R), V) \subseteq \Delta(D(R, V))$). -/
theorem claim_2_24_delta_subset (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0)
    {r : R} (hr : r ∈ deltaRadical R) (v : V) :
    (⟨r, v⟩ : DorrohExt R V) ∈ deltaRadical (DorrohExt R V) :=
  (Ring.DorrohExtension.mem_deltaRadical_iff hqr).mpr hr

/-- **Theorem 2.24(1)**: if `DorrohExt R V` is $\Delta$-quasipolar, then `R` is
$\Delta$-quasipolar. -/
theorem theorem_2_24_1_descent [IsDeltaQuasipolarRing (DorrohExt R V)] :
    IsDeltaQuasipolarRing R :=
  Ring.DorrohExtension.isDeltaQuasipolarRing_of_dorrohExtension R V

/-- **Theorem 2.24(2)**: if `R` is $\Delta$-quasipolar, every idempotent `e : R` centralizes `V`
(`e • v = MulOpposite.op e • v`), and `V` is right quasi-regular, then `DorrohExt R V` is
$\Delta$-quasipolar. -/
theorem theorem_2_24_2_ascent [IsDeltaQuasipolarRing R]
    (hidem : ∀ e : R, IsIdempotentElem e → ∀ v : V, e • v = MulOpposite.op e • v)
    (hqr : ∀ v : V, ∃ w : V, v + w + v * w = 0) :
    IsDeltaQuasipolarRing (DorrohExt R V) :=
  Ring.DorrohExtension.isDeltaQuasipolarRing_of_base hidem hqr

end DorrohExtensions

/-! ### Proposition 2.25: Polynomial and Matrix Obstructions -/

section PolynomialAndMatrixObstructions

/-- **Proposition 2.25(1)**: for any nontrivial ring `R`, the polynomial ring `R[X]` is not
$\Delta$-quasipolar. -/
theorem proposition_2_25_1_polynomial (R : Type*) [Ring R] [Nontrivial R] :
    ¬ IsDeltaQuasipolarRing R[X] :=
  Polynomial.not_isDeltaQuasipolarRing

/-- **Proposition 2.25(2)**: for any nontrivial ring `R` and any `2 ≤ n`, the matrix ring
`Matrix (Fin n) (Fin n) R` is not $\Delta$-quasipolar. -/
theorem proposition_2_25_2_matrix (R : Type*) [Ring R] [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsDeltaQuasipolarRing (Matrix (Fin n) (Fin n) R) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact Matrix.not_isDeltaQuasipolarRing

end PolynomialAndMatrixObstructions

/-! ### The Subring $H_{(s,t)}(R)$, Lemma 2.26, and Theorem 2.27 -/

section HstRing

private def hstRaw {R : Type*} [Zero R] (a c d e f : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 1, 0 => c
    | 1, 1 => d
    | 1, 2 => e
    | 2, 2 => f
    | _, _ => 0

private lemma hstRaw_eq_of_mem {R : Type*} [Zero R] {M : Matrix (Fin 3) (Fin 3) R}
    (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h20 : M 2 0 = 0) (h21 : M 2 1 = 0) :
    M = hstRaw (M 0 0) (M 1 0) (M 1 1) (M 1 2) (M 2 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hstRaw, h01, h02, h20, h21]

variable (R : Type*) [Ring R]

/-- The subring $H_{(s,t)}(R) \subseteq M_3(R)$ associated to central elements
`s, t ∈ Subring.center R`, consisting of matrices
$\begin{bmatrix} a & 0 & 0 \\ c & d & e \\ 0 & 0 & f \end{bmatrix}$ satisfying
$a - d = s c$ and $d - f = t e$. -/
def hstSubring (s t : R) (hs : s ∈ Subring.center R) (ht : t ∈ Subring.center R) :
    Subring (Matrix (Fin 3) (Fin 3) R) where
  carrier := {M : Matrix (Fin 3) (Fin 3) R |
    M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
      M 0 0 - M 1 1 = s * M 1 0 ∧ M 1 1 - M 2 2 = t * M 1 2}
  mul_mem' {A B} hA hB := by
    rcases hA with ⟨hA01, hA02, hA20, hA21, hAad, hAdf⟩
    rcases hB with ⟨hB01, hB02, hB20, hB21, hBad, hBdf⟩
    have h00 : (A * B) 0 0 = A 0 0 * B 0 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hA01, hA02]
    have h10 : (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hB20]
    have h11 : (A * B) 1 1 = A 1 1 * B 1 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hB01, hB21]
    have h12 : (A * B) 1 2 = A 1 1 * B 1 2 + A 1 2 * B 2 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hB02]
    have h22 : (A * B) 2 2 = A 2 2 * B 2 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hA20, hA21]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hA01, hA02, hB01]
    · rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hA01, hA02, hB02]
    · rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hA20, hA21, hB20]
    · rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hA20, hA21, hB21]
    · rw [h00, h11, h10]
      have hs_comm : A 1 1 * s = s * A 1 1 := Subring.mem_center_iff.mp hs (A 1 1)
      calc A 0 0 * B 0 0 - A 1 1 * B 1 1
        _ = (A 0 0 - A 1 1) * B 0 0 + A 1 1 * (B 0 0 - B 1 1) := by noncomm_ring
        _ = (s * A 1 0) * B 0 0 + A 1 1 * (s * B 1 0) := by rw [hAad, hBad]
        _ = s * (A 1 0 * B 0 0) + (A 1 1 * s) * B 1 0 := by simp only [mul_assoc]
        _ = s * (A 1 0 * B 0 0 + A 1 1 * B 1 0) := by rw [hs_comm, mul_add, mul_assoc]
    · rw [h11, h22, h12]
      have ht_comm : A 1 1 * t = t * A 1 1 := Subring.mem_center_iff.mp ht (A 1 1)
      calc A 1 1 * B 1 1 - A 2 2 * B 2 2
        _ = (A 1 1 - A 2 2) * B 2 2 + A 1 1 * (B 1 1 - B 2 2) := by noncomm_ring
        _ = (t * A 1 2) * B 2 2 + A 1 1 * (t * B 1 2) := by rw [hAdf, hBdf]
        _ = t * (A 1 2 * B 2 2) + (A 1 1 * t) * B 1 2 := by simp only [mul_assoc]
        _ = t * (A 1 1 * B 1 2 + A 1 2 * B 2 2) := by rw [ht_comm, mul_add, mul_assoc, add_comm]
  one_mem' := ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  add_mem' {A B} hA hB := by
    rcases hA with ⟨hA01, hA02, hA20, hA21, hAad, hAdf⟩
    rcases hB with ⟨hB01, hB02, hB20, hB21, hBad, hBdf⟩
    refine ⟨by simp [hA01, hB01], by simp [hA02, hB02], by simp [hA20, hB20],
      by simp [hA21, hB21], ?_, ?_⟩
    · simp only [Matrix.add_apply, mul_add, ← hAad, ← hBad]; abel
    · simp only [Matrix.add_apply, mul_add, ← hAdf, ← hBdf]; abel
  zero_mem' := ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  neg_mem' {A} hA := by
    rcases hA with ⟨hA01, hA02, hA20, hA21, hAad, hAdf⟩
    refine ⟨by simp [hA01], by simp [hA02], by simp [hA20], by simp [hA21], ?_, ?_⟩
    · simp only [Matrix.neg_apply, mul_neg, ← hAad]; abel
    · simp only [Matrix.neg_apply, mul_neg, ← hAdf]; abel

variable {R}

/-- Membership characterization for `hstSubring R s t hs ht`. -/
@[simp]
theorem mem_hstSubring_iff {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ hstSubring R s t hs ht ↔
      M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
        M 0 0 - M 1 1 = s * M 1 0 ∧ M 1 1 - M 2 2 = t * M 1 2 :=
  Iff.rfl

/-- Constructor for elements of `hstSubring R s t hs ht` from five entries `(a, c, d, e, f)`
satisfying `a - d = s * c` and `d - f = t * e`. -/
def hstMk {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    (a c d e f : R) (h1 : a - d = s * c) (h2 : d - f = t * e) :
    hstSubring R s t hs ht :=
  ⟨hstRaw a c d e f, by simp [hstRaw], by simp [hstRaw], by simp [hstRaw], by simp [hstRaw],
    by simpa [hstRaw] using h1, by simpa [hstRaw] using h2⟩

@[simp] theorem hstMk_val_00 {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    (a c d e f : R) (h1 : a - d = s * c) (h2 : d - f = t * e) :
    (hstMk (hs := hs) (ht := ht) a c d e f h1 h2 : Matrix (Fin 3) (Fin 3) R) 0 0 = a := by
  simp [hstMk, hstRaw]
@[simp] theorem hstMk_val_10 {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    (a c d e f : R) (h1 : a - d = s * c) (h2 : d - f = t * e) :
    (hstMk (hs := hs) (ht := ht) a c d e f h1 h2 : Matrix (Fin 3) (Fin 3) R) 1 0 = c := by
  simp [hstMk, hstRaw]
@[simp] theorem hstMk_val_11 {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    (a c d e f : R) (h1 : a - d = s * c) (h2 : d - f = t * e) :
    (hstMk (hs := hs) (ht := ht) a c d e f h1 h2 : Matrix (Fin 3) (Fin 3) R) 1 1 = d := by
  simp [hstMk, hstRaw]
@[simp] theorem hstMk_val_12 {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    (a c d e f : R) (h1 : a - d = s * c) (h2 : d - f = t * e) :
    (hstMk (hs := hs) (ht := ht) a c d e f h1 h2 : Matrix (Fin 3) (Fin 3) R) 1 2 = e := by
  simp [hstMk, hstRaw]
@[simp] theorem hstMk_val_22 {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    (a c d e f : R) (h1 : a - d = s * c) (h2 : d - f = t * e) :
    (hstMk (hs := hs) (ht := ht) a c d e f h1 h2 : Matrix (Fin 3) (Fin 3) R) 2 2 = f := by
  simp [hstMk, hstRaw]

private lemma hst_ext {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    {A B : hstSubring R s t hs ht}
    (h00 : A.1 0 0 = B.1 0 0) (h10 : A.1 1 0 = B.1 1 0) (h11 : A.1 1 1 = B.1 1 1)
    (h12 : A.1 1 2 = B.1 1 2) (h22 : A.1 2 2 = B.1 2 2) : A = B := by
  refine Subtype.ext ?_
  rcases A.2 with ⟨hA01, hA02, hA20, hA21, _, _⟩
  rcases B.2 with ⟨hB01, hB02, hB20, hB21, _, _⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h10, h11, h12, h22, hA01, hA02, hA20, hA21,
    hB01, hB02, hB20, hB21]

private lemma hstMk_mul {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    (a₁ c₁ d₁ e₁ f₁ a₂ c₂ d₂ e₂ f₂ : R)
    (h₁ : a₁ - d₁ = s * c₁) (k₁ : d₁ - f₁ = t * e₁)
    (h₂ : a₂ - d₂ = s * c₂) (k₂ : d₂ - f₂ = t * e₂) :
    ∃ hm1 hm2,
      hstMk (hs := hs) (ht := ht) a₁ c₁ d₁ e₁ f₁ h₁ k₁ *
          hstMk (hs := hs) (ht := ht) a₂ c₂ d₂ e₂ f₂ h₂ k₂ =
        hstMk (hs := hs) (ht := ht)
          (a₁ * a₂) (c₁ * a₂ + d₁ * c₂) (d₁ * d₂) (d₁ * e₂ + e₁ * f₂) (f₁ * f₂) hm1 hm2 := by
  let P : hstSubring R s t hs ht := hstMk (hs := hs) (ht := ht) a₁ c₁ d₁ e₁ f₁ h₁ k₁ *
    hstMk (hs := hs) (ht := ht) a₂ c₂ d₂ e₂ f₂ h₂ k₂
  have h00 : P.1 0 0 = a₁ * a₂ := by
    dsimp [P]; change (hstRaw a₁ c₁ d₁ e₁ f₁ * hstRaw a₂ c₂ d₂ e₂ f₂) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hstRaw]
  have h10 : P.1 1 0 = c₁ * a₂ + d₁ * c₂ := by
    dsimp [P]; change (hstRaw a₁ c₁ d₁ e₁ f₁ * hstRaw a₂ c₂ d₂ e₂ f₂) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hstRaw]
  have h11 : P.1 1 1 = d₁ * d₂ := by
    dsimp [P]; change (hstRaw a₁ c₁ d₁ e₁ f₁ * hstRaw a₂ c₂ d₂ e₂ f₂) 1 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hstRaw]
  have h12 : P.1 1 2 = d₁ * e₂ + e₁ * f₂ := by
    dsimp [P]; change (hstRaw a₁ c₁ d₁ e₁ f₁ * hstRaw a₂ c₂ d₂ e₂ f₂) 1 2 = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hstRaw]
  have h22 : P.1 2 2 = f₁ * f₂ := by
    dsimp [P]; change (hstRaw a₁ c₁ d₁ e₁ f₁ * hstRaw a₂ c₂ d₂ e₂ f₂) 2 2 = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hstRaw]
  rcases P.2 with ⟨_, _, _, _, had, hdf⟩
  rw [h00, h11, h10] at had
  rw [h11, h22, h12] at hdf
  exact ⟨had, hdf, hst_ext h00 h10 h11 h12 h22⟩

/-- **Unit characterization of $H_{(s,t)}(R)$**: an element `M` of `hstSubring R s t hs ht` is a
unit if and only if its three diagonal entries `M.1 0 0`, `M.1 1 1`, and `M.1 2 2` are units in
`R`. -/
theorem isUnit_hstSubring_iff {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    {M : hstSubring R s t hs ht} :
    IsUnit M ↔ IsUnit (M.1 0 0) ∧ IsUnit (M.1 1 1) ∧ IsUnit (M.1 2 2) := by
  rcases M.2 with ⟨h01, h02, h20, h21, had, hdf⟩
  refine ⟨fun hM ↦ ?_, fun ⟨⟨ua, hua⟩, ⟨ud, hud⟩, ⟨uf, huf⟩⟩ ↦ ?_⟩
  · obtain ⟨N, hMN, hNM⟩ := isUnit_iff_exists.mp hM
    rcases N.2 with ⟨hN01, hN02, hN20, hN21, _, _⟩
    have hMN' : M.1 * N.1 = 1 := congrArg Subtype.val hMN
    have hNM' : N.1 * M.1 = 1 := congrArg Subtype.val hNM
    have h00_r : M.1 0 0 * N.1 0 0 = 1 := by
      have h := congrFun (congrFun hMN' 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_three] at h; simpa [h01, h02] using h
    have h00_l : N.1 0 0 * M.1 0 0 = 1 := by
      have h := congrFun (congrFun hNM' 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_three] at h; simpa [hN01, hN02] using h
    have h11_r : M.1 1 1 * N.1 1 1 = 1 := by
      have h := congrFun (congrFun hMN' 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_three] at h; simpa [hN01, hN21] using h
    have h11_l : N.1 1 1 * M.1 1 1 = 1 := by
      have h := congrFun (congrFun hNM' 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_three] at h; simpa [h01, h21] using h
    have h22_r : M.1 2 2 * N.1 2 2 = 1 := by
      have h := congrFun (congrFun hMN' 2) 2
      rw [Matrix.mul_apply, Fin.sum_univ_three] at h; simpa [h20, h21] using h
    have h22_l : N.1 2 2 * M.1 2 2 = 1 := by
      have h := congrFun (congrFun hNM' 2) 2
      rw [Matrix.mul_apply, Fin.sum_univ_three] at h; simpa [hN20, hN21] using h
    exact ⟨isUnit_iff_exists.mpr ⟨N.1 0 0, h00_r, h00_l⟩,
      isUnit_iff_exists.mpr ⟨N.1 1 1, h11_r, h11_l⟩,
      isUnit_iff_exists.mpr ⟨N.1 2 2, h22_r, h22_l⟩⟩
  · let c' : R := -(↑ud⁻¹ : R) * M.1 1 0 * ↑ua⁻¹
    let e' : R := -(↑ud⁻¹ : R) * M.1 1 2 * ↑uf⁻¹
    have hc'_rel : (↑ua⁻¹ : R) - ↑ud⁻¹ = s * c' := by
      have hs_comm : (↑ud⁻¹ : R) * s = s * ↑ud⁻¹ := Subring.mem_center_iff.mp hs _
      calc (↑ua⁻¹ : R) - ↑ud⁻¹
        _ = (↑ud⁻¹ * (ud : R)) * ↑ua⁻¹ - ↑ud⁻¹ * ((ua : R) * ↑ua⁻¹) := by
            rw [ud.inv_mul, one_mul, ua.mul_inv, mul_one]
        _ = ↑ud⁻¹ * (M.1 1 1 - M.1 0 0) * ↑ua⁻¹ := by rw [hua, hud]; noncomm_ring
        _ = ↑ud⁻¹ * (-(s * M.1 1 0)) * ↑ua⁻¹ := by
            have hneg : M.1 1 1 - M.1 0 0 = -(s * M.1 1 0) := by rw [← had]; abel
            rw [hneg]
        _ = ((↑ud⁻¹ * s) * (-M.1 1 0)) * ↑ua⁻¹ := by noncomm_ring
        _ = s * c' := by dsimp [c']; rw [hs_comm]; noncomm_ring
    have he'_rel : (↑ud⁻¹ : R) - ↑uf⁻¹ = t * e' := by
      have ht_comm : (↑ud⁻¹ : R) * t = t * ↑ud⁻¹ := Subring.mem_center_iff.mp ht _
      calc (↑ud⁻¹ : R) - ↑uf⁻¹
        _ = ↑ud⁻¹ * ((uf : R) * ↑uf⁻¹) - (↑ud⁻¹ * (ud : R)) * ↑uf⁻¹ := by
            rw [uf.mul_inv, mul_one, ud.inv_mul, one_mul]
        _ = ↑ud⁻¹ * (M.1 2 2 - M.1 1 1) * ↑uf⁻¹ := by rw [hud, huf]; noncomm_ring
        _ = ↑ud⁻¹ * (-(t * M.1 1 2)) * ↑uf⁻¹ := by
            have hneg : M.1 2 2 - M.1 1 1 = -(t * M.1 1 2) := by rw [← hdf]; abel
            rw [hneg]
        _ = ((↑ud⁻¹ * t) * (-M.1 1 2)) * ↑uf⁻¹ := by noncomm_ring
        _ = t * e' := by dsimp [e']; rw [ht_comm]; noncomm_ring
    let N : hstSubring R s t hs ht := hstMk ↑ua⁻¹ c' ↑ud⁻¹ e' ↑uf⁻¹ hc'_rel he'_rel
    have hM_eq : M = hstMk (M.1 0 0) (M.1 1 0) (M.1 1 1) (M.1 1 2) (M.1 2 2) had hdf :=
      hst_ext rfl rfl rfl rfl rfl
    refine isUnit_iff_exists.mpr ⟨N, ?_, ?_⟩
    · rw [hM_eq]
      dsimp [N]
      obtain ⟨_, _, hmul⟩ := hstMk_mul (M.1 0 0) (M.1 1 0) (M.1 1 1) (M.1 1 2) (M.1 2 2)
        ↑ua⁻¹ c' ↑ud⁻¹ e' ↑uf⁻¹ had hdf hc'_rel he'_rel
      rw [hmul]
      refine hst_ext ?_ ?_ ?_ ?_ ?_
      · change M.1 0 0 * ↑ua⁻¹ = 1
        rw [← hua, ua.mul_inv]
      · change M.1 1 0 * ↑ua⁻¹ + M.1 1 1 * c' = 0
        dsimp [c']; rw [← hud]
        calc M.1 1 0 * ↑ua⁻¹ + (ud : R) * (-(↑ud⁻¹ : R) * M.1 1 0 * ↑ua⁻¹)
          _ = M.1 1 0 * ↑ua⁻¹ - ((ud : R) * ↑ud⁻¹) * (M.1 1 0 * ↑ua⁻¹) := by noncomm_ring
          _ = 0 := by rw [ud.mul_inv, one_mul, sub_self]
      · change M.1 1 1 * ↑ud⁻¹ = 1
        rw [← hud, ud.mul_inv]
      · change M.1 1 1 * e' + M.1 1 2 * ↑uf⁻¹ = 0
        dsimp [e']; rw [← hud]
        calc (ud : R) * (-(↑ud⁻¹ : R) * M.1 1 2 * ↑uf⁻¹) + M.1 1 2 * ↑uf⁻¹
          _ = -(((ud : R) * ↑ud⁻¹) * (M.1 1 2 * ↑uf⁻¹)) + M.1 1 2 * ↑uf⁻¹ := by noncomm_ring
          _ = 0 := by rw [ud.mul_inv, one_mul, neg_add_cancel]
      · change M.1 2 2 * ↑uf⁻¹ = 1
        rw [← huf, uf.mul_inv]
    · rw [hM_eq]
      dsimp [N]
      obtain ⟨_, _, hmul⟩ := hstMk_mul ↑ua⁻¹ c' ↑ud⁻¹ e' ↑uf⁻¹
        (M.1 0 0) (M.1 1 0) (M.1 1 1) (M.1 1 2) (M.1 2 2) hc'_rel he'_rel had hdf
      rw [hmul]
      refine hst_ext ?_ ?_ ?_ ?_ ?_
      · change ↑ua⁻¹ * M.1 0 0 = 1
        rw [← hua, ua.inv_mul]
      · change c' * M.1 0 0 + ↑ud⁻¹ * M.1 1 0 = 0
        dsimp [c']; rw [← hua]
        calc -(↑ud⁻¹ : R) * M.1 1 0 * ↑ua⁻¹ * ↑ua + ↑ud⁻¹ * M.1 1 0
          _ = -(↑ud⁻¹ * M.1 1 0) * (↑ua⁻¹ * ↑ua) + ↑ud⁻¹ * M.1 1 0 := by noncomm_ring
          _ = 0 := by rw [ua.inv_mul, mul_one, neg_add_cancel]
      · change ↑ud⁻¹ * M.1 1 1 = 1
        rw [← hud, ud.inv_mul]
      · change ↑ud⁻¹ * M.1 1 2 + e' * M.1 2 2 = 0
        dsimp [e']; rw [← huf]
        calc ↑ud⁻¹ * M.1 1 2 + -(↑ud⁻¹ : R) * M.1 1 2 * ↑uf⁻¹ * ↑uf
          _ = ↑ud⁻¹ * M.1 1 2 - (↑ud⁻¹ * M.1 1 2) * (↑uf⁻¹ * ↑uf) := by noncomm_ring
          _ = 0 := by rw [uf.inv_mul, mul_one, sub_self]
      · change ↑uf⁻¹ * M.1 2 2 = 1
        rw [← huf, uf.inv_mul]

/-- **Lemma 2.26**: for central units `s, t ∈ Subring.center R` (`IsUnit s`, `IsUnit t`), an
element `M` of `hstSubring R s t hs ht` belongs to `deltaRadical (hstSubring R s t hs ht)` if and
only if its three diagonal entries `M.1 0 0`, `M.1 1 1`, and `M.1 2 2` belong to
`deltaRadical R`. -/
theorem lemma_2_26_mem_deltaRadical_hstSubring_iff
    {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    (hsu : IsUnit s) (htu : IsUnit t) {M : hstSubring R s t hs ht} :
    M ∈ deltaRadical (hstSubring R s t hs ht) ↔
      M.1 0 0 ∈ deltaRadical R ∧ M.1 1 1 ∈ deltaRadical R ∧ M.1 2 2 ∈ deltaRadical R := by
  obtain ⟨su, hsu_eq⟩ := hsu
  obtain ⟨tu, htu_eq⟩ := htu
  rw [Ring.mem_deltaRadical_iff, Ring.mem_deltaRadical_iff, Ring.mem_deltaRadical_iff,
    Ring.mem_deltaRadical_iff]
  refine ⟨fun hM ↦ ?_, fun ⟨h00, h11, h22⟩ U hU ↦ ?_⟩
  · have hdiag (x z q : R) (hx : IsUnit x) (hz : IsUnit z) (hq : IsUnit q) :
        IsUnit (M.1 0 0 + x) ∧ IsUnit (M.1 1 1 + z) ∧ IsUnit (M.1 2 2 + q) := by
      let y : R := ↑su⁻¹ * (x - z)
      let p : R := ↑tu⁻¹ * (z - q)
      have hy : x - z = s * y := by
        dsimp [y]; rw [← hsu_eq, ← mul_assoc, su.mul_inv, one_mul]
      have hp : z - q = t * p := by
        dsimp [p]; rw [← htu_eq, ← mul_assoc, tu.mul_inv, one_mul]
      let U : hstSubring R s t hs ht := hstMk x y z p q hy hp
      have hU_unit : IsUnit U := isUnit_hstSubring_iff.mpr ⟨hx, hz, hq⟩
      exact isUnit_hstSubring_iff.mp (hM U hU_unit)
    exact ⟨fun x hx ↦ (hdiag x 1 1 hx isUnit_one isUnit_one).1,
      fun z hz ↦ (hdiag 1 z 1 isUnit_one hz isUnit_one).2.1,
      fun q hq ↦ (hdiag 1 1 q isUnit_one isUnit_one hq).2.2⟩
  · obtain ⟨hU00, hU11, hU22⟩ := isUnit_hstSubring_iff.mp hU
    exact isUnit_hstSubring_iff.mpr ⟨h00 _ hU00, h11 _ hU11, h22 _ hU22⟩

/-- **Theorem 2.27**: for central units `s, t ∈ Subring.center R` (`IsUnit s`, `IsUnit t`),
`hstSubring R s t hs ht` is $\Delta$-quasipolar if and only if `R` is $\Delta$-quasipolar. -/
theorem theorem_2_27_isDeltaQuasipolarRing_hstSubring_iff
    {s t : R} {hs : s ∈ Subring.center R} {ht : t ∈ Subring.center R}
    (hsu : IsUnit s) (htu : IsUnit t) :
    IsDeltaQuasipolarRing (hstSubring R s t hs ht) ↔ IsDeltaQuasipolarRing R := by
  obtain ⟨su, hsu_eq⟩ := hsu
  obtain ⟨tu, htu_eq⟩ := htu
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hE1 : (1 : R) - 0 = s * ↑su⁻¹ := by
      rw [sub_zero, ← hsu_eq, su.mul_inv]
    let E : hstSubring R s t hs ht := hstMk 1 ↑su⁻¹ 0 0 0 hE1 (by simp)
    have hE_idem : IsIdempotentElem E := by
      dsimp [IsIdempotentElem, E]
      obtain ⟨_, _, hmul⟩ := hstMk_mul (1 : R) (↑su⁻¹ : R) 0 0 0
        (1 : R) (↑su⁻¹ : R) 0 0 0 hE1 (by simp) hE1 (by simp)
      rw [hmul]
      refine hst_ext ?_ ?_ ?_ ?_ ?_ <;> simp
    have hECorner : IsDeltaQuasipolarRing hE_idem.Corner := theorem_2_23_corner hE_idem
    have hcorner_eq (X : hE_idem.Corner) :
        X.1 = hstMk (X.1.1 0 0) (↑su⁻¹ * X.1.1 0 0) 0 0 0
          (by
            calc X.1.1 0 0 - 0 = (su : R) * (↑su⁻¹ * X.1.1 0 0) := by
                  rw [sub_zero, ← mul_assoc, su.mul_inv, one_mul]
              _ = s * (↑su⁻¹ * X.1.1 0 0) := by rw [hsu_eq])
          (by simp) := by
      rcases X.1.2 with ⟨hX01, hX02, hX20, hX21, _, _⟩
      have hEX' : E.1 * X.1.1 = X.1.1 := congrArg Subtype.val (hE_idem.mul_corner_val X)
      have hXE' : X.1.1 * E.1 = X.1.1 := congrArg Subtype.val (hE_idem.corner_val_mul X)
      refine hst_ext rfl ?_ ?_ ?_ ?_
      · have h10 := congrFun (congrFun hEX' 1) 0
        rw [Matrix.mul_apply, Fin.sum_univ_three] at h10
        simpa [E, hstRaw] using h10.symm
      · have h11 := congrFun (congrFun hEX' 1) 1
        rw [Matrix.mul_apply, Fin.sum_univ_three] at h11
        simpa [E, hstRaw, hX01] using h11.symm
      · have h12 := congrFun (congrFun hEX' 1) 2
        rw [Matrix.mul_apply, Fin.sum_univ_three] at h12
        simpa [E, hstRaw, hX02] using h12.symm
      · have h22 := congrFun (congrFun hXE' 2) 2
        rw [Matrix.mul_apply, Fin.sum_univ_three] at h22
        simpa [E, hstRaw, hX20, hX21] using h22.symm
    let φ : hE_idem.Corner ≃+* R :=
      { toFun := fun X ↦ X.1.1 0 0
        invFun := fun a ↦
          let hY1 : a - 0 = s * (↑su⁻¹ * a) := by
            rw [sub_zero, ← hsu_eq, ← mul_assoc, su.mul_inv, one_mul]
          let Y : hstSubring R s t hs ht := hstMk a (↑su⁻¹ * a) 0 0 0 hY1 (by simp)
          have hEY : E * Y = Y := by
            dsimp [E, Y]
            obtain ⟨_, _, hmul⟩ := hstMk_mul (1 : R) (↑su⁻¹ : R) 0 0 0
              a (↑su⁻¹ * a) 0 0 0 hE1 (by simp) hY1 (by simp)
            rw [hmul]; refine hst_ext ?_ ?_ ?_ ?_ ?_ <;> simp
          have hYE : Y * E = Y := by
            dsimp [E, Y]
            obtain ⟨_, _, hmul⟩ := hstMk_mul a (↑su⁻¹ * a) 0 0 0
              (1 : R) (↑su⁻¹ : R) 0 0 0 hY1 (by simp) hE1 (by simp)
            rw [hmul]; refine hst_ext ?_ ?_ ?_ ?_ ?_ <;> simp
          ⟨Y, ⟨Y, by change E * Y * E = Y; rw [mul_assoc, hYE, hEY]⟩⟩
        left_inv := fun X ↦ Subtype.ext (hcorner_eq X).symm
        right_inv := fun _ ↦ rfl
        map_mul' := fun X Y ↦ by
          rcases X.1.2 with ⟨hX01, hX02, _, _, _, _⟩
          change (X.1.1 * Y.1.1) 0 0 = X.1.1 0 0 * Y.1.1 0 0
          rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hX01, hX02]
        map_add' := fun _ _ ↦ rfl }
    exact (φ.isDeltaQuasipolarRing_iff).mp hECorner
  · refine Ring.isDeltaQuasipolarRing_iff.mpr fun M ↦ ?_
    obtain ⟨α, hα⟩ :=
      Ring.isDeltaQuasipolarElem_iff.mp (Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem (M.1 0 0))
    obtain ⟨β, hβ⟩ :=
      Ring.isDeltaQuasipolarElem_iff.mp (Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem (M.1 1 1))
    obtain ⟨θ, hθ⟩ :=
      Ring.isDeltaQuasipolarElem_iff.mp (Ring.IsDeltaQuasipolarRing.isDeltaQuasipolarElem (M.1 2 2))
    rcases Ring.isDeltaSpectralIdempotent_iff.mp hα with ⟨hα_idem, hα_dc, hα_rad⟩
    rcases Ring.isDeltaSpectralIdempotent_iff.mp hβ with ⟨hβ_idem, hβ_dc, hβ_rad⟩
    rcases Ring.isDeltaSpectralIdempotent_iff.mp hθ with ⟨hθ_idem, hθ_dc, hθ_rad⟩
    let γ : R := ↑su⁻¹ * (α - β)
    let ϕ : R := ↑tu⁻¹ * (β - θ)
    have hγ : α - β = s * γ := by
      dsimp [γ]; rw [← hsu_eq, ← mul_assoc, su.mul_inv, one_mul]
    have hϕ : β - θ = t * ϕ := by
      dsimp [ϕ]; rw [← htu_eq, ← mul_assoc, tu.mul_inv, one_mul]
    let P : hstSubring R s t hs ht := hstMk α γ β ϕ θ hγ hϕ
    have hsu_comm : ∀ x : R, ↑su⁻¹ * x = x * ↑su⁻¹ := fun x ↦ by
      have hc : s * x = x * s := (Subring.mem_center_iff.mp hs x).symm
      calc (↑su⁻¹ : R) * x = ↑su⁻¹ * (x * ((su : R) * ↑su⁻¹)) := by rw [su.mul_inv, mul_one]
        _ = ↑su⁻¹ * ((x * s) * ↑su⁻¹) := by rw [hsu_eq]; simp only [mul_assoc]
        _ = ↑su⁻¹ * ((s * x) * ↑su⁻¹) := by rw [hc]
        _ = (↑su⁻¹ * (su : R)) * x * ↑su⁻¹ := by rw [hsu_eq]; simp only [mul_assoc]
        _ = x * ↑su⁻¹ := by rw [su.inv_mul, one_mul]
    have htu_comm : ∀ x : R, ↑tu⁻¹ * x = x * ↑tu⁻¹ := fun x ↦ by
      have hc : t * x = x * t := (Subring.mem_center_iff.mp ht x).symm
      calc (↑tu⁻¹ : R) * x = ↑tu⁻¹ * (x * ((tu : R) * ↑tu⁻¹)) := by rw [tu.mul_inv, mul_one]
        _ = ↑tu⁻¹ * ((x * t) * ↑tu⁻¹) := by rw [htu_eq]; simp only [mul_assoc]
        _ = ↑tu⁻¹ * ((t * x) * ↑tu⁻¹) := by rw [hc]
        _ = (↑tu⁻¹ * (tu : R)) * x * ↑tu⁻¹ := by rw [htu_eq]; simp only [mul_assoc]
        _ = x * ↑tu⁻¹ := by rw [tu.inv_mul, one_mul]
    have hP_idem : IsIdempotentElem P := by
      dsimp [IsIdempotentElem, P]
      obtain ⟨_, _, hmul⟩ := hstMk_mul α γ β ϕ θ α γ β ϕ θ hγ hϕ hγ hϕ
      rw [hmul]
      refine hst_ext ?_ ?_ ?_ ?_ ?_
      · change α * α = α
        exact hα_idem.eq
      · change γ * α + β * γ = γ
        dsimp [γ]
        calc ↑su⁻¹ * (α - β) * α + β * (↑su⁻¹ * (α - β))
          _ = ↑su⁻¹ * ((α - β) * α) + (β * ↑su⁻¹) * (α - β) := by noncomm_ring
          _ = ↑su⁻¹ * ((α - β) * α + β * (α - β)) := by rw [← hsu_comm β]; noncomm_ring
          _ = ↑su⁻¹ * (α * α - β * β) := by
              have key : (α - β) * α + β * (α - β) = α * α - β * β := by noncomm_ring
              rw [key]
          _ = ↑su⁻¹ * (α - β) := by rw [hα_idem.eq, hβ_idem.eq]
      · change β * β = β
        exact hβ_idem.eq
      · change β * ϕ + ϕ * θ = ϕ
        dsimp [ϕ]
        calc β * (↑tu⁻¹ * (β - θ)) + ↑tu⁻¹ * (β - θ) * θ
          _ = (β * ↑tu⁻¹) * (β - θ) + ↑tu⁻¹ * ((β - θ) * θ) := by noncomm_ring
          _ = ↑tu⁻¹ * (β * (β - θ) + (β - θ) * θ) := by rw [← htu_comm β]; noncomm_ring
          _ = ↑tu⁻¹ * (β * β - θ * θ) := by
              have key : β * (β - θ) + (β - θ) * θ = β * β - θ * θ := by noncomm_ring
              rw [key]
          _ = ↑tu⁻¹ * (β - θ) := by rw [hβ_idem.eq, hθ_idem.eq]
      · change θ * θ = θ
        exact hθ_idem.eq
    have hP_dc : P ∈ doubleCommutant M := by
      refine Ring.mem_doubleCommutant_iff.mpr fun X hX ↦ ?_
      rcases X.2 with ⟨hX01, hX02, hX20, hX21, hXxz, hXzq⟩
      rcases M.2 with ⟨hM01, hM02, hM20, hM21, _, _⟩
      have hXM : X.1 * M.1 = M.1 * X.1 :=
        (congrArg Subtype.val (Ring.mem_commutant_iff.mp hX)).symm
      have hx_comm : X.1 0 0 ∈ commutant (M.1 0 0) := Ring.mem_commutant_iff.mpr <| by
        have h := congrFun (congrFun hXM 0) 0
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at h
        simpa [hX01, hX02, hM01, hM02] using h.symm
      have hz_comm : X.1 1 1 ∈ commutant (M.1 1 1) := Ring.mem_commutant_iff.mpr <| by
        have h := congrFun (congrFun hXM 1) 1
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at h
        simpa [hM01, hM21, hX01, hX21] using h.symm
      have hq_comm : X.1 2 2 ∈ commutant (M.1 2 2) := Ring.mem_commutant_iff.mpr <| by
        have h := congrFun (congrFun hXM 2) 2
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at h
        simpa [hX20, hX21, hM20, hM21] using h.symm
      have hαx : X.1 0 0 * α = α * X.1 0 0 := Ring.mem_doubleCommutant_iff.mp hα_dc _ hx_comm
      have hβz : X.1 1 1 * β = β * X.1 1 1 := Ring.mem_doubleCommutant_iff.mp hβ_dc _ hz_comm
      have hθq : X.1 2 2 * θ = θ * X.1 2 2 := Ring.mem_doubleCommutant_iff.mp hθ_dc _ hq_comm
      have hy_eq : X.1 1 0 = ↑su⁻¹ * (X.1 0 0 - X.1 1 1) := by
        calc X.1 1 0 = ↑su⁻¹ * ((su : R) * X.1 1 0) := by rw [← mul_assoc, su.inv_mul, one_mul]
          _ = ↑su⁻¹ * (s * X.1 1 0) := by rw [hsu_eq]
          _ = ↑su⁻¹ * (X.1 0 0 - X.1 1 1) := by rw [hXxz]
      have hp_eq : X.1 1 2 = ↑tu⁻¹ * (X.1 1 1 - X.1 2 2) := by
        calc X.1 1 2 = ↑tu⁻¹ * ((tu : R) * X.1 1 2) := by rw [← mul_assoc, tu.inv_mul, one_mul]
          _ = ↑tu⁻¹ * (t * X.1 1 2) := by rw [htu_eq]
          _ = ↑tu⁻¹ * (X.1 1 1 - X.1 2 2) := by rw [hXzq]
      have hX_eq : X = hstMk (X.1 0 0) (X.1 1 0) (X.1 1 1) (X.1 1 2) (X.1 2 2) hXxz hXzq :=
        hst_ext rfl rfl rfl rfl rfl
      rw [hX_eq]
      dsimp [P]
      obtain ⟨_, _, hmul1⟩ := hstMk_mul (X.1 0 0) (X.1 1 0) (X.1 1 1) (X.1 1 2) (X.1 2 2)
        α γ β ϕ θ hXxz hXzq hγ hϕ
      obtain ⟨_, _, hmul2⟩ := hstMk_mul α γ β ϕ θ
        (X.1 0 0) (X.1 1 0) (X.1 1 1) (X.1 1 2) (X.1 2 2) hγ hϕ hXxz hXzq
      rw [hmul1, hmul2]
      refine hst_ext ?_ ?_ ?_ ?_ ?_
      · change X.1 0 0 * α = α * X.1 0 0
        exact hαx
      · change X.1 1 0 * α + X.1 1 1 * γ = γ * X.1 0 0 + β * X.1 1 0
        dsimp [γ]
        rw [hy_eq]
        calc ↑su⁻¹ * (X.1 0 0 - X.1 1 1) * α + X.1 1 1 * (↑su⁻¹ * (α - β))
          _ = ↑su⁻¹ * ((X.1 0 0 - X.1 1 1) * α + X.1 1 1 * (α - β)) := by
              rw [← mul_assoc (X.1 1 1), ← hsu_comm (X.1 1 1)]; noncomm_ring
          _ = ↑su⁻¹ * (X.1 0 0 * α - X.1 1 1 * β) := by
              have key : (X.1 0 0 - X.1 1 1) * α + X.1 1 1 * (α - β) =
                  X.1 0 0 * α - X.1 1 1 * β := by noncomm_ring
              rw [key]
          _ = ↑su⁻¹ * (α * X.1 0 0 - β * X.1 1 1) := by rw [hαx, hβz]
          _ = ↑su⁻¹ * ((α - β) * X.1 0 0 + β * (X.1 0 0 - X.1 1 1)) := by
              have key : (α - β) * X.1 0 0 + β * (X.1 0 0 - X.1 1 1) =
                  α * X.1 0 0 - β * X.1 1 1 := by noncomm_ring
              rw [key]
          _ = ↑su⁻¹ * (α - β) * X.1 0 0 + β * (↑su⁻¹ * (X.1 0 0 - X.1 1 1)) := by
              rw [← mul_assoc β, ← hsu_comm β]; noncomm_ring
      · change X.1 1 1 * β = β * X.1 1 1
        exact hβz
      · change X.1 1 1 * ϕ + X.1 1 2 * θ = β * X.1 1 2 + ϕ * X.1 2 2
        dsimp [ϕ]
        rw [hp_eq]
        calc X.1 1 1 * (↑tu⁻¹ * (β - θ)) + ↑tu⁻¹ * (X.1 1 1 - X.1 2 2) * θ
          _ = ↑tu⁻¹ * (X.1 1 1 * (β - θ) + (X.1 1 1 - X.1 2 2) * θ) := by
              rw [← mul_assoc (X.1 1 1), ← htu_comm (X.1 1 1)]; noncomm_ring
          _ = ↑tu⁻¹ * (X.1 1 1 * β - X.1 2 2 * θ) := by
              have key : X.1 1 1 * (β - θ) + (X.1 1 1 - X.1 2 2) * θ =
                  X.1 1 1 * β - X.1 2 2 * θ := by noncomm_ring
              rw [key]
          _ = ↑tu⁻¹ * (β * X.1 1 1 - θ * X.1 2 2) := by rw [hβz, hθq]
          _ = ↑tu⁻¹ * (β * (X.1 1 1 - X.1 2 2) + (β - θ) * X.1 2 2) := by
              have key : β * (X.1 1 1 - X.1 2 2) + (β - θ) * X.1 2 2 =
                  β * X.1 1 1 - θ * X.1 2 2 := by noncomm_ring
              rw [key]
          _ = β * (↑tu⁻¹ * (X.1 1 1 - X.1 2 2)) + ↑tu⁻¹ * (β - θ) * X.1 2 2 := by
              rw [← mul_assoc β, ← htu_comm β]; noncomm_ring
      · change X.1 2 2 * θ = θ * X.1 2 2
        exact hθq
    have hP_rad : M + P ∈ deltaRadical (hstSubring R s t hs ht) := by
      rw [lemma_2_26_mem_deltaRadical_hstSubring_iff ⟨su, hsu_eq⟩ ⟨tu, htu_eq⟩]
      exact ⟨hα_rad, hβ_rad, hθ_rad⟩
    exact Ring.isDeltaQuasipolarElem_iff.mpr ⟨P, hP_idem, hP_dc, hP_rad⟩

end HstRing

/-! ### Non-Vacuity Witnesses -/

section Nonvacuity

/-- Non-vacuity witness for Dorroh-extension ascent of $\Delta$-quasipolarity: both
$\mathbb{Z}_{(2)}$ (`Ring.DorrohExtension.IntAtTwo`) and $2\mathbb{Z}_{(2)}$
(`Ring.DorrohExtension.TwoIntAtTwo`) are nontrivial, $\mathbb{Z}_{(2)}$ is $\Delta$-quasipolar,
every idempotent of $\mathbb{Z}_{(2)}$ centralizes $2\mathbb{Z}_{(2)}$, $2\mathbb{Z}_{(2)}$ is
right quasi-regular, and the resulting Dorroh extension
$D(\mathbb{Z}_{(2)}, 2\mathbb{Z}_{(2)})$ is $\Delta$-quasipolar. -/
theorem dorroh_nonvacuity :
    Nontrivial Ring.DorrohExtension.IntAtTwo ∧
      Nontrivial Ring.DorrohExtension.TwoIntAtTwo ∧
      IsDeltaQuasipolarRing Ring.DorrohExtension.IntAtTwo ∧
      (∀ e : Ring.DorrohExtension.IntAtTwo, IsIdempotentElem e →
        ∀ v : Ring.DorrohExtension.TwoIntAtTwo, e • v = MulOpposite.op e • v) ∧
      (∀ v : Ring.DorrohExtension.TwoIntAtTwo, ∃ w : Ring.DorrohExtension.TwoIntAtTwo,
        v + w + v * w = 0) ∧
      IsDeltaQuasipolarRing
        (DorrohExt Ring.DorrohExtension.IntAtTwo Ring.DorrohExtension.TwoIntAtTwo) :=
  ⟨⟨⟨2, 0, Ring.DorrohExtension.two_ne_zero_intAtTwo⟩⟩,
    Ring.DorrohExtension.instNontrivialTwoIntAtTwo,
    Ring.DorrohExtension.isDeltaQuasipolarRing_intAtTwo,
    Ring.DorrohExtension.idempotent_smul_eq_op_smul_twoIntAtTwo,
    Ring.DorrohExtension.exists_right_quasiInverse_twoIntAtTwo,
    theorem_2_24_2_ascent Ring.DorrohExtension.idempotent_smul_eq_op_smul_twoIntAtTwo
      Ring.DorrohExtension.exists_right_quasiInverse_twoIntAtTwo⟩

/-- Non-vacuity witness for $H_{(s,t)}(R)$: taking the non-abelian $\Delta$-quasipolar ring
$T = T_2(\mathbb{Z}_2)$ (`Matrix.upperTriangularSubring (Fin 2) (ZMod 2)`) and central units
`s = 1`, `t = 1`, the subring `hstSubring T 1 1 hs ht` is nontrivial and $\Delta$-quasipolar, and
contains a matrix with nonzero `(1, 0)`-entry. -/
theorem hstSubring_nonvacuity :
    let T := Matrix.upperTriangularSubring (Fin 2) (ZMod 2)
    let hs : (1 : T) ∈ Subring.center T := (Subring.center T).one_mem
    let ht : (1 : T) ∈ Subring.center T := (Subring.center T).one_mem
    Nontrivial (hstSubring T 1 1 hs ht) ∧
      IsDeltaQuasipolarRing (hstSubring T 1 1 hs ht) ∧
      ∃ M : hstSubring T 1 1 hs ht, M.1 1 0 ≠ 0 := by
  intro T hs ht
  let M : hstSubring T 1 1 hs ht :=
    hstMk (hs := hs) (ht := ht) 1 1 0 0 0 (by rw [sub_zero, mul_one]) (by rw [sub_self, mul_zero])
  have h10_T : (1 : T) ≠ 0 := by
    intro h
    have h00 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 =
        (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 :=
      congrFun (congrFun (congrArg Subtype.val h) 0) 0
    rw [Matrix.one_apply_eq, Matrix.zero_apply] at h00
    exact one_ne_zero h00
  have hM10 : M.1 1 0 ≠ 0 := by
    dsimp only [M]
    rw [hstMk_val_10]
    exact h10_T
  have hM_ne : M ≠ 0 := fun h ↦ hM10 (by rw [h]; rfl)
  refine ⟨⟨⟨M, 0, hM_ne⟩⟩, ?_, M, hM10⟩
  exact (theorem_2_27_isDeltaQuasipolarRing_hstSubring_iff (hs := hs) (ht := ht)
    isUnit_one isUnit_one).mpr example_2_8_triangular_zmod2.2.1

end Nonvacuity

end Papers.arxiv_2509_13885
