module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10946.ZeroMarginTight

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Variable Elimination and Margin Bounds for Zero-Margin LPs (Section 4)

This module formalizes **Lemma `lem:margin-bound`** (`main.tex:951-962`) and the variable
elimination / lifting interface used by Algorithm 3 (`ZeroMarginLP.lean`):

* Two Case-1 counterexamples (`margin_bound_entry_counterexample_k1` showing the printed
  `k² (k - 1)! U^{k + 1}` entry bound fails at `k = 1, U = 1`, and
  `margin_bound_zero_margin_counterexample` showing unrelaxed `x ≥ 0` allows margin `0`).
* Canonical subspace elimination (`subspaceEqMatrix`, `PivotPartition`, `elimLift`, `elimRow`),
  left-multiplication invariance (`elimRow_eq_of_left_mul`), and the sharp `(k + 1)! U^{k + 1}`
  entry bound (`margin_bound_elim_entries`) via Schur complement (`Matrix.det_fromBlocks₁₁`).
* Margin lower bound `≥ η / ((d + 1) U)^{2 (d + 1)} ≥ η³` on the eliminated homogenized relaxed
  LP (`margin_bound_homogenized`) and exact lifting recovery (`recover_from_homogenized_solution`).
-/

open scoped RealInnerProductSpace Matrix

public section

namespace Papers.arxiv_2507_10946

/-! ### Case-1 Counterexamples for Lemma `lem:margin-bound` (`main.tex:951-962`) -/

/-- Case-1 counterexample to the printed entry bound `k² (k - 1)! U^{k + 1}` in Lemma
`lem:margin-bound` (`main.tex:958-959`): for `d = 2, k = 1, U = 1`, eliminating `x₀` from
`x₀ + x₁ ≤ 1` using `x₀ - x₁ = 1` produces `2 x₁ ≤ 0` with entry `|2| = 2 > 1 = 1² · 0! · 1²`. -/
theorem margin_bound_entry_counterexample_k1 :
    let d : ℕ := 2
    let k : ℕ := 1
    let U : ℕ := 1
    let A : Matrix (Fin 1) (Fin d) ℝ := !![1, 1]
    let AK : Matrix (Fin 1) (Fin k) ℝ := !![1]
    let C : Matrix (Fin k) (Fin d) ℝ := !![1, -1]
    let CK : Matrix (Fin k) (Fin k) ℝ := !![1]
    let A_elim : Matrix (Fin 1) (Fin d) ℝ := A - AK * CK⁻¹ * C
    (∀ i j, |A i j| ≤ (U : ℝ)) ∧ (∀ i j, |C i j| ≤ (U : ℝ)) ∧
      CK.det = 1 ∧
      ((k : ℝ) ^ 2 * ((k - 1).factorial : ℝ) * (U : ℝ) ^ (k + 1)) < |A_elim 0 1| := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i; fin_cases j <;> norm_num
  · intro i j; fin_cases i; fin_cases j <;> norm_num
  · rw [Matrix.det_fin_one]
    norm_num
  · have hCK : (!![1] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    change ((1 : ℕ) : ℝ) ^ 2 * (((1 - 1 : ℕ).factorial : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ (1 + 1) <
      |((!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) -
        (!![1] : Matrix (Fin 1) (Fin 1) ℝ) *
          (!![1] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
          (!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ)) 0 1|
    rw [hCK, Matrix.mul_one]
    norm_num [Matrix.mul_apply]

/-- Case-1 counterexample to unrelaxed `x ≥ 0` in Lemma `lem:margin-bound` (`main.tex:959-961`):
for `d = 2, k = 1, U = 1`, `A = []`, `C = [[1, 1]], g = [0]`, the unrelaxed system
`{x₀ + x₁ = 0, x₀ ≥ 0, x₁ ≥ 0}` eliminates to `{-x₁ ≤ 0, x₁ ≥ 0}` (forcing `x₁ = 0`), whose
homogenized LP `{x₁ ≥ 0, -x₁ ≥ 0, x_last ≥ 0}` has `HasMargin` impossible for ANY `ρ > 0`
(even though `η / ((d + 1) U)^{2 (d + 1)} > 0`). -/
theorem margin_bound_zero_margin_counterexample :
    let A_hom : HomogeneousLP 2 :=
      [WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 1]]
    0 < zeroMarginEta 2 1 / (cramerBound 2 1) ^ 2 ∧
      ¬ HasMargin A_hom (zeroMarginEta 2 1 / (cramerBound 2 1) ^ 2) := by
  have hpos : 0 < zeroMarginEta 2 1 / (cramerBound 2 1) ^ 2 :=
    div_pos (zeroMarginEta_pos (by omega)) (sq_pos_of_pos (cramerBound_pos (by omega)))
  refine ⟨hpos, ?_⟩
  rw [hasMargin_iff]
  rintro ⟨x, _, hx⟩
  have h1 := hx (WithLp.toLp 2 ![1, 0]) (by simp)
  have h2 := hx (WithLp.toLp 2 ![-1, 0]) (by simp)
  have hn1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp
  have hn2 : ‖(WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp
  rw [inner_normalizeVec, hn1, inv_one, one_mul, PiLp.inner_apply, Fin.sum_univ_two] at h1
  rw [inner_normalizeVec, hn2, inv_one, one_mul, PiLp.inner_apply, Fin.sum_univ_two] at h2
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, mul_neg] at h1 h2
  linarith

/-! ### Variable Elimination and Sharp Lemma `lem:margin-bound` -/

/-- Canonical matrix `(C, g)` representing `Module.finBasis ℝ W` for a subspace `W ≤ ℝᵈ⁺¹`. -/
noncomputable def subspaceEqMatrix {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :
    Matrix (Fin (Module.finrank ℝ W)) (Fin d) ℝ :=
  fun i j ↦ -((Module.finBasis ℝ W i : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.castSucc)

/-- Canonical RHS vector `g` representing `Module.finBasis ℝ W` for a subspace `W ≤ ℝᵈ⁺¹`. -/
noncomputable def subspaceEqRhs {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :
    Fin (Module.finrank ℝ W) → ℝ :=
  fun i ↦ (Module.finBasis ℝ W i : EuclideanSpace ℝ (Fin (d + 1))).ofLp (Fin.last d)

/-- `x` is orthogonal to `W` (via `homogenizePoint x`) iff
`subspaceEqMatrix W *ᵥ x = subspaceEqRhs W`. -/
theorem subspaceEqMatrix_mulVec_iff {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (x : EuclideanSpace ℝ (Fin d)) :
    (∀ w ∈ W, ⟪w, homogenizePoint x⟫ = 0) ↔
      subspaceEqMatrix W *ᵥ x.ofLp = subspaceEqRhs W := by
  set b := Module.finBasis ℝ W
  constructor
  · intro h
    ext i
    have hi := h (b i : EuclideanSpace ℝ (Fin (d + 1))) (b i).2
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc] at hi
    simp only [homogenizePoint_ofLp_castSucc, homogenizePoint_ofLp_last,
      RCLike.inner_apply, conj_trivial] at hi
    simp only [subspaceEqMatrix, subspaceEqRhs, Matrix.mulVec, dotProduct, neg_mul,
      Finset.sum_neg_distrib]
    have hsum : ∑ j : Fin d, (b i : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.castSucc * x.ofLp j =
        ∑ j : Fin d, x.ofLp j * (b i : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.castSucc :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    linarith
  · intro h w hw
    have hw_rep : w = ∑ i, b.repr ⟨w, hw⟩ i • (b i : EuclideanSpace ℝ (Fin (d + 1))) := by
      have h1 := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
    rw [hw_rep, sum_inner]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_left]
    have hi := congr_fun h i
    simp only [subspaceEqMatrix, subspaceEqRhs, Matrix.mulVec, dotProduct, neg_mul,
      Finset.sum_neg_distrib] at hi
    have hinner : ⟪(b i : EuclideanSpace ℝ (Fin (d + 1))), homogenizePoint x⟫ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
      simp only [homogenizePoint_ofLp_castSucc, homogenizePoint_ofLp_last,
        RCLike.inner_apply, conj_trivial]
      have hsum : ∑ j : Fin d, x.ofLp j * (b i : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.castSucc =
          ∑ j : Fin d, (b i : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.castSucc * x.ofLp j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      linarith
    rw [hinner, mul_zero]

/-- If `W` has a consistent solution `x`, then `subspaceEqMatrix W` has linearly independent rows
(hence `finrank W ≤ d` and `∃ e : Fin k ↪ Fin d, (C.submatrix id e).det ≠ 0`). -/
theorem subspaceEqMatrix_linearIndependent_rows {d : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    (hcons : ∃ x : EuclideanSpace ℝ (Fin d), ∀ w ∈ W, ⟪w, homogenizePoint x⟫ = 0) :
    LinearIndependent ℝ (subspaceEqMatrix W).row := by
  obtain ⟨x, hx⟩ := hcons
  set b := Module.finBasis ℝ W
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let w : W := ∑ i, c i • b i
  have hw_cast : ∀ j : Fin d, (w : EuclideanSpace ℝ (Fin (d + 1))).ofLp j.castSucc = 0 := by
    intro j
    have hcj := congr_fun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
      subspaceEqMatrix, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at hcj
    simpa [w, Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcj
  have hw_last : (w : EuclideanSpace ℝ (Fin (d + 1))).ofLp (Fin.last d) = 0 := by
    have horth := hx (w : EuclideanSpace ℝ (Fin (d + 1))) w.2
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc] at horth
    simp only [homogenizePoint_ofLp_castSucc, homogenizePoint_ofLp_last,
      RCLike.inner_apply, conj_trivial, hw_cast, mul_zero, Finset.sum_const_zero, zero_add] at horth
    linarith
  have hw0 : w = 0 := by
    apply Subtype.ext
    ext i
    refine Fin.lastCases hw_last hw_cast i
  intro i
  have hsum_apply : ∀ (s : Finset (Fin (Module.finrank ℝ W)))
      (f : Fin (Module.finrank ℝ W) → Fin (Module.finrank ℝ W) →₀ ℝ),
      (∑ l ∈ s, f l) i = ∑ l ∈ s, f l i := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha _ => simp
  have hrep := congrArg (fun z ↦ b.repr z i) hw0
  rw [map_sum, hsum_apply] at hrep
  simp only [map_smul, map_zero, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply] at hrep
  exact hrep

/-- A complement partition `f : Fin (d - k) ↪ Fin d` for any pivot embedding `e : Fin k ↪ Fin d`. -/
structure PivotPartition (k d : ℕ) where
  /-- Embedding of the `k` pivot coordinates into `Fin d`. -/
  piv : Fin k ↪ Fin d
  /-- Embedding of the `d - k` complementary free coordinates into `Fin d`. -/
  free : Fin (d - k) ↪ Fin d
  disj : ∀ p r, piv p ≠ free r
  cover : ∀ j : Fin d, (∃ p, piv p = j) ∨ (∃ r, free r = j)

/-- Every embedding `e : Fin k ↪ Fin d` extends to a `PivotPartition k d`. -/
noncomputable def PivotPartition.ofEmb {k d : ℕ} (e : Fin k ↪ Fin d) : PivotPartition k d := by
  classical
  have hk_le : k ≤ d := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  let compFin : Finset (Fin d) := Finset.univ \ (Finset.univ.image e)
  have hcard : Fintype.card {j : Fin d // j ∈ compFin} = d - k := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, Finset.card_image_of_injective _ e.injective, Finset.card_univ,
        Fintype.card_fin]
  let eqv : Fin (d - k) ≃ {j : Fin d // j ∈ compFin} := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin (d - k) ↪ Fin d :=
    ⟨fun r ↦ (eqv r).1, fun r1 r2 h ↦ eqv.injective (Subtype.ext h)⟩
  refine ⟨e, f, fun p r heq ↦ ?_, fun j ↦ ?_⟩
  · have hmem : (eqv r).1 ∈ compFin := (eqv r).2
    rw [Finset.mem_sdiff] at hmem
    apply hmem.2
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, heq⟩
  · by_cases hmem : j ∈ Finset.univ.image e
    · left; obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hmem; exact ⟨p, hp⟩
    · right
      have hc : j ∈ compFin := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hmem⟩
      refine ⟨eqv.symm ⟨j, hc⟩, ?_⟩
      change (eqv (eqv.symm ⟨j, hc⟩)).1 = j
      simp

/-- The pivot embedding of `PivotPartition.ofEmb e` is `e`. -/
theorem PivotPartition.ofEmb_piv {k d : ℕ} (e : Fin k ↪ Fin d) :
    (PivotPartition.ofEmb e).piv = e := by rfl

/-- Lift a free-variable vector `xF ∈ ℝ^{d - k}` to `x ∈ ℝᵈ` satisfying `C x = g`. -/
noncomputable def elimLift {k d : ℕ} (C : Matrix (Fin k) (Fin d) ℝ) (g : Fin k → ℝ)
    (P : PivotPartition k d) (xF : EuclideanSpace ℝ (Fin (d - k))) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  let CK := C.submatrix id P.piv
  let CF := C.submatrix id P.free
  let xK : Fin k → ℝ := CK⁻¹ *ᵥ (g - CF *ᵥ xF.ofLp)
  exact WithLp.toLp 2 fun j ↦
    if h : ∃ p, P.piv p = j then xK (Classical.choose h)
    else if h2 : ∃ r, P.free r = j then xF.ofLp (Classical.choose h2)
    else 0

/-- `elimLift` evaluates to `xF r` on every free coordinate `P.free r`. -/
theorem elimLift_free {k d : ℕ} (C : Matrix (Fin k) (Fin d) ℝ) (g : Fin k → ℝ)
    (P : PivotPartition k d) (xF : EuclideanSpace ℝ (Fin (d - k))) (r : Fin (d - k)) :
    (elimLift C g P xF).ofLp (P.free r) = xF.ofLp r := by
  classical
  have h1 : ¬ ∃ p, P.piv p = P.free r := fun ⟨p, hp⟩ ↦ P.disj p r hp
  have h2 : ∃ r', P.free r' = P.free r := ⟨r, rfl⟩
  simp only [elimLift, WithLp.ofLp_toLp, h1, ↓reduceDIte, h2]
  exact congrArg xF.ofLp (P.free.injective (Classical.choose_spec h2))

/-- `elimLift` evaluates to `(CK⁻¹ *ᵥ (g - CF *ᵥ xF)) p` on every pivot coordinate `P.piv p`. -/
theorem elimLift_piv {k d : ℕ} (C : Matrix (Fin k) (Fin d) ℝ) (g : Fin k → ℝ)
    (P : PivotPartition k d) (xF : EuclideanSpace ℝ (Fin (d - k))) (p : Fin k) :
    (elimLift C g P xF).ofLp (P.piv p) =
      ((C.submatrix id P.piv)⁻¹ *ᵥ (g - (C.submatrix id P.free) *ᵥ xF.ofLp)) p := by
  classical
  have h1 : ∃ p', P.piv p' = P.piv p := ⟨p, rfl⟩
  simp only [elimLift, WithLp.ofLp_toLp, h1, ↓reduceDIte]
  congr 1
  exact P.piv.injective (Classical.choose_spec h1)

/-- Partition sum identity over `Fin d` for any `PivotPartition k d`. -/
theorem PivotPartition.sum_eq {k d : ℕ} (P : PivotPartition k d) (φ : Fin d → ℝ) :
    ∑ j : Fin d, φ j = (∑ p : Fin k, φ (P.piv p)) + (∑ r : Fin (d - k), φ (P.free r)) := by
  classical
  let sP : Finset (Fin d) := Finset.univ.image P.piv
  let sF : Finset (Fin d) := Finset.univ.image P.free
  have hdisj : Disjoint sP sF := by
    rw [Finset.disjoint_left]
    intro j hjP hjF
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hjP
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hjF
    exact P.disj p r hr.symm
  have hunion : sP ∪ sF = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, sP, sF, Finset.mem_image, true_and]
    exact P.cover j
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ P.piv.injective h),
      Finset.sum_image (fun _ _ _ _ h ↦ P.free.injective h)]

/-- `elimLift` satisfies `C *ᵥ (elimLift C g P xF) = g` when `(C.submatrix id P.piv).det ≠ 0`. -/
theorem mulVec_elimLift {k d : ℕ} (C : Matrix (Fin k) (Fin d) ℝ) (g : Fin k → ℝ)
    (P : PivotPartition k d) (hdet : (C.submatrix id P.piv).det ≠ 0)
    (xF : EuclideanSpace ℝ (Fin (d - k))) :
    C *ᵥ (elimLift C g P xF).ofLp = g := by
  set CK := C.submatrix id P.piv
  set CF := C.submatrix id P.free
  have hinv : CK * CK⁻¹ = 1 := Matrix.mul_nonsing_inv CK (isUnit_iff_ne_zero.mpr hdet)
  ext i
  simp only [Matrix.mulVec, dotProduct]
  rw [P.sum_eq]
  simp_rw [elimLift_piv, elimLift_free]
  have h1 : (∑ p : Fin k, C i (P.piv p) * (CK⁻¹ *ᵥ (g - CF *ᵥ xF.ofLp)) p) =
      (CK *ᵥ (CK⁻¹ *ᵥ (g - CF *ᵥ xF.ofLp))) i := rfl
  rw [h1, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  simp only [Pi.sub_apply]
  have h2 : ∑ r : Fin (d - k), C i (P.free r) * xF.ofLp r = (CF *ᵥ xF.ofLp) i := rfl
  rw [h2]; ring

/-- Any `x` satisfying `C *ᵥ x = g` is recovered by `elimLift` from its free coordinates. -/
theorem elimLift_restrict_eq {k d : ℕ} (C : Matrix (Fin k) (Fin d) ℝ) (g : Fin k → ℝ)
    (P : PivotPartition k d) (hdet : (C.submatrix id P.piv).det ≠ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : C *ᵥ x.ofLp = g) :
    elimLift C g P (WithLp.toLp 2 fun r ↦ x.ofLp (P.free r)) = x := by
  set CK := C.submatrix id P.piv
  set CF := C.submatrix id P.free
  set xF : EuclideanSpace ℝ (Fin (d - k)) := WithLp.toLp 2 fun r ↦ x.ofLp (P.free r)
  have hinv : CK⁻¹ * CK = 1 := Matrix.nonsing_inv_mul CK (isUnit_iff_ne_zero.mpr hdet)
  ext j
  rcases P.cover j with ⟨p, rfl⟩ | ⟨r, rfl⟩
  · rw [elimLift_piv]
    have hCKx : CK *ᵥ (fun q ↦ x.ofLp (P.piv q)) = g - CF *ᵥ xF.ofLp := by
      ext i
      have hi := congr_fun hx i
      simp only [Matrix.mulVec, dotProduct] at hi
      rw [P.sum_eq] at hi
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, CK, CF, Matrix.submatrix_apply, id, xF]
      linarith
    rw [← hCKx, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  · rw [elimLift_free]

/-- Eliminate the pivot variables `P.piv` from a single constraint `(a, b)` using `C x = g`. -/
noncomputable def elimRow {k d : ℕ} (C : Matrix (Fin k) (Fin d) ℝ) (g : Fin k → ℝ)
    (P : PivotPartition k d) (ab : EuclideanSpace ℝ (Fin d) × ℝ) :
    EuclideanSpace ℝ (Fin (d - k)) × ℝ :=
  let CK := C.submatrix id P.piv
  let CF := C.submatrix id P.free
  let aK : Fin k → ℝ := fun p ↦ ab.1.ofLp (P.piv p)
  (WithLp.toLp 2 fun r ↦
      ab.1.ofLp (P.free r) - ∑ p : Fin k, aK p * ((CK⁻¹ * CF) p r),
    ab.2 - ∑ p : Fin k, aK p * ((CK⁻¹ *ᵥ g) p))

/-- Exact affine identity: `⟪(elimRow ab).1, xF⟫ - (elimRow ab).2 = ⟪ab.1, elimLift xF⟫ - ab.2`. -/
theorem inner_elimRow_sub_eq {k d : ℕ} (C : Matrix (Fin k) (Fin d) ℝ) (g : Fin k → ℝ)
    (P : PivotPartition k d) (ab : EuclideanSpace ℝ (Fin d) × ℝ)
    (xF : EuclideanSpace ℝ (Fin (d - k))) :
    ⟪(elimRow C g P ab).1, xF⟫ - (elimRow C g P ab).2 =
      ⟪ab.1, elimLift C g P xF⟫ - ab.2 := by
  set CK := C.submatrix id P.piv
  set CF := C.submatrix id P.free
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [P.sum_eq]
  simp_rw [elimLift_piv, elimLift_free]
  simp only [elimRow, WithLp.ofLp_toLp]
  have h1 : ∑ p : Fin k, (CK⁻¹ *ᵥ (g - CF *ᵥ xF.ofLp)) p * ab.1.ofLp (P.piv p) =
      (∑ p : Fin k, ab.1.ofLp (P.piv p) * (CK⁻¹ *ᵥ g) p) -
      (∑ r : Fin (d - k), xF.ofLp r *
        ∑ p : Fin k, ab.1.ofLp (P.piv p) * (CK⁻¹ * CF) p r) := by
    have hsub : ∀ p : Fin k, (CK⁻¹ *ᵥ (g - CF *ᵥ xF.ofLp)) p =
        (CK⁻¹ *ᵥ g) p - (CK⁻¹ *ᵥ (CF *ᵥ xF.ofLp)) p := fun p ↦ by
      rw [Matrix.mulVec_sub]; rfl
    simp_rw [hsub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    · simp_rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have h2 : ∑ r : Fin (d - k),
      xF.ofLp r * (ab.1.ofLp (P.free r) - ∑ p : Fin k, ab.1.ofLp (P.piv p) * (CK⁻¹ * CF) p r) =
      (∑ r : Fin (d - k), xF.ofLp r * ab.1.ofLp (P.free r)) -
      (∑ r : Fin (d - k), xF.ofLp r * ∑ p : Fin k, ab.1.ofLp (P.piv p) * (CK⁻¹ * CF) p r) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2]; ring

/-- Invariance of `elimRow` under invertible left-multiplication `[C | g] = M [A' | b']`
(`main.tex:1087-1089`). -/
theorem elimRow_eq_of_left_mul {k d : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.det ≠ 0)
    (A' : Matrix (Fin k) (Fin d) ℝ) (b' : Fin k → ℝ)
    (P : PivotPartition k d) (hA' : (A'.submatrix id P.piv).det ≠ 0)
    (ab : EuclideanSpace ℝ (Fin d) × ℝ) :
    elimRow (M * A') (M *ᵥ b') P ab = elimRow A' b' P ab := by
  set A'K := A'.submatrix id P.piv
  set A'F := A'.submatrix id P.free
  have hCK : (M * A').submatrix id P.piv = M * A'K := by
    ext i j; simp [Matrix.mul_apply, A'K]
  have hCF : (M * A').submatrix id P.free = M * A'F := by
    ext i j; simp [Matrix.mul_apply, A'F]
  have hinv_M : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hinv_A' : IsUnit A'K.det := isUnit_iff_ne_zero.mpr hA'
  have hinv_prod : (M * A'K)⁻¹ = A'K⁻¹ * M⁻¹ := Matrix.mul_inv_rev M A'K
  have hinv_CF : (M * A'K)⁻¹ * (M * A'F) = A'K⁻¹ * A'F := by
    rw [hinv_prod, Matrix.mul_assoc, ← Matrix.mul_assoc M⁻¹ M A'F,
        Matrix.nonsing_inv_mul M hinv_M, Matrix.one_mul]
  have hinv_g : (M * A'K)⁻¹ *ᵥ (M *ᵥ b') = A'K⁻¹ *ᵥ b' := by
    rw [Matrix.mulVec_mulVec, hinv_prod, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul M hinv_M, Matrix.mul_one]
  simp only [elimRow, hCK, hCF, hinv_CF, hinv_g]
  rfl

/-- **Sharp Lemma `lem:margin-bound` (Part 1, entry bound)**: multiplying `elimRow A' b' P ab` by
`|det (A'_K)|` produces an integer vector and scalar bounded in absolute value by
`(k + 1)! * U^{k + 1}`, proved via Schur complement (`Matrix.det_fromBlocks₁₁`). -/
theorem margin_bound_elim_entries {k d U : ℕ} (hU : 1 ≤ U)
    (A' : Matrix (Fin k) (Fin d) ℤ) (b' : Fin k → ℤ)
    (hA' : ∀ i j, |A' i j| ≤ (U : ℤ)) (hb' : ∀ i, |b' i| ≤ (U : ℤ))
    (P : PivotPartition k d) (hdet : ((A'.map ((↑) : ℤ → ℝ)).submatrix id P.piv).det ≠ 0)
    (ab : EuclideanSpace ℝ (Fin d) × ℝ) (hab : IsIntBoundedRow U ab) :
    let D : ℝ := |((A'.map ((↑) : ℤ → ℝ)).submatrix id P.piv).det|
    let er := elimRow (A'.map ((↑) : ℤ → ℝ)) (fun i ↦ (b' i : ℝ)) P ab
    (∀ r : Fin (d - k), |D * er.1.ofLp r| ≤ ((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1)) ∧
      |D * er.2| ≤ ((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) := by
  obtain ⟨aZ, bZ, ha, hb, haU, hbU⟩ := hab
  set A'R := A'.map ((↑) : ℤ → ℝ)
  set N := A'R.submatrix id P.piv
  set aK : Fin k → ℝ := fun p ↦ ab.1.ofLp (P.piv p)
  let : Invertible N := Matrix.invertibleOfIsUnitDet N (isUnit_iff_ne_zero.mpr hdet)
  have hinv_eq : ⅟N = N⁻¹ := Matrix.invOf_eq_nonsing_inv N
  -- Helper: `|N.det * (t - aK ⬝ᵥ (N⁻¹ *ᵥ u))| ≤ (k + 1)! U^{k + 1}` via Schur complement
  have hborder : ∀ (u : Fin k → ℝ) (t : ℝ),
      (∀ q, |u q| ≤ (U : ℝ)) → |t| ≤ (U : ℝ) →
      |(|N.det| * (t - ∑ p : Fin k, aK p * (N⁻¹ *ᵥ u) p))| ≤
        ((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) := by
    intro u t hu ht
    set M := Matrix.fromBlocks N (Matrix.replicateCol Unit u)
      (Matrix.replicateRow Unit aK) (Matrix.of fun _ _ ↦ t)
    have hdet_eq : M.det = N.det * (t - ∑ p : Fin k, aK p * (N⁻¹ *ᵥ u) p) := by
      rw [Matrix.det_fromBlocks₁₁]
      congr 1
      rw [Matrix.det_unique]
      simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
        Matrix.replicateCol_apply, hinv_eq, Matrix.mulVec, dotProduct, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    have hcard : Fintype.card (Fin k ⊕ Unit) = k + 1 := by simp
    have hM_bd : ∀ i j, |M i j| ≤ (U : ℝ) := by
      rintro (i | ⟨⟩) (j | ⟨⟩)
      · simp only [M, Matrix.fromBlocks_apply₁₁, N, A'R, Matrix.submatrix_apply, Matrix.map_apply]
        exact_mod_cast hA' i (P.piv j)
      · simpa [M] using hu i
      · simp only [M, Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, aK, ha]
        exact_mod_cast haU (P.piv j)
      · simpa [M] using ht
    calc |(|N.det| * (t - ∑ p : Fin k, aK p * (N⁻¹ *ᵥ u) p))|
        = |N.det| * |t - ∑ p : Fin k, aK p * (N⁻¹ *ᵥ u) p| := by rw [abs_mul, abs_abs]
      _ = |N.det * (t - ∑ p : Fin k, aK p * (N⁻¹ *ᵥ u) p)| := (abs_mul _ _).symm
      _ = |M.det| := by rw [hdet_eq]
      _ ≤ ((Fintype.card (Fin k ⊕ Unit)).factorial : ℝ) * (U : ℝ) ^ Fintype.card (Fin k ⊕ Unit) :=
          abs_det_le_factorial_mul_pow M (by positivity) hM_bd
      _ = ((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) := by rw [hcard]
  refine ⟨fun r ↦ ?_, ?_⟩
  · have hcol : ∀ p : Fin k, (N⁻¹ * A'R.submatrix id P.free) p r =
        (N⁻¹ *ᵥ fun q ↦ A'R q (P.free r)) p := fun p ↦ rfl
    have hA'r : ∀ q, |A'R q (P.free r)| ≤ (U : ℝ) := fun q ↦ by
      simpa [A'R] using (by exact_mod_cast hA' q (P.free r) : |(A' q (P.free r) : ℝ)| ≤ U)
    have hgoal := hborder (fun q ↦ A'R q (P.free r)) (ab.1.ofLp (P.free r))
      hA'r (by rw [ha]; exact_mod_cast haU (P.free r))
    have heq : (elimRow A'R (fun i ↦ (b' i : ℝ)) P ab).1.ofLp r =
        ab.1.ofLp (P.free r) - ∑ p : Fin k, aK p * (N⁻¹ *ᵥ fun q ↦ A'R q (P.free r)) p := by
      simp only [elimRow, WithLp.ofLp_toLp]; rfl
    simpa only [heq] using hgoal
  · simpa only [elimRow] using
      hborder (fun q ↦ (b' q : ℝ)) ab.2
        (fun q ↦ by exact_mod_cast hb' q)
        (by rw [hb]; exact_mod_cast hbU)

/-- Construct the eliminated, homogenized relaxed LP for Algorithm 3's Perceptron call:
eliminated private rows `A x ≤ b + η`, plus `rep` copies of each public row (`e_last`, eliminated
`-x_j ≤ η` for all `j : Fin d`, and free bounding box `x_r ≤ boxBound d U`). -/
noncomputable def buildElimHomLP {k d : ℕ} (U rep : ℕ)
    (C : Matrix (Fin k) (Fin d) ℝ) (g : Fin k → ℝ) (P : PivotPartition k d)
    (L : GeneralLP d) : HomogeneousLP (d - k + 1) :=
  let η := zeroMarginEta d U
  let privRows : HomogeneousLP (d - k + 1) :=
    L.map fun ab ↦
      let er := elimRow C g P ab
      homogenizeRow er.1 (er.2 + η)
  let pubNegRows : HomogeneousLP (d - k + 1) :=
    (List.finRange d).map fun j ↦
      let er := elimRow C g P (EuclideanSpace.single j (-1 : ℝ), 0)
      homogenizeRow er.1 (er.2 + η)
  let pubBoxRows : HomogeneousLP (d - k + 1) :=
    (List.finRange (d - k)).map fun r ↦
      homogenizeRow (EuclideanSpace.single r (1 : ℝ)) (boxBound d U)
  let pubLast : HomogeneousLP (d - k + 1) :=
    [EuclideanSpace.single (Fin.last (d - k)) (1 : ℝ)]
  let pubOnce := pubLast ++ pubNegRows ++ pubBoxRows
  privRows ++ (List.replicate rep pubOnce).flatten

/-- `buildElimHomLP` preserves `ListNeighbor` on the private constraint list `L`. -/
theorem buildElimHomLP_neighbor {k d U rep : ℕ}
    (C : Matrix (Fin k) (Fin d) ℝ) (g : Fin k → ℝ) (P : PivotPartition k d)
    {L L' : GeneralLP d} (h : ListNeighbor L L') :
    ListNeighbor (buildElimHomLP U rep C g P L) (buildElimHomLP U rep C g P L') := by
  unfold buildElimHomLP
  exact (h.map _).append_right _

/-- **Sharp Lemma `lem:margin-bound` (Part 2, homogenized margin)**: when `k = finrank W < d` and
`{L, W, x ≥ 0}` is feasible with integer entries `≤ U` (`1 ≤ U`), the eliminated homogenized
relaxed LP `buildElimHomLP U rep (subspaceEqMatrix W) (subspaceEqRhs W) P L` has margin at least
`zeroMarginEta d U / (cramerBound d U) ^ 2` (and hence at least `zeroMarginRho d U`). -/
theorem margin_bound_homogenized {d U rep : ℕ} (hd : 0 < d) (hU : 1 ≤ U)
    (L : GeneralLP d) (hL : ∀ ab ∈ L, IsIntBoundedRow U ab)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) (hW : IsIntSpanSubspace U W)
    (hk : Module.finrank ℝ W < d)
    (P : PivotPartition (Module.finrank ℝ W) d)
    (hdet : ((subspaceEqMatrix W).submatrix id P.piv).det ≠ 0)
    (hfeas : ∃ x : EuclideanSpace ℝ (Fin d),
      (∀ j, 0 ≤ x.ofLp j) ∧ (∀ ab ∈ L, ⟪ab.1, x⟫ ≤ ab.2) ∧
      (∀ w ∈ W, ⟪w, homogenizePoint x⟫ = 0)) :
    HasMargin (buildElimHomLP U rep (subspaceEqMatrix W) (subspaceEqRhs W) P L)
      (zeroMarginEta d U / (cramerBound d U) ^ 2) := by
  let k := Module.finrank ℝ W
  set C := subspaceEqMatrix W
  set g := subspaceEqRhs W
  set η := zeroMarginEta d U
  -- Get Cramer-bounded feasible vertex `x`
  obtain ⟨x, hx_nn, hx_bd, hx_L, hx_W⟩ := exists_bounded_solution_generalLP hU L hL W hW hfeas
  have hx_C : C *ᵥ x.ofLp = g := (subspaceEqMatrix_mulVec_iff W x).mp hx_W
  -- Get integer basis `(A', b')` with `C = M * A'`, `g = M *ᵥ b'`
  obtain ⟨A', b', M, hM_det, hA'U, hb'U, hCM, hgM, _⟩ :=
    exists_int_basis_of_isIntSpanSubspace hW
  have hC_eq : C = M * A'.map ((↑) : ℤ → ℝ) := by
    ext i j; simpa [C, subspaceEqMatrix, Matrix.mul_apply] using hCM i j
  have hg_eq : g = M *ᵥ fun i ↦ (b' i : ℝ) := by
    ext i; simpa [g, subspaceEqRhs, Matrix.mulVec, dotProduct] using hgM i
  have hA'K_det : ((A'.map ((↑) : ℤ → ℝ)).submatrix id P.piv).det ≠ 0 := by
    have hsub : C.submatrix id P.piv = M * (A'.map ((↑) : ℤ → ℝ)).submatrix id P.piv := by
      ext i j; rw [hC_eq]; simp [Matrix.mul_apply]
    intro h0
    rw [hsub, Matrix.det_mul, h0, mul_zero] at hdet
    exact hdet rfl
  set D : ℝ := |((A'.map ((↑) : ℤ → ℝ)).submatrix id P.piv).det|
  have hD_ge1 : (1 : ℝ) ≤ D := one_le_abs_det_int (A'.submatrix id P.piv) hA'K_det
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  have hD_le : D ≤ (k.factorial : ℝ) * (U : ℝ) ^ k := by
    have h := abs_det_le_factorial_mul_pow ((A'.map ((↑) : ℤ → ℝ)).submatrix id P.piv)
      (U := (U : ℝ)) (by positivity) fun i j ↦ by
        simp only [Matrix.submatrix_apply, Matrix.map_apply]
        exact_mod_cast hA'U i (P.piv j)
    simpa [Fintype.card_fin] using h
  have hDη_le1 : D * η ≤ 1 := by
    dsimp only [η]; rw [zeroMarginEta_eq_inv]
    have hfac : (k.factorial : ℝ) * (U : ℝ) ^ k ≤ cramerBound d U :=
      factorial_mul_pow_le_cramerBound (by omega) hU
    have hD_cb : D ≤ cramerBound d U := hD_le.trans hfac
    have hden_pos : 0 < 2 * ((d : ℝ) + 1) * cramerBound d U := by
      have := cramerBound_pos (d := d) hU; positivity
    rw [mul_one_div, div_le_one hden_pos]
    nlinarith [cramerBound_pos (d := d) hU]
  -- Define normalized free-variable witness `xHat = homogenizePoint xF / ‖homogenizePoint xF‖`
  let xF : EuclideanSpace ℝ (Fin (d - k)) := WithLp.toLp 2 fun r ↦ x.ofLp (P.free r)
  have hlift : elimLift C g P xF = x := elimLift_restrict_eq C g P hdet hx_C
  let y0 : EuclideanSpace ℝ (Fin (d - k + 1)) := homogenizePoint xF
  have hy0_pos : 0 < ‖y0‖ := by
    have hlast : (1 : ℝ) ≤ ‖y0‖ := by
      calc (1 : ℝ) = |y0.ofLp (Fin.last (d - k))| := by simp [y0, homogenizePoint_ofLp_last]
        _ ≤ ‖y0‖ := PiLp.norm_apply_le y0 (Fin.last (d - k))
    linarith
  have hy0_ub : ‖y0‖ ≤ Real.sqrt ((d - k + 1 : ℕ) : ℝ) * cramerBound d U := by
    have hsq : ‖y0‖ ^ 2 ≤ ((d - k + 1 : ℕ) : ℝ) * (cramerBound d U) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin (d - k + 1), ‖y0.ofLp i‖ ^ 2
          ≤ ∑ _i : Fin (d - k + 1), (cramerBound d U) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine Fin.lastCases ?_ ?_ i
            · simp only [y0, homogenizePoint_ofLp_last, Real.norm_eq_abs, abs_one, one_pow]
              have h1 := one_le_cramerBound (d := d) hU
              nlinarith
            · intro r
              simp only [y0, homogenizePoint_ofLp_castSucc, xF, Real.norm_eq_abs]
              rw [abs_of_nonneg (hx_nn (P.free r))]
              exact pow_le_pow_left₀ (hx_nn (P.free r)) (hx_bd (P.free r)) 2
        _ = ((d - k + 1 : ℕ) : ℝ) * (cramerBound d U) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc ‖y0‖ = Real.sqrt (‖y0‖ ^ 2) := (Real.sqrt_sq hy0_pos.le).symm
      _ ≤ Real.sqrt (((d - k + 1 : ℕ) : ℝ) * (cramerBound d U) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ((d - k + 1 : ℕ) : ℝ) * cramerBound d U := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (cramerBound_pos hU).le]
  let xHat : EuclideanSpace ℝ (Fin (d - k + 1)) := ‖y0‖⁻¹ • y0
  have hxHat_ball : xHat ∈ unitBall (d - k + 1) := by
    rw [mem_unitBall_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0_pos.ne']
  -- Key algebraic inequality: `(d - k + 1) * ((k + 1)! U^{k + 1} + 1) ≤ cramerBound d U`
  have hprod_cb : ((d - k + 1 : ℕ) : ℝ) * (((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) + 1) ≤
      cramerBound d U := by
    have hU1 : (1 : ℝ) ≤ U := Nat.one_le_cast.mpr hU
    have hfac1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) := by
      have hf : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
      have hp : (1 : ℝ) ≤ (U : ℝ) ^ (k + 1) := one_le_pow₀ hU1
      nlinarith
    have hfac_d : ((k + 1).factorial : ℝ) ≤ (d.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hpow_d : (U : ℝ) ^ (k + 1) ≤ (U : ℝ) ^ (d + 1) :=
      pow_le_pow_right₀ hU1 (by omega)
    have hdk_le : ((d - k + 1 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
      exact_mod_cast (by omega : d - k + 1 ≤ d + 1)
    have h2fac := two_mul_factorial_le_succ_pow d hd
    rw [cramerBound_eq_pow]
    calc ((d - k + 1 : ℕ) : ℝ) * (((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) + 1)
        ≤ ((d : ℝ) + 1) * (2 * ((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1)) := by
          refine mul_le_mul hdk_le (by linarith) (by positivity) (by positivity)
      _ ≤ ((d : ℝ) + 1) * (2 * (d.factorial : ℝ) * (U : ℝ) ^ (d + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := mul_le_mul hfac_d hpow_d (by positivity) (by positivity)
          linarith
      _ ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) ^ d * (U : ℝ) ^ (d + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right h2fac (by positivity)
      _ = (((d : ℝ) + 1) * (U : ℝ)) ^ (d + 1) := by rw [mul_pow, pow_succ']; ring
  -- Helper: margin bound for any integer-bounded row `(a, b)` satisfied by `x` (`⟪a, x⟫ ≤ b`)
  have hrow_margin : ∀ ab : EuclideanSpace ℝ (Fin d) × ℝ,
      IsIntBoundedRow U ab → ⟪ab.1, x⟫ ≤ ab.2 →
      zeroMarginEta d U / (cramerBound d U) ^ 2 ≤
        ⟪normalizeVec (homogenizeRow (elimRow C g P ab).1 ((elimRow C g P ab).2 + η)), xHat⟫ := by
    intro ab hab hsat
    set er := elimRow C g P ab
    set h := homogenizeRow er.1 (er.2 + η)
    have her_eq : er = elimRow (A'.map ((↑) : ℤ → ℝ)) (fun i ↦ (b' i : ℝ)) P ab := by
      dsimp only [er]; rw [hC_eq, hg_eq]
      exact elimRow_eq_of_left_mul M hM_det _ _ P hA'K_det ab
    have hbd_er := margin_bound_elim_entries hU A' b' hA'U hb'U P hA'K_det ab hab
    dsimp only at hbd_er
    have hbd_1 : ∀ r, |D * er.1.ofLp r| ≤ ((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) := by
      rw [her_eq]; exact hbd_er.1
    have hbd_2 : |D * er.2| ≤ ((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) := by
      rw [her_eq]; exact hbd_er.2
    -- Inner product `⟪h, y0⟫ ≥ η`
    have hinner_y0 : η ≤ ⟪h, y0⟫ := by
      rw [inner_homogenizeRow_homogenizePoint]
      have haff := inner_elimRow_sub_eq C g P ab xF
      rw [hlift] at haff
      linarith
    have hh_ne : h ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hinner_y0
      linarith [zeroMarginEta_pos (d := d) hU]
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
    -- Norm bound on `D • h`
    have hDh_ub : D * ‖h‖ ≤
        Real.sqrt ((d - k + 1 : ℕ) : ℝ) * (((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) + 1) := by
      set B := ((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) + 1
      have hsq : ‖D • h‖ ^ 2 ≤ ((d - k + 1 : ℕ) : ℝ) * B ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin (d - k + 1), ‖(D • h).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin (d - k + 1), B ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              refine Fin.lastCases ?_ ?_ i
              · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, h, Real.norm_eq_abs]
                rw [homogenizeRow_ofLp_last]
                have habs : |D * (er.2 + η)| ≤ B := by
                  rw [mul_add]
                  calc |D * er.2 + D * η| ≤ |D * er.2| + |D * η| := abs_add_le _ _
                    _ ≤ ((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) + 1 := by
                        rw [abs_of_nonneg (mul_nonneg hD_pos.le (zeroMarginEta_pos hU).le)]
                        linarith
                exact pow_le_pow_left₀ (abs_nonneg _) habs 2
              · intro r
                simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, h,
                  homogenizeRow_ofLp_castSucc, mul_neg, Real.norm_eq_abs, abs_neg]
                have habs : |D * er.1.ofLp r| ≤ B := (hbd_1 r).trans (by linarith)
                exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = ((d - k + 1 : ℕ) : ℝ) * B ^ 2 := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hnorm : D * ‖h‖ = ‖D • h‖ := by
        rw [norm_smul, Real.norm_of_nonneg hD_pos.le]
      rw [hnorm]
      calc ‖D • h‖ = Real.sqrt (‖D • h‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (((d - k + 1 : ℕ) : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt ((d - k + 1 : ℕ) : ℝ) * B := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    -- Combine to get the margin lower bound
    have hden_le : (D * ‖h‖) * ‖y0‖ ≤ (cramerBound d U) ^ 2 := by
      calc (D * ‖h‖) * ‖y0‖
          ≤ (Real.sqrt ((d - k + 1 : ℕ) : ℝ) *
              (((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) + 1)) *
            (Real.sqrt ((d - k + 1 : ℕ) : ℝ) * cramerBound d U) :=
            mul_le_mul hDh_ub hy0_ub hy0_pos.le (by positivity)
        _ = (Real.sqrt ((d - k + 1 : ℕ) : ℝ) * Real.sqrt ((d - k + 1 : ℕ) : ℝ)) *
            (((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) + 1) * cramerBound d U := by ring
        _ = ((d - k + 1 : ℕ) : ℝ) * (((k + 1).factorial : ℝ) * (U : ℝ) ^ (k + 1) + 1) *
            cramerBound d U := by rw [Real.mul_self_sqrt (by positivity)]
        _ ≤ cramerBound d U * cramerBound d U :=
            mul_le_mul_of_nonneg_right hprod_cb (cramerBound_pos hU).le
        _ = (cramerBound d U) ^ 2 := by ring
    rw [inner_normalizeVec, real_inner_smul_right]
    have hnum_ge : D * η ≤ D * ⟪h, y0⟫ := mul_le_mul_of_nonneg_left hinner_y0 hD_pos.le
    have hη_le : η ≤ D * η := le_mul_of_one_le_left (zeroMarginEta_pos hU).le hD_ge1
    have hD_inner_nn : 0 ≤ D * ⟪h, y0⟫ :=
      le_trans (mul_nonneg hD_pos.le (zeroMarginEta_pos hU).le) hnum_ge
    have hgoal : η / (cramerBound d U) ^ 2 ≤ (D * ⟪h, y0⟫) / ((D * ‖h‖) * ‖y0‖) := by
      calc η / (cramerBound d U) ^ 2
          ≤ (D * ⟪h, y0⟫) / (cramerBound d U) ^ 2 :=
            div_le_div_of_nonneg_right (hη_le.trans hnum_ge) (sq_nonneg _)
        _ ≤ (D * ⟪h, y0⟫) / ((D * ‖h‖) * ‖y0‖) :=
            div_le_div_of_nonneg_left hD_inner_nn (by positivity) hden_le
    have heq_rhs : (D * ⟪h, y0⟫) / ((D * ‖h‖) * ‖y0‖) = ‖h‖⁻¹ * (‖y0‖⁻¹ * ⟪h, y0⟫) := by
      field_simp [hD_pos.ne', hh_pos.ne', hy0_pos.ne']
    exact hgoal.trans_eq heq_rhs
  -- Now verify `HasMargin` on every row of `buildElimHomLP`
  rw [hasMargin_iff]
  refine ⟨xHat, hxHat_ball, fun a ha ↦ ?_⟩
  unfold buildElimHomLP at ha
  rw [List.mem_append] at ha
  rcases ha with hpriv | hpub
  · rw [List.mem_map] at hpriv
    obtain ⟨ab, hab_mem, rfl⟩ := hpriv
    exact hrow_margin ab (hL ab hab_mem) (hx_L ab hab_mem)
  · rw [List.mem_flatten] at hpub
    obtain ⟨l, hl_rep, ha_l⟩ := hpub
    have hl_eq : l = _ := List.eq_of_mem_replicate hl_rep
    rw [hl_eq] at ha_l
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at ha_l
    rcases ha_l with (rfl | ⟨j, _, rfl⟩) | ⟨r, _, rfl⟩
    · -- Public `e_last`
      have hn : ‖(EuclideanSpace.single (Fin.last (d - k)) (1 : ℝ) :
          EuclideanSpace ℝ (Fin (d - k + 1)))‖ = 1 := by
        simp [EuclideanSpace.single, PiLp.norm_single]
      rw [inner_normalizeVec, hn, inv_one, one_mul, real_inner_smul_right]
      have hinner : ⟪EuclideanSpace.single (Fin.last (d - k)) (1 : ℝ), y0⟫ = 1 := by
        rw [PiLp.inner_apply, Finset.sum_eq_single (Fin.last (d - k))]
        · simp [EuclideanSpace.single, y0, homogenizePoint_ofLp_last]
        · intro b _ hne
          simp [EuclideanSpace.single, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner, mul_one]
      have hsq_le : Real.sqrt ((d - k + 1 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
        calc Real.sqrt ((d - k + 1 : ℕ) : ℝ)
            ≤ Real.sqrt (((d : ℝ) + 1) ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              have h1 : ((d - k + 1 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
                exact_mod_cast (by omega : d - k + 1 ≤ d + 1)
              nlinarith
          _ = (d : ℝ) + 1 := Real.sqrt_sq (by positivity)
      have h1_le : η / (cramerBound d U) ^ 2 ≤ ‖y0‖⁻¹ := by
        rw [inv_eq_one_div]
        have hden : ‖y0‖ ≤ ((d : ℝ) + 1) * cramerBound d U :=
          hy0_ub.trans (mul_le_mul_of_nonneg_right hsq_le (cramerBound_pos hU).le)
        have hη_le : η ≤ 1 / ((d : ℝ) + 1) := by
          dsimp only [η]; rw [zeroMarginEta_eq_inv]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith [one_le_cramerBound (d := d) hU]
        calc η / (cramerBound d U) ^ 2
            ≤ (1 / ((d : ℝ) + 1)) / cramerBound d U := by
              have hcb1 := one_le_cramerBound (d := d) hU
              have hcb_sq : cramerBound d U ≤ (cramerBound d U) ^ 2 := by nlinarith
              calc η / (cramerBound d U) ^ 2
                  ≤ (1 / ((d : ℝ) + 1)) / (cramerBound d U) ^ 2 :=
                    div_le_div_of_nonneg_right hη_le (sq_nonneg _)
                _ ≤ (1 / ((d : ℝ) + 1)) / cramerBound d U :=
                    div_le_div_of_nonneg_left (by positivity) (cramerBound_pos hU) hcb_sq
          _ = 1 / (((d : ℝ) + 1) * cramerBound d U) := by rw [div_div]
          _ ≤ 1 / ‖y0‖ := one_div_le_one_div_of_le hy0_pos hden
      exact h1_le
    · -- Public `-x_j ≤ η`
      have hrow_int : IsIntBoundedRow U (EuclideanSpace.single j (-1 : ℝ), 0) := by
        refine ⟨fun l ↦ if l = j then -1 else 0, 0, fun l ↦ ?_, by simp,
          fun l ↦ by
            dsimp only
            split_ifs
            · norm_num; exact_mod_cast hU
            · simp,
          by simp⟩
        simp only [EuclideanSpace.single, PiLp.single_apply]
        split_ifs with h
        · subst h; simp
        · simp
      have hrow_sat : ⟪EuclideanSpace.single j (-1 : ℝ), x⟫ ≤ 0 := by
        rw [PiLp.inner_apply, Finset.sum_eq_single j]
        · simp [EuclideanSpace.single]; linarith [hx_nn j]
        · intro l _ hne; simp [EuclideanSpace.single, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hrow_margin _ hrow_int hrow_sat
    · -- Public free bounding box `x_r ≤ boxBound d U`
      set hbox := homogenizeRow (EuclideanSpace.single r (1 : ℝ)) (boxBound d U)
      have hcb_pos : 0 < cramerBound d U := cramerBound_pos hU
      have hinner_box : cramerBound d U ≤ ⟪hbox, y0⟫ := by
        rw [inner_homogenizeRow_homogenizePoint]
        have h1 : ⟪EuclideanSpace.single r (1 : ℝ), xF⟫ = x.ofLp (P.free r) := by
          rw [PiLp.inner_apply, Finset.sum_eq_single r]
          · simp [EuclideanSpace.single, xF]
          · intro l _ hne; simp [EuclideanSpace.single, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, boxBound_eq_two_mul]; linarith [hx_bd (P.free r)]
      have hbox_pos : 0 < ‖hbox‖ := norm_pos_iff.mpr fun h0 ↦ by
        rw [h0, inner_zero_left] at hinner_box
        linarith
      have hbox_norm : ‖hbox‖ ≤ 3 * cramerBound d U := by
        have hsq : ‖hbox‖ ^ 2 ≤ (3 * cramerBound d U) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          simp only [hbox, homogenizeRow_ofLp_castSucc, homogenizeRow_ofLp_last,
            Real.norm_eq_abs, abs_neg]
          have hsum : ∑ i : Fin (d - k),
              |(EuclideanSpace.single r (1 : ℝ) : EuclideanSpace ℝ (Fin (d - k))).ofLp i| ^ 2 =
                1 := by
            rw [Finset.sum_eq_single r]
            · simp [EuclideanSpace.single]
            · intro i _ hne; simp [EuclideanSpace.single, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hbox_nn : 0 ≤ boxBound d U := by rw [boxBound_eq_two_mul]; positivity
          rw [hsum, abs_of_nonneg hbox_nn, boxBound_eq_two_mul]
          have h1 := one_le_cramerBound (d := d) hU
          nlinarith
        nlinarith [norm_nonneg hbox]
      have hsq_le : Real.sqrt ((d - k + 1 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
        calc Real.sqrt ((d - k + 1 : ℕ) : ℝ)
            ≤ Real.sqrt (((d : ℝ) + 1) ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              have h1 : ((d - k + 1 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by
                exact_mod_cast (by omega : d - k + 1 ≤ d + 1)
              nlinarith
          _ = (d : ℝ) + 1 := Real.sqrt_sq (by positivity)
      rw [inner_normalizeVec, real_inner_smul_right]
      have hprod_le : ‖hbox‖ * ‖y0‖ ≤ 3 * ((d : ℝ) + 1) * (cramerBound d U) ^ 2 := by
        calc ‖hbox‖ * ‖y0‖
            ≤ (3 * cramerBound d U) * (((d : ℝ) + 1) * cramerBound d U) :=
              mul_le_mul hbox_norm (hy0_ub.trans
                (mul_le_mul_of_nonneg_right hsq_le hcb_pos.le))
                hy0_pos.le (by positivity)
          _ = 3 * ((d : ℝ) + 1) * (cramerBound d U) ^ 2 := by ring
      have hcb_ge2 : (2 : ℝ) ≤ cramerBound d U := by
        rw [cramerBound_eq_pow]
        have h1 : (2 : ℝ) ≤ ((d : ℝ) + 1) * (U : ℝ) := by
          have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
          have hU1 : (1 : ℝ) ≤ U := Nat.one_le_cast.mpr hU
          nlinarith
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (((d : ℝ) + 1) * (U : ℝ)) ^ (d + 1) := pow_le_pow_left₀ (by norm_num) h1 _
      have hgoal : η / (cramerBound d U) ^ 2 ≤ cramerBound d U / (‖hbox‖ * ‖y0‖) := by
        calc η / (cramerBound d U) ^ 2
            = 1 / (2 * ((d : ℝ) + 1) * (cramerBound d U) ^ 3) := by
              dsimp only [η]; rw [zeroMarginEta_eq_inv]
              have hcb_ne : cramerBound d U ≠ 0 := hcb_pos.ne'
              have hd_ne : (d : ℝ) + 1 ≠ 0 := by positivity
              field_simp
          _ ≤ cramerBound d U / (3 * ((d : ℝ) + 1) * (cramerBound d U) ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hcb_sq : (4 : ℝ) ≤ (cramerBound d U) ^ 2 := by nlinarith
              have h3 : (3 : ℝ) ≤ 2 * (cramerBound d U) ^ 2 := by linarith
              have hfac : 0 ≤ ((d : ℝ) + 1) * (cramerBound d U) ^ 2 := by positivity
              calc 1 * (3 * ((d : ℝ) + 1) * (cramerBound d U) ^ 2)
                  = 3 * (((d : ℝ) + 1) * (cramerBound d U) ^ 2) := by ring
                _ ≤ (2 * (cramerBound d U) ^ 2) * (((d : ℝ) + 1) * (cramerBound d U) ^ 2) :=
                    mul_le_mul_of_nonneg_right h3 hfac
                _ = cramerBound d U * (2 * ((d : ℝ) + 1) * (cramerBound d U) ^ 3) := by ring
          _ ≤ cramerBound d U / (‖hbox‖ * ‖y0‖) :=
              div_le_div_of_nonneg_left hcb_pos.le (by positivity) hprod_le
      calc η / (cramerBound d U) ^ 2
          ≤ cramerBound d U / (‖hbox‖ * ‖y0‖) := hgoal
        _ ≤ ⟪hbox, y0⟫ / (‖hbox‖ * ‖y0‖) :=
            div_le_div_of_nonneg_right hinner_box (by positivity)
        _ = ‖hbox‖⁻¹ * (‖y0‖⁻¹ * ⟪hbox, y0⟫) := by
            field_simp [hbox_pos.ne', hy0_pos.ne']

/-- Lift a homogenized free-variable vector `y ∈ ℝ^{d - k + 1}` back to `ℝᵈ` via `elimLift`. -/
noncomputable def liftHomSolution {k d : ℕ}
    (C : Matrix (Fin k) (Fin d) ℝ) (g : Fin k → ℝ) (P : PivotPartition k d)
    (y : EuclideanSpace ℝ (Fin (d - k + 1))) : EuclideanSpace ℝ (Fin d) :=
  let yLast := y.ofLp (Fin.last (d - k))
  let xF : EuclideanSpace ℝ (Fin (d - k)) := WithLp.toLp 2 fun r ↦ y.ofLp r.castSucc / yLast
  elimLift C g P xF

/-- Measurability of `liftHomSolution` in `y`. -/
theorem measurable_liftHomSolution {k d : ℕ}
    (C : Matrix (Fin k) (Fin d) ℝ) (g : Fin k → ℝ) (P : PivotPartition k d) :
    Measurable (liftHomSolution C g P) := by
  classical
  have hcoord : ∀ j : Fin d, Measurable (fun y : EuclideanSpace ℝ (Fin (d - k + 1)) ↦
      (liftHomSolution C g P y).ofLp j) := by
    intro j
    have hyLast : Measurable (fun y : EuclideanSpace ℝ (Fin (d - k + 1)) ↦
        y.ofLp (Fin.last (d - k))) :=
      (EuclideanSpace.proj (Fin.last (d - k))).continuous.measurable
    have hxF : ∀ r : Fin (d - k), Measurable (fun y : EuclideanSpace ℝ (Fin (d - k + 1)) ↦
        y.ofLp r.castSucc / y.ofLp (Fin.last (d - k))) := fun r ↦
      ((EuclideanSpace.proj r.castSucc).continuous.measurable).div hyLast
    simp only [liftHomSolution, elimLift, WithLp.ofLp_toLp]
    split_ifs with h1 h2
    · set p := Classical.choose h1
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
      refine Finset.measurable_sum _ fun q _ ↦ measurable_const.mul (measurable_const.sub ?_)
      exact Finset.measurable_sum _ fun r _ ↦ measurable_const.mul (hxF r)
    · exact hxF (Classical.choose h2)
    · exact measurable_const
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp (measurable_pi_iff.mpr hcoord)

/-- **Exact recovery from homogenized solution**: if `y ≠ 0` violates fewer than `rep` constraints
of `buildElimHomLP U rep C g P L`, then `y_last > 0`, and `x = liftHomSolution C g P y` satisfies
`C x = g`, `x_j ≥ -zeroMarginEta d U` for every `j : Fin d`, AND the number of rows `(a, b) ∈ L`
with `⟪a, x⟫ > b + zeroMarginEta d U` is at most `violatedCount (buildElimHomLP ...) y`. -/
theorem recover_from_homogenized_solution {k d U rep : ℕ}
    (C : Matrix (Fin k) (Fin d) ℝ) (g : Fin k → ℝ) (P : PivotPartition k d)
    (hdet : (C.submatrix id P.piv).det ≠ 0)
    (L : GeneralLP d) {y : EuclideanSpace ℝ (Fin (d - k + 1))}
    (hy_ne : y ≠ 0)
    (hviol : violatedCount (buildElimHomLP U rep C g P L) y < rep) :
    let x := liftHomSolution C g P y
    C *ᵥ x.ofLp = g ∧
      (∀ j : Fin d, -zeroMarginEta d U ≤ x.ofLp j) ∧
      (L.filter (fun ab ↦ @decide (ab.2 + zeroMarginEta d U < ⟪ab.1, x⟫)
        (Classical.propDecidable _))).length ≤
        violatedCount (buildElimHomLP U rep C g P L) y := by
  classical
  set η := zeroMarginEta d U
  set privRows : HomogeneousLP (d - k + 1) :=
    L.map fun ab ↦
      let er := elimRow C g P ab
      homogenizeRow er.1 (er.2 + η)
  set pubNegRows : HomogeneousLP (d - k + 1) :=
    (List.finRange d).map fun j ↦
      let er := elimRow C g P (EuclideanSpace.single j (-1 : ℝ), 0)
      homogenizeRow er.1 (er.2 + η)
  set pubBoxRows : HomogeneousLP (d - k + 1) :=
    (List.finRange (d - k)).map fun r ↦
      homogenizeRow (EuclideanSpace.single r (1 : ℝ)) (boxBound d U)
  set pubLast : HomogeneousLP (d - k + 1) :=
    [EuclideanSpace.single (Fin.last (d - k)) (1 : ℝ)]
  set pubOnce := pubLast ++ pubNegRows ++ pubBoxRows
  have hbuild_eq : buildElimHomLP U rep C g P L =
      privRows ++ (List.replicate rep pubOnce).flatten := rfl
  have hrep_viol : ∀ m : ℕ,
      violatedCount (List.replicate m pubOnce).flatten y = m * violatedCount pubOnce y := by
    intro m
    induction m with
    | zero =>
      have ha := violatedCount_append ([] : HomogeneousLP (d - k + 1)) [] y
      simp only [List.nil_append] at ha
      simp only [List.replicate_zero, List.flatten_nil, zero_mul]
      omega
    | succ m ih =>
      rw [List.replicate_succ, List.flatten_cons, violatedCount_append, ih]
      ring
  have hviol_split : violatedCount (buildElimHomLP U rep C g P L) y =
      violatedCount privRows y + rep * violatedCount pubOnce y := by
    rw [hbuild_eq, violatedCount_append, hrep_viol]
  have hpub_zero : violatedCount pubOnce y = 0 := by
    by_contra hne
    have h1 : 1 ≤ violatedCount pubOnce y := Nat.one_le_iff_ne_zero.mpr hne
    have hge : rep ≤ violatedCount (buildElimHomLP U rep C g P L) y := by
      rw [hviol_split]
      nlinarith
    omega
  have hpub_sat : ∀ a ∈ pubOnce, 0 ≤ ⟪a, y⟫ :=
    mem_feasibleCone_iff.mp (violatedCount_eq_zero_iff.mp hpub_zero)
  -- Step 1: `y_last ≥ 0`
  have hyLast_nn : 0 ≤ y.ofLp (Fin.last (d - k)) := by
    have hmem : EuclideanSpace.single (Fin.last (d - k)) (1 : ℝ) ∈ pubOnce := by
      simp [pubOnce, pubLast]
    have h0 := hpub_sat _ hmem
    rw [PiLp.inner_apply, Finset.sum_eq_single (Fin.last (d - k))] at h0
    · simpa [EuclideanSpace.single] using h0
    · intro b _ hne; simp [EuclideanSpace.single, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 2: `y_last > 0` (otherwise box + nonnegativity force `y = 0`!)
  have hyLast_pos : 0 < y.ofLp (Fin.last (d - k)) := by
    refine lt_of_le_of_ne hyLast_nn (fun h0 ↦ hy_ne ?_)
    have h0' : y.ofLp (Fin.last (d - k)) = 0 := h0.symm
    ext i
    refine Fin.lastCases h0' (fun r ↦ ?_) i
    -- Upper bound `y_r ≤ 0` from `pubBoxRows`
    have hbox_mem : homogenizeRow (EuclideanSpace.single r (1 : ℝ)) (boxBound d U) ∈ pubOnce := by
      simp only [pubOnce, List.mem_append, pubBoxRows, List.mem_map]
      right; exact ⟨r, List.mem_finRange r, rfl⟩
    have hbox := hpub_sat _ hbox_mem
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc] at hbox
    simp only [homogenizeRow_ofLp_castSucc, homogenizeRow_ofLp_last, h0', zero_mul, add_zero,
      RCLike.inner_apply, conj_trivial] at hbox
    rw [Finset.sum_eq_single r] at hbox
    · simp only [EuclideanSpace.single, PiLp.single_eq_same, mul_neg, mul_one] at hbox
      -- Lower bound `y_r ≥ 0` from `pubNegRows` at `j = P.free r`!
      have hneg_mem : homogenizeRow (elimRow C g P (EuclideanSpace.single (P.free r) (-1 : ℝ), 0)).1
          ((elimRow C g P (EuclideanSpace.single (P.free r) (-1 : ℝ), 0)).2 + η) ∈ pubOnce := by
        simp only [pubOnce, List.mem_append, pubNegRows, List.mem_map]
        left; right; exact ⟨P.free r, List.mem_finRange _, rfl⟩
      have hneg := hpub_sat _ hneg_mem
      have hrow_free : (elimRow C g P (EuclideanSpace.single (P.free r) (-1 : ℝ), 0)).1 =
          EuclideanSpace.single r (-1 : ℝ) := by
        ext s
        simp only [elimRow, WithLp.ofLp_toLp, EuclideanSpace.single, PiLp.single_apply]
        have hsum0 : ∑ p : Fin k,
            (if P.piv p = P.free r then (-1 : ℝ) else 0) *
              ((C.submatrix id P.piv)⁻¹ * C.submatrix id P.free) p s = 0 :=
          Finset.sum_eq_zero fun p _ ↦ by simp [P.disj p r]
        rw [hsum0, sub_zero]
        by_cases hsr : s = r
        · subst hsr; simp
        · have hne : P.free s ≠ P.free r := fun heq ↦ hsr (P.free.injective heq)
          simp [hsr, hne]
      rw [hrow_free, PiLp.inner_apply, Fin.sum_univ_castSucc] at hneg
      simp only [homogenizeRow_ofLp_castSucc, homogenizeRow_ofLp_last, h0', zero_mul, add_zero,
        RCLike.inner_apply, conj_trivial] at hneg
      rw [Finset.sum_eq_single r] at hneg
      · simp only [EuclideanSpace.single, PiLp.single_eq_same, neg_neg, mul_one] at hneg
        change y.ofLp r.castSucc = 0
        linarith
      · intro s _ hne; simp [EuclideanSpace.single, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hne; simp [EuclideanSpace.single, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Express `y = yLast • homogenizePoint xF`
  set yLast := y.ofLp (Fin.last (d - k))
  let xF : EuclideanSpace ℝ (Fin (d - k)) := WithLp.toLp 2 fun r ↦ y.ofLp r.castSucc / yLast
  have hy_eq : y = yLast • homogenizePoint xF := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [homogenizePoint_ofLp_last, yLast]
    · intro r
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, homogenizePoint_ofLp_castSucc,
        xF]
      rw [mul_div_cancel₀ _ hyLast_pos.ne']
  have hinner_hom : ∀ ab : EuclideanSpace ℝ (Fin d) × ℝ,
      ⟪homogenizeRow (elimRow C g P ab).1 ((elimRow C g P ab).2 + η), y⟫ =
        yLast * (ab.2 + η - ⟪ab.1, liftHomSolution C g P y⟫) := by
    intro ab
    have hlift_eq : liftHomSolution C g P y = elimLift C g P xF := rfl
    rw [hlift_eq, hy_eq, real_inner_smul_right, inner_homogenizeRow_homogenizePoint]
    have haff := inner_elimRow_sub_eq C g P ab xF
    congr 1; linarith
  refine ⟨mulVec_elimLift C g P hdet xF, fun j ↦ ?_, ?_⟩
  · have hmem : homogenizeRow (elimRow C g P (EuclideanSpace.single j (-1 : ℝ), 0)).1
        ((elimRow C g P (EuclideanSpace.single j (-1 : ℝ), 0)).2 + η) ∈ pubOnce := by
      simp only [pubOnce, List.mem_append, pubNegRows, List.mem_map]
      left; right; exact ⟨j, List.mem_finRange j, rfl⟩
    have h0 := hpub_sat _ hmem
    rw [hinner_hom] at h0
    have hnn : 0 ≤ (0 : ℝ) + η - ⟪EuclideanSpace.single j (-1 : ℝ), liftHomSolution C g P y⟫ :=
      nonneg_of_mul_nonneg_right h0 hyLast_pos
    have hin : ⟪EuclideanSpace.single j (-1 : ℝ), liftHomSolution C g P y⟫ =
        -(liftHomSolution C g P y).ofLp j := by
      rw [PiLp.inner_apply, Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro l _ hne; simp [EuclideanSpace.single, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hin] at hnn; linarith
  · calc (L.filter (fun ab ↦ @decide (ab.2 + η < ⟪ab.1, liftHomSolution C g P y⟫)
            (Classical.propDecidable _))).length
        = violatedCount privRows y := by
          rw [violatedCount_eq_countP]
          dsimp only [privRows]
          rw [List.countP_map, List.countP_eq_length_filter]
          congr 1
          refine List.filter_congr fun ab _ ↦ ?_
          simp only [Function.comp_apply, decide_eq_decide, hinner_hom]
          constructor
          · intro hlt
            exact mul_neg_of_pos_of_neg hyLast_pos (by linarith)
          · intro hlt
            have : ab.2 + η - ⟪ab.1, liftHomSolution C g P y⟫ < 0 :=
              neg_of_mul_neg_right hlt hyLast_pos.le
            linarith
      _ ≤ violatedCount (buildElimHomLP U rep C g P L) y := by
          rw [hviol_split]; omega

end Papers.arxiv_2507_10946
