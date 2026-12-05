module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Difeng Cai, Paulina Sepúlveda,
   "Data-Driven Self-Supervised Learning for the Discovery of Solution Singularity for Partial
   Differential Equations", arXiv:2506.23344 (v1), https://arxiv.org/abs/2506.23344v1. Original
   paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23344.ProbabilisticMLE
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Planar Polynomial Basis and PDE Singularity Benchmarks

Formalizes the bivariate polynomial basis, planar domains, and planar PDE singularity benchmarks
from Sections 2 and 5 of Difeng Cai and Paulina Sepúlveda, *Data-Driven Self-Supervised Learning
for the Discovery of Solution Singularity for Partial Differential Equations*
(`arXiv:2506.23344v1`), proved under standard Lean axioms:
1. **Bivariate polynomial basis & indexing**: `polyBasisDim`, `polyTermIndex`, `polyTermEquiv`,
   `planarPolyBasis`, general triangular expansion (`detectionFun_planarPolyBasis_eq_sum`), and
   explicit degree-2 expansion (`detectionFun_planarPolyBasis_two_eq`).
2. **Planar domains & closures**: `unitSquareOpen` (`(-1, 1)²`) and `rightHalfRectOpen`
   (`(0, 1) × (-1, 1)`) with exact topological closures and boundedness.
3. **Planar PDE benchmarks & exact unit-norm coefficients**:
   * Interior circle (`reactionDiffusionCircleSol`, `circleSingularityFun`, `circleUnitCoeffs`),
   * `L`-shaped boundary layer (`boundaryLayerSol`, `lShapeUnitCoeffs`),
   * `X`-shaped jump singularity (`xShapeStepFun`, `xShapeUnitCoeffs`),
   * Concentric semicircles with rotational advection (`concentricSemicircleSol`,
     `semicircleUnitCoeffs`, `semicircleUnitCoeffs_five_digit_bounds`,
     `rotationalAdvection_dot_grad_radiusSq`).

## Main declarations

In `namespace Papers.arxiv_2506_23344`:
* `polyBasisDim`, `polyTermIndex`, `polyTermIndex_sub_le`, `polyTermIndex_lt`,
  `polyTermIndex_injective`, `polyTermIndex_surjective`, `polyTermEquiv`, `planarPolyBasis`,
  `planarPolyBasis_apply_polyTermIndex`, `continuous_planarPolyBasis`,
  `detectionFun_planarPolyBasis_eq_sum`, `detectionFun_planarPolyBasis_two_eq`.
* `unitSquareOpen`, `closure_unitSquareOpen`, `isBounded_unitSquareOpen`,
  `rightHalfRectOpen`, `closure_rightHalfRectOpen`, `isBounded_rightHalfRectOpen`.
* `reactionDiffusionCircleSol`, `circleSingularityFun`, `circleUnitCoeffs`,
  `reactionDiffusionCircleSol_eq_neg_one_iff`, `norm_eq_half_of_mem_singularitySet_circle`,
  `circleUnitCoeffs_mem_unitSphere`, `detectionFun_circleUnitCoeffs_eq`,
  `singularitySet_circleUnitCoeffs`.
* `boundaryLayerSol`, `lShapeUnitCoeffs`, `lShapeUnitCoeffs_mem_unitSphere`,
  `detectionFun_lShapeUnitCoeffs_eq`, `detectionFun_lShapeUnitCoeffs_ne_zero_of_mem_unitSquareOpen`,
  `singularitySet_lShapeUnitCoeffs`.
* `xShapeStepFun`, `xShapeUnitCoeffs`, `xShapeUnitCoeffs_mem_unitSphere`,
  `detectionFun_xShapeUnitCoeffs_eq`, `mem_singularitySet_xShapeUnitCoeffs_iff`.
* `concentricSemicircleSol`, `semicircleUnitCoeffs`, `semicircleUnitCoeffs_mem_unitSphere`,
  `detectionFun_semicircleUnitCoeffs_eq`, `singularitySet_semicircleUnitCoeffs`,
  `semicircleUnitCoeffs_five_digit_bounds`, `rotationalAdvection_dot_grad_radiusSq`.

## Source correspondence

Anchored to `draft.tex` (`arXiv:2506.23344v1`):
* Section 2 (, lines 162–180): bivariate polynomial basis (`\eqref{eq:poly}`,
  `\eqref{eq:polydegree2}`).
* Section 5 (, lines 621–1047, Examples 1–3, Tables 1–4): planar domains,
  interior circle, `L`-shaped boundary layer, `X`-shaped jump, and concentric semicircles.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Real
open Function Metric Set

namespace Papers.arxiv_2506_23344

/-! ### Bivariate Polynomial Basis and Exact Indexing Bijection -/

section PolynomialBasis

/-- Number of bivariate monomials of total degree at most `n`: `(n + 1) * (n + 2) / 2`. -/
def polyBasisDim (n : ℕ) : ℕ := (n + 1) * (n + 2) / 2

theorem polyBasisDim_def (n : ℕ) : polyBasisDim n = (n + 1) * (n + 2) / 2 := rfl
@[simp, grind =] theorem polyBasisDim_zero : polyBasisDim 0 = 1 := rfl
@[simp, grind =] theorem polyBasisDim_two : polyBasisDim 2 = 6 := rfl
@[simp, grind =] theorem polyBasisDim_four : polyBasisDim 4 = 15 := rfl

instance instNeZeroPolyBasisDim (n : ℕ) : NeZero (polyBasisDim n) :=
  ⟨Nat.ne_of_gt <| by rw [polyBasisDim_def]; exact Nat.div_pos (by nlinarith) (by decide)⟩

private lemma polyBasisDim_succ (n : ℕ) :
    polyBasisDim (n + 1) = (n + 1) + polyBasisDim n + 1 := by
  rw [polyBasisDim_def, polyBasisDim_def]
  have h1 : (n + 1 + 1) * (n + 1 + 2) = (n + 1) * (n + 2) + 2 * (n + 2) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by decide)]; omega

/-- Triangular linear index `i * (n + 2) - i * (i + 1) / 2 + j` for `x^i y^j` (`i + j ≤ n`). -/
def polyTermIndex (n i j : ℕ) : ℕ := i * (n + 2) - i * (i + 1) / 2 + j

theorem polyTermIndex_def (n i j : ℕ) :
    polyTermIndex n i j = i * (n + 2) - i * (i + 1) / 2 + j := rfl

/-- Guard: `i * (i + 1) / 2 ≤ i * (n + 2)` whenever `i ≤ n`. -/
theorem polyTermIndex_sub_le {n i : ℕ} (hi : i ≤ n) : i * (i + 1) / 2 ≤ i * (n + 2) := by
  apply Nat.div_le_of_le_mul
  have : i * (i + 1) ≤ i * (2 * (n + 2)) := Nat.mul_le_mul_left i (by omega)
  linarith

private lemma two_mul_polyTermIndex {n i j : ℕ} (hi : i ≤ n) :
    2 * polyTermIndex n i j =
      (n + 1) * (n + 2) - (n - i + 1) * (n - i + 2) + 2 * j := by
  have heven : 2 ∣ i * (i + 1) := Nat.even_mul_succ_self i |>.two_dvd
  have hsub := polyTermIndex_sub_le hi
  have hprod : (n - i + 1) * (n - i + 2) ≤ (n + 1) * (n + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [polyTermIndex_def]; zify [hsub, hprod]
  have hdiv : (2 : ℤ) * ((i * (i + 1) / 2 : ℕ) : ℤ) = (i : ℤ) * (i + 1) := by
    have : ((i * (i + 1) / 2 : ℕ) : ℤ) * 2 = (i : ℤ) * (i + 1) := by
      exact_mod_cast Nat.div_mul_cancel heven
    linarith
  have hcast : ((n - i : ℕ) : ℤ) = (n : ℤ) - i := Int.ofNat_sub hi
  have hcast_div : ((i * (i + 1) / 2 : ℕ) : ℤ) = (i : ℤ) * (i + 1) / 2 := by
    exact_mod_cast (rfl : i * (i + 1) / 2 = i * (i + 1) / 2)
  rw [hcast]; rw [show (i : ℤ) * (i + 1) / 2 = ((i * (i + 1) / 2 : ℕ) : ℤ) by push_cast; rfl]
  linear_combination -hdiv

/-- Range bound: `polyTermIndex n i j < polyBasisDim n` whenever `i + j ≤ n`. -/
theorem polyTermIndex_lt {n i j : ℕ} (hij : i + j ≤ n) : polyTermIndex n i j < polyBasisDim n := by
  have hi : i ≤ n := le_trans (Nat.le_add_right i j) hij
  have h2 := two_mul_polyTermIndex hi (j := j)
  have hle_j : 2 * j ≤ 2 * (n - i) := by omega
  have hbound : 2 * polyTermIndex n i j + 1 < (n + 1) * (n + 2) := by
    have hge : (n - i + 1) * (n - i + 2) ≤ (n + 1) * (n + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hrem : 2 * (n - i) + 1 < (n - i + 1) * (n - i + 2) := by nlinarith
    omega
  rw [polyBasisDim_def]; omega

private lemma polyTermIndex_zero (n j : ℕ) : polyTermIndex n 0 j = j := by simp [polyTermIndex_def]

private lemma polyTermIndex_succ_succ {n i : ℕ} (hi : i ≤ n) (j : ℕ) :
    polyTermIndex (n + 1) (i + 1) j = (n + 2) + polyTermIndex n i j := by
  have htri : (i + 1) * (i + 2) / 2 = i * (i + 1) / 2 + (i + 1) := by
    have hmul : (i + 1) * (i + 2) = i * (i + 1) + 2 * (i + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide)]
  have hsub1 : i * (i + 1) / 2 + (i + 1) ≤ (i + 1) * (n + 3) := by
    simpa [htri] using polyTermIndex_sub_le (n := n + 1) (i := i + 1) (by omega)
  have hsub0 : i * (i + 1) / 2 ≤ i * (n + 2) := polyTermIndex_sub_le hi
  rw [polyTermIndex_def, polyTermIndex_def, htri]; zify [hsub1, hsub0]; ring

theorem polyTermIndex_injective (n : ℕ) :
    Injective (fun p : {p : ℕ × ℕ // p.1 + p.2 ≤ n} ↦
      (⟨polyTermIndex n p.1.1 p.1.2, polyTermIndex_lt p.2⟩ : Fin (polyBasisDim n))) := by
  induction n with
  | zero =>
    rintro ⟨⟨i₁, j₁⟩, _⟩ ⟨⟨i₂, j₂⟩, _⟩ _
    have hi₁ : i₁ = 0 := by omega
    have hj₁ : j₁ = 0 := by omega
    have hi₂ : i₂ = 0 := by omega
    have hj₂ : j₂ = 0 := by omega
    subst hi₁ hj₁ hi₂ hj₂; rfl
  | succ n ih =>
    rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ heq
    have hval : polyTermIndex (n + 1) i₁ j₁ = polyTermIndex (n + 1) i₂ j₂ := congrArg Fin.val heq
    rcases i₁ with _ | i₁ <;> rcases i₂ with _ | i₂
    · simp only [polyTermIndex_zero] at hval; subst hval; rfl
    · rw [polyTermIndex_zero, polyTermIndex_succ_succ (by omega)] at hval; exfalso; omega
    · rw [polyTermIndex_zero, polyTermIndex_succ_succ (by omega)] at hval; exfalso; omega
    · rw [polyTermIndex_succ_succ (by omega), polyTermIndex_succ_succ (by omega)] at hval
      have h₁' : i₁ + j₁ ≤ n := by omega
      have h₂' : i₂ + j₂ ≤ n := by omega
      have h' :
          (fun p : {p : ℕ × ℕ // p.1 + p.2 ≤ n} ↦
            (⟨polyTermIndex n p.1.1 p.1.2, polyTermIndex_lt p.2⟩ : Fin (polyBasisDim n)))
            ⟨(i₁, j₁), h₁'⟩ =
          (fun p : {p : ℕ × ℕ // p.1 + p.2 ≤ n} ↦
            (⟨polyTermIndex n p.1.1 p.1.2, polyTermIndex_lt p.2⟩ : Fin (polyBasisDim n)))
            ⟨(i₂, j₂), h₂'⟩ := by
        ext; change polyTermIndex n i₁ j₁ = polyTermIndex n i₂ j₂; omega
      have hij_eq := Prod.mk.inj (congrArg Subtype.val (ih h'))
      have hi_eq : i₁ = i₂ := hij_eq.1
      have hj_eq : j₁ = j₂ := hij_eq.2
      subst hi_eq hj_eq; rfl

theorem polyTermIndex_surjective (n : ℕ) :
    Surjective (fun p : {p : ℕ × ℕ // p.1 + p.2 ≤ n} ↦
      (⟨polyTermIndex n p.1.1 p.1.2, polyTermIndex_lt p.2⟩ : Fin (polyBasisDim n))) := by
  induction n with
  | zero =>
    intro k; refine ⟨⟨(0, 0), by decide⟩, Fin.ext ?_⟩
    have hk : k.val = 0 := by
      have hklt : k.val < 1 := by simpa [polyBasisDim_zero] using k.isLt
      omega
    change polyTermIndex 0 0 0 = k.val; rw [hk, polyTermIndex_zero]
  | succ n ih =>
    intro k; by_cases hk : k.val < n + 2
    · refine ⟨⟨(0, k.val), by omega⟩, Fin.ext ?_⟩
      change polyTermIndex (n + 1) 0 k.val = k.val; exact polyTermIndex_zero (n + 1) k.val
    · have hlt : k.val - (n + 2) < polyBasisDim n := by
        have hklt : k.val < (n + 1) + polyBasisDim n + 1 := by
          simpa [polyBasisDim_succ] using k.isLt
        omega
      obtain ⟨⟨⟨i, j⟩, hij⟩, hfin⟩ := ih ⟨k.val - (n + 2), hlt⟩
      refine ⟨⟨(i + 1, j), by omega⟩, Fin.ext ?_⟩
      have hval : polyTermIndex n i j = k.val - (n + 2) := congrArg Fin.val hfin
      change polyTermIndex (n + 1) (i + 1) j = k.val
      rw [polyTermIndex_succ_succ (by omega), hval]; omega

/-- Exact bijection between `{p : ℕ × ℕ // p.1 + p.2 ≤ n}` and `Fin (polyBasisDim n)` via
`polyTermIndex`. -/
noncomputable def polyTermEquiv (n : ℕ) :
    {p : ℕ × ℕ // p.1 + p.2 ≤ n} ≃ Fin (polyBasisDim n) :=
  Equiv.ofBijective (fun p ↦ ⟨polyTermIndex n p.1.1 p.1.2, polyTermIndex_lt p.2⟩)
    ⟨polyTermIndex_injective n, polyTermIndex_surjective n⟩

@[simp, grind =] theorem polyTermEquiv_apply_val (n : ℕ) (p : {p : ℕ × ℕ // p.1 + p.2 ≤ n}) :
    (polyTermEquiv n p).val = polyTermIndex n p.1.1 p.1.2 := rfl

@[simp] theorem polyTermEquiv_symm_polyTermIndex {n i j : ℕ} (hij : i + j ≤ n) :
    (polyTermEquiv n).symm ⟨polyTermIndex n i j, polyTermIndex_lt hij⟩ = ⟨(i, j), hij⟩ :=
  (polyTermEquiv n).symm_apply_apply ⟨(i, j), hij⟩

/-- Bivariate polynomial basis function `φ_k(x, y) = x^i y^j` corresponding to `k` under
`polyTermEquiv n`. -/
noncomputable def planarPolyBasis (n : ℕ) (k : Fin (polyBasisDim n))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x.ofLp 0 ^ ((polyTermEquiv n).symm k).1.1 * x.ofLp 1 ^ ((polyTermEquiv n).symm k).1.2

theorem planarPolyBasis_def (n : ℕ) (k : Fin (polyBasisDim n)) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPolyBasis n k x =
      x.ofLp 0 ^ ((polyTermEquiv n).symm k).1.1 * x.ofLp 1 ^ ((polyTermEquiv n).symm k).1.2 :=
  rfl

@[simp, grind =] theorem planarPolyBasis_polyTermEquiv (n : ℕ)
    (p : {p : ℕ × ℕ // p.1 + p.2 ≤ n}) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPolyBasis n (polyTermEquiv n p) x = x.ofLp 0 ^ p.1.1 * x.ofLp 1 ^ p.1.2 := by
  rw [planarPolyBasis_def, Equiv.symm_apply_apply]

/-- Evaluation of `planarPolyBasis n` at a triangular index `polyTermIndex n i j`. -/
theorem planarPolyBasis_apply_polyTermIndex {n i j : ℕ} (hij : i + j ≤ n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPolyBasis n ⟨polyTermIndex n i j, polyTermIndex_lt hij⟩ x =
      x.ofLp 0 ^ i * x.ofLp 1 ^ j := by
  rw [planarPolyBasis_def, polyTermEquiv_symm_polyTermIndex hij]

/-- Every basis function `planarPolyBasis n k` is continuous on `ℝ²`. -/
theorem continuous_planarPolyBasis (n : ℕ) (k : Fin (polyBasisDim n)) :
    Continuous (planarPolyBasis n k) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 := PiLp.continuous_apply 2 _ 1
  exact (hc0.pow _).mul (hc1.pow _)

/-- General bivariate polynomial expansion of `detectionFun (planarPolyBasis n) c x` in the
triangular order `∑ i ≤ n, ∑ j ≤ n - i, c_{k(i,j)} x^i y^j`. -/
theorem detectionFun_planarPolyBasis_eq_sum (n : ℕ)
    (c : EuclideanSpace ℝ (Fin (polyBasisDim n))) (x : EuclideanSpace ℝ (Fin 2)) :
    detectionFun (planarPolyBasis n) c x =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - i + 1),
        c.ofLp (Fin.ofNat (polyBasisDim n) (polyTermIndex n i j)) *
          x.ofLp 0 ^ i * x.ofLp 1 ^ j := by
  rw [detectionFun_def]
  let e : (Σ i : Fin (n + 1), Fin (n - i.val + 1)) ≃ {p : ℕ × ℕ // p.1 + p.2 ≤ n} :=
    { toFun := fun ⟨i, j⟩ ↦ ⟨(i.val, j.val), by omega⟩
      invFun := fun p ↦ ⟨⟨p.1.1, by have h := p.2; omega⟩,
        ⟨p.1.2, by change p.1.2 < n - p.1.1 + 1; have h := p.2; omega⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [← (e.trans (polyTermEquiv n)).sum_comp, Fintype.sum_sigma]
  have hlhs :
      (∑ i : Fin (n + 1), ∑ j : Fin (n - i.val + 1),
        c.ofLp ((e.trans (polyTermEquiv n)) ⟨i, j⟩) *
          planarPolyBasis n ((e.trans (polyTermEquiv n)) ⟨i, j⟩) x) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n - i.val + 1),
        c.ofLp (Fin.ofNat (polyBasisDim n) (polyTermIndex n i.val j.val)) *
          x.ofLp 0 ^ i.val * x.ofLp 1 ^ j.val := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : i.val + j.val ≤ n := by omega
    have hidx : (e.trans (polyTermEquiv n)) ⟨i, j⟩ =
        Fin.ofNat (polyBasisDim n) (polyTermIndex n i.val j.val) := by
      ext; change polyTermIndex n i.val j.val = (polyTermIndex n i.val j.val) % polyBasisDim n
      exact (Nat.mod_eq_of_lt (polyTermIndex_lt hij)).symm
    change c.ofLp ((e.trans (polyTermEquiv n)) ⟨i, j⟩) *
        planarPolyBasis n (polyTermEquiv n (e ⟨i, j⟩)) x = _
    rw [planarPolyBasis_polyTermEquiv, hidx]; dsimp [e]; ring
  rw [hlhs, ← Fin.sum_univ_eq_sum_range (n := n + 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range _ (n - i.val + 1)]

/-- Explicit degree-2 bivariate polynomial expansion:
`f(x, y) = c₀ + c₁ y + c₂ y² + c₃ x + c₄ x y + c₅ x²`. -/
theorem detectionFun_planarPolyBasis_two_eq (c : EuclideanSpace ℝ (Fin 6))
    (x : EuclideanSpace ℝ (Fin 2)) :
    detectionFun (planarPolyBasis 2) c x =
      c.ofLp 0 + c.ofLp 1 * x.ofLp 1 + c.ofLp 2 * x.ofLp 1 ^ 2 +
        c.ofLp 3 * x.ofLp 0 + c.ofLp 4 * x.ofLp 0 * x.ofLp 1 + c.ofLp 5 * x.ofLp 0 ^ 2 := by
  rw [detectionFun_planarPolyBasis_eq_sum 2 c x]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : Fin.ofNat (polyBasisDim 2) (polyTermIndex 2 0 0) = 0 := rfl
  have h1 : Fin.ofNat (polyBasisDim 2) (polyTermIndex 2 0 1) = 1 := rfl
  have h2 : Fin.ofNat (polyBasisDim 2) (polyTermIndex 2 0 (2 - 0)) = 2 := rfl
  have h3 : Fin.ofNat (polyBasisDim 2) (polyTermIndex 2 1 0) = 3 := rfl
  have h4 : Fin.ofNat (polyBasisDim 2) (polyTermIndex 2 1 (2 - 1)) = 4 := rfl
  have h5 : Fin.ofNat (polyBasisDim 2) (polyTermIndex 2 2 (2 - 2)) = 5 := rfl
  have hz : Finset.range (2 - 2) = ∅ := rfl
  rw [hz, Finset.sum_empty, zero_add, h0, h1, h2, h3, h4, h5]
  change (c.ofLp 0 * x.ofLp 0 ^ 0 * x.ofLp 1 ^ 0 +
      c.ofLp 1 * x.ofLp 0 ^ 0 * x.ofLp 1 ^ 1 +
      c.ofLp 2 * x.ofLp 0 ^ 0 * x.ofLp 1 ^ (2 - 0)) +
    (c.ofLp 3 * x.ofLp 0 ^ 1 * x.ofLp 1 ^ 0 +
      c.ofLp 4 * x.ofLp 0 ^ 1 * x.ofLp 1 ^ (2 - 1)) +
    (c.ofLp 5 * x.ofLp 0 ^ 2 * x.ofLp 1 ^ (2 - 2)) = _
  ring

end PolynomialBasis

/-! ### Planar Domains and Their Closures -/

section PlanarDomains

/-- Open unit square `(-1, 1)²` in `ℝ²`. -/
def unitSquareOpen : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x.ofLp 0 ∈ Ioo (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Ioo (-1 : ℝ) 1}

theorem unitSquareOpen_def :
    unitSquareOpen = {x : EuclideanSpace ℝ (Fin 2) |
      x.ofLp 0 ∈ Ioo (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Ioo (-1 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_unitSquareOpen_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareOpen ↔ x.ofLp 0 ∈ Ioo (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Ioo (-1 : ℝ) 1 := Iff.rfl

/-- Open right half-rectangle `(0, 1) × (-1, 1)` in `ℝ²`. -/
def rightHalfRectOpen : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x.ofLp 0 ∈ Ioo (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Ioo (-1 : ℝ) 1}

theorem rightHalfRectOpen_def :
    rightHalfRectOpen = {x : EuclideanSpace ℝ (Fin 2) |
      x.ofLp 0 ∈ Ioo (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Ioo (-1 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_rightHalfRectOpen_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rightHalfRectOpen ↔ x.ofLp 0 ∈ Ioo (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Ioo (-1 : ℝ) 1 := Iff.rfl

private def planarCoordHomeomorph : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun x := (x.ofLp 0, x.ofLp 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (by
    refine continuous_pi fun i ↦ ?_; fin_cases i <;> [exact continuous_fst; exact continuous_snd])

private lemma closure_planar_rect {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    closure ({x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 ∈ Ioo a₀ b₀ ∧ x.ofLp 1 ∈ Ioo a₁ b₁}) =
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 ∈ Icc a₀ b₀ ∧ x.ofLp 1 ∈ Icc a₁ b₁} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x.ofLp 0 ∈ Ioo a₀ b₀ ∧ x.ofLp 1 ∈ Ioo a₁ b₁}
  have himg : planarCoordHomeomorph '' S = Ioo a₀ b₀ ×ˢ Ioo a₁ b₁ := by
    ext ⟨u, v⟩
    refine ⟨fun ⟨x, hx, h⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
    · have h0 := congrArg Prod.fst h
      have h1 := congrArg Prod.snd h
      exact ⟨h0 ▸ hx.1, h1 ▸ hx.2⟩
    · exact ⟨WithLp.toLp 2 ![u, v], ⟨hu, hv⟩, rfl⟩
  have hcl : planarCoordHomeomorph '' closure S = Icc a₀ b₀ ×ˢ Icc a₁ b₁ := by
    rw [planarCoordHomeomorph.image_closure, himg, closure_prod_eq,
      closure_Ioo h₀.ne, closure_Ioo h₁.ne]
  ext x
  have hmem : x ∈ closure S ↔ planarCoordHomeomorph x ∈ Icc a₀ b₀ ×ˢ Icc a₁ b₁ := by
    rw [← hcl]; exact planarCoordHomeomorph.injective.mem_set_image.symm
  exact hmem.trans Iff.rfl

/-- Exact closure `[-1, 1]²` of `unitSquareOpen`. -/
theorem closure_unitSquareOpen :
    closure unitSquareOpen =
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 ∈ Icc (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Icc (-1 : ℝ) 1} :=
  closure_planar_rect (by norm_num) (by norm_num)

/-- Exact closure `[0, 1] × [-1, 1]` of `rightHalfRectOpen`. -/
theorem closure_rightHalfRectOpen :
    closure rightHalfRectOpen =
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 ∈ Icc (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Icc (-1 : ℝ) 1} :=
  closure_planar_rect (by norm_num) (by norm_num)

private lemma isBounded_planar_rect_sub {a₀ b₀ a₁ b₁ : ℝ} (ha₀ : -1 ≤ a₀) (hb₀ : b₀ ≤ 1)
    (ha₁ : -1 ≤ a₁) (hb₁ : b₁ ≤ 1) :
    Bornology.IsBounded
      {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 ∈ Ioo a₀ b₀ ∧ x.ofLp 1 ∈ Ioo a₁ b₁} := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2, fun x ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (by norm_num),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hx0 : |x.ofLp 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hx1 : |x.ofLp 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ 2 ^ 2
  nlinarith [sq_abs (x.ofLp 0), sq_abs (x.ofLp 1)]

/-- Boundedness of `unitSquareOpen`. -/
theorem isBounded_unitSquareOpen : Bornology.IsBounded unitSquareOpen :=
  isBounded_planar_rect_sub le_rfl le_rfl le_rfl le_rfl

/-- Boundedness of `rightHalfRectOpen`. -/
theorem isBounded_rightHalfRectOpen : Bornology.IsBounded rightHalfRectOpen :=
  isBounded_planar_rect_sub (by norm_num) le_rfl le_rfl le_rfl

end PlanarDomains

/-! ### Planar PDE Benchmark Singularities and Exact Unit-Norm Coefficients -/

section PlanarBenchmarks

private lemma mem_unitSphere_of_sum_sq_eq_one {k : ℕ} {c : EuclideanSpace ℝ (Fin k)}
    (h : ∑ i : Fin k, c.ofLp i ^ 2 = 1) :
    c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  mem_unitSphere_iff_sum_sq_eq_one.mpr h

private lemma norm_eq_iff_sum_sq {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ = r ↔ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = r ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg x) hr, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-! #### Benchmark 1: Interior Circle -/

/-- Exact reaction-diffusion test solution
`u(x, y) = tanh (ε ^ (-1 / 2) * (x² + y² - 1 / 4)) - 1`. -/
noncomputable def reactionDiffusionCircleSol (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.tanh (ε ^ (-(1 / 2 : ℝ)) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 / 4)) - 1

theorem reactionDiffusionCircleSol_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    reactionDiffusionCircleSol ε x =
      Real.tanh (ε ^ (-(1 / 2 : ℝ)) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 / 4)) - 1 := rfl

/-- Polynomial defining function `F_*(x, y) = x² + y² - 1/4` for the interior circle. -/
noncomputable def circleSingularityFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 / 4

theorem circleSingularityFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    circleSingularityFun x = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 / 4 := rfl

/-- Exact normalized degree-2 coefficient vector `(-1/√33, 0, 4/√33, 0, 0, 4/√33)`. -/
noncomputable def circleUnitCoeffs : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![-1 / Real.sqrt 33, 0, 4 / Real.sqrt 33, 0, 0, 4 / Real.sqrt 33]

/-- For `0 < ε`, `reactionDiffusionCircleSol ε x = -1 ↔ circleSingularityFun x = 0`. -/
theorem reactionDiffusionCircleSol_eq_neg_one_iff {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin 2)) :
    reactionDiffusionCircleSol ε x = -1 ↔ circleSingularityFun x = 0 := by
  rw [reactionDiffusionCircleSol_def, circleSingularityFun_def]
  have hpow_ne : ε ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mul_zero, Real.tanh_zero]; ring⟩
  have htanh : Real.tanh (ε ^ (-(1 / 2 : ℝ)) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 / 4)) = 0 := by
    linarith
  have hmul : ε ^ (-(1 / 2 : ℝ)) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 / 4) = 0 :=
    Real.tanh_injective (htanh.trans Real.tanh_zero.symm)
  exact (mul_eq_zero.mp hmul).resolve_left hpow_ne

/-- Every point on `singularitySet unitSquareOpen circleSingularityFun` lies in `unitSquareOpen`
and has constant Euclidean distance `‖x‖ = 1 / 2` from the origin. -/
theorem norm_eq_half_of_mem_singularitySet_circle {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ singularitySet unitSquareOpen circleSingularityFun) :
    x ∈ unitSquareOpen ∧ ‖x‖ = 1 / 2 := by
  obtain ⟨_, hF⟩ := mem_singularitySet_iff.mp hx
  rw [circleSingularityFun_def] at hF
  have hsum : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1 / 4 := by linarith
  have hsq0 : x.ofLp 0 ^ 2 ≤ 1 / 4 := by linarith [sq_nonneg (x.ofLp 1)]
  have hsq1 : x.ofLp 1 ^ 2 ≤ 1 / 4 := by linarith [sq_nonneg (x.ofLp 0)]
  exact ⟨mem_unitSquareOpen_iff.mpr ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩,
    (norm_eq_iff_sum_sq (by norm_num)).mpr (by linarith)⟩

/-- `circleUnitCoeffs` lies on `Metric.sphere 0 1` in `ℝ⁶`. -/
theorem circleUnitCoeffs_mem_unitSphere :
    circleUnitCoeffs ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 := by
  refine mem_unitSphere_of_sum_sq_eq_one ?_
  rw [Fin.sum_univ_six]
  simp only [circleUnitCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 33)]; linarith

/-- Exact formula
`detectionFun (planarPolyBasis 2) circleUnitCoeffs x = (4 / √33) * circleSingularityFun x`. -/
theorem detectionFun_circleUnitCoeffs_eq (x : EuclideanSpace ℝ (Fin 2)) :
    detectionFun (planarPolyBasis 2) circleUnitCoeffs x =
      (4 / Real.sqrt 33) * circleSingularityFun x := by
  rw [detectionFun_planarPolyBasis_two_eq, circleSingularityFun_def]
  simp only [circleUnitCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `circleUnitCoeffs` induces the exact interior-circle singularity set on `unitSquareOpen`. -/
theorem singularitySet_circleUnitCoeffs :
    singularitySet unitSquareOpen (detectionFun (planarPolyBasis 2) circleUnitCoeffs) =
      singularitySet unitSquareOpen circleSingularityFun := by
  rw [show detectionFun (planarPolyBasis 2) circleUnitCoeffs =
      fun x ↦ (4 / Real.sqrt 33) * circleSingularityFun x from
    funext detectionFun_circleUnitCoeffs_eq]
  exact singularitySet_const_mul unitSquareOpen circleSingularityFun
    (div_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num)))

/-! #### Benchmark 2: `L`-Shaped Boundary Layer -/

/-- Exact reaction-diffusion boundary-layer solution
`u(x, y) = exp(-(x + 1)/√ε) + exp(-(y + 1)/√ε)`. -/
noncomputable def boundaryLayerSol (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-(x.ofLp 0 + 1) / Real.sqrt ε) + Real.exp (-(x.ofLp 1 + 1) / Real.sqrt ε)

theorem boundaryLayerSol_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    boundaryLayerSol ε x =
      Real.exp (-(x.ofLp 0 + 1) / Real.sqrt ε) + Real.exp (-(x.ofLp 1 + 1) / Real.sqrt ε) := rfl

/-- Exact unit-norm degree-2 coefficient vector `(1/2, 1/2, 0, 1/2, 1/2, 0)`. -/
noncomputable def lShapeUnitCoeffs : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2, 0, 1 / 2, 1 / 2, 0]

/-- `lShapeUnitCoeffs` lies on `Metric.sphere 0 1` in `ℝ⁶`. -/
theorem lShapeUnitCoeffs_mem_unitSphere :
    lShapeUnitCoeffs ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 := by
  refine mem_unitSphere_of_sum_sq_eq_one ?_
  rw [Fin.sum_univ_six]
  simp only [lShapeUnitCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- Exact form `detectionFun (planarPolyBasis 2) lShapeUnitCoeffs x = (1/2)(x₀ + 1)(x₁ + 1)`. -/
theorem detectionFun_lShapeUnitCoeffs_eq (x : EuclideanSpace ℝ (Fin 2)) :
    detectionFun (planarPolyBasis 2) lShapeUnitCoeffs x =
      (1 / 2 : ℝ) * (x.ofLp 0 + 1) * (x.ofLp 1 + 1) := by
  rw [detectionFun_planarPolyBasis_two_eq]
  simp only [lShapeUnitCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `detectionFun (planarPolyBasis 2) lShapeUnitCoeffs` has no zeros in `unitSquareOpen`. -/
theorem detectionFun_lShapeUnitCoeffs_ne_zero_of_mem_unitSquareOpen
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquareOpen) :
    detectionFun (planarPolyBasis 2) lShapeUnitCoeffs x ≠ 0 := by
  rcases mem_unitSquareOpen_iff.mp hx with ⟨hx0, hx1⟩
  rw [detectionFun_lShapeUnitCoeffs_eq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith [hx0.1])) (by linarith [hx1.1])

/-- Exact `L`-shaped boundary singularity set in `closure unitSquareOpen`. -/
theorem singularitySet_lShapeUnitCoeffs :
    singularitySet unitSquareOpen (detectionFun (planarPolyBasis 2) lShapeUnitCoeffs) =
      {x : EuclideanSpace ℝ (Fin 2) |
        x.ofLp 0 ∈ Icc (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Icc (-1 : ℝ) 1 ∧
          (x.ofLp 0 = -1 ∨ x.ofLp 1 = -1)} := by
  ext x
  rw [mem_singularitySet_iff, closure_unitSquareOpen, detectionFun_lShapeUnitCoeffs_eq]
  simp only [Set.mem_ofPred_eq, mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  exact ⟨fun ⟨⟨h0, h1⟩, hz⟩ ↦
      ⟨h0, h1, hz.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))⟩,
    fun ⟨h0, h1, hz⟩ ↦
      ⟨⟨h0, h1⟩, hz.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))⟩⟩

/-! #### Benchmark 3: `X`-Shaped Jump Singularity -/

/-- Piecewise constant jump function `u(x, y) = 1` if `|x| ≤ |y|` else `0`. -/
noncomputable def xShapeStepFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if |x.ofLp 0| ≤ |x.ofLp 1| then 1 else 0

theorem xShapeStepFun_def (x : EuclideanSpace ℝ (Fin 2)) :
    xShapeStepFun x = if |x.ofLp 0| ≤ |x.ofLp 1| then 1 else 0 := rfl

/-- Exact unit-norm degree-2 coefficient vector `(0, 0, -1/√2, 0, 0, 1/√2)`. -/
noncomputable def xShapeUnitCoeffs : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![0, 0, -1 / Real.sqrt 2, 0, 0, 1 / Real.sqrt 2]

/-- `xShapeUnitCoeffs` lies on `Metric.sphere 0 1` in `ℝ⁶`. -/
theorem xShapeUnitCoeffs_mem_unitSphere :
    xShapeUnitCoeffs ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 := by
  refine mem_unitSphere_of_sum_sq_eq_one ?_
  rw [Fin.sum_univ_six]
  simp only [xShapeUnitCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith

/-- Exact form `detectionFun (planarPolyBasis 2) xShapeUnitCoeffs x = (1/√2)(x₀² - x₁²)`. -/
theorem detectionFun_xShapeUnitCoeffs_eq (x : EuclideanSpace ℝ (Fin 2)) :
    detectionFun (planarPolyBasis 2) xShapeUnitCoeffs x =
      (1 / Real.sqrt 2) * (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) := by
  rw [detectionFun_planarPolyBasis_two_eq]
  simp only [xShapeUnitCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- `x` belongs to the `X`-shaped singularity set on `unitSquareOpen` iff
`x ∈ closure unitSquareOpen ∧ |x₀| = |x₁|`. -/
theorem mem_singularitySet_xShapeUnitCoeffs_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ singularitySet unitSquareOpen (detectionFun (planarPolyBasis 2) xShapeUnitCoeffs) ↔
      x ∈ closure unitSquareOpen ∧ |x.ofLp 0| = |x.ofLp 1| := by
  rw [mem_singularitySet_iff, detectionFun_xShapeUnitCoeffs_eq]
  have hne : (1 / Real.sqrt 2 : ℝ) ≠ 0 :=
    div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [mul_eq_zero, or_iff_right hne, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]

/-! #### Benchmark 4: Concentric Semicircles -/

/-- Exact advection-diffusion test solution
`u(x, y) = (1/2) tanh(ε⁻¹ (x² + y² - (1/2)²)) - (1/2) tanh(ε⁻¹ (x² + y² - (3/4)²))`. -/
noncomputable def concentricSemicircleSol (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * Real.tanh (ε⁻¹ * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - (1 / 2 : ℝ) ^ 2)) -
    (1 / 2 : ℝ) * Real.tanh (ε⁻¹ * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - (3 / 4 : ℝ) ^ 2))

theorem concentricSemicircleSol_def (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    concentricSemicircleSol ε x =
      (1 / 2 : ℝ) * Real.tanh (ε⁻¹ * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - (1 / 2 : ℝ) ^ 2)) -
        (1 / 2 : ℝ) * Real.tanh (ε⁻¹ * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - (3 / 4 : ℝ) ^ 2)) := rfl

/-- Exact unit-norm degree-4 coefficient vector in `ℝ¹⁵` for `(x² + y² - 1/4)(x² + y² - 9/16)`. -/
noncomputable def semicircleUnitCoeffs : EuclideanSpace ℝ (Fin 15) :=
  WithLp.toLp 2 fun k : Fin 15 ↦
    match k.val with
    | 0 => 9 / Real.sqrt 30065
    | 2 => -52 / Real.sqrt 30065
    | 4 => 64 / Real.sqrt 30065
    | 9 => -52 / Real.sqrt 30065
    | 11 => 128 / Real.sqrt 30065
    | 14 => 64 / Real.sqrt 30065
    | _ => 0

/-- `semicircleUnitCoeffs` lies on `Metric.sphere 0 1` in `ℝ¹⁵`. -/
theorem semicircleUnitCoeffs_mem_unitSphere :
    semicircleUnitCoeffs ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 15)) 1 := by
  refine mem_unitSphere_of_sum_sq_eq_one ?_
  have hsum : (∑ k : Fin 15, (semicircleUnitCoeffs.ofLp k) ^ 2) =
      (9 / Real.sqrt 30065) ^ 2 + ((-52 / Real.sqrt 30065) ^ 2 + ((64 / Real.sqrt 30065) ^ 2 +
        ((-52 / Real.sqrt 30065) ^ 2 + ((128 / Real.sqrt 30065) ^ 2 +
          (64 / Real.sqrt 30065) ^ 2)))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, semicircleUnitCoeffs]; norm_num
  change (∑ k : Fin 15, (semicircleUnitCoeffs.ofLp k) ^ 2) = 1
  rw [hsum]
  have hsq : Real.sqrt 30065 ^ 2 = 30065 := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 30065)]; linarith

/-- Exact degree-4 factorization
`detectionFun (planarPolyBasis 4) semicircleUnitCoeffs x = (64/√30065) (x₀²+x₁²-1/4)(x₀²+x₁²-9/16)`.
-/
theorem detectionFun_semicircleUnitCoeffs_eq (x : EuclideanSpace ℝ (Fin 2)) :
    detectionFun (planarPolyBasis 4) semicircleUnitCoeffs x =
      (64 / Real.sqrt 30065) *
        ((x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - (1 / 2 : ℝ) ^ 2) *
          (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - (3 / 4 : ℝ) ^ 2)) := by
  rw [detectionFun_planarPolyBasis_eq_sum 4 semicircleUnitCoeffs x]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [polyTermIndex, Fin.ofNat, semicircleUnitCoeffs]; ring

/-- Exact concentric-semicircle singularity set in `closure rightHalfRectOpen`. -/
theorem singularitySet_semicircleUnitCoeffs :
    singularitySet rightHalfRectOpen (detectionFun (planarPolyBasis 4) semicircleUnitCoeffs) =
      {x : EuclideanSpace ℝ (Fin 2) |
        x.ofLp 0 ∈ Icc (0 : ℝ) 1 ∧ x.ofLp 1 ∈ Icc (-1 : ℝ) 1 ∧
          (‖x‖ = 1 / 2 ∨ ‖x‖ = 3 / 4)} := by
  ext x
  rw [mem_singularitySet_iff, closure_rightHalfRectOpen, detectionFun_semicircleUnitCoeffs_eq]
  have hne : (64 / Real.sqrt 30065 : ℝ) ≠ 0 :=
    div_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))
  simp only [Set.mem_ofPred_eq, mul_eq_zero, hne, false_or, sub_eq_zero, and_assoc]
  rw [norm_eq_iff_sum_sq (by norm_num), norm_eq_iff_sum_sq (by norm_num)]

private lemma abs_div_sqrt_sub_lt_of_sq {a b S ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hS : 0 < S) (hlo : (b - ε) ^ 2 * S < a ^ 2) (hhi : a ^ 2 < (b + ε) ^ 2 * S) :
    |a / Real.sqrt S - b| < ε := by
  have hs_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hs_sq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
  have h1 : (b - ε) * Real.sqrt S < a := by
    nlinarith [ha,
      show ((b - ε) * Real.sqrt S) ^ 2 = (b - ε) ^ 2 * S by rw [mul_pow, hs_sq]]
  have h2 : a < (b + ε) * Real.sqrt S := by
    nlinarith [mul_nonneg (add_nonneg hb hε) hs_pos.le,
      show ((b + ε) * Real.sqrt S) ^ 2 = (b + ε) ^ 2 * S by rw [mul_pow, hs_sq]]
  rw [abs_lt]
  exact ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ hs_pos]; linarith,
    by rw [sub_lt_iff_lt_add, div_lt_iff₀ hs_pos]; linarith⟩

/-- Five-decimal-place bounds for `semicircleUnitCoeffs`. -/
theorem semicircleUnitCoeffs_five_digit_bounds :
    |9 / Real.sqrt 30065 - 0.05191| < (1e-5 : ℝ) ∧
    |-52 / Real.sqrt 30065 - (-0.29990)| < (1e-5 : ℝ) ∧
    |64 / Real.sqrt 30065 - 0.36910| < (1e-5 : ℝ) ∧
    |128 / Real.sqrt 30065 - 0.73821| < (1e-5 : ℝ) := by
  have h2 : |52 / Real.sqrt 30065 - 0.29990| < (1e-5 : ℝ) :=
    abs_div_sqrt_sub_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact ⟨abs_div_sqrt_sub_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    by
      rw [show -52 / Real.sqrt 30065 - (-0.29990) = -(52 / Real.sqrt 30065 - 0.29990) by ring,
        abs_neg]
      exact h2,
    abs_div_sqrt_sub_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    abs_div_sqrt_sub_lt_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

/-- Orthogonality of the rotating advection field `β(x, y) = (-y, x)` to `∇(x² + y²) = (2x, 2y)`. -/
theorem rotationalAdvection_dot_grad_radiusSq (x : EuclideanSpace ℝ (Fin 2)) :
    (-x.ofLp 1) * (2 * x.ofLp 0) + x.ofLp 0 * (2 * x.ofLp 1) = 0 := by
  ring

end PlanarBenchmarks

end Papers.arxiv_2506_23344
