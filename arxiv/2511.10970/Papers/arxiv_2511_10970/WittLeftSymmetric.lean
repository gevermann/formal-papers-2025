module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyan Ren, Liming Tang, "Second
   cohomology groups and left-symmetric algebraic structures of the generalized loop
   Heisenberg-Virasoro algebra", arXiv:2511.10970, https://arxiv.org/abs/2511.10970v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_10970/README.md.
-/

public import Papers.arxiv_2511_10970.WittLeftSymmetricBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Classification of Compatible Witt Left-Symmetric Algebra Structures

This module completes the full `↔` classification of compatible naturally graded left-symmetric
algebra structures on the Witt subalgebra `wittSubalgebra Γ h1` (`Lemma 12` repaired via
Kong–Chen–Bai (2011), Theorem 2.3 and Corollary 2.5), together with the graded Witt Lie
involution `wittInvolution` identifying `±ε` parameters, building on
`Papers/arxiv_2511_10970/WittLeftSymmetricBase.lean`, under standard Lean axioms.

## Main declarations

- `isWittCompatibleCoeff_iff`: complete classification of Witt-compatible scalar tables `f` as
  either `wittRegCoeff α₀ ε` (`∀ k : ℤ, 1 + ε k ≠ 0`) or `wittSingCoeff k₀ β₀`.
- `isCompatibleLeftSymmetric_wittGradedMul_iff_classification`: operator-level classification of
  compatible naturally graded left-symmetric multiplications on `wittSubalgebra Γ h1`.
- `wittInvolution`, `lieConjMul`, `lieConjMul_wittInvolution_wittRegCoeff`,
  `lieConjMul_wittInvolution_wittSingCoeff`, `isAdmissibleEps_or_neg`,
  `not_and_isAdmissibleEps_neg`: graded Lie involution identifying `(α₀, ε)` with `(-α₀, -ε)`.

## Source correspondence

- `renqingyan1105.tex` (`arXiv:2511.10970v1`), Section 3:
  - Lines 444–450 (Lemma 12, citing Kong–Chen–Bai (2011), *Internat. J. Math.* 22(2), 201–222):
    `isWittCompatibleCoeff_iff`, `isCompatibleLeftSymmetric_wittGradedMul_iff_classification`,
    `wittInvolution`, `lieConjMul_wittInvolution_wittRegCoeff`,
    `lieConjMul_wittInvolution_wittSingCoeff`, `isAdmissibleEps_or_neg`.

## Formalization Notes

- **`arXiv:2511.10970v1`, Section 3, Lemma 12 (lines 444–450)**:
  1. The printed formula `L_{m,0} L_{n,0} = ((α + n + α ε m) / (1 + ε(m + n))) L_{m+n,0}` is
     never commutator-compatible (`printedWittCoeff_never_compatible` in
     `WittLeftSymmetricBase.lean`).
  2. The complete Kong–Chen–Bai classification consists of the regular family `wittRegCoeff α₀ ε`
     for `∀ k : ℤ, 1 + ε k ≠ 0` (including `ε = 0`, where `f(m, n) = α₀ - n`; for `ε ≠ 0`,
     `IsAdmissibleEps` holds after identifying `(α₀, ε)` with `(-α₀, -ε)` via `wittInvolution`)
     together with the singular family `wittSingCoeff k₀ β₀` (`isWittCompatibleCoeff_iff`,
     `isCompatibleLeftSymmetric_wittGradedMul_iff_classification`).
-/

@[expose] public section

namespace Papers.arxiv_2511_10970

/-! ### 5. Complete `↔` Classification of Compatible Witt Coefficients (Step D) -/

noncomputable section WittClassificationProof

/-! #### Step D: Algebraic Classification of `(f 0 0, wittPhi f)` -/

private theorem eq_wittRegCoeff_of_phi {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) {ε : ℂ}
    (hε : ∀ k : ℤ, 1 + ε * (k : ℂ) ≠ 0) (hp0 : wittPhi f 0 = ε * (1 + f 0 0 * ε))
    (hps : ∀ s : ℤ, (1 + ε * (s : ℂ)) * wittPhi f s = wittPhi f 0) :
    f = wittRegCoeff (f 0 0) ε := by
  refine eq_of_isWittCompatibleCoeff_of_eq_one_neg_one hf
    (isWittCompatibleCoeff_wittRegCoeff (f 0 0) ε hε) ?_ ?_
  · ext k
    have hd : 1 + ε * (((1 : ℤ) : ℂ) + (k : ℂ)) ≠ 0 := by simpa [Int.cast_add] using hε (1 + k)
    rw [(wittPhi_spec hf).1 k, wittRegCoeff_eq_add_div hd]
    have hk := hps (k + 1); push_cast at hd hk ⊢; field_simp [hd]
    linear_combination (k : ℂ) * (hk.trans hp0)
  · ext k
    have hd : 1 + ε * (((-1 : ℤ) : ℂ) + (k : ℂ)) ≠ 0 := by simpa [Int.cast_add] using hε (-1 + k)
    rw [(wittPhi_spec hf).2 k, wittRegCoeff_eq_add_div hd]
    have hk := hps (k - 1); push_cast at hd hk ⊢; field_simp [hd]
    linear_combination -(k : ℂ) * (hk.trans hp0)

private theorem eq_wittSingCoeff_of_phi {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) (k₀ : ℤ)
    (ha0 : f 0 0 = (k₀ : ℂ)) (hps : ∀ s : ℤ, s ≠ k₀ → wittPhi f s = 0) :
    f = wittSingCoeff k₀ (wittPhi f k₀) := by
  refine eq_of_isWittCompatibleCoeff_of_eq_one_neg_one hf
    (isWittCompatibleCoeff_wittSingCoeff k₀ (wittPhi f k₀)) ?_ ?_
  · ext k; rw [(wittPhi_spec hf).1 k, wittSingCoeff_eq_add_ite_mul, ha0]
    split_ifs with h
    · rw [show k + 1 = k₀ by omega]; ring
    · rw [hps (k + 1) (by omega)]; ring
  · ext k; rw [(wittPhi_spec hf).2 k, wittSingCoeff_eq_add_ite_mul, ha0]
    split_ifs with h
    · rw [show k - 1 = k₀ by omega]; push_cast; ring
    · rw [hps (k - 1) (by omega)]; ring

private theorem wittPhi_step2 {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) (k : ℤ) :
    -f 0 0 * (k : ℂ) ^ 2 * wittPhi f k + f 0 0 * (k : ℂ) ^ 2 * wittPhi f (k + 2) +
        2 * f 0 0 * (k : ℂ) * wittPhi f 0 - f 0 0 * (k : ℂ) * wittPhi f k -
        f 0 0 * (k : ℂ) * wittPhi f (k + 2) - 2 * f 0 0 * wittPhi f 2 +
        2 * f 0 0 * wittPhi f (k + 2) + (k : ℂ) ^ 3 * wittPhi f k -
        2 * (k : ℂ) ^ 3 * wittPhi f k * wittPhi f (k + 2) - (k : ℂ) ^ 3 * wittPhi f (k + 2) +
        (k : ℂ) ^ 2 * wittPhi f 2 * wittPhi f k - (k : ℂ) ^ 2 * wittPhi f 2 * wittPhi f (k + 2) +
        (k : ℂ) ^ 2 * wittPhi f k - 2 * (k : ℂ) ^ 2 * wittPhi f k * wittPhi f (k + 2) -
        (k : ℂ) ^ 2 * wittPhi f (k + 2) - (k : ℂ) * wittPhi f 2 * wittPhi f k -
        5 * (k : ℂ) * wittPhi f 2 * wittPhi f (k + 2) +
        2 * (k : ℂ) * wittPhi f k * wittPhi f (k + 2) + 4 * wittPhi f 2 -
        2 * wittPhi f 2 * wittPhi f k + 2 * wittPhi f k * wittPhi f (k + 2) -
        4 * wittPhi f (k + 2) = 0 := by
  have eq1 := hf.assoc k 1 1; have eq2 := hf.assoc (k + 1) 2 (-1); have c2k := hf.comm k 2
  rw [show (1 : ℤ) + 1 = 2 from rfl, (wittPhi_spec hf).1 1, wittCoeff_col_one hf k,
    (wittPhi_spec hf).1 (k + 1), wittCoeff_col_one hf (k + 1),
    show (1 : ℤ) + 1 = 2 from rfl, show k + 1 + 1 = k + 2 by omega] at eq1
  rw [show (2 : ℤ) + -1 = 1 from rfl, show k + 1 + -1 = k by omega,
    show k + 1 + 2 = k + 3 by omega, wittCoeff_col_neg_one hf 2, wittCoeff_col_one hf (k + 1),
    wittCoeff_col_neg_one hf (k + 1), wittCoeff_col_neg_one hf (k + 3),
    show (2 : ℤ) - 1 = 1 from rfl, show k + 1 + 1 = k + 2 by omega,
    show k + 1 - 1 = k by omega, show k + 3 - 1 = k + 2 by omega] at eq2
  have adj2 := wittPhi_adj hf 2; have adj_k1 := wittPhi_adj hf (k + 1)
  have adj_k2 := wittPhi_adj hf (k + 2)
  rw [show (2 : ℤ) - 1 = 1 from rfl] at adj2
  rw [show k + 1 - 1 = k by omega] at adj_k1; rw [show k + 2 - 1 = k + 1 by omega] at adj_k2
  push_cast at eq1 eq2 c2k adj2 adj_k1 adj_k2
  linear_combination
    -(f 0 0 + 1 - ((k : ℂ) + 1) * wittPhi f k) * eq1 - (f 0 0 - 1 + wittPhi f 2) * eq2 +
      (f 0 0 + 1 - ((k : ℂ) + 1) * wittPhi f k) * (f 0 0 - 1 + wittPhi f 2) * c2k +
      (((k : ℂ) + 1) * wittPhi f (k + 2) + f 0 0 - ((k : ℂ) + 1)) * adj_k1 - (k : ℂ) * adj_k2 -
      (((k : ℂ) + 1) * wittPhi f (k + 2) + f 0 0 - 1) * adj2

private theorem wittPhi_cross {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) :
    -4 * (f 0 0 - 1 + wittPhi f 2) * (f 0 0 + 1 + wittPhi f (-2)) +
      ((f 0 0 - 1 + wittPhi f 2) * ((f 0 0 + 1 - 2 * wittPhi f 1) * (f 0 0 - 1 - wittPhi f 0) +
          3 * (f 0 0 + 1 - wittPhi f 0)) -
        (f 0 0 + 1 + wittPhi f (-2)) *
          ((f 0 0 - 1 - 2 * wittPhi f (-1)) * (f 0 0 + 1 - wittPhi f 0) -
            3 * (f 0 0 - 1 - wittPhi f 0))) = 0 := by
  have eq1 := hf.assoc 2 (-1) (-1); have eq2 := hf.assoc (-2) 1 1; have c2m2 := hf.comm 2 (-2)
  rw [show (-1 : ℤ) + -1 = -2 from rfl, show (2 : ℤ) + -1 = 1 from rfl,
    (wittPhi_spec hf).2 (-1), wittCoeff_col_neg_one hf 2, (wittPhi_spec hf).2 1,
    (wittPhi_spec hf).1 (-1), show (-1 : ℤ) - 1 = -2 from rfl, show (2 : ℤ) - 1 = 1 from rfl,
    show (1 : ℤ) - 1 = 0 from rfl, show (-1 : ℤ) + 1 = 0 from rfl] at eq1
  rw [show (1 : ℤ) + 1 = 2 from rfl, show (-2 : ℤ) + 1 = -1 from rfl,
    (wittPhi_spec hf).1 1, wittCoeff_col_one hf (-2), (wittPhi_spec hf).1 (-1),
    (wittPhi_spec hf).2 1, show (1 : ℤ) + 1 = 2 from rfl, show (-2 : ℤ) + 1 = -1 from rfl,
    show (-1 : ℤ) + 1 = 0 from rfl, show (1 : ℤ) - 1 = 0 from rfl] at eq2
  push_cast at eq1 eq2 c2m2
  linear_combination -(f 0 0 - 1 + wittPhi f 2) * eq1 + (f 0 0 + 1 + wittPhi f (-2)) * eq2 +
    (f 0 0 - 1 + wittPhi f 2) * (f 0 0 + 1 + wittPhi f (-2)) * c2m2

private theorem wittPhi_P1_factor {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) :
    192 * f 0 0 * ((f 0 0 - 1) * (f 0 0 - 2) - f 0 0 * wittPhi f 0) *
      ((wittPhi f 1) ^ 2 * wittPhi f 0 -
        (wittPhi f 0 - wittPhi f 1) * (wittPhi f 1 + f 0 0 * (wittPhi f 0 - wittPhi f 1))) = 0 := by
  let a₀ := f 0 0; let p0 := wittPhi f 0; let p1 := wittPhi f 1
  let p2 := wittPhi f 2; let p3 := wittPhi f 3; let p4 := wittPhi f 4
  have eqA := hf.assoc 2 1 1; have eqC := hf.assoc 3 2 (-1)
  rw [show (1 : ℤ) + 1 = 2 from rfl, show (2 : ℤ) + 1 = 3 from rfl,
    (wittPhi_spec hf).1 1, wittCoeff_col_one hf 2, (wittPhi_spec hf).1 3, wittCoeff_col_one hf 3,
    show (1 : ℤ) + 1 = 2 from rfl, show (2 : ℤ) + 1 = 3 from rfl,
    show (3 : ℤ) + 1 = 4 from rfl] at eqA
  rw [show (2 : ℤ) + -1 = 1 from rfl, show (3 : ℤ) + -1 = 2 from rfl,
    show (3 : ℤ) + 2 = 5 from rfl, wittCoeff_col_neg_one hf 2, wittCoeff_col_one hf 3,
    wittCoeff_col_neg_one hf 3, wittCoeff_col_neg_one hf 5, show (2 : ℤ) - 1 = 1 from rfl,
    show (3 : ℤ) + 1 = 4 from rfl, show (3 : ℤ) - 1 = 2 from rfl,
    show (5 : ℤ) - 1 = 4 from rfl] at eqC
  have h4 := wittPhi_adj hf 4; have h3 := wittPhi_adj hf 3; have h2 := wittPhi_adj hf 2
  rw [show (4 : ℤ) - 1 = 3 from rfl] at h4; rw [show (3 : ℤ) - 1 = 2 from rfl] at h3
  rw [show (2 : ℤ) - 1 = 1 from rfl] at h2
  push_cast at eqA eqC h4 h3 h2
  simp only [show f 0 0 = a₀ from rfl, show wittPhi f 0 = p0 from rfl,
    show wittPhi f 1 = p1 from rfl, show wittPhi f 2 = p2 from rfl,
    show wittPhi f 3 = p3 from rfl, show wittPhi f 4 = p4 from rfl] at eqA eqC h4 h3 h2
  have hAC : (a₀ - 1 + p2) * ((a₀ + 1 - 2 * p1) * (a₀ - 1 + 3 * p4) - (a₀ + 1 - 5 * p4)) -
      (a₀ + 1 - 3 * p2) * ((a₀ - 1 + 2 * p3) * (a₀ - 3 + 3 * p4) + (a₀ - 1 + 3 * p4)) = 0 := by
    linear_combination (a₀ - 1 + p2) * eqC + (a₀ + 1 - 3 * p2) * eqA
  let u1 := 12 * a₀ + 8 - 6 * p1; let u0 := (a₀ - 1) * (3 * a₀ + 8 - 6 * p1) - 3 * a₀ * (a₀ + 1)
  let v1 := (a₀ + 1 - 2 * p1) * (a₀ - 1) - (a₀ + 1) + 3 * (a₀ - 1) * (a₀ - 2)
  let v0 := (a₀ - 1) * ((a₀ + 1 - 2 * p1) * (a₀ - 1) - (a₀ + 1)) -
    (a₀ - 1) * (a₀ - 2) * (a₀ + 1)
  let A1 := u1 * p2 + u0 - 6 * (a₀ + 1 - 3 * p2) * p3
  let B1 := v1 * p2 + v0 - 2 * (a₀ - 3) * (a₀ + 1 - 3 * p2) * p3
  have s1 : A1 * (a₀ * p0 - 4 * (a₀ - 3) * p3) + B1 * (12 * p3 - 3 * (a₀ - 4)) = 0 := by
    linear_combination -A1 * h4 + (12 * p3 - 3 * (a₀ - 4)) * hAC
  let w1 := -4 * (a₀ - 3) * u1 + 18 * a₀ * p0 + 12 * v1 - 18 * (a₀ - 3) * (a₀ - 4)
  let w0 := -4 * (a₀ - 3) * u0 - 6 * (a₀ + 1) * a₀ * p0 + 12 * v0 +
    6 * (a₀ - 3) * (a₀ - 4) * (a₀ + 1)
  let z1 := a₀ * p0 * u1 - 3 * (a₀ - 4) * v1; let z0 := a₀ * p0 * u0 - 3 * (a₀ - 4) * v0
  have s2 : (w1 * p2 + w0) * (a₀ * p0 - 3 * (a₀ - 2) * p2) +
      (z1 * p2 + z0) * (6 * p2 - 2 * (a₀ - 3)) = 0 := by
    linear_combination -(w1 * p2 + w0) * h3 + (6 * p2 - 2 * (a₀ - 3)) * s1
  let A3 := -3 * (a₀ - 2) * w1 + 6 * z1
  let B3 := a₀ * p0 * w1 - 3 * (a₀ - 2) * w0 + 6 * z0 - 2 * (a₀ - 3) * z1
  let D2 := 2 * p1 - (a₀ - 2); let N2 := a₀ * p0 - 2 * (a₀ - 1) * p1
  change 192 * a₀ * ((a₀ - 1) * (a₀ - 2) - a₀ * p0) *
    (p1 ^ 2 * p0 - (p0 - p1) * (p1 + a₀ * (p0 - p1))) = 0
  linear_combination -A3 * (D2 * p2 + N2) * h2 - B3 * D2 * h2 + D2 ^ 2 * s2

private theorem wittPhi_P1_of_f11_ne_zero {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f)
    (hf11 : f 1 1 ≠ 0) (ha₀ : f 0 0 ≠ 0) :
    (wittPhi f 1) ^ 2 * wittPhi f 0 -
      (wittPhi f 0 - wittPhi f 1) *
        (wittPhi f 1 + f 0 0 * (wittPhi f 0 - wittPhi f 1)) = 0 := by
  let a₀ := f 0 0; let p0 := wittPhi f 0; let p1 := wittPhi f 1; let p2 := wittPhi f 2
  rcases mul_eq_zero.mp (wittPhi_P1_factor hf) with hleft | hp1
  · have hmid := (mul_eq_zero.mp hleft).resolve_left (mul_ne_zero (by norm_num) ha₀)
    have hadj2 := wittPhi_adj hf 2; rw [show (2 : ℤ) - 1 = 1 from rfl] at hadj2; push_cast at hadj2
    have hf11_eq : a₀ - 1 + p2 ≠ 0 := fun hz ↦ hf11 (by
      rw [(wittPhi_spec hf).1 1, show (1 : ℤ) + 1 = 2 from rfl]; push_cast
      simp only [a₀, p2] at hz; linear_combination hz)
    have hlin : (2 * p1 - (a₀ - 2)) * (a₀ - 1 + p2) = 0 := by
      simp only [show f 0 0 = a₀ from rfl, show wittPhi f 0 = p0 from rfl,
        show wittPhi f 1 = p1 from rfl, show wittPhi f 2 = p2 from rfl] at hadj2 hmid
      linear_combination hadj2 - hmid
    have h2p1 : 2 * p1 = a₀ - 2 := sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right hf11_eq)
    have hap0 : a₀ * p0 = (a₀ - 1) * (a₀ - 2) := by
      simp only [show f 0 0 = a₀ from rfl, show wittPhi f 0 = p0 from rfl] at hmid
      linear_combination -hmid
    have h4a : 4 * a₀ ^ 2 * (p1 ^ 2 * p0 - (p0 - p1) * (p1 + a₀ * (p0 - p1))) = 0 := by
      calc 4 * a₀ ^ 2 * (p1 ^ 2 * p0 - (p0 - p1) * (p1 + a₀ * (p0 - p1)))
          = (2 * p1) ^ 2 * a₀ * (a₀ * p0) -
              (2 * (a₀ * p0) - a₀ * (2 * p1)) *
                (a₀ * (2 * p1) + a₀ * (2 * (a₀ * p0) - a₀ * (2 * p1))) := by ring
        _ = 0 := by rw [h2p1, hap0]; ring
    exact (mul_eq_zero.mp h4a).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha₀))
  · exact hp1

private theorem wittPhi_eq221 {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) :
    (6 * wittPhi f 2 - 2 * (f 0 0 - 3)) * (f 0 0 - 1 + wittPhi f 2) *
        (f 0 0 - 1 - 2 * wittPhi f (-1)) * (f 0 0 + 1 - 2 * wittPhi f 1) -
      ((f 0 0 - 1) * (6 * wittPhi f 2 - 2 * (f 0 0 - 3)) +
          2 * (f 0 0 * wittPhi f 0 - 3 * (f 0 0 - 2) * wittPhi f 2)) *
        ((f 0 0 - 1 + wittPhi f 2) * (f 0 0 + 2 - 2 * wittPhi f (-1)) *
            (f 0 0 + 1 - 2 * wittPhi f 1) -
          f 0 0 * ((f 0 0 - 1 - 2 * wittPhi f (-1)) * (f 0 0 + 1 - wittPhi f 0) -
            3 * (f 0 0 - 1 - wittPhi f 0) + 4 * (f 0 0 - 1 + wittPhi f 2)) -
          5 * (f 0 0 - 1 + wittPhi f 2)) -
      4 * (6 * wittPhi f 2 - 2 * (f 0 0 - 3)) * (f 0 0 - 1 + wittPhi f 2) * (f 0 0 - 1) = 0 := by
  let a₀ := f 0 0; let p0 := wittPhi f 0; let p1 := wittPhi f 1
  let p2 := wittPhi f 2; let p3 := wittPhi f 3; let pm1 := wittPhi f (-1)
  let D3 := 6 * p2 - 2 * (a₀ - 3); let f11 := a₀ - 1 + p2
  let M := f11 * (a₀ + 2 - 2 * pm1) * (a₀ + 1 - 2 * p1) -
    a₀ * ((a₀ - 1 - 2 * pm1) * (a₀ + 1 - p0) - 3 * (a₀ - 1 - p0) + 4 * f11) - 5 * f11
  have e1 := hf.assoc (-2) 1 1; have e2 := hf.assoc 2 1 (-2); have e3 := hf.assoc 2 (-2) 1
  have c2m2 := hf.comm 2 (-2); have c3m2 := hf.comm 3 (-2); have h3 := wittPhi_adj hf 3
  rw [show (1 : ℤ) + 1 = 2 from rfl, show (-2 : ℤ) + 1 = -1 from rfl,
    (wittPhi_spec hf).1 1, wittCoeff_col_one hf (-2), (wittPhi_spec hf).1 (-1),
    (wittPhi_spec hf).2 1, show (1 : ℤ) + 1 = 2 from rfl, show (-2 : ℤ) + 1 = -1 from rfl,
    show (-1 : ℤ) + 1 = 0 from rfl, show (1 : ℤ) - 1 = 0 from rfl] at e1
  rw [show (1 : ℤ) + -2 = -1 from rfl, show (2 : ℤ) + -2 = 0 from rfl,
    show (2 : ℤ) + 1 = 3 from rfl, (wittPhi_spec hf).1 (-2), wittCoeff_col_neg_one hf 2,
    wittCoeff_zero_right hf 1, show (-2 : ℤ) + 1 = -1 from rfl,
    show (2 : ℤ) - 1 = 1 from rfl] at e2
  rw [show (-2 : ℤ) + 1 = -1 from rfl, show (2 : ℤ) + 1 = 3 from rfl,
    show (2 : ℤ) + -2 = 0 from rfl, wittCoeff_col_one hf (-2), wittCoeff_col_neg_one hf 2,
    wittCoeff_col_one hf 2, wittCoeff_zero_left hf 1, show (-2 : ℤ) + 1 = -1 from rfl,
    show (2 : ℤ) - 1 = 1 from rfl, show (2 : ℤ) + 1 = 3 from rfl] at e3
  rw [show (3 : ℤ) - 1 = 2 from rfl] at h3
  push_cast at e1 e2 e3 c2m2 c3m2 h3
  simp only [show f 0 0 = a₀ from rfl, show wittPhi f 0 = p0 from rfl,
    show wittPhi f 1 = p1 from rfl, show wittPhi f 2 = p2 from rfl,
    show wittPhi f 3 = p3 from rfl, show wittPhi f (-1) = pm1 from rfl] at e1 e2 e3 h3 ⊢
  linear_combination D3 * f11 * e3 - D3 * (a₀ - 1 + 2 * p3) *
    (f11 * e2 + a₀ * e1 + a₀ * f11 * c2m2 + f11 * c3m2) + 2 * M * h3

private theorem wittPhi_elim_neg {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) (s : ℤ) :
    (f 0 0 - 1 + ((s : ℂ) - 1) * wittPhi f s) *
        ((f 0 0 + 1 - (s : ℂ) * wittPhi f (s - 1)) *
            (f 0 0 - ((s : ℂ) - 1) - ((s : ℂ) - 1) * wittPhi f (s - 2)) +
          ((s : ℂ) + 1) * (f 0 0 + 1 - ((s : ℂ) - 1) * wittPhi f (s - 2)) -
          ((s : ℂ) + 2) * (f 0 0 + 1 + wittPhi f (-2))) -
      (f 0 0 + 1 + wittPhi f (-2)) *
        ((f 0 0 - 1 - 2 * wittPhi f (-1)) * (f 0 0 + 1 - ((s : ℂ) - 1) * wittPhi f (s - 2)) -
          ((s : ℂ) + 1) * (f 0 0 - 1 + ((s : ℂ) - 3) * wittPhi f (s - 2))) = 0 := by
  have eqA := hf.assoc s (-1) (-1); have eqB := hf.assoc (s - 1) (-2) 1; have cs := hf.comm s (-2)
  rw [show (-1 : ℤ) + -1 = -2 from rfl, show s + -1 = s - 1 by omega,
    (wittPhi_spec hf).2 (-1), wittCoeff_col_neg_one hf s, (wittPhi_spec hf).2 (s - 1),
    wittCoeff_col_neg_one hf (s - 1), show (-1 : ℤ) - 1 = -2 from rfl,
    show s - 1 - 1 = s - 2 by omega] at eqA
  rw [show (-2 : ℤ) + 1 = -1 from rfl, show s - 1 + 1 = s by omega,
    show s - 1 + -2 = s - 3 by omega, wittCoeff_col_one hf (-2), wittCoeff_col_neg_one hf (s - 1),
    wittCoeff_col_one hf (s - 1), wittCoeff_col_one hf (s - 3), show (-2 : ℤ) + 1 = -1 from rfl,
    show s - 1 - 1 = s - 2 by omega, show s - 1 + 1 = s by omega,
    show s - 3 + 1 = s - 2 by omega] at eqB
  push_cast at eqA eqB cs; simp only [sub_sub] at eqA eqB
  linear_combination -(f 0 0 - 1 + ((s : ℂ) - 1) * wittPhi f s) * eqA -
    (f 0 0 + 1 + wittPhi f (-2)) * eqB +
    (f 0 0 - 1 + ((s : ℂ) - 1) * wittPhi f s) * (f 0 0 + 1 + wittPhi f (-2)) * cs

/-! #### Subcase D1: `f 0 0 = 0` -/

private theorem adj_pos_of_a0_zero {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f)
    (ha₀ : f 0 0 = 0) {s : ℤ} (hs : 2 ≤ s) :
    (1 + wittPhi f (s - 1)) * wittPhi f s = wittPhi f (s - 1) := by
  have h := wittPhi_adj hf s; rw [ha₀] at h
  have hne : (s : ℂ) * ((s : ℂ) - 1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show s ≠ 0 by omega))
      (sub_ne_zero.mpr (by exact_mod_cast (show s ≠ 1 by omega)))
  have hfac : (s : ℂ) * ((s : ℂ) - 1) *
      ((1 + wittPhi f (s - 1)) * wittPhi f s - wittPhi f (s - 1)) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)

private theorem phi_pos_of_a0_zero {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f)
    (ha₀ : f 0 0 = 0) (hp1 : wittPhi f 1 ≠ 0) (d : ℕ) :
    (1 / wittPhi f 1 - 1 + (d : ℂ) + 1) * wittPhi f ((d : ℤ) + 1) = 1 := by
  induction d with
  | zero => push_cast; ring_nf; exact mul_inv_cancel₀ hp1
  | succ d ih =>
    have hstep := adj_pos_of_a0_zero hf ha₀ (s := (d : ℤ) + 2) (by omega)
    rw [show (d : ℤ) + 2 - 1 = (d : ℤ) + 1 by omega] at hstep
    rw [show ((↑(d + 1) : ℤ) + 1) = (d : ℤ) + 2 by omega]
    have hne : wittPhi f ((d : ℤ) + 1) ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at ih; norm_num at ih
    have hmul : wittPhi f ((d : ℤ) + 1) *
        ((1 / wittPhi f 1 - 1 + (↑(d + 1) : ℂ) + 1) * wittPhi f ((d : ℤ) + 2) - 1) = 0 := by
      push_cast; linear_combination hstep + wittPhi f ((d : ℤ) + 2) * ih
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)

private theorem phi_pos_zero_of_a0_zero {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f)
    (ha₀ : f 0 0 = 0) (hp1 : wittPhi f 1 = 0) (d : ℕ) : wittPhi f ((d : ℤ) + 1) = 0 := by
  induction d with
  | zero => simpa using hp1
  | succ d ih =>
    have hstep := adj_pos_of_a0_zero hf ha₀ (s := ↑(d + 1) + 1) (by omega)
    rw [show (↑(d + 1) : ℤ) + 1 - 1 = (d : ℤ) + 1 by omega, ih, add_zero, one_mul] at hstep
    exact hstep

private theorem not_phi1_zero_phim1_ne_of_a0_zero {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f)
    (ha₀ : f 0 0 = 0) (hp1 : wittPhi f 1 = 0) (hpm1 : wittPhi f (-1) ≠ 0) : False := by
  have hp2 : wittPhi f 2 = 0 := by simpa using phi_pos_zero_of_a0_zero hf ha₀ hp1 1
  have hm1 : (1 - wittPhi f (-1)) * wittPhi f (-2) = wittPhi f (-1) := by
    have h := wittPhi_adj hf (-1); rw [ha₀, show (-1 : ℤ) - 1 = -2 from rfl] at h
    push_cast at h; linear_combination -h / 2
  have hm2 : (1 - wittPhi f (-2)) * wittPhi f (-3) = wittPhi f (-2) := by
    have h := wittPhi_adj hf (-2); rw [ha₀, show (-2 : ℤ) - 1 = -3 from rfl] at h
    push_cast at h; linear_combination -h / 6
  have hm3 : (1 - 2 * wittPhi f (-1)) * wittPhi f (-3) = wittPhi f (-1) := by
    linear_combination (1 - wittPhi f (-1)) * hm2 + (1 + wittPhi f (-3)) * hm1
  have hr := wittPhi_step2 hf (-3); rw [show (-3 : ℤ) + 2 = -1 from rfl, ha₀, hp2] at hr
  norm_num at hr
  have hprod : 4 * wittPhi f (-1) * (wittPhi f (-1) - 1) = 0 := by
    linear_combination (1 - 2 * wittPhi f (-1)) * hr + (18 - 32 * wittPhi f (-1)) * hm3
  have hne1 : wittPhi f (-1) - 1 ≠ 0 :=
    fun hz ↦ hpm1 (by linear_combination -hm1 - wittPhi f (-2) * hz)
  exact mul_ne_zero (mul_ne_zero (by norm_num) hpm1) hne1 hprod

private theorem classify_of_a0_zero {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f)
    (ha₀ : f 0 0 = 0) :
    (∃ α₀ ε : ℂ, (∀ k : ℤ, 1 + ε * (k : ℂ) ≠ 0) ∧ f = wittRegCoeff α₀ ε) ∨
      (∃ (k₀ : ℤ) (β₀ : ℂ), f = wittSingCoeff k₀ β₀) := by
  have hinv := isWittCompatibleCoeff_invWittCoeff hf
  have ha0' : invWittCoeff f 0 0 = 0 := by simp [invWittCoeff_apply, ha₀]
  rcases eq_or_ne (wittPhi f 1) 0 with hp1 | hp1
  · rcases eq_or_ne (wittPhi f (-1)) 0 with hpm1 | hpm1
    · right; refine ⟨0, wittPhi f 0, eq_wittSingCoeff_of_phi hf 0 (by simp [ha₀]) fun s hs ↦ ?_⟩
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · obtain ⟨d, rfl⟩ : ∃ d : ℕ, s = -((d : ℤ) + 1) := ⟨(-1 - s).toNat, by omega⟩
        have hz := phi_pos_zero_of_a0_zero hinv ha0' (by simp [wittPhi_invWittCoeff hf 1, hpm1]) d
        rw [wittPhi_invWittCoeff hf] at hz; exact neg_eq_zero.mp hz
      · exact absurd rfl hs
      · obtain ⟨d, rfl⟩ : ∃ d : ℕ, s = (d : ℤ) + 1 := ⟨(s - 1).toNat, by omega⟩
        exact phi_pos_zero_of_a0_zero hf ha₀ hp1 d
    · exact False.elim (not_phi1_zero_phim1_ne_of_a0_zero hf ha₀ hp1 hpm1)
  · rcases eq_or_ne (wittPhi f (-1)) 0 with hpm1 | hpm1
    · exact False.elim (not_phi1_zero_phim1_ne_of_a0_zero hinv ha0'
        (by simp [wittPhi_invWittCoeff hf 1, hpm1])
        (by simpa [wittPhi_invWittCoeff hf (-1)] using hp1))
    · left
      let cp := 1 / wittPhi f 1 - 1; let cm := 1 / wittPhi f (-1) + 1
      have hpos := phi_pos_of_a0_zero hf ha₀ hp1
      have hneg : ∀ d : ℕ, (cm - (d : ℂ) - 1) * wittPhi f (-((d : ℤ) + 1)) = 1 := fun d ↦ by
        have hd := phi_pos_of_a0_zero hinv ha0' (by simpa [wittPhi_invWittCoeff hf 1] using hpm1) d
        rw [wittPhi_invWittCoeff hf 1, wittPhi_invWittCoeff hf,
          show 1 / -wittPhi f (-1) - 1 = -cm by dsimp only [cm]; ring] at hd
        linear_combination hd
      have hp2 : (cp + 2) * wittPhi f 2 = 1 := by
        have h := hpos 1; norm_num at h; linear_combination h
      have hm0 : (cm - 1) * wittPhi f (-1) = 1 := by
        have h := hneg 0; norm_num at h; linear_combination h
      have hm1 : (cm - 2) * wittPhi f (-2) = 1 := by
        have h := hneg 1; norm_num at h; linear_combination h
      have hm2 : (cm - 3) * wittPhi f (-3) = 1 := by
        have h := hneg 2; norm_num at h; linear_combination h
      have hcp2 := left_ne_zero_of_mul_eq_one hp2; have hcm1 := left_ne_zero_of_mul_eq_one hm0
      have hcm2 := left_ne_zero_of_mul_eq_one hm1; have hcm3 := left_ne_zero_of_mul_eq_one hm2
      have hcm_eq_cp : cm = cp := by
        have hr := wittPhi_step2 hf (-3)
        rw [show (-3 : ℤ) + 2 = -1 from rfl, ha₀, eq_one_div_of_mul_eq_one_right hp2,
          eq_one_div_of_mul_eq_one_right hm0, eq_one_div_of_mul_eq_one_right hm2] at hr
        push_cast at hr; field_simp [hcp2, hcm1, hcm3] at hr
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show 4 * (cm - 2) * (cm - cp) = 0 by
          linear_combination hr)).resolve_left (mul_ne_zero (by norm_num) hcm2))
      have hcp_p0 : cp * wittPhi f 0 = 1 := by
        have hr2 := wittPhi_step2 hf (-2); have hcp_m2 : cp - 2 ≠ 0 := hcm_eq_cp ▸ hcm2
        rw [show (-2 : ℤ) + 2 = 0 from rfl, ha₀, eq_one_div_of_mul_eq_one_right hp2,
          eq_one_div_of_mul_eq_one_right hm1, hcm_eq_cp] at hr2
        push_cast at hr2; field_simp [hcp2, hcp_m2] at hr2
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show 12 * (cp * wittPhi f 0 - 1) = 0 by
          linear_combination hr2)).resolve_left (by norm_num))
      let ε := wittPhi f 0
      have hε_cp : ε * cp = 1 := by rw [mul_comm]; exact hcp_p0
      have hε_ne : ε ≠ 0 := left_ne_zero_of_mul_eq_one hε_cp
      have hps : ∀ s : ℤ, (1 + ε * (s : ℂ)) * wittPhi f s = ε := fun s ↦ by
        rcases lt_trichotomy s 0 with hlt | rfl | hgt
        · obtain ⟨d, rfl⟩ : ∃ d : ℕ, s = -((d : ℤ) + 1) := ⟨(-1 - s).toNat, by omega⟩
          have hd := hneg d; rw [hcm_eq_cp] at hd; push_cast
          linear_combination ε * hd - wittPhi f (-((d : ℤ) + 1)) * hε_cp
        · simp [ε]
        · obtain ⟨d, rfl⟩ : ∃ d : ℕ, s = (d : ℤ) + 1 := ⟨(s - 1).toNat, by omega⟩
          have hd := hpos d; push_cast
          linear_combination ε * hd - wittPhi f ((d : ℤ) + 1) * hε_cp
      have hden : ∀ k : ℤ, 1 + ε * (k : ℂ) ≠ 0 := fun k hz ↦ hε_ne (by
        have hk := hps k; rw [hz, zero_mul] at hk; exact hk.symm)
      exact ⟨0, ε, hden, ha₀ ▸ eq_wittRegCoeff_of_phi hf hden (by simp [ha₀, ε]) hps⟩

/-! #### Subcase D2: `f 0 0 ≠ 0` and `wittPhi f 0 = 0` -/

private theorem phi_tail_zero_pos {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f)
    (hp0 : wittPhi f 0 = 0) {s₀ : ℤ} (hs₀ : 1 ≤ s₀)
    (ha_ne : ∀ s : ℤ, s₀ < s → f 0 0 ≠ (s : ℂ)) (hz : wittPhi f s₀ = 0) :
    ∀ d : ℕ, wittPhi f (s₀ + (d : ℤ)) = 0 := fun d ↦ by
  induction d with
  | zero => simpa using hz
  | succ d ih =>
    let s : ℤ := s₀ + (d : ℤ) + 1
    have h := wittPhi_adj hf s
    rw [hp0, show s - 1 = s₀ + (d : ℤ) by dsimp [s]; omega, ih] at h
    have hne1 : (s : ℂ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (show s ≠ 1 by dsimp [s]; omega))
    have hne2 : f 0 0 - (s : ℂ) ≠ 0 := sub_ne_zero.mpr (ha_ne s (by dsimp [s]; omega))
    rw [show s₀ + ↑(d + 1) = s by dsimp [s]; omega]
    exact (mul_eq_zero.mp (show -((s : ℂ) - 1) * (f 0 0 - (s : ℂ)) * wittPhi f s = 0 by
      linear_combination h)).resolve_left (mul_ne_zero (neg_ne_zero.mpr hne1) hne2)

private theorem int_quad_ne_zero (k : ℤ) : (k : ℂ) ^ 2 - (k : ℂ) + 2 ≠ 0 := by
  have h4 : 4 * (k * k - k + 2) = (2 * k - 1) * (2 * k - 1) + 7 := by ring
  have hpos : 0 < (2 * k - 1) * (2 * k - 1) + 7 :=
    add_pos_of_nonneg_of_pos (mul_self_nonneg _) (by omega)
  have hzne : k * k - k + 2 ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at h4; omega
  exact fun hc ↦ hzne (by exact_mod_cast (show (k : ℂ) * (k : ℂ) - (k : ℂ) + 2 = 0 by
    linear_combination hc))

private theorem classify_pos_sing {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f)
    (ha₀ : f 0 0 ≠ 0) (hp0 : wittPhi f 0 = 0) (hex : ∃ d : ℕ, wittPhi f ((d : ℤ) + 1) ≠ 0) :
    ∃ (k₀ : ℤ) (β₀ : ℂ), f = wittSingCoeff k₀ β₀ := by
  classical
  have hinv := isWittCompatibleCoeff_invWittCoeff hf
  have hp0' : wittPhi (invWittCoeff f) 0 = 0 := by simp [wittPhi_invWittCoeff hf 0, hp0]
  let d₀ := Nat.find hex; let s₀ : ℤ := (d₀ : ℤ) + 1
  have hs₀_ne : wittPhi f s₀ ≠ 0 := Nat.find_spec hex
  have hlt_zero : ∀ r : ℤ, 0 ≤ r → r < s₀ → wittPhi f r = 0 := fun r hr0 hrs ↦ by
    rcases eq_or_ne r 0 with rfl | hr_ne; · exact hp0
    exact not_not.mp fun h ↦ Nat.find_min hex (m := (r - 1).toNat) (by dsimp [s₀] at hrs; omega)
      (by rwa [show ((r - 1).toNat : ℤ) + 1 = r by omega])
  have ha_eq : f 0 0 = (s₀ : ℂ) := by
    rcases eq_or_ne d₀ 0 with hd0 | hd0
    · have hs0_1 : s₀ = 1 := by simp [s₀, hd0]
      rw [hs0_1] at hs₀_ne ⊢
      have hfac := wittPhi_P1_factor hf; rw [hp0] at hfac
      have h12 : (f 0 0 - 1) ^ 2 * (f 0 0 - 2) = 0 := (mul_eq_zero.mp (show
        192 * f 0 0 * (wittPhi f 1) ^ 2 * ((f 0 0 - 1) ^ 2 * (f 0 0 - 2)) = 0 by
          linear_combination -hfac)).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) ha₀) (pow_ne_zero 2 hs₀_ne))
      rcases mul_eq_zero.mp h12 with h1 | h2
      · rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)]; norm_num
      · exfalso; have ha2 : f 0 0 = 2 := sub_eq_zero.mp h2
        have a2 := wittPhi_adj hf 2; rw [show (2 : ℤ) - 1 = 1 from rfl, ha2, hp0] at a2
        push_cast at a2
        have hp2_m1 : wittPhi f 2 = -1 := by
          have hz := (mul_eq_zero.mp (show 2 * wittPhi f 1 * (wittPhi f 2 + 1) = 0 by
            linear_combination a2)).resolve_left (mul_ne_zero two_ne_zero hs₀_ne)
          linear_combination hz
        have a3 := wittPhi_adj hf 3; rw [show (3 : ℤ) - 1 = 2 from rfl, ha2, hp0, hp2_m1] at a3
        norm_num at a3; have hp3_0 : wittPhi f 3 = 0 := by linear_combination -a3 / 4
        have hfac_inv := wittPhi_P1_factor hinv
        rw [show invWittCoeff f 0 0 = -2 by simp [invWittCoeff_apply, ha2], hp0',
          wittPhi_invWittCoeff hf 1] at hfac_inv
        have hpm1_0 : wittPhi f (-1) = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp
          (show (13824 : ℂ) * (wittPhi f (-1)) ^ 2 = 0 by
            linear_combination -hfac_inv)).resolve_left (by norm_num))
        have am1 := wittPhi_adj hf (-1)
        rw [show (-1 : ℤ) - 1 = -2 from rfl, ha2, hp0, hpm1_0] at am1; norm_num at am1
        have hen3 := wittPhi_elim_neg hf 3
        rw [show (3 : ℤ) - 1 = 2 from rfl, show (3 : ℤ) - 2 = 1 from rfl, ha2, hp2_m1, hp3_0,
          hpm1_0, am1] at hen3; norm_num at hen3
        exact hs₀_ne (by linear_combination -hen3 / 14)
    · have h := wittPhi_adj hf s₀
      rw [hp0, hlt_zero (s₀ - 1) (by dsimp [s₀]; omega) (by omega)] at h
      have hne : (s₀ : ℂ) - 1 ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (show s₀ ≠ 1 by dsimp [s₀]; omega))
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp (show -((s₀ : ℂ) - 1) *
        (f 0 0 - (s₀ : ℂ)) * wittPhi f s₀ = 0 by linear_combination h)).resolve_right
        hs₀_ne)).resolve_left (neg_ne_zero.mpr hne))
  have hs1_zero : wittPhi f (s₀ + 1) = 0 := by
    rcases eq_or_ne d₀ 0 with hd0 | hd0
    · have hs0_1 : s₀ = 1 := by simp [s₀, hd0]
      rw [hs0_1] at ha_eq ⊢; push_cast at ha_eq
      have r2 := wittPhi_step2 hf 2; have a3 := wittPhi_adj hf 3; have a4 := wittPhi_adj hf 4
      rw [show (2 : ℤ) + 2 = 4 from rfl, ha_eq, hp0] at r2
      rw [show (3 : ℤ) - 1 = 2 from rfl, ha_eq, hp0] at a3
      rw [show (4 : ℤ) - 1 = 3 from rfl, ha_eq, hp0] at a4
      push_cast at r2 a3 a4
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (show -48 * (wittPhi f (1 + 1)) ^ 2 = 0 by
        change -48 * (wittPhi f 2) ^ 2 = 0
        linear_combination (6 * wittPhi f 2 + 4) * ((12 + 32 * wittPhi f 2) * a4 +
          (12 * wittPhi f 3 + 9) * r2) + (96 + 160 * wittPhi f 2) * a3)).resolve_left (by norm_num))
    · rcases eq_or_ne d₀ 1 with hd1 | hd1
      · have hs0_2 : s₀ = 2 := by simp [s₀, hd1]
        rw [hs0_2] at ha_eq hs₀_ne ⊢; push_cast at ha_eq
        have r2 := wittPhi_step2 hf 2; have a3 := wittPhi_adj hf 3; have a4 := wittPhi_adj hf 4
        rw [show (2 : ℤ) + 2 = 4 from rfl, ha_eq, hp0] at r2
        rw [show (3 : ℤ) - 1 = 2 from rfl, ha_eq, hp0] at a3
        rw [show (4 : ℤ) - 1 = 3 from rfl, ha_eq, hp0] at a4
        push_cast at r2 a3 a4
        exact (mul_eq_zero.mp (show -16 * wittPhi f 2 * wittPhi f (2 + 1) = 0 by
          change -16 * wittPhi f 2 * wittPhi f 3 = 0
          linear_combination 8 * a3 + 3 * (2 * wittPhi f 3 + 1) * r2 +
            4 * (1 + 4 * wittPhi f 2) * a4)).resolve_left (mul_ne_zero (by norm_num) hs₀_ne)
      · have hr := wittPhi_step2 hf (s₀ - 1)
        rw [show s₀ - 1 + 2 = s₀ + 1 by omega, hp0,
          hlt_zero 2 (by omega) (by dsimp [s₀]; omega),
          hlt_zero (s₀ - 1) (by dsimp [s₀]; omega) (by omega), ha_eq] at hr; push_cast at hr
        exact (mul_eq_zero.mp (show -(((s₀ - 1 : ℤ) : ℂ) ^ 2 - ((s₀ - 1 : ℤ) : ℂ) + 2) *
          wittPhi f (s₀ + 1) = 0 by push_cast; linear_combination hr)).resolve_left
          (neg_ne_zero.mpr (int_quad_ne_zero (s₀ - 1)))
  have hpm1_zero : wittPhi f (-1) = 0 := by
    have hfac := wittPhi_P1_factor hinv
    rw [show invWittCoeff f 0 0 = -(s₀ : ℂ) by simp [invWittCoeff_apply, ha_eq], hp0',
      wittPhi_invWittCoeff hf 1] at hfac
    have hcoef : -192 * (s₀ : ℂ) * ((s₀ : ℂ) + 1) ^ 2 * ((s₀ : ℂ) + 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (by exact_mod_cast (show s₀ ≠ 0 by dsimp [s₀]; omega)))
        (pow_ne_zero 2 (by exact_mod_cast (show s₀ + 1 ≠ 0 by dsimp [s₀]; omega))))
        (by exact_mod_cast (show s₀ + 2 ≠ 0 by dsimp [s₀]; omega))
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp
      (show (-192 * (s₀ : ℂ) * ((s₀ : ℂ) + 1) ^ 2 * ((s₀ : ℂ) + 2)) * (wittPhi f (-1)) ^ 2 = 0 by
        linear_combination hfac)).resolve_left hcoef)
  refine ⟨s₀, wittPhi f s₀, eq_wittSingCoeff_of_phi hf s₀ ha_eq fun s hs ↦ ?_⟩
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, s = -(1 + (d : ℤ)) := ⟨(-1 - s).toNat, by omega⟩
    have hz := phi_tail_zero_pos hinv hp0' (s₀ := 1) (by omega)
      (fun r hr ↦ by
        have ha_inv : invWittCoeff f 0 0 = -(s₀ : ℂ) := by simp [invWittCoeff_apply, ha_eq]
        rw [ha_inv]; exact_mod_cast (show -s₀ ≠ r by dsimp [s₀]; omega))
      (by simp [wittPhi_invWittCoeff hf 1, hpm1_zero]) d
    rw [wittPhi_invWittCoeff hf] at hz; exact neg_eq_zero.mp hz
  · exact hp0
  · rcases lt_trichotomy s s₀ with hl | rfl | hg
    · exact hlt_zero s (by omega) hl
    · exact absurd rfl hs
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, s = s₀ + 1 + (d : ℤ) := ⟨(s - s₀ - 1).toNat, by omega⟩
      exact phi_tail_zero_pos hf hp0 (s₀ := s₀ + 1) (by dsimp [s₀]; omega)
        (fun r hr ↦ by rw [ha_eq]; exact_mod_cast (show s₀ ≠ r by omega)) hs1_zero d

private theorem classify_of_p0_zero {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f)
    (ha₀ : f 0 0 ≠ 0) (hp0 : wittPhi f 0 = 0) :
    (∃ α₀ ε : ℂ, (∀ k : ℤ, 1 + ε * (k : ℂ) ≠ 0) ∧ f = wittRegCoeff α₀ ε) ∨
      (∃ (k₀ : ℤ) (β₀ : ℂ), f = wittSingCoeff k₀ β₀) := by
  classical
  by_cases hpos : ∃ d : ℕ, wittPhi f ((d : ℤ) + 1) ≠ 0
  · exact Or.inr (classify_pos_sing hf ha₀ hp0 hpos)
  · by_cases hneg : ∃ d : ℕ, wittPhi f (-((d : ℤ) + 1)) ≠ 0
    · right
      have hinv := isWittCompatibleCoeff_invWittCoeff hf
      obtain ⟨k₀, β₀, hEq⟩ := classify_pos_sing hinv (by simpa [invWittCoeff_apply] using ha₀)
        (by simp [wittPhi_invWittCoeff hf 0, hp0])
        (let ⟨d, hd⟩ := hneg; ⟨d, by simpa [wittPhi_invWittCoeff hf] using hd⟩)
      exact ⟨-k₀, -β₀, by rw [← invWittCoeff_invWittCoeff f, hEq, invWittCoeff_wittSingCoeff]⟩
    · left
      refine ⟨f 0 0, 0, by simp, eq_wittRegCoeff_of_phi hf (by simp) (by simp [hp0]) fun s ↦ ?_⟩
      rw [zero_mul, add_zero, one_mul, hp0]
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · exact not_not.mp fun hne ↦ hneg ⟨(-1 - s).toNat, by
          rwa [show -(((-1 - s).toNat : ℤ) + 1) = s by omega]⟩
      · exact hp0
      · exact not_not.mp fun hne ↦ hpos ⟨(s - 1).toNat, by
          rwa [show ((s - 1).toNat : ℤ) + 1 = s by omega]⟩

/-! #### Subcase D3: `f 0 0 ≠ 0` and `wittPhi f 0 ≠ 0` -/

private theorem phi_reg_pos {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f) {ε : ℂ}
    (hp0_ne : wittPhi f 0 ≠ 0) (hp0_eq : wittPhi f 0 = ε * (1 + f 0 0 * ε))
    (h1 : (1 + ε) * wittPhi f 1 = wittPhi f 0) (h2 : (1 + 2 * ε) * wittPhi f 2 = wittPhi f 0)
    (hm1 : (1 - ε) * wittPhi f (-1) = wittPhi f 0)
    (hm2 : (1 - 2 * ε) * wittPhi f (-2) = wittPhi f 0) :
    ∀ d : ℕ, (1 + ε * (((d : ℤ) + 1 : ℤ) : ℂ)) * wittPhi f ((d : ℤ) + 1) = wittPhi f 0 := by
  have hε : ε ≠ 0 := fun hz ↦ hp0_ne (by rw [hp0_eq, hz, zero_mul])
  have hd_ne : ∀ {c x : ℂ}, c * x = wittPhi f 0 → c ≠ 0 :=
    fun h hz ↦ hp0_ne (by rw [← h, hz, zero_mul])
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases eq_or_ne d 0 with rfl | hd0; · simpa using h1
    rcases eq_or_ne d 1 with rfl | hd1; · push_cast; linear_combination h2
    let s : ℤ := (d : ℤ) + 1; have hs3 : 3 ≤ s := by dsimp [s]; omega
    have hsm1 : (1 + ε * ((s : ℂ) - 1)) * wittPhi f (s - 1) = wittPhi f 0 := by
      have h := ih (d - 1) (by omega)
      have hi : ((d - 1 : ℕ) : ℤ) + 1 = s - 1 := by dsimp [s]; omega
      rw [hi] at h; push_cast at h; exact h
    have hd_sm1 := hd_ne hsm1
    have hpsm1 : wittPhi f (s - 1) = wittPhi f 0 / (1 + ε * ((s : ℂ) - 1)) :=
      eq_div_of_mul_eq hd_sm1 (by rw [mul_comm]; exact hsm1)
    by_cases ha_s : f 0 0 * (1 - ε) = (s : ℂ)
    · have h1e : 1 - ε ≠ 0 := fun hz ↦ by
        have hs0 : (s : ℂ) = 0 := by rw [hz, mul_zero] at ha_s; exact ha_s.symm
        exact (by exact_mod_cast (show s ≠ 0 by omega) : (s : ℂ) ≠ 0) hs0
      have ha_eq : f 0 0 = (s : ℂ) / (1 - ε) := eq_div_of_mul_eq h1e ha_s
      have hsm2 : (1 + ε * ((s : ℂ) - 2)) * wittPhi f (s - 2) = wittPhi f 0 := by
        rcases eq_or_ne d 2 with rfl | hd2
        · dsimp [s]; norm_num; exact h1
        · have h := ih (d - 2) (by omega)
          have hi : ((d - 2 : ℕ) : ℤ) + 1 = s - 2 := by dsimp [s]; omega
          rw [hi] at h; push_cast at h; exact h
      have hd_sm2 := hd_ne hsm2; have hd_m1 := hd_ne hm1; have hd_m2 := hd_ne hm2
      have hpsm2 : wittPhi f (s - 2) = wittPhi f 0 / (1 + ε * ((s : ℂ) - 2)) :=
        eq_div_of_mul_eq hd_sm2 (by rw [mul_comm]; exact hsm2)
      have hpm1_eq : wittPhi f (-1) = wittPhi f 0 / (1 - ε) :=
        eq_div_of_mul_eq hd_m1 (by rw [mul_comm]; exact hm1)
      have hpm2_eq : wittPhi f (-2) = wittPhi f 0 / (1 - 2 * ε) :=
        eq_div_of_mul_eq hd_m2 (by rw [mul_comm]; exact hm2)
      have hd_m2' : 1 - ε * 2 ≠ 0 := by rw [mul_comm]; exact hd_m2
      have hen := wittPhi_elim_neg hf s
      rw [hpsm1, hpsm2, hpm1_eq, hpm2_eq, hp0_eq, ha_eq] at hen
      field_simp [h1e, hd_m2, hd_m2', hd_sm1, hd_sm2] at hen
      have h1ae : 1 - ε + (s : ℂ) * ε ≠ 0 := fun hz ↦ hp0_ne (by
        rw [hp0_eq, ha_eq]; field_simp [h1e]; linear_combination ε * hz)
      have hcoef : -(s : ℂ) * ((s : ℂ) - 1) * ((s : ℂ) + 1) * ε * (1 - ε + (s : ℂ) * ε) *
          (1 - ε) ^ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (neg_ne_zero.mpr (by exact_mod_cast (show s ≠ 0 by omega)))
          (sub_ne_zero.mpr (by exact_mod_cast (show s ≠ 1 by omega))))
          (by exact_mod_cast (show s + 1 ≠ 0 by omega))) hε) h1ae) (pow_ne_zero 3 h1e)
      have hfac : -(s : ℂ) * ((s : ℂ) - 1) * ((s : ℂ) + 1) * ε * (1 - ε + (s : ℂ) * ε) *
          (1 - ε) ^ 3 * (((1 + ε * (s : ℂ)) * wittPhi f s) * (1 - ε) -
            ε * (1 - ε + (s : ℂ) * ε)) = 0 := by linear_combination hen
      have hres := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcoef)
      have hp0_1e : wittPhi f 0 * (1 - ε) = ε * (1 - ε + (s : ℂ) * ε) := by
        rw [hp0_eq, ha_eq]; field_simp [h1e]
      exact mul_right_cancel₀ h1e (by linear_combination hres - hp0_1e)
    · have hadj := wittPhi_adj hf s; rw [hpsm1, hp0_eq] at hadj
      have hd_sm1' : 1 + ((s : ℂ) - 1) * ε ≠ 0 := by rw [mul_comm]; exact hd_sm1
      field_simp [hd_sm1, hd_sm1'] at hadj
      have hcoef : ((s : ℂ) - 1) * ((s : ℂ) - f 0 0 * (1 - ε)) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (show s ≠ 1 by omega)))
          (sub_ne_zero.mpr (Ne.symm ha_s))
      have hfac : ((s : ℂ) - 1) * ((s : ℂ) - f 0 0 * (1 - ε)) *
          ((1 + ε * (s : ℂ)) * wittPhi f s - ε * (1 + f 0 0 * ε)) = 0 := by linear_combination hadj
      have hres := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcoef)
      rw [← hp0_eq] at hres; exact hres

private theorem classify_of_p0_ne_zero {f : ℤ → ℤ → ℂ} (hf : IsWittCompatibleCoeff f)
    (ha₀ : f 0 0 ≠ 0) (hp0 : wittPhi f 0 ≠ 0) (hf11 : f 1 1 ≠ 0) :
    ∃ α₀ ε : ℂ, (∀ k : ℤ, 1 + ε * (k : ℂ) ≠ 0) ∧ f = wittRegCoeff α₀ ε := by
  let a₀ := f 0 0; let p0 := wittPhi f 0
  have hp0' : p0 ≠ 0 := hp0
  have hP1 := wittPhi_P1_of_f11_ne_zero hf hf11 ha₀
  have hp1_ne : wittPhi f 1 ≠ 0 := fun hz ↦ by
    rw [hz] at hP1; exact mul_ne_zero ha₀ (pow_ne_zero 2 hp0) (by linear_combination -hP1)
  obtain ⟨ε, h1e_p1⟩ : ∃ ε : ℂ, (1 + ε) * wittPhi f 1 = p0 :=
    ⟨(p0 - wittPhi f 1) / wittPhi f 1, by field_simp [hp1_ne]; ring⟩
  have h1e_ne : 1 + ε ≠ 0 := fun hz ↦ hp0' (by rw [← h1e_p1, hz, zero_mul])
  have hp1_eq : wittPhi f 1 = p0 / (1 + ε) :=
    eq_div_of_mul_eq h1e_ne (by rw [mul_comm]; exact h1e_p1)
  have hp0_eq : p0 = ε * (1 + a₀ * ε) := by
    have he : p0 - wittPhi f 1 = ε * wittPhi f 1 := by linear_combination -h1e_p1
    simp only [a₀, p0] at hP1 ⊢; rw [he] at hP1
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (wittPhi f 1) ^ 2 * (p0 - ε * (1 + a₀ * ε)) = 0 by
      linear_combination hP1)).resolve_left (pow_ne_zero 2 hp1_ne))
  have hε_ne : ε ≠ 0 := fun hz ↦ hp0' (by rw [hp0_eq, hz, zero_mul])
  have h1ae_ne : 1 + a₀ * ε ≠ 0 := fun hz ↦ hp0' (by rw [hp0_eq, hz, mul_zero])
  have h2_rel : (1 + 2 * ε) * wittPhi f 2 = p0 := by
    by_cases ha2 : a₀ * (1 - ε) = 2
    · have h1m_ne : 1 - ε ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at ha2; norm_num at ha2
      have ha_eq : a₀ = 2 / (1 - ε) := eq_div_of_mul_eq h1m_ne ha2
      have r2 := wittPhi_step2 hf 2; have a3 := wittPhi_adj hf 3; have a4 := wittPhi_adj hf 4
      rw [show (2 : ℤ) + 2 = 4 from rfl] at r2
      rw [show (3 : ℤ) - 1 = 2 from rfl] at a3; rw [show (4 : ℤ) - 1 = 3 from rfl] at a4
      push_cast at r2 a3 a4
      simp only [show f 0 0 = a₀ from rfl, show wittPhi f 0 = p0 from rfl] at r2 a3 a4
      let p2 := wittPhi f 2; let p3 := wittPhi f 3
      let Ar := 4 * a₀ - 16 - 32 * p2; let Br := -8 * a₀ * p2 + 4 * a₀ * p0 + 16 * p2
      let U3 := -4 * (a₀ - 3) * Ar + 12 * Br; let V3 := a₀ * p0 * Ar - 3 * (a₀ - 4) * Br
      have s1 : U3 * p3 + V3 = 0 := by linear_combination -Ar * a4 + (12 * p3 - 3 * (a₀ - 4)) * r2
      have s2 : U3 * (a₀ * p0 - 3 * (a₀ - 2) * p2) + V3 * (6 * p2 - 2 * (a₀ - 3)) = 0 := by
        linear_combination -U3 * a3 + (6 * p2 - 2 * (a₀ - 3)) * s1
      dsimp only [U3, V3, Ar, Br] at s2; rw [hp0_eq, ha_eq] at s2; field_simp [h1m_ne] at s2
      have hf11_ne : 2 - (1 - ε) + p2 * (1 - ε) ≠ 0 := fun hz ↦ hf11 (by
        rw [(wittPhi_spec hf).1 1, show (1 : ℤ) + 1 = 2 from rfl]; push_cast
        change a₀ - 1 + 1 * p2 = 0; rw [ha_eq]; field_simp [h1m_ne]; linear_combination hz)
      have hfac : -192 * ε * (2 - (1 - ε) + p2 * (1 - ε)) *
          ((1 + 2 * ε) * p2 * (1 - ε) - ε * (1 - ε + 2 * ε)) = 0 := by linear_combination s2
      have hres := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hε_ne) hf11_ne))
      have hp0_1m : p0 * (1 - ε) = ε * (1 - ε + 2 * ε) := by
        rw [hp0_eq, ha_eq]; field_simp [h1m_ne]
      exact mul_right_cancel₀ h1m_ne (by linear_combination hres - hp0_1m)
    · have hadj2 := wittPhi_adj hf 2
      rw [show (2 : ℤ) - 1 = 1 from rfl, hp1_eq] at hadj2; push_cast at hadj2
      simp only [show f 0 0 = a₀ from rfl, show wittPhi f 0 = p0 from rfl] at hadj2
      rw [hp0_eq] at hadj2; field_simp [h1e_ne] at hadj2
      have hfac : (2 - a₀ * (1 - ε)) *
          ((1 + 2 * ε) * wittPhi f 2 - ε * (1 + a₀ * ε)) = 0 := by linear_combination hadj2
      rw [hp0_eq]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Ne.symm ha2)))
  have h12e_ne : 1 + 2 * ε ≠ 0 := fun hz ↦ hp0' (by rw [← h2_rel, hz, zero_mul])
  have h12e_ne' : 1 + ε * 2 ≠ 0 := by rw [mul_comm]; exact h12e_ne
  have hp2_eq : wittPhi f 2 = p0 / (1 + 2 * ε) :=
    eq_div_of_mul_eq h12e_ne (by rw [mul_comm]; exact h2_rel)
  have hinv := isWittCompatibleCoeff_invWittCoeff hf
  have hm1_rel : (1 - ε) * wittPhi f (-1) = p0 := by
    have hcr := wittPhi_cross hf; have hm1_raw := wittPhi_adj hf (-1)
    rw [show (-1 : ℤ) - 1 = -2 from rfl] at hm1_raw; push_cast at hm1_raw
    simp only [show f 0 0 = a₀ from rfl, show wittPhi f 0 = p0 from rfl] at hcr hm1_raw
    let pm1 := wittPhi f (-1)
    have hm1_adj : (2 * pm1 - (a₀ + 2)) * wittPhi f (-2) - (a₀ * p0 - 2 * (a₀ + 1) * pm1) = 0 := by
      linear_combination hm1_raw
    have hcr_elim : -4 * (a₀ - 1 + wittPhi f 2) *
          ((2 * pm1 - (a₀ + 2)) * (a₀ + 1) + (a₀ * p0 - 2 * (a₀ + 1) * pm1)) +
        ((a₀ - 1 + wittPhi f 2) * ((a₀ + 1 - 2 * wittPhi f 1) * (a₀ - 1 - p0) +
            3 * (a₀ + 1 - p0)) * (2 * pm1 - (a₀ + 2)) -
          ((2 * pm1 - (a₀ + 2)) * (a₀ + 1) + (a₀ * p0 - 2 * (a₀ + 1) * pm1)) *
            ((a₀ - 1 - 2 * pm1) * (a₀ + 1 - p0) - 3 * (a₀ - 1 - p0))) = 0 := by
      linear_combination (2 * pm1 - (a₀ + 2)) * hcr +
        (4 * (a₀ - 1 + wittPhi f 2) + ((a₀ - 1 - 2 * pm1) * (a₀ + 1 - p0) -
          3 * (a₀ - 1 - p0))) * hm1_adj
    rw [hp1_eq, hp2_eq, hp0_eq] at hcr_elim
    field_simp [h1e_ne, h12e_ne, h12e_ne'] at hcr_elim
    have hfac_cr : -4 * (1 + ε) * (a₀ * (ε - 1) - 1) *
        (a₀ * (1 + ε) * (1 + 3 * ε) + 2 + 3 * ε) *
        ((1 - ε) * pm1 - ε * (1 + a₀ * ε)) = 0 := by linear_combination -hcr_elim
    rcases mul_eq_zero.mp hfac_cr with hleft | hgoal
    · rcases mul_eq_zero.mp hleft with hleft2 | hroot3
      · have hroot2 : a₀ * (ε - 1) - 1 = 0 :=
          (mul_eq_zero.mp hleft2).resolve_left (mul_ne_zero (by norm_num) h1e_ne)
        have he1 : ε - 1 ≠ 0 := fun hz ↦ by rw [hz, mul_zero] at hroot2; norm_num at hroot2
        have ha_r2 : a₀ = 1 / (ε - 1) := eq_one_div_of_mul_eq_one_left (sub_eq_zero.mp hroot2)
        have heq221 := wittPhi_eq221 hf
        simp only [show f 0 0 = a₀ from rfl, show wittPhi f 0 = p0 from rfl] at heq221
        rw [hp1_eq, hp2_eq, hp0_eq, ha_r2] at heq221
        field_simp [h1e_ne, h12e_ne, h12e_ne', he1] at heq221
        have hfac221 : -32 * ε * (1 + ε) * (1 + 2 * ε) * (7 + ε) * (ε - 1) ^ 2 *
            ((1 - ε) * pm1 * (ε - 1) - ε * (2 * ε - 1)) = 0 := by linear_combination heq221
        rcases mul_eq_zero.mp hfac221 with h7 | hgoal2
        · have he7 : ε = -7 := by
            have h1 : -32 * ε * (1 + ε) * (1 + 2 * ε) * (7 + ε) = 0 :=
              (mul_eq_zero.mp h7).resolve_right (pow_ne_zero 2 he1)
            have h2 := (mul_eq_zero.mp h1).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hε_ne) h1e_ne) h12e_ne)
            linear_combination h2
          have ha_8 : a₀ = -1 / 8 := by rw [ha_r2, he7]; norm_num
          have hp0_8 : p0 = -105 / 8 := by rw [hp0_eq, he7, ha_8]; norm_num
          have hp1_8 : wittPhi f 1 = 35 / 16 := by rw [hp1_eq, hp0_8, he7]; norm_num
          have hp2_8 : wittPhi f 2 = 105 / 104 := by rw [hp2_eq, hp0_8, he7]; norm_num
          have hpm2_8 : wittPhi f (-2) = -7 / 8 := by
            by_cases hpm1_15 : pm1 = 15 / 16
            · rw [ha_8, hp0_8, hp1_8, hp2_8, show wittPhi f (-1) = 15 / 16 from hpm1_15] at hcr
              linear_combination 13 / 1020 * hcr
            · rw [ha_8, hp0_8] at hm1_adj
              have hne15 : 2 * pm1 - 15 / 8 ≠ 0 := fun hz ↦ hpm1_15 (by linear_combination hz / 2)
              exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 * pm1 - 15 / 8) *
                (wittPhi f (-2) - -7 / 8) = 0 by linear_combination hm1_adj)).resolve_left hne15)
          have hm2_8 := wittPhi_adj hf (-2)
          rw [show (-2 : ℤ) - 1 = -3 from rfl, show f 0 0 = a₀ from rfl,
            show wittPhi f 0 = p0 from rfl, ha_8, hp0_8, hpm2_8] at hm2_8; push_cast at hm2_8
          have hpm3_8 : wittPhi f (-3) = -105 / 176 := by linear_combination -hm2_8 / 11
          have hr_m3 := wittPhi_step2 hf (-3)
          rw [show (-3 : ℤ) + 2 = -1 from rfl, show f 0 0 = a₀ from rfl,
            show wittPhi f 0 = p0 from rfl, ha_8, hp0_8, hp2_8, hpm3_8] at hr_m3
          push_cast at hr_m3; rw [he7, hp0_8]; linear_combination -143 / 14 * hr_m3
        · have hp0_e1 : p0 * (ε - 1) = ε * (2 * ε - 1) := by
            rw [hp0_eq, ha_r2]; field_simp [he1]; ring
          exact mul_right_cancel₀ he1 (by linear_combination (sub_eq_zero.mp hgoal2) - hp0_e1)
      · have h13e_ne : 1 + 3 * ε ≠ 0 := fun hz ↦ by
          have h23 : (2 + 3 * ε : ℂ) = 0 := by rw [hz, mul_zero, zero_add] at hroot3; exact hroot3
          exact one_ne_zero (by linear_combination h23 - hz)
        have h13e_ne' : 1 + ε * 3 ≠ 0 := by rw [mul_comm]; exact h13e_ne
        have ha_r3 : a₀ = -(2 + 3 * ε) / ((1 + ε) * (1 + 3 * ε)) :=
          eq_div_of_mul_eq (mul_ne_zero h1e_ne h13e_ne) (by linear_combination hroot3)
        have hp0_r3 : p0 * ((1 + ε) * (1 + 3 * ε)) = ε * (1 + 2 * ε) := by
          rw [hp0_eq, ha_r3]; field_simp [h1e_ne, h13e_ne, h13e_ne']; ring
        have hp0_r3_eq : p0 = ε * (1 + 2 * ε) / ((1 + ε) * (1 + 3 * ε)) :=
          eq_div_of_mul_eq (mul_ne_zero h1e_ne h13e_ne) hp0_r3
        have hp1_r3_eq : wittPhi f 1 = ε * (1 + 2 * ε) / ((1 + ε) ^ 2 * (1 + 3 * ε)) := by
          rw [hp1_eq, hp0_r3_eq]; field_simp [h1e_ne, h13e_ne, h13e_ne']
        have hp2_r3_eq : wittPhi f 2 = ε / ((1 + ε) * (1 + 3 * ε)) := by
          rw [hp2_eq, hp0_r3_eq]; field_simp [h1e_ne, h12e_ne, h12e_ne', h13e_ne, h13e_ne']
        have h23e_ne : 2 + 3 * ε ≠ 0 := fun hz ↦ ha₀ (by
          change a₀ = 0; rw [ha_r3, hz, neg_zero, zero_div])
        have heq221 := wittPhi_eq221 hf
        simp only [show f 0 0 = a₀ from rfl, show wittPhi f 0 = p0 from rfl,
          show wittPhi f (-1) = pm1 from rfl] at heq221
        rw [hp1_r3_eq, hp2_r3_eq, hp0_r3_eq, ha_r3] at heq221
        field_simp [h1e_ne, h13e_ne, h13e_ne'] at heq221
        have hfac221 : -8 * (1 + ε) ^ 3 * (1 + 3 * ε) ^ 2 * (5 + 3 * ε) *
            (3 + 10 * ε + 9 * ε ^ 2) *
            (((1 - ε) * pm1) * ((1 + ε) * (1 + 3 * ε)) - ε * (1 + 2 * ε)) = 0 := by
          linear_combination heq221
        by_cases hquad : -1 + 3 * ε + 6 * ε ^ 2 = 0
        · have h53 : 5 + 3 * ε ≠ 0 := fun hz ↦ by
            have : (-32 : ℂ) = 0 := by linear_combination -3 * hquad + (6 * ε - 7) * hz
            norm_num at this
          have h310 : 3 + 10 * ε + 9 * ε ^ 2 ≠ 0 := fun hz ↦ by
            have h11 : 9 + 11 * ε = 0 := by linear_combination 2 * hz - 3 * hquad
            have : (102 : ℂ) = 0 := by linear_combination 121 * hz - (99 * ε + 29) * h11
            norm_num at this
          have hres := sub_eq_zero.mp ((mul_eq_zero.mp hfac221).resolve_left
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
              (pow_ne_zero 3 h1e_ne)) (pow_ne_zero 2 h13e_ne)) h53) h310))
          exact mul_right_cancel₀ (mul_ne_zero h1e_ne h13e_ne) (by linear_combination hres - hp0_r3)
        · have hfac_inv := wittPhi_P1_factor hinv
          rw [show invWittCoeff f 0 0 = -a₀ by simp [invWittCoeff_apply, a₀],
            wittPhi_invWittCoeff hf 0, wittPhi_invWittCoeff hf 1] at hfac_inv
          have hmid_ne : (-a₀ - 1) * (-a₀ - 2) - -a₀ * -p0 ≠ 0 := fun hz ↦ by
            rw [hp0_r3_eq, ha_r3] at hz; field_simp [h1e_ne, h13e_ne, h13e_ne'] at hz
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hε_ne) h1e_ne) hquad
              (show 3 * ε * (1 + ε) * (-1 + 3 * ε + 6 * ε ^ 2) = 0 by linear_combination hz)
          have hP_inv : (-pm1) ^ 2 * -p0 - (-p0 - -pm1) * (-pm1 + -a₀ * (-p0 - -pm1)) = 0 :=
            (mul_eq_zero.mp hfac_inv).resolve_left
              (mul_ne_zero (mul_ne_zero (by norm_num) (neg_ne_zero.mpr ha₀)) hmid_ne)
          have hfac_Pinv : ((1 - ε) * pm1 - p0) * ((1 + a₀ * (1 + ε)) * pm1 - a₀ * p0) = 0 := by
            rw [hp0_eq] at hP_inv ⊢; linear_combination hP_inv
          rcases mul_eq_zero.mp hfac_Pinv with h1 | hbr2
          · exact sub_eq_zero.mp h1
          · have hpm1_br2 : pm1 = (2 + 3 * ε) * p0 / (1 + ε) := by
              rw [ha_r3] at hbr2; field_simp [h1e_ne, h13e_ne, h13e_ne'] at hbr2
              exact eq_div_of_mul_eq h1e_ne (by linear_combination -hbr2)
            have hpm1_r3_eq :
                pm1 = (2 + 3 * ε) * ε * (1 + 2 * ε) / ((1 + ε) ^ 2 * (1 + 3 * ε)) := by
              rw [hpm1_br2, hp0_r3_eq]; field_simp [h1e_ne, h13e_ne, h13e_ne']
            have hd_m2 : 2 * pm1 - (a₀ + 2) ≠ 0 := fun hz ↦ hmid_ne (by
              linear_combination hm1_adj - (wittPhi f (-2) + a₀ + 1) * hz)
            have hpm2_br2 : wittPhi f (-2) = (1 + 2 * ε) * a₀ := by
              have htail : (a₀ * p0 - 2 * (a₀ + 1) * pm1) -
                  (2 * pm1 - (a₀ + 2)) * (1 + 2 * ε) * a₀ = 0 := by
                rw [hpm1_r3_eq, hp0_r3_eq, ha_r3]
                field_simp [h1e_ne, h13e_ne, h13e_ne']; ring
              exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 * pm1 - (a₀ + 2)) *
                (wittPhi f (-2) - (1 + 2 * ε) * a₀) = 0 by
                  linear_combination hm1_adj + htail)).resolve_left hd_m2)
            have hm2_adj := wittPhi_adj hf (-2)
            rw [show (-2 : ℤ) - 1 = -3 from rfl] at hm2_adj; push_cast at hm2_adj
            simp only [show f 0 0 = a₀ from rfl, show wittPhi f 0 = p0 from rfl] at hm2_adj
            have hr_m3 := wittPhi_step2 hf (-3); rw [show (-3 : ℤ) + 2 = -1 from rfl] at hr_m3
            push_cast at hr_m3
            simp only [show f 0 0 = a₀ from rfl, show wittPhi f 0 = p0 from rfl,
              show wittPhi f (-1) = pm1 from rfl] at hr_m3
            let pm2 := wittPhi f (-2); let p2 := wittPhi f 2
            let Ar := -6 * a₀ - 18 + 32 * pm1 + 10 * p2
            let Br := 14 * a₀ * pm1 - 6 * a₀ * p0 - 2 * a₀ * p2 + 14 * pm1 + 6 * p2 * pm1 + 4 * p2
            have s_rm3 : Ar * (a₀ * p0 - 3 * (a₀ + 2) * pm2) +
                Br * (6 * pm2 - 2 * (a₀ + 3)) = 0 := by
              dsimp only [Ar, Br, pm2, p2]
              linear_combination -Ar * hm2_adj + (6 * wittPhi f (-2) - 2 * (a₀ + 3)) * hr_m3
            dsimp only [Ar, Br, pm2, p2] at s_rm3
            rw [hpm2_br2, hpm1_r3_eq, hp2_r3_eq, hp0_r3_eq, ha_r3] at s_rm3
            field_simp [h1e_ne, h13e_ne, h13e_ne'] at s_rm3
            have h221_br2 : 8 * (15 + 59 * ε + 75 * ε ^ 2 + 27 * ε ^ 3) *
                ε * (1 + 2 * ε) * (3 * ε ^ 2 - 1) = 0 := by
              have hfac221' : -8 * (5 + 3 * ε) * (3 + 10 * ε + 9 * ε ^ 2) *
                  ((1 + ε) * (((1 - ε) * pm1) * ((1 + ε) * (1 + 3 * ε)) - ε * (1 + 2 * ε))) = 0 :=
                (mul_eq_zero.mp (show ((1 + ε) ^ 2 * (1 + 3 * ε) ^ 2) * (-8 * (5 + 3 * ε) *
                    (3 + 10 * ε + 9 * ε ^ 2) * ((1 + ε) * (((1 - ε) * pm1) *
                      ((1 + ε) * (1 + 3 * ε)) - ε * (1 + 2 * ε)))) = 0 by
                  linear_combination hfac221)).resolve_left
                    (mul_ne_zero (pow_ne_zero 2 h1e_ne) (pow_ne_zero 2 h13e_ne))
              have hsub : (1 + ε) * (((1 - ε) * pm1) * ((1 + ε) * (1 + 3 * ε)) - ε * (1 + 2 * ε)) =
                  -(3 * ε ^ 2 - 1) * ε * (1 + 2 * ε) := by
                rw [hpm1_r3_eq]; field_simp [h1e_ne, h13e_ne, h13e_ne']; ring
              rw [hsub] at hfac221'; linear_combination hfac221'
            have h3e2 : 32 * ε * (1 + 2 * ε) * (1 + 3 * ε) * (2 + 3 * ε) * (3 * ε ^ 2 - 1) = 0 := by
              linear_combination h221_br2 - s_rm3
            have h3e2_eq : 3 * ε ^ 2 - 1 = 0 := (mul_eq_zero.mp h3e2).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hε_ne) h12e_ne)
                h13e_ne) h23e_ne)
            change (1 - ε) * pm1 = p0
            have hmul : ((1 - ε) * pm1) * (1 + ε) = p0 * (1 + ε) := by
              rw [hpm1_br2]
              calc ((1 - ε) * ((2 + 3 * ε) * p0 / (1 + ε))) * (1 + ε)
                  = (1 - ε) * (2 + 3 * ε) * p0 := by field_simp [h1e_ne]
                _ = p0 * (1 + ε) := by linear_combination -p0 * h3e2_eq
            exact mul_right_cancel₀ h1e_ne hmul
    · rw [hp0_eq]; exact sub_eq_zero.mp hgoal
  have hm2_rel : (1 - 2 * ε) * wittPhi f (-2) = p0 := by
    have h1m_ne : 1 - ε ≠ 0 := fun hz ↦ hp0' (by rw [← hm1_rel, hz, zero_mul])
    have hpm1_eq : wittPhi f (-1) = p0 / (1 - ε) :=
      eq_div_of_mul_eq h1m_ne (by rw [mul_comm]; exact hm1_rel)
    by_cases ha_m2 : a₀ * (1 + ε) = -2
    · have ha_eq : a₀ = -2 / (1 + ε) := eq_div_of_mul_eq h1e_ne ha_m2
      have hr2 := wittPhi_step2 hf (-2); rw [show (-2 : ℤ) + 2 = 0 from rfl] at hr2
      push_cast at hr2
      simp only [show f 0 0 = a₀ from rfl, show wittPhi f 0 = p0 from rfl] at hr2
      rw [hp2_eq, hp0_eq, ha_eq] at hr2; field_simp [h1e_ne, h12e_ne] at hr2
      have hfac : 6 * ε * (1 + ε) *
          ((1 - 2 * ε) * wittPhi f (-2) * (1 + ε) - ε * (1 - ε)) = 0 := by linear_combination hr2
      have hres := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) hε_ne) h1e_ne))
      have hp0_1e : p0 * (1 + ε) = ε * (1 - ε) := by
        rw [hp0_eq, ha_eq]; field_simp [h1e_ne]; ring
      exact mul_right_cancel₀ h1e_ne (by linear_combination hres - hp0_1e)
    · have hm1_adj := wittPhi_adj hf (-1); rw [show (-1 : ℤ) - 1 = -2 from rfl] at hm1_adj
      push_cast at hm1_adj
      simp only [show f 0 0 = a₀ from rfl, show wittPhi f 0 = p0 from rfl] at hm1_adj
      rw [hpm1_eq, hp0_eq] at hm1_adj; field_simp [h1m_ne] at hm1_adj
      have hcoef : -(a₀ * (1 + ε) + 2) ≠ 0 :=
        neg_ne_zero.mpr (fun hz ↦ ha_m2 (by linear_combination hz))
      have hfac : -(a₀ * (1 + ε) + 2) *
          ((1 - 2 * ε) * wittPhi f (-2) - ε * (1 + a₀ * ε)) = 0 := by linear_combination hm1_adj
      rw [hp0_eq]; exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcoef)
  have hpos := phi_reg_pos hf hp0 hp0_eq h1e_p1 h2_rel hm1_rel hm2_rel
  have hneg := phi_reg_pos (ε := -ε) hinv (by simpa [wittPhi_invWittCoeff hf 0] using hp0)
    (by simp only [wittPhi_invWittCoeff hf, neg_zero]
        rw [show invWittCoeff f 0 0 = -a₀ by simp [invWittCoeff_apply, a₀],
          show wittPhi f 0 = p0 from rfl, hp0_eq]; ring)
    (by simp only [wittPhi_invWittCoeff hf, neg_zero]
        rw [show wittPhi f 0 = p0 from rfl]; linear_combination -hm1_rel)
    (by simp only [wittPhi_invWittCoeff hf, neg_zero]
        rw [show wittPhi f 0 = p0 from rfl]; linear_combination -hm2_rel)
    (by simp only [wittPhi_invWittCoeff hf, neg_zero, neg_neg]
        rw [show wittPhi f 0 = p0 from rfl]; linear_combination -h1e_p1)
    (by simp only [wittPhi_invWittCoeff hf, neg_zero, neg_neg]
        rw [show wittPhi f 0 = p0 from rfl]; linear_combination -h2_rel)
  have hps : ∀ s : ℤ, (1 + ε * (s : ℂ)) * wittPhi f s = p0 := fun s ↦ by
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, s = -((d : ℤ) + 1) := ⟨(-1 - s).toNat, by omega⟩
      have hd := hneg d
      simp only [wittPhi_invWittCoeff hf, neg_zero] at hd
      rw [show wittPhi f 0 = p0 from rfl] at hd; push_cast at hd ⊢
      linear_combination -hd
    · simp [p0]
    · obtain ⟨d, rfl⟩ : ∃ d : ℕ, s = (d : ℤ) + 1 := ⟨(s - 1).toNat, by omega⟩
      exact hpos d
  have hden : ∀ k : ℤ, 1 + ε * (k : ℂ) ≠ 0 := fun k hz ↦ hp0' (by
    have hk := hps k; rw [hz, zero_mul] at hk; exact hk.symm)
  exact ⟨a₀, ε, hden, eq_wittRegCoeff_of_phi hf hden hp0_eq hps⟩

/-- Complete classification of Witt-compatible scalar coefficient functions `f : ℤ → ℤ → ℂ`:
`IsWittCompatibleCoeff f` holds if and only if `f` belongs either to the regular Kong–Chen–Bai
family `wittRegCoeff α₀ ε` (`∀ k : ℤ, 1 + ε k ≠ 0`) or to the singular integer-line family
`wittSingCoeff k₀ β₀`. -/
theorem isWittCompatibleCoeff_iff {f : ℤ → ℤ → ℂ} :
    IsWittCompatibleCoeff f ↔
      (∃ α₀ ε : ℂ, (∀ k : ℤ, 1 + ε * (k : ℂ) ≠ 0) ∧ f = wittRegCoeff α₀ ε) ∨
        (∃ (k₀ : ℤ) (β₀ : ℂ), f = wittSingCoeff k₀ β₀) := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · rcases eq_or_ne (f 0 0) 0 with ha₀ | ha₀
    · exact classify_of_a0_zero hf ha₀
    · rcases eq_or_ne (wittPhi f 0) 0 with hp0 | hp0
      · exact classify_of_p0_zero hf ha₀ hp0
      · rcases wittCoeff_one_one_or_neg_one_ne_zero hf with hf11 | hfm11
        · exact Or.inl (classify_of_p0_ne_zero hf ha₀ hp0 hf11)
        · have hinv := isWittCompatibleCoeff_invWittCoeff hf
          obtain ⟨α₀, ε, hden, hEq⟩ := classify_of_p0_ne_zero hinv
            (by simpa [invWittCoeff_apply] using ha₀)
            (by simpa [wittPhi_invWittCoeff hf 0] using hp0)
            (by simpa [invWittCoeff_apply] using hfm11)
          refine Or.inl ⟨-α₀, -ε, fun k ↦ by simpa [mul_comm, neg_mul] using hden (-k), ?_⟩
          rw [← invWittCoeff_invWittCoeff f, hEq, invWittCoeff_wittRegCoeff]
  · rintro (⟨α₀, ε, hden, rfl⟩ | ⟨k₀, β₀, rfl⟩)
    · exact isWittCompatibleCoeff_wittRegCoeff α₀ ε hden
    · exact isWittCompatibleCoeff_wittSingCoeff k₀ β₀

/-- Complete classification of compatible naturally graded left-symmetric multiplications on
`wittSubalgebra Γ h1`. -/
theorem isCompatibleLeftSymmetric_wittGradedMul_iff_classification {Γ : AddSubgroup ℂ}
    (h1 : (1 : ℂ) ∈ Γ) {f : ℤ → ℤ → ℂ} :
    IsCompatibleLeftSymmetric (wittGradedMul h1 f) ↔
      (∃ α₀ ε : ℂ, (∀ k : ℤ, 1 + ε * (k : ℂ) ≠ 0) ∧ f = wittRegCoeff α₀ ε) ∨
        (∃ (k₀ : ℤ) (β₀ : ℂ), f = wittSingCoeff k₀ β₀) :=
  (isCompatibleLeftSymmetric_wittGradedMul_iff h1).trans isWittCompatibleCoeff_iff

end WittClassificationProof

/-! ### 6. Graded Witt Lie Involution and Parameter Normalization -/

noncomputable section WittInvolution

/-- Two $\mathbb{C}$-linear maps out of `wittSubalgebra Γ h1` coincide when they agree on all
generators `wittGen h1 m`. -/
theorem wittLinearMap_ext_pub {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    {M : Type*} [AddCommGroup M] [Module ℂ M] {g₁ g₂ : wittSubalgebra Γ h1 →ₗ[ℂ] M}
    (h : ∀ m : ℤ, g₁ (wittGen h1 m) = g₂ (wittGen h1 m)) : g₁ = g₂ :=
  (wittBasis Γ h1).ext fun m ↦ by simpa using h m

/-- Two $\mathbb{C}$-bilinear maps on `wittSubalgebra Γ h1` coincide when they agree on all pairs
of generators `wittGen h1 m` and `wittGen h1 n`. -/
theorem wittBilin_ext_pub {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    {B₁ B₂ : wittSubalgebra Γ h1 →ₗ[ℂ] wittSubalgebra Γ h1 →ₗ[ℂ] M}
    (h : ∀ m n : ℤ, B₁ (wittGen h1 m) (wittGen h1 n) = B₂ (wittGen h1 m) (wittGen h1 n)) :
    B₁ = B₂ := wittLinearMap_ext_pub h1 fun m ↦ wittLinearMap_ext_pub h1 fun n ↦ h m n

/-- Underlying linear map `L_{m,0} ↦ -L_{-m,0}` of the graded Witt Lie involution. -/
def wittInvolutionLinear {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) :
    wittSubalgebra Γ h1 →ₗ[ℂ] wittSubalgebra Γ h1 :=
  (wittBasis Γ h1).constr ℂ fun m ↦ -wittGen h1 (-m)

@[simp, grind =]
theorem wittInvolutionLinear_wittGen {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (m : ℤ) :
    wittInvolutionLinear h1 (wittGen h1 m) = -wittGen h1 (-m) := by
  rw [wittInvolutionLinear, ← wittBasis_apply Γ h1 m, Module.Basis.constr_basis]

/-- `wittInvolutionLinear h1` is an involution on `wittSubalgebra Γ h1`. -/
theorem wittInvolutionLinear_comp_self {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) :
    wittInvolutionLinear h1 ∘ₗ wittInvolutionLinear h1 = LinearMap.id :=
  wittLinearMap_ext_pub h1 fun m ↦ by simp

/-- Graded Lie algebra involution `L_{m,0} ↦ -L_{-m,0}` on `wittSubalgebra Γ h1`. -/
def wittInvolution {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) :
    wittSubalgebra Γ h1 ≃ₗ⁅ℂ⁆ wittSubalgebra Γ h1 :=
  { wittInvolutionLinear h1 with
    invFun := wittInvolutionLinear h1
    left_inv := fun x ↦ LinearMap.congr_fun (wittInvolutionLinear_comp_self h1) x
    right_inv := fun x ↦ LinearMap.congr_fun (wittInvolutionLinear_comp_self h1) x
    map_lie' := fun {x y} ↦ by
      have hlie_gen : ∀ m n : ℤ, wittInvolutionLinear h1 ⁅wittGen h1 m, wittGen h1 n⁆ =
          ⁅wittInvolutionLinear h1 (wittGen h1 m), wittInvolutionLinear h1 (wittGen h1 n)⁆ :=
        fun m n ↦ by
          rw [lie_wittGen, map_smul, wittInvolutionLinear_wittGen, wittInvolutionLinear_wittGen,
            wittInvolutionLinear_wittGen, lie_neg, neg_lie, neg_neg, lie_wittGen,
            show -m + -n = -(m + n) by omega, smul_neg]
          push_cast; rw [← neg_smul]; congr 1; ring
      have hstep : ∀ (m : ℤ) (z : wittSubalgebra Γ h1),
          wittInvolutionLinear h1 ⁅wittGen h1 m, z⁆ =
            ⁅wittInvolutionLinear h1 (wittGen h1 m), wittInvolutionLinear h1 z⁆ := fun m z ↦
        LinearMap.congr_fun (wittLinearMap_ext_pub h1
          (g₁ := wittInvolutionLinear h1 ∘ₗ LieAlgebra.ad ℂ (wittSubalgebra Γ h1) (wittGen h1 m))
          (g₂ := (LieAlgebra.ad ℂ (wittSubalgebra Γ h1)
            (wittInvolutionLinear h1 (wittGen h1 m))) ∘ₗ wittInvolutionLinear h1)
          fun n ↦ hlie_gen m n) z
      exact LinearMap.congr_fun (wittLinearMap_ext_pub h1
        (g₁ := wittInvolutionLinear h1 ∘ₗ (LieAlgebra.ad ℂ (wittSubalgebra Γ h1)).flip y)
        (g₂ := ((LieAlgebra.ad ℂ (wittSubalgebra Γ h1)).flip
          (wittInvolutionLinear h1 y)) ∘ₗ wittInvolutionLinear h1)
        fun m ↦ hstep m y) x }

@[simp, grind =]
theorem wittInvolution_wittGen {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) (m : ℤ) :
    wittInvolution h1 (wittGen h1 m) = -wittGen h1 (-m) :=
  wittInvolutionLinear_wittGen h1 m

@[simp, grind =]
theorem wittInvolution_symm {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ) :
    (wittInvolution h1).symm = wittInvolution h1 := by
  apply LieEquiv.ext; intro x
  exact LinearMap.congr_fun (wittLinearMap_ext_pub h1
    (g₁ := (wittInvolution h1).symm.toLinearEquiv.toLinearMap)
    (g₂ := (wittInvolution h1).toLinearEquiv.toLinearMap) fun m ↦ by
      apply (wittInvolution h1).injective; simp) x

/-- Conjugation of a bilinear multiplication on a Lie algebra by a Lie automorphism `e`. -/
def lieConjMul {L : Type*} [LieRing L] [LieAlgebra ℂ L] (e : L ≃ₗ⁅ℂ⁆ L)
    (mul : L →ₗ[ℂ] L →ₗ[ℂ] L) : L →ₗ[ℂ] L →ₗ[ℂ] L :=
  LinearMap.mk₂ ℂ (fun x y ↦ e (mul (e.symm x) (e.symm y)))
    (fun x₁ x₂ y ↦ by simp) (fun c x y ↦ by simp)
    (fun x y₁ y₂ ↦ by simp) (fun c x y ↦ by simp)

@[simp, grind =]
theorem lieConjMul_apply {L : Type*} [LieRing L] [LieAlgebra ℂ L] (e : L ≃ₗ⁅ℂ⁆ L)
    (mul : L →ₗ[ℂ] L →ₗ[ℂ] L) (x y : L) :
    lieConjMul e mul x y = e (mul (e.symm x) (e.symm y)) := rfl

/-- Conjugating a compatible left-symmetric product by a Lie automorphism preserves
compatibility. -/
theorem IsCompatibleLeftSymmetric.lieConjMul {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (e : L ≃ₗ⁅ℂ⁆ L) {mul : L →ₗ[ℂ] L →ₗ[ℂ] L} (h : IsCompatibleLeftSymmetric mul) :
    IsCompatibleLeftSymmetric (Papers.arxiv_2511_10970.lieConjMul e mul) := by
  refine isCompatibleLeftSymmetric_iff.mpr ⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · change Papers.arxiv_2511_10970.lieConjMul e mul
        (Papers.arxiv_2511_10970.lieConjMul e mul x y) z -
      Papers.arxiv_2511_10970.lieConjMul e mul x
        (Papers.arxiv_2511_10970.lieConjMul e mul y z) =
      Papers.arxiv_2511_10970.lieConjMul e mul
        (Papers.arxiv_2511_10970.lieConjMul e mul y x) z -
      Papers.arxiv_2511_10970.lieConjMul e mul y
        (Papers.arxiv_2511_10970.lieConjMul e mul x z)
    simp only [lieConjMul_apply]
    have hxy := e.symm_apply_apply (mul (e.symm x) (e.symm y))
    have hyz := e.symm_apply_apply (mul (e.symm y) (e.symm z))
    have hyx := e.symm_apply_apply (mul (e.symm y) (e.symm x))
    have hxz := e.symm_apply_apply (mul (e.symm x) (e.symm z))
    rw [hxy, hyz, hyx, hxz, ← map_sub, ← map_sub, h.assoc_symm]
  · simp only [lieConjMul_apply]
    rw [← map_sub, h.sub_swap_eq_lie, LieEquiv.map_lie, LieEquiv.apply_symm_apply,
      LieEquiv.apply_symm_apply]

/-- Conjugating `wittGradedMul h1 f` by `wittInvolution h1` negates and reflects `f`. -/
theorem lieConjMul_wittInvolution_wittGradedMul {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (f : ℤ → ℤ → ℂ) :
    lieConjMul (wittInvolution h1) (wittGradedMul h1 f) =
      wittGradedMul h1 (fun m n ↦ -f (-m) (-n)) :=
  wittBilin_ext_pub h1 fun m n ↦ by
    simp [show -m + -n = -(m + n) by omega, neg_smul]

/-- `wittInvolution` conjugates `wittRegCoeff α₀ ε` to `wittRegCoeff (-α₀) (-ε)`. -/
theorem lieConjMul_wittInvolution_wittRegCoeff {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (α₀ ε : ℂ) :
    lieConjMul (wittInvolution h1) (wittGradedMul h1 (wittRegCoeff α₀ ε)) =
      wittGradedMul h1 (wittRegCoeff (-α₀) (-ε)) := by
  rw [lieConjMul_wittInvolution_wittGradedMul, ← invWittCoeff_wittRegCoeff]; rfl

/-- `wittInvolution` conjugates `wittSingCoeff k₀ β₀` to `wittSingCoeff (-k₀) (-β₀)`. -/
theorem lieConjMul_wittInvolution_wittSingCoeff {Γ : AddSubgroup ℂ} (h1 : (1 : ℂ) ∈ Γ)
    (k₀ : ℤ) (β₀ : ℂ) :
    lieConjMul (wittInvolution h1) (wittGradedMul h1 (wittSingCoeff k₀ β₀)) =
      wittGradedMul h1 (wittSingCoeff (-k₀) (-β₀)) := by
  rw [lieConjMul_wittInvolution_wittGradedMul, ← invWittCoeff_wittSingCoeff]; rfl

/-- Every nonzero `ε ∈ ℂ` satisfying `∀ k : ℤ, 1 + ε k ≠ 0` satisfies `IsAdmissibleEps ε` or
`IsAdmissibleEps (-ε)`. -/
theorem isAdmissibleEps_or_neg {ε : ℂ} (hε : ε ≠ 0) (hden : ∀ k : ℤ, 1 + ε * (k : ℂ) ≠ 0) :
    IsAdmissibleEps ε ∨ IsAdmissibleEps (-ε) := by
  have hinv : ∀ n : ℤ, ε⁻¹ ≠ (n : ℂ) := fun n hn ↦ hden (-n) (by
    push_cast; rw [mul_neg, ← hn, mul_inv_cancel₀ hε, add_neg_cancel])
  have hinv_neg : ∀ n : ℤ, (-ε)⁻¹ ≠ (n : ℂ) := fun n hn ↦ hden n (by
    have h1 : (-ε) * (n : ℂ) = 1 := by
      rw [← hn, mul_inv_cancel₀ (neg_ne_zero.mpr hε)]
    linear_combination -h1)
  rcases lt_trichotomy ε.re 0 with hre_lt | hre_eq | hre_gt
  · exact Or.inr (isAdmissibleEps_iff.mpr (Or.inl ⟨by simp; linarith, hinv_neg⟩))
  · rcases lt_trichotomy ε.im 0 with him_lt | him_eq | him_gt
    · exact Or.inr (isAdmissibleEps_iff.mpr (Or.inr ⟨by simp [hre_eq], by simp; linarith⟩))
    · exact absurd (Complex.ext hre_eq him_eq) hε
    · exact Or.inl (isAdmissibleEps_iff.mpr (Or.inr ⟨hre_eq, him_gt⟩))
  · exact Or.inl (isAdmissibleEps_iff.mpr (Or.inl ⟨hre_gt, hinv⟩))

/-- `ε` and `-ε` cannot both satisfy `IsAdmissibleEps`. -/
theorem not_and_isAdmissibleEps_neg (ε : ℂ) : ¬ (IsAdmissibleEps ε ∧ IsAdmissibleEps (-ε)) := by
  rintro ⟨h1, h2⟩
  rw [isAdmissibleEps_iff] at h1 h2
  simp only [Complex.neg_re, Complex.neg_im] at h2
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

end WittInvolution

end Papers.arxiv_2511_10970
