module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Vojtěch Kaluža, "Extending Bilipschitz Mappings between Separated Nets",
arXiv:2507.22007 (Annales Fennici Mathematici 51(1), 2026, 237-260,
DOI: 10.54330/afm.181562), https://arxiv.org/abs/2507.22007. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2507_22007.Defs

import Papers.arxiv_2507_22007.Gluing
import Papers.arxiv_2507_22007.InjectiveRounding
import Papers.arxiv_2507_22007.LatticePermutation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Channel Threading and Periodic-Hyperplane Equivalence for Bi-Lipschitz Extensions

This module formalizes Theorem `\label{thm:thread}` (`thread`) and Theorem
`\label{thm:bil_ext_equiv}` (`bil_ext_equiv_quant`, `bil_ext_equiv`) from Dymond and Kaluža
(*Extending Bilipschitz Mappings between Separated Nets*, `arXiv:2507.22007`).

1. **`thread`**: Given `2 ≤ d`, `1 ≤ H`, `1 ≤ L`, and an `(L, L)`-bi-Lipschitz map `f` on
   `(ℝ^{d-1} × {1/2, H + 1/2}) ∪ (ℤ^{d-1} × {1, …, H})` that equals the identity on
   `ℝ^{d-1} × {1/2, H + 1/2}` and sends `ℤ^{d-1} × {1, …, H}` into `ℝ^{d-1} × [1/2, H + 1/2]`,
   constructs a bijective `(d^(125d) L^(26d) H^(15d))`-bi-Lipschitz extension `F : ℝ^d → ℝ^d`
   fixing everything outside `ℝ^{d-1} × (1/2, H + 1/2)`. The proof combines `inj_rounding`,
   involutive lattice permutations via `specific_applied_permute`, and `simple_gluing`.
2. **`bil_ext_equiv_quant` and `bil_ext_equiv`**: Characterizes bi-Lipschitz extendability of a
   mapping `f : ℤ^d → ℝ^d` to `ℝ^d` (`d ≥ 2`) in terms of the existence of `T ≥ 1` and a global
   `M₂`-bi-Lipschitz map `G : ℝ^d → ℝ^d` whose amalgamation with `f` on `ℤ^d ∪ (ℝ^{d-1} × (Tℤ +
   1/2))` is `M₁`-bi-Lipschitz and respects each slab `ℝ^{d-1} × [(k - 1)T + 1/2, kT + 1/2]`,
   with quantitative distortion bound `d^(125d) M₁^(26d) M₂^(27d) T^(15d)`. (Both directions of
   `bil_ext_equiv` already imply `f` is bi-Lipschitz on `ℤ^d`, so the redundant standing
   hypothesis is omitted.)

## Main declarations

- `Papers.arxiv_2507_22007.thread`
- `Papers.arxiv_2507_22007.bil_ext_equiv_quant`
- `Papers.arxiv_2507_22007.bil_ext_equiv`

## Source correspondence

- `ddim_p.tex` (`arXiv:2507.22007`):
  - `\label{thm:thread}`: `thread`.
  - `\label{thm:bil_ext_equiv}`: `bil_ext_equiv_quant`, `bil_ext_equiv`.

## Formalization Notes

None.
-/

public section

open CoarseSpace (euclideanIntLattice)
open Filter Metric Set
open scoped NNReal

namespace Papers.arxiv_2507_22007

section AlgebraicBounds

private lemma thread_N_bounds {d H : ℕ} (hd : 2 ≤ d) (hH : 1 ≤ H) {L : ℝ≥0} (hL : 1 ≤ L) :
    let s : ℝ := 1 / (4 * (L : ℝ))
    let N : ℕ := Nat.floor
      (2 * (2 * Real.sqrt d * (4 * (L : ℝ))) ^ 3 * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
    (2 * Real.sqrt d / s) ^ 3 * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ N ∧
      1 ≤ N ∧ (N : ℝ) ≤ 2 ^ 10 * Real.sqrt d ^ 3 * (L : ℝ) ^ 3 * (H : ℝ) := by
  intro s N
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hH_ge : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hsqrt_ge : 1 ≤ Real.sqrt d := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ d)
  have hexp_nonneg : (0 : ℝ) ≤ (1 : ℝ) / ((d : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  have hexp_le_one : (1 : ℝ) / ((d : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hHrpow_ge : 1 ≤ (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
    Real.one_le_rpow hH_ge hexp_nonneg
  have hHrpow_le : (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤ (H : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH_ge hexp_le_one
  have hratio : 2 * Real.sqrt d / s = 2 * Real.sqrt d * (4 * (L : ℝ)) := by
    dsimp [s]
    field_simp
  have hratio_ge : 8 ≤ 2 * Real.sqrt d * (4 * (L : ℝ)) := by nlinarith
  have hcube_ge : (512 : ℝ) ≤ (2 * Real.sqrt d * (4 * (L : ℝ))) ^ 3 := by
    have h8 : (512 : ℝ) = 8 ^ 3 := by norm_num
    rw [h8]
    exact pow_le_pow_left₀ (by norm_num) hratio_ge 3
  set A : ℝ := (2 * Real.sqrt d * (4 * (L : ℝ))) ^ 3 * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1))
  have hA_ge : 512 ≤ A := by
    dsimp [A]
    nlinarith
  have hN_lt : 2 * A < (N : ℝ) + 1 := by
    have hfl : 2 * A = 2 * (2 * Real.sqrt d * (4 * (L : ℝ))) ^ 3 *
        (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
      dsimp [A]
      ring
    rw [hfl]
    exact Nat.lt_floor_add_one _
  have hA_le_N : A ≤ (N : ℝ) := by linarith
  have hN_ge1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hN_le_2A : (N : ℝ) ≤ 2 * A := by
    have hfl : 2 * A = 2 * (2 * Real.sqrt d * (4 * (L : ℝ))) ^ 3 *
        (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
      dsimp [A]
      ring
    rw [hfl]
    exact Nat.floor_le (by positivity)
  have hN_upper : (N : ℝ) ≤ 2 ^ 10 * Real.sqrt d ^ 3 * (L : ℝ) ^ 3 * (H : ℝ) := by
    have h2A_le : 2 * A ≤ 2 * (2 * Real.sqrt d * (4 * (L : ℝ))) ^ 3 * (H : ℝ) := by
      dsimp [A]
      have hnonneg : 0 ≤ 2 * (2 * Real.sqrt d * (4 * (L : ℝ))) ^ 3 := by positivity
      calc 2 * ((2 * Real.sqrt d * (4 * (L : ℝ))) ^ 3 *
              (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
          = 2 * (2 * Real.sqrt d * (4 * (L : ℝ))) ^ 3 *
              (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by ring
        _ ≤ 2 * (2 * Real.sqrt d * (4 * (L : ℝ))) ^ 3 * (H : ℝ) :=
            mul_le_mul_of_nonneg_left hHrpow_le hnonneg
    have hpow_eq : 2 * (2 * Real.sqrt d * (4 * (L : ℝ))) ^ 3 * (H : ℝ) =
        2 ^ 10 * Real.sqrt d ^ 3 * (L : ℝ) ^ 3 * (H : ℝ) := by ring
    linarith
  refine ⟨?_, hN_ge1, hN_upper⟩
  rw [hratio]
  exact hA_le_N

private lemma thread_T_bounds {L : ℝ≥0} (hL : 1 ≤ L) {H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N) :
    let T : ℕ := Nat.floor (2 ^ 9 * (L : ℝ) * (N : ℝ) ^ 2 * (H : ℝ) ^ 3)
    1 ≤ T ∧ 2 ^ 8 * (L : ℝ) * (N : ℝ) ^ 2 * (H : ℝ) ^ 3 + (H : ℝ) ≤ (T : ℝ) ∧
      (T : ℝ) ≤ 2 ^ 9 * (L : ℝ) * (N : ℝ) ^ 2 * (H : ℝ) ^ 3 := by
  intro T
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hH_ge : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set B : ℝ := 2 ^ 8 * (L : ℝ) * (N : ℝ) ^ 2 * (H : ℝ) ^ 3
  have hH2 : (H : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
  have hH3 : (H : ℝ) ≤ (H : ℝ) ^ 3 := by nlinarith
  have hLN2 : (1 : ℝ) ≤ (L : ℝ) * (N : ℝ) ^ 2 := by nlinarith
  have hB_ge : 256 * (H : ℝ) ≤ B := by
    dsimp [B]
    nlinarith
  have h2B_eq : 2 * B = 2 ^ 9 * (L : ℝ) * (N : ℝ) ^ 2 * (H : ℝ) ^ 3 := by
    dsimp [B]
    ring
  have hT_lt : 2 * B < (T : ℝ) + 1 := by
    rw [h2B_eq]
    exact Nat.lt_floor_add_one _
  have hB_add_H : B + (H : ℝ) ≤ (T : ℝ) := by linarith
  have hT_ge1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ (T : ℝ) := by linarith
    exact_mod_cast this
  have hT_le : (T : ℝ) ≤ 2 ^ 9 * (L : ℝ) * (N : ℝ) ^ 2 * (H : ℝ) ^ 3 :=
    Nat.floor_le (by positivity)
  exact ⟨hT_ge1, hB_add_H, hT_le⟩

private lemma thread_distortion_le {d H N T : ℕ} (hd : 2 ≤ d) (hH : 1 ≤ H) {L : ℝ≥0}
    (hL : 1 ≤ L) (hN_le : (N : ℝ) ≤ 2 ^ 10 * Real.sqrt d ^ 3 * (L : ℝ) ^ 3 * (H : ℝ))
    (hT_le : (T : ℝ) ≤ 2 ^ 9 * (L : ℝ) * (N : ℝ) ^ 2 * (H : ℝ) ^ 3) :
    (2 ^ 8 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2) *
        (2 ^ (6 * d + 10) * (N : ℝ) ^ (2 * d + 1) * (T : ℝ) ^ (2 * d)) ≤
      (d : ℝ) ^ (125 * d) * (L : ℝ) ^ (26 * d) * (H : ℝ) ^ (15 * d) := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hH_ge : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hsqrt_ge : 1 ≤ Real.sqrt d := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ d)
  have hT_pow : (T : ℝ) ^ (2 * d) ≤
      (2 : ℝ) ^ (18 * d) * (L : ℝ) ^ (2 * d) * (N : ℝ) ^ (4 * d) * (H : ℝ) ^ (6 * d) := by
    calc (T : ℝ) ^ (2 * d)
        ≤ (2 ^ 9 * (L : ℝ) * (N : ℝ) ^ 2 * (H : ℝ) ^ 3) ^ (2 * d) :=
          pow_le_pow_left₀ (Nat.cast_nonneg T) hT_le (2 * d)
      _ = ((2 : ℝ) ^ 9) ^ (2 * d) * (L : ℝ) ^ (2 * d) * ((N : ℝ) ^ 2) ^ (2 * d) *
            ((H : ℝ) ^ 3) ^ (2 * d) := by
          simp only [mul_pow]
      _ = (2 : ℝ) ^ (18 * d) * (L : ℝ) ^ (2 * d) * (N : ℝ) ^ (4 * d) * (H : ℝ) ^ (6 * d) := by
          simp only [← pow_mul]
          have h1 : 9 * (2 * d) = 18 * d := by omega
          have h2 : 2 * (2 * d) = 4 * d := by omega
          have h3 : 3 * (2 * d) = 6 * d := by omega
          rw [h1, h2, h3]
  have hstep1 :
      (2 ^ 8 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2) *
          (2 ^ (6 * d + 10) * (N : ℝ) ^ (2 * d + 1) * (T : ℝ) ^ (2 * d)) ≤
        (2 : ℝ) ^ (24 * d + 18) * (L : ℝ) ^ (2 * d) * (N : ℝ) ^ (6 * d + 3) *
          (H : ℝ) ^ (6 * d + 2) := by
    have hmul :
        (2 ^ 8 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2) *
            (2 ^ (6 * d + 10) * (N : ℝ) ^ (2 * d + 1) * (T : ℝ) ^ (2 * d)) ≤
          (2 ^ 8 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2) *
            (2 ^ (6 * d + 10) * (N : ℝ) ^ (2 * d + 1) *
              ((2 : ℝ) ^ (18 * d) * (L : ℝ) ^ (2 * d) * (N : ℝ) ^ (4 * d) *
                (H : ℝ) ^ (6 * d))) := by
      gcongr
    refine hmul.trans_eq ?_
    have h2 : (2 : ℝ) ^ (24 * d + 18) =
        (2 : ℝ) ^ 8 * (2 : ℝ) ^ (6 * d + 10) * (2 : ℝ) ^ (18 * d) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hN : (N : ℝ) ^ (6 * d + 3) =
        (N : ℝ) ^ 2 * (N : ℝ) ^ (2 * d + 1) * (N : ℝ) ^ (4 * d) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hH : (H : ℝ) ^ (6 * d + 2) = (H : ℝ) ^ 2 * (H : ℝ) ^ (6 * d) := by
      rw [← pow_add]
      congr 1; omega
    rw [h2, hN, hH]
    ring
  have hN_pow : (N : ℝ) ^ (6 * d + 3) ≤
      (2 : ℝ) ^ (60 * d + 30) * Real.sqrt d ^ (18 * d + 9) * (L : ℝ) ^ (18 * d + 9) *
        (H : ℝ) ^ (6 * d + 3) := by
    calc (N : ℝ) ^ (6 * d + 3)
        ≤ (2 ^ 10 * Real.sqrt d ^ 3 * (L : ℝ) ^ 3 * (H : ℝ)) ^ (6 * d + 3) :=
          pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le (6 * d + 3)
      _ = ((2 : ℝ) ^ 10) ^ (6 * d + 3) * (Real.sqrt d ^ 3) ^ (6 * d + 3) *
            ((L : ℝ) ^ 3) ^ (6 * d + 3) * (H : ℝ) ^ (6 * d + 3) := by
          simp only [mul_pow]
      _ = (2 : ℝ) ^ (60 * d + 30) * Real.sqrt d ^ (18 * d + 9) * (L : ℝ) ^ (18 * d + 9) *
            (H : ℝ) ^ (6 * d + 3) := by
          simp only [← pow_mul]
          have h1 : 10 * (6 * d + 3) = 60 * d + 30 := by omega
          have h2 : 3 * (6 * d + 3) = 18 * d + 9 := by omega
          rw [h1, h2]
  have hstep2 :
      (2 : ℝ) ^ (24 * d + 18) * (L : ℝ) ^ (2 * d) * (N : ℝ) ^ (6 * d + 3) *
          (H : ℝ) ^ (6 * d + 2) ≤
        (2 : ℝ) ^ (84 * d + 48) * Real.sqrt d ^ (18 * d + 9) * (L : ℝ) ^ (20 * d + 9) *
          (H : ℝ) ^ (12 * d + 5) := by
    have hmul :
        (2 : ℝ) ^ (24 * d + 18) * (L : ℝ) ^ (2 * d) * (N : ℝ) ^ (6 * d + 3) *
            (H : ℝ) ^ (6 * d + 2) ≤
          (2 : ℝ) ^ (24 * d + 18) * (L : ℝ) ^ (2 * d) *
            ((2 : ℝ) ^ (60 * d + 30) * Real.sqrt d ^ (18 * d + 9) * (L : ℝ) ^ (18 * d + 9) *
              (H : ℝ) ^ (6 * d + 3)) *
            (H : ℝ) ^ (6 * d + 2) := by
      gcongr
    refine hmul.trans_eq ?_
    have h2 : (2 : ℝ) ^ (84 * d + 48) = (2 : ℝ) ^ (24 * d + 18) * (2 : ℝ) ^ (60 * d + 30) := by
      rw [← pow_add]; congr 1; omega
    have hL_eq : (L : ℝ) ^ (20 * d + 9) = (L : ℝ) ^ (2 * d) * (L : ℝ) ^ (18 * d + 9) := by
      rw [← pow_add]; congr 1; omega
    have hH_eq : (H : ℝ) ^ (12 * d + 5) = (H : ℝ) ^ (6 * d + 3) * (H : ℝ) ^ (6 * d + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [h2, hL_eq, hH_eq]
    ring
  have h2_le : (2 : ℝ) ^ (84 * d + 48) ≤ (d : ℝ) ^ (108 * d) :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 84 * d + 48 ≤ 108 * d)).trans
      (pow_le_pow_left₀ (by norm_num) hd_ge (108 * d))
  have hsqrt_le : Real.sqrt d ^ (18 * d + 9) ≤ (d : ℝ) ^ (12 * d) := by
    have h1 : Real.sqrt d ^ (18 * d + 9) ≤ Real.sqrt d ^ (2 * (12 * d)) :=
      pow_le_pow_right₀ hsqrt_ge (by omega)
    have hsq : Real.sqrt d ^ (2 * (12 * d)) = (d : ℝ) ^ (12 * d) := by
      rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact h1.trans_eq hsq
  have hd_le : (2 : ℝ) ^ (84 * d + 48) * Real.sqrt d ^ (18 * d + 9) ≤ (d : ℝ) ^ (125 * d) := by
    have h1 : (2 : ℝ) ^ (84 * d + 48) * Real.sqrt d ^ (18 * d + 9) ≤
        (d : ℝ) ^ (108 * d) * (d : ℝ) ^ (12 * d) := by gcongr
    have h2 : (d : ℝ) ^ (108 * d) * (d : ℝ) ^ (12 * d) = (d : ℝ) ^ (120 * d) := by
      rw [← pow_add]; congr 1; omega
    have h3 : (d : ℝ) ^ (120 * d) ≤ (d : ℝ) ^ (125 * d) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    exact h1.trans (h2.trans_le h3)
  have hL_le : (L : ℝ) ^ (20 * d + 9) ≤ (L : ℝ) ^ (26 * d) :=
    pow_le_pow_right₀ hL_ge (by omega)
  have hH_le : (H : ℝ) ^ (12 * d + 5) ≤ (H : ℝ) ^ (15 * d) :=
    pow_le_pow_right₀ hH_ge (by omega)
  refine (hstep1.trans hstep2).trans ?_
  gcongr

end AlgebraicBounds

section Threading

private lemma horizSlice_mem_Icc_of_biLipschitzOn {d H : ℕ} (hd : 2 ≤ d)
    {L : ℝ≥0} (hL : 1 ≤ L) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_bi : BiLipschitzOnWith L L f
      (horizSlice (by omega : 0 < d) {1 / 2, (H : ℝ) + 1 / 2} ∪
        (euclideanIntLattice d ∩ horizSlice (by omega : 0 < d) (Set.Icc (1 : ℝ) H))))
    (hf_id : Set.EqOn f id (horizSlice (by omega : 0 < d) {1 / 2, (H : ℝ) + 1 / 2}))
    (hf_img : ∀ x ∈ euclideanIntLattice d ∩ horizSlice (by omega : 0 < d) (Set.Icc (1 : ℝ) H),
      lastCoord (by omega : 0 < d) (f x) ∈ Set.Icc (1 / 2 : ℝ) ((H : ℝ) + 1 / 2))
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ euclideanIntLattice d ∩ horizSlice (by omega : 0 < d) (Set.Icc (1 : ℝ) H)) :
    lastCoord (by omega : 0 < d) (f x) ∈
      Set.Icc (1 / 2 + 1 / (4 * (L : ℝ))) ((H : ℝ) + 1 / 2 - 1 / (4 * (L : ℝ))) := by
  have hd0 : 0 < d := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_pos hL)
  have hAnti := antilipschitzOnWith_iff_le_mul_dist.mp hf_bi.1
  have hx_mem : x ∈ horizSlice hd0 {1 / 2, (H : ℝ) + 1 / 2} ∪
      (euclideanIntLattice d ∩ horizSlice hd0 (Set.Icc (1 : ℝ) H)) := Or.inr hx
  have hx_last := hx.2
  simp only [mem_horizSlice_iff, Set.mem_Icc] at hx_last
  have hfx_last := hf_img x hx
  simp only [Set.mem_Icc] at hfx_last
  let z₁ : EuclideanSpace ℝ (Fin d) := pairLast hd0 (horizProj (f x)) (1 / 2)
  have hz₁_slice : z₁ ∈ horizSlice hd0 {1 / 2, (H : ℝ) + 1 / 2} := by
    simp [z₁, mem_horizSlice_iff]
  have hf_z₁ : f z₁ = z₁ := hf_id hz₁_slice
  have hdist_xz₁ : 1 / 2 ≤ dist x z₁ := by
    have h1 : 1 / 2 ≤ |lastCoord hd0 x - lastCoord hd0 z₁| := by
      simp only [z₁, lastCoord_pairLast]
      rw [abs_of_nonneg (by linarith [hx_last.1])]
      linarith [hx_last.1]
    exact h1.trans (abs_lastCoord_sub_le hd0 x z₁)
  have hdist_fx_z₁ : dist (f x) (f z₁) = lastCoord hd0 (f x) - 1 / 2 := by
    rw [hf_z₁]
    conv_lhs => lhs; rw [← pairLast_horizProj_lastCoord hd0 (f x)]
    rw [dist_pairLast_same_horiz, abs_of_nonneg (by linarith [hfx_last.1])]
  have hlo_mul : 1 / 2 ≤ (L : ℝ) * (lastCoord hd0 (f x) - 1 / 2) := by
    rw [← hdist_fx_z₁]
    exact hdist_xz₁.trans (hAnti x hx_mem z₁ (Or.inl hz₁_slice))
  have hlo : 1 / (4 * (L : ℝ)) ≤ lastCoord hd0 (f x) - 1 / 2 := by
    have hmul : (L : ℝ) * (1 / (4 * (L : ℝ))) ≤ (L : ℝ) * (lastCoord hd0 (f x) - 1 / 2) := by
      have hrew : (L : ℝ) * (1 / (4 * (L : ℝ))) = 1 / 4 := by field_simp
      linarith
    exact (mul_le_mul_iff_right₀ hL_pos).mp hmul
  let z₂ : EuclideanSpace ℝ (Fin d) := pairLast hd0 (horizProj (f x)) ((H : ℝ) + 1 / 2)
  have hz₂_slice : z₂ ∈ horizSlice hd0 {1 / 2, (H : ℝ) + 1 / 2} := by
    simp [z₂, mem_horizSlice_iff]
  have hf_z₂ : f z₂ = z₂ := hf_id hz₂_slice
  have hdist_xz₂ : 1 / 2 ≤ dist x z₂ := by
    have h1 : 1 / 2 ≤ |lastCoord hd0 x - lastCoord hd0 z₂| := by
      simp only [z₂, lastCoord_pairLast]
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hx_last.2])]
      linarith [hx_last.2]
    exact h1.trans (abs_lastCoord_sub_le hd0 x z₂)
  have hdist_fx_z₂ : dist (f x) (f z₂) = (H : ℝ) + 1 / 2 - lastCoord hd0 (f x) := by
    rw [hf_z₂]
    conv_lhs => lhs; rw [← pairLast_horizProj_lastCoord hd0 (f x)]
    rw [dist_pairLast_same_horiz, abs_sub_comm, abs_of_nonneg (by linarith [hfx_last.2])]
  have hhi_mul : 1 / 2 ≤ (L : ℝ) * ((H : ℝ) + 1 / 2 - lastCoord hd0 (f x)) := by
    rw [← hdist_fx_z₂]
    exact hdist_xz₂.trans (hAnti x hx_mem z₂ (Or.inl hz₂_slice))
  have hhi : 1 / (4 * (L : ℝ)) ≤ (H : ℝ) + 1 / 2 - lastCoord hd0 (f x) := by
    have hmul : (L : ℝ) * (1 / (4 * (L : ℝ))) ≤
        (L : ℝ) * ((H : ℝ) + 1 / 2 - lastCoord hd0 (f x)) := by
      have hrew : (L : ℝ) * (1 / (4 * (L : ℝ))) = 1 / 4 := by field_simp
      linarith
    exact (mul_le_mul_iff_right₀ hL_pos).mp hmul
  exact ⟨by linarith, by linarith⟩

private lemma involutive_extend_scaledIntLattice {d N T : ℕ} (hN : 1 ≤ N)
    (ξ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)))
    (hξ_img : ∀ u ∈ euclideanIntLattice (d - 1),
      ξ u ∈ scaledIntLattice (d - 1) N \ euclideanIntLattice (d - 1))
    (hξ_inj : (euclideanIntLattice (d - 1)).InjOn ξ)
    (hξ_dist : ∀ u ∈ euclideanIntLattice (d - 1), dist (ξ u) u ≤ (T : ℝ)) :
    ∃ σ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)),
      Function.Involutive σ ∧
      (∀ u ∈ euclideanIntLattice (d - 1), σ u = ξ u) ∧
      Set.BijOn σ (scaledIntLattice (d - 1) N) (scaledIntLattice (d - 1) N) ∧
      ∀ u ∈ scaledIntLattice (d - 1) N, dist (σ u) u ≤ (T : ℝ) := by
  classical
  let σ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) := fun u ↦
    if u ∈ euclideanIntLattice (d - 1) then ξ u
    else if h : ∃ v ∈ euclideanIntLattice (d - 1), ξ v = u then h.choose else u
  have hσ_int : ∀ u ∈ euclideanIntLattice (d - 1), σ u = ξ u := fun u hu ↦ by
    dsimp only [σ]
    split_ifs
    rfl
  have hσ_mem : ∀ {u}, u ∉ euclideanIntLattice (d - 1) →
      ∀ hex : ∃ v ∈ euclideanIntLattice (d - 1), ξ v = u, σ u = hex.choose := by
    intro u hu hex
    dsimp only [σ]
    split_ifs
    rfl
  have hσ_out : ∀ {u}, u ∉ euclideanIntLattice (d - 1) →
      ¬ (∃ v ∈ euclideanIntLattice (d - 1), ξ v = u) → σ u = u := by
    intro u hu hnot
    dsimp only [σ]
    split_ifs
    rfl
  have hσ_inv : Function.Involutive σ := by
    intro u
    by_cases hu : u ∈ euclideanIntLattice (d - 1)
    · have hξu := hξ_img u hu
      have hex : ∃ v ∈ euclideanIntLattice (d - 1), ξ v = ξ u := ⟨u, hu, rfl⟩
      have hspec := hex.choose_spec
      have hchoose : hex.choose = u := hξ_inj hspec.1 hu hspec.2
      rw [hσ_int u hu, hσ_mem hξu.2 hex, hchoose]
    · by_cases hex : ∃ v ∈ euclideanIntLattice (d - 1), ξ v = u
      · have hv := hex.choose_spec
        rw [hσ_mem hu hex, hσ_int _ hv.1, hv.2]
      · rw [hσ_out hu hex, hσ_out hu hex]
  have hσ_maps : Set.MapsTo σ (scaledIntLattice (d - 1) N) (scaledIntLattice (d - 1) N) := by
    intro u hu
    by_cases hu_int : u ∈ euclideanIntLattice (d - 1)
    · rw [hσ_int u hu_int]
      exact (hξ_img u hu_int).1
    · by_cases hex : ∃ v ∈ euclideanIntLattice (d - 1), ξ v = u
      · rw [hσ_mem hu_int hex]
        exact intLattice_subset_scaledIntLattice hN hex.choose_spec.1
      · rwa [hσ_out hu_int hex]
  have hσ_bij : Set.BijOn σ (scaledIntLattice (d - 1) N) (scaledIntLattice (d - 1) N) :=
    ⟨hσ_maps,
      fun u hu v hv heq ↦ by simpa only [hσ_inv u, hσ_inv v] using congrArg σ heq,
      fun y hy ↦ ⟨σ y, hσ_maps hy, hσ_inv y⟩⟩
  have hσ_dist : ∀ u ∈ scaledIntLattice (d - 1) N, dist (σ u) u ≤ (T : ℝ) := by
    intro u _
    by_cases hu_int : u ∈ euclideanIntLattice (d - 1)
    · rw [hσ_int u hu_int]
      exact hξ_dist u hu_int
    · by_cases hex : ∃ v ∈ euclideanIntLattice (d - 1), ξ v = u
      · have hv := hex.choose_spec
        have hdist_eq : dist (σ u) u = dist (ξ hex.choose) hex.choose := by
          rw [hσ_mem hu_int hex, dist_comm, hv.2]
        rw [hdist_eq]
        exact hξ_dist _ hv.1
      · rw [hσ_out hu_int hex, dist_self]
        exact Nat.cast_nonneg T
  exact ⟨σ, hσ_inv, hσ_int, hσ_bij, hσ_dist⟩

private lemma image_eq_of_bijective_eqOn_compl {α : Type*} {f : α → α} {s : Set α}
    (hf : Function.Bijective f) (hfix : ∀ x, x ∉ s → f x = x) : f '' s = s := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    by_contra hnot
    exact hnot ((hf.injective (hfix (f x) hnot)).symm ▸ hx)
  · obtain ⟨x, rfl⟩ := hf.surjective y
    refine ⟨x, ?_, rfl⟩
    by_contra hx
    rw [hfix x hx] at hy
    exact hx hy

/-- Channel threading theorem: given `2 ≤ d`, `1 ≤ H`, `1 ≤ L`, and an
`(L, L)`-bi-Lipschitz map `f` on `(ℝ^{d-1} × {1/2, H + 1/2}) ∪ (ℤ^{d-1} × {1, …, H})` that is the
identity on `ℝ^{d-1} × {1/2, H + 1/2}` and sends `ℤ^{d-1} × {1, …, H}` into
`ℝ^{d-1} × [1/2, H + 1/2]`, there exists a bijective
`((d : ℝ)^(125*d) * (L : ℝ)^(26*d) * (H : ℝ)^(15*d))`-bi-Lipschitz extension `F : ℝ^d → ℝ^d`
that equals the identity outside `ℝ^{d-1} × (1/2, H + 1/2)`. -/
theorem thread {d H : ℕ} (hd : 2 ≤ d) (hH : 1 ≤ H) {L : ℝ≥0} (hL : 1 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_bi : BiLipschitzOnWith L L f
      (horizSlice (by omega : 0 < d) {1 / 2, (H : ℝ) + 1 / 2} ∪
        (euclideanIntLattice d ∩ horizSlice (by omega : 0 < d) (Set.Icc (1 : ℝ) H))))
    (hf_id : Set.EqOn f id (horizSlice (by omega : 0 < d) {1 / 2, (H : ℝ) + 1 / 2}))
    (hf_img : ∀ x ∈ euclideanIntLattice d ∩ horizSlice (by omega : 0 < d) (Set.Icc (1 : ℝ) H),
      lastCoord (by omega : 0 < d) (f x) ∈ Set.Icc (1 / 2 : ℝ) ((H : ℝ) + 1 / 2)) :
    ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith
        (Real.toNNReal ((d : ℝ) ^ (125 * d) * (L : ℝ) ^ (26 * d) * (H : ℝ) ^ (15 * d)))
        (Real.toNNReal ((d : ℝ) ^ (125 * d) * (L : ℝ) ^ (26 * d) * (H : ℝ) ^ (15 * d))) F ∧
      Function.Bijective F ∧
      Set.EqOn F f
        (horizSlice (by omega : 0 < d) {1 / 2, (H : ℝ) + 1 / 2} ∪
          (euclideanIntLattice d ∩ horizSlice (by omega : 0 < d) (Set.Icc (1 : ℝ) H))) ∧
      (∀ x, lastCoord (by omega : 0 < d) x ∉ Set.Ioo (1 / 2 : ℝ) ((H : ℝ) + 1 / 2) →
        F x = x) := by
  classical
  have hd0 : 0 < d := by omega
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hH_ge : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  let B : Set (EuclideanSpace ℝ (Fin d)) := horizSlice hd0 {1 / 2, (H : ℝ) + 1 / 2}
  let D : Set (EuclideanSpace ℝ (Fin d)) :=
    euclideanIntLattice d ∩ horizSlice hd0 (Set.Icc (1 : ℝ) H)
  let s : ℝ := 1 / (4 * (L : ℝ))
  have hs_pos : 0 < s := by positivity
  have hs_le : s ≤ 1 / 4 := by
    dsimp [s]
    have h4L : (4 : ℝ) ≤ 4 * (L : ℝ) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h4L
  let N : ℕ := Nat.floor
    (2 * (2 * Real.sqrt d * (4 * (L : ℝ))) ^ 3 * (H : ℝ) ^ ((1 : ℝ) / ((d : ℝ) - 1)))
  obtain ⟨hN_inj, hN_ge1, hN_le⟩ := thread_N_bounds hd hH hL
  let X : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ f '' (euclideanIntLattice d ∩ horizSlice hd0 {(m : ℝ)})
  have hX_sub : ∀ m ∈ Set.Icc 1 H,
      X m ⊆ horizSlice hd0 (Set.Icc (1 / 2 + s) ((H : ℝ) + 1 / 2 - s)) := by
    rintro m hm _ ⟨x, hx, rfl⟩
    have hxD : x ∈ D := ⟨hx.1, by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hmH : (m : ℝ) ≤ (H : ℝ) := by exact_mod_cast hm.2
      have hlast : lastCoord hd0 x = (m : ℝ) := hx.2
      simp only [mem_horizSlice_iff, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩⟩
    exact horizSlice_mem_Icc_of_biLipschitzOn hd hL hf_bi hf_id hf_img hxD
  have hX_disj : Set.Pairwise (Set.Icc 1 H) fun m₁ m₂ ↦ Disjoint (X m₁) (X m₂) := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hfx⟩
    have hx₁D : x₁ ∈ D := ⟨hx₁.1, by
      have hlast : lastCoord hd0 x₁ = (m₁ : ℝ) := hx₁.2
      simp only [mem_horizSlice_iff, Set.mem_Icc, hlast]
      exact ⟨by exact_mod_cast hm₁.1, by exact_mod_cast hm₁.2⟩⟩
    have hx₂D : x₂ ∈ D := ⟨hx₂.1, by
      have hlast : lastCoord hd0 x₂ = (m₂ : ℝ) := hx₂.2
      simp only [mem_horizSlice_iff, Set.mem_Icc, hlast]
      exact ⟨by exact_mod_cast hm₂.1, by exact_mod_cast hm₂.2⟩⟩
    have hx_eq : x₂ = x₁ := hf_bi.injOn (Or.inr hx₂D) (Or.inr hx₁D) hfx
    have hm_real : (m₁ : ℝ) = (m₂ : ℝ) := by
      have h1 : lastCoord hd0 x₁ = (m₁ : ℝ) := hx₁.2
      have h2 : lastCoord hd0 x₂ = (m₂ : ℝ) := hx₂.2
      rw [← h1, ← h2, hx_eq]
    exact hne (Nat.cast_injective hm_real)
  have hX_iUnion_sub : (⋃ m ∈ Set.Icc 1 H, X m) ⊆ f '' D := by
    rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨hm, rfl⟩, x, hx, rfl⟩
    refine ⟨x, ⟨hx.1, ?_⟩, rfl⟩
    have hlast : lastCoord hd0 x = (m : ℝ) := hx.2
    simp only [mem_horizSlice_iff, Set.mem_Icc, hlast]
    exact ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
  have hX_sep : Metric.IsSeparatedBy s (⋃ m ∈ Set.Icc 1 H, X m) := by
    intro y₁ hy₁ y₂ hy₂ hy_ne
    obtain ⟨x₁, hx₁D, rfl⟩ := hX_iUnion_sub hy₁
    obtain ⟨x₂, hx₂D, rfl⟩ := hX_iUnion_sub hy₂
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hy_ne (congrArg f h)
    have h1_dist : 1 ≤ dist x₁ x₂ := isSeparatedBy_one_intLattice d hx₁D.1 hx₂D.1 hx_ne
    have hanti : dist x₁ x₂ ≤ (L : ℝ) * dist (f x₁) (f x₂) :=
      antilipschitzOnWith_iff_le_mul_dist.mp hf_bi.1 x₁ (Or.inr hx₁D) x₂ (Or.inr hx₂D)
    have hmul : (L : ℝ) * s ≤ (L : ℝ) * dist (f x₁) (f x₂) := by
      have hLs : (L : ℝ) * s = 1 / 4 := by dsimp [s]; field_simp
      linarith
    exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < L)).mp hmul
  obtain ⟨Ψ, hΨ_bi, hΨ_bij, hΨ_fix, hΨ_img, -⟩ :=
    inj_rounding hd hH hs_pos hs_le hN_inj hX_sub hX_disj hX_sep
  let C_Ψ : ℝ≥0 := Real.toNNReal (2 ^ 8 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2)
  let T : ℕ := Nat.floor (2 ^ 9 * (L : ℝ) * (N : ℝ) ^ 2 * (H : ℝ) ^ 3)
  obtain ⟨hT_ge1, hT_ge, hT_le⟩ := thread_T_bounds hL hH hN_ge1
  let ξ : ℕ → EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun m u ↦ horizProj (Ψ (f (pairLast hd0 u (m : ℝ))))
  have hξ_mem_D : ∀ {m : ℕ}, m ∈ Set.Icc 1 H → ∀ {u : EuclideanSpace ℝ (Fin (d - 1))},
      u ∈ euclideanIntLattice (d - 1) → pairLast hd0 u (m : ℝ) ∈ D := by
    intro m hm u hu
    refine ⟨(pairLast_mem_intLattice_iff hd0 u (m : ℝ)).mpr ⟨hu, m, rfl⟩, ?_⟩
    simp only [mem_horizSlice_iff, lastCoord_pairLast, Set.mem_Icc]
    exact ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
  have hξ_eq : ∀ {m : ℕ}, m ∈ Set.Icc 1 H → ∀ {u : EuclideanSpace ℝ (Fin (d - 1))},
      u ∈ euclideanIntLattice (d - 1) →
      Ψ (f (pairLast hd0 u (m : ℝ))) = pairLast hd0 (ξ m u) (m : ℝ) := by
    intro m hm u hu
    have hfx : f (pairLast hd0 u (m : ℝ)) ∈ X m :=
      ⟨pairLast hd0 u (m : ℝ),
        ⟨(pairLast_mem_intLattice_iff hd0 u (m : ℝ)).mpr ⟨hu, m, rfl⟩,
          by simp [mem_horizSlice_iff]⟩,
        rfl⟩
    have hlast : lastCoord hd0 (Ψ (f (pairLast hd0 u (m : ℝ)))) = (m : ℝ) :=
      (hΨ_img m hm _ hfx).2
    conv_lhs => rw [← pairLast_horizProj_lastCoord hd0 (Ψ (f (pairLast hd0 u (m : ℝ))))]
    rw [hlast]
  have hξ_img : ∀ m ∈ Set.Icc 1 H, ∀ u ∈ euclideanIntLattice (d - 1),
      ξ m u ∈ scaledIntLattice (d - 1) N \ euclideanIntLattice (d - 1) := by
    intro m hm u hu
    have hfx : f (pairLast hd0 u (m : ℝ)) ∈ X m :=
      ⟨pairLast hd0 u (m : ℝ),
        ⟨(pairLast_mem_intLattice_iff hd0 u (m : ℝ)).mpr ⟨hu, m, rfl⟩,
          by simp [mem_horizSlice_iff]⟩,
        rfl⟩
    exact (hΨ_img m hm _ hfx).1
  have hξ_inj : ∀ m ∈ Set.Icc 1 H, (euclideanIntLattice (d - 1)).InjOn (ξ m) := by
    intro m hm u₁ hu₁ u₂ hu₂ heq
    have hΨeq : Ψ (f (pairLast hd0 u₁ (m : ℝ))) = Ψ (f (pairLast hd0 u₂ (m : ℝ))) := by
      rw [hξ_eq hm hu₁, hξ_eq hm hu₂, heq]
    have hfeq : f (pairLast hd0 u₁ (m : ℝ)) = f (pairLast hd0 u₂ (m : ℝ)) :=
      hΨ_bij.injective hΨeq
    have hpeq : pairLast hd0 u₁ (m : ℝ) = pairLast hd0 u₂ (m : ℝ) :=
      hf_bi.injOn (Or.inr (hξ_mem_D hm hu₁)) (Or.inr (hξ_mem_D hm hu₂)) hfeq
    exact ((pairLast_inj hd0).mp hpeq).1
  have hξ_dist :
      ∀ m ∈ Set.Icc 1 H, ∀ u ∈ euclideanIntLattice (d - 1), dist (ξ m u) u ≤ (T : ℝ) := by
    intro m hm u hu
    let x := pairLast hd0 u (m : ℝ)
    let x₀ := pairLast hd0 u (1 / 2 : ℝ)
    have hx₀_B : x₀ ∈ B := by simp [B, x₀, mem_horizSlice_iff]
    have hfx₀ : f x₀ = x₀ := hf_id hx₀_B
    have hΨx₀ : Ψ x₀ = x₀ := hΨ_fix x₀ (by simp [x₀])
    have hdist_x_x₀ : dist x x₀ ≤ (H : ℝ) := by
      dsimp [x, x₀]
      rw [dist_pairLast_same_horiz, abs_of_nonneg (by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        linarith)]
      have hmH : (m : ℝ) ≤ (H : ℝ) := by exact_mod_cast hm.2
      linarith
    have hdist_Ψ : dist (Ψ (f x)) (Ψ (f x₀)) ≤ (C_Ψ : ℝ) * ((L : ℝ) * (H : ℝ)) := by
      have h1 : dist (Ψ (f x)) (Ψ (f x₀)) ≤ (C_Ψ : ℝ) * dist (f x) (f x₀) :=
        hΨ_bi.2.dist_le_mul (f x) (f x₀)
      have h2 : dist (f x) (f x₀) ≤ (L : ℝ) * dist x x₀ :=
        hf_bi.2.dist_le_mul x (Or.inr (hξ_mem_D hm hu)) x₀ (Or.inl hx₀_B)
      calc dist (Ψ (f x)) (Ψ (f x₀))
          ≤ (C_Ψ : ℝ) * dist (f x) (f x₀) := h1
        _ ≤ (C_Ψ : ℝ) * ((L : ℝ) * dist x x₀) :=
          mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _)
        _ ≤ (C_Ψ : ℝ) * ((L : ℝ) * (H : ℝ)) := by gcongr
    have hΨ_coe : (C_Ψ : ℝ) = 2 ^ 8 * (N : ℝ) ^ 2 * (H : ℝ) ^ 2 :=
      Real.coe_toNNReal _ (by positivity)
    have hξ_d : dist (ξ m u) u = dist (Ψ (f x)) x := by
      conv_lhs => rw [← dist_pairLast_same_last hd0 (ξ m u) u (m : ℝ), ← hξ_eq hm hu]
    rw [hξ_d]
    have htri : dist (Ψ (f x)) x ≤ dist (Ψ (f x)) (Ψ (f x₀)) + dist x₀ x := by
      have h1 : dist (Ψ (f x)) x ≤ dist (Ψ (f x)) (Ψ (f x₀)) + dist (Ψ (f x₀)) x :=
        dist_triangle _ _ _
      have h2 : dist (Ψ (f x₀)) x = dist x₀ x := by rw [hfx₀, hΨx₀]
      linarith
    have hdist_x₀_x : dist x₀ x ≤ (H : ℝ) := dist_comm x₀ x ▸ hdist_x_x₀
    have hT_ge' : 2 ^ 8 * (L : ℝ) * (N : ℝ) ^ 2 * (H : ℝ) ^ 3 + (H : ℝ) ≤ (T : ℝ) := hT_ge
    have hprod :
        (C_Ψ : ℝ) * ((L : ℝ) * (H : ℝ)) = 2 ^ 8 * (L : ℝ) * (N : ℝ) ^ 2 * (H : ℝ) ^ 3 := by
      rw [hΨ_coe]; ring
    linarith
  have hσ_ex : ∀ m : {m : ℕ // m ∈ Set.Icc 1 H},
      ∃ σ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)),
        Function.Involutive σ ∧
        (∀ u ∈ euclideanIntLattice (d - 1), σ u = ξ m.1 u) ∧
        Set.BijOn σ (scaledIntLattice (d - 1) N) (scaledIntLattice (d - 1) N) ∧
        ∀ u ∈ scaledIntLattice (d - 1) N, dist (σ u) u ≤ (T : ℝ) :=
    fun m ↦ involutive_extend_scaledIntLattice hN_ge1 (ξ m.1) (hξ_img m.1 m.2)
      (hξ_inj m.1 m.2) (hξ_dist m.1 m.2)
  choose σ hσ_inv hσ_int hσ_bij hσ_dist using hσ_ex
  let I := {m : ℕ // m ∈ Set.Icc 1 H}
  let C_Υ : ℝ≥0 :=
    Real.toNNReal (2 ^ (6 * d + 10) * (N : ℝ) ^ (2 * d + 1) * (T : ℝ) ^ (2 * d))
  have hΥm_ex : ∀ m : I, ∃ Υm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith C_Υ C_Υ Υm ∧
      Function.Bijective Υm ∧
      (∀ x, lastCoord hd0 x ∉ Set.Ioo ((m.1 : ℝ) - 1 / 2) ((m.1 : ℝ) + 1 / 2) → Υm x = x) ∧
      Υm '' horizSlice hd0 (Set.Icc ((m.1 : ℝ) - 1 / 2) ((m.1 : ℝ) + 1 / 2)) =
        horizSlice hd0 (Set.Icc ((m.1 : ℝ) - 1 / 2) ((m.1 : ℝ) + 1 / 2)) ∧
      (∀ u ∈ scaledIntLattice (d - 1) N,
        Υm (pairLast hd0 u (m.1 : ℝ)) = pairLast hd0 (σ m u) (m.1 : ℝ)) :=
    fun m ↦ specific_applied_permute hd hT_ge1 hN_ge1 (m.1 : ℝ) (σ m) (hσ_bij m) (hσ_dist m)
  choose Υm hΥm_bi hΥm_bij hΥm_fix hΥm_img hΥm_lat using hΥm_ex
  let A : I → Set (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ horizSlice hd0 (Set.Ioo ((m.1 : ℝ) - 1 / 2) ((m.1 : ℝ) + 1 / 2))
  have hA_open : ∀ m : I, IsOpen (A m) := fun _ ↦ isOpen_horizSlice hd0 isOpen_Ioo
  have hA_disj : Pairwise fun m₁ m₂ : I ↦ Disjoint (A m₁) (A m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hmne : m₁.1 ≠ m₂.1 := fun h ↦ hne (Subtype.ext h)
    rcases Nat.lt_or_gt_of_ne hmne with hlt | hlt
    · have h12 : (m₁.1 : ℝ) + 1 ≤ (m₂.1 : ℝ) := by exact_mod_cast hlt
      linarith [hx₁.2, hx₂.1]
    · have h21 : (m₂.1 : ℝ) + 1 ≤ (m₁.1 : ℝ) := by exact_mod_cast hlt
      linarith [hx₂.2, hx₁.1]
  have hA_cl : ∀ m : I,
      closure (A m) = horizSlice hd0 (Set.Icc ((m.1 : ℝ) - 1 / 2) ((m.1 : ℝ) + 1 / 2)) :=
    fun m ↦ closure_horizSlice_Ioo hd0 (by linarith)
  let Υ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ if h : ∃ m : I, x ∈ A m then Υm h.choose x else x
  have hC_Υ_ge1 : 1 ≤ C_Υ := by
    have h1 : (1 : ℝ) ≤ 2 ^ (6 * d + 10) * (N : ℝ) ^ (2 * d + 1) * (T : ℝ) ^ (2 * d) := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * d + 10) := one_le_pow₀ (by norm_num)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_ge1
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT_ge1
      have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ (2 * d + 1) := one_le_pow₀ hN1
      have hTpow : (1 : ℝ) ≤ (T : ℝ) ^ (2 * d) := one_le_pow₀ hT1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 hNpow) hTpow
    change (1 : ℝ≥0) ≤ Real.toNNReal _
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal h1
  have hΥ_compl_eq : (⋃ m : I, A m)ᶜ.EqOn Υ id := by
    intro x hx
    have hnot : ¬ ∃ m : I, x ∈ A m := by simpa only [Set.mem_compl_iff, Set.mem_iUnion] using hx
    simp [Υ, hnot]
  have hΥ_compl_bi : BiLipschitzOnWith C_Υ C_Υ Υ (⋃ m : I, A m)ᶜ :=
    (BiLipschitzOnWith.id.mono_consts hC_Υ_ge1 hC_Υ_ge1).congr hΥ_compl_eq.symm
  have hΥ_compl_img : Υ '' (⋃ m : I, A m)ᶜ = (⋃ m : I, A m)ᶜ := by
    simpa using hΥ_compl_eq.image_eq
  have hΥ_piece_eq : ∀ m : I, (closure (A m)).EqOn Υ (Υm m) := by
    intro m x hx
    rw [hA_cl m] at hx
    by_cases hxm : x ∈ A m
    · have hex : ∃ m' : I, x ∈ A m' := ⟨m, hxm⟩
      dsimp only [Υ]
      split_ifs
      have hch : hex.choose = m := by
        by_contra hne
        exact Set.disjoint_left.mp (hA_disj hne) hex.choose_spec hxm
      rw [hch]
    · have hnot : ¬ ∃ m' : I, x ∈ A m' := by
        rintro ⟨m', hxm'⟩
        by_cases heqm : m' = m
        · exact hxm (heqm ▸ hxm')
        · have hmne : m'.1 ≠ m.1 := fun h ↦ heqm (Subtype.ext h)
          rcases Nat.lt_or_gt_of_ne hmne with hlt | hlt
          · have h12 : (m'.1 : ℝ) + 1 ≤ (m.1 : ℝ) := by exact_mod_cast hlt
            linarith [hxm'.2, hx.1]
          · have h21 : (m.1 : ℝ) + 1 ≤ (m'.1 : ℝ) := by exact_mod_cast hlt
            linarith [hx.2, hxm'.1]
      dsimp only [Υ]
      split_ifs
      exact (hΥm_fix m x hxm).symm
  have hΥ_piece_bi : ∀ m : I, BiLipschitzOnWith C_Υ C_Υ Υ (closure (A m)) :=
    fun m ↦ (hΥm_bi m).biLipschitzOnWith.congr (hΥ_piece_eq m).symm
  have hΥ_piece_img : ∀ m : I, Υ '' closure (A m) = closure (A m) := by
    intro m
    rw [(hΥ_piece_eq m).image_eq, hA_cl m]
    exact hΥm_img m
  have hΥ_bi : BiLipschitzWith C_Υ C_Υ Υ :=
    simple_gluing hA_open hA_disj hΥ_compl_bi hΥ_compl_img hΥ_piece_bi hΥ_piece_img
  have hΥ_outside : ∀ x, lastCoord hd0 x ∉ Set.Ioo (1 / 2 : ℝ) ((H : ℝ) + 1 / 2) → Υ x = x := by
    intro x hx
    have hnot : ¬ ∃ m : I, x ∈ A m := by
      rintro ⟨m, hxm⟩
      have hm1 : (1 : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast m.2.1
      have hmH : (m.1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast m.2.2
      exact hx ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
    simp [Υ, hnot]
  let eΨ := biLipschitzWith_toEquivEuclidean hΨ_bi
  let eΥ := biLipschitzWith_toEquivEuclidean hΥ_bi
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := eΨ.symm ∘ eΥ.symm
  refine ⟨F, ?_, eΨ.symm.bijective.comp eΥ.symm.bijective, ?_, ?_⟩
  · have hF_bi : BiLipschitzWith (C_Υ * C_Ψ) (C_Ψ * C_Υ) F :=
      (biLipschitzWith_symm_euclidean hΨ_bi).comp (biLipschitzWith_symm_euclidean hΥ_bi)
    have hC_prod : C_Ψ * C_Υ ≤
        Real.toNNReal ((d : ℝ) ^ (125 * d) * (L : ℝ) ^ (26 * d) * (H : ℝ) ^ (15 * d)) := by
      dsimp [C_Ψ, C_Υ]
      rw [← Real.toNNReal_mul (by positivity)]
      exact Real.toNNReal_le_toNNReal (thread_distortion_le hd hH hL hN_le hT_le)
    exact hF_bi.mono (mul_comm C_Ψ C_Υ ▸ hC_prod) hC_prod
  · rintro x (hxB | hxD)
    · have hnot : lastCoord hd0 x ∉ Set.Ioo (1 / 2 : ℝ) ((H : ℝ) + 1 / 2) := by
        simp only [mem_horizSlice_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hxB
        rcases hxB with h | h <;> rw [h] <;> simp
      have heΥx : eΥ.symm x = x := eΥ.symm_apply_eq.mpr (hΥ_outside x hnot).symm
      have heΨx : eΨ.symm x = x := eΨ.symm_apply_eq.mpr (hΨ_fix x hnot).symm
      calc F x = eΨ.symm (eΥ.symm x) := rfl
        _ = x := by rw [heΥx, heΨx]
        _ = f x := (hf_id hxB).symm
    · have hx_last : lastCoord hd0 x ∈ Set.Icc (1 : ℝ) H := hxD.2
      obtain ⟨k, hk⟩ := hxD.1 ⟨d - 1, Nat.sub_lt hd0 Nat.zero_lt_one⟩
      have hk_last : lastCoord hd0 x = (k : ℝ) := hk
      have hk_ge1 : 1 ≤ k := by exact_mod_cast hk_last ▸ hx_last.1
      have hk_leH : k ≤ (H : ℤ) := by exact_mod_cast hk_last ▸ hx_last.2
      let m : ℕ := k.toNat
      have hm_eq : (m : ℝ) = lastCoord hd0 x := by
        have h1 : (m : ℤ) = k := Int.toNat_of_nonneg (by omega)
        calc (m : ℝ) = ((m : ℤ) : ℝ) := rfl
          _ = (k : ℝ) := by rw [h1]
          _ = lastCoord hd0 x := hk_last.symm
      have hm_mem : m ∈ Set.Icc 1 H := ⟨by omega, by omega⟩
      let u : EuclideanSpace ℝ (Fin (d - 1)) := horizProj x
      have hu_int : u ∈ euclideanIntLattice (d - 1) := by
        have hx_pair : pairLast hd0 u (m : ℝ) ∈ euclideanIntLattice d := by
          simpa only [u, hm_eq, pairLast_horizProj_lastCoord] using hxD.1
        exact ((pairLast_mem_intLattice_iff hd0 u (m : ℝ)).mp hx_pair).1
      have hx_eq : x = pairLast hd0 u (m : ℝ) := by
        rw [hm_eq]
        exact (pairLast_horizProj_lastCoord hd0 x).symm
      have hΨ_pt : Ψ (f x) = pairLast hd0 (ξ m u) (m : ℝ) := by
        rw [hx_eq]
        exact hξ_eq hm_mem hu_int
      have hξ_scaled : ξ m u ∈ scaledIntLattice (d - 1) N := (hξ_img m hm_mem u hu_int).1
      have hΥ_pt : Υ (pairLast hd0 (ξ m u) (m : ℝ)) =
          pairLast hd0 (σ ⟨m, hm_mem⟩ (ξ m u)) (m : ℝ) := by
        have hAm : pairLast hd0 (ξ m u) (m : ℝ) ∈ A ⟨m, hm_mem⟩ := by
          simp only [A, mem_horizSlice_iff, lastCoord_pairLast, Set.mem_Ioo]
          constructor <;> linarith
        have hex : ∃ m' : I, pairLast hd0 (ξ m u) (m : ℝ) ∈ A m' := ⟨⟨m, hm_mem⟩, hAm⟩
        have hch : hex.choose = ⟨m, hm_mem⟩ := by
          by_contra hne
          exact Set.disjoint_left.mp (hA_disj hne) hex.choose_spec hAm
        simp only [Υ, hex, ↓reduceDIte, hch]
        exact hΥm_lat ⟨m, hm_mem⟩ (ξ m u) hξ_scaled
      have hσ_back : σ ⟨m, hm_mem⟩ (ξ m u) = u := by
        rw [← hσ_int ⟨m, hm_mem⟩ u hu_int]
        exact hσ_inv ⟨m, hm_mem⟩ u
      have hΘ_pt : eΥ (eΨ (f x)) = x := by
        change Υ (Ψ (f x)) = x
        rw [hΨ_pt, hΥ_pt, hσ_back, ← hx_eq]
      have heΥ_pt : eΥ.symm x = eΨ (f x) := eΥ.symm_apply_eq.mpr hΘ_pt.symm
      calc F x = eΨ.symm (eΥ.symm x) := rfl
        _ = eΨ.symm (eΨ (f x)) := by rw [heΥ_pt]
        _ = f x := eΨ.symm_apply_apply (f x)
  · intro x hx
    have heΥx : eΥ.symm x = x := eΥ.symm_apply_eq.mpr (hΥ_outside x hx).symm
    have heΨx : eΨ.symm x = x := eΨ.symm_apply_eq.mpr (hΨ_fix x hx).symm
    calc F x = eΨ.symm (eΥ.symm x) := rfl
      _ = x := by rw [heΥx, heΨx]

end Threading

section BilipschitzEquivalence

private lemma one_le_of_biLipschitzOn_intLattice {d : ℕ} (hd : 0 < d) {M : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : euclideanIntLattice d ⊆ s) (hg : BiLipschitzOnWith M M g s) : 1 ≤ M := by
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (0 : ℝ))
  let x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hne : x₀ ≠ x₁ := by
    intro h
    have h0 : x₀ ⟨0, hd⟩ = x₁ ⟨0, hd⟩ := congrArg (fun x ↦ x ⟨0, hd⟩) h
    simp [x₀, x₁] at h0
  have hpos : 0 < dist x₀ x₁ := dist_pos.mpr hne
  have hbd := biLipschitzOnWith_iff_dist.mp hg x₀ (hsub (fun _ ↦ ⟨0, by simp [x₀]⟩))
    x₁ (hsub (fun _ ↦ ⟨1, by simp [x₁]⟩))
  have hsq : dist x₀ x₁ ≤ (M : ℝ) ^ 2 * dist x₀ x₁ := by
    have h1 : (M : ℝ) * dist (g x₀) (g x₁) ≤ (M : ℝ) * ((M : ℝ) * dist x₀ x₁) :=
      mul_le_mul_of_nonneg_left hbd.2 (NNReal.coe_nonneg M)
    linarith [hbd.1]
  have h1_le_sq : 1 ≤ (M : ℝ) ^ 2 := by
    have hmul : 1 * dist x₀ x₁ ≤ (M : ℝ) ^ 2 * dist x₀ x₁ := by simpa using hsq
    exact le_of_mul_le_mul_right hmul hpos
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by nlinarith [NNReal.coe_nonneg M]
  exact_mod_cast hM_real

private lemma disjoint_intLattice_horizSlice_periodicGrid {d T : ℕ} (hd : 0 < d) :
    Disjoint (euclideanIntLattice d) (horizSlice hd (periodicGrid T)) := by
  refine Set.disjoint_left.mpr fun x hx_int hx_grid ↦ ?_
  rcases hx_int ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ with ⟨n, hn⟩
  rcases hx_grid with ⟨k, hk⟩
  have hlast : lastCoord hd x = (n : ℝ) := hn
  have hcast : ((2 * n : ℤ) : ℝ) = ((2 * ((T : ℤ) * k) + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [hlast, hk]
  have heq : 2 * n = 2 * ((T : ℤ) * k) + 1 := Int.cast_injective hcast
  omega

private lemma mem_slab_partition {d T : ℕ} (hd : 0 < d) (hT : 1 ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ horizSlice hd (periodicGrid T) ∨
      lastCoord hd x ∈
        Set.Ioo ((T : ℝ) * ((⌊(lastCoord hd x - 1 / 2) / (T : ℝ)⌋ + 1 - 1 : ℤ) : ℝ) + 1 / 2)
          ((T : ℝ) * (⌊(lastCoord hd x - 1 / 2) / (T : ℝ)⌋ + 1 : ℤ) + 1 / 2) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set k : ℤ := ⌊(lastCoord hd x - 1 / 2) / (T : ℝ)⌋ + 1
  have hfl_le : ((k - 1 : ℤ) : ℝ) ≤ (lastCoord hd x - 1 / 2) / (T : ℝ) := by
    have hk1 : k - 1 = ⌊(lastCoord hd x - 1 / 2) / (T : ℝ)⌋ := by omega
    rw [hk1]
    exact Int.floor_le _
  have hlt_fl : (lastCoord hd x - 1 / 2) / (T : ℝ) < (k : ℝ) := by
    dsimp [k]
    push_cast
    exact Int.lt_floor_add_one _
  have hlo : (T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2 ≤ lastCoord hd x := by
    have hmul := (le_div_iff₀ hT_pos).mp hfl_le
    linarith
  have hhi : lastCoord hd x < (T : ℝ) * (k : ℝ) + 1 / 2 := by
    have hmul := (div_lt_iff₀ hT_pos).mp hlt_fl
    linarith
  rcases hlo.eq_or_lt with heq | hlt
  · exact Or.inl ⟨k - 1, heq.symm⟩
  · exact Or.inr ⟨hlt, hhi⟩

private lemma slab_index_eq {d T : ℕ} (hd : 0 < d) (hT : 1 ≤ T) {k : ℤ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : lastCoord hd x ∈ Set.Ioo ((T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * k + 1 / 2)) :
    x ∉ horizSlice hd (periodicGrid T) ∧ ⌊(lastCoord hd x - 1 / 2) / (T : ℝ)⌋ + 1 = k := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h1 : ((k - 1 : ℤ) : ℝ) < (lastCoord hd x - 1 / 2) / (T : ℝ) := by
    rw [lt_div_iff₀ hT_pos]
    linarith [hx.1]
  have h2 : (lastCoord hd x - 1 / 2) / (T : ℝ) < ((k - 1 : ℤ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hT_pos]
    have hcast : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
    rw [hcast]
    linarith [hx.2]
  have hfl : ⌊(lastCoord hd x - 1 / 2) / (T : ℝ)⌋ = k - 1 :=
    Int.floor_eq_iff.mpr ⟨h1.le, h2⟩
  refine ⟨?_, by omega⟩
  rintro ⟨m, hm⟩
  have hm1 : ((k - 1 : ℤ) : ℝ) < (m : ℝ) := by
    have : (T : ℝ) * ((k - 1 : ℤ) : ℝ) < (T : ℝ) * (m : ℝ) := by linarith [hx.1, hm]
    exact (mul_lt_mul_iff_right₀ hT_pos).mp this
  have hm2 : (m : ℝ) < (k : ℝ) := by
    have : (T : ℝ) * (m : ℝ) < (T : ℝ) * (k : ℝ) := by linarith [hx.2, hm]
    exact (mul_lt_mul_iff_right₀ hT_pos).mp this
  have hm1' : k - 1 < m := by exact_mod_cast hm1
  have hm2' : m < k := by exact_mod_cast hm2
  omega

/-- Quantitative periodic-hyperplane criterion for bi-Lipschitz extensions from `ℤ^d`: if `G` is
`M₂`-bi-Lipschitz on `ℝ^d` (`d ≥ 2`), the amalgamated
map `Ftilde` on `ℤ^d ∪ (ℝ^{d-1} × (Tℤ + 1/2))` (`T ≥ 1`) is `M₁`-bi-Lipschitz, and `f` maps
each lattice slab `ℤ^d ∩ (ℝ^{d-1} × [(k - 1)T + 1/2, kT + 1/2])` into
`G(ℝ^{d-1} × [(k - 1)T + 1/2, kT + 1/2])`, then `f` extends to a bijective
`((d : ℝ)^(125*d) * (M₁ : ℝ)^(26*d) * (M₂ : ℝ)^(27*d) * (T : ℝ)^(15*d))`-bi-Lipschitz map
`F : ℝ^d → ℝ^d`. -/
theorem bil_ext_equiv_quant {d : ℕ} (hd : 2 ≤ d)
    {f G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {T : ℕ} (hT : 1 ≤ T) {M₁ M₂ : ℝ≥0}
    (hG : BiLipschitzWith M₂ M₂ G)
    (hFtilde : BiLipschitzOnWith M₁ M₁
      (fun x ↦ @ite _ (x ∈ euclideanIntLattice d) (Classical.propDecidable _) (f x) (G x))
      (euclideanIntLattice d ∪ horizSlice (by omega : 0 < d) (periodicGrid T)))
    (hslab : ∀ k : ℤ,
      f '' (euclideanIntLattice d ∩ horizSlice (by omega : 0 < d)
        (Set.Icc ((T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * k + 1 / 2))) ⊆
      G '' horizSlice (by omega : 0 < d)
        (Set.Icc ((T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * k + 1 / 2))) :
    ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith
        (Real.toNNReal ((d : ℝ) ^ (125 * d) * (M₁ : ℝ) ^ (26 * d) * (M₂ : ℝ) ^ (27 * d) *
          (T : ℝ) ^ (15 * d)))
        (Real.toNNReal ((d : ℝ) ^ (125 * d) * (M₁ : ℝ) ^ (26 * d) * (M₂ : ℝ) ^ (27 * d) *
          (T : ℝ) ^ (15 * d))) F ∧
      Function.Bijective F ∧ Set.EqOn F f (euclideanIntLattice d) := by
  classical
  have hd0 : 0 < d := by omega
  have hM₁_ge1 : 1 ≤ M₁ :=
    one_le_of_biLipschitzOn_intLattice hd0 Set.subset_union_left hFtilde
  have hM₂_ge1 : 1 ≤ M₂ :=
    one_le_of_biLipschitzOn_intLattice hd0 (Set.subset_univ _) hG.biLipschitzOnWith
  have hM_prod : 1 ≤ M₁ * M₂ := one_le_mul_of_one_le_of_one_le hM₁_ge1 hM₂_ge1
  let Ftilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ @ite _ (x ∈ euclideanIntLattice d) (Classical.propDecidable _) (f x) (G x)
  let eG := biLipschitzWith_toEquivEuclidean hG
  let Ginv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := eG.symm
  have hGinv_bi : BiLipschitzWith M₂ M₂ Ginv := biLipschitzWith_symm_euclidean hG
  have hdisj_grid : Disjoint (euclideanIntLattice d) (horizSlice hd0 (periodicGrid T)) :=
    disjoint_intLattice_horizSlice_periodicGrid hd0
  let C : ℝ≥0 := Real.toNNReal
    ((d : ℝ) ^ (125 * d) * ((M₁ * M₂ : ℝ≥0) : ℝ) ^ (26 * d) * (T : ℝ) ^ (15 * d))
  let S₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    horizSlice hd0 {1 / 2, (T : ℝ) + 1 / 2} ∪
      (euclideanIntLattice d ∩ horizSlice hd0 (Set.Icc (1 : ℝ) T))
  let S_grid : Set (EuclideanSpace ℝ (Fin d)) :=
    euclideanIntLattice d ∪ horizSlice hd0 (periodicGrid T)
  let τ : ℤ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun k x ↦ pairLast hd0 (horizProj x) (lastCoord hd0 x + (T : ℝ) * ((k - 1 : ℤ) : ℝ))
  let τinv : ℤ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun k y ↦ pairLast hd0 (horizProj y) (lastCoord hd0 y - (T : ℝ) * ((k - 1 : ℤ) : ℝ))
  have hτ_left : ∀ k x, τinv k (τ k x) = x := fun k x ↦ by
    simp [τ, τinv]
  have hτ_right : ∀ k y, τ k (τinv k y) = y := fun k y ↦ by
    simp [τ, τinv]
  have hτ_isom : ∀ k, Isometry (τ k) := fun k ↦ Isometry.of_dist_eq fun x y ↦ by
    have hsq : dist (τ k x) (τ k y) ^ 2 = dist x y ^ 2 := by
      dsimp [τ]
      rw [dist_pairLast_sq, dist_sq_eq_horizProj_add_lastCoord hd0 x y]
      ring
    nlinarith [dist_nonneg (x := τ k x) (y := τ k y), dist_nonneg (x := x) (y := y)]
  have hτinv_isom : ∀ k, Isometry (τinv k) := fun k ↦ Isometry.of_dist_eq fun x y ↦ by
    have hsq : dist (τinv k x) (τinv k y) ^ 2 = dist x y ^ 2 := by
      dsimp [τinv]
      rw [dist_pairLast_sq, dist_sq_eq_horizProj_add_lastCoord hd0 x y]
      ring
    nlinarith [dist_nonneg (x := τinv k x) (y := τinv k y), dist_nonneg (x := x) (y := y)]
  have hτ_int : ∀ k x, τ k x ∈ euclideanIntLattice d ↔ x ∈ euclideanIntLattice d := by
    intro k x
    have h1 : τ k x ∈ euclideanIntLattice d ↔
        horizProj x ∈ euclideanIntLattice (d - 1) ∧ ∃ n : ℤ,
          lastCoord hd0 x + (T : ℝ) * ((k - 1 : ℤ) : ℝ) = (n : ℝ) := by
      simpa [τ] using pairLast_mem_intLattice_iff hd0 (horizProj x)
        (lastCoord hd0 x + (T : ℝ) * ((k - 1 : ℤ) : ℝ))
    have h2 : x ∈ euclideanIntLattice d ↔
        horizProj x ∈ euclideanIntLattice (d - 1) ∧ ∃ n : ℤ, lastCoord hd0 x = (n : ℝ) := by
      conv_lhs => rw [← pairLast_horizProj_lastCoord hd0 x]
      exact pairLast_mem_intLattice_iff hd0 (horizProj x) (lastCoord hd0 x)
    rw [h1, h2]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨n, hn⟩
      refine ⟨n - (T : ℤ) * (k - 1), ?_⟩
      push_cast at hn ⊢
      linarith
    · rintro ⟨n, hn⟩
      refine ⟨n + (T : ℤ) * (k - 1), ?_⟩
      push_cast at hn ⊢
      linarith
  let Ak : ℤ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ horizSlice hd0 (Set.Ioo ((T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * k + 1 / 2))
  have hAk_open : ∀ k, IsOpen (Ak k) := fun _ ↦ isOpen_horizSlice hd0 isOpen_Ioo
  have hAk_cl : ∀ k, closure (Ak k) =
      horizSlice hd0 (Set.Icc ((T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * k + 1 / 2)) := by
    intro k
    refine closure_horizSlice_Ioo hd0 ?_
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hcast : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
    nlinarith
  have hAk_disj : Pairwise fun k₁ k₂ ↦ Disjoint (Ak k₁) (Ak k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    rcases Int.lt_or_gt_of_ne hne with hlt | hlt
    · have h12 : (k₁ : ℝ) ≤ ((k₂ - 1 : ℤ) : ℝ) := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hmul : (T : ℝ) * (k₁ : ℝ) ≤ (T : ℝ) * ((k₂ - 1 : ℤ) : ℝ) :=
        mul_le_mul_of_nonneg_left h12 hT_nonneg
      linarith [hx₁.2, hx₂.1]
    · have h21 : (k₂ : ℝ) ≤ ((k₁ - 1 : ℤ) : ℝ) := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hmul : (T : ℝ) * (k₂ : ℝ) ≤ (T : ℝ) * ((k₁ - 1 : ℤ) : ℝ) :=
        mul_le_mul_of_nonneg_left h21 hT_nonneg
      linarith [hx₂.2, hx₁.1]
  have hFk_ex : ∀ k : ℤ, ∃ Fk : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith C C Fk ∧
      Function.Bijective Fk ∧
      (∀ x, x ∉ Ak k → Fk x = x) ∧
      (∀ x ∈ euclideanIntLattice d ∩ closure (Ak k), Fk x = Ginv (f x)) := by
    intro k
    let fk : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := τinv k ∘ Ginv ∘ Ftilde ∘ τ k
    have hτ_bdy : ∀ x ∈ horizSlice hd0 {1 / 2, (T : ℝ) + 1 / 2},
        τ k x ∈ horizSlice hd0 (periodicGrid T) := by
      rintro x (hx | hx)
      · refine ⟨k - 1, ?_⟩
        simp only [τ, lastCoord_pairLast]
        have hx' : lastCoord hd0 x = 1 / 2 := hx
        rw [hx']
        ring
      · refine ⟨k, ?_⟩
        simp only [τ, lastCoord_pairLast]
        have hx' : lastCoord hd0 x = (T : ℝ) + 1 / 2 := hx
        have hcast : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
        rw [hx', hcast]
        ring
    have hτ_maps : Set.MapsTo (τ k) S₀ S_grid := by
      rintro x (hx | hx)
      · exact Or.inr (hτ_bdy x hx)
      · exact Or.inl ((hτ_int k x).mpr hx.1)
    have hfk_bi : BiLipschitzOnWith (M₁ * M₂) (M₁ * M₂) fk S₀ := by
      have h1 :=
        biLipschitzOnWith_comp_biLipschitzWith hFtilde (hτ_isom k).biLipschitzWith hτ_maps
      rw [one_mul, mul_one] at h1
      have h2 := biLipschitzWith_biLipschitzOnWith_comp hGinv_bi h1
      rw [mul_comm M₂ M₁] at h2
      have h3 := biLipschitzWith_biLipschitzOnWith_comp (hτinv_isom k).biLipschitzWith h2
      rw [mul_one, one_mul] at h3
      exact h3
    have hfk_id : Set.EqOn fk id (horizSlice hd0 {1 / 2, (T : ℝ) + 1 / 2}) := by
      intro x hx
      have hgrid := hτ_bdy x hx
      have hnot : τ k x ∉ euclideanIntLattice d := Set.disjoint_right.mp hdisj_grid hgrid
      have hFt : Ftilde (τ k x) = G (τ k x) := by
        dsimp only [Ftilde]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
      dsimp only [fk, Function.comp_apply]
      rw [hFt]
      have hGinv_G : Ginv (G (τ k x)) = τ k x := eG.symm_apply_apply (τ k x)
      rw [hGinv_G, hτ_left k x]
      rfl
    have hfk_img : ∀ x ∈ euclideanIntLattice d ∩ horizSlice hd0 (Set.Icc (1 : ℝ) T),
        lastCoord hd0 (fk x) ∈ Set.Icc (1 / 2 : ℝ) ((T : ℝ) + 1 / 2) := by
      intro x hx
      have hy_int : τ k x ∈ euclideanIntLattice d := (hτ_int k x).mpr hx.1
      have hy_slab : τ k x ∈ horizSlice hd0
          (Set.Icc ((T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * k + 1 / 2)) := by
        have hx_last := hx.2
        simp only [mem_horizSlice_iff, Set.mem_Icc] at hx_last ⊢
        simp only [τ, lastCoord_pairLast]
        have hcast : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
        constructor <;> nlinarith [hx_last.1, hx_last.2]
      have hfy_mem : f (τ k x) ∈ f '' (euclideanIntLattice d ∩ horizSlice hd0
          (Set.Icc ((T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * k + 1 / 2))) :=
        ⟨τ k x, ⟨hy_int, hy_slab⟩, rfl⟩
      obtain ⟨w, hw_slab, hw_eq⟩ := hslab k hfy_mem
      have hFt : Ftilde (τ k x) = f (τ k x) := by
        dsimp only [Ftilde]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd hy_int h)
      have hGinv_f : Ginv (Ftilde (τ k x)) = w := by
        rw [hFt, ← hw_eq]
        exact eG.symm_apply_apply w
      dsimp only [fk, Function.comp_apply]
      rw [hGinv_f]
      simp only [τinv, lastCoord_pairLast, Set.mem_Icc]
      have hw_last := hw_slab
      simp only [mem_horizSlice_iff, Set.mem_Icc] at hw_last
      have hcast : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
      constructor <;> nlinarith [hw_last.1, hw_last.2]
    obtain ⟨Ft_k, hFt_bi, hFt_bij, hFt_eq, hFt_fix⟩ :=
      thread hd hT hM_prod hfk_bi hfk_id hfk_img
    let Fk : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := τ k ∘ Ft_k ∘ τinv k
    have hFk_bi : BiLipschitzWith C C Fk := by
      have h := (hτ_isom k).biLipschitzWith.comp (hFt_bi.comp (hτinv_isom k).biLipschitzWith)
      simpa only [one_mul, mul_one] using h
    let eτ : EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d) :=
      ⟨τ k, τinv k, hτ_left k, hτ_right k⟩
    have hFk_bij : Function.Bijective Fk :=
      eτ.bijective.comp (hFt_bij.comp eτ.symm.bijective)
    have hFk_fix : ∀ x, x ∉ Ak k → Fk x = x := by
      intro x hx
      have hx_out : lastCoord hd0 (τinv k x) ∉ Set.Ioo (1 / 2 : ℝ) ((T : ℝ) + 1 / 2) := by
        simp only [τinv, lastCoord_pairLast, Set.mem_Ioo]
        rintro ⟨h1, h2⟩
        apply hx
        have hcast : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
        refine ⟨by linarith, ?_⟩
        change lastCoord hd0 x < (T : ℝ) * (k : ℝ) + 1 / 2
        nlinarith
      dsimp only [Fk, Function.comp_apply]
      rw [hFt_fix _ hx_out, hτ_right k x]
    have hFk_lat : ∀ x ∈ euclideanIntLattice d ∩ closure (Ak k), Fk x = Ginv (f x) := by
      intro x ⟨hx_int, hx_cl⟩
      rw [hAk_cl k] at hx_cl
      have hx_last := hx_cl
      simp only [mem_horizSlice_iff, Set.mem_Icc] at hx_last
      have hτinv_int : τinv k x ∈ euclideanIntLattice d := by
        rw [← hτ_int k, hτ_right k x]
        exact hx_int
      have hτinv_last_int : ∃ n : ℤ, lastCoord hd0 (τinv k x) = (n : ℝ) :=
        hτinv_int ⟨d - 1, Nat.sub_lt hd0 Nat.zero_lt_one⟩
      rcases hτinv_last_int with ⟨n, hn⟩
      have hτinv_bounds : (1 / 2 : ℝ) ≤ lastCoord hd0 (τinv k x) ∧
          lastCoord hd0 (τinv k x) ≤ (T : ℝ) + 1 / 2 := by
        simp only [τinv, lastCoord_pairLast]
        have hcast : ((k - 1 : ℤ) : ℝ) + 1 = (k : ℝ) := by push_cast; ring
        constructor <;> nlinarith [hx_last.1, hx_last.2]
      have hn1 : 1 ≤ n := by
        have hhalf : (1 / 2 : ℝ) ≤ (n : ℝ) := hn ▸ hτinv_bounds.1
        have h2n : (1 : ℤ) ≤ 2 * n := by
          exact_mod_cast (by linarith : (1 : ℝ) ≤ 2 * (n : ℝ))
        omega
      have hnT : n ≤ (T : ℤ) := by
        have hhalf : (n : ℝ) ≤ (T : ℝ) + 1 / 2 := hn ▸ hτinv_bounds.2
        have h2n : 2 * n ≤ 2 * (T : ℤ) + 1 := by
          exact_mod_cast (by linarith : 2 * (n : ℝ) ≤ 2 * (T : ℝ) + 1)
        omega
      have hτinv_S₀ : τinv k x ∈ S₀ := Or.inr ⟨hτinv_int, by
        simp only [mem_horizSlice_iff, Set.mem_Icc, hn]
        exact ⟨by exact_mod_cast hn1, by exact_mod_cast hnT⟩⟩
      have hFt_val : Ft_k (τinv k x) = fk (τinv k x) := hFt_eq hτinv_S₀
      dsimp only [Fk, Function.comp_apply]
      rw [hFt_val]
      dsimp only [fk, Function.comp_apply]
      rw [hτ_right k x]
      have hFt_x : Ftilde x = f x := by
        dsimp only [Ftilde]
        exact ite_eq_left_iff.mpr (fun h ↦ absurd hx_int h)
      rw [hFt_x, hτ_right k (Ginv (f x))]
    exact ⟨Fk, hFk_bi, hFk_bij, hFk_fix, hFk_lat⟩
  choose Fk hFk_bi hFk_bij hFk_fix hFk_lat using hFk_ex
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    if x ∈ horizSlice hd0 (periodicGrid T) then x
    else Fk (⌊(lastCoord hd0 x - 1 / 2) / (T : ℝ)⌋ + 1) x
  have hcompl_eq : (⋃ k : ℤ, Ak k)ᶜ = horizSlice hd0 (periodicGrid T) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    constructor
    · intro hnot
      rcases mem_slab_partition hd0 hT x with hx_grid | hx_Ioo
      · exact hx_grid
      · exact False.elim (hnot _ hx_Ioo)
    · intro hx_grid k hxk
      exact (slab_index_eq hd0 hT hxk).1 hx_grid
  have hC_ge1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ (125 * d) * ((M₁ * M₂ : ℝ≥0) : ℝ) ^ (26 * d) *
        (T : ℝ) ^ (15 * d) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ (125 * d) :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
      have hM1 : (1 : ℝ) ≤ ((M₁ * M₂ : ℝ≥0) : ℝ) ^ (26 * d) :=
        one_le_pow₀ (by exact_mod_cast hM_prod)
      have hT1 : (1 : ℝ) ≤ (T : ℝ) ^ (15 * d) :=
        one_le_pow₀ (by exact_mod_cast hT)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 hM1) hT1
    change (1 : ℝ≥0) ≤ Real.toNNReal _
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal h1
  have hΦ_compl_eq : (⋃ k : ℤ, Ak k)ᶜ.EqOn Φ id := by
    intro x hx
    rw [hcompl_eq] at hx
    dsimp only [Φ]
    exact ite_eq_left_iff.mpr (fun h ↦ absurd hx h)
  have hΦ_compl_bi : BiLipschitzOnWith C C Φ (⋃ k : ℤ, Ak k)ᶜ :=
    (BiLipschitzOnWith.id.mono_consts hC_ge1 hC_ge1).congr hΦ_compl_eq.symm
  have hΦ_compl_img : Φ '' (⋃ k : ℤ, Ak k)ᶜ = (⋃ k : ℤ, Ak k)ᶜ := by
    simpa using hΦ_compl_eq.image_eq
  have hΦ_piece_eq : ∀ k : ℤ, (closure (Ak k)).EqOn Φ (Fk k) := by
    intro k x hx
    by_cases hxk : x ∈ Ak k
    · obtain ⟨hnot_grid, hidx⟩ := slab_index_eq hd0 hT hxk
      dsimp only [Φ]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_grid), hidx]
    · rw [hAk_cl k] at hx
      have hx_grid : x ∈ horizSlice hd0 (periodicGrid T) := by
        simp only [mem_horizSlice_iff, Set.mem_Icc] at hx
        simp only [Ak, mem_horizSlice_iff, Set.mem_Ioo, not_and, not_lt] at hxk
        rcases hx.1.eq_or_lt with heq | hlt
        · exact ⟨k - 1, heq.symm⟩
        · exact ⟨k, le_antisymm hx.2 (hxk hlt)⟩
      dsimp only [Φ]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx_grid h), hFk_fix k x hxk]
  have hΦ_piece_bi : ∀ k : ℤ, BiLipschitzOnWith C C Φ (closure (Ak k)) :=
    fun k ↦ (hFk_bi k).biLipschitzOnWith.congr (hΦ_piece_eq k).symm
  have hΦ_piece_img : ∀ k : ℤ, Φ '' closure (Ak k) = closure (Ak k) := by
    intro k
    rw [(hΦ_piece_eq k).image_eq]
    exact image_eq_of_bijective_eqOn_compl (hFk_bij k)
      fun x hx ↦ hFk_fix k x fun hmem ↦ hx (subset_closure hmem)
  have hΦ_bi : BiLipschitzWith C C Φ :=
    simple_gluing hAk_open hAk_disj hΦ_compl_bi hΦ_compl_img hΦ_piece_bi hΦ_piece_img
  have hΦ_bij : Function.Bijective Φ :=
    ⟨hΦ_bi.injective, biLipschitzWith_surjective_euclidean hΦ_bi⟩
  have hG_bij : Function.Bijective G :=
    ⟨hG.injective, biLipschitzWith_surjective_euclidean hG⟩
  refine ⟨G ∘ Φ, ?_, hG_bij.comp hΦ_bij, fun x hx ↦ ?_⟩
  · have hcomp := hG.comp hΦ_bi
    have hM₂_pow : (M₂ : ℝ) ^ (26 * d + 1) ≤ (M₂ : ℝ) ^ (27 * d) :=
      pow_le_pow_right₀ (by exact_mod_cast hM₂_ge1) (by omega)
    have hC_prod : C * M₂ ≤ Real.toNNReal ((d : ℝ) ^ (125 * d) * (M₁ : ℝ) ^ (26 * d) *
        (M₂ : ℝ) ^ (27 * d) * (T : ℝ) ^ (15 * d)) := by
      have hM₂_nn : M₂ = Real.toNNReal (M₂ : ℝ) := Real.toNNReal_coe.symm
      dsimp [C]
      conv_lhs => rhs; rw [hM₂_nn]
      rw [← Real.toNNReal_mul (by positivity)]
      refine Real.toNNReal_le_toNNReal ?_
      refine (le_of_eq ?_).trans (by gcongr :
        (d : ℝ) ^ (125 * d) * (M₁ : ℝ) ^ (26 * d) * (M₂ : ℝ) ^ (26 * d + 1) *
            (T : ℝ) ^ (15 * d) ≤
          (d : ℝ) ^ (125 * d) * (M₁ : ℝ) ^ (26 * d) * (M₂ : ℝ) ^ (27 * d) *
            (T : ℝ) ^ (15 * d))
      rw [mul_pow, pow_succ]
      ring
    exact hcomp.mono hC_prod (mul_comm C M₂ ▸ hC_prod)
  · have hx_not_grid : x ∉ horizSlice hd0 (periodicGrid T) :=
      Set.disjoint_left.mp hdisj_grid hx
    rcases mem_slab_partition hd0 hT x with hgrid | hIoo
    · exact False.elim (hx_not_grid hgrid)
    · set k : ℤ := ⌊(lastCoord hd0 x - 1 / 2) / (T : ℝ)⌋ + 1
      have hIoo' : x ∈ Ak k := by
        simpa [Ak, k, mem_horizSlice_iff] using hIoo
      have hΦx : Φ x = Fk k x := hΦ_piece_eq k (subset_closure hIoo')
      have hFkx : Fk k x = Ginv (f x) := hFk_lat k x ⟨hx, subset_closure hIoo'⟩
      rw [Function.comp_apply, hΦx, hFkx]
      exact eG.apply_symm_apply (f x)

/-- Periodic-hyperplane characterization of bi-Lipschitz extendability on `ℤ^d`: for `d ≥ 2`, a
map `f : ℤ^d → ℝ^d` admits a global
bi-Lipschitz extension `F : ℝ^d → ℝ^d` if and only if there exist `T ≥ 1`, constants
`M₁, M₂ : ℝ≥0`, and a global `M₂`-bi-Lipschitz map `G : ℝ^d → ℝ^d` such that the amalgamation
with `f` on `ℤ^d ∪ (ℝ^{d-1} × (Tℤ + 1/2))` is `M₁`-bi-Lipschitz and maps each lattice slab
`ℤ^d ∩ (ℝ^{d-1} × [(k - 1)T + 1/2, kT + 1/2])` into
`G(ℝ^{d-1} × [(k - 1)T + 1/2, kT + 1/2])`. -/
theorem bil_ext_equiv {d : ℕ} (hd : 2 ≤ d)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (∃ K : ℝ≥0, ∃ F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      BiLipschitzWith K K F ∧ Set.EqOn F f (euclideanIntLattice d)) ↔
    (∃ (T : ℕ), 1 ≤ T ∧ ∃ (M₁ M₂ : ℝ≥0)
      (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      BiLipschitzWith M₂ M₂ G ∧
      BiLipschitzOnWith M₁ M₁
        (fun x ↦ @ite _ (x ∈ euclideanIntLattice d) (Classical.propDecidable _) (f x) (G x))
        (euclideanIntLattice d ∪ horizSlice (by omega : 0 < d) (periodicGrid T)) ∧
      ∀ k : ℤ, f '' (euclideanIntLattice d ∩ horizSlice (by omega : 0 < d)
        (Set.Icc ((T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * k + 1 / 2))) ⊆
        G '' horizSlice (by omega : 0 < d)
          (Set.Icc ((T : ℝ) * ((k - 1 : ℤ) : ℝ) + 1 / 2) ((T : ℝ) * k + 1 / 2))) := by
  classical
  constructor
  · rintro ⟨K, F, hF, heq⟩
    refine ⟨1, le_rfl, K, K, F, hF, ?_, ?_⟩
    · have hcongr : (euclideanIntLattice d ∪ horizSlice (by omega : 0 < d) (periodicGrid 1)).EqOn
          F (fun x ↦ @ite _ (x ∈ euclideanIntLattice d)
            (Classical.propDecidable _) (f x) (F x)) := by
        intro x _
        dsimp only
        by_cases hx : x ∈ euclideanIntLattice d
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
          exact heq hx
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
      exact hF.biLipschitzOnWith.congr hcongr
    · rintro k _ ⟨x, ⟨hx_int, hx_slab⟩, rfl⟩
      exact ⟨x, hx_slab, heq hx_int⟩
  · rintro ⟨T, hT, M₁, M₂, G, hG, hFtilde, hslab⟩
    obtain ⟨F, hF, -, heq⟩ := bil_ext_equiv_quant hd hT hG hFtilde hslab
    exact ⟨_, F, hF, heq⟩

end BilipschitzEquivalence

end Papers.arxiv_2507_22007
