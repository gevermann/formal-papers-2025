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

public import Papers.arxiv_2501_05402.ThreeGapGeometry
public import Papers.arxiv_2501_05402.FiniteModes

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Delocalised Modes for Three-Gap Geometries

Formalization of Section 3.3 (`\label{sec:DeterminationOfFloquetBlochAngles}`) of
`arXiv:2501.05402v1`, characterizing configurations `(N, θ)` where unit-cell eigenmodes become
delocalised (`|localisationFactor| = 1`):

1. Singly periodic uniform configurations `θ = i / j` (`1 ≤ i ≤ j ≤ N`), reducing to constant
   spring spacings where every eigenvalue of the reduced unit cell has `|localisationFactor| = 1`.
2. Proposition 3.4 (`\label{prop:alpha1}`): for even `N` and `θ = (N - 1) / (2 * N)`, the
   `N / 2 - 1` eigenvalues `ω_j^2 = 2 - 2 * cos (2 * π * j / N)` (`1 ≤ j ≤ N / 2 - 1`) satisfy
   `localisationFactor = 1` and `|localisationFactor| = 1`.
3. Odd-`N` remark: for odd `N` and `θ = (N - 2) / (2 * (N - 1))`, the `(N - 1) / 2 - 1`
   eigenvalues `ω_j^2 = ((N - 1) / N) * (2 - 2 * cos (2 * π * j / (N - 1)))` satisfy
   `localisationFactor = 1` and `|localisationFactor| = 1`.

## Main declarations

- `abs_localisationFactor_eq_one_of_const_dist`, `image_unitOrbitPt_coprime_div_le`,
  `threeGapUnitSorted_of_coprime`, `threeGapUnitDist_uniform_of_coprime`,
  `threeGapDist_uniform_of_coprime`, `abs_localisationFactor_eq_one_of_coprime_div_N`,
  `abs_localisationFactor_eq_one_of_coprime_div_le`, `abs_localisationFactor_eq_one_of_rat_lt`:
  uniform unit-cell spacing and `|α(ω)| = 1` for singly periodic angles.
- `coprime_even_half_sub_one`, `injective_unitOrbitPt_even_special`, `evenSpecialSorted`,
  `threeGapUnitSorted_even_special`, `threeGapDist_even_special`, `evenSpecialVec`,
  `unitCellMatrix_mulVec_evenSpecialVec`, `prop_alpha1_even`, `witness_prop_alpha1_even_four`:
  explicit sorted points, exact `{1/2, 1, 3/2}` spacings, closed-form eigenvectors, and
  Proposition 3.4 for even `N`.
- `injective_unitOrbitPt_odd_special`, `oddSpecialSorted`, `threeGapUnitSorted_odd_special`,
  `threeGapDist_odd_special`, `oddSpecialVec`, `unitCellMatrix_mulVec_oddSpecialVec`,
  `remark_alpha1_odd`, `witness_remark_alpha1_odd_five`: explicit sorted points, exact
  `{c/2, c}` spacings (`c = N / (N - 1)`), closed-form eigenvectors, and the odd-`N` remark.

## Source correspondence

- `main.tex`, Section 3.3
  (`\label{sec:DeterminationOfFloquetBlochAngles}`, `main.tex:503–618`):
  - Singly periodic angles (`main.tex:508`): `abs_localisationFactor_eq_one_of_const_dist`,
    `threeGapDist_uniform_of_coprime`, `abs_localisationFactor_eq_one_of_coprime_div_N`,
    `abs_localisationFactor_eq_one_of_coprime_div_le`,
    `abs_localisationFactor_eq_one_of_rat_lt`.
  - Proposition III.4 (`prop:alpha1`, `main.tex:523–614`): `prop_alpha1_even`.
  - Odd-`N` remark (`main.tex:616–618`): `remark_alpha1_odd`.
-/

public section

namespace Papers.arxiv_2501_05402

open scoped BigOperators Matrix

section SinglyPeriodicUniform

private def revVec {m : ℕ} (v : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ v ⟨m - 1 - i.1, by omega⟩

private lemma periodicDist_const {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} {c : ℝ}
    (hd : ∀ i : Fin N, d i = c) (k : ℕ) :
    periodicDist hN d k = c := by
  rw [periodicDist_def, hd]

private lemma threeGapUnitDist_congr {N : ℕ} (hN : 2 ≤ N) {θ₁ θ₂ : ℝ} (h : θ₁ = θ₂)
    (h₁ : Function.Injective (unitOrbitPt θ₁ N))
    (h₂ : Function.Injective (unitOrbitPt θ₂ N)) :
    threeGapUnitDist θ₁ hN h₁ = threeGapUnitDist θ₂ hN h₂ := by
  subst h; rfl

private lemma threeGapDist_congr {N : ℕ} (hN : 2 ≤ N) {θ₁ θ₂ : ℝ} (h : θ₁ = θ₂)
    (h₁ : Function.Injective (unitOrbitPt θ₁ N))
    (h₂ : Function.Injective (unitOrbitPt θ₂ N)) :
    threeGapDist θ₁ hN h₁ = threeGapDist θ₂ hN h₂ := by
  subst h; rfl

private lemma unitCellMatrix_mulVec_revVec_of_const {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} {c : ℝ}
    (hd : ∀ i : Fin N, d i = c) {ωSq : ℝ} {v : Fin (N - 1) → ℝ}
    (hv : unitCellMatrix hN d *ᵥ v = ωSq • v) :
    unitCellMatrix hN d *ᵥ revVec v = ωSq • revVec v := by
  ext i
  let j : Fin (N - 1) := ⟨N - 2 - i.1, by omega⟩
  have hrow := congrFun hv j
  rw [unitCellMatrix_def, springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow ⊢
  simp only [periodicDist_const hN hd] at hrow ⊢
  have hleft :
      (if hi0 : 0 < (i : ℕ) then -(1 / c) * revVec v ⟨i.1 - 1, by omega⟩ else 0) =
        if hj1 : j.1 + 1 < N - 1 then -(1 / c) * v ⟨j.1 + 1, hj1⟩ else 0 := by
    by_cases hi0 : 0 < (i : ℕ)
    · have hj1 : j.1 + 1 < N - 1 := by dsimp [j]; omega
      rw [dite_eq_left hi0, dite_eq_left hj1]
      dsimp [revVec, j]; congr 2; exact Fin.ext (by dsimp; omega)
    · rw [dite_eq_right hi0, dite_eq_right (by dsimp [j]; omega)]
  have hright :
      (if hi1 : (i : ℕ) + 1 < N - 1 then -(1 / c) * revVec v ⟨i.1 + 1, hi1⟩ else 0) =
        if hj0 : 0 < j.1 then -(1 / c) * v ⟨j.1 - 1, by omega⟩ else 0 := by
    by_cases hi1 : (i : ℕ) + 1 < N - 1
    · have hj0 : 0 < j.1 := by dsimp [j]; omega
      rw [dite_eq_left hi1, dite_eq_left hj0]
      dsimp [revVec, j]; congr 2
    · rw [dite_eq_right hi1, dite_eq_right (by dsimp [j]; omega)]
  have hmid : revVec v i = v j := rfl
  rw [hleft, hright, hmid]; linarith

/-- For any constant positive spacing sequence `d i = c`, every eigenvalue `ωSq` of
`unitCellMatrix hN d` satisfies `|localisationFactor hN d ωSq| = 1`. -/
theorem abs_localisationFactor_eq_one_of_const_dist {N : ℕ} (hN : 2 ≤ N) {d : Fin N → ℝ} {c : ℝ}
    (hc : 0 < c) (hd : ∀ i : Fin N, d i = c) {ωSq : ℝ}
    (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN d)) :
    |localisationFactor hN d ωSq| = 1 := by
  have hd_pos : ∀ i : Fin N, 0 < d i := fun i ↦ by rw [hd i]; exact hc
  obtain ⟨v, hv_ne, hv⟩ := (mem_spectrum_real_iff_exists_mulVec _ _).mp hω
  have hv' : springMatrix hN d (N - 1) *ᵥ v = ωSq • v := by rw [← unitCellMatrix_def]; exact hv
  have hrev' : springMatrix hN d (N - 1) *ᵥ revVec v = ωSq • revVec v := by
    rw [← unitCellMatrix_def]; exact unitCellMatrix_mulVec_revVec_of_const hN hd hv
  have hcol := springMatrix_eigenspace_dim_one hN hd_pos (by omega : 1 ≤ N - 1) hv_ne hv' hrev'
  have hbd := springMatrix_eigenvector_boundary_ne_zero hN hd_pos (by omega : 1 ≤ N - 1) hv_ne hv'
  let μ : ℝ := revVec v ⟨0, by omega⟩ / v ⟨0, by omega⟩
  have hμ_eq : μ = v ⟨N - 2, by omega⟩ / v ⟨0, by omega⟩ := by dsimp [μ, revVec]; congr 2
  have hlast := congrFun hcol ⟨N - 2, by omega⟩
  have hrev_last : revVec v ⟨N - 2, by omega⟩ = v ⟨0, by omega⟩ := by
    dsimp [revVec]; exact congrArg v (Fin.ext (by dsimp; omega))
  rw [hrev_last, Pi.smul_apply, smul_eq_mul] at hlast
  have hv_last : v ⟨N - 2, by omega⟩ = μ * v ⟨0, by omega⟩ := by
    rw [hμ_eq, div_mul_cancel₀ _ hbd.1]
  have hsq : μ ^ 2 = 1 := by
    have hmul : 1 * v ⟨0, by omega⟩ = (μ ^ 2) * v ⟨0, by omega⟩ := by
      calc 1 * v ⟨0, by omega⟩ = v ⟨0, by omega⟩ := one_mul _
        _ = μ * v ⟨N - 2, by omega⟩ := hlast
        _ = μ * (μ * v ⟨0, by omega⟩) := by rw [hv_last]
        _ = (μ ^ 2) * v ⟨0, by omega⟩ := by ring
    exact (mul_right_cancel₀ hbd.1 hmul).symm
  have hμ_abs : |μ| = 1 := by rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> simp [h1]
  rw [localisationFactor_eq_of_eigenvector hN hd_pos hv_ne hv, hd, hd, div_self hc.ne', ← hμ_eq]
  simpa using hμ_abs

private lemma unitOrbitPt_rat_eq_mod {i q : ℕ} (hq : 0 < q) (N : ℕ) (k : Fin N) :
    unitOrbitPt ((i : ℝ) / q) N k = ((k.1 * i % q : ℕ) : ℝ) / q := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdiv_mod : (k.1 * i / q) * q + k.1 * i % q = k.1 * i := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (k.1 * i) q
  have hcast : ((k.1 * i : ℕ) : ℝ) = ((k.1 * i / q : ℕ) : ℝ) * q + ((k.1 * i % q : ℕ) : ℝ) := by
    exact_mod_cast hdiv_mod.symm
  have hsplit : (k.1 : ℝ) * ((i : ℝ) / q) =
      (((k.1 * i / q : ℕ) : ℤ) : ℝ) + ((k.1 * i % q : ℕ) : ℝ) / q := by
    calc (k.1 : ℝ) * ((i : ℝ) / q) = ((k.1 * i : ℕ) : ℝ) / q := by push_cast; ring
      _ = (((k.1 * i / q : ℕ) : ℝ) * q + ((k.1 * i % q : ℕ) : ℝ)) / q := by rw [hcast]
      _ = (((k.1 * i / q : ℕ) : ℤ) : ℝ) + ((k.1 * i % q : ℕ) : ℝ) / q := by
        rw [add_div, mul_div_cancel_right₀ _ hq0, Int.cast_natCast]
  rw [unitOrbitPt_def, hsplit, Int.fract_intCast_add]
  refine Int.fract_eq_self.mpr ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  exact_mod_cast Nat.mod_lt (k.1 * i) hq

/-- For `1 ≤ q ≤ N` and `Nat.Coprime i q`, the orbit `unitOrbitPt ((i : ℝ) / q) N` takes
exactly the `q` equally spaced values `(r : ℝ) / q` (`r : Fin q`). -/
theorem image_unitOrbitPt_coprime_div_le {i q N : ℕ} (hq : 0 < q) (hqN : q ≤ N)
    (hcop : Nat.Coprime i q) :
    Finset.univ.image (unitOrbitPt ((i : ℝ) / q) N) =
      Finset.univ.image (fun r : Fin q ↦ (r : ℝ) / q) := by
  let s : Fin q → ℝ := fun r ↦ (r : ℝ) / q
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hs_inj : Function.Injective s := fun a b hab ↦ Fin.ext <| by
    have hmul := congrArg (fun x : ℝ ↦ x * q) hab
    dsimp [s] at hmul
    rw [div_mul_cancel₀ _ hq_pos.ne', div_mul_cancel₀ _ hq_pos.ne'] at hmul
    exact_mod_cast hmul
  have hf_sub_s :
      Finset.univ.image (unitOrbitPt ((i : ℝ) / q) q) ⊆ Finset.univ.image s := by
    rintro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    rw [unitOrbitPt_rat_eq_mod hq q k]
    exact Finset.mem_image.mpr ⟨⟨k.1 * i % q, Nat.mod_lt _ hq⟩, Finset.mem_univ _, rfl⟩
  have hf_eq_s :
      Finset.univ.image (unitOrbitPt ((i : ℝ) / q) q) = Finset.univ.image s := by
    refine Finset.eq_of_subset_of_card_le hf_sub_s ?_
    rw [Finset.card_image_of_injective _ hs_inj,
      Finset.card_image_of_injective _ (injective_unitOrbitPt_of_rat hq hcop le_rfl)]
  refine Finset.Subset.antisymm ?_ ?_
  · rintro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    rw [unitOrbitPt_rat_eq_mod hq N k]
    exact Finset.mem_image.mpr ⟨⟨k.1 * i % q, Nat.mod_lt _ hq⟩, Finset.mem_univ _, rfl⟩
  · rw [← hf_eq_s]
    rintro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨⟨k.1, lt_of_lt_of_le k.isLt hqN⟩, Finset.mem_univ _, ?_⟩
    simp [unitOrbitPt_def]

/-- For `2 ≤ N` and `Nat.Coprime i N`, the sorted unit-circle points for `θ = i / N` are
`r / N`. -/
theorem threeGapUnitSorted_of_coprime {i N : ℕ} (hN : 2 ≤ N) (hcop : Nat.Coprime i N)
    (hinj : Function.Injective (unitOrbitPt ((i : ℝ) / N) N)) (r : Fin N) :
    threeGapUnitSorted ((i : ℝ) / N) hN hinj r = (r : ℝ) / N := by
  let s : Fin N → ℝ := fun k ↦ (k : ℝ) / N
  have hs : StrictMono s := fun a b hab ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)
  have himg : Finset.univ.image s = Finset.univ.image (unitOrbitPt ((i : ℝ) / N) N) :=
    (image_unitOrbitPt_coprime_div_le (by omega) le_rfl hcop).symm
  exact congrFun (threeGapUnitSorted_eq_of_strictMono_of_image_eq hN hinj hs himg) r

/-- For `2 ≤ N` and `Nat.Coprime i N`, all unit-circle gaps at `θ = i / N` equal `1 / N`. -/
theorem threeGapUnitDist_uniform_of_coprime {i N : ℕ} (hN : 2 ≤ N) (hcop : Nat.Coprime i N)
    (hinj : Function.Injective (unitOrbitPt ((i : ℝ) / N) N)) (r : Fin N) :
    threeGapUnitDist ((i : ℝ) / N) hN hinj r = 1 / N := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp r.isLt) with hr | hr
  · rw [threeGapUnitDist_of_lt _ hN hinj hr, threeGapUnitSorted_of_coprime hN hcop hinj,
      threeGapUnitSorted_of_coprime hN hcop hinj]
    push_cast; field_simp [hN0]; ring
  · have hrl : r = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hrl, threeGapUnitDist_last, threeGapUnitSorted_of_coprime hN hcop hinj]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    dsimp only; rw [hcast]; field_simp [hN0]; ring

/-- For `2 ≤ N` and `Nat.Coprime i N`, all rescaled gaps `threeGapDist` at `θ = i / N` equal
`1`. -/
theorem threeGapDist_uniform_of_coprime {i N : ℕ} (hN : 2 ≤ N) (hcop : Nat.Coprime i N)
    (hinj : Function.Injective (unitOrbitPt ((i : ℝ) / N) N)) (r : Fin N) :
    threeGapDist ((i : ℝ) / N) hN hinj r = 1 := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [threeGapDist_def, threeGapUnitDist_uniform_of_coprime hN hcop hinj r]
  field_simp [hN0]

/-- For `2 ≤ N` and `Nat.Coprime i N`, every eigenvalue of the single unit-cell matrix at
`θ = i / N` satisfies `|localisationFactor| = 1`. -/
theorem abs_localisationFactor_eq_one_of_coprime_div_N {i N : ℕ} (hN : 2 ≤ N)
    (hcop : Nat.Coprime i N) (hinj : Function.Injective (unitOrbitPt ((i : ℝ) / N) N))
    {ωSq : ℝ}
    (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hN (threeGapDist ((i : ℝ) / N) hN hinj))) :
    |localisationFactor hN (threeGapDist ((i : ℝ) / N) hN hinj) ωSq| = 1 :=
  abs_localisationFactor_eq_one_of_const_dist hN one_pos
    (threeGapDist_uniform_of_coprime hN hcop hinj) hω

/-- For `2 ≤ q ≤ N` and `Nat.Coprime i q`, the deduplicated `q`-mass unit cell of length `N` at
`θ = i / q` has uniform spacing `N / q`, so every eigenvalue satisfies
`|localisationFactor| = 1`. -/
theorem abs_localisationFactor_eq_one_of_coprime_div_le {i q N : ℕ} (hq : 2 ≤ q) (hqN : q ≤ N)
    (hcop : Nat.Coprime i q) (hinjq : Function.Injective (unitOrbitPt ((i : ℝ) / q) q))
    {ωSq : ℝ}
    (hω : ωSq ∈ spectrum ℝ (unitCellMatrix hq
      (fun r : Fin q ↦ (N : ℝ) * threeGapUnitDist ((i : ℝ) / q) hq hinjq r))) :
    |localisationFactor hq
      (fun r : Fin q ↦ (N : ℝ) * threeGapUnitDist ((i : ℝ) / q) hq hinjq r) ωSq| = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hd : ∀ r : Fin q,
      (N : ℝ) * threeGapUnitDist ((i : ℝ) / q) hq hinjq r = (N : ℝ) / q := fun r ↦ by
    rw [threeGapUnitDist_uniform_of_coprime hq hcop hinjq r, mul_one_div]
  exact abs_localisationFactor_eq_one_of_const_dist hq (div_pos hNpos hqpos) hd hω

/-- For any rational `θ = i / j ∈ (0, 1)` with `1 ≤ i < j ≤ N`, setting `q = j / gcd i j` yields
`2 ≤ q ≤ N`, `unitOrbitPt θ N` takes the `q` uniform values `r / q`, and every eigenvalue of the
deduplicated `q`-mass unit cell has `|localisationFactor| = 1`. -/
theorem abs_localisationFactor_eq_one_of_rat_lt {i j N : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjN : j ≤ N) :
    let g := Nat.gcd i j
    let q := j / g
    ∃ (hq : 2 ≤ q) (hinjq : Function.Injective (unitOrbitPt ((i : ℝ) / j) q)),
      q ≤ N ∧
      Finset.univ.image (unitOrbitPt ((i : ℝ) / j) N) =
        Finset.univ.image (fun r : Fin q ↦ (r : ℝ) / q) ∧
      ∀ ωSq ∈ spectrum ℝ (unitCellMatrix hq
        (fun r : Fin q ↦ (N : ℝ) * threeGapUnitDist ((i : ℝ) / j) hq hinjq r)),
        |localisationFactor hq
          (fun r : Fin q ↦ (N : ℝ) * threeGapUnitDist ((i : ℝ) / j) hq hinjq r) ωSq| = 1 := by
  intro g q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left j hi
  let i' := i / g
  have hi_eq : i' * g = i := Nat.div_mul_cancel (Nat.gcd_dvd_left i j)
  have hj_eq : q * g = j := Nat.div_mul_cancel (Nat.gcd_dvd_right i j)
  have hi'_lt_q : i' < q := by nlinarith
  have hi'_pos : 1 ≤ i' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left i j)) hg_pos
  have hq2 : 2 ≤ q := by omega
  have hqN : q ≤ N := le_trans (Nat.div_le_self j g) hjN
  have hcop : Nat.Coprime i' q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hθ : (i : ℝ) / j = (i' : ℝ) / q := by
    have hg0 : (g : ℝ) ≠ 0 := by positivity
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    rw [show (i : ℝ) = (i' : ℝ) * g by exact_mod_cast hi_eq.symm,
      show (j : ℝ) = (q : ℝ) * g by exact_mod_cast hj_eq.symm]
    field_simp [hg0, hq0]
  have hinjq : Function.Injective (unitOrbitPt ((i : ℝ) / j) q) := by
    rw [hθ]; exact injective_unitOrbitPt_of_rat (by omega) hcop le_rfl
  refine ⟨hq2, hinjq, hqN, ?_, ?_⟩
  · rw [hθ]; exact image_unitOrbitPt_coprime_div_le (by omega) hqN hcop
  · intro ωSq hω
    have hinjq' : Function.Injective (unitOrbitPt ((i' : ℝ) / q) q) :=
      injective_unitOrbitPt_of_rat (by omega) hcop le_rfl
    have hd_eq :
        (fun r : Fin q ↦ (N : ℝ) * threeGapUnitDist ((i : ℝ) / j) hq2 hinjq r) =
          fun r : Fin q ↦ (N : ℝ) * threeGapUnitDist ((i' : ℝ) / q) hq2 hinjq' r := by
      ext r; rw [threeGapUnitDist_congr hq2 hθ hinjq hinjq']
    rw [hd_eq] at hω ⊢
    exact abs_localisationFactor_eq_one_of_coprime_div_le hq2 hqN hcop hinjq' hω

end SinglyPeriodicUniform

section TrigSequences

private noncomputable def seqS (φ k : ℝ) : ℝ :=
  Real.sin ((k + 1 / 2) * φ) / Real.sin (φ / 2)

private noncomputable def seqT (j : ℕ) (φ k : ℝ) : ℝ :=
  2 * (-1 : ℝ) ^ j * Real.sin (k * φ) / Real.sin φ

private lemma sin_rec_id (x φ : ℝ) :
    Real.sin (x - φ) + Real.sin (x + φ) = 2 * Real.cos φ * Real.sin x := by
  rw [Real.sin_sub, Real.sin_add]; ring

private lemma seqS_rec (φ k : ℝ) :
    seqS φ (k - 1) + seqS φ (k + 1) = 2 * Real.cos φ * seqS φ k := by
  dsimp [seqS]
  rw [show (k - 1 + 1 / 2) * φ = (k + 1 / 2) * φ - φ by ring,
    show (k + 1 + 1 / 2) * φ = (k + 1 / 2) * φ + φ by ring, ← add_div, sin_rec_id]
  ring

private lemma seqT_rec (j : ℕ) (φ k : ℝ) :
    seqT j φ (k - 1) + seqT j φ (k + 1) = 2 * Real.cos φ * seqT j φ k := by
  dsimp [seqT]
  rw [show (k - 1) * φ = k * φ - φ by ring, show (k + 1) * φ = k * φ + φ by ring]
  calc
    2 * (-1 : ℝ) ^ j * Real.sin (k * φ - φ) / Real.sin φ +
        2 * (-1 : ℝ) ^ j * Real.sin (k * φ + φ) / Real.sin φ
      = 2 * (-1 : ℝ) ^ j * (Real.sin (k * φ - φ) + Real.sin (k * φ + φ)) / Real.sin φ := by ring
    _ = 2 * (-1 : ℝ) ^ j * (2 * Real.cos φ * Real.sin (k * φ)) / Real.sin φ := by
        rw [sin_rec_id (k * φ) φ]
    _ = 2 * Real.cos φ * (2 * (-1 : ℝ) ^ j * Real.sin (k * φ) / Real.sin φ) := by ring

private lemma seqS_zero {φ : ℝ} (h : Real.sin (φ / 2) ≠ 0) : seqS φ 0 = 1 := by
  dsimp [seqS]; rw [zero_add, one_div, mul_comm, ← div_eq_mul_inv, div_self h]

private lemma seqS_neg_one {φ : ℝ} (h : Real.sin (φ / 2) ≠ 0) : seqS φ (-1) = -1 := by
  dsimp [seqS]; rw [show (-1 + 1 / 2 : ℝ) * φ = -(φ / 2) by ring, Real.sin_neg, neg_div, div_self h]

private lemma seqS_m_sub_one {m j : ℕ} {φ : ℝ} (hmφ : (m : ℝ) * φ = j * Real.pi)
    (h : Real.sin (φ / 2) ≠ 0) : seqS φ ((m : ℝ) - 1) = -(-1 : ℝ) ^ j := by
  dsimp [seqS]
  rw [show ((m : ℝ) - 1 + 1 / 2) * φ = (m : ℝ) * φ - φ / 2 by ring, hmφ,
    Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  field_simp [h]; ring

private lemma seqS_m {m j : ℕ} {φ : ℝ} (hmφ : (m : ℝ) * φ = j * Real.pi)
    (h : Real.sin (φ / 2) ≠ 0) : seqS φ m = (-1 : ℝ) ^ j := by
  dsimp [seqS]
  rw [show ((m : ℝ) + 1 / 2) * φ = (m : ℝ) * φ + φ / 2 by ring, hmφ,
    Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  field_simp [h]; ring

private lemma seqT_zero (j : ℕ) (φ : ℝ) : seqT j φ 0 = 0 := by simp [seqT]

private lemma seqT_one (j : ℕ) {φ : ℝ} (h : Real.sin φ ≠ 0) :
    seqT j φ 1 = 2 * (-1 : ℝ) ^ j := by
  dsimp [seqT]; rw [one_mul, mul_div_cancel_right₀ _ h]

private lemma seqT_m {m j : ℕ} {φ : ℝ} (hmφ : (m : ℝ) * φ = j * Real.pi) :
    seqT j φ m = 0 := by
  dsimp [seqT]; rw [hmφ, Real.sin_nat_mul_pi, mul_zero, zero_div]

private lemma seqT_m_sub_one {m j : ℕ} {φ : ℝ} (hmφ : (m : ℝ) * φ = j * Real.pi)
    (h : Real.sin φ ≠ 0) : seqT j φ ((m : ℝ) - 1) = -2 := by
  dsimp [seqT]
  rw [show ((m : ℝ) - 1) * φ = (m : ℝ) * φ - φ by ring, hmφ,
    Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp [h]
  rw [show (-1 : ℝ) ^ j * (0 * Real.cos φ - (-1 : ℝ) ^ j * Real.sin φ) =
    -(((-1 : ℝ) ^ j) ^ 2) * Real.sin φ by ring, hsq]
  ring

private lemma special_angle_sin_ne_zero {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) :
    let φ : ℝ := 2 * Real.pi * j / (2 * m)
    Real.sin (φ / 2) ≠ 0 ∧ Real.sin φ ≠ 0 ∧ (m : ℝ) * φ = j * Real.pi := by
  intro φ
  have hm0 : (0 : ℝ) < m := by positivity
  have hφ_pos : 0 < φ := by dsimp [φ]; positivity
  have hφ_lt : φ < Real.pi := by
    dsimp [φ]; rw [div_lt_iff₀ (by positivity)]
    have hjmR : (j : ℝ) < m := by exact_mod_cast (by omega : j < m)
    nlinarith [Real.pi_pos]
  refine ⟨(Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne',
    (Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt).ne', ?_⟩
  dsimp [φ]; field_simp [hm0.ne']

end TrigSequences

section EvenSpecialAngle

/-- Coprimality `Nat.Coprime (2 * m - 1) (4 * m)` for `1 ≤ m`. -/
theorem coprime_even_half_sub_one (m : ℕ) (hm : 1 ≤ m) : Nat.Coprime (2 * m - 1) (4 * m) := by
  have h2m : Nat.Coprime (2 * m - 1) (2 * m) := by
    rw [show 2 * m = (2 * m - 1) + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have h2 : Nat.Coprime (2 * m - 1) 2 := by
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega]
    exact Nat.Coprime.symm (Nat.coprime_two_left.mpr (by simp))
  rw [show 4 * m = 2 * (2 * m) by ring]
  exact h2.mul_right h2m

/-- For even `N ≥ 2`, the orbit at `θ = (N - 1) / (2 * N)` is injective. -/
theorem injective_unitOrbitPt_even_special {N : ℕ} (hN : 2 ≤ N) (heven : Even N) :
    Function.Injective (unitOrbitPt ((N - 1 : ℝ) / (2 * N)) N) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hθ : (((m + m : ℕ) : ℝ) - 1) / (2 * ((m + m : ℕ) : ℝ)) =
      ((2 * m - 1 : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ) := by
    have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; push_cast; ring
  rw [hθ, show m + m = 2 * m by ring]
  exact injective_unitOrbitPt_of_rat (by omega) (coprime_even_half_sub_one m hm) (by omega)

/-- Explicit sorted point sequence on `[0, 1)` for `N = 2 * m` and `θ = (2 * m - 1) / (4 * m)`. -/
noncomputable def evenSpecialSorted (m : ℕ) (i : Fin (2 * m)) : ℝ :=
  if i.1 = 0 then 0
  else if i.1 ≤ m then (2 * (i.1 : ℝ) - 1) / (4 * (m : ℝ))
  else (i.1 : ℝ) / (2 * (m : ℝ))

/-- Definitional equation for `evenSpecialSorted`. -/
theorem evenSpecialSorted_def (m : ℕ) (i : Fin (2 * m)) :
    evenSpecialSorted m i =
      if i.1 = 0 then 0
      else if i.1 ≤ m then (2 * (i.1 : ℝ) - 1) / (4 * (m : ℝ))
      else (i.1 : ℝ) / (2 * (m : ℝ)) := by
  rw [evenSpecialSorted]

private lemma evenSpecialSorted_zero (m : ℕ) (h : 0 < 2 * m) :
    evenSpecialSorted m ⟨0, h⟩ = 0 := by
  rw [evenSpecialSorted_def, ite_eq_left rfl]

private lemma evenSpecialSorted_of_le (m r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m) (hr : r < 2 * m) :
    evenSpecialSorted m ⟨r, hr⟩ = (2 * (r : ℝ) - 1) / (4 * (m : ℝ)) := by
  rw [evenSpecialSorted_def, ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]

private lemma evenSpecialSorted_of_gt (m r : ℕ) (hrm : m < r) (hr : r < 2 * m) :
    evenSpecialSorted m ⟨r, hr⟩ = (r : ℝ) / (2 * (m : ℝ)) := by
  rw [evenSpecialSorted_def, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]

/-- `evenSpecialSorted m` is strictly increasing for `1 ≤ m`. -/
theorem strictMono_evenSpecialSorted {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (evenSpecialSorted m) := by
  intro a b hab
  have hm0 : (0 : ℝ) < m := by positivity
  rw [evenSpecialSorted_def, evenSpecialSorted_def]
  by_cases ha0 : a.1 = 0
  · have hb0 : b.1 ≠ 0 := by have : a.1 < b.1 := hab; omega
    rw [ite_eq_left ha0, ite_eq_right hb0]
    by_cases hbm : b.1 ≤ m
    · rw [ite_eq_left hbm]
      have hb1 : (1 : ℝ) ≤ b.1 := by exact_mod_cast (by omega : 1 ≤ b.1)
      exact div_pos (by linarith) (by positivity)
    · rw [ite_eq_right hbm]
      have hb1 : (0 : ℝ) < b.1 := by exact_mod_cast (by omega : 0 < b.1)
      positivity
  · have hb0 : b.1 ≠ 0 := by have : a.1 < b.1 := hab; omega
    rw [ite_eq_right ha0, ite_eq_right hb0]
    by_cases ham : a.1 ≤ m <;> by_cases hbm : b.1 ≤ m
    · rw [ite_eq_left ham, ite_eq_left hbm]
      exact div_lt_div_of_pos_right (by linarith [show (a.1 : ℝ) < b.1 from Nat.cast_lt.mpr hab])
        (by positivity)
    · rw [ite_eq_left ham, ite_eq_right hbm]
      have haR : (a.1 : ℝ) ≤ m := Nat.cast_le.mpr ham
      have hbR : (m : ℝ) + 1 ≤ b.1 := by exact_mod_cast (by omega : m + 1 ≤ b.1)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · exfalso; have : a.1 < b.1 := hab; omega
    · rw [ite_eq_right ham, ite_eq_right hbm]
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)

private lemma orbit_even_special_mem_image {m : ℕ} (hm : 1 ≤ m) (k : Fin (2 * m)) :
    unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m) k ∈
      Finset.univ.image (evenSpecialSorted m) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hθ_cast : (2 * (m : ℝ) - 1) / (4 * (m : ℝ)) =
      ((2 * m - 1 : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ) := by
    have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; push_cast; ring
  rw [hθ_cast, unitOrbitPt_rat_eq_mod (by omega : 0 < 4 * m) (2 * m) k]
  rcases Nat.even_or_odd k.1 with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hs_eq : k.1 = 2 * s := by omega
    rcases eq_or_ne s 0 with rfl | hs0
    · refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [evenSpecialSorted_zero m (by omega), hs_eq]; simp
    · have hs_lt : s < m := by have := k.isLt; omega
      have hrem : k.1 * (2 * m - 1) % (4 * m) = 2 * (2 * m - s) := by
        have h1 : k.1 * (2 * m - 1) = (4 * m) * (s - 1) + 2 * (2 * m - s) := by
          rw [hs_eq]
          zify [show 1 ≤ s by omega, show s ≤ 2 * m by omega, show 1 ≤ 2 * m by omega]
          ring
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      refine Finset.mem_image.mpr ⟨⟨2 * m - s, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [evenSpecialSorted_of_gt m (2 * m - s) (by omega) (by omega), hrem]
      push_cast [show s ≤ 2 * m by omega]; field_simp [hm0.ne']; ring
  · have hs_lt : s < m := by have := k.isLt; omega
    have hrem : k.1 * (2 * m - 1) % (4 * m) = 2 * (m - s) - 1 := by
      have h1 : k.1 * (2 * m - 1) = (4 * m) * s + (2 * (m - s) - 1) := by
        rw [hs]
        zify [show s ≤ m by omega, show 1 ≤ 2 * (m - s) by omega, show 1 ≤ 2 * m by omega]
        ring
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    refine Finset.mem_image.mpr ⟨⟨m - s, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [evenSpecialSorted_of_le m (m - s) (by omega) (by omega) (by omega), hrem]
    have hcast1 : ((2 * (m - s) - 1 : ℕ) : ℝ) = 2 * ((m - s : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast1]; push_cast; ring

/-- The image of `evenSpecialSorted m` equals the orbit image at `θ = (2 * m - 1) / (4 * m)`. -/
theorem image_evenSpecialSorted {m : ℕ} (hm : 1 ≤ m)
    (hinj : Function.Injective (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m))) :
    Finset.univ.image (evenSpecialSorted m) =
      Finset.univ.image (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m)) := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact orbit_even_special_mem_image hm k
  · rw [Finset.card_image_of_injective _ (strictMono_evenSpecialSorted hm).injective,
      Finset.card_image_of_injective _ hinj]

/-- Identification of `threeGapUnitSorted` with `evenSpecialSorted m` for `N = 2 * m` and
`θ = (2 * m - 1) / (4 * m)`. -/
theorem threeGapUnitSorted_even_special {m : ℕ} (hm : 1 ≤ m)
    (hinj : Function.Injective (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m))) :
    threeGapUnitSorted ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (by omega : 2 ≤ 2 * m) hinj =
      evenSpecialSorted m :=
  threeGapUnitSorted_eq_of_strictMono_of_image_eq (by omega) hinj
    (strictMono_evenSpecialSorted hm) (image_evenSpecialSorted hm hinj)

/-- Exact inter-mass distances for `N = 2 * m` (`2 ≤ m`) and `θ = (2 * m - 1) / (4 * m)`:
`d_0 = 1/2`, `d_m = 3/2`, and `d_r = 1` elsewhere. -/
theorem threeGapDist_even_special {m : ℕ} (hm : 2 ≤ m)
    (hinj : Function.Injective (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m))) :
    let d := threeGapDist ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (by omega : 2 ≤ 2 * m) hinj
    d ⟨0, by omega⟩ = 1 / 2 ∧
    (∀ r : Fin (2 * m), 1 ≤ r.1 → r.1 < m → d r = 1) ∧
    d ⟨m, by omega⟩ = 3 / 2 ∧
    (∀ r : Fin (2 * m), m < r.1 → d r = 1) := by
  intro d
  have hm0 : (0 : ℝ) < m := by positivity
  have hsort := congrFun (threeGapUnitSorted_even_special (by omega : 1 ≤ m) hinj)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [d]
    rw [threeGapDist_def, threeGapUnitDist_of_lt _ _ hinj (by dsimp; omega)]
    dsimp only
    rw [hsort, hsort, evenSpecialSorted_zero m (by omega),
      evenSpecialSorted_of_le m 1 le_rfl (by omega) (by omega)]
    push_cast; field_simp [hm0.ne']; ring
  · intro r hr1 hrm
    have hr_lt : r.1 + 1 < 2 * m := by omega
    dsimp [d]
    rw [threeGapDist_def, threeGapUnitDist_of_lt _ _ hinj hr_lt, hsort, hsort,
      evenSpecialSorted_of_le m (r.1 + 1) (by omega) (by omega) hr_lt,
      show r = ⟨r.1, r.isLt⟩ from rfl,
      evenSpecialSorted_of_le m r.1 hr1 (by omega) r.isLt]
    push_cast; field_simp [hm0.ne']; ring
  · dsimp [d]
    rw [threeGapDist_def, threeGapUnitDist_of_lt _ _ hinj (by dsimp; omega)]
    dsimp only
    rw [hsort, hsort, evenSpecialSorted_of_gt m (m + 1) (by omega) (by omega),
      evenSpecialSorted_of_le m m (by omega) le_rfl (by omega)]
    push_cast; field_simp [hm0.ne']; ring
  · intro r hrm
    dsimp [d]
    rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp r.isLt) with hr | hr
    · rw [threeGapDist_def, threeGapUnitDist_of_lt _ _ hinj hr, hsort, hsort,
        evenSpecialSorted_of_gt m (r.1 + 1) (by omega) hr, show r = ⟨r.1, r.isLt⟩ from rfl,
        evenSpecialSorted_of_gt m r.1 hrm r.isLt]
      push_cast; field_simp [hm0.ne']; ring
    · have hrl : r = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hrl, threeGapDist_def, threeGapUnitDist_last, hsort,
        evenSpecialSorted_of_gt m (2 * m - 1) (by omega) (by omega)]
      have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]; push_cast; field_simp [hm0.ne']; ring

/-- Closed-form eigenvector `evenSpecialVec m j` for even unit cells (`2 ≤ m`, `1 ≤ j ≤ m - 1`).
-/
noncomputable def evenSpecialVec (m j : ℕ) (n : Fin (2 * m - 1)) : ℝ :=
  let φ : ℝ := 2 * Real.pi * j / (2 * m)
  if n.1 < m then seqS φ n.1
  else seqT j φ ((n.1 : ℝ) - m + 1)

/-- Definitional equation for `evenSpecialVec`. -/
theorem evenSpecialVec_def (m j : ℕ) (n : Fin (2 * m - 1)) :
    evenSpecialVec m j n =
      let φ : ℝ := 2 * Real.pi * j / (2 * m)
      if n.1 < m then Real.sin ((n.1 + 1 / 2) * φ) / Real.sin (φ / 2)
      else 2 * (-1 : ℝ) ^ j * Real.sin (((n.1 : ℝ) - m + 1) * φ) / Real.sin φ := by
  rw [evenSpecialVec]; rfl

private lemma evenSpecialVec_lt (m j r : ℕ) (hrm : r < m) (hr : r < 2 * m - 1) :
    evenSpecialVec m j ⟨r, hr⟩ = seqS (2 * Real.pi * j / (2 * m)) r := by
  rw [evenSpecialVec, ite_eq_left hrm]

private lemma evenSpecialVec_ge (m j r : ℕ) (hmr : m ≤ r) (hr : r < 2 * m - 1) :
    evenSpecialVec m j ⟨r, hr⟩ = seqT j (2 * Real.pi * j / (2 * m)) ((r : ℝ) - m + 1) := by
  rw [evenSpecialVec, ite_eq_right (by dsimp; omega)]

/-- `evenSpecialVec m j` has first component `1` for `2 ≤ m` and `1 ≤ j ≤ m - 1`. -/
theorem evenSpecialVec_zero {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) :
    evenSpecialVec m j ⟨0, by omega⟩ = 1 := by
  obtain ⟨hs, _, _⟩ := special_angle_sin_ne_zero hm hj1 hjm
  rw [evenSpecialVec_lt m j 0 (by omega) (by omega), Nat.cast_zero]
  exact seqS_zero hs

/-- `evenSpecialVec m j` is nonzero for `2 ≤ m` and `1 ≤ j ≤ m - 1`. -/
theorem evenSpecialVec_ne_zero {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) :
    evenSpecialVec m j ≠ 0 := by
  intro h0
  have h := congrFun h0 ⟨0, by omega⟩
  rw [evenSpecialVec_zero hm hj1 hjm, Pi.zero_apply] at h
  exact one_ne_zero h

/-- `evenSpecialVec m j` has final component `-2` for `2 ≤ m` and `1 ≤ j ≤ m - 1`. -/
theorem evenSpecialVec_last {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) :
    evenSpecialVec m j ⟨2 * m - 2, by omega⟩ = -2 := by
  obtain ⟨_, ht, hmφ⟩ := special_angle_sin_ne_zero hm hj1 hjm
  rw [evenSpecialVec_ge m j (2 * m - 2) (by omega) (by omega)]
  have hcast : ((2 * m - 2 : ℕ) : ℝ) - m + 1 = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  exact seqT_m_sub_one hmφ ht

private lemma periodicDist_even_special {m : ℕ} (hm : 2 ≤ m)
    (hinj : Function.Injective (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m)))
    (k : ℕ) (hk : k < 2 * m) :
    let d := threeGapDist ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (by omega : 2 ≤ 2 * m) hinj
    periodicDist (by omega : 2 ≤ 2 * m) d k =
      if k = 0 then 1 / 2 else if k = m then 3 / 2 else 1 := by
  intro d
  obtain ⟨hd0, hd_lt, hdm, hd_gt⟩ := threeGapDist_even_special hm hinj
  rw [periodicDist_coe _ _ ⟨k, hk⟩]
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [ite_eq_left rfl]; exact hd0
  · rw [ite_eq_right hk0]
    rcases eq_or_ne k m with rfl | hkm
    · rw [ite_eq_left rfl]; exact hdm
    · rw [ite_eq_right hkm]
      rcases lt_or_gt_of_ne hkm with hlt | hgt
      · exact hd_lt ⟨k, hk⟩ (by dsimp; omega) hlt
      · exact hd_gt ⟨k, hk⟩ hgt

/-- `evenSpecialVec m j` is an eigenvector of `unitCellMatrix` with eigenvalue
`2 - 2 * cos (2 * π * j / (2 * m))`. -/
theorem unitCellMatrix_mulVec_evenSpecialVec {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j)
    (hjm : j ≤ m - 1)
    (hinj : Function.Injective (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m))) :
    let d := threeGapDist ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (by omega : 2 ≤ 2 * m) hinj
    unitCellMatrix (by omega : 2 ≤ 2 * m) d *ᵥ evenSpecialVec m j =
      (2 - 2 * Real.cos (2 * Real.pi * j / (2 * m))) • evenSpecialVec m j := by
  intro d
  let φ : ℝ := 2 * Real.pi * j / (2 * m)
  obtain ⟨hs, ht, hmφ⟩ := special_angle_sin_ne_zero hm hj1 hjm
  have hS_rec := seqS_rec φ
  have hT_rec := seqT_rec j φ
  have hS0 := seqS_zero hs
  have hSn1 := seqS_neg_one hs
  have hSm1 := seqS_m_sub_one hmφ hs
  have hSm := seqS_m hmφ hs
  have hT0 := seqT_zero j φ
  have hT1 := seqT_one j ht
  have hTm := seqT_m hmφ
  ext n
  rw [unitCellMatrix_def, springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
    periodicDist_even_special hm hinj n.1 (by omega),
    periodicDist_even_special hm hinj (n.1 + 1) (by omega)]
  by_cases hnm : n.1 < m
  · have hvn : evenSpecialVec m j n = seqS φ n.1 :=
      show evenSpecialVec m j ⟨n.1, n.isLt⟩ = _ from evenSpecialVec_lt m j n.1 hnm n.isLt
    rw [hvn]
    rcases eq_or_ne n.1 0 with hn0 | hn0
    · have hn1_lt : n.1 + 1 < 2 * m - 1 := by omega
      have hvn1 := evenSpecialVec_lt m j (n.1 + 1) (by omega) hn1_lt
      rw [dite_eq_right (by omega), dite_eq_left hn1_lt, hvn1,
        ite_eq_left hn0, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hrec0 := hS_rec 0
      rw [zero_sub, zero_add, hS0, hSn1] at hrec0
      have hvn0 : (n.1 : ℝ) = 0 := by exact_mod_cast hn0
      rw [hvn0, Nat.cast_add, Nat.cast_one, hvn0, zero_add, hS0]
      linarith
    · rw [dite_eq_left (by omega)]
      have hvn_prev : evenSpecialVec m j ⟨n.1 - 1, by omega⟩ = seqS φ ((n.1 : ℝ) - 1) := by
        rw [evenSpecialVec_lt m j (n.1 - 1) (by omega) (by omega),
          show ((n.1 - 1 : ℕ) : ℝ) = (n.1 : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; simp]
      have hn1_lt : n.1 + 1 < 2 * m - 1 := by omega
      rw [dite_eq_left hn1_lt, hvn_prev]
      by_cases hn_last1 : n.1 + 1 = m
      · have hvn1 : evenSpecialVec m j ⟨n.1 + 1, hn1_lt⟩ = seqT j φ 1 := by
          rw [evenSpecialVec_ge m j (n.1 + 1) (by omega) hn1_lt,
            show ((n.1 + 1 : ℕ) : ℝ) - m + 1 = 1 by push_cast [hn_last1]; ring]
        rw [hvn1, ite_eq_right hn0, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left hn_last1]
        have hnm1 : (n.1 : ℝ) = (m : ℝ) - 1 := by
          have : ((n.1 + 1 : ℕ) : ℝ) = m := by exact_mod_cast hn_last1
          push_cast at this; linarith
        have hrec := hS_rec ((m : ℝ) - 1)
        rw [show (m : ℝ) - 1 + 1 = m by ring, hSm1, hSm] at hrec
        rw [hnm1, hSm1, hT1]; linarith
      · have hvn1 : evenSpecialVec m j ⟨n.1 + 1, hn1_lt⟩ = seqS φ ((n.1 : ℝ) + 1) := by
          rw [evenSpecialVec_lt m j (n.1 + 1) (by omega) hn1_lt]; push_cast; rfl
        rw [hvn1, ite_eq_right hn0, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right hn_last1]
        have hrec := hS_rec n.1; linarith
  · have hvn : evenSpecialVec m j n = seqT j φ ((n.1 : ℝ) - m + 1) :=
      show evenSpecialVec m j ⟨n.1, n.isLt⟩ = _ from evenSpecialVec_ge m j n.1 (by omega) n.isLt
    rw [hvn]
    have hnext :
        (if hi1 : n.1 + 1 < 2 * m - 1 then
          -(1 / (if n.1 + 1 = 0 then 1 / 2 else if n.1 + 1 = m then 3 / 2 else 1)) *
            evenSpecialVec m j ⟨n.1 + 1, hi1⟩ else 0) =
          -(seqT j φ ((n.1 : ℝ) - m + 2)) := by
      by_cases hi1 : n.1 + 1 < 2 * m - 1
      · rw [dite_eq_left hi1, ite_eq_right (by omega), ite_eq_right (by omega),
          evenSpecialVec_ge m j (n.1 + 1) (by omega) hi1,
          show ((n.1 + 1 : ℕ) : ℝ) - m + 1 = (n.1 : ℝ) - m + 2 by push_cast; ring]
        ring
      · rw [dite_eq_right hi1]
        have hn_eq : n.1 = 2 * m - 2 := by omega
        have harg : (n.1 : ℝ) - m + 2 = m := by
          rw [hn_eq, Nat.cast_sub (by omega)]; push_cast; ring
        rw [harg, hTm, neg_zero]
    rw [hnext, ite_eq_right (by omega)]
    by_cases hnm_eq : n.1 = m
    · have hvn_prev : evenSpecialVec m j ⟨n.1 - 1, by omega⟩ = seqS φ ((m : ℝ) - 1) := by
        rw [evenSpecialVec_lt m j (n.1 - 1) (by omega) (by omega),
          show ((n.1 - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by rw [hnm_eq, Nat.cast_sub (by omega)]; simp]
      rw [dite_eq_left (by omega), hvn_prev, ite_eq_left hnm_eq, ite_eq_right (by omega),
        ite_eq_right (by omega)]
      have harg0 : (n.1 : ℝ) - m + 1 = 1 := by rw [hnm_eq]; ring
      have harg2 : (n.1 : ℝ) - m + 2 = 2 := by rw [hnm_eq]; ring
      have hrec := hT_rec 1
      rw [sub_self, hT0, zero_add, show (1 : ℝ) + 1 = 2 by ring, hT1] at hrec
      rw [harg0, harg2, hSm1, hT1]; linarith
    · have hvn_prev : evenSpecialVec m j ⟨n.1 - 1, by omega⟩ = seqT j φ ((n.1 : ℝ) - m) := by
        rw [evenSpecialVec_ge m j (n.1 - 1) (by omega) (by omega),
          show ((n.1 - 1 : ℕ) : ℝ) - m + 1 = (n.1 : ℝ) - m by
            rw [Nat.cast_sub (by omega)]; push_cast; ring]
      rw [dite_eq_left (by omega), hvn_prev, ite_eq_right hnm_eq, ite_eq_right (by omega),
        ite_eq_right (by omega)]
      have hrec := hT_rec ((n.1 : ℝ) - m + 1)
      rw [show (n.1 : ℝ) - m + 1 - 1 = (n.1 : ℝ) - m by ring,
        show (n.1 : ℝ) - m + 1 + 1 = (n.1 : ℝ) - m + 2 by ring] at hrec
      linarith

/-- For even `N ≥ 2`, at `θ = (N - 1) / (2 * N)`, every `ωSq = 2 - 2 * cos (2 * π * j / N)`
(`1 ≤ j ≤ N / 2 - 1`) is an eigenvalue of `unitCellMatrix` with `localisationFactor = 1` and
`|localisationFactor| = 1`. -/
theorem prop_alpha1_even {N : ℕ} (hN : 2 ≤ N) (heven : Even N)
    (hinj : Function.Injective (unitOrbitPt ((N - 1 : ℝ) / (2 * N)) N))
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N / 2 - 1) :
    let d := threeGapDist ((N - 1 : ℝ) / (2 * N)) hN hinj
    let ωSq := 2 - 2 * Real.cos (2 * Real.pi * j / N)
    ωSq ∈ spectrum ℝ (unitCellMatrix hN d) ∧
      localisationFactor hN d ωSq = 1 ∧ |localisationFactor hN d ωSq| = 1 := by
  intro d ωSq
  obtain ⟨m, rfl⟩ : ∃ m, N = 2 * m := by obtain ⟨k, hk⟩ := heven; exact ⟨k, by omega⟩
  have hm : 2 ≤ m := by omega
  have hjm : j ≤ m - 1 := by omega
  have hθ : (((2 * m : ℕ) : ℝ) - 1) / (2 * ((2 * m : ℕ) : ℝ)) =
      (2 * (m : ℝ) - 1) / (4 * (m : ℝ)) := by push_cast; ring
  have hinj' : Function.Injective (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m)) := by
    rw [← hθ]; exact hinj
  have hd_eq : d = threeGapDist ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (by omega : 2 ≤ 2 * m) hinj' :=
    threeGapDist_congr hN hθ hinj hinj'
  have hω_eq : ωSq = 2 - 2 * Real.cos (2 * Real.pi * j / (2 * m)) := by
    dsimp [ωSq]; push_cast; rfl
  have hd_pos : ∀ r : Fin (2 * m), 0 < d r := fun r ↦ threeGapDist_pos _ hN hinj r
  have hv_ne := evenSpecialVec_ne_zero hm hj1 hjm
  have hv_mul : unitCellMatrix hN d *ᵥ evenSpecialVec m j = ωSq • evenSpecialVec m j := by
    rw [hd_eq, hω_eq]; exact unitCellMatrix_mulVec_evenSpecialVec hm hj1 hjm hinj'
  have hspec : ωSq ∈ spectrum ℝ (unitCellMatrix hN d) :=
    (mem_spectrum_real_iff_exists_mulVec _ _).mpr ⟨evenSpecialVec m j, hv_ne, hv_mul⟩
  have hloc : localisationFactor hN d ωSq = 1 := by
    rw [localisationFactor_eq_of_eigenvector hN hd_pos hv_ne hv_mul]
    obtain ⟨hd0, _, _, hd_gt⟩ := threeGapDist_even_special hm hinj'
    have hdm1 := hd_gt ⟨2 * m - 1, by omega⟩ (by dsimp; omega)
    rw [hd_eq, hd0, hdm1, evenSpecialVec_zero hm hj1 hjm, evenSpecialVec_last hm hj1 hjm]
    norm_num
  exact ⟨hspec, hloc, by rw [hloc, abs_one]⟩

/-- Non-vacuity witness for `prop_alpha1_even` at `N = 4`, `θ = 3 / 8`, `j = 1`, `ωSq = 2`. -/
theorem witness_prop_alpha1_even_four :
    let hinj : Function.Injective (unitOrbitPt (3 / 8 : ℝ) 4) :=
      injective_unitOrbitPt_of_rat (by norm_num) (by norm_num : Nat.Coprime 3 8) (by omega)
    let d := threeGapDist (3 / 8 : ℝ) (by omega : 2 ≤ 4) hinj
    (2 : ℝ) ∈ spectrum ℝ (unitCellMatrix (by omega : 2 ≤ 4) d) ∧
      localisationFactor (by omega : 2 ≤ 4) d 2 = 1 ∧
        |localisationFactor (by omega : 2 ≤ 4) d 2| = 1 := by
  intro hinj d
  have hθ : (3 / 8 : ℝ) = ((4 : ℕ) - 1 : ℝ) / (2 * (4 : ℕ)) := by norm_num
  have hinj' : Function.Injective (unitOrbitPt (((4 : ℕ) - 1 : ℝ) / (2 * (4 : ℕ))) 4) :=
    injective_unitOrbitPt_even_special (by omega : 2 ≤ 4) ⟨2, rfl⟩
  have hd_eq : d = threeGapDist (((4 : ℕ) - 1 : ℝ) / (2 * (4 : ℕ))) (by omega : 2 ≤ 4) hinj' :=
    threeGapDist_congr (by omega) hθ hinj hinj'
  have hcos : 2 - 2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (4 : ℕ)) = 2 := by
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / (4 : ℕ) = Real.pi / 2 by norm_num; ring,
      Real.cos_pi_div_two]
    ring
  have hres := prop_alpha1_even (by omega : 2 ≤ 4) ⟨2, rfl⟩ hinj' (j := 1) (by omega) (by omega)
  dsimp only at hres
  rw [← hd_eq, hcos] at hres
  exact hres

end EvenSpecialAngle

section OddSpecialAngle

/-- For odd `N ≥ 3`, the orbit at `θ = (N - 2) / (2 * (N - 1))` is injective. -/
theorem injective_unitOrbitPt_odd_special {N : ℕ} (hN : 2 ≤ N) (hodd : Odd N) :
    Function.Injective (unitOrbitPt ((N - 2 : ℝ) / (2 * (N - 1))) N) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  have hθ : (((2 * m + 1 : ℕ) : ℝ) - 2) / (2 * (((2 * m + 1 : ℕ) : ℝ) - 1)) =
      ((2 * m - 1 : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ) := by
    have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; push_cast; ring
  rw [hθ]
  exact injective_unitOrbitPt_of_rat (by omega) (coprime_even_half_sub_one m hm) (by omega)

/-- Explicit sorted point sequence on `[0, 1)` for `N = 2 * m + 1` and
`θ = (2 * m - 1) / (4 * m)`. -/
noncomputable def oddSpecialSorted (m : ℕ) (i : Fin (2 * m + 1)) : ℝ :=
  if i.1 = 0 then 0
  else if i.1 ≤ m then (2 * (i.1 : ℝ) - 1) / (4 * (m : ℝ))
  else ((i.1 : ℝ) - 1) / (2 * (m : ℝ))

/-- Definitional equation for `oddSpecialSorted`. -/
theorem oddSpecialSorted_def (m : ℕ) (i : Fin (2 * m + 1)) :
    oddSpecialSorted m i =
      if i.1 = 0 then 0
      else if i.1 ≤ m then (2 * (i.1 : ℝ) - 1) / (4 * (m : ℝ))
      else ((i.1 : ℝ) - 1) / (2 * (m : ℝ)) := by
  rw [oddSpecialSorted]

private lemma oddSpecialSorted_zero (m : ℕ) :
    oddSpecialSorted m 0 = 0 := by
  rw [oddSpecialSorted_def, ite_eq_left (by simp)]

private lemma oddSpecialSorted_of_le (m r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m) (hr : r < 2 * m + 1) :
    oddSpecialSorted m ⟨r, hr⟩ = (2 * (r : ℝ) - 1) / (4 * (m : ℝ)) := by
  rw [oddSpecialSorted_def, ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]

private lemma oddSpecialSorted_of_gt (m r : ℕ) (hrm : m < r) (hr : r < 2 * m + 1) :
    oddSpecialSorted m ⟨r, hr⟩ = ((r : ℝ) - 1) / (2 * (m : ℝ)) := by
  rw [oddSpecialSorted_def, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]

/-- `oddSpecialSorted m` is strictly increasing for `1 ≤ m`. -/
theorem strictMono_oddSpecialSorted {m : ℕ} (hm : 1 ≤ m) :
    StrictMono (oddSpecialSorted m) := by
  intro a b hab
  have hm0 : (0 : ℝ) < m := by positivity
  rw [oddSpecialSorted_def, oddSpecialSorted_def]
  by_cases ha0 : a.1 = 0
  · have hb0 : b.1 ≠ 0 := by have : a.1 < b.1 := hab; omega
    rw [ite_eq_left ha0, ite_eq_right hb0]
    by_cases hbm : b.1 ≤ m
    · rw [ite_eq_left hbm]
      have hb1 : (1 : ℝ) ≤ b.1 := by exact_mod_cast (by omega : 1 ≤ b.1)
      exact div_pos (by linarith) (by positivity)
    · rw [ite_eq_right hbm]
      have hb1 : (1 : ℝ) < b.1 := by exact_mod_cast (by omega : 1 < b.1)
      exact div_pos (by linarith) (by positivity)
  · have hb0 : b.1 ≠ 0 := by have : a.1 < b.1 := hab; omega
    rw [ite_eq_right ha0, ite_eq_right hb0]
    by_cases ham : a.1 ≤ m <;> by_cases hbm : b.1 ≤ m
    · rw [ite_eq_left ham, ite_eq_left hbm]
      exact div_lt_div_of_pos_right (by linarith [show (a.1 : ℝ) < b.1 from Nat.cast_lt.mpr hab])
        (by positivity)
    · rw [ite_eq_left ham, ite_eq_right hbm]
      have haR : (a.1 : ℝ) ≤ m := Nat.cast_le.mpr ham
      have hbR : (m : ℝ) + 1 ≤ b.1 := by exact_mod_cast (by omega : m + 1 ≤ b.1)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · exfalso; have : a.1 < b.1 := hab; omega
    · rw [ite_eq_right ham, ite_eq_right hbm]
      exact div_lt_div_of_pos_right (by linarith [show (a.1 : ℝ) < b.1 from Nat.cast_lt.mpr hab])
        (by positivity)

private lemma orbit_odd_special_mem_image {m : ℕ} (hm : 1 ≤ m) (k : Fin (2 * m + 1)) :
    unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m + 1) k ∈
      Finset.univ.image (oddSpecialSorted m) := by
  have hm0 : (0 : ℝ) < m := by positivity
  by_cases hk : k.1 < 2 * m
  · have hmem := orbit_even_special_mem_image hm ⟨k.1, hk⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have hpt : unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m + 1) k =
        evenSpecialSorted m i := by
      simpa [unitOrbitPt_def] using hi.symm
    rw [hpt]
    by_cases hi0 : i.1 = 0
    · refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
      rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, evenSpecialSorted_zero m (by omega),
        oddSpecialSorted_zero]
    · by_cases him : i.1 ≤ m
      · refine Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [show i = ⟨i.1, i.isLt⟩ from rfl,
          evenSpecialSorted_of_le m i.1 (by omega) him i.isLt,
          oddSpecialSorted_of_le m i.1 (by omega) him (by omega)]
      · refine Finset.mem_image.mpr ⟨⟨i.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
        rw [show i = ⟨i.1, i.isLt⟩ from rfl,
          evenSpecialSorted_of_gt m i.1 (by omega) i.isLt,
          oddSpecialSorted_of_gt m (i.1 + 1) (by omega) (by omega)]
        push_cast; ring
  · have hk_eq : k.1 = 2 * m := by omega
    refine Finset.mem_image.mpr ⟨⟨m + 1, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [oddSpecialSorted_of_gt m (m + 1) (by omega) (by omega), unitOrbitPt_def, hk_eq]
    have hmul : ((2 * m : ℕ) : ℝ) * ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) =
        (((m - 1 : ℕ) : ℤ) : ℝ) + (1 / 2 : ℝ) := by
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
      rw [Int.cast_natCast, hcast]; push_cast; field_simp [hm0.ne']; ring
    rw [hmul, Int.fract_intCast_add, Int.fract_eq_self.mpr (by norm_num)]
    push_cast; field_simp [hm0.ne']; ring

/-- The image of `oddSpecialSorted m` equals the orbit image at `θ = (2 * m - 1) / (4 * m)`. -/
theorem image_oddSpecialSorted {m : ℕ} (hm : 1 ≤ m)
    (hinj : Function.Injective (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m + 1))) :
    Finset.univ.image (oddSpecialSorted m) =
      Finset.univ.image (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m + 1)) := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact orbit_odd_special_mem_image hm k
  · rw [Finset.card_image_of_injective _ (strictMono_oddSpecialSorted hm).injective,
      Finset.card_image_of_injective _ hinj]

/-- Identification of `threeGapUnitSorted` with `oddSpecialSorted m` for `N = 2 * m + 1` and
`θ = (2 * m - 1) / (4 * m)`. -/
theorem threeGapUnitSorted_odd_special {m : ℕ} (hm : 1 ≤ m)
    (hinj : Function.Injective (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m + 1))) :
    threeGapUnitSorted ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (by omega : 2 ≤ 2 * m + 1) hinj =
      oddSpecialSorted m :=
  threeGapUnitSorted_eq_of_strictMono_of_image_eq (by omega) hinj
    (strictMono_oddSpecialSorted hm) (image_oddSpecialSorted hm hinj)

/-- Exact inter-mass distances for `N = 2 * m + 1` (`2 ≤ m`) and `θ = (2 * m - 1) / (4 * m)`:
with `c = (2 * m + 1) / (2 * m)`, `d_0 = d_m = c / 2` and `d_r = c` elsewhere. -/
theorem threeGapDist_odd_special {m : ℕ} (hm : 2 ≤ m)
    (hinj : Function.Injective (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m + 1))) :
    let d := threeGapDist ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (by omega : 2 ≤ 2 * m + 1) hinj
    let c : ℝ := (2 * (m : ℝ) + 1) / (2 * (m : ℝ))
    d ⟨0, by omega⟩ = c / 2 ∧
    d ⟨m, by omega⟩ = c / 2 ∧
    (∀ r : Fin (2 * m + 1), r.1 ≠ 0 → r.1 ≠ m → d r = c) := by
  intro d c
  have hm0 : (0 : ℝ) < m := by positivity
  have hsort := congrFun (threeGapUnitSorted_odd_special (by omega : 1 ≤ m) hinj)
  refine ⟨?_, ?_, ?_⟩
  · dsimp [d, c]
    have h0_lt : ((0 : Fin (2 * m + 1)) : ℕ) + 1 < 2 * m + 1 := by simp; omega
    rw [threeGapDist_def, threeGapUnitDist_of_lt _ _ hinj h0_lt, hsort, hsort,
      oddSpecialSorted_zero m]
    have h1_eq : (⟨((0 : Fin (2 * m + 1)) : ℕ) + 1, h0_lt⟩ : Fin (2 * m + 1)) = ⟨1, by omega⟩ :=
      Fin.ext (by simp)
    rw [h1_eq, oddSpecialSorted_of_le m 1 le_rfl (by omega) (by omega)]
    push_cast; field_simp [hm0.ne']; ring
  · dsimp [d, c]
    rw [threeGapDist_def, threeGapUnitDist_of_lt _ _ hinj (by dsimp; omega)]
    dsimp only
    rw [hsort, hsort, oddSpecialSorted_of_gt m (m + 1) (by omega) (by omega),
      oddSpecialSorted_of_le m m (by omega) le_rfl (by omega)]
    push_cast; field_simp [hm0.ne']; ring
  · intro r hr0 hrm
    dsimp [d, c]
    rcases lt_or_gt_of_ne hrm with hlt | hgt
    · have hr_lt : r.1 + 1 < 2 * m + 1 := by omega
      rw [threeGapDist_def, threeGapUnitDist_of_lt _ _ hinj hr_lt, hsort, hsort,
        oddSpecialSorted_of_le m (r.1 + 1) (by omega) (by omega) hr_lt,
        show r = ⟨r.1, r.isLt⟩ from rfl,
        oddSpecialSorted_of_le m r.1 (by omega) (by omega) r.isLt]
      push_cast; field_simp [hm0.ne']; ring
    · rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp r.isLt) with hr | hr
      · rw [threeGapDist_def, threeGapUnitDist_of_lt _ _ hinj hr, hsort, hsort,
          oddSpecialSorted_of_gt m (r.1 + 1) (by omega) hr, show r = ⟨r.1, r.isLt⟩ from rfl,
          oddSpecialSorted_of_gt m r.1 hgt r.isLt]
        push_cast; field_simp [hm0.ne']; ring
      · have hrl : r = ⟨(2 * m + 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hrl, threeGapDist_def, threeGapUnitDist_last, hsort,
          oddSpecialSorted_of_gt m ((2 * m + 1) - 1) (by omega) (by omega)]
        push_cast; field_simp [hm0.ne']; ring

/-- Closed-form eigenvector `oddSpecialVec m j` for the odd-`N` remark (`2 ≤ m`,
`1 ≤ j ≤ m - 1`). -/
noncomputable def oddSpecialVec (m j : ℕ) (n : Fin (2 * m)) : ℝ :=
  let φ : ℝ := 2 * Real.pi * j / (2 * m)
  if n.1 < m then seqS φ n.1
  else seqT j φ ((n.1 : ℝ) - m)

/-- Definitional equation for `oddSpecialVec`. -/
theorem oddSpecialVec_def (m j : ℕ) (n : Fin (2 * m)) :
    oddSpecialVec m j n =
      let φ : ℝ := 2 * Real.pi * j / (2 * m)
      if n.1 < m then Real.sin ((n.1 + 1 / 2) * φ) / Real.sin (φ / 2)
      else 2 * (-1 : ℝ) ^ j * Real.sin (((n.1 : ℝ) - m) * φ) / Real.sin φ := by
  rw [oddSpecialVec]; rfl

private lemma oddSpecialVec_lt (m j r : ℕ) (hrm : r < m) (hr : r < 2 * m) :
    oddSpecialVec m j ⟨r, hr⟩ = seqS (2 * Real.pi * j / (2 * m)) r := by
  rw [oddSpecialVec, ite_eq_left hrm]

private lemma oddSpecialVec_ge (m j r : ℕ) (hmr : m ≤ r) (hr : r < 2 * m) :
    oddSpecialVec m j ⟨r, hr⟩ = seqT j (2 * Real.pi * j / (2 * m)) ((r : ℝ) - m) := by
  rw [oddSpecialVec, ite_eq_right (by dsimp; omega)]

/-- `oddSpecialVec m j` has first component `1` for `2 ≤ m` and `1 ≤ j ≤ m - 1`. -/
theorem oddSpecialVec_zero {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) :
    oddSpecialVec m j ⟨0, by omega⟩ = 1 := by
  obtain ⟨hs, _, _⟩ := special_angle_sin_ne_zero hm hj1 hjm
  rw [oddSpecialVec_lt m j 0 (by omega) (by omega), Nat.cast_zero]
  exact seqS_zero hs

/-- `oddSpecialVec m j` is nonzero for `2 ≤ m` and `1 ≤ j ≤ m - 1`. -/
theorem oddSpecialVec_ne_zero {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) :
    oddSpecialVec m j ≠ 0 := by
  intro h0
  have h := congrFun h0 ⟨0, by omega⟩
  rw [oddSpecialVec_zero hm hj1 hjm, Pi.zero_apply] at h
  exact one_ne_zero h

/-- `oddSpecialVec m j` has final component `-2` for `2 ≤ m` and `1 ≤ j ≤ m - 1`. -/
theorem oddSpecialVec_last {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m - 1) :
    oddSpecialVec m j ⟨2 * m - 1, by omega⟩ = -2 := by
  obtain ⟨_, ht, hmφ⟩ := special_angle_sin_ne_zero hm hj1 hjm
  rw [oddSpecialVec_ge m j (2 * m - 1) (by omega) (by omega)]
  have hcast : ((2 * m - 1 : ℕ) : ℝ) - m = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  exact seqT_m_sub_one hmφ ht

private lemma periodicDist_odd_special {m : ℕ} (hm : 2 ≤ m)
    (hinj : Function.Injective (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m + 1)))
    (k : ℕ) (hk : k < 2 * m + 1) :
    let d := threeGapDist ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (by omega : 2 ≤ 2 * m + 1) hinj
    let c : ℝ := (2 * (m : ℝ) + 1) / (2 * (m : ℝ))
    periodicDist (by omega : 2 ≤ 2 * m + 1) d k =
      if k = 0 ∨ k = m then c / 2 else c := by
  intro d c
  obtain ⟨hd0, hdm, hd_other⟩ := threeGapDist_odd_special hm hinj
  rw [periodicDist_coe _ _ ⟨k, hk⟩]
  by_cases hk0 : k = 0
  · subst hk0; rw [ite_eq_left (Or.inl rfl)]; exact hd0
  · by_cases hkm : k = m
    · subst hkm; rw [ite_eq_left (Or.inr rfl)]; exact hdm
    · rw [ite_eq_right (by tauto)]; exact hd_other ⟨k, hk⟩ hk0 hkm

/-- `oddSpecialVec m j` is an eigenvector of `unitCellMatrix` with eigenvalue
`((2 * m) / (2 * m + 1)) * (2 - 2 * cos (2 * π * j / (2 * m)))`. -/
theorem unitCellMatrix_mulVec_oddSpecialVec {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j)
    (hjm : j ≤ m - 1)
    (hinj : Function.Injective (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m + 1))) :
    let d := threeGapDist ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (by omega : 2 ≤ 2 * m + 1) hinj
    unitCellMatrix (by omega : 2 ≤ 2 * m + 1) d *ᵥ oddSpecialVec m j =
      (((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) *
        (2 - 2 * Real.cos (2 * Real.pi * j / (2 * m)))) • oddSpecialVec m j := by
  intro d
  let φ : ℝ := 2 * Real.pi * j / (2 * m)
  let c : ℝ := (2 * (m : ℝ) + 1) / (2 * (m : ℝ))
  have hc_eq : (2 * (m : ℝ) + 1) / (2 * (m : ℝ)) = c := rfl
  have hc_ne : c ≠ 0 := by dsimp [c]; positivity
  have hinv_c : 1 / c = 2 * (m : ℝ) / (2 * (m : ℝ) + 1) := by dsimp [c]; rw [one_div_div]
  have hinv_c2 : 1 / (c / 2) = 2 * (1 / c) := by field_simp [hc_ne]
  have hstep : ∀ x y z : ℝ, x + z = 2 * Real.cos φ * y →
      -(1 / c) * x + (1 / c + 1 / c) * y + -(1 / c) * z =
        (1 / c) * (2 - 2 * Real.cos φ) * y := fun x y z h ↦ by
    calc -(1 / c) * x + (1 / c + 1 / c) * y + -(1 / c) * z
      _ = (1 / c) * (2 * y - (x + z)) := by ring
      _ = (1 / c) * (2 - 2 * Real.cos φ) * y := by rw [h]; ring
  obtain ⟨hs, ht, hmφ⟩ := special_angle_sin_ne_zero hm hj1 hjm
  have hS_rec := seqS_rec φ
  have hT_rec := seqT_rec j φ
  have hS0 := seqS_zero hs
  have hSn1 := seqS_neg_one hs
  have hSm1 := seqS_m_sub_one hmφ hs
  have hSm := seqS_m hmφ hs
  have hT0 := seqT_zero j φ
  have hT1 := seqT_one j ht
  have hTm := seqT_m hmφ
  ext n
  rw [unitCellMatrix_def, springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, ← hinv_c]
  have hdn := periodicDist_odd_special hm hinj n.1 (by omega)
  have hdn1 := periodicDist_odd_special hm hinj (n.1 + 1) (by omega)
  dsimp only at hdn hdn1
  rw [hc_eq] at hdn hdn1
  rw [hdn, hdn1]
  by_cases hnm : n.1 < m
  · have hvn : oddSpecialVec m j n = seqS φ n.1 :=
      show oddSpecialVec m j ⟨n.1, n.isLt⟩ = _ from oddSpecialVec_lt m j n.1 hnm n.isLt
    rw [hvn]
    rcases eq_or_ne n.1 0 with hn0 | hn0
    · have hn1_lt : n.1 + 1 < 2 * m + 1 - 1 := by omega
      have hvn1 := oddSpecialVec_lt m j (n.1 + 1) (by omega) (by omega)
      rw [dite_eq_right (by omega), dite_eq_left hn1_lt, hvn1,
        ite_eq_left (Or.inl hn0), ite_eq_right (by omega)]
      have hrec0 := hS_rec 0
      rw [zero_sub, zero_add, hS0, hSn1] at hrec0
      have hvn0 : (n.1 : ℝ) = 0 := by exact_mod_cast hn0
      rw [hvn0, Nat.cast_add, Nat.cast_one, hvn0, zero_add, hS0, hinv_c2, zero_add]
      have hmul := hstep (-1) 1 (seqS φ 1) hrec0
      linarith
    · rw [dite_eq_left (by omega)]
      have hvn_prev : oddSpecialVec m j ⟨n.1 - 1, by omega⟩ = seqS φ ((n.1 : ℝ) - 1) := by
        rw [oddSpecialVec_lt m j (n.1 - 1) (by omega) (by omega),
          show ((n.1 - 1 : ℕ) : ℝ) = (n.1 : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; simp]
      have hn1_lt : n.1 + 1 < 2 * m + 1 - 1 := by omega
      rw [dite_eq_left hn1_lt, hvn_prev]
      by_cases hn_last1 : n.1 + 1 = m
      · have hvn1 : oddSpecialVec m j ⟨n.1 + 1, hn1_lt⟩ = seqT j φ 0 := by
          rw [oddSpecialVec_ge m j (n.1 + 1) (by omega) (by omega),
            show ((n.1 + 1 : ℕ) : ℝ) - m = 0 by push_cast [hn_last1]; ring]
        rw [hvn1, ite_eq_right (by omega), ite_eq_left (Or.inr hn_last1)]
        have hnm1 : (n.1 : ℝ) = (m : ℝ) - 1 := by
          have : ((n.1 + 1 : ℕ) : ℝ) = m := by exact_mod_cast hn_last1
          push_cast at this; linarith
        have hrec := hS_rec ((m : ℝ) - 1)
        rw [show (m : ℝ) - 1 + 1 = m by ring, hSm1, hSm] at hrec
        rw [hnm1, hSm1, hT0, hinv_c2]
        have hmul := hstep (seqS φ ((m : ℝ) - 1 - 1)) (-(-1 : ℝ) ^ j) ((-1 : ℝ) ^ j) hrec
        linarith
      · have hvn1 : oddSpecialVec m j ⟨n.1 + 1, hn1_lt⟩ = seqS φ ((n.1 : ℝ) + 1) := by
          rw [oddSpecialVec_lt m j (n.1 + 1) (by omega) (by omega)]; push_cast; rfl
        rw [hvn1, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact hstep _ _ _ (hS_rec n.1)
  · have hvn : oddSpecialVec m j n = seqT j φ ((n.1 : ℝ) - m) :=
      show oddSpecialVec m j ⟨n.1, n.isLt⟩ = _ from oddSpecialVec_ge m j n.1 (by omega) n.isLt
    rw [hvn]
    have hnext :
        (if hi1 : n.1 + 1 < 2 * m + 1 - 1 then
          -(1 / (if n.1 + 1 = 0 ∨ n.1 + 1 = m then c / 2 else c)) *
            oddSpecialVec m j ⟨n.1 + 1, hi1⟩ else 0) =
          -(1 / c) * seqT j φ ((n.1 : ℝ) - m + 1) := by
      by_cases hi1 : n.1 + 1 < 2 * m + 1 - 1
      · rw [dite_eq_left hi1, ite_eq_right (by omega),
          oddSpecialVec_ge m j (n.1 + 1) (by omega) (by omega),
          show ((n.1 + 1 : ℕ) : ℝ) - m = (n.1 : ℝ) - m + 1 by push_cast; ring]
      · rw [dite_eq_right hi1]
        have hn_eq : n.1 = 2 * m - 1 := by omega
        have harg : (n.1 : ℝ) - m + 1 = m := by
          rw [hn_eq, Nat.cast_sub (by omega)]; push_cast; ring
        rw [harg, hTm, mul_zero]
    rw [hnext]
    by_cases hnm_eq : n.1 = m
    · have hvn_prev : oddSpecialVec m j ⟨n.1 - 1, by omega⟩ = seqS φ ((m : ℝ) - 1) := by
        rw [oddSpecialVec_lt m j (n.1 - 1) (by omega) (by omega),
          show ((n.1 - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by rw [hnm_eq, Nat.cast_sub (by omega)]; simp]
      rw [dite_eq_left (by omega), hvn_prev, ite_eq_left (Or.inr hnm_eq), ite_eq_right (by omega)]
      have harg1 : (n.1 : ℝ) - m + 1 = 1 := by rw [hnm_eq]; ring
      have harg0 : (n.1 : ℝ) - m = 0 := by rw [hnm_eq]; ring
      rw [harg1, harg0, hSm1, hT0, hT1, hinv_c2]; ring
    · have hvn_prev : oddSpecialVec m j ⟨n.1 - 1, by omega⟩ = seqT j φ ((n.1 : ℝ) - m - 1) := by
        rw [oddSpecialVec_ge m j (n.1 - 1) (by omega) (by omega),
          show ((n.1 - 1 : ℕ) : ℝ) - m = (n.1 : ℝ) - m - 1 by
            rw [Nat.cast_sub (by omega)]; push_cast; ring]
      rw [dite_eq_left (by omega), hvn_prev, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hstep _ _ _ (hT_rec ((n.1 : ℝ) - m))

/-- For odd `N ≥ 3`, at `θ = (N - 2) / (2 * (N - 1))`, every
`ωSq = ((N - 1) / N) * (2 - 2 * cos (2 * π * j / (N - 1)))` (`1 ≤ j ≤ (N - 1) / 2 - 1`) is an
eigenvalue of `unitCellMatrix` with `localisationFactor = 1` and `|localisationFactor| = 1`. -/
theorem remark_alpha1_odd {N : ℕ} (hN : 2 ≤ N) (hodd : Odd N)
    (hinj : Function.Injective (unitOrbitPt ((N - 2 : ℝ) / (2 * (N - 1))) N))
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ (N - 1) / 2 - 1) :
    let d := threeGapDist ((N - 2 : ℝ) / (2 * (N - 1))) hN hinj
    let ωSq := ((N - 1 : ℝ) / N) * (2 - 2 * Real.cos (2 * Real.pi * j / (N - 1)))
    ωSq ∈ spectrum ℝ (unitCellMatrix hN d) ∧
      localisationFactor hN d ωSq = 1 ∧ |localisationFactor hN d ωSq| = 1 := by
  intro d ωSq
  obtain ⟨m, rfl⟩ := hodd
  have hm : 2 ≤ m := by omega
  have hjm : j ≤ m - 1 := by omega
  have hθ : (((2 * m + 1 : ℕ) : ℝ) - 2) / (2 * (((2 * m + 1 : ℕ) : ℝ) - 1)) =
      (2 * (m : ℝ) - 1) / (4 * (m : ℝ)) := by push_cast; ring
  have hinj' :
      Function.Injective (unitOrbitPt ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (2 * m + 1)) := by
    rw [← hθ]; exact hinj
  have hd_eq :
      d = threeGapDist ((2 * (m : ℝ) - 1) / (4 * (m : ℝ))) (by omega : 2 ≤ 2 * m + 1) hinj' :=
    threeGapDist_congr hN hθ hinj hinj'
  have hω_eq : ωSq = ((2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) *
      (2 - 2 * Real.cos (2 * Real.pi * j / (2 * m))) := by
    dsimp [ωSq]; push_cast; ring_nf
  have hd_pos : ∀ r : Fin (2 * m + 1), 0 < d r := fun r ↦ threeGapDist_pos _ hN hinj r
  have hv_ne := oddSpecialVec_ne_zero hm hj1 hjm
  have hv_mul : unitCellMatrix hN d *ᵥ oddSpecialVec m j = ωSq • oddSpecialVec m j := by
    rw [hd_eq, hω_eq]; exact unitCellMatrix_mulVec_oddSpecialVec hm hj1 hjm hinj'
  have hspec : ωSq ∈ spectrum ℝ (unitCellMatrix hN d) :=
    (mem_spectrum_real_iff_exists_mulVec _ _).mpr ⟨oddSpecialVec m j, hv_ne, hv_mul⟩
  have hloc : localisationFactor hN d ωSq = 1 := by
    rw [localisationFactor_eq_of_eigenvector hN hd_pos hv_ne hv_mul]
    obtain ⟨hd0, _, hd_other⟩ := threeGapDist_odd_special hm hinj'
    have hdl := hd_other ⟨2 * m, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hidx_d : (⟨2 * m + 1 - 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ := Fin.ext rfl
    have hidx_v : (⟨2 * m + 1 - 2, by omega⟩ : Fin (2 * m + 1 - 1)) = ⟨2 * m - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx_0 : (⟨0, by omega⟩ : Fin (2 * m + 1 - 1)) = ⟨0, by omega⟩ := rfl
    rw [hd_eq, hidx_d, hd0, hdl, hidx_v, hidx_0,
      oddSpecialVec_zero hm hj1 hjm, oddSpecialVec_last hm hj1 hjm]
    have hc_ne : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) ≠ 0 := by positivity
    field_simp [hc_ne]
  exact ⟨hspec, hloc, by rw [hloc, abs_one]⟩

/-- Non-vacuity witness for the odd-`N` scaling at `N = 5`, `θ = 3 / 8`, `j = 1`,
`ωSq = 8 / 5`. -/
theorem witness_remark_alpha1_odd_five :
    let hinj : Function.Injective (unitOrbitPt (3 / 8 : ℝ) 5) :=
      injective_unitOrbitPt_of_rat (by norm_num) (by norm_num : Nat.Coprime 3 8) (by omega)
    let d := threeGapDist (3 / 8 : ℝ) (by omega : 2 ≤ 5) hinj
    (8 / 5 : ℝ) ∈ spectrum ℝ (unitCellMatrix (by omega : 2 ≤ 5) d) ∧
      localisationFactor (by omega : 2 ≤ 5) d (8 / 5) = 1 ∧
        |localisationFactor (by omega : 2 ≤ 5) d (8 / 5)| = 1 := by
  intro hinj d
  have hθ : (3 / 8 : ℝ) = ((5 : ℕ) - 2 : ℝ) / (2 * ((5 : ℕ) - 1)) := by norm_num
  have hinj' :
      Function.Injective (unitOrbitPt (((5 : ℕ) - 2 : ℝ) / (2 * ((5 : ℕ) - 1))) 5) :=
    injective_unitOrbitPt_odd_special (by omega : 2 ≤ 5) ⟨2, rfl⟩
  have hd_eq :
      d = threeGapDist (((5 : ℕ) - 2 : ℝ) / (2 * ((5 : ℕ) - 1))) (by omega : 2 ≤ 5) hinj' :=
    threeGapDist_congr (by omega) hθ hinj hinj'
  have hcos :
      (((5 : ℕ) : ℝ) - 1) / (5 : ℕ) *
        (2 - 2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (((5 : ℕ) : ℝ) - 1))) = 8 / 5 := by
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / (((5 : ℕ) : ℝ) - 1) = Real.pi / 2 by norm_num; ring,
      Real.cos_pi_div_two]
    norm_num
  have hres := remark_alpha1_odd (by omega : 2 ≤ 5) ⟨2, rfl⟩ hinj' (j := 1) (by omega) (by omega)
  dsimp only at hres
  rw [← hd_eq, hcos] at hres
  exact hres

/-- Counterexample showing that at `N = 5`, `θ = 3 / 8`, the unrescaled value
`2 - 2 * cos (2 * π * 1 / 4) = 2` is not an eigenvalue of `unitCellMatrix`: the odd-`N`
eigenvalues carry the length-ratio factor `(N - 1) / N` (`8 / 5` when `N = 5`). -/
theorem notMem_spectrum_odd_five_two :
    let hinj : Function.Injective (unitOrbitPt (3 / 8 : ℝ) 5) :=
      injective_unitOrbitPt_of_rat (by norm_num) (by norm_num : Nat.Coprime 3 8) (by omega)
    let d := threeGapDist (3 / 8 : ℝ) (by omega : 2 ≤ 5) hinj
    (2 : ℝ) ∉ spectrum ℝ (unitCellMatrix (by omega : 2 ≤ 5) d) := by
  intro hinj d hmem
  rw [mem_spectrum_real_iff_exists_mulVec] at hmem
  obtain ⟨v, hv_ne, hv⟩ := hmem
  have hθ : (3 / 8 : ℝ) = ((2 * (2 : ℕ) : ℝ) - 1) / (4 * (2 : ℕ)) := by norm_num
  have hinj' :
      Function.Injective (unitOrbitPt (((2 * (2 : ℕ) : ℝ) - 1) / (4 * (2 : ℕ))) (2 * 2 + 1)) :=
    by rw [← hθ]; exact hinj
  have hd_eq : d =
      threeGapDist (((2 * (2 : ℕ) : ℝ) - 1) / (4 * (2 : ℕ))) (by omega : 2 ≤ 2 * 2 + 1) hinj' :=
    threeGapDist_congr (by omega) hθ hinj hinj'
  have hdp := periodicDist_odd_special (m := 2) le_rfl hinj'
  dsimp only at hdp
  have hd0 : periodicDist (by omega : 2 ≤ 2 * 2 + 1) d 0 = 5 / 8 := by
    rw [hd_eq, hdp 0 (by omega)]; norm_num
  have hd1 : periodicDist (by omega : 2 ≤ 2 * 2 + 1) d 1 = 5 / 4 := by
    rw [hd_eq, hdp 1 (by omega)]; norm_num
  have hd2 : periodicDist (by omega : 2 ≤ 2 * 2 + 1) d 2 = 5 / 8 := by
    rw [hd_eq, hdp 2 (by omega)]; norm_num
  have hd3 : periodicDist (by omega : 2 ≤ 2 * 2 + 1) d 3 = 5 / 4 := by
    rw [hd_eq, hdp 3 (by omega)]; norm_num
  have hd4 : periodicDist (by omega : 2 ≤ 2 * 2 + 1) d 4 = 5 / 4 := by
    rw [hd_eq, hdp 4 (by omega)]; norm_num
  have hr0 := congrFun hv ⟨0, by omega⟩
  have hr1 := congrFun hv ⟨1, by omega⟩
  have hr2 := congrFun hv ⟨2, by omega⟩
  have hr3 := congrFun hv ⟨3, by omega⟩
  rw [unitCellMatrix_def, springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hr0
  rw [unitCellMatrix_def, springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hr1
  rw [unitCellMatrix_def, springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hr2
  rw [unitCellMatrix_def, springMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hr3
  dsimp only at hr0 hr1 hr2 hr3
  rw [hd0, hd1] at hr0
  rw [hd1, hd2] at hr1
  rw [hd2, hd3] at hr2
  rw [hd3, hd4] at hr3
  norm_num at hr0 hr1 hr2 hr3
  have hv1 : v 1 = 0 := by linarith
  have hv0 : v 0 = 0 := by linarith
  have hv2 : v 2 = 0 := by linarith
  have hv3 : v 3 = 0 := by linarith
  apply hv_ne; ext i; fin_cases i <;> assumption

end OddSpecialAngle

end Papers.arxiv_2501_05402
