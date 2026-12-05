module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10144.ChainOfSolvents

/-!
# Growth Bounds for Fundamental Matrix Polynomials and Matrix Polynomial Interpolation

Spectral separation metrics, `chiMono`/`chiCoef`, scalar (`b = 1`) and `d = 1` specializations,
the `chainOmegaHat` condition-number upper bound on `chiMono`, and the fundamental-polynomial
growth and interpolation bounds under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), from Section 2.5 of Nian Shao, *A structural bound for cluster robustness of
randomized small-block Lanczos* (`arXiv_new.tex:640-710, 1007`,
`arXiv:2507.10144v2`).

## Main declarations
- **Spectral gaps**: `nodeBlockGap`, `nodeBlockGap_def`, `nodeBlockGap_nonneg`, `nodeBlockGap_pos`,
  `crossBlockGap`, `crossBlockGap_def`, `crossBlockGap_nonneg`, `crossBlockGap_le_nodeBlockGap`,
  `crossBlockGap_pos`.
- **Amplification factors**: `chiMonoFactor`, `chiMonoFactor_def`, `one_le_chiMonoFactor`,
  `l2OpNorm_lmin_sub_le_chiMonoFactor_mul`, `l2OpNorm_lmax_sub_le_chiMonoFactor_mul`, `chiMonoAt`,
  `chiMonoAt_def`, `one_le_chiMonoAt`, `chiMono`, `chiMono_def`, `one_le_chiMono`,
  `chiMonoAt_le_chiMono`, `chiCoefAt`, `chiCoefAt_def`, `chiCoefAt_nonneg`, `chiCoef`,
  `chiCoef_def`, `chiCoef_nonneg`, `chiCoefAt_le_chiCoef`, `chiCoef_pos`.
- **Scalar (`b = 1`) and condition-number bounds**: `chiMono_eq_one_of_b_eq_one`,
  `chiCoef_le_one_of_b_eq_one`, `chiMono_le_sup_cond_chainOmegaHat`.
- **Linear-factor bounds and interpolation growth**: `l2OpNorm_sub_diagonal_le`,
  `l2OpNorm_sub_chainBHat_le`, `thm_interpolation_expansion`, `thm_interpolation_norm_le`,
  `l2OpNorm_scalarEval_fundamentalPoly_le_of_not_mem_Icc`, `thm_interpolation_growth_eq_Gd`,
  `scalarEval_fundamentalPoly_finOne`, `l2OpNorm_scalarEval_fundamentalPoly_finOne`,
  `l2OpNorm_scalarEval_fundamentalPoly_finOne_eq_one`.
- **Non-vacuity witness**: `exists_fundamentalPolyGrowth_fin3_fin2_witness`.

## Source correspondence
- `arXiv_new.tex`, Section 2.5 (`\eqref{eq:defchi}`, lines 640–683),
  Theorem 2 (`\label{thm:interpolation}`, `\eqref{eq:Gd}`, lines 687–710), and Section 3.2.2
  (line 1007).
-/

public section
namespace Papers.arxiv_2507_10144
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Spectral Separation Metrics -/
section SpectralGap

section NodeGapDefs
variable {d b : ℕ} (k : Fin d) (lam : Fin d → Fin b → ℝ)
/-- Minimum spectral separation between block `k` and all other blocks `i ≠ k` (`0` if `d < 2` or
`b = 0`). -/
noncomputable def nodeBlockGap : ℝ :=
  if h : 2 ≤ d ∧ 1 ≤ b then
    (Finset.univ.filter fun p : Fin d × Fin b × Fin b ↦ p.1 ≠ k).inf' (by
      by_cases hk : k.1 = 0
      · exact ⟨(⟨1, by omega⟩, ⟨0, h.2⟩, ⟨0, h.2⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]; omega⟩⟩
      · exact ⟨(⟨0, by omega⟩, ⟨0, h.2⟩, ⟨0, h.2⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]; omega⟩⟩)
      fun p ↦ |lam k p.2.1 - lam p.1 p.2.2|
  else 0
/-- Definitional expansion of `nodeBlockGap`. -/
theorem nodeBlockGap_def : nodeBlockGap k lam = if h : 2 ≤ d ∧ 1 ≤ b then
    (Finset.univ.filter fun p : Fin d × Fin b × Fin b ↦ p.1 ≠ k).inf' (by
      by_cases hk : k.1 = 0
      · exact ⟨(⟨1, by omega⟩, ⟨0, h.2⟩, ⟨0, h.2⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]; omega⟩⟩
      · exact ⟨(⟨0, by omega⟩, ⟨0, h.2⟩, ⟨0, h.2⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]; omega⟩⟩)
      fun p ↦ |lam k p.2.1 - lam p.1 p.2.2|
  else 0 := by rfl
/-- When `d < 2` or `b = 0`, `nodeBlockGap k lam = 0`. -/
theorem nodeBlockGap_of_not (h : ¬ (2 ≤ d ∧ 1 ≤ b)) : nodeBlockGap k lam = 0 := by
  rw [nodeBlockGap_def, dite_eq_right h]
end NodeGapDefs

/-- `nodeBlockGap k lam ≤ |lam k r - lam i s|` for `i ≠ k` under `2 ≤ d` and `1 ≤ b`. -/
theorem nodeBlockGap_le {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (k : Fin d)
    (lam : Fin d → Fin b → ℝ) {i : Fin d} (hik : i ≠ k) (r s : Fin b) :
    nodeBlockGap k lam ≤ |lam k r - lam i s| := by
  rw [nodeBlockGap_def, dite_eq_left ⟨hd, hb⟩]
  exact Finset.inf'_le (fun p : Fin d × Fin b × Fin b ↦ |lam k p.2.1 - lam p.1 p.2.2|)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, r, s), hik⟩)
/-- Lower bound criterion for `nodeBlockGap k lam` when `2 ≤ d` and `1 ≤ b`. -/
theorem le_nodeBlockGap {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (k : Fin d) (lam : Fin d → Fin b → ℝ)
    {c : ℝ} (hc : ∀ i : Fin d, i ≠ k → ∀ r s : Fin b, c ≤ |lam k r - lam i s|) :
    c ≤ nodeBlockGap k lam := by
  rw [nodeBlockGap_def, dite_eq_left ⟨hd, hb⟩]
  exact Finset.le_inf' _ _ fun p hp ↦ hc p.1 (Finset.mem_filter.mp hp).2 p.2.1 p.2.2
/-- Nonnegativity of `nodeBlockGap`. -/
theorem nodeBlockGap_nonneg {d b : ℕ} (k : Fin d) (lam : Fin d → Fin b → ℝ) :
    0 ≤ nodeBlockGap k lam := by
  by_cases h : 2 ≤ d ∧ 1 ≤ b
  · exact le_nodeBlockGap h.1 h.2 k lam fun _ _ _ _ ↦ abs_nonneg _
  · rw [nodeBlockGap_of_not k lam h]
/-- Positivity of `nodeBlockGap` under `2 ≤ d`, `1 ≤ b`, and pairwise disjoint block spectra. -/
theorem nodeBlockGap_pos {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (k : Fin d)
    {lam : Fin d → Fin b → ℝ} (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    0 < nodeBlockGap k lam := by
  rw [nodeBlockGap_def, dite_eq_left ⟨hd, hb⟩]
  exact (Finset.lt_inf'_iff _).mpr fun p hp ↦
    abs_pos.mpr (sub_ne_zero.mpr (hlam k p.1 (Finset.mem_filter.mp hp).2.symm p.2.1 p.2.2))

section CrossGapDefs
variable {d b : ℕ} (lam : Fin d → Fin b → ℝ)
/-- Global minimum inter-cluster spectral separation across `i ≠ j` (`0` if `d < 2` or `b = 0`). -/
noncomputable def crossBlockGap : ℝ :=
  if h : 2 ≤ d ∧ 1 ≤ b then
    (Finset.univ.filter fun p : Fin d × Fin d × Fin b × Fin b ↦ p.1 ≠ p.2.1).inf'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, h.2⟩, ⟨0, h.2⟩), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
      fun p ↦ |lam p.1 p.2.2.1 - lam p.2.1 p.2.2.2|
  else 0
/-- Definitional expansion of `crossBlockGap`. -/
theorem crossBlockGap_def : crossBlockGap lam = if h : 2 ≤ d ∧ 1 ≤ b then
    (Finset.univ.filter fun p : Fin d × Fin d × Fin b × Fin b ↦ p.1 ≠ p.2.1).inf'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, h.2⟩, ⟨0, h.2⟩), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩
      fun p ↦ |lam p.1 p.2.2.1 - lam p.2.1 p.2.2.2|
  else 0 := by rfl
/-- When `d < 2` or `b = 0`, `crossBlockGap lam = 0`. -/
theorem crossBlockGap_of_not (h : ¬ (2 ≤ d ∧ 1 ≤ b)) : crossBlockGap lam = 0 := by
  rw [crossBlockGap_def, dite_eq_right h]
end CrossGapDefs

/-- `crossBlockGap lam ≤ |lam i r - lam j s|` for `i ≠ j` under `2 ≤ d` and `1 ≤ b`. -/
theorem crossBlockGap_le {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (lam : Fin d → Fin b → ℝ)
    {i j : Fin d} (hij : i ≠ j) (r s : Fin b) : crossBlockGap lam ≤ |lam i r - lam j s| := by
  rw [crossBlockGap_def, dite_eq_left ⟨hd, hb⟩]
  exact Finset.inf'_le
    (fun p : Fin d × Fin d × Fin b × Fin b ↦ |lam p.1 p.2.2.1 - lam p.2.1 p.2.2.2|)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j, r, s), hij⟩)
/-- Lower bound criterion for `crossBlockGap lam` when `2 ≤ d` and `1 ≤ b`. -/
theorem le_crossBlockGap {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (lam : Fin d → Fin b → ℝ)
    {c : ℝ} (hc : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, c ≤ |lam i r - lam j s|) :
    c ≤ crossBlockGap lam := by
  rw [crossBlockGap_def, dite_eq_left ⟨hd, hb⟩]
  exact Finset.le_inf' _ _ fun p hp ↦ hc p.1 p.2.1 (Finset.mem_filter.mp hp).2 p.2.2.1 p.2.2.2
/-- Nonnegativity of `crossBlockGap`. -/
theorem crossBlockGap_nonneg {d b : ℕ} (lam : Fin d → Fin b → ℝ) : 0 ≤ crossBlockGap lam := by
  by_cases h : 2 ≤ d ∧ 1 ≤ b
  · exact le_crossBlockGap h.1 h.2 lam fun _ _ _ _ _ ↦ abs_nonneg _
  · rw [crossBlockGap_of_not lam h]
/-- Global inter-cluster gap is at most the single-node gap `nodeBlockGap k lam`. -/
theorem crossBlockGap_le_nodeBlockGap {d b : ℕ} (k : Fin d) (lam : Fin d → Fin b → ℝ) :
    crossBlockGap lam ≤ nodeBlockGap k lam := by
  by_cases h : 2 ≤ d ∧ 1 ≤ b
  · exact le_nodeBlockGap h.1 h.2 k lam fun i hik r s ↦ crossBlockGap_le h.1 h.2 lam hik.symm r s
  · rw [crossBlockGap_of_not lam h, nodeBlockGap_of_not k lam h]
/-- Positivity of `crossBlockGap` under `2 ≤ d`, `1 ≤ b`, and pairwise disjoint block spectra. -/
theorem crossBlockGap_pos {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) :
    0 < crossBlockGap lam := by
  rw [crossBlockGap_def, dite_eq_left ⟨hd, hb⟩]
  exact (Finset.lt_inf'_iff _).mpr fun p hp ↦
    abs_pos.mpr (sub_ne_zero.mpr (hlam p.1 p.2.1 (Finset.mem_filter.mp hp).2 p.2.2.1 p.2.2.2))

end SpectralGap

/-! ### 2. Monotonicity and Coefficient Amplification Factors -/
section ChiFactors

section ChiFactorDefs
variable {b : ℕ} (lmin lmax : ℝ) (BHat : Matrix (Fin b) (Fin b) ℝ) (lam_i : Fin b → ℝ)
/-- Per-factor monotonicity amplification ratio comparing `c • 1 - BHat` against
`c • 1 - Matrix.diagonal lam_i` at `c ∈ {lmin, lmax}`, capped below by `1`. -/
noncomputable def chiMonoFactor : ℝ :=
  max (‖lmin • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖ /
      ‖lmin • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam_i‖)
    (max (‖lmax • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖ /
      ‖lmax • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam_i‖) 1)
/-- Definitional expansion of `chiMonoFactor`. -/
theorem chiMonoFactor_def : chiMonoFactor lmin lmax BHat lam_i =
    max (‖lmin • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖ /
        ‖lmin • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam_i‖)
      (max (‖lmax • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖ /
        ‖lmax • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam_i‖) 1) := by rfl
/-- `chiMonoFactor` is always at least `1`. -/
theorem one_le_chiMonoFactor : 1 ≤ chiMonoFactor lmin lmax BHat lam_i := by
  rw [chiMonoFactor_def]; exact le_max_of_le_right (le_max_right _ _)
/-- Nonnegativity of `chiMonoFactor`. -/
theorem chiMonoFactor_nonneg : 0 ≤ chiMonoFactor lmin lmax BHat lam_i :=
  zero_le_one.trans (one_le_chiMonoFactor lmin lmax BHat lam_i)
end ChiFactorDefs

private lemma l2OpNorm_smul_sub_le_of_div_le {b : ℕ} (c : ℝ)
    {BHat Om : Matrix (Fin b) (Fin b) ℝ} {lam_i : Fin b → ℝ}
    (hOm : IsUnit Om) (hBHat : BHat = Om⁻¹ * Matrix.diagonal lam_i * Om)
    {M : ℝ} (hM : ‖c • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖ /
      ‖c • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam_i‖ ≤ M) :
    ‖c • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖ ≤
      M * ‖c • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam_i‖ := by
  by_cases h0 : ‖c • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam_i‖ = 0
  · have hdiag : Matrix.diagonal lam_i = c • (1 : Matrix (Fin b) (Fin b) ℝ) :=
      (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    have hB : BHat = c • (1 : Matrix (Fin b) (Fin b) ℝ) := by
      rw [hBHat, hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.nonsing_inv_mul Om ((Matrix.isUnit_iff_isUnit_det Om).mp hOm)]
    rw [h0, mul_zero, hB, sub_self, norm_zero]
  · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mp hM

/-- Endpoint monotonicity bound at `lmin` for conjugated `BHat` without nonzero-denominator
side conditions. -/
theorem l2OpNorm_lmin_sub_le_chiMonoFactor_mul {b : ℕ} (lmin lmax : ℝ)
    {BHat Om : Matrix (Fin b) (Fin b) ℝ} {lam_i : Fin b → ℝ}
    (hOm : IsUnit Om) (hBHat : BHat = Om⁻¹ * Matrix.diagonal lam_i * Om) :
    ‖lmin • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖ ≤
      chiMonoFactor lmin lmax BHat lam_i *
        ‖lmin • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam_i‖ :=
  l2OpNorm_smul_sub_le_of_div_le lmin hOm hBHat (by rw [chiMonoFactor_def]; exact le_max_left _ _)
/-- Endpoint monotonicity bound at `lmax` for conjugated `BHat` without nonzero-denominator
side conditions. -/
theorem l2OpNorm_lmax_sub_le_chiMonoFactor_mul {b : ℕ} (lmin lmax : ℝ)
    {BHat Om : Matrix (Fin b) (Fin b) ℝ} {lam_i : Fin b → ℝ}
    (hOm : IsUnit Om) (hBHat : BHat = Om⁻¹ * Matrix.diagonal lam_i * Om) :
    ‖lmax • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖ ≤
      chiMonoFactor lmin lmax BHat lam_i *
        ‖lmax • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam_i‖ :=
  l2OpNorm_smul_sub_le_of_div_le lmax hOm hBHat
    (by rw [chiMonoFactor_def]; exact le_max_of_le_right (le_max_left _ _))

section ChiAtDefs
variable {d b : ℕ} (k : Fin d) (lmin lmax : ℝ) (B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ)
  (lam : Fin d → Fin b → ℝ)
/-- Node-level monotonicity amplification factor at node `k` (`1` if `d < 2`). -/
noncomputable def chiMonoAt : ℝ :=
  if ht : 2 ≤ d then
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun t : Fin (d - 1) ↦
      chiMonoFactor lmin lmax
        (chainBHatAt k B Ω lam (Fin.cast (Nat.sub_add_cancel k.pos) (Fin.castSucc t).rev))
        ((lam ∘ cycleToFront k) (Fin.cast (Nat.sub_add_cancel k.pos) (Fin.castSucc t).rev))
  else 1
/-- Definitional expansion of `chiMonoAt`. -/
theorem chiMonoAt_def : chiMonoAt k lmin lmax B Ω lam = if ht : 2 ≤ d then
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun t : Fin (d - 1) ↦
      chiMonoFactor lmin lmax
        (chainBHatAt k B Ω lam (Fin.cast (Nat.sub_add_cancel k.pos) (Fin.castSucc t).rev))
        ((lam ∘ cycleToFront k) (Fin.cast (Nat.sub_add_cancel k.pos) (Fin.castSucc t).rev))
  else 1 := by rfl
/-- Each factor in `chiMonoAt k` is bounded above by `chiMonoAt k`. -/
theorem chiMonoFactor_le_chiMonoAt (hd : 2 ≤ d) (t : Fin (d - 1)) :
    chiMonoFactor lmin lmax
        (chainBHatAt k B Ω lam (Fin.cast (Nat.sub_add_cancel k.pos) (Fin.castSucc t).rev))
        ((lam ∘ cycleToFront k) (Fin.cast (Nat.sub_add_cancel k.pos) (Fin.castSucc t).rev)) ≤
      chiMonoAt k lmin lmax B Ω lam := by
  rw [chiMonoAt_def, dite_eq_left hd]
  exact Finset.le_sup' (f := fun s : Fin (d - 1) ↦ chiMonoFactor lmin lmax
    (chainBHatAt k B Ω lam (Fin.cast (Nat.sub_add_cancel k.pos) (Fin.castSucc s).rev))
    ((lam ∘ cycleToFront k) (Fin.cast (Nat.sub_add_cancel k.pos) (Fin.castSucc s).rev)))
    (Finset.mem_univ t)
/-- `chiMonoAt` is at least `1`. -/
theorem one_le_chiMonoAt : 1 ≤ chiMonoAt k lmin lmax B Ω lam := by
  by_cases ht : 2 ≤ d
  · exact (one_le_chiMonoFactor _ _ _ _).trans
      (chiMonoFactor_le_chiMonoAt k lmin lmax B Ω lam ht ⟨0, by omega⟩)
  · rw [chiMonoAt_def, dite_eq_right ht]
/-- Uniform monotonicity amplification factor across all nodes `k : Fin d` (`1` if `d = 0`). -/
noncomputable def chiMono : ℝ :=
  if hd : 1 ≤ d then
    Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun k : Fin d ↦ chiMonoAt k lmin lmax B Ω lam
  else 1
/-- Definitional expansion of `chiMono`. -/
theorem chiMono_def : chiMono lmin lmax B Ω lam = if hd : 1 ≤ d then
    Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun k : Fin d ↦ chiMonoAt k lmin lmax B Ω lam
  else 1 := by rfl
/-- Node monotonicity factor `chiMonoAt k` is at most `chiMono`. -/
theorem chiMonoAt_le_chiMono : chiMonoAt k lmin lmax B Ω lam ≤ chiMono lmin lmax B Ω lam := by
  rw [chiMono_def, dite_eq_left (Nat.succ_le_of_lt k.pos)]
  exact Finset.le_sup' (f := fun j : Fin d ↦ chiMonoAt j lmin lmax B Ω lam) (Finset.mem_univ k)
/-- `chiMono` is at least `1`. -/
theorem one_le_chiMono : 1 ≤ chiMono lmin lmax B Ω lam := by
  by_cases hd : 1 ≤ d
  · exact (one_le_chiMonoAt ⟨0, hd⟩ lmin lmax B Ω lam).trans
      (chiMonoAt_le_chiMono ⟨0, hd⟩ lmin lmax B Ω lam)
  · rw [chiMono_def, dite_eq_right hd]
/-- Node-level coefficient amplification factor at node `k`. -/
noncomputable def chiCoefAt : ℝ :=
  ‖(chainSolventFactorAt k B Ω lam ⟨0, Nat.succ_le_of_lt k.pos⟩)⁻¹‖ ^ (1 / ((d : ℝ) - 1)) *
    nodeBlockGap k lam
/-- Definitional expansion of `chiCoefAt`. -/
theorem chiCoefAt_def : chiCoefAt k B Ω lam =
    ‖(chainSolventFactorAt k B Ω lam ⟨0, Nat.succ_le_of_lt k.pos⟩)⁻¹‖ ^ (1 / ((d : ℝ) - 1)) *
      nodeBlockGap k lam := by rfl
/-- Nonnegativity of `chiCoefAt`. -/
theorem chiCoefAt_nonneg : 0 ≤ chiCoefAt k B Ω lam := by
  rw [chiCoefAt_def]
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (nodeBlockGap_nonneg k lam)
/-- Uniform coefficient amplification factor across all nodes `k : Fin d` (`0` if `d = 0`). -/
noncomputable def chiCoef : ℝ :=
  if hd : 1 ≤ d then
    Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun k : Fin d ↦ chiCoefAt k B Ω lam
  else 0
/-- Definitional expansion of `chiCoef`. -/
theorem chiCoef_def : chiCoef B Ω lam = if hd : 1 ≤ d then
    Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun k : Fin d ↦ chiCoefAt k B Ω lam
  else 0 := by rfl
/-- Node coefficient factor `chiCoefAt k` is at most `chiCoef`. -/
theorem chiCoefAt_le_chiCoef : chiCoefAt k B Ω lam ≤ chiCoef B Ω lam := by
  rw [chiCoef_def, dite_eq_left (Nat.succ_le_of_lt k.pos)]
  exact Finset.le_sup' (f := fun j : Fin d ↦ chiCoefAt j B Ω lam) (Finset.mem_univ k)
/-- Nonnegativity of `chiCoef`. -/
theorem chiCoef_nonneg : 0 ≤ chiCoef B Ω lam := by
  by_cases hd : 1 ≤ d
  · exact (chiCoefAt_nonneg ⟨0, hd⟩ B Ω lam).trans (chiCoefAt_le_chiCoef ⟨0, hd⟩ B Ω lam)
  · rw [chiCoef_def, dite_eq_right hd]
end ChiAtDefs

/-- Positivity of `chiCoef` when `2 ≤ d`, `1 ≤ b`, spectra are pairwise disjoint, and all
cyclic chains are well-posed. -/
theorem chiCoef_pos {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s)
    (hwp : IsAllCycleChainWellPosed B Ω lam) : 0 < chiCoef B Ω lam := by
  let k₀ : Fin d := ⟨0, by omega⟩
  let S := chainSolventFactorAt k₀ B Ω lam ⟨0, Nat.succ_le_of_lt k₀.pos⟩
  have hS_unit : IsUnit S := by
    dsimp only [S]; rw [chainSolventFactorAt_def]
    exact ((isChainWellPosed_iff _ _ _).mp
      ((isAllCycleChainWellPosed_iff B Ω lam).mp hwp k₀)).2 ⟨0, Nat.succ_le_of_lt k₀.pos⟩
  have hSinv_ne : S⁻¹ ≠ 0 := fun h0 ↦ by
    have h1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
    rw [h0, Matrix.mul_zero] at h1
    have h00 := congrFun (congrFun h1 ⟨0, hb⟩) ⟨0, hb⟩; simp at h00
  have hpos_norm : 0 < ‖S⁻¹‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm (mt norm_eq_zero.mp hSinv_ne))
  have hpos_at : 0 < chiCoefAt k₀ B Ω lam := by
    rw [chiCoefAt_def]; exact mul_pos (Real.rpow_pos_of_pos hpos_norm _)
      (nodeBlockGap_pos hd hb k₀ hlam)
  exact hpos_at.trans_le (chiCoefAt_le_chiCoef k₀ B Ω lam)

end ChiFactors

/-! ### 3. Scalar Simplification (`b = 1`) and Condition-Number Bound -/
section ScalarAndConditionBound

private lemma l2OpNorm_one_le {b : ℕ} : ‖(1 : Matrix (Fin b) (Fin b) ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
private lemma l2OpNorm_one_eq_one {b : ℕ} (hb : 1 ≤ b) : ‖(1 : Matrix (Fin b) (Fin b) ℝ)‖ = 1 := by
  refine le_antisymm l2OpNorm_one_le ?_
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  simpa using norm_le_pi_norm (fun _ : Fin b ↦ (1 : ℝ)) ⟨0, hb⟩
private lemma finOne_matrix_eq_smul_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by ext r s; fin_cases r; fin_cases s; simp
private lemma finOne_diagonal_eq_smul_one (v : Fin 1 → ℝ) :
    Matrix.diagonal v = v 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext r s; fin_cases r; fin_cases s; simp
private lemma finOne_conj_eq_self {Om D : Matrix (Fin 1) (Fin 1) ℝ} (hOm : IsUnit Om) :
    Om⁻¹ * D * Om = D := by
  rw [finOne_matrix_eq_smul_one D, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.nonsing_inv_mul Om ((Matrix.isUnit_iff_isUnit_det Om).mp hOm)]

/-- In the scalar case (`b = 1`), well-posedness implies `chiMono lmin lmax B Ω lam = 1`. -/
theorem chiMono_eq_one_of_b_eq_one {d b : ℕ} (hb : b = 1) (lmin lmax : ℝ)
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hwp : IsAllCycleChainWellPosed B Ω lam) : chiMono lmin lmax B Ω lam = 1 := by
  subst hb; refine le_antisymm ?_ (one_le_chiMono lmin lmax B Ω lam)
  rw [chiMono_def]; split_ifs with hd
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_; rw [chiMonoAt_def]; split_ifs with ht
    · refine Finset.sup'_le _ _ fun t _ ↦ ?_
      let j : Fin d := Fin.cast (Nat.sub_add_cancel k.pos) (Fin.castSucc t).rev
      have hOm : IsUnit (chainOmegaHatAt k B Ω lam j) := by
        rw [chainOmegaHatAt_def]
        exact ((isAllCycleChainWellPosed_iff B Ω lam).mp hwp k).isUnit_chainOmegaHat j
      have hBHat : chainBHatAt k B Ω lam j = Matrix.diagonal ((lam ∘ cycleToFront k) j) := by
        rw [chainBHatAt_def, chainBHat_def, ← chainOmegaHatAt_def]; exact finOne_conj_eq_self hOm
      rw [chiMonoFactor_def, hBHat]
      exact max_le (div_self_le_one _) (max_le (div_self_le_one _) le_rfl)
    · exact le_rfl
  · exact le_rfl

private lemma finOne_chainInnerAt_zero {d : ℕ} (k : Fin d)
    {B Ω : Fin d → Matrix (Fin 1) (Fin 1) ℝ} {lam : Fin d → Fin 1 → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hwp : IsAllCycleChainWellPosed B Ω lam) (m : ℕ) (hm : m ≤ d - 1) :
    chainInnerAt k B Ω lam ⟨0, k.pos⟩ m =
      (∏ t : Fin m, (lam k 0 - lam (cycleToFront k ⟨d - 1 - t.1, by omega⟩) 0)) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hwp_k := (isAllCycleChainWellPosed_iff B Ω lam).mp hwp k
  have hΩk : IsUnit (Ω k) := by
    simpa [cycleToFront_apply_zero] using ((isChainWellPosed_iff _ _ _).mp hwp_k).1 ⟨0, k.pos⟩
  have hB0 : (B ∘ cycleToFront k) ⟨0, k.pos⟩ = lam k 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    change B (cycleToFront k ⟨0, k.pos⟩) = _
    rw [cycleToFront_apply_zero, hB k, finOne_conj_eq_self hΩk, finOne_diagonal_eq_smul_one]
  induction m with
  | zero => simp [chainInnerAt_def]
  | succ m ih =>
    have hrev : m < (⟨0, k.pos⟩ : Fin d).rev.1 := by simp [Fin.val_rev]; omega
    rw [chainInnerAt_def, chainInner_succ _ _ _ _ hrev, ← chainInnerAt_def,
      ih (Nat.le_of_succ_le hm), hB0]
    have hBHat : chainBHat (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k)
        ⟨d - 1 - m, by omega⟩ =
        lam (cycleToFront k ⟨d - 1 - m, by omega⟩) 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [chainBHat_def, finOne_conj_eq_self (hwp_k.isUnit_chainOmegaHat _),
        finOne_diagonal_eq_smul_one]; rfl
    rw [hBHat, smul_mul_smul_comm, mul_one, smul_mul_smul_comm, mul_one, ← sub_smul]
    congr 1; rw [mul_comm (lam k 0), ← mul_sub, Fin.prod_univ_castSucc]
    simp [Fin.val_castSucc, Fin.val_last]

/-- In the scalar case (`b = 1`), well-posedness and pairwise disjoint spectra yield
`chiCoef B Ω lam ≤ 1`. -/
theorem chiCoef_le_one_of_b_eq_one {d b : ℕ} (hb : b = 1) (hd : 2 ≤ d)
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hwp : IsAllCycleChainWellPosed B Ω lam)
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s) : chiCoef B Ω lam ≤ 1 := by
  subst hb; rw [chiCoef_def, dite_eq_left (by omega)]; refine Finset.sup'_le _ _ fun k _ ↦ ?_
  let idx : Fin (d - 1) → Fin d := fun t ↦ ⟨d - 1 - t.1, by omega⟩
  let c : ℝ := ∏ t : Fin (d - 1), (lam k 0 - lam (cycleToFront k (idx t)) 0)
  have hjne : ∀ t : Fin (d - 1), cycleToFront k (idx t) ≠ k := fun t heq ↦ by
    have hval := congrArg Fin.val
      ((cycleToFront k).injective (heq.trans (cycleToFront_apply_zero k).symm))
    dsimp only [idx] at hval; omega
  have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ ↦
    sub_ne_zero.mpr (hlam k (cycleToFront k (idx t)) (hjne t).symm 0 0)
  have hS : chainSolventFactorAt k B Ω lam ⟨0, Nat.succ_le_of_lt k.pos⟩ =
      c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [chainSolventFactorAt_def, chainSolventFactor_def, ← chainInnerAt_def,
      show (⟨0, Nat.succ_le_of_lt k.pos⟩ : Fin d).rev.1 = d - 1 by simp [Fin.val_rev]]
    exact finOne_chainInnerAt_zero k hB hwp (d - 1) le_rfl
  have hSinv : (chainSolventFactorAt k B Ω lam ⟨0, Nat.succ_le_of_lt k.pos⟩)⁻¹ =
      c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hS]; exact Matrix.inv_eq_right_inv
      (by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc_ne, one_smul])
  have hnorm : ‖(chainSolventFactorAt k B Ω lam ⟨0, Nat.succ_le_of_lt k.pos⟩)⁻¹‖ = |c|⁻¹ := by
    rw [hSinv, norm_smul, Real.norm_eq_abs, l2OpNorm_one_eq_one le_rfl, mul_one, abs_inv]
  have hgap_pos := nodeBlockGap_pos hd le_rfl k hlam
  have hgap_pow : nodeBlockGap k lam ^ (d - 1) ≤ |c| := by
    have h1 := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ nodeBlockGap_nonneg k lam)
      fun t _ ↦ nodeBlockGap_le hd le_rfl k lam (hjne t) 0 0
    simpa [c, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.abs_prod] using h1
  have hinv_le := (inv_le_inv₀ (abs_pos.mpr hc_ne) (pow_pos hgap_pos _)).mpr hgap_pow
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hrpow : (|c|⁻¹) ^ (1 / ((d : ℝ) - 1)) ≤ (nodeBlockGap k lam)⁻¹ := by
    refine (Real.rpow_le_rpow (inv_nonneg.mpr (abs_nonneg _)) hinv_le
      (div_nonneg zero_le_one hd1_pos.le)).trans_eq ?_
    rw [← Real.rpow_natCast (nodeBlockGap k lam), ← Real.rpow_neg hgap_pos.le,
      ← Real.rpow_mul hgap_pos.le, Nat.cast_sub (by omega), Nat.cast_one, neg_mul,
      mul_one_div_cancel hd1_pos.ne', Real.rpow_neg_one]
  rw [chiCoefAt_def, hnorm]
  exact (mul_le_mul_of_nonneg_right hrpow hgap_pos.le).trans_eq (inv_mul_cancel₀ hgap_pos.ne')

private lemma chiMonoFactor_le_cond {b : ℕ} (lmin lmax : ℝ)
    {Om : Matrix (Fin b) (Fin b) ℝ} (hOm : IsUnit Om) (lam_i : Fin b → ℝ) :
    chiMonoFactor lmin lmax (Om⁻¹ * Matrix.diagonal lam_i * Om) lam_i ≤
      max 1 (‖Om⁻¹‖ * ‖Om‖) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det Om).mp hOm
  have hdiv : ∀ c : ℝ, ‖c • (1 : Matrix (Fin b) (Fin b) ℝ) - Om⁻¹ * Matrix.diagonal lam_i * Om‖ /
      ‖c • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam_i‖ ≤ ‖Om⁻¹‖ * ‖Om‖ := fun c ↦ by
    have heq : c • (1 : Matrix (Fin b) (Fin b) ℝ) - Om⁻¹ * Matrix.diagonal lam_i * Om =
        Om⁻¹ * (c • 1 - Matrix.diagonal lam_i) * Om := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.nonsing_inv_mul Om hdet]
    have hnorm : ‖c • (1 : Matrix (Fin b) (Fin b) ℝ) - Om⁻¹ * Matrix.diagonal lam_i * Om‖ ≤
        (‖Om⁻¹‖ * ‖Om‖) * ‖c • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam_i‖ := by
      calc ‖c • (1 : Matrix (Fin b) (Fin b) ℝ) - Om⁻¹ * Matrix.diagonal lam_i * Om‖
          = ‖Om⁻¹ * (c • 1 - Matrix.diagonal lam_i) * Om‖ := by rw [heq]
        _ ≤ ‖Om⁻¹ * (c • 1 - Matrix.diagonal lam_i)‖ * ‖Om‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖Om⁻¹‖ * ‖c • 1 - Matrix.diagonal lam_i‖) * ‖Om‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = (‖Om⁻¹‖ * ‖Om‖) * ‖c • 1 - Matrix.diagonal lam_i‖ := by ring
    exact div_le_of_le_mul₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hnorm
  rw [chiMonoFactor_def]
  exact max_le ((hdiv lmin).trans (le_max_right _ _))
    (max_le ((hdiv lmax).trans (le_max_right _ _)) (le_max_left _ _))

/-- Condition-number upper bound on `chiMono` in terms of `chainOmegaHatAt k B Ω lam` across all
nodes `k` and off-first indices. -/
theorem chiMono_le_sup_cond_chainOmegaHat {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    (lmin lmax : ℝ) {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hwp : IsAllCycleChainWellPosed B Ω lam) :
    chiMono lmin lmax B Ω lam ≤
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun k : Fin d ↦
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun t : Fin (d - 1) ↦
          max 1 (‖(chainOmegaHatAt k B Ω lam ⟨t.1 + 1, by omega⟩)⁻¹‖ *
            ‖chainOmegaHatAt k B Ω lam ⟨t.1 + 1, by omega⟩‖) := by
  have _ : (1 : ℝ) ≤ ‖(1 : Matrix (Fin b) (Fin b) ℝ)‖ := (l2OpNorm_one_eq_one hb).symm.le
  rw [chiMono_def, dite_eq_left (by omega)]
  refine Finset.sup'_le _ _ fun k _ ↦ le_trans ?_ (Finset.le_sup' (f := fun j : Fin d ↦
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun t : Fin (d - 1) ↦ max 1
      (‖(chainOmegaHatAt j B Ω lam ⟨t.1 + 1, by omega⟩)⁻¹‖ *
        ‖chainOmegaHatAt j B Ω lam ⟨t.1 + 1, by omega⟩‖)) (Finset.mem_univ k))
  rw [chiMonoAt_def, dite_eq_left hd]; refine Finset.sup'_le _ _ fun t _ ↦ ?_
  let s : Fin (d - 1) := ⟨d - 2 - t.1, by omega⟩
  have hj_eq : Fin.cast (Nat.sub_add_cancel k.pos) (Fin.castSucc t).rev = ⟨s.1 + 1, by omega⟩ := by
    ext; simp [s, Fin.val_rev]; omega
  have hOm : IsUnit (chainOmegaHatAt k B Ω lam ⟨s.1 + 1, by omega⟩) := by
    rw [chainOmegaHatAt_def]
    exact ((isAllCycleChainWellPosed_iff B Ω lam).mp hwp k).isUnit_chainOmegaHat _
  have hBHat : chainBHatAt k B Ω lam ⟨s.1 + 1, by omega⟩ =
      (chainOmegaHatAt k B Ω lam ⟨s.1 + 1, by omega⟩)⁻¹ *
        Matrix.diagonal ((lam ∘ cycleToFront k) ⟨s.1 + 1, by omega⟩) *
        chainOmegaHatAt k B Ω lam ⟨s.1 + 1, by omega⟩ := by
    rw [chainBHatAt_def, chainBHat_def, chainOmegaHatAt_def]
  rw [hj_eq, hBHat]
  exact (chiMonoFactor_le_cond lmin lmax hOm _).trans (Finset.le_sup'
    (f := fun u : Fin (d - 1) ↦ max 1 (‖(chainOmegaHatAt k B Ω lam ⟨u.1 + 1, by omega⟩)⁻¹‖ *
      ‖chainOmegaHatAt k B Ω lam ⟨u.1 + 1, by omega⟩‖)) (Finset.mem_univ s))

end ScalarAndConditionBound

/-! ### 4. Linear Factor Bounds and Interpolation Growth Theorem -/
section InterpolationGrowth

private lemma smul_one_sub_diagonal {b : ℕ} (c : ℝ) (lam : Fin b → ℝ) :
    c • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam =
      Matrix.diagonal (fun r ↦ c - lam r) := by ext r s; by_cases hrs : r = s <;> simp [hrs]

/-- Operator-norm bound on `lmin • 1 - Matrix.diagonal lam` and `lmax • 1 - Matrix.diagonal lam`
when every diagonal entry lies in `[lmin, lmax]`. -/
theorem l2OpNorm_sub_diagonal_le {b : ℕ} {lmin lmax : ℝ} (hl : lmin ≤ lmax)
    {lam : Fin b → ℝ} (hlam : ∀ r : Fin b, lam r ∈ Set.Icc lmin lmax) :
    ‖lmin • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam‖ ≤ lmax - lmin ∧
      ‖lmax • (1 : Matrix (Fin b) (Fin b) ℝ) - Matrix.diagonal lam‖ ≤ lmax - lmin := by
  have hnonneg : 0 ≤ lmax - lmin := sub_nonneg.mpr hl; constructor
  · rw [smul_one_sub_diagonal, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hnonneg]
    intro r; rcases hlam r with ⟨hlo, _⟩
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hlo), neg_sub]; linarith
  · rw [smul_one_sub_diagonal, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hnonneg]
    intro r; rcases hlam r with ⟨_, hhi⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hhi)]; linarith

private lemma l2OpNorm_sub_le_abs_add {b : ℕ} (μ c : ℝ) (BHat : Matrix (Fin b) (Fin b) ℝ) :
    ‖μ • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖ ≤
      |μ - c| + ‖c • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖ := by
  have hsplit : μ • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat =
      (μ - c) • (1 : Matrix (Fin b) (Fin b) ℝ) + (c • 1 - BHat) := by rw [sub_smul]; abel
  calc ‖μ • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖
      = ‖(μ - c) • (1 : Matrix (Fin b) (Fin b) ℝ) + (c • 1 - BHat)‖ := by rw [hsplit]
    _ ≤ ‖(μ - c) • (1 : Matrix (Fin b) (Fin b) ℝ)‖ + ‖c • 1 - BHat‖ := norm_add_le _ _
    _ = |μ - c| * ‖(1 : Matrix (Fin b) (Fin b) ℝ)‖ + ‖c • 1 - BHat‖ := by
          rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |μ - c| * 1 + ‖c • 1 - BHat‖ := by gcongr; exact l2OpNorm_one_le
    _ = |μ - c| + ‖c • 1 - BHat‖ := by rw [mul_one]

/-- Linear-factor spectral norm estimate for `μ ∉ [lmin, lmax]`:
`‖μ • 1 - BHat‖ ≤ chiMonoFactor lmin lmax BHat lam_i * max (lmax - μ) (μ - lmin)`. -/
theorem l2OpNorm_sub_chainBHat_le {b : ℕ} {lmin lmax μ : ℝ} (hl : lmin ≤ lmax)
    {BHat Om : Matrix (Fin b) (Fin b) ℝ} {lam_i : Fin b → ℝ}
    (hOm : IsUnit Om) (hBHat : BHat = Om⁻¹ * Matrix.diagonal lam_i * Om)
    (hIcc : ∀ r : Fin b, lam_i r ∈ Set.Icc lmin lmax) (hμ : μ < lmin ∨ lmax < μ) :
    ‖μ • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖ ≤
      chiMonoFactor lmin lmax BHat lam_i * max (lmax - μ) (μ - lmin) := by
  have hchi1 := one_le_chiMonoFactor lmin lmax BHat lam_i
  have hchi0 := zero_le_one.trans hchi1
  obtain ⟨hdiag_min, hdiag_max⟩ := l2OpNorm_sub_diagonal_le hl hIcc
  rcases hμ with hlt | hgt
  · have h1 := (l2OpNorm_sub_le_abs_add μ lmin BHat).trans_eq
      (by rw [abs_of_neg (sub_neg.mpr hlt), neg_sub])
    have h2 := (l2OpNorm_lmin_sub_le_chiMonoFactor_mul lmin lmax hOm hBHat).trans
      (mul_le_mul_of_nonneg_left hdiag_min hchi0)
    have h3 : lmin - μ ≤ chiMonoFactor lmin lmax BHat lam_i * (lmin - μ) :=
      le_mul_of_one_le_left (by linarith) hchi1
    exact (by linarith : ‖μ • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖ ≤
      chiMonoFactor lmin lmax BHat lam_i * (lmax - μ)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hchi0)
  · have h1 := (l2OpNorm_sub_le_abs_add μ lmax BHat).trans_eq (by rw [abs_of_pos (sub_pos.mpr hgt)])
    have h2 := (l2OpNorm_lmax_sub_le_chiMonoFactor_mul lmin lmax hOm hBHat).trans
      (mul_le_mul_of_nonneg_left hdiag_max hchi0)
    have h3 : μ - lmax ≤ chiMonoFactor lmin lmax BHat lam_i * (μ - lmax) :=
      le_mul_of_one_le_left (by linarith) hchi1
    exact (by linarith : ‖μ • (1 : Matrix (Fin b) (Fin b) ℝ) - BHat‖ ≤
      chiMonoFactor lmin lmax BHat lam_i * (μ - lmin)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hchi0)

/-- **Lagrange interpolation expansion** under chain well-posedness:
`scalarEval Φ μ = ∑ k, scalarEval (fundamentalPoly B k) μ * leftEval Φ (B k)`. -/
theorem thm_interpolation_expansion {d b : ℕ}
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hwp : IsAllCycleChainWellPosed B Ω lam) (Φ : Fin d → Matrix (Fin b) (Fin b) ℝ) (μ : ℝ) :
    scalarEval Φ μ = ∑ k : Fin d, scalarEval (fundamentalPoly B k) μ * leftEval Φ (B k) :=
  scalarEval_eq_sum_fundamentalPoly (isUnit_blockVandermonde_of_allCycleChainWellPosed hB hwp) Φ μ

/-- **Interpolation norm bound** under `1 ≤ d` and chain well-posedness:
`‖scalarEval Φ μ‖ ≤ √d * ‖blockStack (fun k ↦ leftEval Φ (B k))‖ *`
`sup'_k ‖scalarEval (fundamentalPoly B k) μ‖`. -/
theorem thm_interpolation_norm_le {d b : ℕ} (hd : 1 ≤ d)
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hwp : IsAllCycleChainWellPosed B Ω lam) (Φ : Fin d → Matrix (Fin b) (Fin b) ℝ) (μ : ℝ) :
    ‖scalarEval Φ μ‖ ≤ Real.sqrt d * ‖blockStack fun k ↦ leftEval Φ (B k)‖ *
      Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
        (fun k : Fin d ↦ ‖scalarEval (fundamentalPoly B k) μ‖) :=
  l2OpNorm_scalarEval_le_sqrt_mul_blockStack hd
    (isUnit_blockVandermonde_of_allCycleChainWellPosed hB hwp) Φ μ

/-- **Pointwise fundamental-polynomial growth bound** for `μ ∉ [lmin, lmax]` under `2 ≤ d`,
`1 ≤ b`, pairwise disjoint spectra inside `[lmin, lmax]`, and all-cycle chain well-posedness. -/
theorem l2OpNorm_scalarEval_fundamentalPoly_le_of_not_mem_Icc {d b : ℕ}
    (hd : 2 ≤ d) (hb : 1 ≤ b) (k : Fin d) {lmin lmax : ℝ}
    {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s)
    (hIcc : ∀ i : Fin d, ∀ r : Fin b, lmin ≤ lam i r ∧ lam i r ≤ lmax)
    (hwp : IsAllCycleChainWellPosed B Ω lam) {μ : ℝ} (hμ : μ < lmin ∨ lmax < μ) :
    ‖scalarEval (fundamentalPoly B k) μ‖ ≤
      (max (lmax - μ) (μ - lmin) / crossBlockGap lam *
        chiMono lmin lmax B Ω lam * chiCoef B Ω lam) ^ (d - 1) := by
  have hl : lmin ≤ lmax := (hIcc ⟨0, by omega⟩ ⟨0, hb⟩).1.trans (hIcc ⟨0, by omega⟩ ⟨0, hb⟩).2
  have hdist0 : 0 ≤ max (lmax - μ) (μ - lmin) := by
    rcases hμ with hlt | hgt
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  have hV := isUnit_blockVandermonde_of_allCycleChainWellPosed hB hwp
  have hwp_k := (isAllCycleChainWellPosed_iff B Ω lam).mp hwp k
  have hchain := l2OpNorm_scalarEval_fundamentalPoly_le_of_chain k hB hwp_k hV μ
  have hfac : ∀ t : Fin (d - 1), ‖μ • (1 : Matrix (Fin b) (Fin b) ℝ) - chainBHatAt k B Ω lam
      (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt k.pos)) (Fin.castSucc t).rev)‖ ≤
      chiMono lmin lmax B Ω lam * max (lmax - μ) (μ - lmin) := fun t ↦ by
    let j : Fin d := Fin.cast (Nat.sub_add_cancel k.pos) (Fin.castSucc t).rev
    have hOm : IsUnit (chainOmegaHatAt k B Ω lam j) := by
      rw [chainOmegaHatAt_def]; exact hwp_k.isUnit_chainOmegaHat j
    have hBHat : chainBHatAt k B Ω lam j = (chainOmegaHatAt k B Ω lam j)⁻¹ *
        Matrix.diagonal ((lam ∘ cycleToFront k) j) * chainOmegaHatAt k B Ω lam j := by
      rw [chainBHatAt_def, chainBHat_def, chainOmegaHatAt_def]
    exact (l2OpNorm_sub_chainBHat_le hl hOm hBHat (fun r ↦ hIcc (cycleToFront k j) r) hμ).trans
      (mul_le_mul_of_nonneg_right ((chiMonoFactor_le_chiMonoAt k lmin lmax B Ω lam hd t).trans
        (chiMonoAt_le_chiMono k lmin lmax B Ω lam)) hdist0)
  have hprod : (∏ t : Fin (d - 1), ‖μ • (1 : Matrix (Fin b) (Fin b) ℝ) - chainBHatAt k B Ω lam
      (Fin.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt k.pos)) (Fin.castSucc t).rev)‖) ≤
      (chiMono lmin lmax B Ω lam * max (lmax - μ) (μ - lmin)) ^ (d - 1) := by
    have hle := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ norm_nonneg _) fun t _ ↦ hfac t
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hle
  have hgap_pos := crossBlockGap_pos hd hb hlam
  let N : ℝ := ‖(chainSolventFactorAt k B Ω lam ⟨0, Nat.succ_le_of_lt k.pos⟩)⁻¹‖
  have hN_rpow : N ^ (1 / ((d : ℝ) - 1)) ≤ chiCoef B Ω lam / crossBlockGap lam := by
    rw [le_div_iff₀ hgap_pos]
    calc N ^ (1 / ((d : ℝ) - 1)) * crossBlockGap lam
        ≤ N ^ (1 / ((d : ℝ) - 1)) * nodeBlockGap k lam :=
          mul_le_mul_of_nonneg_left (crossBlockGap_le_nodeBlockGap k lam)
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = chiCoefAt k B Ω lam := (chiCoefAt_def k B Ω lam).symm
      _ ≤ chiCoef B Ω lam := chiCoefAt_le_chiCoef k B Ω lam
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hN_le : N ≤ (chiCoef B Ω lam / crossBlockGap lam) ^ (d - 1) := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hN_rpow (d - 1)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_sub (by omega),
      Nat.cast_one, one_div_mul_cancel hd1_pos.ne', Real.rpow_one] at hpow
  have hbase0 : 0 ≤ chiMono lmin lmax B Ω lam * max (lmax - μ) (μ - lmin) :=
    mul_nonneg (zero_le_one.trans (one_le_chiMono lmin lmax B Ω lam)) hdist0
  calc ‖scalarEval (fundamentalPoly B k) μ‖
      ≤ (chiMono lmin lmax B Ω lam * max (lmax - μ) (μ - lmin)) ^ (d - 1) *
          (chiCoef B Ω lam / crossBlockGap lam) ^ (d - 1) :=
        hchain.trans (mul_le_mul hprod hN_le (norm_nonneg _) (pow_nonneg hbase0 _))
    _ = (max (lmax - μ) (μ - lmin) / crossBlockGap lam *
          chiMono lmin lmax B Ω lam * chiCoef B Ω lam) ^ (d - 1) := by
        rw [← mul_pow]; congr 1; ring

/-- **Uniform fundamental-polynomial growth bound** for `μ ∉ [lmin, lmax]`:
the `(d - 1)`-th root of `sup'_k ‖scalarEval (fundamentalPoly B k) μ‖` is bounded by
`(max (lmax - μ) (μ - lmin) / crossBlockGap lam) * chiMono lmin lmax B Ω lam * chiCoef B Ω lam`.
-/
theorem thm_interpolation_growth_eq_Gd {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    {lmin lmax : ℝ} {B Ω : Fin d → Matrix (Fin b) (Fin b) ℝ} {lam : Fin d → Fin b → ℝ}
    (hB : ∀ i : Fin d, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hlam : ∀ i j : Fin d, i ≠ j → ∀ r s : Fin b, lam i r ≠ lam j s)
    (hIcc : ∀ i : Fin d, ∀ r : Fin b, lmin ≤ lam i r ∧ lam i r ≤ lmax)
    (hwp : IsAllCycleChainWellPosed B Ω lam) {μ : ℝ} (hμ : μ < lmin ∨ lmax < μ) :
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun k : Fin d ↦ ‖scalarEval (fundamentalPoly B k) μ‖ ^ (1 / ((d : ℝ) - 1))) ≤
      max (lmax - μ) (μ - lmin) / crossBlockGap lam *
        chiMono lmin lmax B Ω lam * chiCoef B Ω lam := by
  have hl : lmin ≤ lmax := (hIcc ⟨0, by omega⟩ ⟨0, hb⟩).1.trans (hIcc ⟨0, by omega⟩ ⟨0, hb⟩).2
  have hdist0 : 0 ≤ max (lmax - μ) (μ - lmin) := by
    rcases hμ with hlt | hgt
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  have hR0 : 0 ≤ max (lmax - μ) (μ - lmin) / crossBlockGap lam *
      chiMono lmin lmax B Ω lam * chiCoef B Ω lam :=
    mul_nonneg (mul_nonneg (div_nonneg hdist0 (crossBlockGap_nonneg lam))
      (zero_le_one.trans (one_le_chiMono lmin lmax B Ω lam))) (chiCoef_nonneg B Ω lam)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  have hk := l2OpNorm_scalarEval_fundamentalPoly_le_of_not_mem_Icc hd hb k hB hlam hIcc hwp hμ
  refine (Real.rpow_le_rpow (norm_nonneg _) hk (div_nonneg zero_le_one hd1_pos.le)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR0, Nat.cast_sub (by omega), Nat.cast_one,
    mul_one_div_cancel hd1_pos.ne', Real.rpow_one]

/-- Exact evaluation of the single fundamental matrix polynomial when `d = 1`. -/
theorem scalarEval_fundamentalPoly_finOne {b : ℕ}
    (B : Fin 1 → Matrix (Fin b) (Fin b) ℝ) (μ : ℝ) : scalarEval (fundamentalPoly B 0) μ = 1 := by
  have hV1 : blockVandermonde B = 1 := by
    ext ⟨i, u⟩ ⟨j, v⟩; fin_cases i; fin_cases j; simp [blockVandermonde_apply, Matrix.one_apply]
  have hfp : IsFundamentalPoly B 0 (fun _ ↦ 1) := by
    rw [isFundamentalPoly_iff]; intro j; fin_cases j
    change (∑ i : Fin 1, B 0 ^ (i : ℕ) * (1 : Matrix (Fin b) (Fin b) ℝ)) =
      if (0 : Fin 1) = 0 then 1 else 0
    simp
  rw [fundamentalPoly_eq_of_isFundamentalPoly (by rw [hV1]; exact isUnit_one) hfp]
  change (∑ i : Fin 1, μ ^ (i : ℕ) • (1 : Matrix (Fin b) (Fin b) ℝ)) = 1
  simp
/-- Degenerate `d = 1` norm bound: `‖scalarEval (fundamentalPoly B 0) μ‖ ≤ 1`. -/
theorem l2OpNorm_scalarEval_fundamentalPoly_finOne {b : ℕ}
    (B : Fin 1 → Matrix (Fin b) (Fin b) ℝ) (μ : ℝ) : ‖scalarEval (fundamentalPoly B 0) μ‖ ≤ 1 := by
  rw [scalarEval_fundamentalPoly_finOne]; exact l2OpNorm_one_le
/-- Degenerate `d = 1` exact norm identity when `1 ≤ b`. -/
theorem l2OpNorm_scalarEval_fundamentalPoly_finOne_eq_one {b : ℕ} (hb : 1 ≤ b)
    (B : Fin 1 → Matrix (Fin b) (Fin b) ℝ) (μ : ℝ) : ‖scalarEval (fundamentalPoly B 0) μ‖ = 1 := by
  rw [scalarEval_fundamentalPoly_finOne]; exact l2OpNorm_one_eq_one hb

end InterpolationGrowth

/-! ### 5. Concrete `d = 3, b = 2` Non-Vacuity Witness -/
section NonVacuityWitness

private def growthWitnessLam : Fin 3 → Fin 2 → ℝ := ![![0, 1], ![2, 3], ![4, 5]]
private def growthWitnessOmega : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.of ![![1, 1], ![0, 1]], Matrix.of ![![1, 2], ![0, 1]], Matrix.of ![![1, 0], ![1, 1]]]

private lemma isUnit_of_det_ne_zero_fin2 {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.det ≠ 0) :
    IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr h)
private lemma eq_of_mul_left_isUnit {b : ℕ} {S A H : Matrix (Fin b) (Fin b) ℝ}
    (hS : IsUnit S) (h : S * A = S * H) : A = H := by
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  rw [← Matrix.one_mul A, ← Matrix.nonsing_inv_mul S hdet, Matrix.mul_assoc, h,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hdet, Matrix.one_mul]
private lemma fin2_conj_eq {Om L D M : Matrix (Fin 2) (Fin 2) ℝ} (hL : L * Om = 1)
    (hM : L * D * Om = M) : Om⁻¹ * D * Om = M := by rw [Matrix.inv_eq_left_inv hL, hM]

private lemma growth_triple_check {B Ω : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ}
    {lam : Fin 3 → Fin 2 → ℝ} (hB : ∀ i, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i)
    (hΩ : ∀ i, IsUnit (Ω i)) {k : Fin 3} (a b c : Fin 3) (h0 : cycleToFront k 0 = a)
    (h1 : cycleToFront k 1 = b) (h2 : cycleToFront k 2 = c) (S1 BH1 S0 : Matrix (Fin 2) (Fin 2) ℝ)
    (hS1 : ∀ r s, (B b - B c) r s = S1 r s) (hS1_det : S1.det ≠ 0)
    (hBH1 : ∀ r s, (S1 * BH1) r s = (B b * S1) r s)
    (hS0 : ∀ r s, (B a * (B a - B c) - (B a - B c) * BH1) r s = S0 r s) (hS0_det : S0.det ≠ 0) :
    IsChainWellPosed (B ∘ cycleToFront k) (Ω ∘ cycleToFront k) (lam ∘ cycleToFront k) := by
  let B' := B ∘ cycleToFront k; let Ω' := Ω ∘ cycleToFront k; let lam' := lam ∘ cycleToFront k
  have hB' : ∀ i, B' i = (Ω' i)⁻¹ * Matrix.diagonal (lam' i) * Ω' i := fun _ ↦ hB _
  have hS2 : chainSolventFactor B' Ω' lam' 2 = 1 := chainSolventFactor_last (by omega) B' Ω' lam'
  have hBH2 : chainBHat B' Ω' lam' 2 = B' 2 := by
    simpa [hS2] using
      chainSolventFactor_mul_chainBHat (hB' 2) (hΩ _) (by rw [hS2]; exact isUnit_one)
  have hS1' : B' 1 - B' 2 = S1 := by
    change B (cycleToFront k 1) - B (cycleToFront k 2) = S1; rw [h1, h2]; exact Matrix.ext hS1
  have hS1_eq : chainSolventFactor B' Ω' lam' 1 = S1 := by
    rw [chainSolventFactor_def]; change chainInner B' Ω' lam' 1 1 = S1
    rw [chainInner_succ B' Ω' lam' 1 (by decide), chainInner_zero, Matrix.mul_one, Matrix.one_mul,
      show (⟨3 - 1 - 0, by omega⟩ : Fin 3) = 2 from rfl, hBH2, hS1']
  have hS1_u : IsUnit (chainSolventFactor B' Ω' lam' 1) :=
    isUnit_of_det_ne_zero_fin2 (by rwa [hS1_eq])
  have hBH1_eq : chainBHat B' Ω' lam' 1 = BH1 := eq_of_mul_left_isUnit hS1_u <| by
    rw [chainSolventFactor_mul_chainBHat (hB' 1) (hΩ _) hS1_u, hS1_eq]; symm
    change S1 * BH1 = B (cycleToFront k 1) * S1; rw [h1]; exact Matrix.ext hBH1
  have hS0' : B' 0 * (B' 0 - B' 2) - (B' 0 - B' 2) * BH1 = S0 := by
    change B (cycleToFront k 0) * (B (cycleToFront k 0) - B (cycleToFront k 2)) -
      (B (cycleToFront k 0) - B (cycleToFront k 2)) * BH1 = S0; rw [h0, h2]; exact Matrix.ext hS0
  have hS0_eq : chainSolventFactor B' Ω' lam' 0 = S0 := by
    rw [chainSolventFactor_def]; change chainInner B' Ω' lam' 0 2 = S0
    rw [chainInner_succ B' Ω' lam' 0 (by decide), chainInner_succ B' Ω' lam' 0 (by decide),
      chainInner_zero, Matrix.mul_one, Matrix.one_mul, show (⟨3 - 1 - 0, by omega⟩ : Fin 3) = 2
      from rfl, show (⟨3 - 1 - 1, by omega⟩ : Fin 3) = 1 from rfl, hBH2, hBH1_eq, hS0']
  have hS0_u : IsUnit (chainSolventFactor B' Ω' lam' 0) :=
    isUnit_of_det_ne_zero_fin2 (by rwa [hS0_eq])
  refine (isChainWellPosed_iff _ _ _).mpr ⟨fun _ ↦ hΩ _, fun i ↦ ?_⟩; fin_cases i
  exacts [hS0_u, hS1_u,
    by change IsUnit (chainSolventFactor B' Ω' lam' 2); rw [hS2]; exact isUnit_one]

/-- Concrete `d = 3, b = 2` non-vacuity witness with eigenvalues in `[0, 5]` and exterior point
`μ = -1`, verifying `1 ≤ chiMono`, `0 < chiCoef`, `0 < crossBlockGap`, `IsAllCycleChainWellPosed`,
and both the interpolation norm estimate and the growth bound. -/
theorem exists_fundamentalPolyGrowth_fin3_fin2_witness :
    ∃ (lam : Fin 3 → Fin 2 → ℝ) (Ω : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
      let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i
      let μ : ℝ := -1
      (1 : ℕ) ≤ 3 ∧ (2 : ℕ) ≤ 3 ∧ (1 : ℕ) ≤ 2 ∧ (∀ i : Fin 3, IsUnit (Ω i)) ∧
        (∀ i : Fin 3, ∀ r : Fin 2, (0 : ℝ) ≤ lam i r ∧ lam i r ≤ 5) ∧
        (∀ i j : Fin 3, i ≠ j → ∀ r s : Fin 2, lam i r ≠ lam j s) ∧
        IsAllCycleChainWellPosed B Ω lam ∧ (1 : ℝ) ≤ chiMono 0 5 B Ω lam ∧
        (0 : ℝ) < chiCoef B Ω lam ∧ (0 : ℝ) < crossBlockGap lam ∧
        (∀ Φ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ, ‖scalarEval Φ μ‖ ≤
          Real.sqrt 3 * ‖blockStack fun k ↦ leftEval Φ (B k)‖ *
            Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
              (fun k : Fin 3 ↦ ‖scalarEval (fundamentalPoly B k) μ‖)) ∧
        Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
            (fun k : Fin 3 ↦ ‖scalarEval (fundamentalPoly B k) μ‖ ^ (1 / ((3 : ℝ) - 1))) ≤
          max ((5 : ℝ) - μ) (μ - 0) / crossBlockGap lam *
            chiMono 0 5 B Ω lam * chiCoef B Ω lam := by
  let Ω := growthWitnessOmega; let lam := growthWitnessLam
  let B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i
  have hB0 : B 0 = Matrix.of ![![0, -1], ![0, 1]] := fin2_conj_eq
    (L := Matrix.of ![![1, -1], ![0, 1]])
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [Ω, growthWitnessOmega, Matrix.mul_apply])
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [Ω, growthWitnessOmega, lam,
      growthWitnessLam, Matrix.mul_apply, Matrix.vecMul])
  have hB1 : B 1 = Matrix.of ![![2, -2], ![0, 3]] := fin2_conj_eq
    (L := Matrix.of ![![1, -2], ![0, 1]])
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [Ω, growthWitnessOmega, Matrix.mul_apply])
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [Ω, growthWitnessOmega, lam,
      growthWitnessLam, Matrix.mul_apply, Matrix.vecMul]; norm_num)
  have hB2 : B 2 = Matrix.of ![![4, 0], ![1, 5]] := fin2_conj_eq
    (L := Matrix.of ![![1, 0], ![-1, 1]])
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [Ω, growthWitnessOmega, Matrix.mul_apply])
    (by ext r s; fin_cases r <;> fin_cases s <;> simp [Ω, growthWitnessOmega, lam,
      growthWitnessLam, Matrix.mul_apply, Matrix.vecMul]; norm_num)
  have hΩ_unit : ∀ i : Fin 3, IsUnit (Ω i) := fun i ↦ by
    fin_cases i <;> exact isUnit_of_det_ne_zero_fin2
      (by simp [Ω, growthWitnessOmega, Matrix.det_fin_two])
  have hlam_Icc : ∀ i : Fin 3, ∀ r : Fin 2, (0 : ℝ) ≤ lam i r ∧ lam i r ≤ 5 := fun i r ↦ by
    fin_cases i <;> fin_cases r <;> simp [lam, growthWitnessLam] <;> norm_num
  have hlam_disj : ∀ i j : Fin 3, i ≠ j → ∀ r s : Fin 2, lam i r ≠ lam j s := fun i j hij r s ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      fin_cases r <;> fin_cases s <;> simp [lam, growthWitnessLam]
  have hB_eq : ∀ i : Fin 3, B i = (Ω i)⁻¹ * Matrix.diagonal (lam i) * Ω i := fun _ ↦ rfl
  have hall : IsAllCycleChainWellPosed B Ω lam := by
    rw [isAllCycleChainWellPosed_iff]; intro k; fin_cases k
    · refine growth_triple_check hB_eq hΩ_unit 0 1 2
        (by rw [cycleToFront_zero (by omega : 1 ≤ 3)]; rfl)
        (by rw [cycleToFront_zero (by omega : 1 ≤ 3)]; rfl)
        (by rw [cycleToFront_zero (by omega : 1 ≤ 3)]; rfl)
        (Matrix.of ![![-2, -2], ![-1, -2]]) (Matrix.of ![![-1, -6], ![2, 6]])
        (Matrix.of ![![-1, -14], ![6, 14]])
        ?_ (by simp [Matrix.det_fin_two]; norm_num) ?_ ?_ (by simp [Matrix.det_fin_two]; norm_num)
      all_goals intro r s; simp only [hB0, hB1, hB2]; fin_cases r <;> fin_cases s <;> simp <;>
        norm_num
    · refine growth_triple_check hB_eq hΩ_unit 1 0 2 (cycleToFront_apply_zero 1)
        (cycleToFront_apply_of_le 1 1 (by decide) (by decide))
        (cycleToFront_apply_of_gt 1 2 (by decide))
        (Matrix.of ![![-4, -1], ![-1, -4]])
        (Matrix.of ![![-(1 / 3 : ℝ), -(4 / 3 : ℝ)], ![(1 / 3 : ℝ), (4 / 3 : ℝ)]])
        (Matrix.of ![![-(2 : ℝ), 0], ![-(8 / 3 : ℝ), -(14 / 3 : ℝ)]])
        ?_ (by simp [Matrix.det_fin_two]; norm_num) ?_ ?_ (by simp [Matrix.det_fin_two])
      all_goals intro r s; simp only [hB0, hB1, hB2]; fin_cases r <;> fin_cases s <;> simp <;>
        norm_num
    · refine growth_triple_check hB_eq hΩ_unit 2 0 1 (cycleToFront_apply_zero 2)
        (cycleToFront_apply_of_le 2 1 (by decide) (by decide))
        (cycleToFront_apply_of_le 2 2 (by decide) (by decide))
        (Matrix.of ![![-2, 1], ![0, -2]]) (Matrix.of ![![0, -(1 / 2 : ℝ)], ![0, 1]])
        (Matrix.of ![![8, 7], ![7, (21 / 2 : ℝ)]])
        ?_ (by simp [Matrix.det_fin_two]) ?_ ?_ (by simp [Matrix.det_fin_two]; norm_num)
      all_goals intro r s; simp only [hB0, hB1, hB2]; fin_cases r <;> fin_cases s <;> simp <;>
        norm_num
  have hμ : (-1 : ℝ) < 0 ∨ (5 : ℝ) < -1 := Or.inl (by norm_num)
  exact ⟨lam, Ω, by omega, by omega, by omega, hΩ_unit, hlam_Icc, hlam_disj, hall,
    one_le_chiMono 0 5 B Ω lam, chiCoef_pos (by omega) (by omega) hlam_disj hall,
    crossBlockGap_pos (by omega) (by omega) hlam_disj,
    fun Φ ↦ thm_interpolation_norm_le (by omega) hB_eq hall Φ (-1),
    thm_interpolation_growth_eq_Gd (by omega) (by omega) hB_eq hlam_disj hlam_Icc hall hμ⟩

end NonVacuityWitness
end Papers.arxiv_2507_10144
