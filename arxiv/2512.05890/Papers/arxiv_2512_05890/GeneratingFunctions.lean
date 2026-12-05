module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Aaron Geary, Robert P.
   Laudone, "Seaweed algebras with restricted part sizes", arXiv:2512.05890v3,
   https://arxiv.org/abs/2512.05890. Original paper copyright (c) 2026 Kassie Archer, Aaron Geary,
   Robert P. Laudone, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05890.MeanderIndex
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FinCases

/-!
# Restricted Meander Sets, Counts, and Generating Functions

This module formalizes the enumerative finsets, counts, and bivariate/univariate formal power
series from Section 1.1 (and Sections 5–6 notation) of Kassie Archer, Aaron Geary, and Robert P.
Laudone, *Seaweed algebras with restricted part sizes* (`arXiv:2512.05890v3`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2512_05890.restrictedMeanders`,
  `Papers.arxiv_2512_05890.indecomposableMeanders`,
  `Papers.arxiv_2512_05890.restrictedIndecompMeanders`,
  `Papers.arxiv_2512_05890.upperIndecompMeanders`: finite sets `\mathcal{M}_n^J`,
  `\mathcal{I}_n`, `\mathcal{I}_n^J`, and `\bar{\mathcal{I}}_n^J`.
- `Papers.arxiv_2512_05890.meanderCount`, `Papers.arxiv_2512_05890.allMeanderCount`,
  `Papers.arxiv_2512_05890.indecompCount`, `Papers.arxiv_2512_05890.indecompTotalCount`:
  enumerative counts `a_{n,k}^J`, `a_{n,k}`, `i_{n,k}^J`, and `i_n^J`.
- `Papers.arxiv_2512_05890.gfX`, `Papers.arxiv_2512_05890.gfY`,
  `Papers.arxiv_2512_05890.bivDeg`, `Papers.arxiv_2512_05890.meanderGF`,
  `Papers.arxiv_2512_05890.allMeanderGF`, `Papers.arxiv_2512_05890.indecompMeanderGF`,
  `Papers.arxiv_2512_05890.indecompLengthGF`, `Papers.arxiv_2512_05890.meanderLengthGF`:
  formal power series `A_J(x, y)`, `A(x, y)`, `I_J(x, y)`, `I_J(x)`, and `A_J(x)`.

## Source correspondence

- Section 1.1 (`lines 212–223`): `restrictedMeanders`, `indecomposableMeanders`,
  `restrictedIndecompMeanders`, `meanderCount`, `allMeanderCount`, `indecompCount`, `meanderGF`,
  `allMeanderGF`, `indecompMeanderGF`.
- Section 5 (`lines 1217, 1266`): `indecompTotalCount`, `indecompLengthGF`, `meanderLengthGF`.
- Section 6 (`line 1371`): `upperIndecompMeanders`.
-/

public section

namespace Papers.arxiv_2512_05890

/-! ### Restricted and indecomposable meander finsets -/

/-- The finite set `\mathcal{M}_n^J` of meanders of length `n` whose compositions have part sizes
in `J`. -/
noncomputable def restrictedMeanders (J : Set ℕ) (n : ℕ) : Finset (Meander n) := by
  classical
  exact Finset.univ.filter (Meander.HasPartsIn J)

@[simp]
theorem mem_restrictedMeanders_iff {J : Set ℕ} {n : ℕ} {M : Meander n} :
    M ∈ restrictedMeanders J n ↔ M.HasPartsIn J := by
  classical
  simp [restrictedMeanders]

/-- The finite set `\mathcal{I}_n` of indecomposable meanders of length `n`. -/
noncomputable def indecomposableMeanders (n : ℕ) : Finset (Meander n) := by
  classical
  exact Finset.univ.filter Meander.IsIndecomposable

@[simp]
theorem mem_indecomposableMeanders_iff {n : ℕ} {M : Meander n} :
    M ∈ indecomposableMeanders n ↔ M.IsIndecomposable := by
  classical
  simp [indecomposableMeanders]

/-- The finite set `\mathcal{I}_n^J` of indecomposable meanders of length `n` with part sizes in
`J`. -/
noncomputable def restrictedIndecompMeanders (J : Set ℕ) (n : ℕ) : Finset (Meander n) := by
  classical
  exact Finset.univ.filter fun M : Meander n ↦ M.IsIndecomposable ∧ M.HasPartsIn J

@[simp]
theorem mem_restrictedIndecompMeanders_iff {J : Set ℕ} {n : ℕ} {M : Meander n} :
    M ∈ restrictedIndecompMeanders J n ↔ M.IsIndecomposable ∧ M.HasPartsIn J := by
  classical
  simp [restrictedIndecompMeanders]

/-- The finite set `\bar{\mathcal{I}}_n^J` of indecomposable meanders `\frac{\lambda}{\mu} \in
\mathcal{I}_n^J` with `\lambda_1 > \mu_1`. -/
noncomputable def upperIndecompMeanders (J : Set ℕ) (n : ℕ) : Finset (Meander n) := by
  classical
  exact (restrictedIndecompMeanders J n).filter fun M ↦ firstPart M.lower < firstPart M.upper

@[simp]
theorem mem_upperIndecompMeanders_iff {J : Set ℕ} {n : ℕ} {M : Meander n} :
    M ∈ upperIndecompMeanders J n ↔
      M.IsIndecomposable ∧ M.HasPartsIn J ∧ firstPart M.lower < firstPart M.upper := by
  classical
  simp [upperIndecompMeanders, and_assoc]

/-! ### Enumerative counts `a_{n,k}^J`, `i_{n,k}^J`, `i_n^J` -/

/-- Number `a_{n,k}^J` of meanders in `\mathcal{M}_n^J` with index `k`. -/
noncomputable def meanderCount (J : Set ℕ) (n k : ℕ) : ℕ := by
  classical
  exact ((restrictedMeanders J n).filter fun M ↦ M.meanderIndex = k).card

/-- Number `a_{n,k}` of all meanders in `\mathcal{M}_n` with index `k`. -/
noncomputable def allMeanderCount (n k : ℕ) : ℕ :=
  meanderCount Set.univ n k

/-- Number `i_{n,k}^J` of indecomposable meanders in `\mathcal{I}_n^J` with index `k`. -/
noncomputable def indecompCount (J : Set ℕ) (n k : ℕ) : ℕ := by
  classical
  exact ((restrictedIndecompMeanders J n).filter fun M ↦ M.meanderIndex = k).card

/-- Total number `i_n^J` of indecomposable meanders in `\mathcal{I}_n^J`. -/
noncomputable def indecompTotalCount (J : Set ℕ) (n : ℕ) : ℕ :=
  (restrictedIndecompMeanders J n).card

theorem meanderCount_def (J : Set ℕ) (n k : ℕ)
    [DecidablePred fun M : Meander n ↦ M.meanderIndex = k] :
    meanderCount J n k =
      ((restrictedMeanders J n).filter fun M ↦ M.meanderIndex = k).card := by
  classical
  unfold meanderCount
  convert rfl

theorem indecompCount_def (J : Set ℕ) (n k : ℕ)
    [DecidablePred fun M : Meander n ↦ M.meanderIndex = k] :
    indecompCount J n k =
      ((restrictedIndecompMeanders J n).filter fun M ↦ M.meanderIndex = k).card := by
  classical
  unfold indecompCount
  convert rfl

theorem indecompTotalCount_def (J : Set ℕ) (n : ℕ) :
    indecompTotalCount J n = (restrictedIndecompMeanders J n).card := by
  rfl

@[simp]
theorem meanderCount_zero (J : Set ℕ) (k : ℕ) :
    meanderCount J 0 k = if k = 0 then 1 else 0 := by
  classical
  unfold meanderCount
  have huniv : restrictedMeanders J 0 = Finset.univ := by
    ext M
    simp only [mem_restrictedMeanders_iff, Meander.hasPartsIn_iff, Finset.mem_univ, iff_true]
    exact ⟨hasPartsIn_zero J M.upper, hasPartsIn_zero J M.lower⟩
  rw [huniv]
  split_ifs with hk
  · subst hk
    have hfilt : (Finset.univ.filter fun M : Meander 0 ↦ M.meanderIndex = 0) = Finset.univ := by
      ext M
      simp
    rw [hfilt, Finset.card_univ, card_meander_zero]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro M _
    simp [Ne.symm hk]

@[simp]
theorem indecompCount_zero_left (J : Set ℕ) (k : ℕ) :
    indecompCount J 0 k = 0 := by
  classical
  unfold indecompCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M hM
  rw [mem_restrictedIndecompMeanders_iff] at hM
  exact absurd hM.1 (Meander.not_isIndecomposable_zero M)

@[simp]
theorem indecompCount_zero_right (J : Set ℕ) (n : ℕ) :
    indecompCount J n 0 = 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact indecompCount_zero_left J 0
  · unfold indecompCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro M _
    have h1 := M.one_le_meanderIndex hn
    omega

@[simp]
theorem indecompTotalCount_zero (J : Set ℕ) :
    indecompTotalCount J 0 = 0 := by
  classical
  unfold indecompTotalCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro M hM
  rw [mem_restrictedIndecompMeanders_iff] at hM
  exact Meander.not_isIndecomposable_zero M hM.1

/-- For `k > n`, `meanderCount J n k = 0` since every meander of length `n` has index `≤ n`. -/
theorem meanderCount_eq_zero_of_lt {J : Set ℕ} {n k : ℕ} (hnk : n < k) :
    meanderCount J n k = 0 := by
  classical
  unfold meanderCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M _
  have hle := M.meanderIndex_le
  omega

/-- For `k > n`, `indecompCount J n k = 0` since every meander of length `n` has index `≤ n`. -/
theorem indecompCount_eq_zero_of_lt {J : Set ℕ} {n k : ℕ} (hnk : n < k) :
    indecompCount J n k = 0 := by
  classical
  unfold indecompCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M _
  have hle := M.meanderIndex_le
  omega

/-! ### Bivariate and univariate formal power series -/

/-- First formal indeterminate `x = X_0` in `MvPowerSeries (Fin 2) ℚ`, tracking length `n`. -/
noncomputable abbrev gfX : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.X 0

/-- Second formal indeterminate `y = X_1` in `MvPowerSeries (Fin 2) ℚ`, tracking index `k`. -/
noncomputable abbrev gfY : MvPowerSeries (Fin 2) ℚ :=
  MvPowerSeries.X 1

/-- Multi-index `(n, k) : Fin 2 →₀ ℕ` corresponding to `x^n y^k` in `MvPowerSeries (Fin 2) ℚ`. -/
noncomputable def bivDeg (n k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 n + Finsupp.single 1 k

theorem bivDeg_def (n k : ℕ) :
    bivDeg n k = Finsupp.single 0 n + Finsupp.single 1 k := by
  rfl

@[simp]
theorem bivDeg_zero_apply (n k : ℕ) : bivDeg n k 0 = n := by
  simp [bivDeg]

@[simp]
theorem bivDeg_one_apply (n k : ℕ) : bivDeg n k 1 = k := by
  simp [bivDeg]

@[simp]
theorem bivDeg_zero_zero : bivDeg 0 0 = 0 := by
  simp [bivDeg]

/-- Every multi-index `d : Fin 2 →₀ ℕ` equals `bivDeg (d 0) (d 1)`. -/
theorem bivDeg_surjective (d : Fin 2 →₀ ℕ) : d = bivDeg (d 0) (d 1) := by
  ext i
  fin_cases i <;> simp

/-- Extensionality on `MvPowerSeries (Fin 2) R` via `bivDeg n k` coefficients. -/
theorem ext_bivDeg {R : Type*} [Semiring R] {F G : MvPowerSeries (Fin 2) R}
    (h : ∀ n k : ℕ, MvPowerSeries.coeff (bivDeg n k) F = MvPowerSeries.coeff (bivDeg n k) G) :
    F = G := by
  ext d
  rw [bivDeg_surjective d]
  exact h (d 0) (d 1)

@[simp]
theorem bivDeg_inj {n₁ k₁ n₂ k₂ : ℕ} :
    bivDeg n₁ k₁ = bivDeg n₂ k₂ ↔ n₁ = n₂ ∧ k₁ = k₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h,
           by simpa using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem bivDeg_add (n₁ k₁ n₂ k₂ : ℕ) :
    bivDeg (n₁ + n₂) (k₁ + k₂) = bivDeg n₁ k₁ + bivDeg n₂ k₂ := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem bivDeg_le_bivDeg_iff {a b n k : ℕ} :
    bivDeg a b ≤ bivDeg n k ↔ a ≤ n ∧ b ≤ k := by
  rw [Finsupp.le_def]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨ha, hb⟩ i
    fin_cases i <;> simpa

@[simp]
theorem bivDeg_sub (n k a b : ℕ) :
    bivDeg n k - bivDeg a b = bivDeg (n - a) (k - b) := by
  ext i
  fin_cases i <;> simp

/-- Monomial representation of `gfX ^ a * gfY ^ b`. -/
theorem gfX_pow_mul_gfY_pow_eq_monomial (a b : ℕ) :
    gfX ^ a * gfY ^ b = MvPowerSeries.monomial (bivDeg a b) (1 : ℚ) := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
    mul_one, ← bivDeg_def]

/-- Coefficient of `gfX ^ a * gfY ^ b` at `bivDeg n k`. -/
theorem coeff_bivDeg_gfX_pow_mul_gfY_pow (a b n k : ℕ) :
    MvPowerSeries.coeff (bivDeg n k) (gfX ^ a * gfY ^ b) =
      if n = a ∧ k = b then 1 else 0 := by
  rw [gfX_pow_mul_gfY_pow_eq_monomial, MvPowerSeries.coeff_monomial]
  simp [bivDeg_inj]

/-- Coefficient shift formula for `(gfX ^ a * gfY ^ b) * F` at `bivDeg n k`. -/
theorem coeff_bivDeg_gfX_pow_mul_gfY_pow_mul (a b n k : ℕ) (F : MvPowerSeries (Fin 2) ℚ) :
    MvPowerSeries.coeff (bivDeg n k) (gfX ^ a * gfY ^ b * F) =
      if a ≤ n ∧ b ≤ k then MvPowerSeries.coeff (bivDeg (n - a) (k - b)) F else 0 := by
  rw [gfX_pow_mul_gfY_pow_eq_monomial, MvPowerSeries.coeff_monomial_mul]
  simp

/-- Bivariate generating function `A_J(x, y) = ∑_{n, k ≥ 0} a_{n,k}^J x^n y^k` in
`MvPowerSeries (Fin 2) ℚ`. -/
noncomputable def meanderGF (J : Set ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (meanderCount J (d 0) (d 1) : ℚ)

/-- Bivariate generating function `A(x, y) = ∑_{n, k ≥ 0} a_{n,k} x^n y^k` for all meanders. -/
noncomputable def allMeanderGF : MvPowerSeries (Fin 2) ℚ :=
  meanderGF Set.univ

/-- Bivariate generating function `I_J(x, y) = ∑_{n, k ≥ 0} i_{n,k}^J x^n y^k` for indecomposable
meanders with parts in `J`. -/
noncomputable def indecompMeanderGF (J : Set ℕ) : MvPowerSeries (Fin 2) ℚ :=
  fun d ↦ (indecompCount J (d 0) (d 1) : ℚ)

/-- Univariate length generating function `I_J(x) = ∑_{n ≥ 0} i_n^J x^n` in `PowerSeries ℚ`. -/
noncomputable def indecompLengthGF (J : Set ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (indecompTotalCount J n : ℚ)

/-- Univariate length generating function `A_J(x) = ∑_{n ≥ 0} |\mathcal{M}_n^J| x^n` in
`PowerSeries ℚ`. -/
noncomputable def meanderLengthGF (J : Set ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ((restrictedMeanders J n).card : ℚ)

@[simp]
theorem coeff_meanderGF (J : Set ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (meanderGF J) = (meanderCount J (d 0) (d 1) : ℚ) := by
  rfl

@[simp]
theorem coeff_indecompMeanderGF (J : Set ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (indecompMeanderGF J) = (indecompCount J (d 0) (d 1) : ℚ) := by
  rfl

@[simp]
theorem constantCoeff_meanderGF (J : Set ℕ) :
    MvPowerSeries.constantCoeff (meanderGF J) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_meanderGF]
  simp

@[simp]
theorem constantCoeff_indecompMeanderGF (J : Set ℕ) :
    MvPowerSeries.constantCoeff (indecompMeanderGF J) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_indecompMeanderGF]
  simp

@[simp]
theorem constantCoeff_one_sub_indecompMeanderGF (J : Set ℕ) :
    MvPowerSeries.constantCoeff (1 - indecompMeanderGF J) = 1 := by
  simp

@[simp]
theorem coeff_indecompLengthGF (J : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (indecompLengthGF J) = (indecompTotalCount J n : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem coeff_meanderLengthGF (J : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (meanderLengthGF J) = ((restrictedMeanders J n).card : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_indecompLengthGF (J : Set ℕ) :
    PowerSeries.constantCoeff (indecompLengthGF J) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_indecompLengthGF]
  simp

end Papers.arxiv_2512_05890
end
