module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Davoud Ataee Tarzanagh, Ankit
   Singh Rawat, Maryam Fazel, Samet Oymak, "Gating is Weighting: Understanding Gated Linear
   Attention through In-context Learning", arXiv:2504.04308 (v1),
   https://arxiv.org/abs/2504.04308. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral-Gap Fixed-Point Theory for WPGD

This module formalizes the fixed-point map `γ ↦ h1 lam a (h2 s σ γ) + 1` arising in the
optimization landscape analysis of weighted preconditioned gradient descent (WPGD) from
`sec/wpgd.tex` and `supp/supp_wpgd_unique.tex` of `arXiv:2504.04308v1`, under standard Lean
axioms.

## Main definitions and results

* `h1` and `h2`: the scalar rational-sum maps appearing in the WPGD stationarity equations.
* `specMin`, `specMax`, `specGap`, `nzSupp`, `nzSpecMin`, `nzSpecMax`, `nzSpecGap`: spectral
  extrema and effective spectral gaps, together with basis-independence for Hermitian matrices.
* `exists_fixedPoint_h1_comp_h2`: existence of a fixed point `γStar ≥ 1` via the Intermediate
  Value Theorem.
* `hasDerivAt_h1`, `hasDerivAt_h2`, `abs_deriv_h1_comp_h2_le_of_one_le`,
  `abs_deriv_h1_comp_h2_le`: explicit derivatives and the spectral-gap derivative bound on
  `[1, ∞)` under the support hypothesis `∀ i, lam i = 0 → a i = 0`.
* `contractingWith_h1_comp_h2`, `existsUnique_fixedPoint_h1_comp_h2`: contraction on `[1, ∞)` and
  existence and uniqueness of the fixed point under the spectral-gap condition.
* `lem_fixedpoint_counterexample`, `lem_fixedpoint_false_without_range_hyp`: explicit
  counterexample showing the derivative bound fails without the support condition
  `∀ i, lam i = 0 → a i = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2504_04308

open scoped BigOperators Matrix NNReal

/-! ## Spectral Extrema and Effective Spectral Gaps -/

/-- Minimum entry of a nonempty real eigenvalue vector `s : Fin d → ℝ`. -/
noncomputable def specMin {d : ℕ} [NeZero d] (s : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty s

/-- Unfolding lemma for `specMin`. -/
theorem specMin_def {d : ℕ} [NeZero d] (s : Fin d → ℝ) :
    specMin s = Finset.univ.inf' Finset.univ_nonempty s := rfl

/-- Maximum entry of a nonempty real eigenvalue vector `s : Fin d → ℝ`. -/
noncomputable def specMax {d : ℕ} [NeZero d] (s : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty s

/-- Unfolding lemma for `specMax`. -/
theorem specMax_def {d : ℕ} [NeZero d] (s : Fin d → ℝ) :
    specMax s = Finset.univ.sup' Finset.univ_nonempty s := rfl

/-- Spectral gap `s_max - s_min` of a nonempty real eigenvalue vector `s : Fin d → ℝ`. -/
noncomputable def specGap {d : ℕ} [NeZero d] (s : Fin d → ℝ) : ℝ :=
  specMax s - specMin s

/-- Unfolding lemma for `specGap`. -/
theorem specGap_def {d : ℕ} [NeZero d] (s : Fin d → ℝ) :
    specGap s = specMax s - specMin s := rfl

theorem specMin_le {d : ℕ} [NeZero d] (s : Fin d → ℝ) (i : Fin d) :
    specMin s ≤ s i :=
  Finset.inf'_le s (Finset.mem_univ i)

theorem le_specMax {d : ℕ} [NeZero d] (s : Fin d → ℝ) (i : Fin d) :
    s i ≤ specMax s :=
  Finset.le_sup' s (Finset.mem_univ i)

theorem le_specMin_iff {d : ℕ} [NeZero d] {s : Fin d → ℝ} {c : ℝ} :
    c ≤ specMin s ↔ ∀ i, c ≤ s i := by
  simp [specMin, Finset.le_inf'_iff]

theorem specMax_le_iff {d : ℕ} [NeZero d] {s : Fin d → ℝ} {c : ℝ} :
    specMax s ≤ c ↔ ∀ i, s i ≤ c := by
  simp [specMax, Finset.sup'_le_iff]

@[simp]
theorem specMin_const {d : ℕ} [NeZero d] (c : ℝ) :
    specMin (fun _ : Fin d ↦ c) = c := by
  apply le_antisymm
  · exact specMin_le (fun _ : Fin d ↦ c) 0
  · exact le_specMin_iff.mpr fun _ ↦ le_rfl

@[simp]
theorem specMin_zero {d : ℕ} [NeZero d] :
    specMin (0 : Fin d → ℝ) = 0 :=
  specMin_const 0

@[simp]
theorem specMax_const {d : ℕ} [NeZero d] (c : ℝ) :
    specMax (fun _ : Fin d ↦ c) = c := by
  apply le_antisymm
  · exact specMax_le_iff.mpr fun _ ↦ le_rfl
  · exact le_specMax (fun _ : Fin d ↦ c) 0

@[simp]
theorem specMax_zero {d : ℕ} [NeZero d] :
    specMax (0 : Fin d → ℝ) = 0 :=
  specMax_const 0

@[simp]
theorem specGap_const {d : ℕ} [NeZero d] (c : ℝ) :
    specGap (fun _ : Fin d ↦ c) = 0 := by
  simp [specGap]

@[simp]
theorem specGap_zero {d : ℕ} [NeZero d] :
    specGap (0 : Fin d → ℝ) = 0 :=
  specGap_const 0

theorem specMin_pos {d : ℕ} [NeZero d] {s : Fin d → ℝ} (hs : ∀ i, 0 < s i) :
    0 < specMin s := by
  simpa [specMin] using hs

theorem specMin_nonneg {d : ℕ} [NeZero d] {s : Fin d → ℝ} (hs : ∀ i, 0 ≤ s i) :
    0 ≤ specMin s :=
  le_specMin_iff.mpr hs

theorem specMin_le_specMax {d : ℕ} [NeZero d] (s : Fin d → ℝ) :
    specMin s ≤ specMax s :=
  (specMin_le s 0).trans (le_specMax s 0)

theorem specMax_nonneg {d : ℕ} [NeZero d] {s : Fin d → ℝ} (hs : ∀ i, 0 ≤ s i) :
    0 ≤ specMax s :=
  (hs 0).trans (le_specMax s 0)

theorem specGap_nonneg {d : ℕ} [NeZero d] (s : Fin d → ℝ) :
    0 ≤ specGap s :=
  sub_nonneg.mpr (specMin_le_specMax s)

theorem sub_le_specGap {d : ℕ} [NeZero d] (s : Fin d → ℝ) (i j : Fin d) :
    s i - s j ≤ specGap s :=
  sub_le_sub (le_specMax s i) (specMin_le s j)

theorem abs_sub_le_specGap {d : ℕ} [NeZero d] (s : Fin d → ℝ) (i j : Fin d) :
    |s i - s j| ≤ specGap s :=
  abs_sub_le_iff.mpr ⟨sub_le_specGap s i j, sub_le_specGap s j i⟩

theorem sq_sub_le_specGap_sq {d : ℕ} [NeZero d] (s : Fin d → ℝ) (i j : Fin d) :
    (s i - s j) ^ 2 ≤ specGap s ^ 2 := by
  rw [← sq_abs (s i - s j)]
  exact sq_le_sq' (by linarith [abs_nonneg (s i - s j), specGap_nonneg s])
    (abs_sub_le_specGap s i j)

/-- Nonzero support `{i | lam i ≠ 0}` of `lam : Fin n → ℝ`. -/
noncomputable def nzSupp {n : ℕ} (lam : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ lam i ≠ 0)

/-- Unfolding lemma for `nzSupp`. -/
theorem nzSupp_def {n : ℕ} (lam : Fin n → ℝ) :
    nzSupp lam = Finset.univ.filter (fun i ↦ lam i ≠ 0) := rfl

@[simp]
theorem mem_nzSupp {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) :
    i ∈ nzSupp lam ↔ lam i ≠ 0 := by
  simp [nzSupp]

@[simp]
theorem nzSupp_zero {n : ℕ} :
    nzSupp (0 : Fin n → ℝ) = ∅ := by
  ext i
  simp

/-- Minimum nonzero entry of `lam : Fin n → ℝ` (or `0` when all entries vanish). -/
noncomputable def nzSpecMin {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  if h : (nzSupp lam).Nonempty then (nzSupp lam).inf' h lam else 0

/-- Unfolding lemma for `nzSpecMin`. -/
theorem nzSpecMin_def {n : ℕ} (lam : Fin n → ℝ) :
    nzSpecMin lam =
      if h : (nzSupp lam).Nonempty then (nzSupp lam).inf' h lam else 0 := rfl

/-- Maximum nonzero entry of `lam : Fin n → ℝ` (or `0` when all entries vanish). -/
noncomputable def nzSpecMax {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  if h : (nzSupp lam).Nonempty then (nzSupp lam).sup' h lam else 0

/-- Unfolding lemma for `nzSpecMax`. -/
theorem nzSpecMax_def {n : ℕ} (lam : Fin n → ℝ) :
    nzSpecMax lam =
      if h : (nzSupp lam).Nonempty then (nzSupp lam).sup' h lam else 0 := rfl

/-- Effective spectral gap over nonzero entries of `lam : Fin n → ℝ`. -/
noncomputable def nzSpecGap {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  if h : (nzSupp lam).Nonempty then
    (nzSupp lam).sup' h lam - (nzSupp lam).inf' h lam
  else 0

/-- Unfolding lemma for `nzSpecGap`. -/
theorem nzSpecGap_def {n : ℕ} (lam : Fin n → ℝ) :
    nzSpecGap lam =
      if h : (nzSupp lam).Nonempty then
        (nzSupp lam).sup' h lam - (nzSupp lam).inf' h lam
      else 0 := rfl

theorem nzSpecMin_of_nonempty {n : ℕ} (lam : Fin n → ℝ) (h : (nzSupp lam).Nonempty) :
    nzSpecMin lam = (nzSupp lam).inf' h lam := by
  simp [nzSpecMin, h]

theorem nzSpecMax_of_nonempty {n : ℕ} (lam : Fin n → ℝ) (h : (nzSupp lam).Nonempty) :
    nzSpecMax lam = (nzSupp lam).sup' h lam := by
  simp [nzSpecMax, h]

theorem nzSpecGap_of_nonempty {n : ℕ} (lam : Fin n → ℝ) (h : (nzSupp lam).Nonempty) :
    nzSpecGap lam = (nzSupp lam).sup' h lam - (nzSupp lam).inf' h lam := by
  simp [nzSpecGap, h]

theorem nzSpecGap_eq_sub {n : ℕ} (lam : Fin n → ℝ) :
    nzSpecGap lam = nzSpecMax lam - nzSpecMin lam := by
  by_cases h : (nzSupp lam).Nonempty
  · simp [nzSpecGap, nzSpecMax, nzSpecMin, h]
  · simp [nzSpecGap, nzSpecMax, nzSpecMin, h]

@[simp]
theorem nzSpecMin_zero {n : ℕ} :
    nzSpecMin (0 : Fin n → ℝ) = 0 := by
  simp [nzSpecMin]

@[simp]
theorem nzSpecMax_zero {n : ℕ} :
    nzSpecMax (0 : Fin n → ℝ) = 0 := by
  simp [nzSpecMax]

@[simp]
theorem nzSpecGap_zero {n : ℕ} :
    nzSpecGap (0 : Fin n → ℝ) = 0 := by
  simp [nzSpecGap]

@[simp]
theorem nzSpecGap_const {n : ℕ} (c : ℝ) :
    nzSpecGap (fun _ : Fin n ↦ c) = 0 := by
  by_cases h : (nzSupp (fun _ : Fin n ↦ c)).Nonempty
  · rw [nzSpecGap_of_nonempty _ h]
    have hsup : (nzSupp (fun _ : Fin n ↦ c)).sup' h (fun _ ↦ c) = c :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _ ↦ c) h.choose_spec)
    have hinf : (nzSupp (fun _ : Fin n ↦ c)).inf' h (fun _ ↦ c) = c :=
      le_antisymm (Finset.inf'_le (fun _ ↦ c) h.choose_spec)
        (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
    rw [hsup, hinf, sub_self]
  · simp [nzSpecGap, h]

theorem nzSpecMin_le {n : ℕ} (lam : Fin n → ℝ) {i : Fin n} (hi : lam i ≠ 0) :
    nzSpecMin lam ≤ lam i := by
  have hi' : i ∈ nzSupp lam := (mem_nzSupp lam i).mpr hi
  rw [nzSpecMin_of_nonempty lam ⟨i, hi'⟩]
  exact Finset.inf'_le lam hi'

theorem le_nzSpecMax {n : ℕ} (lam : Fin n → ℝ) {i : Fin n} (hi : lam i ≠ 0) :
    lam i ≤ nzSpecMax lam := by
  have hi' : i ∈ nzSupp lam := (mem_nzSupp lam i).mpr hi
  rw [nzSpecMax_of_nonempty lam ⟨i, hi'⟩]
  exact Finset.le_sup' lam hi'

theorem nzSpecGap_nonneg {n : ℕ} (lam : Fin n → ℝ) :
    0 ≤ nzSpecGap lam := by
  by_cases h : (nzSupp lam).Nonempty
  · rw [nzSpecGap_of_nonempty lam h]
    obtain ⟨i, hi⟩ := h
    exact sub_nonneg.mpr ((Finset.inf'_le lam hi).trans (Finset.le_sup' lam hi))
  · simp [nzSpecGap, h]

theorem sub_le_nzSpecGap {n : ℕ} (lam : Fin n → ℝ) {i j : Fin n}
    (hi : lam i ≠ 0) (hj : lam j ≠ 0) :
    lam i - lam j ≤ nzSpecGap lam := by
  rw [nzSpecGap_eq_sub]
  exact sub_le_sub (le_nzSpecMax lam hi) (nzSpecMin_le lam hj)

theorem abs_sub_le_nzSpecGap {n : ℕ} (lam : Fin n → ℝ) {i j : Fin n}
    (hi : lam i ≠ 0) (hj : lam j ≠ 0) :
    |lam i - lam j| ≤ nzSpecGap lam :=
  abs_sub_le_iff.mpr ⟨sub_le_nzSpecGap lam hi hj, sub_le_nzSpecGap lam hj hi⟩

theorem sq_sub_le_nzSpecGap_sq {n : ℕ} (lam : Fin n → ℝ) {i j : Fin n}
    (hi : lam i ≠ 0) (hj : lam j ≠ 0) :
    (lam i - lam j) ^ 2 ≤ nzSpecGap lam ^ 2 := by
  rw [← sq_abs (lam i - lam j)]
  exact sq_le_sq' (by linarith [abs_nonneg (lam i - lam j), nzSpecGap_nonneg lam])
    (abs_sub_le_nzSpecGap lam hi hj)

/-! ### Basis Independence for Hermitian Matrices -/

theorem specMin_eq_of_range_eq {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {s : Fin d₁ → ℝ} {t : Fin d₂ → ℝ} (h : Set.range s = Set.range t) :
    specMin s = specMin t := by
  apply le_antisymm
  · rw [le_specMin_iff]
    intro j
    obtain ⟨i, hi⟩ := h.symm ▸ Set.mem_range_self j
    exact hi ▸ specMin_le s i
  · rw [le_specMin_iff]
    intro i
    obtain ⟨j, hj⟩ := h ▸ Set.mem_range_self i
    exact hj ▸ specMin_le t j

theorem specMax_eq_of_range_eq {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {s : Fin d₁ → ℝ} {t : Fin d₂ → ℝ} (h : Set.range s = Set.range t) :
    specMax s = specMax t := by
  apply le_antisymm
  · rw [specMax_le_iff]
    intro i
    obtain ⟨j, hj⟩ := h ▸ Set.mem_range_self i
    exact hj ▸ le_specMax t j
  · rw [specMax_le_iff]
    intro j
    obtain ⟨i, hi⟩ := h.symm ▸ Set.mem_range_self j
    exact hi ▸ le_specMax s i

theorem specGap_eq_of_range_eq {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {s : Fin d₁ → ℝ} {t : Fin d₂ → ℝ} (h : Set.range s = Set.range t) :
    specGap s = specGap t := by
  rw [specGap, specGap, specMax_eq_of_range_eq h, specMin_eq_of_range_eq h]

theorem nzSpecGap_eq_of_range_eq {n₁ n₂ : ℕ}
    {lam : Fin n₁ → ℝ} {mu : Fin n₂ → ℝ} (h : Set.range lam = Set.range mu) :
    nzSpecGap lam = nzSpecGap mu := by
  have hne : (nzSupp lam).Nonempty ↔ (nzSupp mu).Nonempty := by
    constructor
    · rintro ⟨i, hi⟩
      have hi0 : lam i ≠ 0 := (mem_nzSupp lam i).mp hi
      obtain ⟨j, hj⟩ := h ▸ Set.mem_range_self i
      exact ⟨j, (mem_nzSupp mu j).mpr (hj.symm ▸ hi0)⟩
    · rintro ⟨j, hj⟩
      have hj0 : mu j ≠ 0 := (mem_nzSupp mu j).mp hj
      obtain ⟨i, hi⟩ := h.symm ▸ Set.mem_range_self j
      exact ⟨i, (mem_nzSupp lam i).mpr (hi.symm ▸ hj0)⟩
  by_cases h1 : (nzSupp lam).Nonempty
  · have h2 : (nzSupp mu).Nonempty := hne.mp h1
    have hmax : nzSpecMax lam = nzSpecMax mu := by
      rw [nzSpecMax_of_nonempty lam h1, nzSpecMax_of_nonempty mu h2]
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i hi ↦ ?_
        have hi0 : lam i ≠ 0 := (mem_nzSupp lam i).mp hi
        obtain ⟨j, hj⟩ := h ▸ Set.mem_range_self i
        exact hj ▸ Finset.le_sup' mu ((mem_nzSupp mu j).mpr (hj.symm ▸ hi0))
      · refine Finset.sup'_le _ _ fun j hj ↦ ?_
        have hj0 : mu j ≠ 0 := (mem_nzSupp mu j).mp hj
        obtain ⟨i, hi⟩ := h.symm ▸ Set.mem_range_self j
        exact hi ▸ Finset.le_sup' lam ((mem_nzSupp lam i).mpr (hi.symm ▸ hj0))
    have hmin : nzSpecMin lam = nzSpecMin mu := by
      rw [nzSpecMin_of_nonempty lam h1, nzSpecMin_of_nonempty mu h2]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun j hj ↦ ?_
        have hj0 : mu j ≠ 0 := (mem_nzSupp mu j).mp hj
        obtain ⟨i, hi⟩ := h.symm ▸ Set.mem_range_self j
        exact hi ▸ Finset.inf'_le lam ((mem_nzSupp lam i).mpr (hi.symm ▸ hj0))
      · refine Finset.le_inf' _ _ fun i hi ↦ ?_
        have hi0 : lam i ≠ 0 := (mem_nzSupp lam i).mp hi
        obtain ⟨j, hj⟩ := h ▸ Set.mem_range_self i
        exact hj ▸ Finset.inf'_le mu ((mem_nzSupp mu j).mpr (hj.symm ▸ hi0))
    rw [nzSpecGap_eq_sub, nzSpecGap_eq_sub, hmax, hmin]
  · have h2 : ¬ (nzSupp mu).Nonempty := mt hne.mpr h1
    simp [nzSpecGap, h1, h2]

theorem specMin_eigenvalues_congr {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA₁ hA₂ : A.IsHermitian) :
    specMin hA₁.eigenvalues = specMin hA₂.eigenvalues := rfl

theorem specMax_eigenvalues_congr {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA₁ hA₂ : A.IsHermitian) :
    specMax hA₁.eigenvalues = specMax hA₂.eigenvalues := rfl

theorem specGap_eigenvalues_congr {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA₁ hA₂ : A.IsHermitian) :
    specGap hA₁.eigenvalues = specGap hA₂.eigenvalues := rfl

theorem nzSpecGap_eigenvalues_congr {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA₁ hA₂ : A.IsHermitian) :
    nzSpecGap hA₁.eigenvalues = nzSpecGap hA₂.eigenvalues := rfl

theorem specMin_eigenvalues_eq_sInf_spectrum {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    specMin hA.eigenvalues = sInf (spectrum ℝ A) := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  apply le_antisymm
  · refine le_csInf ⟨hA.eigenvalues 0, Set.mem_range_self 0⟩ ?_
    rintro x ⟨i, rfl⟩
    exact specMin_le hA.eigenvalues i
  · rw [le_specMin_iff]
    intro i
    exact csInf_le ⟨specMin hA.eigenvalues, by rintro x ⟨j, rfl⟩; exact specMin_le _ j⟩
      (Set.mem_range_self i)

theorem specMax_eigenvalues_eq_sSup_spectrum {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    specMax hA.eigenvalues = sSup (spectrum ℝ A) := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  apply le_antisymm
  · rw [specMax_le_iff]
    intro i
    exact le_csSup ⟨specMax hA.eigenvalues, by rintro x ⟨j, rfl⟩; exact le_specMax _ j⟩
      (Set.mem_range_self i)
  · refine csSup_le ⟨hA.eigenvalues 0, Set.mem_range_self 0⟩ ?_
    rintro x ⟨i, rfl⟩
    exact le_specMax hA.eigenvalues i

theorem specGap_eigenvalues_eq_spectrum {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    specGap hA.eigenvalues = sSup (spectrum ℝ A) - sInf (spectrum ℝ A) := by
  rw [specGap, specMax_eigenvalues_eq_sSup_spectrum hA,
    specMin_eigenvalues_eq_sInf_spectrum hA]

theorem nzSpecGap_eigenvalues_eq_spectrum {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    nzSpecGap hA.eigenvalues = sSup (spectrum ℝ A \ {0}) - sInf (spectrum ℝ A \ {0}) := by
  have hspec : spectrum ℝ A \ {0} = hA.eigenvalues '' (nzSupp hA.eigenvalues : Set (Fin d)) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    ext x
    simp only [Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff, Set.mem_image,
      Finset.mem_coe, mem_nzSupp]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
  by_cases h : (nzSupp hA.eigenvalues).Nonempty
  · rw [nzSpecGap_of_nonempty _ h]
    have hsup : (nzSupp hA.eigenvalues).sup' h hA.eigenvalues = sSup (spectrum ℝ A \ {0}) := by
      rw [hspec]
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i hi ↦ ?_
        exact le_csSup ⟨nzSpecMax hA.eigenvalues, by
          rintro x ⟨j, hj, rfl⟩; exact le_nzSpecMax _ ((mem_nzSupp _ j).mp hj)⟩ ⟨i, hi, rfl⟩
      · refine csSup_le (let ⟨i, hi⟩ := h; ⟨_, i, hi, rfl⟩) ?_
        rintro x ⟨i, hi, rfl⟩
        exact Finset.le_sup' hA.eigenvalues hi
    have hinf : (nzSupp hA.eigenvalues).inf' h hA.eigenvalues = sInf (spectrum ℝ A \ {0}) := by
      rw [hspec]
      apply le_antisymm
      · refine le_csInf (let ⟨i, hi⟩ := h; ⟨_, i, hi, rfl⟩) ?_
        rintro x ⟨i, hi, rfl⟩
        exact Finset.inf'_le hA.eigenvalues hi
      · refine Finset.le_inf' _ _ fun i hi ↦ ?_
        exact csInf_le ⟨nzSpecMin hA.eigenvalues, by
          rintro x ⟨j, hj, rfl⟩; exact nzSpecMin_le _ ((mem_nzSupp _ j).mp hj)⟩ ⟨i, hi, rfl⟩
    rw [hsup, hinf]
  · have hempty : spectrum ℝ A \ {0} = ∅ := by
      rw [hspec, Finset.not_nonempty_iff_eq_empty.mp h]
      simp
    simp [nzSpecGap, h, hempty]

private lemma spectrum_diagonal_eq_range {d : ℕ} (s : Fin d → ℝ) :
    spectrum ℝ (Matrix.diagonal s) = Set.range s := by
  ext x
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal,
    Matrix.diagonal_sub, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  simp [isUnit_iff_ne_zero, sub_eq_zero, eq_comm]

private lemma isHermitian_diagonal_real {d : ℕ} (s : Fin d → ℝ) :
    (Matrix.diagonal s).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
  by_cases h : i = j <;> simp [h, eq_comm]

theorem range_eigenvalues_eq_of_orth_diag {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hA : A.IsHermitian) (hU : Uᵀ * U = 1) (hdiag : A = U * Matrix.diagonal s * Uᵀ) :
    Set.range hA.eigenvalues = Set.range s := by
  have hchar : A.charpoly = (Matrix.diagonal s).charpoly := by
    rw [hdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hd := isHermitian_diagonal_real s
  have heig : hA.eigenvalues = hd.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hA hd).mpr hchar
  rw [heig, ← hd.spectrum_real_eq_range_eigenvalues, spectrum_diagonal_eq_range]

theorem specMin_eq_of_orth_diag {d : ℕ} [NeZero d]
    {A U : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hA : A.IsHermitian) (hU : Uᵀ * U = 1) (hdiag : A = U * Matrix.diagonal s * Uᵀ) :
    specMin hA.eigenvalues = specMin s :=
  specMin_eq_of_range_eq (range_eigenvalues_eq_of_orth_diag hA hU hdiag)

theorem specMax_eq_of_orth_diag {d : ℕ} [NeZero d]
    {A U : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hA : A.IsHermitian) (hU : Uᵀ * U = 1) (hdiag : A = U * Matrix.diagonal s * Uᵀ) :
    specMax hA.eigenvalues = specMax s :=
  specMax_eq_of_range_eq (range_eigenvalues_eq_of_orth_diag hA hU hdiag)

theorem specGap_eq_of_orth_diag {d : ℕ} [NeZero d]
    {A U : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hA : A.IsHermitian) (hU : Uᵀ * U = 1) (hdiag : A = U * Matrix.diagonal s * Uᵀ) :
    specGap hA.eigenvalues = specGap s :=
  specGap_eq_of_range_eq (range_eigenvalues_eq_of_orth_diag hA hU hdiag)

theorem nzSpecGap_eq_of_orth_diag {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hA : A.IsHermitian) (hU : Uᵀ * U = 1) (hdiag : A = U * Matrix.diagonal s * Uᵀ) :
    nzSpecGap hA.eigenvalues = nzSpecGap s :=
  nzSpecGap_eq_of_range_eq (range_eigenvalues_eq_of_orth_diag hA hU hdiag)

/-! ## The Fixed-Point Functions `h1` and `h2` -/

/-- The outer rational-sum map `h1(lam, a, gbar)`. -/
noncomputable def h1 {n : ℕ} (lam a : Fin n → ℝ) (gbar : ℝ) : ℝ :=
  (∑ i, lam i * a i ^ 2 / (1 + lam i * gbar) ^ 2) /
    (∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2)

/-- Unfolding lemma for `h1`. -/
theorem h1_def {n : ℕ} (lam a : Fin n → ℝ) (gbar : ℝ) :
    h1 lam a gbar =
      (∑ i, lam i * a i ^ 2 / (1 + lam i * gbar) ^ 2) /
        (∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2) := rfl

@[simp]
theorem h1_zero_vec {n : ℕ} (lam : Fin n → ℝ) (gbar : ℝ) :
    h1 lam 0 gbar = 0 := by
  simp [h1]

@[simp]
theorem h1_zero_lam {n : ℕ} (a : Fin n → ℝ) (gbar : ℝ) :
    h1 0 a gbar = 0 := by
  simp [h1]

@[simp]
theorem h1_dim_zero (lam a : Fin 0 → ℝ) (gbar : ℝ) :
    h1 lam a gbar = 0 := by
  simp [h1]

/-- The inner rational-sum map `h2(s, σ, γ)`. -/
noncomputable def h2 {d : ℕ} (s : Fin d → ℝ) (σ : ℝ) (γ : ℝ) : ℝ :=
  let M := σ ^ 2 + ∑ i, s i
  (1 + M * (∑ i, s i ^ 2 / (M + s i * γ) ^ 2) /
    (∑ i, s i ^ 3 / (M + s i * γ) ^ 2))⁻¹

/-- Unfolding lemma for `h2`. -/
theorem h2_def {d : ℕ} (s : Fin d → ℝ) (σ γ : ℝ) :
    h2 s σ γ =
      (1 + (σ ^ 2 + ∑ i, s i) *
        (∑ i, s i ^ 2 / ((σ ^ 2 + ∑ i, s i) + s i * γ) ^ 2) /
        (∑ i, s i ^ 3 / ((σ ^ 2 + ∑ i, s i) + s i * γ) ^ 2))⁻¹ := rfl

@[simp]
theorem h2_zero_vec {d : ℕ} (σ γ : ℝ) :
    h2 (0 : Fin d → ℝ) σ γ = 1 := by
  simp [h2]

@[simp]
theorem h2_dim_zero (s : Fin 0 → ℝ) (σ γ : ℝ) :
    h2 s σ γ = 1 := by
  simp [h2]

/-! ### Positivity and Bounds on `[0, ∞)` and `[1, ∞)` -/

theorem h1_denom_pos {n : ℕ} (lam a : Fin n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) {gbar : ℝ} (hgbar : 0 ≤ gbar) :
    0 < ∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := ha
  have hterm : 0 < a i₀ ^ 2 / (1 + lam i₀ * gbar) ^ 2 := by
    have h1_pos : 0 < 1 + lam i₀ * gbar := by
      linarith [mul_nonneg (hlam i₀) hgbar]
    exact div_pos (sq_pos_of_ne_zero hi₀) (sq_pos_of_pos h1_pos)
  refine lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun i ↦ a i ^ 2 / (1 + lam i * gbar) ^ 2)
    (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i₀))

theorem h1_nonneg {n : ℕ} (lam a : Fin n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (gbar : ℝ) :
    0 ≤ h1 lam a gbar := by
  rw [h1_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun i _ ↦ ?_)
  · exact div_nonneg (mul_nonneg (hlam i) (sq_nonneg _)) (sq_nonneg _)
  · exact div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem h1_pos {n : ℕ} (lam a : Fin n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, 0 < lam i ∧ a i ≠ 0) {gbar : ℝ} (hgbar : 0 ≤ gbar) :
    0 < h1 lam a gbar := by
  obtain ⟨i₀, hi₀_lam, hi₀_a⟩ := ha
  have hden : 0 < ∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2 :=
    h1_denom_pos lam a hlam ⟨i₀, hi₀_a⟩ hgbar
  have hterm : 0 < lam i₀ * a i₀ ^ 2 / (1 + lam i₀ * gbar) ^ 2 := by
    have h1_pos : 0 < 1 + lam i₀ * gbar := by linarith [mul_nonneg (hlam i₀) hgbar]
    exact div_pos (mul_pos hi₀_lam (sq_pos_of_ne_zero hi₀_a)) (sq_pos_of_pos h1_pos)
  have hnum : 0 < ∑ i, lam i * a i ^ 2 / (1 + lam i * gbar) ^ 2 :=
    lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun i ↦ lam i * a i ^ 2 / (1 + lam i * gbar) ^ 2)
      (fun i _ ↦ div_nonneg (mul_nonneg (hlam i) (sq_nonneg _)) (sq_nonneg _))
      (Finset.mem_univ i₀))
  exact div_pos hnum hden

theorem h1_le_specMax {n : ℕ} [NeZero n] (lam a : Fin n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) {gbar : ℝ} (hgbar : 0 ≤ gbar) :
    h1 lam a gbar ≤ specMax lam := by
  have hden : 0 < ∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2 := h1_denom_pos lam a hlam ha hgbar
  rw [h1_def, div_le_iff₀ hden, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoef : 0 ≤ a i ^ 2 / (1 + lam i * gbar) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    lam i * a i ^ 2 / (1 + lam i * gbar) ^ 2
        = lam i * (a i ^ 2 / (1 + lam i * gbar) ^ 2) := by ring
    _ ≤ specMax lam * (a i ^ 2 / (1 + lam i * gbar) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_specMax lam i) hcoef

theorem h1_const_lam {n : ℕ} (a : Fin n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (ha : ∃ i, a i ≠ 0) {gbar : ℝ} (hgbar : 0 ≤ gbar) :
    h1 (fun _ ↦ c) a gbar = c := by
  have hden : 0 < ∑ i, a i ^ 2 / (1 + c * gbar) ^ 2 :=
    h1_denom_pos (fun _ ↦ c) a (fun _ ↦ hc) ha hgbar
  rw [h1_def]
  have hnum : (∑ i, c * a i ^ 2 / (1 + c * gbar) ^ 2) =
      c * ∑ i, a i ^ 2 / (1 + c * gbar) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum, mul_div_cancel_right₀ _ hden.ne']

theorem h2_M_pos {d : ℕ} [NeZero d] (s : Fin d → ℝ) (σ : ℝ) (hs : ∀ i, 0 < s i) :
    0 < σ ^ 2 + ∑ i, s i := by
  have hsum : 0 < ∑ i, s i := Finset.sum_pos (fun i _ ↦ hs i) Finset.univ_nonempty
  linarith [sq_nonneg σ]

theorem h2_denom_pos {d : ℕ} [NeZero d] (s : Fin d → ℝ) (σ : ℝ)
    (hs : ∀ i, 0 < s i) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < ∑ i, s i ^ 3 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2 := by
  have hM : 0 < σ ^ 2 + ∑ j, s j := h2_M_pos s σ hs
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hu : 0 < (σ ^ 2 + ∑ j, s j) + s i * γ := by
    linarith [mul_nonneg (hs i).le hγ]
  exact div_pos (pow_pos (hs i) 3) (sq_pos_of_pos hu)

theorem h2_num_pos {d : ℕ} [NeZero d] (s : Fin d → ℝ) (σ : ℝ)
    (hs : ∀ i, 0 < s i) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < ∑ i, s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2 := by
  have hM : 0 < σ ^ 2 + ∑ j, s j := h2_M_pos s σ hs
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hu : 0 < (σ ^ 2 + ∑ j, s j) + s i * γ := by
    linarith [mul_nonneg (hs i).le hγ]
  exact div_pos (sq_pos_of_pos (hs i)) (sq_pos_of_pos hu)

theorem h2_pos {d : ℕ} [NeZero d] (s : Fin d → ℝ) (σ : ℝ)
    (hs : ∀ i, 0 < s i) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < h2 s σ γ := by
  have hM : 0 < σ ^ 2 + ∑ i, s i := h2_M_pos s σ hs
  have hC : 0 < ∑ i, s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2 := h2_num_pos s σ hs hγ
  have hB : 0 < ∑ i, s i ^ 3 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2 := h2_denom_pos s σ hs hγ
  rw [h2_def]
  exact inv_pos.mpr (by linarith [div_pos (mul_pos hM hC) hB])

theorem h2_lt_one {d : ℕ} [NeZero d] (s : Fin d → ℝ) (σ : ℝ)
    (hs : ∀ i, 0 < s i) {γ : ℝ} (hγ : 0 ≤ γ) :
    h2 s σ γ < 1 := by
  have hM : 0 < σ ^ 2 + ∑ i, s i := h2_M_pos s σ hs
  have hC : 0 < ∑ i, s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2 := h2_num_pos s σ hs hγ
  have hB : 0 < ∑ i, s i ^ 3 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2 := h2_denom_pos s σ hs hγ
  rw [h2_def]
  exact inv_lt_one_of_one_lt₀ (by linarith [div_pos (mul_pos hM hC) hB])

theorem h2_ge_inv_one_add {d : ℕ} [NeZero d] (s : Fin d → ℝ) (σ : ℝ)
    (hs : ∀ i, 0 < s i) {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 + (σ ^ 2 + ∑ i, s i) / specMin s)⁻¹ ≤ h2 s σ γ := by
  have hM : 0 < σ ^ 2 + ∑ i, s i := h2_M_pos s σ hs
  have hsmin : 0 < specMin s := specMin_pos hs
  have hC : 0 < ∑ i, s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2 := h2_num_pos s σ hs hγ
  have hB : 0 < ∑ i, s i ^ 3 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2 := h2_denom_pos s σ hs hγ
  have hmin_le : specMin s * (∑ i, s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2) ≤
      ∑ i, s i ^ 3 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hq : 0 ≤ s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2 :=
      div_nonneg (sq_nonneg _) (sq_nonneg _)
    calc
      specMin s * (s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2)
          ≤ s i * (s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2) :=
          mul_le_mul_of_nonneg_right (specMin_le s i) hq
      _ = s i ^ 3 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2 := by ring
  have hdiv : (∑ i, s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2) /
      (∑ i, s i ^ 3 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2) ≤ 1 / specMin s := by
    rw [div_le_div_iff₀ hB hsmin]
    linarith
  have hA_le : 1 + (σ ^ 2 + ∑ i, s i) * (∑ i, s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2) /
      (∑ i, s i ^ 3 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2) ≤
      1 + (σ ^ 2 + ∑ i, s i) / specMin s := by
    have hmul : (σ ^ 2 + ∑ i, s i) * (∑ i, s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2) /
        (∑ i, s i ^ 3 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2) ≤
        (σ ^ 2 + ∑ i, s i) / specMin s := by
      calc
        (σ ^ 2 + ∑ i, s i) * (∑ i, s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2) /
            (∑ i, s i ^ 3 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2)
            = (σ ^ 2 + ∑ i, s i) * ((∑ i, s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2) /
                (∑ i, s i ^ 3 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2)) := by ring
        _ ≤ (σ ^ 2 + ∑ i, s i) * (1 / specMin s) := mul_le_mul_of_nonneg_left hdiv hM.le
        _ = (σ ^ 2 + ∑ i, s i) / specMin s := by ring
    linarith
  have hA_pos : 0 < 1 + (σ ^ 2 + ∑ i, s i) *
      (∑ i, s i ^ 2 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2) /
      (∑ i, s i ^ 3 / ((σ ^ 2 + ∑ j, s j) + s i * γ) ^ 2) := by
    linarith [div_pos (mul_pos hM hC) hB]
  rw [h2_def]
  exact (inv_le_inv₀ (by positivity) hA_pos).mpr hA_le

theorem h2_one_vec {d : ℕ} [NeZero d] (σ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    h2 (fun _ : Fin d ↦ (1 : ℝ)) σ γ = (d + σ ^ 2 + 1)⁻¹ := by
  have hden : 0 < ∑ _i : Fin d, (1 : ℝ) ^ 3 / ((σ ^ 2 + ∑ _j : Fin d, (1 : ℝ)) + 1 * γ) ^ 2 :=
    h2_denom_pos (fun _ : Fin d ↦ (1 : ℝ)) σ (fun _ ↦ one_pos) hγ
  rw [h2_def]
  have hsum_eq : (∑ _i : Fin d, (1 : ℝ) ^ 2 / ((σ ^ 2 + ∑ _j : Fin d, (1 : ℝ)) + 1 * γ) ^ 2) =
      (∑ _i : Fin d, (1 : ℝ) ^ 3 / ((σ ^ 2 + ∑ _j : Fin d, (1 : ℝ)) + 1 * γ) ^ 2) := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp
  rw [hsum_eq, mul_div_assoc, div_self hden.ne', mul_one]
  congr 1
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  ring

/-! ## Explicit Derivatives and Spectral-Gap Derivative Bounds -/

private lemma hasDerivAt_const_div_add_mul_sq {c p q x : ℝ} (hx : p + q * x ≠ 0) :
    HasDerivAt (fun t ↦ c / (p + q * t) ^ 2) (-2 * c * q / (p + q * x) ^ 3) x := by
  have hlin : HasDerivAt (fun t ↦ p + q * t) q x := by
    simpa using (hasDerivAt_const x p).fun_add ((hasDerivAt_id x).const_mul q)
  have hsq : HasDerivAt (fun t ↦ (p + q * t) ^ 2) (2 * (p + q * x) ^ 1 * q) x :=
    hlin.pow 2
  have hinv : HasDerivAt (fun t ↦ ((p + q * t) ^ 2)⁻¹)
      (-(2 * (p + q * x) ^ 1 * q) / ((p + q * x) ^ 2) ^ 2) x :=
    hsq.fun_inv (pow_ne_zero 2 hx)
  have hmul : HasDerivAt (fun t ↦ c * ((p + q * t) ^ 2)⁻¹)
      (c * (-(2 * (p + q * x) ^ 1 * q) / ((p + q * x) ^ 2) ^ 2)) x :=
    (hasDerivAt_const x c).fun_mul hinv |>.congr_deriv (by ring)
  have hfn : (fun t ↦ c * ((p + q * t) ^ 2)⁻¹) = (fun t ↦ c / (p + q * t) ^ 2) := by
    ext t
    rw [div_eq_mul_inv]
  rw [hfn] at hmul
  convert hmul using 1
  field_simp [hx]

private lemma deriv_h1_numer_identity {n : ℕ} (lam a : Fin n → ℝ) (gbar : ℝ)
    (hv : ∀ i, 1 + lam i * gbar ≠ 0) :
    (-2 * ∑ i, lam i ^ 2 * a i ^ 2 / (1 + lam i * gbar) ^ 3) *
        (∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2) -
      (∑ i, lam i * a i ^ 2 / (1 + lam i * gbar) ^ 2) *
        (-2 * ∑ i, lam i * a i ^ 2 / (1 + lam i * gbar) ^ 3) =
      -(∑ i, ∑ j, a i ^ 2 * a j ^ 2 * (lam i - lam j) ^ 2 /
        ((1 + lam i * gbar) ^ 3 * (1 + lam j * gbar) ^ 3)) := by
  let f : Fin n → Fin n → ℝ := fun i j ↦
    a i ^ 2 * a j ^ 2 * (lam i * lam j * (1 + lam i * gbar) - lam i ^ 2 * (1 + lam j * gbar)) /
      ((1 + lam i * gbar) ^ 3 * (1 + lam j * gbar) ^ 3)
  have h1 : (-2 * ∑ i, lam i ^ 2 * a i ^ 2 / (1 + lam i * gbar) ^ 3) *
      (∑ j, a j ^ 2 / (1 + lam j * gbar) ^ 2) =
      ∑ i, ∑ j, (-2 * (lam i ^ 2 * a i ^ 2 / (1 + lam i * gbar) ^ 3)) *
        (a j ^ 2 / (1 + lam j * gbar) ^ 2) := by
    have hmul : -2 * ∑ i, lam i ^ 2 * a i ^ 2 / (1 + lam i * gbar) ^ 3 =
        ∑ i, -2 * (lam i ^ 2 * a i ^ 2 / (1 + lam i * gbar) ^ 3) := Finset.mul_sum ..
    rw [hmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have h2 : (∑ i, lam i * a i ^ 2 / (1 + lam i * gbar) ^ 2) *
      (-2 * ∑ j, lam j * a j ^ 2 / (1 + lam j * gbar) ^ 3) =
      ∑ i, ∑ j, (lam i * a i ^ 2 / (1 + lam i * gbar) ^ 2) *
        (-2 * (lam j * a j ^ 2 / (1 + lam j * gbar) ^ 3)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hL : (-2 * ∑ i, lam i ^ 2 * a i ^ 2 / (1 + lam i * gbar) ^ 3) *
        (∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2) -
      (∑ i, lam i * a i ^ 2 / (1 + lam i * gbar) ^ 2) *
        (-2 * ∑ i, lam i * a i ^ 2 / (1 + lam i * gbar) ^ 3) =
      2 * ∑ i, ∑ j, f i j := by
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f]
    field_simp [hv i, hv j]
    ring
  have hsymm : 2 * ∑ i, ∑ j, f i j =
      -(∑ i, ∑ j, a i ^ 2 * a j ^ 2 * (lam i - lam j) ^ 2 /
        ((1 + lam i * gbar) ^ 3 * (1 + lam j * gbar) ^ 3)) := by
    have hsum2 : 2 * ∑ i, ∑ j, f i j = ∑ i, ∑ j, (f i j + f j i) := by
      calc
        2 * ∑ i, ∑ j, f i j = (∑ i, ∑ j, f i j) + ∑ j, ∑ i, f i j := by
          rw [two_mul, Finset.sum_comm]
        _ = (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i := rfl
        _ = ∑ i, ∑ j, (f i j + f j i) := by
          simp only [← Finset.sum_add_distrib]
    rw [hsum2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f]
    field_simp [hv i, hv j]
    ring
  rw [hL, hsymm]

private lemma deriv_h2_numer_identity {d : ℕ} (s : Fin d → ℝ) (M γ : ℝ)
    (hu : ∀ i, M + s i * γ ≠ 0) :
    (-2 * ∑ i, s i ^ 3 / (M + s i * γ) ^ 3) * (∑ i, s i ^ 3 / (M + s i * γ) ^ 2) -
      (∑ i, s i ^ 2 / (M + s i * γ) ^ 2) * (-2 * ∑ i, s i ^ 4 / (M + s i * γ) ^ 3) =
      M * ∑ i, ∑ j, s i ^ 2 * s j ^ 2 * (s i - s j) ^ 2 /
        ((M + s i * γ) ^ 3 * (M + s j * γ) ^ 3) := by
  let f : Fin d → Fin d → ℝ := fun i j ↦
    s i ^ 2 * s j ^ 2 * (s j ^ 2 * (M + s i * γ) - s i * s j * (M + s j * γ)) /
      ((M + s i * γ) ^ 3 * (M + s j * γ) ^ 3)
  have h1 : (-2 * ∑ i, s i ^ 3 / (M + s i * γ) ^ 3) * (∑ j, s j ^ 3 / (M + s j * γ) ^ 2) =
      ∑ i, ∑ j, (-2 * (s i ^ 3 / (M + s i * γ) ^ 3)) * (s j ^ 3 / (M + s j * γ) ^ 2) := by
    have hmul : -2 * ∑ i, s i ^ 3 / (M + s i * γ) ^ 3 =
        ∑ i, -2 * (s i ^ 3 / (M + s i * γ) ^ 3) := Finset.mul_sum ..
    rw [hmul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have h2 : (∑ i, s i ^ 2 / (M + s i * γ) ^ 2) * (-2 * ∑ j, s j ^ 4 / (M + s j * γ) ^ 3) =
      ∑ i, ∑ j, (s i ^ 2 / (M + s i * γ) ^ 2) * (-2 * (s j ^ 4 / (M + s j * γ) ^ 3)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hL : (-2 * ∑ i, s i ^ 3 / (M + s i * γ) ^ 3) * (∑ i, s i ^ 3 / (M + s i * γ) ^ 2) -
      (∑ i, s i ^ 2 / (M + s i * γ) ^ 2) * (-2 * ∑ i, s i ^ 4 / (M + s i * γ) ^ 3) =
      2 * ∑ i, ∑ j, f i j := by
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f]
    field_simp [hu i, hu j]
    ring
  have hsymm : 2 * ∑ i, ∑ j, f i j =
      M * ∑ i, ∑ j, s i ^ 2 * s j ^ 2 * (s i - s j) ^ 2 /
        ((M + s i * γ) ^ 3 * (M + s j * γ) ^ 3) := by
    have hsum2 : 2 * ∑ i, ∑ j, f i j = ∑ i, ∑ j, (f i j + f j i) := by
      calc
        2 * ∑ i, ∑ j, f i j = (∑ i, ∑ j, f i j) + ∑ j, ∑ i, f i j := by
          rw [two_mul, Finset.sum_comm]
        _ = (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i := rfl
        _ = ∑ i, ∑ j, (f i j + f j i) := by
          simp only [← Finset.sum_add_distrib]
    rw [hsum2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f]
    field_simp [hu i, hu j]
    ring
  rw [hL, hsymm]

/-- Explicit derivative formula for `h1 lam a` on `[0, ∞)`. -/
theorem hasDerivAt_h1 {n : ℕ} (lam a : Fin n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) {gbar : ℝ} (hgbar : 0 ≤ gbar) :
    HasDerivAt (h1 lam a)
      (-(∑ i, ∑ j, a i ^ 2 * a j ^ 2 * (lam i - lam j) ^ 2 /
          ((1 + lam i * gbar) ^ 3 * (1 + lam j * gbar) ^ 3)) /
        (∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2) ^ 2) gbar := by
  have hv : ∀ i, 1 + lam i * gbar ≠ 0 := fun i ↦ by
    linarith [mul_nonneg (hlam i) hgbar]
  have hden : 0 < ∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2 :=
    h1_denom_pos lam a hlam ha hgbar
  have hD : HasDerivAt (fun t ↦ ∑ i, lam i * a i ^ 2 / (1 + lam i * t) ^ 2)
      (-2 * ∑ i, lam i ^ 2 * a i ^ 2 / (1 + lam i * gbar) ^ 3) gbar := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      hasDerivAt_const_div_add_mul_sq (c := lam i * a i ^ 2) (p := 1) (q := lam i) (hv i)
    convert hsum using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hE : HasDerivAt (fun t ↦ ∑ i, a i ^ 2 / (1 + lam i * t) ^ 2)
      (-2 * ∑ i, lam i * a i ^ 2 / (1 + lam i * gbar) ^ 3) gbar := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      hasDerivAt_const_div_add_mul_sq (c := a i ^ 2) (p := 1) (q := lam i) (hv i)
    convert hsum using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiv := hD.fun_div hE hden.ne'
  have hfn : (fun t ↦ (∑ i, lam i * a i ^ 2 / (1 + lam i * t) ^ 2) /
      (∑ i, a i ^ 2 / (1 + lam i * t) ^ 2)) = h1 lam a := rfl
  rw [hfn, deriv_h1_numer_identity lam a gbar hv] at hdiv
  exact hdiv

theorem deriv_h1_eq {n : ℕ} (lam a : Fin n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) {gbar : ℝ} (hgbar : 0 ≤ gbar) :
    deriv (h1 lam a) gbar =
      -(∑ i, ∑ j, a i ^ 2 * a j ^ 2 * (lam i - lam j) ^ 2 /
          ((1 + lam i * gbar) ^ 3 * (1 + lam j * gbar) ^ 3)) /
        (∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2) ^ 2 :=
  (hasDerivAt_h1 lam a hlam ha hgbar).deriv

theorem deriv_h1_nonpos {n : ℕ} (lam a : Fin n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) {gbar : ℝ} (hgbar : 0 ≤ gbar) :
    deriv (h1 lam a) gbar ≤ 0 := by
  rw [deriv_h1_eq lam a hlam ha hgbar, div_nonpos_iff]
  right
  refine ⟨neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_),
    sq_nonneg _⟩
  have hvi : 0 < 1 + lam i * gbar := by linarith [mul_nonneg (hlam i) hgbar]
  have hvj : 0 < 1 + lam j * gbar := by linarith [mul_nonneg (hlam j) hgbar]
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg (pow_pos hvi 3).le (pow_pos hvj 3).le)

theorem abs_deriv_h1_le {n : ℕ} (lam a : Fin n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) (hsupp : ∀ i, lam i = 0 → a i = 0)
    {gbar : ℝ} (hgbar : 0 ≤ gbar) :
    |deriv (h1 lam a) gbar| ≤ nzSpecGap lam ^ 2 := by
  have hnonpos : deriv (h1 lam a) gbar ≤ 0 := deriv_h1_nonpos lam a hlam ha hgbar
  have hden : 0 < ∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2 :=
    h1_denom_pos lam a hlam ha hgbar
  rw [abs_of_nonpos hnonpos, deriv_h1_eq lam a hlam ha hgbar, neg_div, neg_neg,
    div_le_iff₀ (sq_pos_of_pos hden)]
  have hbound : ∑ i, ∑ j, a i ^ 2 * a j ^ 2 * (lam i - lam j) ^ 2 /
        ((1 + lam i * gbar) ^ 3 * (1 + lam j * gbar) ^ 3) ≤
      nzSpecGap lam ^ 2 * (∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2) ^ 2 := by
    have hE2 : (∑ i, a i ^ 2 / (1 + lam i * gbar) ^ 2) ^ 2 =
        ∑ i, ∑ j, (a i ^ 2 / (1 + lam i * gbar) ^ 2) *
          (a j ^ 2 / (1 + lam j * gbar) ^ 2) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hE2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hvi : 1 ≤ 1 + lam i * gbar := by linarith [mul_nonneg (hlam i) hgbar]
    have hvj : 1 ≤ 1 + lam j * gbar := by linarith [mul_nonneg (hlam j) hgbar]
    by_cases hi : lam i = 0
    · simp only [hsupp i hi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, zero_div, mul_zero, le_refl]
    · by_cases hj : lam j = 0
      · simp only [hsupp j hj, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, zero_mul, zero_div, le_refl]
      · have hv_prod : 1 ≤ (1 + lam i * gbar) * (1 + lam j * gbar) := by
          nlinarith
        have hgap : (lam i - lam j) ^ 2 ≤ nzSpecGap lam ^ 2 :=
          sq_sub_le_nzSpecGap_sq lam hi hj
        have hterm_nonneg : 0 ≤ a i ^ 2 * a j ^ 2 /
            ((1 + lam i * gbar) ^ 2 * (1 + lam j * gbar) ^ 2) :=
          div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have hfrac : (lam i - lam j) ^ 2 / ((1 + lam i * gbar) * (1 + lam j * gbar)) ≤
            nzSpecGap lam ^ 2 := by
          calc
            (lam i - lam j) ^ 2 / ((1 + lam i * gbar) * (1 + lam j * gbar))
                ≤ (lam i - lam j) ^ 2 / 1 :=
                div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one hv_prod
            _ = (lam i - lam j) ^ 2 := div_one _
            _ ≤ nzSpecGap lam ^ 2 := hgap
        calc
          a i ^ 2 * a j ^ 2 * (lam i - lam j) ^ 2 /
              ((1 + lam i * gbar) ^ 3 * (1 + lam j * gbar) ^ 3)
              = (a i ^ 2 * a j ^ 2 / ((1 + lam i * gbar) ^ 2 * (1 + lam j * gbar) ^ 2)) *
                  ((lam i - lam j) ^ 2 / ((1 + lam i * gbar) * (1 + lam j * gbar))) := by
                rw [div_mul_div_comm]
                congr 1
                ring
          _ ≤ (a i ^ 2 * a j ^ 2 / ((1 + lam i * gbar) ^ 2 * (1 + lam j * gbar) ^ 2)) *
                nzSpecGap lam ^ 2 :=
              mul_le_mul_of_nonneg_left hfrac hterm_nonneg
          _ = nzSpecGap lam ^ 2 *
                ((a i ^ 2 / (1 + lam i * gbar) ^ 2) * (a j ^ 2 / (1 + lam j * gbar) ^ 2)) := by
              rw [mul_comm _ (nzSpecGap lam ^ 2)]
              congr 1
              rw [div_mul_div_comm]
  exact hbound

/-- Explicit derivative formula for `h2 s σ` on `[0, ∞)`. -/
theorem hasDerivAt_h2 {d : ℕ} [NeZero d] (s : Fin d → ℝ) (σ : ℝ)
    (hs : ∀ i, 0 < s i) {γ : ℝ} (hγ : 0 ≤ γ) :
    HasDerivAt (h2 s σ)
      (let M := σ ^ 2 + ∑ i, s i;
       let B := ∑ i, s i ^ 3 / (M + s i * γ) ^ 2;
       let C := ∑ i, s i ^ 2 / (M + s i * γ) ^ 2;
       -(M ^ 2 * ∑ i, ∑ j, s i ^ 2 * s j ^ 2 * (s i - s j) ^ 2 /
           ((M + s i * γ) ^ 3 * (M + s j * γ) ^ 3)) / (B + M * C) ^ 2) γ := by
  let M := σ ^ 2 + ∑ i, s i
  let B := ∑ i, s i ^ 3 / (M + s i * γ) ^ 2
  let C := ∑ i, s i ^ 2 / (M + s i * γ) ^ 2
  have hM : 0 < M := h2_M_pos s σ hs
  have hu : ∀ i, M + s i * γ ≠ 0 := fun i ↦ by
    have : 0 < M + s i * γ := by linarith [mul_nonneg (hs i).le hγ]
    exact this.ne'
  have hB_pos : 0 < B := h2_denom_pos s σ hs hγ
  have hC_pos : 0 < C := h2_num_pos s σ hs hγ
  have hB : HasDerivAt (fun t ↦ ∑ i, s i ^ 3 / (M + s i * t) ^ 2)
      (-2 * ∑ i, s i ^ 4 / (M + s i * γ) ^ 3) γ := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      hasDerivAt_const_div_add_mul_sq (c := s i ^ 3) (p := M) (q := s i) (hu i)
    convert hsum using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hC : HasDerivAt (fun t ↦ ∑ i, s i ^ 2 / (M + s i * t) ^ 2)
      (-2 * ∑ i, s i ^ 3 / (M + s i * γ) ^ 3) γ := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      hasDerivAt_const_div_add_mul_sq (c := s i ^ 2) (p := M) (q := s i) (hu i)
    convert hsum using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiv := hC.fun_div hB hB_pos.ne'
  have hA : HasDerivAt
      (fun t ↦ 1 + M * ((∑ i, s i ^ 2 / (M + s i * t) ^ 2) /
        (∑ i, s i ^ 3 / (M + s i * t) ^ 2)))
      (M * (((-2 * ∑ i, s i ^ 3 / (M + s i * γ) ^ 3) * B -
        C * (-2 * ∑ i, s i ^ 4 / (M + s i * γ) ^ 3)) / B ^ 2)) γ := by
    simpa using (hasDerivAt_const γ (1 : ℝ)).fun_add (hdiv.const_mul M)
  have hA_val : 1 + M * (C / B) ≠ 0 := by
    have : 0 < 1 + M * (C / B) := by linarith [mul_pos hM (div_pos hC_pos hB_pos)]
    exact this.ne'
  have hinv := hA.fun_inv hA_val
  have hfn : (fun t ↦ (1 + M * ((∑ i, s i ^ 2 / (M + s i * t) ^ 2) /
      (∑ i, s i ^ 3 / (M + s i * t) ^ 2)))⁻¹) = h2 s σ := by
    ext t
    simp [h2, M, mul_div_assoc]
  rw [hfn] at hinv
  refine hinv.congr_deriv ?_
  dsimp only
  change -(M * (((-2 * ∑ i, s i ^ 3 / (M + s i * γ) ^ 3) * B -
      C * (-2 * ∑ i, s i ^ 4 / (M + s i * γ) ^ 3)) / B ^ 2)) / (1 + M * (C / B)) ^ 2 =
    -(M ^ 2 * ∑ i, ∑ j, s i ^ 2 * s j ^ 2 * (s i - s j) ^ 2 /
        ((M + s i * γ) ^ 3 * (M + s j * γ) ^ 3)) / (B + M * C) ^ 2
  rw [deriv_h2_numer_identity s M γ hu]
  set S := ∑ i, ∑ j, s i ^ 2 * s j ^ 2 * (s i - s j) ^ 2 /
    ((M + s i * γ) ^ 3 * (M + s j * γ) ^ 3)
  have hBMC_ne : B + M * C ≠ 0 := by linarith [mul_pos hM hC_pos]
  field_simp [hB_pos.ne', hBMC_ne]

theorem deriv_h2_eq {d : ℕ} [NeZero d] (s : Fin d → ℝ) (σ : ℝ)
    (hs : ∀ i, 0 < s i) {γ : ℝ} (hγ : 0 ≤ γ) :
    deriv (h2 s σ) γ =
      (let M := σ ^ 2 + ∑ i, s i;
       let B := ∑ i, s i ^ 3 / (M + s i * γ) ^ 2;
       let C := ∑ i, s i ^ 2 / (M + s i * γ) ^ 2;
       -(M ^ 2 * ∑ i, ∑ j, s i ^ 2 * s j ^ 2 * (s i - s j) ^ 2 /
           ((M + s i * γ) ^ 3 * (M + s j * γ) ^ 3)) / (B + M * C) ^ 2) :=
  (hasDerivAt_h2 s σ hs hγ).deriv

theorem deriv_h2_nonpos {d : ℕ} [NeZero d] (s : Fin d → ℝ) (σ : ℝ)
    (hs : ∀ i, 0 < s i) {γ : ℝ} (hγ : 0 ≤ γ) :
    deriv (h2 s σ) γ ≤ 0 := by
  rw [deriv_h2_eq s σ hs hγ]
  dsimp only
  refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) ?_))
    (sq_nonneg _)
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hui : 0 < (σ ^ 2 + ∑ k, s k) + s i * γ := by
    linarith [h2_M_pos s σ hs, mul_nonneg (hs i).le hγ]
  have huj : 0 < (σ ^ 2 + ∑ k, s k) + s j * γ := by
    linarith [h2_M_pos s σ hs, mul_nonneg (hs j).le hγ]
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (mul_nonneg (pow_pos hui 3).le (pow_pos huj 3).le)

theorem abs_deriv_h2_le {d : ℕ} [NeZero d] (s : Fin d → ℝ) (σ : ℝ)
    (hs : ∀ i, 0 < s i) {γ : ℝ} (hγ : 1 ≤ γ) :
    |deriv (h2 s σ) γ| ≤ specGap s ^ 2 / ((σ ^ 2 + ∑ i, s i) + specMin s) ^ 2 := by
  have hγ0 : 0 ≤ γ := le_trans zero_le_one hγ
  have hnonpos : deriv (h2 s σ) γ ≤ 0 := deriv_h2_nonpos s σ hs hγ0
  let M := σ ^ 2 + ∑ i, s i
  let B := ∑ i, s i ^ 3 / (M + s i * γ) ^ 2
  let C := ∑ i, s i ^ 2 / (M + s i * γ) ^ 2
  let S := ∑ i, ∑ j, s i ^ 2 * s j ^ 2 * (s i - s j) ^ 2 /
    ((M + s i * γ) ^ 3 * (M + s j * γ) ^ 3)
  have hM : 0 < M := h2_M_pos s σ hs
  have hB : 0 < B := h2_denom_pos s σ hs hγ0
  have hC : 0 < C := h2_num_pos s σ hs hγ0
  have hsmin : 0 < specMin s := specMin_pos hs
  have hMsmin : 0 < M + specMin s := add_pos hM hsmin
  have hBMC : M * C ≤ B + M * C := le_add_of_nonneg_left hB.le
  have hstep1 : M ^ 2 * S / (B + M * C) ^ 2 ≤ S / C ^ 2 := by
    have hS_nonneg : 0 ≤ S := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      have hui : 0 < M + s i * γ := by linarith [mul_nonneg (hs i).le hγ0]
      have huj : 0 < M + s j * γ := by linarith [mul_nonneg (hs j).le hγ0]
      exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg (pow_pos hui 3).le (pow_pos huj 3).le)
    have hsq : (M * C) ^ 2 ≤ (B + M * C) ^ 2 :=
      pow_le_pow_left₀ (mul_pos hM hC).le hBMC 2
    calc
      M ^ 2 * S / (B + M * C) ^ 2
          ≤ M ^ 2 * S / (M * C) ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hS_nonneg)
            (sq_pos_of_pos (mul_pos hM hC)) hsq
      _ = S / C ^ 2 := by
          field_simp [hM.ne', hC.ne']
  have hstep2 : S ≤ (specGap s ^ 2 / (M + specMin s) ^ 2) * C ^ 2 := by
    have hC2 : C ^ 2 = ∑ i, ∑ j, (s i ^ 2 / (M + s i * γ) ^ 2) *
        (s j ^ 2 / (M + s j * γ) ^ 2) := by
      simp only [C, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hC2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hui : M + specMin s ≤ M + s i * γ := by
      nlinarith [specMin_le s i, hs i]
    have huj : M + specMin s ≤ M + s j * γ := by
      nlinarith [specMin_le s j, hs j]
    have hprod_le : (M + specMin s) ^ 2 ≤ (M + s i * γ) * (M + s j * γ) := by
      rw [sq]
      exact mul_le_mul hui huj hMsmin.le (hMsmin.le.trans hui)
    have hfrac : (s i - s j) ^ 2 / ((M + s i * γ) * (M + s j * γ)) ≤
        specGap s ^ 2 / (M + specMin s) ^ 2 := by
      calc
        (s i - s j) ^ 2 / ((M + s i * γ) * (M + s j * γ))
            ≤ (s i - s j) ^ 2 / (M + specMin s) ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hMsmin) hprod_le
        _ ≤ specGap s ^ 2 / (M + specMin s) ^ 2 :=
            div_le_div_of_nonneg_right (sq_sub_le_specGap_sq s i j) (sq_nonneg _)
    have hterm_nonneg : 0 ≤ s i ^ 2 * s j ^ 2 / ((M + s i * γ) ^ 2 * (M + s j * γ) ^ 2) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    calc
      s i ^ 2 * s j ^ 2 * (s i - s j) ^ 2 / ((M + s i * γ) ^ 3 * (M + s j * γ) ^ 3)
          = (s i ^ 2 * s j ^ 2 / ((M + s i * γ) ^ 2 * (M + s j * γ) ^ 2)) *
              ((s i - s j) ^ 2 / ((M + s i * γ) * (M + s j * γ))) := by
            rw [div_mul_div_comm]
            congr 1
            ring
      _ ≤ (s i ^ 2 * s j ^ 2 / ((M + s i * γ) ^ 2 * (M + s j * γ) ^ 2)) *
            (specGap s ^ 2 / (M + specMin s) ^ 2) :=
          mul_le_mul_of_nonneg_left hfrac hterm_nonneg
      _ = (specGap s ^ 2 / (M + specMin s) ^ 2) *
            ((s i ^ 2 / (M + s i * γ) ^ 2) * (s j ^ 2 / (M + s j * γ) ^ 2)) := by
          rw [mul_comm _ (specGap s ^ 2 / (M + specMin s) ^ 2)]
          congr 1
          rw [div_mul_div_comm]
  rw [abs_of_nonpos hnonpos, deriv_h2_eq s σ hs hγ0]
  dsimp only
  rw [neg_div, neg_neg]
  calc
    M ^ 2 * S / (B + M * C) ^ 2 ≤ S / C ^ 2 := hstep1
    _ ≤ ((specGap s ^ 2 / (M + specMin s) ^ 2) * C ^ 2) / C ^ 2 :=
        div_le_div_of_nonneg_right hstep2 (sq_nonneg _)
    _ = specGap s ^ 2 / (M + specMin s) ^ 2 := by
        rw [mul_div_cancel_right₀ _ (sq_pos_of_pos hC).ne']

theorem hasDerivAt_h1_comp_h2 {d n : ℕ} [NeZero d]
    (lam a : Fin n → ℝ) (s : Fin d → ℝ) (σ : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) (hs : ∀ i, 0 < s i)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    HasDerivAt (fun t ↦ h1 lam a (h2 s σ t))
      (deriv (h1 lam a) (h2 s σ γ) * deriv (h2 s σ) γ) γ := by
  have hg : HasDerivAt (h2 s σ) (deriv (h2 s σ) γ) γ :=
    (hasDerivAt_h2 s σ hs hγ).deriv ▸ hasDerivAt_h2 s σ hs hγ
  have h2_nonneg : 0 ≤ h2 s σ γ := (h2_pos s σ hs hγ).le
  have hf : HasDerivAt (h1 lam a) (deriv (h1 lam a) (h2 s σ γ)) (h2 s σ γ) :=
    (hasDerivAt_h1 lam a hlam ha h2_nonneg).deriv ▸ hasDerivAt_h1 lam a hlam ha h2_nonneg
  exact hf.comp γ hg

theorem deriv_h1_comp_h2_eq {d n : ℕ} [NeZero d]
    (lam a : Fin n → ℝ) (s : Fin d → ℝ) (σ : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) (hs : ∀ i, 0 < s i)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    deriv (fun t ↦ h1 lam a (h2 s σ t)) γ =
      deriv (h1 lam a) (h2 s σ γ) * deriv (h2 s σ) γ :=
  (hasDerivAt_h1_comp_h2 lam a s σ hlam ha hs hγ).deriv

/-- Non-strict derivative bound for `γ ↦ h1 lam a (h2 s σ γ)` on `[1, ∞)` under the
support condition `∀ i, lam i = 0 → a i = 0`. -/
theorem abs_deriv_h1_comp_h2_le_of_one_le {d n : ℕ} [NeZero d]
    (lam a : Fin n → ℝ) (s : Fin d → ℝ) (σ γ : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) (hsupp : ∀ i, lam i = 0 → a i = 0)
    (hs : ∀ i, 0 < s i) (hγ : 1 ≤ γ) :
    |deriv (fun t ↦ h1 lam a (h2 s σ t)) γ| ≤
      (specGap s ^ 2 * nzSpecGap lam ^ 2) / ((σ ^ 2 + ∑ i, s i) + specMin s) ^ 2 := by
  have hγ0 : 0 ≤ γ := le_trans zero_le_one hγ
  have h2_nonneg : 0 ≤ h2 s σ γ := (h2_pos s σ hs hγ0).le
  rw [deriv_h1_comp_h2_eq lam a s σ hlam ha hs hγ0, abs_mul]
  have h1_bd := abs_deriv_h1_le lam a hlam ha hsupp h2_nonneg
  have h2_bd := abs_deriv_h2_le s σ hs hγ
  calc
    |deriv (h1 lam a) (h2 s σ γ)| * |deriv (h2 s σ) γ|
        ≤ nzSpecGap lam ^ 2 * (specGap s ^ 2 / ((σ ^ 2 + ∑ i, s i) + specMin s) ^ 2) :=
        mul_le_mul h1_bd h2_bd (abs_nonneg _) (sq_nonneg _)
    _ = (specGap s ^ 2 * nzSpecGap lam ^ 2) / ((σ ^ 2 + ∑ i, s i) + specMin s) ^ 2 := by
        ring

/-- Strict contraction derivative bound for `γ ↦ h1 lam a (h2 s σ γ)` on `[1, ∞)` under
the spectral-gap inequality and support condition `∀ i, lam i = 0 → a i = 0`. -/
theorem abs_deriv_h1_comp_h2_le {d n : ℕ} [NeZero d]
    (lam a : Fin n → ℝ) (s : Fin d → ℝ) (σ γ : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) (hsupp : ∀ i, lam i = 0 → a i = 0)
    (hs : ∀ i, 0 < s i) (hγ : 1 ≤ γ)
    (hgap : specGap s * nzSpecGap lam < (σ ^ 2 + ∑ i, s i) + specMin s) :
    |deriv (fun t ↦ h1 lam a (h2 s σ t)) γ| ≤
        (specGap s ^ 2 * nzSpecGap lam ^ 2) / ((σ ^ 2 + ∑ i, s i) + specMin s) ^ 2 ∧
      (specGap s ^ 2 * nzSpecGap lam ^ 2) / ((σ ^ 2 + ∑ i, s i) + specMin s) ^ 2 < 1 := by
  refine ⟨abs_deriv_h1_comp_h2_le_of_one_le lam a s σ γ hlam ha hsupp hs hγ, ?_⟩
  have hM : 0 < (σ ^ 2 + ∑ i, s i) + specMin s :=
    add_pos (h2_M_pos s σ hs) (specMin_pos hs)
  have hprod_nonneg : 0 ≤ specGap s * nzSpecGap lam :=
    mul_nonneg (specGap_nonneg s) (nzSpecGap_nonneg lam)
  have hratio_lt : specGap s * nzSpecGap lam / ((σ ^ 2 + ∑ i, s i) + specMin s) < 1 :=
    (div_lt_one hM).mpr hgap
  have hratio_nonneg : 0 ≤ specGap s * nzSpecGap lam / ((σ ^ 2 + ∑ i, s i) + specMin s) :=
    div_nonneg hprod_nonneg hM.le
  have hsq_lt : (specGap s * nzSpecGap lam / ((σ ^ 2 + ∑ i, s i) + specMin s)) ^ 2 < 1 := by
    nlinarith
  rwa [div_pow, mul_pow] at hsq_lt

/-! ## Continuity and Existence of Fixed Point (IVT) -/

theorem h1_continuousOn {n : ℕ} (lam a : Fin n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) :
    ContinuousOn (h1 lam a) (Set.Ici 0) := fun x hx ↦
  (hasDerivAt_h1 lam a hlam ha (gbar := x) hx).continuousAt.continuousWithinAt

theorem h2_continuousOn {d : ℕ} [NeZero d] (s : Fin d → ℝ) (σ : ℝ) (hs : ∀ i, 0 < s i) :
    ContinuousOn (h2 s σ) (Set.Ici 1) := fun x hx ↦
  (hasDerivAt_h2 s σ hs (γ := x) (le_trans zero_le_one hx)).continuousAt.continuousWithinAt

/-- Existence of a fixed point `γStar ≥ 1` of `γ ↦ h1 lam a (h2 s σ γ) + 1` via the
Intermediate Value Theorem. -/
theorem exists_fixedPoint_h1_comp_h2 {d n : ℕ} [NeZero d]
    (lam a : Fin n → ℝ) (s : Fin d → ℝ) (σ : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) (hs : ∀ i, 0 < s i) :
    ∃ γStar : ℝ, 1 ≤ γStar ∧ h1 lam a (h2 s σ γStar) + 1 = γStar := by
  have ⟨i₀, _⟩ := ha
  have : NeZero n := ⟨(Fin.pos i₀).ne'⟩
  let U : ℝ := 1 + specMax lam + 1
  have hU_gt : 1 < U := by
    have := specMax_nonneg hlam
    dsimp only [U]
    linarith
  let F : ℝ → ℝ := fun γ ↦ h1 lam a (h2 s σ γ) + 1 - γ
  have hF_cont : ContinuousOn F (Set.Icc 1 U) := by
    have hh2 : ContinuousOn (h2 s σ) (Set.Icc 1 U) :=
      (h2_continuousOn s σ hs).mono Set.Icc_subset_Ici_self
    have hmaps : Set.MapsTo (h2 s σ) (Set.Icc 1 U) (Set.Ici 0) := fun γ hγ ↦
      (h2_pos s σ hs (le_trans zero_le_one hγ.1)).le
    have hcomp : ContinuousOn (fun γ ↦ h1 lam a (h2 s σ γ)) (Set.Icc 1 U) :=
      (h1_continuousOn lam a hlam ha).comp hh2 hmaps
    exact (hcomp.add continuousOn_const).sub continuousOn_id
  have hF1 : 0 ≤ F 1 := by
    have h1_nn := h1_nonneg lam a hlam (h2 s σ 1)
    dsimp only [F]
    linarith
  have hFU : F U < 0 := by
    have h1_bd := h1_le_specMax lam a hlam ha (h2_pos s σ hs (le_trans zero_le_one hU_gt.le)).le
    dsimp only [F, U]
    linarith
  obtain ⟨γStar, hγ_mem, hγ_eq⟩ :=
    intermediate_value_Icc' hU_gt.le hF_cont ⟨hFU.le, hF1⟩
  refine ⟨γStar, hγ_mem.1, ?_⟩
  dsimp only [F] at hγ_eq
  linarith

/-- Existence of a fixed point `γStar ≥ 1` together with `0 < h2 s σ γStar < 1`. -/
theorem exists_fixedPoint_h1_comp_h2_bounds {d n : ℕ} [NeZero d]
    (lam a : Fin n → ℝ) (s : Fin d → ℝ) (σ : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) (hs : ∀ i, 0 < s i) :
    ∃ γStar : ℝ, 1 ≤ γStar ∧ h1 lam a (h2 s σ γStar) + 1 = γStar ∧
      0 < h2 s σ γStar ∧ h2 s σ γStar < 1 := by
  obtain ⟨γStar, hγ1, hfix⟩ := exists_fixedPoint_h1_comp_h2 lam a s σ hlam ha hs
  have hγ0 : 0 ≤ γStar := le_trans zero_le_one hγ1
  exact ⟨γStar, hγ1, hfix, h2_pos s σ hs hγ0, h2_lt_one s σ hs hγ0⟩

/-! ## Contraction and Uniqueness on `[1, ∞)` -/

theorem one_le_h1_comp_h2_add_one {d n : ℕ}
    (lam a : Fin n → ℝ) (s : Fin d → ℝ) (σ γ : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) :
    1 ≤ h1 lam a (h2 s σ γ) + 1 :=
  le_add_of_nonneg_left (h1_nonneg lam a hlam (h2 s σ γ))

/-- Contraction mapping property of `γ ↦ h1 lam a (h2 s σ γ) + 1` on `[1, ∞)` under the
spectral-gap inequality and support condition. -/
theorem contractingWith_h1_comp_h2 {d n : ℕ} [NeZero d]
    (lam a : Fin n → ℝ) (s : Fin d → ℝ) (σ : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) (hsupp : ∀ i, lam i = 0 → a i = 0)
    (hs : ∀ i, 0 < s i)
    (hgap : specGap s * nzSpecGap lam < (σ ^ 2 + ∑ i, s i) + specMin s) :
    ContractingWith
      ⟨(specGap s * nzSpecGap lam / ((σ ^ 2 + ∑ i, s i) + specMin s)) ^ 2, sq_nonneg _⟩
      (fun γ : Set.Ici (1 : ℝ) ↦
        ⟨h1 lam a (h2 s σ γ.1) + 1, one_le_h1_comp_h2_add_one lam a s σ γ.1 hlam⟩) := by
  let K : ℝ≥0 :=
    ⟨(specGap s * nzSpecGap lam / ((σ ^ 2 + ∑ i, s i) + specMin s)) ^ 2, sq_nonneg _⟩
  have hK_lt : K < 1 := by
    rw [← NNReal.coe_lt_coe]
    change (specGap s * nzSpecGap lam / ((σ ^ 2 + ∑ i, s i) + specMin s)) ^ 2 < 1
    rw [div_pow, mul_pow]
    exact (abs_deriv_h1_comp_h2_le lam a s σ 1 hlam ha hsupp hs le_rfl hgap).2
  let T : ℝ → ℝ := fun γ ↦ h1 lam a (h2 s σ γ) + 1
  have hdiff : ∀ γ ∈ Set.Ici (1 : ℝ), DifferentiableAt ℝ T γ := fun γ hγ ↦
    ((hasDerivAt_h1_comp_h2 lam a s σ hlam ha hs
      (le_trans zero_le_one hγ)).add_const 1).differentiableAt
  have hbound : ∀ γ ∈ Set.Ici (1 : ℝ), ‖deriv T γ‖₊ ≤ K := fun γ hγ ↦ by
    rw [← NNReal.coe_le_coe]
    have hder : deriv T γ = deriv (fun t ↦ h1 lam a (h2 s σ t)) γ :=
      ((hasDerivAt_h1_comp_h2 lam a s σ hlam ha hs
        (le_trans zero_le_one hγ)).add_const 1).deriv.trans
        (hasDerivAt_h1_comp_h2 lam a s σ hlam ha hs (le_trans zero_le_one hγ)).deriv.symm
    change |deriv T γ| ≤ (specGap s * nzSpecGap lam / ((σ ^ 2 + ∑ i, s i) + specMin s)) ^ 2
    rw [hder, div_pow, mul_pow]
    exact abs_deriv_h1_comp_h2_le_of_one_le lam a s σ γ hlam ha hsupp hs hγ
  have hLipOn : LipschitzOnWith K T (Set.Ici (1 : ℝ)) :=
    (convex_Ici (1 : ℝ)).lipschitzOnWith_of_nnNorm_deriv_le hdiff hbound
  refine ⟨hK_lt, fun x y ↦ ?_⟩
  simpa [Subtype.edist_eq, T] using hLipOn x.2 y.2

/-- Existence and uniqueness of the fixed point `γStar ≥ 1` of `γ ↦ h1 lam a (h2 s σ γ) + 1`
by the Banach fixed-point theorem on `[1, ∞)`. -/
theorem existsUnique_fixedPoint_h1_comp_h2 {d n : ℕ} [NeZero d]
    (lam a : Fin n → ℝ) (s : Fin d → ℝ) (σ : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (ha : ∃ i, a i ≠ 0) (hsupp : ∀ i, lam i = 0 → a i = 0)
    (hs : ∀ i, 0 < s i)
    (hgap : specGap s * nzSpecGap lam < (σ ^ 2 + ∑ i, s i) + specMin s) :
    ∃! γStar : ℝ, 1 ≤ γStar ∧ h1 lam a (h2 s σ γStar) + 1 = γStar := by
  have hContr := contractingWith_h1_comp_h2 lam a s σ hlam ha hsupp hs hgap
  have : CompleteSpace (Set.Ici (1 : ℝ)) := isClosed_Ici.completeSpace_coe
  have : Nonempty (Set.Ici (1 : ℝ)) := ⟨⟨1, le_rfl⟩⟩
  let f : Set.Ici (1 : ℝ) → Set.Ici (1 : ℝ) := fun γ ↦
    ⟨h1 lam a (h2 s σ γ.1) + 1, one_le_h1_comp_h2_add_one lam a s σ γ.1 hlam⟩
  let γStar := hContr.fixedPoint f
  have hfix : f γStar = γStar := hContr.fixedPoint_isFixedPt
  refine ⟨γStar.1, ⟨γStar.2, congrArg Subtype.val hfix⟩, ?_⟩
  rintro γ ⟨hγ1, hγ_eq⟩
  have hfix' : Function.IsFixedPt f ⟨γ, hγ1⟩ := Subtype.ext hγ_eq
  exact congrArg Subtype.val (hContr.fixedPoint_unique hfix')

/-! ## Counterexample Without the Support Hypothesis -/

private lemma finset_sum_sum_pos {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) (hnonneg : ∀ i j, 0 ≤ f i j) {i₀ : α} {j₀ : β} (hpos : 0 < f i₀ j₀) :
    0 < ∑ i, ∑ j, f i j :=
  lt_of_lt_of_le hpos <|
    (Finset.single_le_sum (f := f i₀) (fun j _ ↦ hnonneg i₀ j) (Finset.mem_univ j₀)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, f i j)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg i j) (Finset.mem_univ i₀))

/-- Concrete 2-dimensional witness where all spectral-gap hypotheses hold except
`∀ i, lam i = 0 → a i = 0`, yet the derivative magnitude at `γ = 1` is strictly positive while
the effective spectral-gap bound evaluates to `0`. -/
theorem lem_fixedpoint_counterexample :
    let lam : Fin 2 → ℝ := ![0, 10]
    let a : Fin 2 → ℝ := ![1, 1]
    let s : Fin 2 → ℝ := ![1, 2]
    (∀ i, 0 ≤ lam i) ∧ (∃ i, a i ≠ 0) ∧ (∀ i, 0 < s i) ∧
      specGap s * nzSpecGap lam < ((0 : ℝ) ^ 2 + ∑ i, s i) + specMin s ∧
      (specGap s ^ 2 * nzSpecGap lam ^ 2) / (((0 : ℝ) ^ 2 + ∑ i, s i) + specMin s) ^ 2 = 0 ∧
      0 < |deriv (fun t ↦ h1 lam a (h2 s 0 t)) 1| := by
  intro lam a s
  have hlam : ∀ i, 0 ≤ lam i := by rw [Fin.forall_fin_two]; norm_num [lam]
  have ha : ∃ i, a i ≠ 0 := ⟨0, by norm_num [a]⟩
  have hs : ∀ i, 0 < s i := by rw [Fin.forall_fin_two]; norm_num [s]
  have hsupp_lam : nzSupp lam = {1} := by
    ext i
    fin_cases i <;> simp [lam, nzSupp]
  have hnz_gap : nzSpecGap lam = 0 := by
    rw [nzSpecGap_of_nonempty lam ⟨1, by simp [hsupp_lam]⟩]
    simp [hsupp_lam]
  have hsmin_pos : 0 < specMin s := specMin_pos hs
  have hM_pos : 0 < (0 : ℝ) ^ 2 + ∑ i, s i := h2_M_pos s 0 hs
  have hgap_cond : specGap s * nzSpecGap lam < ((0 : ℝ) ^ 2 + ∑ i, s i) + specMin s := by
    rw [hnz_gap, mul_zero]; linarith
  have hrhs_zero : (specGap s ^ 2 * nzSpecGap lam ^ 2) /
      (((0 : ℝ) ^ 2 + ∑ i, s i) + specMin s) ^ 2 = 0 := by
    rw [hnz_gap]; ring
  have hderiv_h2_neg : deriv (h2 s 0) 1 < 0 := by
    rw [deriv_h2_eq s 0 hs zero_le_one]
    dsimp only
    set M := (0 : ℝ) ^ 2 + ∑ i, s i
    set B := ∑ i, s i ^ 3 / (M + s i * 1) ^ 2
    set C := ∑ i, s i ^ 2 / (M + s i * 1) ^ 2
    have hBMC_pos : 0 < B + M * C :=
      add_pos (h2_denom_pos s 0 hs zero_le_one) (mul_pos hM_pos (h2_num_pos s 0 hs zero_le_one))
    have hterm_pos : 0 < s 0 ^ 2 * s 1 ^ 2 * (s 0 - s 1) ^ 2 /
        ((M + s 0 * 1) ^ 3 * (M + s 1 * 1) ^ 3) := by
      have hu0 : 0 < M + s 0 * 1 := by linarith [hs 0]
      have hu1 : 0 < M + s 1 * 1 := by linarith [hs 1]
      have hs0 : 0 < s 0 := hs 0
      have hs1 : 0 < s 1 := hs 1
      have hs01 : (s 0 - s 1) ^ 2 = 1 := by norm_num [s]
      rw [hs01]
      positivity
    have hsum_pos : 0 < ∑ i, ∑ j, s i ^ 2 * s j ^ 2 * (s i - s j) ^ 2 /
        ((M + s i * 1) ^ 3 * (M + s j * 1) ^ 3) :=
      finset_sum_sum_pos _ (fun i j ↦ by
        have hui : 0 < M + s i * 1 := by linarith [hs i]
        have huj : 0 < M + s j * 1 := by linarith [hs j]
        positivity) hterm_pos
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hM_pos) hsum_pos))
      (sq_pos_of_pos hBMC_pos)
  have hg_pos : 0 < h2 s 0 1 := h2_pos s 0 hs zero_le_one
  have hderiv_h1_neg : deriv (h1 lam a) (h2 s 0 1) < 0 := by
    rw [deriv_h1_eq lam a hlam ha hg_pos.le]
    set g := h2 s 0 1
    have hden_pos : 0 < ∑ i, a i ^ 2 / (1 + lam i * g) ^ 2 :=
      h1_denom_pos lam a hlam ha hg_pos.le
    have hterm_pos : 0 < a 0 ^ 2 * a 1 ^ 2 * (lam 0 - lam 1) ^ 2 /
        ((1 + lam 0 * g) ^ 3 * (1 + lam 1 * g) ^ 3) := by
      have hv0 : 0 < 1 + lam 0 * g := by linarith [mul_nonneg (hlam 0) hg_pos.le]
      have hv1 : 0 < 1 + lam 1 * g := by linarith [mul_nonneg (hlam 1) hg_pos.le]
      have ha0 : a 0 ^ 2 = 1 := by norm_num [a]
      have ha1 : a 1 ^ 2 = 1 := by norm_num [a]
      have hlam01 : (lam 0 - lam 1) ^ 2 = 100 := by norm_num [lam]
      rw [ha0, ha1, hlam01]
      positivity
    have hsum_pos : 0 < ∑ i, ∑ j, a i ^ 2 * a j ^ 2 * (lam i - lam j) ^ 2 /
        ((1 + lam i * g) ^ 3 * (1 + lam j * g) ^ 3) :=
      finset_sum_sum_pos _ (fun i j ↦ by
        have hvi : 0 < 1 + lam i * g := by linarith [mul_nonneg (hlam i) hg_pos.le]
        have hvj : 0 < 1 + lam j * g := by linarith [mul_nonneg (hlam j) hg_pos.le]
        positivity) hterm_pos
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hsum_pos) (sq_pos_of_pos hden_pos)
  have hderiv_pos : 0 < deriv (fun t ↦ h1 lam a (h2 s 0 t)) 1 := by
    rw [deriv_h1_comp_h2_eq lam a s 0 hlam ha hs zero_le_one]
    exact mul_pos_of_neg_of_neg hderiv_h1_neg hderiv_h2_neg
  exact ⟨hlam, ha, hs, hgap_cond, hrhs_zero, abs_pos.mpr hderiv_pos.ne'⟩

/-- Refutation of the unguarded derivative bound without the support condition
`∀ i, lam i = 0 → a i = 0`. -/
theorem lem_fixedpoint_false_without_range_hyp :
    ¬ ∀ (d n : ℕ) [NeZero d] [NeZero n] (lam a : Fin n → ℝ) (s : Fin d → ℝ) (σ γ : ℝ),
      (∀ i, 0 ≤ lam i) → (∃ i, a i ≠ 0) → (∀ i, 0 < s i) → 0 ≤ σ → 1 ≤ γ →
      specGap s * nzSpecGap lam < (σ ^ 2 + ∑ i, s i) + specMin s →
      |deriv (fun t ↦ h1 lam a (h2 s σ t)) γ| ≤
        (specGap s ^ 2 * nzSpecGap lam ^ 2) / ((σ ^ 2 + ∑ i, s i) + specMin s) ^ 2 := by
  intro h
  obtain ⟨hlam, ha, hs, hgap, hrhs, hpos⟩ := lem_fixedpoint_counterexample
  have hbd := h 2 2 ![0, 10] ![1, 1] ![1, 2] 0 1 hlam ha hs le_rfl le_rfl hgap
  rw [hrhs] at hbd
  linarith

end Papers.arxiv_2504_04308
