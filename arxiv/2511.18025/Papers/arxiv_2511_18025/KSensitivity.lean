module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Luo, Meng Zhang, Jin Xu, Junting
   Chen, Jianwei Huang, "Correlated-Sequence Differential Privacy", arXiv:2511.18025 (v1),
   https://arxiv.org/abs/2511.18025, DOI: https://doi.org/10.1109/ICCCN65249.2025.11133721.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18025.Preliminaries

/-!
# $k$-Sensitivity and Concrete Boolean Queries (Section V.A, Definition 8)

This module formalizes Definition 8 (`def:dk`) and Section V.A query examples from Luo, Zhang,
Xu, Chen, and Huang, *Correlated-Sequence Differential Privacy* (`arXiv:2511.18025v1`), under
standard Lean axioms:

- `exactSliceSensitivity` ($s_k(f)$) and `boundedSliceSensitivity` ($s_{\le k}(f)$), with
  `exactSliceSensitivity_one_eq_l1Sensitivity`, monotonicity, and sub-additivity
  `boundedSliceSensitivity_le_mul_exactSliceSensitivity_one`.
- `kSensitivity` ($d(k)$) and monotone repair `monotoneKSensitivity` ($d_\le(k)$), with
  `kSensitivity_le_monotoneKSensitivity` and `monotoneKSensitivity_le`.
- Exact query evaluations: `sumQuery`, `meanQuery`, `maxQuery`, `minQuery`, and the non-monotone
  witness `xorQuery` (`xorQuery_nonmonotone_sensitivity`).
-/

public section

namespace Papers.arxiv_2511_18025

open InformationTheory
open scoped BigOperators

section KSensitivity

/-- Exact slice $k$-sensitivity $s_k(f) = \sup_{d_H(x, x') = k} \|f(x) - f(x')\|_1$. -/
noncomputable def exactSliceSensitivity {𝒳 : Type*} {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) : ℝ :=
  let _ := Classical.decEq 𝒳
  sSup {r : ℝ | ∃ x x' : Fin s → 𝒳, hammingDist x x' = k ∧ r = l1DistVec (f x) (f x')}

/-- Unfolding formula for `exactSliceSensitivity`. -/
lemma exactSliceSensitivity_def {𝒳 : Type*} {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    exactSliceSensitivity k f =
      let _ := Classical.decEq 𝒳
      sSup {r : ℝ | ∃ x x' : Fin s → 𝒳, hammingDist x x' = k ∧ r = l1DistVec (f x) (f x')} :=
  by rfl

/-- Evaluation formula for `exactSliceSensitivity` with an explicit `[DecidableEq 𝒳]`. -/
@[simp, grind =]
lemma exactSliceSensitivity_apply {𝒳 : Type*} [DecidableEq 𝒳] {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    exactSliceSensitivity k f =
      sSup {r : ℝ | ∃ x x' : Fin s → 𝒳, hammingDist x x' = k ∧ r = l1DistVec (f x) (f x')} := by
  rw [exactSliceSensitivity_def]
  dsimp only
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun x ↦ exists_congr fun x' ↦ and_congr_left fun _ ↦ ?_
  rw [Subsingleton.elim (fun _ : Fin s ↦ Classical.decEq 𝒳) (fun _ ↦ inferInstance)]

/-- Nonnegativity of `exactSliceSensitivity`. -/
lemma exactSliceSensitivity_nonneg {𝒳 : Type*} {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) : 0 ≤ exactSliceSensitivity k f := by
  rw [exactSliceSensitivity_def]
  dsimp only
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, x', _, rfl⟩
  exact l1DistVec_nonneg (f x) (f x')

/-- Equality between `exactSliceSensitivity 1 f` and `l1Sensitivity HammingDistOne f`. -/
theorem exactSliceSensitivity_one_eq_l1Sensitivity {𝒳 : Type*} {s d : ℕ}
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    exactSliceSensitivity 1 f = l1Sensitivity HammingDistOne f := by
  classical
  rw [exactSliceSensitivity_apply, l1Sensitivity_apply]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun x ↦ exists_congr fun x' ↦ ?_
  rw [hammingDistOne_iff_hammingDist_eq_one]

/-- Monotone slice $k$-sensitivity $s_{\le k}(f) = \sup_{d_H(x, x') \le k} \|f(x) - f(x')\|_1$. -/
noncomputable def boundedSliceSensitivity {𝒳 : Type*} {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) : ℝ :=
  let _ := Classical.decEq 𝒳
  sSup {r : ℝ | ∃ x x' : Fin s → 𝒳, hammingDist x x' ≤ k ∧ r = l1DistVec (f x) (f x')}

/-- Unfolding formula for `boundedSliceSensitivity`. -/
lemma boundedSliceSensitivity_def {𝒳 : Type*} {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    boundedSliceSensitivity k f =
      let _ := Classical.decEq 𝒳
      sSup {r : ℝ | ∃ x x' : Fin s → 𝒳, hammingDist x x' ≤ k ∧ r = l1DistVec (f x) (f x')} :=
  by rfl

/-- Evaluation formula for `boundedSliceSensitivity` with an explicit `[DecidableEq 𝒳]`. -/
@[simp, grind =]
lemma boundedSliceSensitivity_apply {𝒳 : Type*} [DecidableEq 𝒳] {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    boundedSliceSensitivity k f =
      sSup {r : ℝ | ∃ x x' : Fin s → 𝒳, hammingDist x x' ≤ k ∧ r = l1DistVec (f x) (f x')} := by
  rw [boundedSliceSensitivity_def]
  dsimp only
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun x ↦ exists_congr fun x' ↦ and_congr_left fun _ ↦ ?_
  rw [Subsingleton.elim (fun _ : Fin s ↦ Classical.decEq 𝒳) (fun _ ↦ inferInstance)]

/-- Nonnegativity of `boundedSliceSensitivity`. -/
lemma boundedSliceSensitivity_nonneg {𝒳 : Type*} {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) : 0 ≤ boundedSliceSensitivity k f := by
  rw [boundedSliceSensitivity_def]
  dsimp only
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, x', _, rfl⟩
  exact l1DistVec_nonneg (f x) (f x')

private lemma bddAbove_boundedSliceSensitivity {𝒳 : Type*} [Finite 𝒳] [DecidableEq 𝒳]
    {s d : ℕ} (k : ℕ) (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    BddAbove {r : ℝ | ∃ x x' : Fin s → 𝒳, hammingDist x x' ≤ k ∧ r = l1DistVec (f x) (f x')} := by
  let _ := Fintype.ofFinite 𝒳
  refine (Set.finite_range fun p : (Fin s → 𝒳) × (Fin s → 𝒳) ↦
    l1DistVec (f p.1) (f p.2)).bddAbove.mono ?_
  rintro r ⟨x, x', _, rfl⟩
  exact ⟨(x, x'), rfl⟩

private lemma bddAbove_exactSliceSensitivity {𝒳 : Type*} [Finite 𝒳] [DecidableEq 𝒳]
    {s d : ℕ} (k : ℕ) (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    BddAbove {r : ℝ | ∃ x x' : Fin s → 𝒳, hammingDist x x' = k ∧ r = l1DistVec (f x) (f x')} := by
  let _ := Fintype.ofFinite 𝒳
  refine (Set.finite_range fun p : (Fin s → 𝒳) × (Fin s → 𝒳) ↦
    l1DistVec (f p.1) (f p.2)).bddAbove.mono ?_
  rintro r ⟨x, x', _, rfl⟩
  exact ⟨(x, x'), rfl⟩

/-- Monotonicity of `boundedSliceSensitivity` in the Hamming radius `k`. -/
lemma boundedSliceSensitivity_mono {𝒳 : Type*} [Finite 𝒳] {s d : ℕ} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    boundedSliceSensitivity k₁ f ≤ boundedSliceSensitivity k₂ f := by
  classical
  rw [boundedSliceSensitivity_apply, boundedSliceSensitivity_apply]
  refine Real.sSup_le ?_ (by
    rw [← boundedSliceSensitivity_apply]
    exact boundedSliceSensitivity_nonneg k₂ f)
  rintro r ⟨x, x', hx, rfl⟩
  exact le_csSup (bddAbove_boundedSliceSensitivity k₂ f) ⟨x, x', hx.trans hk, rfl⟩

/-- On a finite alphabet, `exactSliceSensitivity k f ≤ boundedSliceSensitivity k f`. -/
lemma exactSliceSensitivity_le_boundedSliceSensitivity {𝒳 : Type*} [Finite 𝒳] {s d : ℕ}
    (k : ℕ) (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    exactSliceSensitivity k f ≤ boundedSliceSensitivity k f := by
  classical
  rw [exactSliceSensitivity_apply, boundedSliceSensitivity_apply]
  refine Real.sSup_le ?_ (by
    rw [← boundedSliceSensitivity_apply]
    exact boundedSliceSensitivity_nonneg k f)
  rintro r ⟨x, x', hx, rfl⟩
  exact le_csSup (bddAbove_boundedSliceSensitivity k f) ⟨x, x', hx.le, rfl⟩

/-- On a finite alphabet, `boundedSliceSensitivity 1 f = exactSliceSensitivity 1 f`. -/
lemma boundedSliceSensitivity_one_eq_exactSliceSensitivity_one {𝒳 : Type*} [Finite 𝒳]
    {s d : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    boundedSliceSensitivity 1 f = exactSliceSensitivity 1 f := by
  classical
  refine le_antisymm ?_ (exactSliceSensitivity_le_boundedSliceSensitivity 1 f)
  rw [boundedSliceSensitivity_apply]
  refine Real.sSup_le ?_ (exactSliceSensitivity_nonneg 1 f)
  rintro r ⟨x, x', hx, rfl⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with h0 | h1
  · rw [hammingDist_eq_zero.mp h0, l1DistVec_self]
    exact exactSliceSensitivity_nonneg 1 f
  · rw [exactSliceSensitivity_apply]
    exact le_csSup (bddAbove_exactSliceSensitivity 1 f) ⟨x, x', h1, rfl⟩

/-- Relative $k$-sensitivity $d(k) = s_k(f) / s_1(f)$. -/
noncomputable def kSensitivity {𝒳 : Type*} {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) : ℝ :=
  exactSliceSensitivity k f / exactSliceSensitivity 1 f

/-- Unfolding formula for `kSensitivity`. -/
lemma kSensitivity_def {𝒳 : Type*} {s d : ℕ} (k : ℕ) (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    kSensitivity k f = exactSliceSensitivity k f / exactSliceSensitivity 1 f := by rfl

/-- Evaluation formula for `kSensitivity`. -/
@[simp, grind =]
lemma kSensitivity_apply {𝒳 : Type*} {s d : ℕ} (k : ℕ) (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    kSensitivity k f = exactSliceSensitivity k f / exactSliceSensitivity 1 f := by rfl

/-- Monotone relative $k$-sensitivity $d_{\le}(k) = s_{\le k}(f) / s_1(f)$. -/
noncomputable def monotoneKSensitivity {𝒳 : Type*} {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) : ℝ :=
  boundedSliceSensitivity k f / exactSliceSensitivity 1 f

/-- Unfolding formula for `monotoneKSensitivity`. -/
lemma monotoneKSensitivity_def {𝒳 : Type*} {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    monotoneKSensitivity k f = boundedSliceSensitivity k f / exactSliceSensitivity 1 f := by rfl

/-- Evaluation formula for `monotoneKSensitivity`. -/
@[simp, grind =]
lemma monotoneKSensitivity_apply {𝒳 : Type*} {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    monotoneKSensitivity k f = boundedSliceSensitivity k f / exactSliceSensitivity 1 f := by rfl

/-- Nonnegativity of `kSensitivity`. -/
lemma kSensitivity_nonneg {𝒳 : Type*} {s d : ℕ} (k : ℕ) (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    0 ≤ kSensitivity k f :=
  div_nonneg (exactSliceSensitivity_nonneg k f) (exactSliceSensitivity_nonneg 1 f)

/-- Nonnegativity of `monotoneKSensitivity`. -/
lemma monotoneKSensitivity_nonneg {𝒳 : Type*} {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) : 0 ≤ monotoneKSensitivity k f :=
  div_nonneg (boundedSliceSensitivity_nonneg k f) (exactSliceSensitivity_nonneg 1 f)

/-- On a finite alphabet, `kSensitivity k f ≤ monotoneKSensitivity k f`. -/
lemma kSensitivity_le_monotoneKSensitivity {𝒳 : Type*} [Finite 𝒳] {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    kSensitivity k f ≤ monotoneKSensitivity k f :=
  div_le_div_of_nonneg_right (exactSliceSensitivity_le_boundedSliceSensitivity k f)
    (exactSliceSensitivity_nonneg 1 f)

/-- Monotonicity of `monotoneKSensitivity` in `k`. -/
lemma monotoneKSensitivity_mono {𝒳 : Type*} [Finite 𝒳] {s d : ℕ} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    monotoneKSensitivity k₁ f ≤ monotoneKSensitivity k₂ f :=
  div_le_div_of_nonneg_right (boundedSliceSensitivity_mono hk f) (exactSliceSensitivity_nonneg 1 f)

/-- Any pair of inputs with Hamming distance `= k` has $\ell_1$-output difference bounded by
`exactSliceSensitivity k f`. -/
theorem l1DistVec_le_exactSliceSensitivity {𝒳 : Type*} [Finite 𝒳] [DecidableEq 𝒳] {s d : ℕ}
    {k : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ)) {x x' : Fin s → 𝒳} (hx : hammingDist x x' = k) :
    l1DistVec (f x) (f x') ≤ exactSliceSensitivity k f := by
  rw [exactSliceSensitivity_apply]
  exact le_csSup (bddAbove_exactSliceSensitivity k f) ⟨x, x', hx, rfl⟩

/-- Any pair of inputs with Hamming distance `≤ k` has $\ell_1$-output difference bounded by
`boundedSliceSensitivity k f`. -/
theorem l1DistVec_le_boundedSliceSensitivity {𝒳 : Type*} [Finite 𝒳] [DecidableEq 𝒳] {s d : ℕ}
    {k : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ)) {x x' : Fin s → 𝒳} (hx : hammingDist x x' ≤ k) :
    l1DistVec (f x) (f x') ≤ boundedSliceSensitivity k f := by
  rw [boundedSliceSensitivity_apply]
  exact le_csSup (bddAbove_boundedSliceSensitivity k f) ⟨x, x', hx, rfl⟩

/-- If `0 < exactSliceSensitivity 1 f ≤ Δ`, then any inputs at Hamming distance `≤ k` satisfy
$\|f(x) - f(x')\|_1 \le d_{\le}(k) \Delta$. -/
theorem l1DistVec_le_monotoneKSensitivity_mul {𝒳 : Type*} [Finite 𝒳] [DecidableEq 𝒳]
    {s d : ℕ} {k : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ)) {Δ : ℝ}
    (hs1 : 0 < exactSliceSensitivity 1 f) (hΔ : exactSliceSensitivity 1 f ≤ Δ)
    {x x' : Fin s → 𝒳} (hx : hammingDist x x' ≤ k) :
    l1DistVec (f x) (f x') ≤ monotoneKSensitivity k f * Δ := by
  calc
    l1DistVec (f x) (f x') ≤ boundedSliceSensitivity k f :=
      l1DistVec_le_boundedSliceSensitivity f hx
    _ = monotoneKSensitivity k f * exactSliceSensitivity 1 f := by
      rw [monotoneKSensitivity_apply, div_mul_cancel₀ _ hs1.ne']
    _ ≤ monotoneKSensitivity k f * Δ :=
      mul_le_mul_of_nonneg_left hΔ (monotoneKSensitivity_nonneg k f)

private lemma l1DistVec_splice_le {𝒳 : Type*} [Finite 𝒳] {s d : ℕ}
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) (K : Finset (Fin s)) (x x' : Fin s → 𝒳) :
    l1DistVec (f fun j ↦ if j ∈ K then x' j else x j) (f x) ≤
      (K.card : ℝ) * exactSliceSensitivity 1 f := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | insert i K hi ih =>
    let y : Fin s → 𝒳 := fun j ↦ if j ∈ K then x' j else x j
    let z : Fin s → 𝒳 := fun j ↦ if j ∈ insert i K then x' j else x j
    have hyz : l1DistVec (f z) (f y) ≤ exactSliceSensitivity 1 f := by
      by_cases hyi : y i = x' i
      · have hz_eq : z = y := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [z, hyi]
          · simp [z, y, hj]
        rw [hz_eq, l1DistVec_self]
        exact exactSliceSensitivity_nonneg 1 f
      · have hHam : hammingDist z y = 1 := by
          rw [← hammingDistOne_iff_hammingDist_eq_one, hammingDistOne_iff]
          refine ⟨i, by simp [z, Ne.symm hyi], fun j hj ↦ ?_⟩
          simp [z, y, hj]
        exact l1DistVec_le_exactSliceSensitivity f hHam
    have htri := l1DistVec_triangle (f z) (f y) (f x)
    have hcard : ((insert i K).card : ℝ) = (K.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have hyx : l1DistVec (f y) (f x) ≤ (K.card : ℝ) * exactSliceSensitivity 1 f := by
      simpa [y] using ih
    have hle : l1DistVec (f z) (f x) ≤ ((insert i K).card : ℝ) * exactSliceSensitivity 1 f := by
      refine htri.trans ((add_le_add hyz hyx).trans_eq ?_)
      rw [hcard, add_mul, one_mul, add_comm]
    simpa [z] using hle

/-- Triangle-inequality bound $s_{\le k}(f) \le k\, s_1(f)$, implying $d_\le(k) \le k$. -/
theorem boundedSliceSensitivity_le_mul_exactSliceSensitivity_one {𝒳 : Type*} [Finite 𝒳]
    {s d : ℕ} (k : ℕ) (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    boundedSliceSensitivity k f ≤ (k : ℝ) * exactSliceSensitivity 1 f := by
  classical
  rw [boundedSliceSensitivity_apply]
  refine Real.sSup_le ?_ (mul_nonneg (Nat.cast_nonneg k) (exactSliceSensitivity_nonneg 1 f))
  rintro r ⟨x, x', hx, rfl⟩
  let K : Finset (Fin s) := Finset.univ.filter fun j ↦ x' j ≠ x j
  have hK : K.card ≤ k := by simpa [K, hammingDist, ne_comm] using hx
  have hsp : (fun j ↦ if j ∈ K then x j else x' j) = x := by
    ext j
    by_cases hj : x' j = x j
    · simp [K, hj]
    · simp [K, hj]
  have hle := l1DistVec_splice_le f K x' x
  rw [hsp] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hK)
    (exactSliceSensitivity_nonneg 1 f))

/-- Linear upper bound `monotoneKSensitivity k f ≤ k` on any finite alphabet. -/
theorem monotoneKSensitivity_le {𝒳 : Type*} [Finite 𝒳] {s d : ℕ} (k : ℕ)
    (f : (Fin s → 𝒳) → (Fin d → ℝ)) :
    monotoneKSensitivity k f ≤ (k : ℝ) := by
  rw [monotoneKSensitivity_apply]
  by_cases hs1 : exactSliceSensitivity 1 f = 0
  · simp [hs1]
  · have hs1_pos : 0 < exactSliceSensitivity 1 f :=
      lt_of_le_of_ne (exactSliceSensitivity_nonneg 1 f) (Ne.symm hs1)
    exact (div_le_iff₀ hs1_pos).mpr (boundedSliceSensitivity_le_mul_exactSliceSensitivity_one k f)

/-! #### Concrete Boolean queries (`sumQuery`, `meanQuery`, `maxQuery`, `minQuery`, `xorQuery`) -/

/-- Sum query on `Fin s → Bool`: $f_{\mathrm{sum}}(x)_0 = \sum_{i=0}^{s-1} \mathbf{1}[x_i]$. -/
def sumQuery (s : ℕ) (x : Fin s → Bool) (_ : Fin 1) : ℝ :=
  ∑ i : Fin s, if x i then (1 : ℝ) else 0

/-- Unfolding formula for `sumQuery`. -/
lemma sumQuery_def (s : ℕ) (x : Fin s → Bool) :
    sumQuery s x = fun _ ↦ ∑ i : Fin s, if x i then (1 : ℝ) else 0 := by rfl

/-- Evaluation formula for `sumQuery`. -/
@[simp, grind =]
lemma sumQuery_apply (s : ℕ) (x : Fin s → Bool) (j : Fin 1) :
    sumQuery s x j = ∑ i : Fin s, if x i then (1 : ℝ) else 0 := by rfl

/-- Mean query on `Fin s → Bool`: $f_{\mathrm{mean}}(x)_0 = \frac{1}{s}\sum_{i=0}^{s-1}
\mathbf{1}[x_i]$. -/
noncomputable def meanQuery (s : ℕ) (x : Fin s → Bool) (_ : Fin 1) : ℝ :=
  (∑ i : Fin s, if x i then (1 : ℝ) else 0) / (s : ℝ)

/-- Unfolding formula for `meanQuery`. -/
lemma meanQuery_def (s : ℕ) (x : Fin s → Bool) :
    meanQuery s x = fun _ ↦ (∑ i : Fin s, if x i then (1 : ℝ) else 0) / (s : ℝ) := by rfl

/-- Evaluation formula for `meanQuery`. -/
@[simp, grind =]
lemma meanQuery_apply (s : ℕ) (x : Fin s → Bool) (j : Fin 1) :
    meanQuery s x j = (∑ i : Fin s, if x i then (1 : ℝ) else 0) / (s : ℝ) := by rfl

/-- Maximum query on `Fin s → Bool`: $1$ if some coordinate is `true`, $0$ otherwise. -/
def maxQuery (s : ℕ) (x : Fin s → Bool) (_ : Fin 1) : ℝ :=
  if ∃ i : Fin s, x i = true then 1 else 0

/-- Unfolding formula for `maxQuery`. -/
lemma maxQuery_def (s : ℕ) (x : Fin s → Bool) :
    maxQuery s x = fun _ ↦ if ∃ i : Fin s, x i = true then 1 else 0 := by rfl

/-- Evaluation formula for `maxQuery`. -/
@[simp, grind =]
lemma maxQuery_apply (s : ℕ) (x : Fin s → Bool) (j : Fin 1) :
    maxQuery s x j = if ∃ i : Fin s, x i = true then 1 else 0 := by rfl

/-- Minimum query on `Fin s → Bool`: $1$ if all coordinates are `true`, $0$ otherwise. -/
def minQuery (s : ℕ) (x : Fin s → Bool) (_ : Fin 1) : ℝ :=
  if ∀ i : Fin s, x i = true then 1 else 0

/-- Unfolding formula for `minQuery`. -/
lemma minQuery_def (s : ℕ) (x : Fin s → Bool) :
    minQuery s x = fun _ ↦ if ∀ i : Fin s, x i = true then 1 else 0 := by rfl

/-- Evaluation formula for `minQuery`. -/
@[simp, grind =]
lemma minQuery_apply (s : ℕ) (x : Fin s → Bool) (j : Fin 1) :
    minQuery s x j = if ∀ i : Fin s, x i = true then 1 else 0 := by rfl

/-- Two-bit XOR query on `Fin 2 → Bool`: $\mathbf{1}[x_0 \oplus x_1]$. -/
def xorQuery (x : Fin 2 → Bool) (_ : Fin 1) : ℝ :=
  if xor (x 0) (x 1) then 1 else 0

/-- Unfolding formula for `xorQuery`. -/
lemma xorQuery_def (x : Fin 2 → Bool) :
    xorQuery x = fun _ ↦ if xor (x 0) (x 1) then 1 else 0 := by rfl

/-- Evaluation formula for `xorQuery`. -/
@[simp, grind =]
lemma xorQuery_apply (x : Fin 2 → Bool) (j : Fin 1) :
    xorQuery x j = if xor (x 0) (x 1) then 1 else 0 := by rfl

private lemma filter_lt_card {s k : ℕ} (hks : k ≤ s) :
    (Finset.univ.filter fun i : Fin s ↦ i.1 < k).card = k := by
  have heq : (Finset.univ.filter fun i : Fin s ↦ i.1 < k) =
      Finset.univ.image (Fin.castLE hks) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hks), Finset.card_fin]

private lemma hammingDist_false_decide_lt {s k : ℕ} (hks : k ≤ s) :
    hammingDist (fun _ : Fin s ↦ false) (fun i : Fin s ↦ decide (i.1 < k)) = k := by
  have hfilt : (Finset.univ.filter fun i : Fin s ↦ false ≠ decide (i.1 < k)) =
      Finset.univ.filter fun i : Fin s ↦ i.1 < k := by
    ext i; simp
  rw [hammingDist, hfilt, filter_lt_card hks]

private lemma l1DistVec_sumQuery_le {s : ℕ} (x x' : Fin s → Bool) :
    l1DistVec (sumQuery s x) (sumQuery s x') ≤ (hammingDist x x' : ℝ) := by
  rw [l1DistVec_apply, Fin.sum_univ_one, sumQuery_apply, sumQuery_apply, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  have hterm : ∀ i : Fin s,
      |(if x i then (1 : ℝ) else 0) - (if x' i then (1 : ℝ) else 0)| =
        if x i ≠ x' i then 1 else 0 := fun i ↦ by
    cases x i <;> cases x' i <;> norm_num
  simp_rw [hterm, Finset.sum_boole, hammingDist]

/-- Exact slice $k$-sensitivity of `sumQuery s` equals $k$ for $k \le s$. -/
theorem sumQuery_exactSliceSensitivity {s k : ℕ} (hks : k ≤ s) :
    exactSliceSensitivity k (sumQuery s) = k := by
  rw [exactSliceSensitivity_apply]
  refine le_antisymm (Real.sSup_le ?_ (Nat.cast_nonneg k)) ?_
  · rintro r ⟨x, x', hx, rfl⟩
    exact (l1DistVec_sumQuery_le x x').trans_eq (by rw [hx])
  · refine le_csSup (bddAbove_exactSliceSensitivity k (sumQuery s))
      ⟨fun _ ↦ false, fun i ↦ decide (i.1 < k), hammingDist_false_decide_lt hks, ?_⟩
    rw [l1DistVec_apply, Fin.sum_univ_one, sumQuery_apply, sumQuery_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_sub, abs_neg]
    have hsum : (∑ i : Fin s, if decide (i.1 < k) = true then (1 : ℝ) else 0) = k := by
      simp only [decide_eq_true_eq, Finset.sum_boole, filter_lt_card hks]
    rw [hsum, abs_of_nonneg (Nat.cast_nonneg k)]

/-- Relative $k$-sensitivity of `sumQuery s` equals $k$ for $1 \le k \le s$. -/
theorem sumQuery_kSensitivity {s k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) :
    kSensitivity k (sumQuery s) = k := by
  rw [kSensitivity_apply, sumQuery_exactSliceSensitivity hks,
    sumQuery_exactSliceSensitivity (hk1.trans hks), Nat.cast_one, div_one]

/-- Exact slice $k$-sensitivity of `meanQuery s` equals $k / s$ for $0 < s$ and $k \le s$. -/
theorem meanQuery_exactSliceSensitivity {s k : ℕ} (hs : 0 < s) (hks : k ≤ s) :
    exactSliceSensitivity k (meanQuery s) = (k : ℝ) / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hl1 : ∀ x x' : Fin s → Bool,
      l1DistVec (meanQuery s x) (meanQuery s x') =
        l1DistVec (sumQuery s x) (sumQuery s x') / (s : ℝ) := fun x x' ↦ by
    rw [l1DistVec_apply, l1DistVec_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      meanQuery_apply, meanQuery_apply, sumQuery_apply, sumQuery_apply,
      ← sub_div, abs_div, abs_of_pos hs_pos]
  rw [exactSliceSensitivity_apply]
  refine le_antisymm (Real.sSup_le ?_ (div_nonneg (Nat.cast_nonneg k) hs_pos.le)) ?_
  · rintro r ⟨x, x', hx, rfl⟩
    rw [hl1]
    exact div_le_div_of_nonneg_right
      ((l1DistVec_sumQuery_le x x').trans_eq (by rw [hx])) hs_pos.le
  · refine le_csSup (bddAbove_exactSliceSensitivity k (meanQuery s))
      ⟨fun _ ↦ false, fun i ↦ decide (i.1 < k), hammingDist_false_decide_lt hks, ?_⟩
    rw [hl1, l1DistVec_apply, Fin.sum_univ_one, sumQuery_apply, sumQuery_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, zero_sub, abs_neg]
    have hsum : (∑ i : Fin s, if decide (i.1 < k) = true then (1 : ℝ) else 0) = k := by
      simp only [decide_eq_true_eq, Finset.sum_boole, filter_lt_card hks]
    rw [hsum, abs_of_nonneg (Nat.cast_nonneg k)]

/-- Relative $k$-sensitivity of `meanQuery s` equals $k$ for $1 \le k \le s$. -/
theorem meanQuery_kSensitivity {s k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) :
    kSensitivity k (meanQuery s) = k := by
  have hs : 0 < s := hk1.trans hks
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [kSensitivity_apply, meanQuery_exactSliceSensitivity hs hks,
    meanQuery_exactSliceSensitivity hs (hk1.trans hks), Nat.cast_one]
  field_simp

/-- Exact slice $k$-sensitivity of `maxQuery s` equals $1$ for $1 \le k \le s$. -/
theorem maxQuery_exactSliceSensitivity {s k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) :
    exactSliceSensitivity k (maxQuery s) = 1 := by
  rw [exactSliceSensitivity_apply]
  refine le_antisymm (Real.sSup_le ?_ zero_le_one) ?_
  · rintro r ⟨x, x', _, rfl⟩
    rw [l1DistVec_apply, Fin.sum_univ_one, maxQuery_apply, maxQuery_apply]
    split_ifs <;> norm_num
  · refine le_csSup (bddAbove_exactSliceSensitivity k (maxQuery s))
      ⟨fun _ ↦ false, fun i ↦ decide (i.1 < k), hammingDist_false_decide_lt hks, ?_⟩
    have h0 : ∃ i : Fin s, i.1 < k := ⟨⟨0, hk1.trans hks⟩, hk1⟩
    rw [l1DistVec_apply, Fin.sum_univ_one, maxQuery_apply, maxQuery_apply]
    simp [h0]

/-- Relative $k$-sensitivity of `maxQuery s` equals $1$ for $1 \le k \le s$. -/
theorem maxQuery_kSensitivity {s k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) :
    kSensitivity k (maxQuery s) = 1 := by
  rw [kSensitivity_apply, maxQuery_exactSliceSensitivity hk1 hks,
    maxQuery_exactSliceSensitivity le_rfl (hk1.trans hks), div_one]

/-- Exact slice $k$-sensitivity of `minQuery s` equals $1$ for $1 \le k \le s$. -/
theorem minQuery_exactSliceSensitivity {s k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) :
    exactSliceSensitivity k (minQuery s) = 1 := by
  rw [exactSliceSensitivity_apply]
  refine le_antisymm (Real.sSup_le ?_ zero_le_one) ?_
  · rintro r ⟨x, x', _, rfl⟩
    rw [l1DistVec_apply, Fin.sum_univ_one, minQuery_apply, minQuery_apply]
    split_ifs <;> norm_num
  · let x' : Fin s → Bool := fun i ↦ !decide (i.1 < k)
    have hHam : hammingDist (fun _ : Fin s ↦ true) x' = k := by
      have hfilt : (Finset.univ.filter fun i : Fin s ↦ true ≠ x' i) =
          Finset.univ.filter fun i : Fin s ↦ i.1 < k := by
        ext i; simp [x']
      rw [hammingDist, hfilt, filter_lt_card hks]
    refine le_csSup (bddAbove_exactSliceSensitivity k (minQuery s))
      ⟨fun _ ↦ true, x', hHam, ?_⟩
    have hnot : ¬ ∀ i : Fin s, x' i = true := fun h ↦ by
      have h0 := h ⟨0, hk1.trans hks⟩
      simp only [x', Bool.not_eq_true', decide_eq_false_iff_not] at h0
      exact h0 hk1
    rw [l1DistVec_apply, Fin.sum_univ_one, minQuery_apply, minQuery_apply]
    simp [hnot]

/-- Relative $k$-sensitivity of `minQuery s` equals $1$ for $1 \le k \le s$. -/
theorem minQuery_kSensitivity {s k : ℕ} (hk1 : 1 ≤ k) (hks : k ≤ s) :
    kSensitivity k (minQuery s) = 1 := by
  rw [kSensitivity_apply, minQuery_exactSliceSensitivity hk1 hks,
    minQuery_exactSliceSensitivity le_rfl (hk1.trans hks), div_one]

/-- Non-monotonicity of exact $k$-sensitivity on `xorQuery`: $s_1 = 1$, $s_2 = 0$,
$s_{\le 2} = 1$, $d(2) = 0$, and $d_\le(2) = 1$. -/
theorem xorQuery_nonmonotone_sensitivity :
    exactSliceSensitivity 1 xorQuery = 1 ∧
    exactSliceSensitivity 2 xorQuery = 0 ∧
    boundedSliceSensitivity 2 xorQuery = 1 ∧
    kSensitivity 2 xorQuery = 0 ∧
    monotoneKSensitivity 2 xorQuery = 1 := by
  have hs1 : exactSliceSensitivity 1 xorQuery = 1 := by
    rw [exactSliceSensitivity_apply]
    refine le_antisymm (Real.sSup_le ?_ zero_le_one) ?_
    · rintro r ⟨x, x', _, rfl⟩
      rw [l1DistVec_apply, Fin.sum_univ_one, xorQuery_apply, xorQuery_apply]
      split_ifs <;> norm_num
    · refine le_csSup (bddAbove_exactSliceSensitivity 1 xorQuery)
        ⟨fun _ ↦ false, fun i ↦ decide (i = 0), by decide, ?_⟩
      rw [l1DistVec_apply, Fin.sum_univ_one, xorQuery_apply, xorQuery_apply]
      norm_num
  have hs2 : exactSliceSensitivity 2 xorQuery = 0 := by
    refine le_antisymm ?_ (exactSliceSensitivity_nonneg 2 xorQuery)
    rw [exactSliceSensitivity_apply]
    refine Real.sSup_le ?_ le_rfl
    rintro r ⟨x, x', hx, rfl⟩
    have huniv : (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ x' i) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [hammingDist, Finset.card_fin] using hx)
    have hne : ∀ i : Fin 2, x i ≠ x' i := fun i ↦ by
      have hi : i ∈ Finset.univ.filter fun j : Fin 2 ↦ x j ≠ x' j := by
        rw [huniv]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have h0 := hne 0
    have h1 := hne 1
    rw [l1DistVec_apply, Fin.sum_univ_one, xorQuery_apply, xorQuery_apply]
    cases hx0 : x 0 <;> cases hx0' : x' 0 <;> cases hx1 : x 1 <;> cases hx1' : x' 1 <;>
      simp_all
  have hbs2 : boundedSliceSensitivity 2 xorQuery = 1 := by
    rw [boundedSliceSensitivity_apply]
    refine le_antisymm (Real.sSup_le ?_ zero_le_one) ?_
    · rintro r ⟨x, x', _, rfl⟩
      rw [l1DistVec_apply, Fin.sum_univ_one, xorQuery_apply, xorQuery_apply]
      split_ifs <;> norm_num
    · refine le_csSup (bddAbove_boundedSliceSensitivity 2 xorQuery)
        ⟨fun _ ↦ false, fun i ↦ decide (i = 0), by decide, ?_⟩
      rw [l1DistVec_apply, Fin.sum_univ_one, xorQuery_apply, xorQuery_apply]
      norm_num
  refine ⟨hs1, hs2, hbs2, ?_, ?_⟩
  · rw [kSensitivity_apply, hs2, hs1]; norm_num
  · rw [monotoneKSensitivity_apply, hbs2, hs1]; norm_num

end KSensitivity

end Papers.arxiv_2511_18025
