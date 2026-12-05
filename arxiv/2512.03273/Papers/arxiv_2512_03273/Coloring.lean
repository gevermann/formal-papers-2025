module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273v1 (submitted
2025-12-02, updated 2025-12-04), https://arxiv.org/abs/2512.03273. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_03273.SpecialGameChooser

/-!
# Combinatorial Colouring Application and Optimality (`arXiv:2512.03273`, Section 5)

This module formalizes Section 5 and Theorem 1.5 (`main.tex:174-183, 534-550`) of
Imre Bárány and Jeck Lim, *"Balancing games on unbounded sets"* (`arXiv:2512.03273`):

- **Balanced two-colouring of `m`-subsets of a `2m`-set (Theorem 1.5)**:
  - When `m ≥ 2` is not a power of `2`, there exists a Red/Blue colouring of the `m`-subsets of a
    `2m`-set so that complementary `m`-sets have distinct colours and every point belongs to the
    same number of Red and Blue sets.
  - When `m ≥ 2` is a power of `2`, there exists a complementary-anticoloured Red/Blue colouring
    where `m / 2` points lie in `3` more Red sets than Blue sets and the remaining `3 * m / 2`
    points lie in `1` more Blue set than Red sets.
- **Optimality remark (`main.tex:183, 545`)**: for `m = 2 ^ k` (`2 ≤ m`), every complementary
  Red/Blue colouring has `∑ R(a) = ∑ B(a)`, odd `R(a) + B(a) = choose (2 * m - 1) m`, and
  `(R(a) - B(a) : ℤ) ≡ R(b) - B(b) [ZMOD 4]` for all `a, b`, forcing `∃ a, 3 ≤ |R(a) - B(a)|`
  and `3 * m ≤ ∑ a, |R(a) - B(a)|`.

## Main declarations

- `Papers.arxiv_2512_03273.th_comb_not_pow2`,
  `Papers.arxiv_2512_03273.th_comb_pow2`,
  `Papers.arxiv_2512_03273.th_comb`.
- `Papers.arxiv_2512_03273.sum_red_eq_sum_blue`,
  `Papers.arxiv_2512_03273.red_add_blue_eq_choose`,
  `Papers.arxiv_2512_03273.odd_red_add_blue_of_pow2`,
  `Papers.arxiv_2512_03273.red_sub_blue_modEq_four_of_pow2`,
  `Papers.arxiv_2512_03273.exists_three_le_abs_red_sub_blue_of_pow2`,
  `Papers.arxiv_2512_03273.three_mul_le_sum_abs_red_sub_blue_of_pow2`.

## Source correspondence

Formalizes Theorem 1.5 (`main.tex:174-181`), the remark on optimality (`main.tex:183`),
and Section 5 (`main.tex:534-546`) of `main.tex`.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset
open scoped Pointwise

/-! ### Incidence vector correspondence between `m`-sets and `middleLayerVectors (2 * m)` -/

section IncidenceBridge

private noncomputable def setIncidenceVec {α : Type*} [DecidableEq α] {m : ℕ}
    (e : α ≃ Fin (2 * m)) (A : Finset α) : Fin (2 * m) → ℝ :=
  fun j ↦ if e.symm j ∈ A then 1 else -1

private lemma setIncidenceVec_mem_middleLayer {α : Type*} [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) (e : α ≃ Fin (2 * m)) {A : Finset α}
    (hAm : A.card = m) (hx0 : e.symm ⟨0, by omega⟩ ∈ A) :
    setIncidenceVec e A ∈ middleLayerVectors (2 * m) := by
  classical
  refine mem_middleLayerVectors_iff.mpr ⟨fun j ↦ by dsimp [setIncidenceVec]; split_ifs <;> simp,
    ⟨by omega, by simp [setIncidenceVec, hx0]⟩, ?_⟩
  let B : Finset (Fin (2 * m)) := A.map e.toEmbedding
  have hB_card : B.card = m := by rw [Finset.card_map, hAm]
  have hsum : ∑ j : Fin (2 * m), (if e.symm j ∈ A then (1 : ℝ) else -1) =
      ((B.card : ℝ) - ((Finset.univ \ B).card : ℝ)) := by
    have heq : ∀ j : Fin (2 * m),
        (if e.symm j ∈ A then (1 : ℝ) else -1) = if j ∈ B then (1 : ℝ) else -1 := fun j ↦ by
      by_cases hA : e.symm j ∈ A
      · have hB : j ∈ B := Finset.mem_map.mpr ⟨e.symm j, hA, e.apply_symm_apply j⟩
        simp [hA, hB]
      · have hB : j ∉ B := fun h ↦ by
          obtain ⟨a, ha, haj⟩ := Finset.mem_map.mp h
          exact hA (by simpa [← haj] using ha)
        simp [hA, hB]
    rw [Finset.sum_congr rfl fun j _ ↦ heq j, Finset.sum_ite, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      mul_neg_one, sub_eq_add_neg,
      show Finset.univ.filter (fun x : Fin (2 * m) ↦ x ∉ B) = Finset.univ \ B by
        ext x; simp [Finset.mem_sdiff]]
  have hsdiff : (Finset.univ \ B).card = 2 * m - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin,
      hB_card]
  dsimp only [setIncidenceVec]
  rw [hsum, hsdiff, hB_card, show (2 * m - m : ℕ) = m by omega, sub_self]

private noncomputable def isRedOfSign {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) (e : α ≃ Fin (2 * m)) (ε : (Fin (2 * m) → ℝ) → ℝ) (A : Finset α) : Prop :=
  if e.symm ⟨0, by omega⟩ ∈ A
  then ε (setIncidenceVec e A) = 1
  else ε (setIncidenceVec e (Finset.univ \ A)) = -1

private lemma isRedOfSign_compl_iff {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) (e : α ≃ Fin (2 * m)) {ε : (Fin (2 * m) → ℝ) → ℝ}
    (hε : ∀ v ∈ middleLayerVectors (2 * m), ε v = 1 ∨ ε v = -1)
    {A : Finset α} (hA : A ∈ (Finset.univ : Finset α).powersetCard m) :
    isRedOfSign hm e ε (Finset.univ \ A) ↔ ¬ isRedOfSign hm e ε A := by
  have hAm : A.card = m := (Finset.mem_powersetCard.mp hA).2
  have hAc_card : (Finset.univ \ A).card = m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
      Fintype.card_eq.mpr ⟨e⟩, Fintype.card_fin, hAm]
    omega
  have hcc : Finset.univ \ (Finset.univ \ A) = A :=
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ A)
  by_cases hx0 : e.symm ⟨0, by omega⟩ ∈ A
  · have hx0_not : e.symm ⟨0, by omega⟩ ∉ Finset.univ \ A := by simp [hx0]
    have hεv := hε _ (setIncidenceVec_mem_middleLayer hm e hAm hx0)
    simp only [isRedOfSign, hx0, hx0_not, ↓reduceIte, hcc]
    rcases hεv with h1 | hm1
    · simp [h1]; norm_num
    · simp [hm1]; norm_num
  · have hx0_in : e.symm ⟨0, by omega⟩ ∈ Finset.univ \ A := by simp [hx0]
    have hεv := hε _ (setIncidenceVec_mem_middleLayer hm e hAc_card hx0_in)
    simp only [isRedOfSign, hx0, hx0_in, ↓reduceIte]
    rcases hεv with h1 | hm1
    · simp [h1]; norm_num
    · simp [hm1]; norm_num

private noncomputable def isRedBool {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) (e : α ≃ Fin (2 * m)) (ε : (Fin (2 * m) → ℝ) → ℝ) (A : Finset α) : Bool := by
  classical
  exact decide (isRedOfSign hm e ε A)

private lemma isRedBool_eq_true_iff {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) (e : α ≃ Fin (2 * m)) (ε : (Fin (2 * m) → ℝ) → ℝ) (A : Finset α) :
    isRedBool hm e ε A = true ↔ isRedOfSign hm e ε A := by
  classical
  simp [isRedBool]

private lemma isRedBool_eq_false_iff {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) (e : α ≃ Fin (2 * m)) (ε : (Fin (2 * m) → ℝ) → ℝ) (A : Finset α) :
    isRedBool hm e ε A = false ↔ ¬ isRedOfSign hm e ε A := by
  classical
  simp [isRedBool]

private lemma isRedBool_compl_ne {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) (e : α ≃ Fin (2 * m)) {ε : (Fin (2 * m) → ℝ) → ℝ}
    (hε : ∀ v ∈ middleLayerVectors (2 * m), ε v = 1 ∨ ε v = -1)
    {A : Finset α} (hA : A ∈ (Finset.univ : Finset α).powersetCard m) :
    isRedBool hm e ε (Finset.univ \ A) ≠ isRedBool hm e ε A := by
  have hc := isRedOfSign_compl_iff hm e hε hA
  intro hEq
  rcases hb : isRedBool hm e ε A
  · have h1 := (isRedBool_eq_false_iff hm e ε _).mp (hEq.trans hb)
    have h2 := (isRedBool_eq_false_iff hm e ε A).mp hb
    exact h1 (hc.mpr h2)
  · have h1 := (isRedBool_eq_true_iff hm e ε _).mp (hEq.trans hb)
    have h2 := (isRedBool_eq_true_iff hm e ε A).mp hb
    exact (hc.mp h1) h2

private lemma card_red_sub_blue_eq_sum {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 1 ≤ m) (e : α ≃ Fin (2 * m)) {ε : (Fin (2 * m) → ℝ) → ℝ}
    (hε : ∀ v ∈ middleLayerVectors (2 * m), ε v = 1 ∨ ε v = -1) (a : α) :
    let Msets := (Finset.univ : Finset α).powersetCard m
    ((Msets.filter fun A ↦ isRedBool hm e ε A = true ∧ a ∈ A).card : ℝ) -
        ((Msets.filter fun A ↦ isRedBool hm e ε A = false ∧ a ∈ A).card : ℝ) =
      (∑ v ∈ middleLayerVectors (2 * m), ε v • v) (e a) := by
  classical
  intro Msets
  let s : Finset α → ℝ := fun A ↦ if isRedOfSign hm e ε A then 1 else -1
  let f : Finset α → ℝ := fun A ↦ if a ∈ A then s A else 0
  have hLHS : ((Msets.filter fun A ↦ isRedBool hm e ε A = true ∧ a ∈ A).card : ℝ) -
      ((Msets.filter fun A ↦ isRedBool hm e ε A = false ∧ a ∈ A).card : ℝ) =
      ∑ A ∈ Msets, f A := by
    have hR : (Msets.filter fun A ↦ isRedBool hm e ε A = true ∧ a ∈ A).card =
        (Msets.filter fun A ↦ a ∈ A ∧ isRedOfSign hm e ε A).card := by
      congr 1; ext A
      simp only [Finset.mem_filter, isRedBool_eq_true_iff]; tauto
    have hB : (Msets.filter fun A ↦ isRedBool hm e ε A = false ∧ a ∈ A).card =
        (Msets.filter fun A ↦ a ∈ A ∧ ¬ isRedOfSign hm e ε A).card := by
      congr 1; ext A
      simp only [Finset.mem_filter, isRedBool_eq_false_iff]; tauto
    rw [hR, hB]
    have hite : ∀ A ∈ Msets, f A =
        (if a ∈ A ∧ isRedOfSign hm e ε A then (1 : ℝ) else 0) -
        (if a ∈ A ∧ ¬ isRedOfSign hm e ε A then (1 : ℝ) else 0) := fun A _ ↦ by
      dsimp only [f, s]; by_cases ha : a ∈ A <;> by_cases hr : isRedOfSign hm e ε A <;>
        simp [ha, hr]
    rw [Finset.sum_congr rfl hite, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  let x₀ : α := e.symm ⟨0, by omega⟩
  let M₀ := Msets.filter fun A ↦ x₀ ∈ A
  let M₁ := Msets.filter fun A ↦ x₀ ∉ A
  have hM_split : ∑ A ∈ Msets, f A = ∑ A ∈ M₀, f A + ∑ A ∈ M₁, f A :=
    (Finset.sum_filter_add_sum_filter_not Msets (fun A ↦ x₀ ∈ A) f).symm
  have hM₁_bij : ∑ A ∈ M₁, f A = ∑ A ∈ M₀, f (Finset.univ \ A) := by
    refine Finset.sum_bij (fun A _ ↦ Finset.univ \ A) ?_ ?_ ?_ (fun _ _ ↦ by simp)
    · intro A hA
      have hmA := Finset.mem_filter.mp hA
      have hAm : A.card = m := (Finset.mem_powersetCard.mp hmA.1).2
      have hAc : (Finset.univ \ A).card = m := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_eq.mpr ⟨e⟩, Fintype.card_fin, hAm]
        omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, by simp [hmA.2]⟩
    · intro A₁ hA₁ A₂ hA₂ hEq
      have := congrArg (fun S ↦ Finset.univ \ S) hEq
      simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
    · intro A hA
      have hmA := Finset.mem_filter.mp hA
      have hAm : A.card = m := (Finset.mem_powersetCard.mp hmA.1).2
      have hAc : (Finset.univ \ A).card = m := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_eq.mpr ⟨e⟩, Fintype.card_fin, hAm]
        omega
      exact ⟨Finset.univ \ A, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, by simp [hmA.2]⟩,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)⟩
  have hpair : ∑ A ∈ M₀, (f A + f (Finset.univ \ A)) =
      ∑ A ∈ M₀, ε (setIncidenceVec e A) * setIncidenceVec e A (e a) := by
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hmA := Finset.mem_filter.mp hA
    have hAm : A.card = m := (Finset.mem_powersetCard.mp hmA.1).2
    have hcomp := isRedOfSign_compl_iff hm e hε hmA.1
    have hεv := hε _ (setIncidenceVec_mem_middleLayer hm e hAm hmA.2)
    have hsA : s A = ε (setIncidenceVec e A) := by
      have hx0 : e.symm ⟨0, by omega⟩ ∈ A := hmA.2
      simp only [s, isRedOfSign, hx0, ↓reduceIte]
      rcases hεv with h1 | hm1
      · simp [h1]
      · simp [hm1]; norm_num
    have hsAc : s (Finset.univ \ A) = -s A := by
      dsimp only [s]; rw [hcomp]; by_cases h : isRedOfSign hm e ε A <;> simp [h]
    dsimp only [f, setIncidenceVec]
    simp only [Equiv.symm_apply_apply]
    by_cases ha : a ∈ A <;> simp [ha, hsAc, hsA]
  have hM₀_bij : ∑ A ∈ M₀, ε (setIncidenceVec e A) * setIncidenceVec e A (e a) =
      ∑ v ∈ middleLayerVectors (2 * m), ε v * v (e a) := by
    refine Finset.sum_bij (fun A _ ↦ setIncidenceVec e A) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro A hA
      have hmA := Finset.mem_filter.mp hA
      exact setIncidenceVec_mem_middleLayer hm e (Finset.mem_powersetCard.mp hmA.1).2 hmA.2
    · intro A₁ _ A₂ _ hEq
      ext x
      have hx := congrFun hEq (e x)
      simp only [setIncidenceVec, Equiv.symm_apply_apply] at hx
      by_cases h1 : x ∈ A₁ <;> by_cases h2 : x ∈ A₂
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at hx; exact False.elim (by norm_num at hx)
      · simp only [h1, h2, ↓reduceIte] at hx; exact False.elim (by norm_num at hx)
      · simp [h1, h2]
    · intro v hv
      rcases mem_middleLayerVectors_iff.mp hv with ⟨hv1, ⟨_, hv0⟩, hvsum⟩
      let A : Finset α := Finset.univ.filter fun x ↦ v (e x) = 1
      have hvec : setIncidenceVec e A = v := by
        ext j
        simp only [setIncidenceVec, A, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.apply_symm_apply]
        rcases hv1 j with h | h
        · simp [h]
        · simp [h]; norm_num
      have hAc : A.card = m := by
        have hsum_real : ((A.card : ℝ) - ((2 * m - A.card : ℕ) : ℝ)) = 0 := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
            (p := fun x ↦ v (e x) = 1)
          rw [Finset.card_univ, Fintype.card_eq.mpr ⟨e⟩, Fintype.card_fin] at htot
          have hnot : (Finset.univ.filter fun x : α ↦ ¬ v (e x) = 1).card = 2 * m - A.card := by
            change (Finset.univ.filter fun x : α ↦ ¬ v (e x) = 1).card =
              2 * m - (Finset.univ.filter fun x : α ↦ v (e x) = 1).card
            omega
          have hsum_alpha : ∑ x : α, v (e x) = 0 := by
            rw [Equiv.sum_comp e v]
            exact hvsum
          have h1 : ∑ x : α, v (e x) =
              ∑ x ∈ A, v (e x) + ∑ x ∈ Finset.univ.filter (fun x : α ↦ ¬ v (e x) = 1), v (e x) :=
            (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : α ↦ v (e x) = 1)
              (fun x ↦ v (e x))).symm
          rw [hsum_alpha,
            Finset.sum_congr rfl (fun x hx ↦ (Finset.mem_filter.mp hx).2),
            Finset.sum_congr rfl (fun x hx ↦
              (hv1 (e x)).resolve_left (Finset.mem_filter.mp hx).2),
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one,
            hnot] at h1
          linarith
        have hsum_nat : (A.card : ℤ) - (2 * m - A.card : ℕ) = 0 := by exact_mod_cast hsum_real
        omega
      refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩,
        ?_⟩, hvec⟩
      simp [A, x₀, hv0]
  rw [hLHS, hM_split, hM₁_bij, ← Finset.sum_add_distrib, hpair, hM₀_bij]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end IncidenceBridge

/-! ### Theorem `th:comb` (`main.tex:174-181, 534-546`) -/

section CombTheorem

/-- **Theorem `th:comb` (`main.tex:174-181`)**, non-power-of-two case: for `m ≥ 2` not a power
of `2` and `Fintype.card α = 2 * m`, there is a Red/Blue colouring of the `m`-subsets of `α` such
that complementary `m`-sets have distinct colours and every `a : α` belongs to the same number of
Red and Blue `m`-sets. -/
theorem th_comb_not_pow2 {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 2 ≤ m)
    (hnpow : ¬ ∃ k : ℕ, m = 2 ^ k) (hcard : Fintype.card α = 2 * m) :
    let Msets := (Finset.univ : Finset α).powersetCard m
    ∃ isRed : Finset α → Bool,
      (∀ A ∈ Msets, isRed (Finset.univ \ A) ≠ isRed A) ∧
      ∀ a : α,
        (Msets.filter fun A ↦ isRed A = true ∧ a ∈ A).card =
          (Msets.filter fun A ↦ isRed A = false ∧ a ∈ A).card := by
  intro Msets
  have he : Even (2 * m) := even_two_mul m
  have hn2 : 2 ≤ 2 * m := by omega
  have hnpow2 : ¬ ∃ k : ℕ, 2 * m = 2 ^ k := by
    rintro ⟨k, hk⟩
    rcases k with _ | k
    · simp at hk
    · rw [pow_succ'] at hk; exact hnpow ⟨k, by omega⟩
  obtain ⟨ε, hε, hεsum⟩ :=
    gravityCenter_mem_subsetSums_iff.mp (lem_nevencenter_not_pow2 he hn2 hnpow2)
  let e : α ≃ Fin (2 * m) := Fintype.equivFinOfCardEq hcard
  refine ⟨isRedBool (by omega) e ε, fun A hA ↦ isRedBool_compl_ne (by omega) e hε hA, ?_⟩
  intro a
  have hdiff := card_red_sub_blue_eq_sum (by omega : 1 ≤ m) e hε a
  rw [hεsum, Pi.zero_apply] at hdiff
  have hdiff_z :
      ((Msets.filter fun A ↦ isRedBool (by omega) e ε A = true ∧ a ∈ A).card : ℤ) -
        ((Msets.filter fun A ↦ isRedBool (by omega) e ε A = false ∧ a ∈ A).card : ℤ) = 0 := by
    exact_mod_cast hdiff
  omega

/-- **Theorem `th:comb` (`main.tex:174-181`)**, power-of-two case: for `m ≥ 2` a power of `2` and
`Fintype.card α = 2 * m`, there is a Red/Blue colouring of the `m`-subsets of `α` with
complementary `m`-sets having distinct colours and a subset `S ⊆ univ` of cardinality `m / 2` such
that points in `S` lie in `3` more Red sets than Blue sets and points outside `S` lie in `1` more
Blue set than Red sets. -/
theorem th_comb_pow2 {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 2 ≤ m)
    (hpow : ∃ k : ℕ, m = 2 ^ k) (hcard : Fintype.card α = 2 * m) :
    let Msets := (Finset.univ : Finset α).powersetCard m
    ∃ isRed : Finset α → Bool, ∃ S : Finset α,
      (∀ A ∈ Msets, isRed (Finset.univ \ A) ≠ isRed A) ∧
      S.card = m / 2 ∧ (Finset.univ \ S).card = 3 * m / 2 ∧
      (∀ a ∈ S,
        (Msets.filter fun A ↦ isRed A = true ∧ a ∈ A).card =
          (Msets.filter fun A ↦ isRed A = false ∧ a ∈ A).card + 3) ∧
      (∀ a ∉ S,
        (Msets.filter fun A ↦ isRed A = false ∧ a ∈ A).card =
          (Msets.filter fun A ↦ isRed A = true ∧ a ∈ A).card + 1) := by
  intro Msets
  obtain ⟨k, rfl⟩ := hpow
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hm
    · omega
  have hm_even : Even (2 ^ k) := ⟨2 ^ (k - 1), by
    rw [← two_mul, ← pow_succ', show k - 1 + 1 = k by omega]⟩
  have hcenter : ∃ ε : (Fin (2 * 2 ^ k) → ℝ) → ℝ,
      (∀ v ∈ middleLayerVectors (2 * 2 ^ k), ε v = 1 ∨ ε v = -1) ∧
        ∑ v ∈ middleLayerVectors (2 * 2 ^ k), ε v • v =
          -fun j ↦ (npow2Offset (2 * 2 ^ k) j : ℝ) := by
    have hmem : -((1 / 2 : ℝ) • (fun j ↦ (npow2Offset (2 * 2 ^ k) j : ℝ))) ∈
        (-gravityCenter (middleLayerVectors (2 * 2 ^ k))) +ᵥ
          Convex.subsetSums (middleLayerVectors (2 * 2 ^ k)) id :=
      Set.mem_vadd_set.mpr ⟨_, lem_nevencenter_pow2 (n := 2 * 2 ^ k) (k := k + 1)
        (by rw [pow_succ']) (by omega), by rw [vadd_eq_add]; abel⟩
    obtain ⟨ε, hε, hεsum⟩ := mem_neg_gravityCenter_vadd_subsetSums_iff.mp hmem
    have h2 := congrArg ((2 : ℝ) • ·) hεsum
    rw [smul_smul, smul_neg, smul_smul] at h2
    exact ⟨ε, hε, by simpa using h2⟩
  obtain ⟨ε, hε, hεsum⟩ := hcenter
  let e : α ≃ Fin (2 * 2 ^ k) := Fintype.equivFinOfCardEq hcard
  let S : Finset α := Finset.univ.filter fun a ↦ ((e a).1 + 1) % 4 = 0
  have hScard : S.card = 2 ^ k / 2 := by
    have h2m : 2 * 2 ^ k = 4 * (2 ^ k / 2) := by
      obtain ⟨r, hr⟩ := hm_even
      omega
    rw [show S = Finset.univ.filter fun a ↦ ((e a).1 + 1) % 4 = 0 from rfl,
      ← Finset.card_range (2 ^ k / 2)]
    refine Finset.card_bij (fun a _ ↦ ((e a).1 + 1) / 4 - 1) ?_ ?_ ?_
    · intro a ha
      have hmod := (Finset.mem_filter.mp ha).2
      have hlt : (e a).1 < 2 * 2 ^ k := (e a).isLt
      rw [Finset.mem_range]; omega
    · intro a₁ ha₁ a₂ ha₂ hEq
      have hm₁ := (Finset.mem_filter.mp ha₁).2
      have hm₂ := (Finset.mem_filter.mp ha₂).2
      apply e.injective; ext; omega
    · intro q hq
      rw [Finset.mem_range] at hq
      let j : Fin (2 * 2 ^ k) := ⟨4 * q + 3, by omega⟩
      refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [Equiv.apply_symm_apply, j]; omega
      · simp only [Equiv.apply_symm_apply, j]; omega
  have hScompl : (Finset.univ \ S).card = 3 * 2 ^ k / 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hScard]
    obtain ⟨r, hr⟩ := hm_even; omega
  refine ⟨isRedBool (by omega) e ε, S, fun A hA ↦ isRedBool_compl_ne (by omega) e hε hA,
    hScard, hScompl, ?_, ?_⟩
  · intro a ha
    have hmod : ((e a).1 + 1) % 4 = 0 := (Finset.mem_filter.mp ha).2
    have hdiff := card_red_sub_blue_eq_sum (by omega : 1 ≤ 2 ^ k) e hε a
    rw [hεsum, Pi.neg_apply, npow2Offset_apply] at hdiff
    have hval : (if ((e a).1 + 1) % 4 ≠ 0 then (1 : ℤ) else -3) = -3 := by simp [hmod]
    rw [hval] at hdiff
    have hdiff_z :
        ((Msets.filter fun A ↦ isRedBool (by omega) e ε A = true ∧ a ∈ A).card : ℤ) -
          ((Msets.filter fun A ↦ isRedBool (by omega) e ε A = false ∧ a ∈ A).card : ℤ) = 3 := by
      exact_mod_cast hdiff
    omega
  · intro a ha
    have hmod : ((e a).1 + 1) % 4 ≠ 0 := fun h ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hdiff := card_red_sub_blue_eq_sum (by omega : 1 ≤ 2 ^ k) e hε a
    rw [hεsum, Pi.neg_apply, npow2Offset_apply] at hdiff
    have hval : (if ((e a).1 + 1) % 4 ≠ 0 then (1 : ℤ) else -3) = 1 := by simp [hmod]
    rw [hval] at hdiff
    have hdiff_z :
        ((Msets.filter fun A ↦ isRedBool (by omega) e ε A = true ∧ a ∈ A).card : ℤ) -
          ((Msets.filter fun A ↦ isRedBool (by omega) e ε A = false ∧ a ∈ A).card : ℤ) = -1 := by
      exact_mod_cast hdiff
    omega

/-- **Theorem `th:comb` (`main.tex:174-181`)**: combined statement covering both non-power-of-two
and power-of-two `m ≥ 2`. -/
theorem th_comb {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 2 ≤ m)
    (hcard : Fintype.card α = 2 * m) :
    let Msets := (Finset.univ : Finset α).powersetCard m
    (¬ (∃ k : ℕ, m = 2 ^ k) →
      ∃ isRed : Finset α → Bool,
        (∀ A ∈ Msets, isRed (Finset.univ \ A) ≠ isRed A) ∧
        ∀ a : α,
          (Msets.filter fun A ↦ isRed A = true ∧ a ∈ A).card =
            (Msets.filter fun A ↦ isRed A = false ∧ a ∈ A).card) ∧
    ((∃ k : ℕ, m = 2 ^ k) →
      ∃ isRed : Finset α → Bool, ∃ S : Finset α,
        (∀ A ∈ Msets, isRed (Finset.univ \ A) ≠ isRed A) ∧
        S.card = m / 2 ∧ (Finset.univ \ S).card = 3 * m / 2 ∧
        (∀ a ∈ S,
          (Msets.filter fun A ↦ isRed A = true ∧ a ∈ A).card =
            (Msets.filter fun A ↦ isRed A = false ∧ a ∈ A).card + 3) ∧
        (∀ a ∉ S,
          (Msets.filter fun A ↦ isRed A = false ∧ a ∈ A).card =
            (Msets.filter fun A ↦ isRed A = true ∧ a ∈ A).card + 1)) :=
  ⟨fun hnpow ↦ th_comb_not_pow2 hm hnpow hcard, fun hpow ↦ th_comb_pow2 hm hpow hcard⟩

end CombTheorem

/-! ### Optimality remark for powers of two (`main.tex:183, 545`) -/

section OptimalityRemark

private lemma sum_filter_card_eq_sum_card {α : Type*} [Fintype α] [DecidableEq α]
    (Msets : Finset (Finset α)) (P : Finset α → Prop) [DecidablePred P] :
    ∑ a : α, (Msets.filter fun A ↦ P A ∧ a ∈ A).card =
      ∑ A ∈ Msets.filter P, A.card := by
  have h1 : ∀ a : α, (Msets.filter fun A ↦ P A ∧ a ∈ A).card =
      ∑ A ∈ Msets.filter P, if a ∈ A then 1 else 0 := fun a ↦ by
    rw [← Finset.card_filter, show (Msets.filter P).filter (fun A ↦ a ∈ A) =
      Msets.filter fun A ↦ P A ∧ a ∈ A by ext A; simp only [Finset.mem_filter]; tauto]
  simp_rw [h1, Finset.sum_comm (s := Finset.univ) (t := Msets.filter P)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]

/-- For any complementary-anticoloured Red/Blue colouring of the `m`-subsets of a `2 * m`-set,
`∑ a, R(a) = ∑ a, B(a)` (`main.tex:183`). -/
theorem sum_red_eq_sum_blue {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hcard : Fintype.card α = 2 * m) (isRed : Finset α → Prop) [DecidablePred isRed]
    (hcomp : ∀ A ∈ (Finset.univ : Finset α).powersetCard m,
      isRed (Finset.univ \ A) ↔ ¬ isRed A) :
    let Msets := (Finset.univ : Finset α).powersetCard m
    ∑ a : α, (Msets.filter fun A ↦ isRed A ∧ a ∈ A).card =
      ∑ a : α, (Msets.filter fun A ↦ ¬ isRed A ∧ a ∈ A).card := by
  intro Msets
  rw [sum_filter_card_eq_sum_card Msets isRed,
    sum_filter_card_eq_sum_card Msets (fun A ↦ ¬ isRed A)]
  refine Finset.sum_bij (fun A _ ↦ Finset.univ \ A) ?_ ?_ ?_ ?_
  · intro A hA
    have hm := Finset.mem_filter.mp hA
    have hAm := (Finset.mem_powersetCard.mp hm.1).2
    have hAc : (Finset.univ \ A).card = m := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hAm]
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩,
      mt (hcomp A hm.1).mp (not_not.mpr hm.2)⟩
  · intro A₁ _ A₂ _ hEq
    have := congrArg (fun S ↦ Finset.univ \ S) hEq
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
  · intro A hA
    have hm := Finset.mem_filter.mp hA
    have hAm := (Finset.mem_powersetCard.mp hm.1).2
    have hAc : (Finset.univ \ A).card = m := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hAm]
      omega
    have hc_mem : Finset.univ \ A ∈ Msets :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩
    refine ⟨Finset.univ \ A, Finset.mem_filter.mpr ⟨hc_mem, ?_⟩,
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)⟩
    have hc := hcomp (Finset.univ \ A) hc_mem
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at hc
    exact not_not.mp (mt hc.mpr hm.2)
  · intro A hA
    have hm := Finset.mem_filter.mp hA
    have hAm := (Finset.mem_powersetCard.mp hm.1).2
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hAm]
    omega

/-- For every `a : α`, `R(a) + B(a) = Nat.choose (2 * m - 1) m` (`main.tex:183`). -/
theorem red_add_blue_eq_choose {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card α = 2 * m) (isRed : Finset α → Prop) [DecidablePred isRed]
    (a : α) :
    let Msets := (Finset.univ : Finset α).powersetCard m
    (Msets.filter fun A ↦ isRed A ∧ a ∈ A).card +
        (Msets.filter fun A ↦ ¬ isRed A ∧ a ∈ A).card =
      Nat.choose (2 * m - 1) m := by
  intro Msets
  have h1 : (Msets.filter fun A ↦ isRed A ∧ a ∈ A).card =
      ((Msets.filter fun A ↦ a ∈ A).filter fun A ↦ isRed A).card := by
    congr 1; ext A; simp only [Finset.mem_filter]; tauto
  have h2 : (Msets.filter fun A ↦ ¬ isRed A ∧ a ∈ A).card =
      ((Msets.filter fun A ↦ a ∈ A).filter fun A ↦ ¬ isRed A).card := by
    congr 1; ext A; simp only [Finset.mem_filter]; tauto
  rw [h1, h2, Finset.card_filter_add_card_filter_not]
  have hbij : (Msets.filter fun A ↦ a ∈ A).card =
      ((Finset.univ.erase a).powersetCard (m - 1)).card := by
    refine Finset.card_bij (fun A _ ↦ A.erase a) ?_ ?_ ?_
    · intro A hA
      have hmA := Finset.mem_filter.mp hA
      have hAm := (Finset.mem_powersetCard.mp hmA.1).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ (Finset.subset_univ _),
        by rw [Finset.card_erase_of_mem hmA.2, hAm]⟩
    · intro A₁ hA₁ A₂ hA₂ hEq
      have h1a := (Finset.mem_filter.mp hA₁).2
      have h2a := (Finset.mem_filter.mp hA₂).2
      rw [← Finset.insert_erase h1a, ← Finset.insert_erase h2a, hEq]
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have haS : a ∉ S := fun h ↦ (Finset.mem_erase.mp (hS.1 h)).1 rfl
      refine ⟨insert a S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem haS, hS.2]; omega⟩,
        Finset.mem_insert_self _ _⟩, Finset.erase_insert haS⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, hcard]
  exact Nat.choose_symm_of_eq_add (by omega : 2 * m - 1 = (m - 1) + m)

/-- When `m = 2 ^ k` (`1 ≤ m`), `R(a) + B(a)` is odd for every `a : α` (`main.tex:183`). -/
theorem odd_red_add_blue_of_pow2 {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (hpow : ∃ k : ℕ, m = 2 ^ k) (hcard : Fintype.card α = 2 * m)
    (isRed : Finset α → Prop) [DecidablePred isRed] (a : α) :
    let Msets := (Finset.univ : Finset α).powersetCard m
    Odd ((Msets.filter fun A ↦ isRed A ∧ a ∈ A).card +
      (Msets.filter fun A ↦ ¬ isRed A ∧ a ∈ A).card) := by
  intro Msets
  dsimp only [Msets]
  rw [red_add_blue_eq_choose hm hcard]
  obtain ⟨k, rfl⟩ := hpow
  have h2m : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
  have hmul := two_mul_choose_pred_half (even_two_mul (2 ^ k)) (by omega)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hmul
  have h := (odd_choose_half_div_two_iff (even_two_mul (2 ^ k)) (by omega)).mpr ⟨k + 1, h2m⟩
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), ← hmul,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
  exact h

/-- When `m ≥ 2` is even (in particular a power of `2`), `(R(a) - B(a) : ℤ)` is congruent modulo
`4` across all `a : α` (`main.tex:183`). -/
theorem red_sub_blue_modEq_four_of_pow2 {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 2 ≤ m) (hpow : ∃ k : ℕ, m = 2 ^ k) (hcard : Fintype.card α = 2 * m)
    (isRed : Finset α → Prop) [DecidablePred isRed]
    (hcomp : ∀ A ∈ (Finset.univ : Finset α).powersetCard m,
      isRed (Finset.univ \ A) ↔ ¬ isRed A)
    (a b : α) :
    let Msets := (Finset.univ : Finset α).powersetCard m
    ((Msets.filter fun A ↦ isRed A ∧ a ∈ A).card : ℤ) -
        ((Msets.filter fun A ↦ ¬ isRed A ∧ a ∈ A).card : ℤ) ≡
      ((Msets.filter fun A ↦ isRed A ∧ b ∈ A).card : ℤ) -
        ((Msets.filter fun A ↦ ¬ isRed A ∧ b ∈ A).card : ℤ) [ZMOD 4] := by
  classical
  intro Msets
  by_cases hab : a = b
  · subst hab; rfl
  let s : Finset α → ℤ := fun A ↦ if isRed A then 1 else -1
  have hdiff_id : ∀ x : α,
      ((Msets.filter fun A ↦ isRed A ∧ x ∈ A).card : ℤ) -
        ((Msets.filter fun A ↦ ¬ isRed A ∧ x ∈ A).card : ℤ) =
      ∑ A ∈ Msets, (if x ∈ A then s A else 0) := fun x ↦ by
    have hR : (Msets.filter fun A ↦ isRed A ∧ x ∈ A).card =
        (Msets.filter fun A ↦ x ∈ A ∧ isRed A).card := by
      congr 1; ext A; simp only [Finset.mem_filter]; tauto
    have hB : (Msets.filter fun A ↦ ¬ isRed A ∧ x ∈ A).card =
        (Msets.filter fun A ↦ x ∈ A ∧ ¬ isRed A).card := by
      congr 1; ext A; simp only [Finset.mem_filter]; tauto
    rw [hR, hB]
    have hite : ∀ A ∈ Msets, (if x ∈ A then s A else 0) =
        (if x ∈ A ∧ isRed A then (1 : ℤ) else 0) -
        (if x ∈ A ∧ ¬ isRed A then (1 : ℤ) else 0) := fun A _ ↦ by
      dsimp only [s]; by_cases hx : x ∈ A <;> by_cases hr : isRed A <;> simp [hx, hr]
    rw [Finset.sum_congr rfl hite, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  rw [hdiff_id a, hdiff_id b, Int.modEq_comm, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  let P_a := Msets.filter fun A ↦ a ∈ A ∧ b ∉ A
  let P_b := Msets.filter fun A ↦ a ∉ A ∧ b ∈ A
  have hsub_zero : ∀ A ∈ Msets, A ∉ P_a → A ∉ P_b →
      (if a ∈ A then s A else 0) - (if b ∈ A then s A else 0) = 0 := fun A hA hna hnb ↦ by
    simp only [P_a, P_b, Finset.mem_filter, hA, true_and, not_and, not_not] at hna hnb
    by_cases ha : a ∈ A
    · simp [ha, hna ha]
    · by_cases hb : b ∈ A
      · exfalso; exact (hnb ha) hb
      · simp [ha, hb]
  have hPdisj : Disjoint P_a P_b := Finset.disjoint_left.mpr fun A h1 h2 ↦
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hsum_PaPb :
      ∑ A ∈ Msets, ((if a ∈ A then s A else 0) - (if b ∈ A then s A else 0)) =
      ∑ A ∈ P_a ∪ P_b, ((if a ∈ A then s A else 0) - (if b ∈ A then s A else 0)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Msets (fun A ↦ A ∈ P_a ∪ P_b)]
    have h0 : ∑ A ∈ Msets.filter (fun A ↦ A ∉ P_a ∪ P_b),
        ((if a ∈ A then s A else 0) - (if b ∈ A then s A else 0)) = 0 :=
      Finset.sum_eq_zero fun A hA ↦ by
        have hm := Finset.mem_filter.mp hA
        have hnot := Finset.mem_union.not.mp hm.2
        exact hsub_zero A hm.1 (not_or.mp hnot).1 (not_or.mp hnot).2
    rw [h0, add_zero]
    congr 1; ext A; simp only [Finset.mem_filter, Finset.mem_union, P_a, P_b]; tauto
  have hPb_bij : ∑ A ∈ P_b, ((if a ∈ A then s A else 0) - (if b ∈ A then s A else 0)) =
      ∑ A ∈ P_a, s A := by
    refine Finset.sum_bij (fun A _ ↦ Finset.univ \ A) ?_ ?_ ?_ ?_
    · intro A hA
      have hm := Finset.mem_filter.mp hA
      have hAm := (Finset.mem_powersetCard.mp hm.1).2
      have hAc : (Finset.univ \ A).card = m := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hAm]
        omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, by simp [hm.2]⟩
    · intro A₁ _ A₂ _ hEq
      have := congrArg (fun S ↦ Finset.univ \ S) hEq
      simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
    · intro A hA
      have hm := Finset.mem_filter.mp hA
      have hAm := (Finset.mem_powersetCard.mp hm.1).2
      have hAc : (Finset.univ \ A).card = m := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hAm]
        omega
      exact ⟨Finset.univ \ A, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, by simp [hm.2]⟩,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)⟩
    · intro A hA
      have hm := Finset.mem_filter.mp hA
      have hcomp_c := hcomp (Finset.univ \ A) (by
        have hAm := (Finset.mem_powersetCard.mp hm.1).2
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hAm]
          omega⟩)
      rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at hcomp_c
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm.2.1,
        ite_eq_left_iff.mpr fun h ↦ absurd hm.2.2 h, zero_sub]
      dsimp only [s]
      by_cases hred : isRed (Finset.univ \ A)
      · have hrA : ¬ isRed A := fun hr ↦ (hcomp_c.mp hr) hred
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrA,
          ite_eq_left_iff.mpr fun h ↦ absurd hred h]
        norm_num
      · have hrA : isRed A := not_not.mp fun hr ↦ hred (not_not.mp (mt hcomp_c.mpr hr))
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hrA h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hred]
  have hPa_sum : ∑ A ∈ P_a, ((if a ∈ A then s A else 0) - (if b ∈ A then s A else 0)) =
      ∑ A ∈ P_a, s A := Finset.sum_congr rfl fun A hA ↦ by
    have hm := (Finset.mem_filter.mp hA).2
    simp [hm.1, hm.2]
  have hPa_card : P_a.card = Nat.choose (2 * m - 2) (m - 1) := by
    have hbij : P_a.card = (((Finset.univ.erase b).erase a).powersetCard (m - 1)).card := by
      refine Finset.card_bij (fun A _ ↦ A.erase a) ?_ ?_ ?_
      · intro A hA
        have hm := Finset.mem_filter.mp hA
        have hAm := (Finset.mem_powersetCard.mp hm.1).2
        refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
          by rw [Finset.card_erase_of_mem hm.2.1, hAm]⟩
        have hne_a : x ≠ a := (Finset.mem_erase.mp hx).1
        have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
        have hne_b : x ≠ b := fun h ↦ hm.2.2 (h ▸ hxA)
        exact Finset.mem_erase.mpr ⟨hne_a, Finset.mem_erase.mpr ⟨hne_b, Finset.mem_univ _⟩⟩
      · intro A₁ hA₁ A₂ hA₂ hEq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hA₁).2.1,
          ← Finset.insert_erase (Finset.mem_filter.mp hA₂).2.1, hEq]
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        have haS : a ∉ S := fun h ↦ (Finset.mem_erase.mp (hS.1 h)).1 rfl
        have hbS : b ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hS.1 h)).2).1 rfl
        refine ⟨insert a S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem haS, hS.2]; omega⟩,
          Finset.mem_insert_self _ _, fun h ↦ by
            rcases Finset.mem_insert.mp h with rfl | hmem
            · exact hab rfl
            · exact hbS hmem⟩, Finset.erase_insert haS⟩
    rw [hbij, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard,
      show 2 * m - 1 - 1 = 2 * m - 2 by omega]
  have heven_m : Even m := by
    obtain ⟨k, rfl⟩ := hpow
    rcases k with _ | k
    · simp at hm
    · rw [pow_succ']; exact even_two_mul _
  have hdvd_choose : m ∣ Nat.choose (2 * m - 2) (m - 1) := by
    have h := half_dvd_choose_sub_two (even_two_mul m) (by omega)
    simpa [Nat.mul_div_cancel_left m (by decide : 0 < 2)] using h
  have heven_Pa : Even P_a.card := by
    rw [hPa_card]
    exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp heven_m).trans hdvd_choose)
  rw [hsum_PaPb, Finset.sum_union hPdisj, hPa_sum, hPb_bij, ← two_nsmul]
  have hmod2 : ∀ A ∈ P_a, (4 : ℤ) ∣ 2 * s A - 2 := fun A _ ↦ by
    dsimp only [s]; split_ifs <;> [exact ⟨0, by norm_num⟩; exact ⟨-1, by norm_num⟩]
  have hdvd_diff : (4 : ℤ) ∣ ∑ A ∈ P_a, (2 * s A - 2) := Finset.dvd_sum hmod2
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hdvd_diff
  obtain ⟨r, hr⟩ := heven_Pa
  have h2Pa : (4 : ℤ) ∣ (P_a.card : ℤ) * 2 :=
    ⟨(r : ℤ), by exact_mod_cast (by omega : P_a.card * 2 = 4 * r)⟩
  have hmain := dvd_add hdvd_diff h2Pa
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]
  simpa only [sub_add_cancel] using hmain

/-- When `m = 2 ^ k` (`2 ≤ m`), no complementary-anticoloured Red/Blue colouring can achieve
`\|R(a) - B(a)\| < 3` at every point `a : α`: some point satisfies `3 ≤ \|R(a) - B(a)\|`. -/
theorem exists_three_le_abs_red_sub_blue_of_pow2 {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 2 ≤ m) (hpow : ∃ k : ℕ, m = 2 ^ k) (hcard : Fintype.card α = 2 * m)
    (isRed : Finset α → Prop) [DecidablePred isRed]
    (hcomp : ∀ A ∈ (Finset.univ : Finset α).powersetCard m,
      isRed (Finset.univ \ A) ↔ ¬ isRed A) :
    let Msets := (Finset.univ : Finset α).powersetCard m
    ∃ a : α, (3 : ℤ) ≤
      |((Msets.filter fun A ↦ isRed A ∧ a ∈ A).card : ℤ) -
        ((Msets.filter fun A ↦ ¬ isRed A ∧ a ∈ A).card : ℤ)| := by
  intro Msets
  by_contra hall
  push Not at hall
  let d : α → ℤ := fun a ↦
    ((Msets.filter fun A ↦ isRed A ∧ a ∈ A).card : ℤ) -
      ((Msets.filter fun A ↦ ¬ isRed A ∧ a ∈ A).card : ℤ)
  have hodd : ∀ a : α, Odd (d a) := fun a ↦ by
    obtain ⟨r, hr⟩ := odd_red_add_blue_of_pow2 (by omega) hpow hcard isRed a
    refine ⟨r - ((Msets.filter fun A ↦ ¬ isRed A ∧ a ∈ A).card : ℤ), ?_⟩
    dsimp only [Msets, d] at ⊢; omega
  have h1m1 : ∀ a : α, d a = 1 ∨ d a = -1 := fun a ↦ by
    obtain ⟨r, hr⟩ := hodd a
    have ha := hall a
    have hbounds := abs_lt.mp ha
    change -3 < d a ∧ d a < 3 at hbounds
    omega
  have ha₀ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a₀⟩ := ha₀
  have hconst : ∀ a : α, d a = d a₀ := fun a ↦ by
    have hmod := red_sub_blue_modEq_four_of_pow2 hm hpow hcard isRed hcomp a a₀
    change d a ≡ d a₀ [ZMOD 4] at hmod
    rcases h1m1 a with h1 | h1 <;> rcases h1m1 a₀ with h2 | h2
    · exact h1.trans h2.symm
    · rw [h1, h2] at hmod; exfalso; revert hmod; decide
    · rw [h1, h2] at hmod; exfalso; revert hmod; decide
    · exact h1.trans h2.symm
  have hsum0 : ∑ a : α, d a = 0 := by
    have hs := sum_red_eq_sum_blue hcard isRed hcomp
    have hsz : (∑ a : α, ((Msets.filter fun A ↦ isRed A ∧ a ∈ A).card : ℤ)) =
        ∑ a : α, ((Msets.filter fun A ↦ ¬ isRed A ∧ a ∈ A).card : ℤ) := by exact_mod_cast hs
    simp only [d, Finset.sum_sub_distrib, hsz, sub_self]
  have hsum_nz : ∑ a : α, d a = (Fintype.card α : ℤ) * d a₀ := by
    rw [Finset.sum_congr rfl fun a _ ↦ hconst a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum0, hcard] at hsum_nz
  rcases h1m1 a₀ with h1 | h1 <;> rw [h1] at hsum_nz <;> omega

/-- Strong L1 optimality remark (`main.tex:183`): when `m = 2 ^ k` (`2 ≤ m`), every complementary
Red/Blue colouring satisfies `3 * m ≤ ∑ a, |R(a) - B(a)|`, matching the `m/2` threes and `3m/2`
ones in Theorem `th:comb`. -/
theorem three_mul_le_sum_abs_red_sub_blue_of_pow2 {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 2 ≤ m) (hpow : ∃ k : ℕ, m = 2 ^ k) (hcard : Fintype.card α = 2 * m)
    (isRed : Finset α → Prop) [DecidablePred isRed]
    (hcomp : ∀ A ∈ (Finset.univ : Finset α).powersetCard m,
      isRed (Finset.univ \ A) ↔ ¬ isRed A) :
    let Msets := (Finset.univ : Finset α).powersetCard m
    3 * (m : ℤ) ≤ ∑ a : α,
      |((Msets.filter fun A ↦ isRed A ∧ a ∈ A).card : ℤ) -
        ((Msets.filter fun A ↦ ¬ isRed A ∧ a ∈ A).card : ℤ)| := by
  intro Msets
  let d : α → ℤ := fun a ↦
    ((Msets.filter fun A ↦ isRed A ∧ a ∈ A).card : ℤ) -
      ((Msets.filter fun A ↦ ¬ isRed A ∧ a ∈ A).card : ℤ)
  change 3 * (m : ℤ) ≤ ∑ a : α, |d a|
  have hodd : ∀ a : α, Odd (d a) := fun a ↦ by
    obtain ⟨r, hr⟩ := odd_red_add_blue_of_pow2 (by omega) hpow hcard isRed a
    refine ⟨r - ((Msets.filter fun A ↦ ¬ isRed A ∧ a ∈ A).card : ℤ), ?_⟩
    dsimp only [Msets, d]; omega
  have hsum0 : ∑ a : α, d a = 0 := by
    have hs := sum_red_eq_sum_blue hcard isRed hcomp
    have hsz : (∑ a : α, ((Msets.filter fun A ↦ isRed A ∧ a ∈ A).card : ℤ)) =
        ∑ a : α, ((Msets.filter fun A ↦ ¬ isRed A ∧ a ∈ A).card : ℤ) := by exact_mod_cast hs
    simp only [d, Finset.sum_sub_distrib, hsz, sub_self]
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  have hne0 : ∀ a : α, d a ≠ 0 := fun a h0 ↦ by
    obtain ⟨r, hr⟩ := hodd a; omega
  have hsplit : ∑ a : α, |d a| =
      ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < d a), d a +
        ∑ a ∈ Finset.univ.filter (fun a ↦ d a < 0), (-d a) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) (fun a ↦ 0 < d a)
      (fun a ↦ |d a|)]
    congr 1
    · exact Finset.sum_congr rfl fun a ha ↦ abs_of_pos (Finset.mem_filter.mp ha).2
    · rw [show Finset.univ.filter (fun a ↦ ¬ 0 < d a) = Finset.univ.filter (fun a ↦ d a < 0) by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hne0 a), fun h ↦ not_lt.mpr h.le⟩]
      exact Finset.sum_congr rfl fun a ha ↦ abs_of_neg (Finset.mem_filter.mp ha).2
  have hsum_eq : ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < d a), d a =
      ∑ a ∈ Finset.univ.filter (fun a ↦ d a < 0), (-d a) := by
    have hs := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) (fun a ↦ 0 < d a) d
    rw [hsum0, show Finset.univ.filter (fun a ↦ ¬ 0 < d a) =
      Finset.univ.filter (fun a ↦ d a < 0) by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hne0 a), fun h ↦ not_lt.mpr h.le⟩] at hs
    have hneg : ∑ x ∈ Finset.univ.filter (fun a ↦ d a < 0), -d x =
        -∑ x ∈ Finset.univ.filter (fun a ↦ d a < 0), d x := by rw [Finset.sum_neg_distrib]
    linarith
  have htot_card : (Finset.univ.filter (fun a ↦ 0 < d a)).card +
      (Finset.univ.filter (fun a ↦ d a < 0)).card = 2 * m := by
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (p := fun a ↦ 0 < d a)
    rw [Finset.card_univ, hcard, show Finset.univ.filter (fun a ↦ ¬ 0 < d a) =
      Finset.univ.filter (fun a ↦ d a < 0) by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hne0 a), fun h ↦ not_lt.mpr h.le⟩] at hc
    exact hc
  have hmod1 : d a₀ % 4 = 1 ∨ d a₀ % 4 = 3 := by
    obtain ⟨r, hr⟩ := hodd a₀; omega
  rcases hmod1 with hm1 | hm3
  · have hpos_ge1 : ((Finset.univ.filter (fun a ↦ 0 < d a)).card : ℤ) ≤
        ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < d a), d a := by
      calc ((Finset.univ.filter (fun a ↦ 0 < d a)).card : ℤ)
          = ∑ _a ∈ Finset.univ.filter (fun a ↦ 0 < d a), (1 : ℤ) := by simp
        _ ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < d a), d a :=
            Finset.sum_le_sum fun a ha ↦ (Finset.mem_filter.mp ha).2
    have hneg_ge3 : 3 * ((Finset.univ.filter (fun a ↦ d a < 0)).card : ℤ) ≤
        ∑ a ∈ Finset.univ.filter (fun a ↦ d a < 0), (-d a) := by
      calc 3 * ((Finset.univ.filter (fun a ↦ d a < 0)).card : ℤ)
          = ∑ _a ∈ Finset.univ.filter (fun a ↦ d a < 0), (3 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ d a < 0), (-d a) :=
            Finset.sum_le_sum fun a ha ↦ by
              have hmod := red_sub_blue_modEq_four_of_pow2 hm hpow hcard isRed hcomp a a₀
              dsimp only at hmod
              have hm_a : d a % 4 = 1 := by
                have := Int.ModEq.eq hmod; change d a % 4 = d a₀ % 4 at this; omega
              have hlt := (Finset.mem_filter.mp ha).2
              omega
    have hcard_z : ((Finset.univ.filter (fun a ↦ 0 < d a)).card : ℤ) +
        ((Finset.univ.filter (fun a ↦ d a < 0)).card : ℤ) = 2 * (m : ℤ) := by
      exact_mod_cast htot_card
    linarith
  · have hpos_ge3 : 3 * ((Finset.univ.filter (fun a ↦ 0 < d a)).card : ℤ) ≤
        ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < d a), d a := by
      calc 3 * ((Finset.univ.filter (fun a ↦ 0 < d a)).card : ℤ)
          = ∑ _a ∈ Finset.univ.filter (fun a ↦ 0 < d a), (3 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < d a), d a :=
            Finset.sum_le_sum fun a ha ↦ by
              have hmod := red_sub_blue_modEq_four_of_pow2 hm hpow hcard isRed hcomp a a₀
              dsimp only at hmod
              have hm_a : d a % 4 = 3 := by
                have := Int.ModEq.eq hmod; change d a % 4 = d a₀ % 4 at this; omega
              have hgt := (Finset.mem_filter.mp ha).2
              omega
    have hneg_ge1 : ((Finset.univ.filter (fun a ↦ d a < 0)).card : ℤ) ≤
        ∑ a ∈ Finset.univ.filter (fun a ↦ d a < 0), (-d a) := by
      calc ((Finset.univ.filter (fun a ↦ d a < 0)).card : ℤ)
          = ∑ _a ∈ Finset.univ.filter (fun a ↦ d a < 0), (1 : ℤ) := by simp
        _ ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ d a < 0), (-d a) :=
            Finset.sum_le_sum fun a ha ↦ by have hlt := (Finset.mem_filter.mp ha).2; omega
    have hcard_z : ((Finset.univ.filter (fun a ↦ 0 < d a)).card : ℤ) +
        ((Finset.univ.filter (fun a ↦ d a < 0)).card : ℤ) = 2 * (m : ℤ) := by
      exact_mod_cast htot_card
    linarith

end OptimalityRemark

end Papers.arxiv_2512_03273
