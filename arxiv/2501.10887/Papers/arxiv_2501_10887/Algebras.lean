module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Zahari Abdou, Bouzid Mosbahi,
   "Computational Methods for Biderivations of 4-dimensional nilpotent complex leibniz
   algebras", arXiv:2501.10887, https://arxiv.org/abs/2501.10887. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.StructureConstants
public import Mathlib.Basic.Complex.Basic

/-!
# 4-Dimensional Nilpotent Complex Right Leibniz Algebras

Genuine `LinearMap.BilinLie` carriers, standard coordinate bases, structure-constant tables,
right Leibniz algebra instances, nilpotency proofs, exact nilpotency classes, and non-Lie
witnesses for all 21 non-Lie families `L₁`–`L₂₁` of 4-dimensional nilpotent complex right
Leibniz algebras together with the 4-dimensional abelian algebra `AbelianFour`.

## Main declarations

- `eVec`, `eVec_apply`: standard coordinate vector helper on `Fin 4`.
- `Alg4`, `basis4`, `basis4_apply`,
  `basis4_repr_apply`, `structureConstant_basis4`,
  `finiteDimensional_alg4`, `finrank_alg4`,
  `lie_basis4_eq_sum`: canonical 4-dimensional bilinear carrier and basis API.
- `gamma1`–`gamma21`, `gammaAbelian`,
  `gamma1_apply`–`gamma21_apply`, `gammaAbelian_apply`:
  structure-constant tables for `L₁`–`L₂₁` and the abelian 4-dimensional algebra.
- `L1`–`L21`, `AbelianFour`, and their
  `LinearMap.IsRightLeibnizBilin` instances.
- `isNilpotent_L1`–`isNilpotent_L21`,
  `isNilpotent_abelianFour`,
  `nilpotencyClass_L1`–`nilpotencyClass_L21`,
  `nilpotencyClass_abelianFour`,
  `not_isAbelian_L1`–`not_isAbelian_L21`,
  `exists_lie_self_ne_zero_L1`–`exists_lie_self_ne_zero_L21`,
  `isAbelian_abelianFour`: nilpotency, exact nilpotency classes, and non-Lie
  witnesses.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 144–325): right Leibniz
  algebra preliminaries (`RightLeibnizRing`, `RightLeibnizAlgebra`,
  `RightLeibnizAlgebra.IsNilpotent`) and the 21 representative multiplication tables `L₁`–`L₂₁`
  (`L1`–`L21`).

## Formalization notes

- Statement discrepancy in `main.tex` (arXiv:2501.10887, lines
  211–325): the classification theorem is stated for all 4-dimensional complex nilpotent Leibniz
  algebras, whereas all 21 listed representatives `L₁`–`L₂₁` are non-Lie
  (`exists_lie_self_ne_zero_L1`–`exists_lie_self_ne_zero_L21`). Consequently, 4-dimensional
  nilpotent complex Lie algebras such as `AbelianFour` (which is a nilpotent right Leibniz algebra
  of class `1` via `isAbelian_abelianFour`, `isNilpotent_abelianFour`, and
  `nilpotencyClass_abelianFour`) are omitted from the list.
- Minor source presentation notes in `main.tex`: lines 222 and 232
  have bracket delimiter typos in the TeX rules for `L₂` and `L₄(α)`, and `L₂₀(α)` restricts to
  `α ≠ 1` in the paper (enforced directly in `gamma20`, `L20`, `gamma20_apply`, and all `L₂₀(α)`
  theorems).
-/

public section

namespace Papers.arxiv_2501_10887

/-! ### Canonical 4-dimensional carrier and basis API -/

/-- Standard coordinate vector `c • e_k` on `Fin 4 → ℂ`. -/
@[expose] def eVec (k : Fin 4) (c : ℂ) (s : Fin 4) : ℂ := if s = k then c else 0

@[simp] theorem eVec_apply (k : Fin 4) (c : ℂ) (s : Fin 4) :
    eVec k c s = if s = k then c else 0 := rfl

/-- Canonical 4-dimensional complex bilinear algebra carrier determined by structure constants
`γ : Fin 4 → Fin 4 → Fin 4 → ℂ`. -/
abbrev Alg4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) : Type :=
  LinearMap.BilinLie (LinearMap.rightLeibnizTableBracket γ)

/-- Standard 4-element `ℂ`-basis `{e₁, e₂, e₃, e₄}` of `Alg4 γ`, indexed by `Fin 4`. -/
noncomputable def basis4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) : Module.Basis (Fin 4) ℂ (Alg4 γ) :=
  LinearMap.BilinLie.basis (LinearMap.rightLeibnizTableBracket γ) (Pi.basisFun ℂ (Fin 4))

@[simp] theorem basis4_apply (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (i : Fin 4) :
    basis4 γ i = LinearMap.toBilinLie (LinearMap.rightLeibnizTableBracket γ) (Pi.single i 1) := by
  simp [basis4]

@[simp] theorem basis4_repr_apply (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (x : Alg4 γ) (i : Fin 4) :
    (basis4 γ).repr x i = x.val i := by
  simp [basis4]

@[simp] theorem structureConstant_basis4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] (i j k : Fin 4) :
    RightLeibnizAlgebra.structureConstant (basis4 γ) i j k = γ i j k := by
  simp [basis4]

/-- `Alg4 γ` is nontrivial for every structure-constant tensor `γ`. -/
scoped instance instNontrivialAlg4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) : Nontrivial (Alg4 γ) :=
  ⟨⟨basis4 γ 0, 0, fun h ↦ by
    have h0 := congrArg (fun z : Alg4 γ ↦ z.val 0) h
    simp at h0⟩⟩

/-- Every `Alg4 γ` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_alg4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) : FiniteDimensional ℂ (Alg4 γ) :=
  Module.Finite.of_basis (basis4 γ)

/-- Every `Alg4 γ` has complex dimension `4`. -/
theorem finrank_alg4 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) : Module.finrank ℂ (Alg4 γ) = 4 := by
  rw [LinearMap.BilinLie.finrank_eq, Module.finrank_fin_fun]

/-- Basis bracket expansion `⁅basis4 γ i, basis4 γ j⁆ = ∑ k, γ i j k • basis4 γ k`. -/
theorem lie_basis4_eq_sum (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (i j : Fin 4) :
    ⁅basis4 γ i, basis4 γ j⁆ = ∑ k, γ i j k • basis4 γ k := by
  apply (LinearMap.ofBilinLie (LinearMap.rightLeibnizTableBracket γ)).injective
  ext s
  simp [Finset.sum_apply, Pi.single_apply]

/-! ### Private verification and lower-central-series filtration helpers -/

private lemma isRightLeibnizBilin_of_col0 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    (h0 : ∀ a b : Fin 4, γ a b 0 = 0)
    (hcol : ∀ a b s : Fin 4, b ≠ 0 → γ a b s = 0) :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ) := by
  rw [LinearMap.isRightLeibnizBilin_tableBracket_iff]
  intro i j k s
  have hlhs : ∀ m : Fin 4, γ j k m * γ i m s = 0 := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp [h0]
    · simp [hcol i m s hm]
  simp only [hlhs, Finset.sum_const_zero]
  by_cases hj : j = 0
  · subst hj
    by_cases hk : k = 0
    · subst hk; simp
    · have ht1 : ∀ m : Fin 4, γ i 0 m * γ m k s = 0 := fun m ↦ by simp [hcol m k s hk]
      have ht2 : ∀ m : Fin 4, γ i k m * γ m 0 s = 0 := fun m ↦ by simp [hcol i k m hk]
      simp [ht1, ht2]
  · have ht1 : ∀ m : Fin 4, γ i j m * γ m k s = 0 := fun m ↦ by simp [hcol i j m hj]
    have ht2 : ∀ m : Fin 4, γ i k m * γ m j s = 0 := fun m ↦ by simp [hcol m j s hj]
    simp [ht1, ht2]

private lemma isRightLeibnizBilin_of_step3_col0 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    (hout : ∀ a b m : Fin 4, m.val < 2 → γ a b m = 0)
    (h3 : ∀ a b : Fin 4, γ a 3 b = 0 ∧ γ 3 a b = 0)
    (h2r : ∀ a b : Fin 4, γ a 2 b = 0)
    (hm2 : ∀ a b : Fin 4, b ≠ 0 → γ a b 2 = 0)
    (hl2 : ∀ b s : Fin 4, b ≠ 0 → γ 2 b s = 0) :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ) := by
  rw [LinearMap.isRightLeibnizBilin_tableBracket_iff]
  intro i j k s
  have hlhs : ∀ m : Fin 4, γ j k m * γ i m s = 0 := fun m ↦ by
    fin_cases m
    · simp [hout j k 0 (by decide)]
    · simp [hout j k 1 (by decide)]
    · simp [h2r i s]
    · simp [(h3 i s).1]
  have hsum : ∀ x y z : Fin 4, (∑ m : Fin 4, γ x y m * γ m z s) = γ x y 2 * γ 2 z s := by
    intro x y z
    rw [Fin.sum_univ_four]
    simp [hout x y 0 (by decide), hout x y 1 (by decide), (h3 z s).2]
  simp only [hlhs, Finset.sum_const_zero, hsum]
  by_cases hj : j = 0
  · subst hj
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hm2 i k hk, hl2 k s hk]
  · simp [hm2 i j hj, hl2 j s hj]

private lemma isRightLeibnizBilin_of_7_to_10 (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    (hout : ∀ a b m : Fin 4, m.val < 2 → γ a b m = 0)
    (h3 : ∀ a b : Fin 4, γ a 3 b = 0 ∧ γ 3 a b = 0)
    (hm2 : ∀ a b : Fin 4,
      γ a b 2 = if a = 0 ∧ b = 1 then -1 else if a = 1 ∧ b = 0 then 1 else 0)
    (hr2 : ∀ a s : Fin 4, γ a 2 s = if a = 0 ∧ s = 3 then -1 else 0)
    (hl2 : ∀ b s : Fin 4, γ 2 b s = if b = 0 ∧ s = 3 then 1 else 0) :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ) := by
  rw [LinearMap.isRightLeibnizBilin_tableBracket_iff]
  intro i j k s
  have hsumL : (∑ m : Fin 4, γ j k m * γ i m s) = γ j k 2 * γ i 2 s := by
    rw [Fin.sum_univ_four]
    simp [hout j k 0 (by decide), hout j k 1 (by decide), (h3 i s).1]
  have hsumR : ∀ x y z : Fin 4, (∑ m : Fin 4, γ x y m * γ m z s) = γ x y 2 * γ 2 z s := by
    intro x y z
    rw [Fin.sum_univ_four]
    simp [hout x y 0 (by decide), hout x y 1 (by decide), (h3 z s).2]
  rw [hsumL, hsumR i j k, hsumR i k j, hm2 j k, hm2 i j, hm2 i k, hr2 i s, hl2 k s, hl2 j s]
  by_cases hs : s = 3
  · subst hs
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  · simp [hs]

private lemma isRightLeibnizBilin_of_threshold (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (k : ℕ)
    (hout : ∀ a b m : Fin 4, m.val < k → γ a b m = 0)
    (hcent : ∀ a b m : Fin 4, k ≤ m.val → γ a m b = 0 ∧ γ m a b = 0) :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ) := by
  rw [LinearMap.isRightLeibnizBilin_tableBracket_iff]
  intro i j k' s
  have hterm : ∀ a b c d m : Fin 4, γ a b m * γ c m d = 0 ∧ γ a b m * γ m c d = 0 := by
    intro a b c d m
    rcases Nat.lt_or_ge m.val k with hm | hm
    · simp [hout a b m hm]
    · obtain ⟨hr, hl⟩ := hcent c d m hm
      simp [hr, hl]
  simp [hterm]

private def supportSubmodule (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (k : ℕ) : Submodule ℂ (Alg4 γ) where
  carrier := {x : Alg4 γ | ∀ s : Fin 4, s.val < k → x.val s = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb s hs := by simp [ha s hs, hb s hs]
  smul_mem' r x hx s hs := by simp [hx s hs]

private lemma supportSubmodule_four_eq_bot (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    supportSubmodule γ 4 = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ by ext s; exact hx s s.isLt

private lemma bracketSubmodule_support_le (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] (a b : ℕ)
    (h : ∀ i j s : Fin 4, a ≤ i.val → s.val < b → γ i j s = 0) :
    RightLeibnizAlgebra.bracketSubmodule ℂ (Alg4 γ) (supportSubmodule γ a) ⊤ ≤
      supportSubmodule γ b := by
  rw [RightLeibnizAlgebra.bracketSubmodule_le_iff]
  intro u hu v _ s hs
  change ⁅u, v⁆.val s = 0
  simp only [LinearMap.BilinLie.lie_val, LinearMap.rightLeibnizTableBracket_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rcases Nat.lt_or_ge i.val a with hi | hi
  · simp [show u.val i = 0 from hu i hi]
  · simp [h i j s hi hs]

private lemma lowerCentralSeries_one_le_support (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] (b : ℕ)
    (h : ∀ i j s : Fin 4, s.val < b → γ i j s = 0) :
    RightLeibnizAlgebra.lowerCentralSeries ℂ (Alg4 γ) 1 ≤ supportSubmodule γ b := by
  have h0 : RightLeibnizAlgebra.lowerCentralSeries ℂ (Alg4 γ) 0 ≤ supportSubmodule γ 0 :=
    fun _ _ _ hs ↦ absurd hs (Nat.not_lt_zero _)
  exact (RightLeibnizAlgebra.bracketSubmodule_mono h0 le_rfl).trans
    (bracketSubmodule_support_le γ 0 b fun i j s _ hs ↦ h i j s hs)

private lemma lowerCentralSeries_succ_le_support (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] {n a b : ℕ}
    (hn : RightLeibnizAlgebra.lowerCentralSeries ℂ (Alg4 γ) n ≤ supportSubmodule γ a)
    (h : ∀ i j s : Fin 4, a ≤ i.val → s.val < b → γ i j s = 0) :
    RightLeibnizAlgebra.lowerCentralSeries ℂ (Alg4 γ) (n + 1) ≤ supportSubmodule γ b :=
  (RightLeibnizAlgebra.bracketSubmodule_mono hn le_rfl).trans (bracketSubmodule_support_le γ a b h)

private lemma exists_lie_self_ne_zero_basis (γ : Fin 4 → Fin 4 → Fin 4 → ℂ) (i s : Fin 4)
    (h : γ i i s ≠ 0) : ∃ x : Alg4 γ, ⁅x, x⁆ ≠ 0 :=
  ⟨basis4 γ i, fun hx ↦ h (by simpa using congrArg (fun z : Alg4 γ ↦ z.val s) hx)⟩

private lemma exists_lie_self_ne_zero_add_basis (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] (i j s : Fin 4)
    (h : γ i i s + γ i j s + γ j i s + γ j j s ≠ 0) : ∃ x : Alg4 γ, ⁅x, x⁆ ≠ 0 := by
  refine ⟨basis4 γ i + basis4 γ j, fun hx ↦ h ?_⟩
  have hval := congrArg (fun z : Alg4 γ ↦ z.val s) hx
  simp only [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, LinearMap.BilinLie.add_val,
    LinearMap.BilinLie.lie_val, basis4_apply, LinearMap.toBilinLie_val,
    LinearMap.rightLeibnizTableBracket_single_single, LinearMap.BilinLie.zero_val,
    Pi.add_apply, Pi.zero_apply] at hval
  simpa [add_assoc, add_left_comm] using hval

private lemma not_isAbelian_of_exists_lie_self_ne_zero (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)]
    (h : ∃ x : Alg4 γ, ⁅x, x⁆ ≠ 0) : ¬ RightLeibnizAlgebra.IsAbelian ℂ (Alg4 γ) := by
  intro hab
  obtain ⟨x, hx⟩ := h
  exact hx (RightLeibnizAlgebra.isAbelian_iff.mp hab x x)

private lemma nilpotencyClass_eq_two_of_support (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)] (k : ℕ)
    (h1 : ∀ i j s : Fin 4, s.val < k → γ i j s = 0)
    (h2 : ∀ i j s : Fin 4, k ≤ i.val → γ i j s = 0)
    (hne : ∃ x : Alg4 γ, ⁅x, x⁆ ≠ 0) :
    RightLeibnizAlgebra.nilpotencyClass ℂ (Alg4 γ) = 2 := by
  have hl1 := lowerCentralSeries_one_le_support γ k h1
  have hl2 : RightLeibnizAlgebra.lowerCentralSeries ℂ (Alg4 γ) 2 = ⊥ :=
    eq_bot_iff.mpr ((lowerCentralSeries_succ_le_support γ hl1 fun i j s hi _ ↦ h2 i j s hi).trans
      (le_of_eq (supportSubmodule_four_eq_bot γ)))
  exact (RightLeibnizAlgebra.nilpotencyClass_eq_succ_iff 1).mpr
    ⟨hl2, not_isAbelian_of_exists_lie_self_ne_zero γ hne⟩

private lemma nilpotencyClass_eq_three_of_support (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)]
    (h1 : ∀ i j s : Fin 4, s.val < 2 → γ i j s = 0)
    (h2 : ∀ i j s : Fin 4, 2 ≤ i.val → s.val < 3 → γ i j s = 0)
    (h3 : ∀ i j s : Fin 4, 3 ≤ i.val → γ i j s = 0)
    {i₀ j₀ k₀ s₀ : Fin 4}
    (hw : (∑ m : Fin 4, γ i₀ j₀ m * γ m k₀ s₀) ≠ 0) :
    RightLeibnizAlgebra.nilpotencyClass ℂ (Alg4 γ) = 3 := by
  have hl1 := lowerCentralSeries_one_le_support γ 2 h1
  have hl2 := lowerCentralSeries_succ_le_support γ hl1 h2
  have hl3 : RightLeibnizAlgebra.lowerCentralSeries ℂ (Alg4 γ) 3 = ⊥ :=
    eq_bot_iff.mpr ((lowerCentralSeries_succ_le_support γ hl2 fun i j s hi _ ↦ h3 i j s hi).trans
      (le_of_eq (supportSubmodule_four_eq_bot γ)))
  refine (RightLeibnizAlgebra.nilpotencyClass_eq_succ_iff 2).mpr ⟨hl3, fun hbot ↦ hw ?_⟩
  have hmem : ⁅⁅basis4 γ i₀, basis4 γ j₀⁆, basis4 γ k₀⁆ ∈
      RightLeibnizAlgebra.lowerCentralSeries ℂ (Alg4 γ) 2 :=
    RightLeibnizAlgebra.lie_mem_bracketSubmodule
      (RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top)
      Submodule.mem_top
  rw [hbot] at hmem
  have hzero : ⁅⁅basis4 γ i₀, basis4 γ j₀⁆, basis4 γ k₀⁆ = 0 := (Submodule.mem_bot ℂ).mp hmem
  have hs := congrArg (fun z : Alg4 γ ↦ z.val s₀) hzero
  simpa [LinearMap.rightLeibnizTableBracket_apply, Pi.single_apply, ite_mul] using hs

private lemma nilpotencyClass_eq_four_of_support (γ : Fin 4 → Fin 4 → Fin 4 → ℂ)
    [LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket γ)]
    (h1 : ∀ i j s : Fin 4, s.val < 1 → γ i j s = 0)
    (h2 : ∀ i j s : Fin 4, 1 ≤ i.val → s.val < 2 → γ i j s = 0)
    (h3 : ∀ i j s : Fin 4, 2 ≤ i.val → s.val < 3 → γ i j s = 0)
    (h4 : ∀ i j s : Fin 4, 3 ≤ i.val → γ i j s = 0)
    (hw : ⁅⁅⁅basis4 γ 0, basis4 γ 0⁆, basis4 γ 0⁆, basis4 γ 0⁆ ≠ 0) :
    RightLeibnizAlgebra.nilpotencyClass ℂ (Alg4 γ) = 4 := by
  have hl1 := lowerCentralSeries_one_le_support γ 1 h1
  have hl2 := lowerCentralSeries_succ_le_support γ hl1 h2
  have hl3 := lowerCentralSeries_succ_le_support γ hl2 h3
  have hl4 : RightLeibnizAlgebra.lowerCentralSeries ℂ (Alg4 γ) 4 = ⊥ :=
    eq_bot_iff.mpr ((lowerCentralSeries_succ_le_support γ hl3 fun i j s hi _ ↦ h4 i j s hi).trans
      (le_of_eq (supportSubmodule_four_eq_bot γ)))
  refine (RightLeibnizAlgebra.nilpotencyClass_eq_succ_iff 3).mpr ⟨hl4, fun hbot ↦ hw ?_⟩
  have hmem : ⁅⁅⁅basis4 γ 0, basis4 γ 0⁆, basis4 γ 0⁆, basis4 γ 0⁆ ∈
      RightLeibnizAlgebra.lowerCentralSeries ℂ (Alg4 γ) 3 :=
    RightLeibnizAlgebra.lie_mem_bracketSubmodule
      (RightLeibnizAlgebra.lie_mem_bracketSubmodule
        (RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top)
        Submodule.mem_top)
      Submodule.mem_top
  rw [hbot] at hmem
  exact (Submodule.mem_bot ℂ).mp hmem

private lemma isNilpotent_of_nilpotencyClass_eq_succ {A : Type*} [RightLeibnizRing A]
    [RightLeibnizAlgebra ℂ A] {k : ℕ} (h : RightLeibnizAlgebra.nilpotencyClass ℂ A = k + 1) :
    RightLeibnizAlgebra.IsNilpotent ℂ A :=
  ⟨k + 1, ((RightLeibnizAlgebra.nilpotencyClass_eq_succ_iff k).mp h).1⟩

/-! ### Structure-constant tables, algebra carriers, and classification invariants -/

/-- Structure-constant tensor for `L₁`: `⁅e₁, e₁⁆ = e₂`, `⁅e₂, e₁⁆ = e₃`, `⁅e₃, e₁⁆ = e₄`. -/
def gamma1 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 1 1 k
  else if i = 1 ∧ j = 0 then eVec 2 1 k
  else if i = 2 ∧ j = 0 then eVec 3 1 k
  else 0

@[simp] theorem gamma1_apply (i j k : Fin 4) :
    gamma1 i j k =
      if i = 0 ∧ j = 0 then (if k = 1 then 1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 2 ∧ j = 0 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma1]

/-- Algebra `L₁` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L1 : Type := Alg4 gamma1

/-- Right Leibniz identity for `gamma1`. -/
scoped instance instIsRightLeibnizBilinGamma1 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma1) :=
  isRightLeibnizBilin_of_col0 gamma1 (fun _ _ ↦ by simp)
    (fun _ b _ hb ↦ by fin_cases b <;> simp_all)

/-- `L₁` is non-Lie (`⁅e₁, e₁⁆ = e₂ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L1 : ∃ x : L1, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma1 0 1 (by simp)

/-- `L₁` is not abelian. -/
theorem not_isAbelian_L1 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L1 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma1 exists_lie_self_ne_zero_L1

/-- `L₁` has nilpotency class `4`. -/
theorem nilpotencyClass_L1 : RightLeibnizAlgebra.nilpotencyClass ℂ L1 = 4 :=
  nilpotencyClass_eq_four_of_support gamma1
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ s hi hs ↦ by fin_cases i <;> fin_cases s <;> simp_all)
    (fun i _ s hi hs ↦ by fin_cases i <;> fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    (fun hzero ↦ by
      have hs := congrArg (fun z : L1 ↦ z.val 3) hzero
      simp [LinearMap.rightLeibnizTableBracket_apply, Pi.single_apply, Fin.sum_univ_four] at hs)

/-- `L₁` is nilpotent. -/
theorem isNilpotent_L1 : RightLeibnizAlgebra.IsNilpotent ℂ L1 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L1

/-- Structure-constant tensor for `L₂`: `⁅e₁, e₁⁆ = e₃`, `⁅e₁, e₂⁆ = e₄`, `⁅e₂, e₁⁆ = e₃`,
`⁅e₃, e₁⁆ = e₄`. -/
def gamma2 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 2 1 k
  else if i = 0 ∧ j = 1 then eVec 3 1 k
  else if i = 1 ∧ j = 0 then eVec 2 1 k
  else if i = 2 ∧ j = 0 then eVec 3 1 k
  else 0

@[simp] theorem gamma2_apply (i j k : Fin 4) :
    gamma2 i j k =
      if i = 0 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 0 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 2 ∧ j = 0 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma2]

/-- Algebra `L₂` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L2 : Type := Alg4 gamma2

/-- Right Leibniz identity for `gamma2`. -/
scoped instance instIsRightLeibnizBilinGamma2 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma2) :=
  isRightLeibnizBilin_of_step3_col0 gamma2
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ b hb ↦ by fin_cases b <;> simp_all)
    (fun b _ hb ↦ by fin_cases b <;> simp_all)

/-- `L₂` is non-Lie (`⁅e₁, e₁⁆ = e₃ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L2 : ∃ x : L2, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma2 0 2 (by simp)

/-- `L₂` is not abelian. -/
theorem not_isAbelian_L2 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L2 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma2 exists_lie_self_ne_zero_L2

/-- `L₂` has nilpotency class `3`. -/
theorem nilpotencyClass_L2 : RightLeibnizAlgebra.nilpotencyClass ℂ L2 = 3 :=
  nilpotencyClass_eq_three_of_support gamma2
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ s hi hs ↦ by fin_cases i <;> fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    (i₀ := 0) (j₀ := 0) (k₀ := 0) (s₀ := 3) (by simp [Fin.sum_univ_four])

/-- `L₂` is nilpotent. -/
theorem isNilpotent_L2 : RightLeibnizAlgebra.IsNilpotent ℂ L2 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L2

/-- Structure-constant tensor for `L₃`: `⁅e₁, e₁⁆ = e₃`, `⁅e₂, e₁⁆ = e₃`, `⁅e₃, e₁⁆ = e₄`. -/
def gamma3 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 2 1 k
  else if i = 1 ∧ j = 0 then eVec 2 1 k
  else if i = 2 ∧ j = 0 then eVec 3 1 k
  else 0

@[simp] theorem gamma3_apply (i j k : Fin 4) :
    gamma3 i j k =
      if i = 0 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 2 ∧ j = 0 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma3]

/-- Algebra `L₃` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L3 : Type := Alg4 gamma3

/-- Right Leibniz identity for `gamma3`. -/
scoped instance instIsRightLeibnizBilinGamma3 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma3) :=
  isRightLeibnizBilin_of_step3_col0 gamma3
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ b hb ↦ by fin_cases b <;> simp_all)
    (fun b _ hb ↦ by fin_cases b <;> simp_all)

/-- `L₃` is non-Lie (`⁅e₁, e₁⁆ = e₃ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L3 : ∃ x : L3, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma3 0 2 (by simp)

/-- `L₃` is not abelian. -/
theorem not_isAbelian_L3 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L3 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma3 exists_lie_self_ne_zero_L3

/-- `L₃` has nilpotency class `3`. -/
theorem nilpotencyClass_L3 : RightLeibnizAlgebra.nilpotencyClass ℂ L3 = 3 :=
  nilpotencyClass_eq_three_of_support gamma3
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ s hi hs ↦ by fin_cases i <;> fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    (i₀ := 0) (j₀ := 0) (k₀ := 0) (s₀ := 3) (by simp [Fin.sum_univ_four])

/-- `L₃` is nilpotent. -/
theorem isNilpotent_L3 : RightLeibnizAlgebra.IsNilpotent ℂ L3 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L3

/-- Structure-constant tensor for `L₄(α)`: `⁅e₁, e₁⁆ = e₃`, `⁅e₁, e₂⁆ = α e₄`, `⁅e₂, e₁⁆ = e₃`,
`⁅e₂, e₂⁆ = e₄`, `⁅e₃, e₁⁆ = e₄` (specialized at `α ∈ {0, 1}` in the source classification). -/
def gamma4 (α : ℂ) (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 2 1 k
  else if i = 0 ∧ j = 1 then eVec 3 α k
  else if i = 1 ∧ j = 0 then eVec 2 1 k
  else if i = 1 ∧ j = 1 then eVec 3 1 k
  else if i = 2 ∧ j = 0 then eVec 3 1 k
  else 0

@[simp] theorem gamma4_apply (α : ℂ) (i j k : Fin 4) :
    gamma4 α i j k =
      if i = 0 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 0 ∧ j = 1 then (if k = 3 then α else 0)
      else if i = 1 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 1 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 2 ∧ j = 0 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma4]

/-- Algebra `L₄(α)` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L4 (α : ℂ) : Type := Alg4 (gamma4 α)

/-- Right Leibniz identity for `gamma4 α` for arbitrary `α : ℂ`. -/
scoped instance instIsRightLeibnizBilinGamma4 (α : ℂ) :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket (gamma4 α)) :=
  isRightLeibnizBilin_of_step3_col0 (gamma4 α)
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ b hb ↦ by fin_cases b <;> simp_all)
    (fun b _ hb ↦ by fin_cases b <;> simp_all)

/-- `L₄(α)` is non-Lie (`⁅e₁, e₁⁆ = e₃ ≠ 0`) for every `α : ℂ`. -/
theorem exists_lie_self_ne_zero_L4 (α : ℂ) : ∃ x : L4 α, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis (gamma4 α) 0 2 (by simp)

/-- `L₄(α)` is not abelian for every `α : ℂ`. -/
theorem not_isAbelian_L4 (α : ℂ) : ¬ RightLeibnizAlgebra.IsAbelian ℂ (L4 α) :=
  not_isAbelian_of_exists_lie_self_ne_zero (gamma4 α) (exists_lie_self_ne_zero_L4 α)

/-- `L₄(α)` has nilpotency class `3` for every `α : ℂ`. -/
theorem nilpotencyClass_L4 (α : ℂ) : RightLeibnizAlgebra.nilpotencyClass ℂ (L4 α) = 3 :=
  nilpotencyClass_eq_three_of_support (gamma4 α)
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ s hi hs ↦ by fin_cases i <;> fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    (i₀ := 0) (j₀ := 0) (k₀ := 0) (s₀ := 3) (by simp [Fin.sum_univ_four])

/-- `L₄(α)` is nilpotent for every `α : ℂ`. -/
theorem isNilpotent_L4 (α : ℂ) : RightLeibnizAlgebra.IsNilpotent ℂ (L4 α) :=
  isNilpotent_of_nilpotencyClass_eq_succ (nilpotencyClass_L4 α)

/-- Structure-constant tensor for `L₅`: `⁅e₁, e₁⁆ = e₃`, `⁅e₁, e₂⁆ = e₄`, `⁅e₃, e₁⁆ = e₄`. -/
def gamma5 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 2 1 k
  else if i = 0 ∧ j = 1 then eVec 3 1 k
  else if i = 2 ∧ j = 0 then eVec 3 1 k
  else 0

@[simp] theorem gamma5_apply (i j k : Fin 4) :
    gamma5 i j k =
      if i = 0 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 0 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 2 ∧ j = 0 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma5]

/-- Algebra `L₅` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L5 : Type := Alg4 gamma5

/-- Right Leibniz identity for `gamma5`. -/
scoped instance instIsRightLeibnizBilinGamma5 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma5) :=
  isRightLeibnizBilin_of_step3_col0 gamma5
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ b hb ↦ by fin_cases b <;> simp_all)
    (fun b _ hb ↦ by fin_cases b <;> simp_all)

/-- `L₅` is non-Lie (`⁅e₁, e₁⁆ = e₃ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L5 : ∃ x : L5, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma5 0 2 (by simp)

/-- `L₅` is not abelian. -/
theorem not_isAbelian_L5 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L5 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma5 exists_lie_self_ne_zero_L5

/-- `L₅` has nilpotency class `3`. -/
theorem nilpotencyClass_L5 : RightLeibnizAlgebra.nilpotencyClass ℂ L5 = 3 :=
  nilpotencyClass_eq_three_of_support gamma5
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ s hi hs ↦ by fin_cases i <;> fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    (i₀ := 0) (j₀ := 0) (k₀ := 0) (s₀ := 3) (by simp [Fin.sum_univ_four])

/-- `L₅` is nilpotent. -/
theorem isNilpotent_L5 : RightLeibnizAlgebra.IsNilpotent ℂ L5 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L5

/-- Structure-constant tensor for `L₆`: `⁅e₁, e₁⁆ = e₃`, `⁅e₂, e₂⁆ = e₄`, `⁅e₃, e₁⁆ = e₄`. -/
def gamma6 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 2 1 k
  else if i = 1 ∧ j = 1 then eVec 3 1 k
  else if i = 2 ∧ j = 0 then eVec 3 1 k
  else 0

@[simp] theorem gamma6_apply (i j k : Fin 4) :
    gamma6 i j k =
      if i = 0 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 1 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 2 ∧ j = 0 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma6]

/-- Algebra `L₆` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L6 : Type := Alg4 gamma6

/-- Right Leibniz identity for `gamma6`. -/
scoped instance instIsRightLeibnizBilinGamma6 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma6) :=
  isRightLeibnizBilin_of_step3_col0 gamma6
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ b hb ↦ by fin_cases b <;> simp_all)
    (fun b _ hb ↦ by fin_cases b <;> simp_all)

/-- `L₆` is non-Lie (`⁅e₁, e₁⁆ = e₃ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L6 : ∃ x : L6, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma6 0 2 (by simp)

/-- `L₆` is not abelian. -/
theorem not_isAbelian_L6 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L6 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma6 exists_lie_self_ne_zero_L6

/-- `L₆` has nilpotency class `3`. -/
theorem nilpotencyClass_L6 : RightLeibnizAlgebra.nilpotencyClass ℂ L6 = 3 :=
  nilpotencyClass_eq_three_of_support gamma6
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ s hi hs ↦ by fin_cases i <;> fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    (i₀ := 0) (j₀ := 0) (k₀ := 0) (s₀ := 3) (by simp [Fin.sum_univ_four])

/-- `L₆` is nilpotent. -/
theorem isNilpotent_L6 : RightLeibnizAlgebra.IsNilpotent ℂ L6 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L6

/-- Structure-constant tensor for `L₇`: `⁅e₁, e₁⁆ = e₄`, `⁅e₁, e₂⁆ = -e₃`, `⁅e₁, e₃⁆ = -e₄`,
`⁅e₂, e₁⁆ = e₃`, `⁅e₃, e₁⁆ = e₄`. -/
def gamma7 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 3 1 k
  else if i = 0 ∧ j = 1 then eVec 2 (-1) k
  else if i = 0 ∧ j = 2 then eVec 3 (-1) k
  else if i = 1 ∧ j = 0 then eVec 2 1 k
  else if i = 2 ∧ j = 0 then eVec 3 1 k
  else 0

@[simp] theorem gamma7_apply (i j k : Fin 4) :
    gamma7 i j k =
      if i = 0 ∧ j = 0 then (if k = 3 then 1 else 0)
      else if i = 0 ∧ j = 1 then (if k = 2 then -1 else 0)
      else if i = 0 ∧ j = 2 then (if k = 3 then -1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 2 ∧ j = 0 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma7]

/-- Algebra `L₇` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L7 : Type := Alg4 gamma7

/-- Right Leibniz identity for `gamma7`. -/
scoped instance instIsRightLeibnizBilinGamma7 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma7) :=
  isRightLeibnizBilin_of_7_to_10 gamma7
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ ↦ by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun a s ↦ by fin_cases a <;> fin_cases s <;> simp)
    (fun b s ↦ by fin_cases b <;> fin_cases s <;> simp)

/-- `L₇` is non-Lie (`⁅e₁, e₁⁆ = e₄ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L7 : ∃ x : L7, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma7 0 3 (by simp)

/-- `L₇` is not abelian. -/
theorem not_isAbelian_L7 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L7 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma7 exists_lie_self_ne_zero_L7

/-- `L₇` has nilpotency class `3`. -/
theorem nilpotencyClass_L7 : RightLeibnizAlgebra.nilpotencyClass ℂ L7 = 3 :=
  nilpotencyClass_eq_three_of_support gamma7
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ s hi hs ↦ by fin_cases i <;> fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    (i₀ := 1) (j₀ := 0) (k₀ := 0) (s₀ := 3) (by simp [Fin.sum_univ_four])

/-- `L₇` is nilpotent. -/
theorem isNilpotent_L7 : RightLeibnizAlgebra.IsNilpotent ℂ L7 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L7

/-- Structure-constant tensor for `L₈`: `⁅e₁, e₁⁆ = e₄`, `⁅e₁, e₂⁆ = -e₃ + e₄`, `⁅e₁, e₃⁆ = -e₄`,
`⁅e₂, e₁⁆ = e₃`, `⁅e₃, e₁⁆ = e₄`. -/
def gamma8 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 3 1 k
  else if i = 0 ∧ j = 1 then eVec 2 (-1) k + eVec 3 1 k
  else if i = 0 ∧ j = 2 then eVec 3 (-1) k
  else if i = 1 ∧ j = 0 then eVec 2 1 k
  else if i = 2 ∧ j = 0 then eVec 3 1 k
  else 0

@[simp] theorem gamma8_apply (i j k : Fin 4) :
    gamma8 i j k =
      if i = 0 ∧ j = 0 then (if k = 3 then 1 else 0)
      else if i = 0 ∧ j = 1 then (if k = 2 then -1 else if k = 3 then 1 else 0)
      else if i = 0 ∧ j = 2 then (if k = 3 then -1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 2 ∧ j = 0 then (if k = 3 then 1 else 0)
      else 0 := by
  fin_cases k <;> simp [gamma8]

/-- Algebra `L₈` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L8 : Type := Alg4 gamma8

/-- Right Leibniz identity for `gamma8`. -/
scoped instance instIsRightLeibnizBilinGamma8 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma8) :=
  isRightLeibnizBilin_of_7_to_10 gamma8
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ ↦ by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun a s ↦ by fin_cases a <;> fin_cases s <;> simp)
    (fun b s ↦ by fin_cases b <;> fin_cases s <;> simp)

/-- `L₈` is non-Lie (`⁅e₁, e₁⁆ = e₄ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L8 : ∃ x : L8, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma8 0 3 (by simp)

/-- `L₈` is not abelian. -/
theorem not_isAbelian_L8 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L8 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma8 exists_lie_self_ne_zero_L8

/-- `L₈` has nilpotency class `3`. -/
theorem nilpotencyClass_L8 : RightLeibnizAlgebra.nilpotencyClass ℂ L8 = 3 :=
  nilpotencyClass_eq_three_of_support gamma8
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ s hi hs ↦ by fin_cases i <;> fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    (i₀ := 1) (j₀ := 0) (k₀ := 0) (s₀ := 3) (by simp [Fin.sum_univ_four])

/-- `L₈` is nilpotent. -/
theorem isNilpotent_L8 : RightLeibnizAlgebra.IsNilpotent ℂ L8 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L8

/-- Structure-constant tensor for `L₉`: `⁅e₁, e₁⁆ = e₄`, `⁅e₁, e₂⁆ = -e₃ + 2 e₄`,
`⁅e₁, e₃⁆ = -e₄`, `⁅e₂, e₁⁆ = e₃`, `⁅e₂, e₂⁆ = e₄`, `⁅e₃, e₁⁆ = e₄`. -/
def gamma9 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 3 1 k
  else if i = 0 ∧ j = 1 then eVec 2 (-1) k + eVec 3 2 k
  else if i = 0 ∧ j = 2 then eVec 3 (-1) k
  else if i = 1 ∧ j = 0 then eVec 2 1 k
  else if i = 1 ∧ j = 1 then eVec 3 1 k
  else if i = 2 ∧ j = 0 then eVec 3 1 k
  else 0

@[simp] theorem gamma9_apply (i j k : Fin 4) :
    gamma9 i j k =
      if i = 0 ∧ j = 0 then (if k = 3 then 1 else 0)
      else if i = 0 ∧ j = 1 then (if k = 2 then -1 else if k = 3 then 2 else 0)
      else if i = 0 ∧ j = 2 then (if k = 3 then -1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 1 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 2 ∧ j = 0 then (if k = 3 then 1 else 0)
      else 0 := by
  fin_cases k <;> simp [gamma9]

/-- Algebra `L₉` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L9 : Type := Alg4 gamma9

/-- Right Leibniz identity for `gamma9`. -/
scoped instance instIsRightLeibnizBilinGamma9 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma9) :=
  isRightLeibnizBilin_of_7_to_10 gamma9
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ ↦ by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun a s ↦ by fin_cases a <;> fin_cases s <;> simp)
    (fun b s ↦ by fin_cases b <;> fin_cases s <;> simp)

/-- `L₉` is non-Lie (`⁅e₁, e₁⁆ = e₄ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L9 : ∃ x : L9, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma9 0 3 (by simp)

/-- `L₉` is not abelian. -/
theorem not_isAbelian_L9 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L9 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma9 exists_lie_self_ne_zero_L9

/-- `L₉` has nilpotency class `3`. -/
theorem nilpotencyClass_L9 : RightLeibnizAlgebra.nilpotencyClass ℂ L9 = 3 :=
  nilpotencyClass_eq_three_of_support gamma9
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ s hi hs ↦ by fin_cases i <;> fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    (i₀ := 1) (j₀ := 0) (k₀ := 0) (s₀ := 3) (by simp [Fin.sum_univ_four])

/-- `L₉` is nilpotent. -/
theorem isNilpotent_L9 : RightLeibnizAlgebra.IsNilpotent ℂ L9 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L9

/-- Structure-constant tensor for `L₁₀`: `⁅e₁, e₁⁆ = e₄`, `⁅e₁, e₂⁆ = -e₃`, `⁅e₁, e₃⁆ = -e₄`,
`⁅e₂, e₁⁆ = e₃`, `⁅e₂, e₂⁆ = e₄`, `⁅e₃, e₁⁆ = e₄`. -/
def gamma10 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 3 1 k
  else if i = 0 ∧ j = 1 then eVec 2 (-1) k
  else if i = 0 ∧ j = 2 then eVec 3 (-1) k
  else if i = 1 ∧ j = 0 then eVec 2 1 k
  else if i = 1 ∧ j = 1 then eVec 3 1 k
  else if i = 2 ∧ j = 0 then eVec 3 1 k
  else 0

@[simp] theorem gamma10_apply (i j k : Fin 4) :
    gamma10 i j k =
      if i = 0 ∧ j = 0 then (if k = 3 then 1 else 0)
      else if i = 0 ∧ j = 1 then (if k = 2 then -1 else 0)
      else if i = 0 ∧ j = 2 then (if k = 3 then -1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 1 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 2 ∧ j = 0 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma10]

/-- Algebra `L₁₀` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L10 : Type := Alg4 gamma10

/-- Right Leibniz identity for `gamma10`. -/
scoped instance instIsRightLeibnizBilinGamma10 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma10) :=
  isRightLeibnizBilin_of_7_to_10 gamma10
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ ↦ by simp)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp)
    (fun a s ↦ by fin_cases a <;> fin_cases s <;> simp)
    (fun b s ↦ by fin_cases b <;> fin_cases s <;> simp)

/-- `L₁₀` is non-Lie (`⁅e₁, e₁⁆ = e₄ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L10 : ∃ x : L10, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma10 0 3 (by simp)

/-- `L₁₀` is not abelian. -/
theorem not_isAbelian_L10 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L10 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma10 exists_lie_self_ne_zero_L10

/-- `L₁₀` has nilpotency class `3`. -/
theorem nilpotencyClass_L10 : RightLeibnizAlgebra.nilpotencyClass ℂ L10 = 3 :=
  nilpotencyClass_eq_three_of_support gamma10
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ s hi hs ↦ by fin_cases i <;> fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    (i₀ := 1) (j₀ := 0) (k₀ := 0) (s₀ := 3) (by simp [Fin.sum_univ_four])

/-- `L₁₀` is nilpotent. -/
theorem isNilpotent_L10 : RightLeibnizAlgebra.IsNilpotent ℂ L10 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L10

/-- Structure-constant tensor for `L₁₁`: `⁅e₁, e₁⁆ = e₄`, `⁅e₁, e₂⁆ = e₃`, `⁅e₂, e₁⁆ = -e₃`,
`⁅e₂, e₂⁆ = -2 e₃ + e₄`. -/
def gamma11 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 3 1 k
  else if i = 0 ∧ j = 1 then eVec 2 1 k
  else if i = 1 ∧ j = 0 then eVec 2 (-1) k
  else if i = 1 ∧ j = 1 then eVec 2 (-2) k + eVec 3 1 k
  else 0

@[simp] theorem gamma11_apply (i j k : Fin 4) :
    gamma11 i j k =
      if i = 0 ∧ j = 0 then (if k = 3 then 1 else 0)
      else if i = 0 ∧ j = 1 then (if k = 2 then 1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 2 then -1 else 0)
      else if i = 1 ∧ j = 1 then (if k = 2 then -2 else if k = 3 then 1 else 0)
      else 0 := by
  fin_cases k <;> simp [gamma11]

/-- Algebra `L₁₁` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L11 : Type := Alg4 gamma11

/-- Right Leibniz identity for `gamma11`. -/
scoped instance instIsRightLeibnizBilinGamma11 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma11) :=
  isRightLeibnizBilin_of_threshold gamma11 2
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)

/-- `L₁₁` is non-Lie (`⁅e₁, e₁⁆ = e₄ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L11 : ∃ x : L11, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma11 0 3 (by simp)

/-- `L₁₁` is not abelian. -/
theorem not_isAbelian_L11 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L11 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma11 exists_lie_self_ne_zero_L11

/-- `L₁₁` has nilpotency class `2`. -/
theorem nilpotencyClass_L11 : RightLeibnizAlgebra.nilpotencyClass ℂ L11 = 2 :=
  nilpotencyClass_eq_two_of_support gamma11 2
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    exists_lie_self_ne_zero_L11

/-- `L₁₁` is nilpotent. -/
theorem isNilpotent_L11 : RightLeibnizAlgebra.IsNilpotent ℂ L11 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L11

/-- Structure-constant tensor for `L₁₂`: `⁅e₁, e₂⁆ = e₃`, `⁅e₂, e₁⁆ = e₄`, `⁅e₂, e₂⁆ = -e₃`. -/
def gamma12 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 1 then eVec 2 1 k
  else if i = 1 ∧ j = 0 then eVec 3 1 k
  else if i = 1 ∧ j = 1 then eVec 2 (-1) k
  else 0

@[simp] theorem gamma12_apply (i j k : Fin 4) :
    gamma12 i j k =
      if i = 0 ∧ j = 1 then (if k = 2 then 1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 3 then 1 else 0)
      else if i = 1 ∧ j = 1 then (if k = 2 then -1 else 0)
      else 0 := by
  simp [gamma12]

/-- Algebra `L₁₂` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L12 : Type := Alg4 gamma12

/-- Right Leibniz identity for `gamma12`. -/
scoped instance instIsRightLeibnizBilinGamma12 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma12) :=
  isRightLeibnizBilin_of_threshold gamma12 2
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)

/-- `L₁₂` is non-Lie (`⁅e₂, e₂⁆ = -e₃ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L12 : ∃ x : L12, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma12 1 2 (by simp)

/-- `L₁₂` is not abelian. -/
theorem not_isAbelian_L12 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L12 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma12 exists_lie_self_ne_zero_L12

/-- `L₁₂` has nilpotency class `2`. -/
theorem nilpotencyClass_L12 : RightLeibnizAlgebra.nilpotencyClass ℂ L12 = 2 :=
  nilpotencyClass_eq_two_of_support gamma12 2
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    exists_lie_self_ne_zero_L12

/-- `L₁₂` is nilpotent. -/
theorem isNilpotent_L12 : RightLeibnizAlgebra.IsNilpotent ℂ L12 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L12

/-- Structure-constant tensor for `L₁₃(α)`: `⁅e₁, e₁⁆ = e₃`, `⁅e₁, e₂⁆ = e₄`,
`⁅e₂, e₁⁆ = -α e₃`, `⁅e₂, e₂⁆ = -e₄`. -/
def gamma13 (α : ℂ) (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 2 1 k
  else if i = 0 ∧ j = 1 then eVec 3 1 k
  else if i = 1 ∧ j = 0 then eVec 2 (-α) k
  else if i = 1 ∧ j = 1 then eVec 3 (-1) k
  else 0

@[simp] theorem gamma13_apply (α : ℂ) (i j k : Fin 4) :
    gamma13 α i j k =
      if i = 0 ∧ j = 0 then (if k = 2 then 1 else 0)
      else if i = 0 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 2 then -α else 0)
      else if i = 1 ∧ j = 1 then (if k = 3 then -1 else 0)
      else 0 := by
  simp [gamma13]

/-- Algebra `L₁₃(α)` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L13 (α : ℂ) : Type := Alg4 (gamma13 α)

/-- Right Leibniz identity for `gamma13 α` for arbitrary `α : ℂ`. -/
scoped instance instIsRightLeibnizBilinGamma13 (α : ℂ) :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket (gamma13 α)) :=
  isRightLeibnizBilin_of_threshold (gamma13 α) 2
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)

/-- `L₁₃(α)` is non-Lie (`⁅e₁, e₁⁆ = e₃ ≠ 0`) for every `α : ℂ`. -/
theorem exists_lie_self_ne_zero_L13 (α : ℂ) : ∃ x : L13 α, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis (gamma13 α) 0 2 (by simp)

/-- `L₁₃(α)` is not abelian for every `α : ℂ`. -/
theorem not_isAbelian_L13 (α : ℂ) : ¬ RightLeibnizAlgebra.IsAbelian ℂ (L13 α) :=
  not_isAbelian_of_exists_lie_self_ne_zero (gamma13 α) (exists_lie_self_ne_zero_L13 α)

/-- `L₁₃(α)` has nilpotency class `2` for every `α : ℂ`. -/
theorem nilpotencyClass_L13 (α : ℂ) : RightLeibnizAlgebra.nilpotencyClass ℂ (L13 α) = 2 :=
  nilpotencyClass_eq_two_of_support (gamma13 α) 2
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    (exists_lie_self_ne_zero_L13 α)

/-- `L₁₃(α)` is nilpotent for every `α : ℂ`. -/
theorem isNilpotent_L13 (α : ℂ) : RightLeibnizAlgebra.IsNilpotent ℂ (L13 α) :=
  isNilpotent_of_nilpotencyClass_eq_succ (nilpotencyClass_L13 α)

/-- Structure-constant tensor for `L₁₄(α)`: `⁅e₁, e₁⁆ = e₄`, `⁅e₁, e₂⁆ = α e₄`,
`⁅e₂, e₁⁆ = -α e₄`, `⁅e₂, e₂⁆ = e₄`, `⁅e₃, e₃⁆ = e₄`. -/
def gamma14 (α : ℂ) (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 3 1 k
  else if i = 0 ∧ j = 1 then eVec 3 α k
  else if i = 1 ∧ j = 0 then eVec 3 (-α) k
  else if i = 1 ∧ j = 1 then eVec 3 1 k
  else if i = 2 ∧ j = 2 then eVec 3 1 k
  else 0

@[simp] theorem gamma14_apply (α : ℂ) (i j k : Fin 4) :
    gamma14 α i j k =
      if i = 0 ∧ j = 0 then (if k = 3 then 1 else 0)
      else if i = 0 ∧ j = 1 then (if k = 3 then α else 0)
      else if i = 1 ∧ j = 0 then (if k = 3 then -α else 0)
      else if i = 1 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 2 ∧ j = 2 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma14]

/-- Algebra `L₁₄(α)` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L14 (α : ℂ) : Type := Alg4 (gamma14 α)

/-- Right Leibniz identity for `gamma14 α` for arbitrary `α : ℂ`. -/
scoped instance instIsRightLeibnizBilinGamma14 (α : ℂ) :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket (gamma14 α)) :=
  isRightLeibnizBilin_of_threshold (gamma14 α) 3
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)

/-- `L₁₄(α)` is non-Lie (`⁅e₁, e₁⁆ = e₄ ≠ 0`) for every `α : ℂ`. -/
theorem exists_lie_self_ne_zero_L14 (α : ℂ) : ∃ x : L14 α, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis (gamma14 α) 0 3 (by simp)

/-- `L₁₄(α)` is not abelian for every `α : ℂ`. -/
theorem not_isAbelian_L14 (α : ℂ) : ¬ RightLeibnizAlgebra.IsAbelian ℂ (L14 α) :=
  not_isAbelian_of_exists_lie_self_ne_zero (gamma14 α) (exists_lie_self_ne_zero_L14 α)

/-- `L₁₄(α)` has nilpotency class `2` for every `α : ℂ`. -/
theorem nilpotencyClass_L14 (α : ℂ) : RightLeibnizAlgebra.nilpotencyClass ℂ (L14 α) = 2 :=
  nilpotencyClass_eq_two_of_support (gamma14 α) 3
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    (exists_lie_self_ne_zero_L14 α)

/-- `L₁₄(α)` is nilpotent for every `α : ℂ`. -/
theorem isNilpotent_L14 (α : ℂ) : RightLeibnizAlgebra.IsNilpotent ℂ (L14 α) :=
  isNilpotent_of_nilpotencyClass_eq_succ (nilpotencyClass_L14 α)

/-- Structure-constant tensor for `L₁₅`: `⁅e₁, e₂⁆ = e₄`, `⁅e₁, e₃⁆ = e₄`, `⁅e₂, e₁⁆ = -e₄`,
`⁅e₂, e₂⁆ = e₄`, `⁅e₃, e₁⁆ = e₄`. -/
def gamma15 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 1 then eVec 3 1 k
  else if i = 0 ∧ j = 2 then eVec 3 1 k
  else if i = 1 ∧ j = 0 then eVec 3 (-1) k
  else if i = 1 ∧ j = 1 then eVec 3 1 k
  else if i = 2 ∧ j = 0 then eVec 3 1 k
  else 0

@[simp] theorem gamma15_apply (i j k : Fin 4) :
    gamma15 i j k =
      if i = 0 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 0 ∧ j = 2 then (if k = 3 then 1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 3 then -1 else 0)
      else if i = 1 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 2 ∧ j = 0 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma15]

/-- Algebra `L₁₅` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L15 : Type := Alg4 gamma15

/-- Right Leibniz identity for `gamma15`. -/
scoped instance instIsRightLeibnizBilinGamma15 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma15) :=
  isRightLeibnizBilin_of_threshold gamma15 3
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)

/-- `L₁₅` is non-Lie (`⁅e₂, e₂⁆ = e₄ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L15 : ∃ x : L15, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma15 1 3 (by simp)

/-- `L₁₅` is not abelian. -/
theorem not_isAbelian_L15 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L15 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma15 exists_lie_self_ne_zero_L15

/-- `L₁₅` has nilpotency class `2`. -/
theorem nilpotencyClass_L15 : RightLeibnizAlgebra.nilpotencyClass ℂ L15 = 2 :=
  nilpotencyClass_eq_two_of_support gamma15 3
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    exists_lie_self_ne_zero_L15

/-- `L₁₅` is nilpotent. -/
theorem isNilpotent_L15 : RightLeibnizAlgebra.IsNilpotent ℂ L15 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L15

/-- Structure-constant tensor for `L₁₆`: `⁅e₁, e₁⁆ = e₄`, `⁅e₁, e₂⁆ = e₄`, `⁅e₂, e₁⁆ = -e₄`,
`⁅e₃, e₃⁆ = e₄`. -/
def gamma16 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 0 then eVec 3 1 k
  else if i = 0 ∧ j = 1 then eVec 3 1 k
  else if i = 1 ∧ j = 0 then eVec 3 (-1) k
  else if i = 2 ∧ j = 2 then eVec 3 1 k
  else 0

@[simp] theorem gamma16_apply (i j k : Fin 4) :
    gamma16 i j k =
      if i = 0 ∧ j = 0 then (if k = 3 then 1 else 0)
      else if i = 0 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 3 then -1 else 0)
      else if i = 2 ∧ j = 2 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma16]

/-- Algebra `L₁₆` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L16 : Type := Alg4 gamma16

/-- Right Leibniz identity for `gamma16`. -/
scoped instance instIsRightLeibnizBilinGamma16 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma16) :=
  isRightLeibnizBilin_of_threshold gamma16 3
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)

/-- `L₁₆` is non-Lie (`⁅e₁, e₁⁆ = e₄ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L16 : ∃ x : L16, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma16 0 3 (by simp)

/-- `L₁₆` is not abelian. -/
theorem not_isAbelian_L16 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L16 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma16 exists_lie_self_ne_zero_L16

/-- `L₁₆` has nilpotency class `2`. -/
theorem nilpotencyClass_L16 : RightLeibnizAlgebra.nilpotencyClass ℂ L16 = 2 :=
  nilpotencyClass_eq_two_of_support gamma16 3
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    exists_lie_self_ne_zero_L16

/-- `L₁₆` is nilpotent. -/
theorem isNilpotent_L16 : RightLeibnizAlgebra.IsNilpotent ℂ L16 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L16

/-- Structure-constant tensor for `L₁₇`: `⁅e₁, e₂⁆ = e₃`, `⁅e₂, e₁⁆ = e₄`. -/
def gamma17 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 1 then eVec 2 1 k
  else if i = 1 ∧ j = 0 then eVec 3 1 k
  else 0

@[simp] theorem gamma17_apply (i j k : Fin 4) :
    gamma17 i j k =
      if i = 0 ∧ j = 1 then (if k = 2 then 1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma17]

/-- Algebra `L₁₇` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L17 : Type := Alg4 gamma17

/-- Right Leibniz identity for `gamma17`. -/
scoped instance instIsRightLeibnizBilinGamma17 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma17) :=
  isRightLeibnizBilin_of_threshold gamma17 2
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)

/-- `L₁₇` is non-Lie (`⁅e₁ + e₂, e₁ + e₂⁆ = e₃ + e₄ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L17 : ∃ x : L17, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_add_basis gamma17 0 1 2 (by simp)

/-- `L₁₇` is not abelian. -/
theorem not_isAbelian_L17 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L17 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma17 exists_lie_self_ne_zero_L17

/-- `L₁₇` has nilpotency class `2`. -/
theorem nilpotencyClass_L17 : RightLeibnizAlgebra.nilpotencyClass ℂ L17 = 2 :=
  nilpotencyClass_eq_two_of_support gamma17 2
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    exists_lie_self_ne_zero_L17

/-- `L₁₇` is nilpotent. -/
theorem isNilpotent_L17 : RightLeibnizAlgebra.IsNilpotent ℂ L17 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L17

/-- Structure-constant tensor for `L₁₈`: `⁅e₁, e₂⁆ = e₃`, `⁅e₂, e₁⁆ = -e₃`, `⁅e₂, e₂⁆ = e₄`. -/
def gamma18 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 1 then eVec 2 1 k
  else if i = 1 ∧ j = 0 then eVec 2 (-1) k
  else if i = 1 ∧ j = 1 then eVec 3 1 k
  else 0

@[simp] theorem gamma18_apply (i j k : Fin 4) :
    gamma18 i j k =
      if i = 0 ∧ j = 1 then (if k = 2 then 1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 2 then -1 else 0)
      else if i = 1 ∧ j = 1 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma18]

/-- Algebra `L₁₈` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L18 : Type := Alg4 gamma18

/-- Right Leibniz identity for `gamma18`. -/
scoped instance instIsRightLeibnizBilinGamma18 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma18) :=
  isRightLeibnizBilin_of_threshold gamma18 2
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)

/-- `L₁₈` is non-Lie (`⁅e₂, e₂⁆ = e₄ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L18 : ∃ x : L18, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma18 1 3 (by simp)

/-- `L₁₈` is not abelian. -/
theorem not_isAbelian_L18 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L18 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma18 exists_lie_self_ne_zero_L18

/-- `L₁₈` has nilpotency class `2`. -/
theorem nilpotencyClass_L18 : RightLeibnizAlgebra.nilpotencyClass ℂ L18 = 2 :=
  nilpotencyClass_eq_two_of_support gamma18 2
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    exists_lie_self_ne_zero_L18

/-- `L₁₈` is nilpotent. -/
theorem isNilpotent_L18 : RightLeibnizAlgebra.IsNilpotent ℂ L18 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L18

/-- Structure-constant tensor for `L₁₉`: `⁅e₂, e₁⁆ = e₄`, `⁅e₂, e₂⁆ = e₃`. -/
def gamma19 (i j k : Fin 4) : ℂ :=
  if i = 1 ∧ j = 0 then eVec 3 1 k
  else if i = 1 ∧ j = 1 then eVec 2 1 k
  else 0

@[simp] theorem gamma19_apply (i j k : Fin 4) :
    gamma19 i j k =
      if i = 1 ∧ j = 0 then (if k = 3 then 1 else 0)
      else if i = 1 ∧ j = 1 then (if k = 2 then 1 else 0)
      else 0 := by
  simp [gamma19]

/-- Algebra `L₁₉` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L19 : Type := Alg4 gamma19

/-- Right Leibniz identity for `gamma19`. -/
scoped instance instIsRightLeibnizBilinGamma19 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma19) :=
  isRightLeibnizBilin_of_threshold gamma19 2
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)

/-- `L₁₉` is non-Lie (`⁅e₂, e₂⁆ = e₃ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L19 : ∃ x : L19, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma19 1 2 (by simp)

/-- `L₁₉` is not abelian. -/
theorem not_isAbelian_L19 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L19 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma19 exists_lie_self_ne_zero_L19

/-- `L₁₉` has nilpotency class `2`. -/
theorem nilpotencyClass_L19 : RightLeibnizAlgebra.nilpotencyClass ℂ L19 = 2 :=
  nilpotencyClass_eq_two_of_support gamma19 2
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    exists_lie_self_ne_zero_L19

/-- `L₁₉` is nilpotent. -/
theorem isNilpotent_L19 : RightLeibnizAlgebra.IsNilpotent ℂ L19 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L19

/-- Structure-constant tensor for `L₂₀(α)` (`α ≠ 1`): `⁅e₁, e₂⁆ = e₄`,
`⁅e₂, e₁⁆ = ((1 + α) / (1 - α)) e₄`, `⁅e₂, e₂⁆ = e₃`. -/
noncomputable def gamma20 (α : ℂ) (_hα : α ≠ 1) (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 1 then eVec 3 1 k
  else if i = 1 ∧ j = 0 then eVec 3 ((1 + α) / (1 - α)) k
  else if i = 1 ∧ j = 1 then eVec 2 1 k
  else 0

@[simp] theorem gamma20_apply (α : ℂ) (hα : α ≠ 1) (i j k : Fin 4) :
    gamma20 α hα i j k =
      if i = 0 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 3 then (1 + α) / (1 - α) else 0)
      else if i = 1 ∧ j = 1 then (if k = 2 then 1 else 0)
      else 0 := by
  simp [gamma20]

/-- Algebra `L₂₀(α)` (`α ≠ 1`) of the 4-dimensional nilpotent complex right Leibniz
classification. -/
abbrev L20 (α : ℂ) (hα : α ≠ 1) : Type := Alg4 (gamma20 α hα)

/-- Right Leibniz identity for `gamma20 α hα` (`α ≠ 1`). -/
scoped instance instIsRightLeibnizBilinGamma20 (α : ℂ) (hα : α ≠ 1) :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket (gamma20 α hα)) :=
  isRightLeibnizBilin_of_threshold (gamma20 α hα) 2
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)

/-- `L₂₀(α)` is non-Lie (`⁅e₂, e₂⁆ = e₃ ≠ 0`) for every `α ≠ 1`. -/
theorem exists_lie_self_ne_zero_L20 (α : ℂ) (hα : α ≠ 1) : ∃ x : L20 α hα, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis (gamma20 α hα) 1 2 (by simp)

/-- `L₂₀(α)` is not abelian for every `α ≠ 1`. -/
theorem not_isAbelian_L20 (α : ℂ) (hα : α ≠ 1) : ¬ RightLeibnizAlgebra.IsAbelian ℂ (L20 α hα) :=
  not_isAbelian_of_exists_lie_self_ne_zero (gamma20 α hα) (exists_lie_self_ne_zero_L20 α hα)

/-- `L₂₀(α)` has nilpotency class `2` for every `α ≠ 1`. -/
theorem nilpotencyClass_L20 (α : ℂ) (hα : α ≠ 1) :
    RightLeibnizAlgebra.nilpotencyClass ℂ (L20 α hα) = 2 :=
  nilpotencyClass_eq_two_of_support (gamma20 α hα) 2
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    (exists_lie_self_ne_zero_L20 α hα)

/-- `L₂₀(α)` is nilpotent for every `α ≠ 1`. -/
theorem isNilpotent_L20 (α : ℂ) (hα : α ≠ 1) : RightLeibnizAlgebra.IsNilpotent ℂ (L20 α hα) :=
  isNilpotent_of_nilpotencyClass_eq_succ (nilpotencyClass_L20 α hα)

/-- Structure-constant tensor for `L₂₁`: `⁅e₁, e₂⁆ = e₄`, `⁅e₂, e₁⁆ = -e₄`, `⁅e₃, e₃⁆ = e₄`. -/
def gamma21 (i j k : Fin 4) : ℂ :=
  if i = 0 ∧ j = 1 then eVec 3 1 k
  else if i = 1 ∧ j = 0 then eVec 3 (-1) k
  else if i = 2 ∧ j = 2 then eVec 3 1 k
  else 0

@[simp] theorem gamma21_apply (i j k : Fin 4) :
    gamma21 i j k =
      if i = 0 ∧ j = 1 then (if k = 3 then 1 else 0)
      else if i = 1 ∧ j = 0 then (if k = 3 then -1 else 0)
      else if i = 2 ∧ j = 2 then (if k = 3 then 1 else 0)
      else 0 := by
  simp [gamma21]

/-- Algebra `L₂₁` of the 4-dimensional nilpotent complex right Leibniz classification. -/
abbrev L21 : Type := Alg4 gamma21

/-- Right Leibniz identity for `gamma21`. -/
scoped instance instIsRightLeibnizBilinGamma21 :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gamma21) :=
  isRightLeibnizBilin_of_threshold gamma21 3
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)
    (fun _ _ m hm ↦ by fin_cases m <;> simp_all)

/-- `L₂₁` is non-Lie (`⁅e₃, e₃⁆ = e₄ ≠ 0`). -/
theorem exists_lie_self_ne_zero_L21 : ∃ x : L21, ⁅x, x⁆ ≠ 0 :=
  exists_lie_self_ne_zero_basis gamma21 2 3 (by simp)

/-- `L₂₁` is not abelian. -/
theorem not_isAbelian_L21 : ¬ RightLeibnizAlgebra.IsAbelian ℂ L21 :=
  not_isAbelian_of_exists_lie_self_ne_zero gamma21 exists_lie_self_ne_zero_L21

/-- `L₂₁` has nilpotency class `2`. -/
theorem nilpotencyClass_L21 : RightLeibnizAlgebra.nilpotencyClass ℂ L21 = 2 :=
  nilpotencyClass_eq_two_of_support gamma21 3
    (fun _ _ s hs ↦ by fin_cases s <;> simp_all)
    (fun i _ _ hi ↦ by fin_cases i <;> simp_all)
    exists_lie_self_ne_zero_L21

/-- `L₂₁` is nilpotent. -/
theorem isNilpotent_L21 : RightLeibnizAlgebra.IsNilpotent ℂ L21 :=
  isNilpotent_of_nilpotencyClass_eq_succ nilpotencyClass_L21

/-- Identically zero structure-constant tensor for the 4-dimensional abelian Lie/Leibniz algebra. -/
@[expose] def gammaAbelian (_ _ _ : Fin 4) : ℂ := 0

@[simp] theorem gammaAbelian_apply (i j k : Fin 4) : gammaAbelian i j k = 0 := rfl

/-- The 4-dimensional abelian complex right Leibniz (and Lie) algebra. -/
abbrev AbelianFour : Type := Alg4 gammaAbelian

/-- Right Leibniz identity for `gammaAbelian`. -/
scoped instance instIsRightLeibnizBilinGammaAbelian :
    LinearMap.IsRightLeibnizBilin (LinearMap.rightLeibnizTableBracket gammaAbelian) :=
  isRightLeibnizBilin_of_threshold gammaAbelian 0 (by simp) (by simp)

/-- `AbelianFour` is abelian. -/
theorem isAbelian_abelianFour : RightLeibnizAlgebra.IsAbelian ℂ AbelianFour :=
  RightLeibnizAlgebra.isAbelian_iff.mpr fun _ _ ↦ by
    ext s
    simp [LinearMap.rightLeibnizTableBracket_apply]

/-- `AbelianFour` is nilpotent. -/
theorem isNilpotent_abelianFour : RightLeibnizAlgebra.IsNilpotent ℂ AbelianFour :=
  isAbelian_abelianFour.isNilpotent

/-- `AbelianFour` has nilpotency class `1`. -/
theorem nilpotencyClass_abelianFour : RightLeibnizAlgebra.nilpotencyClass ℂ AbelianFour = 1 :=
  RightLeibnizAlgebra.nilpotencyClass_eq_one_iff.mpr isAbelian_abelianFour

end Papers.arxiv_2501_10887
