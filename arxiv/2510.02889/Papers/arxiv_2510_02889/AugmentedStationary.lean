module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Narahari
   Kasagatta Ramesh, Alireza Aghasi, "Delay-Tolerant Augmented-Consensus-based Distributed
   Directed Optimization", arXiv:2510.02889 (v1), https://arxiv.org/abs/2510.02889. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2510_02889.AugmentedBlockMatrix

import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit

/-!
# Essential Class Decomposition and Stationary Distribution of Augmented Consensus Matrices

Essential-class decomposition, irreducibility and primitivity on the essential block class,
nilpotency on its complement, and existence and uniqueness of the augmented stationary probability
vector:

1. **Essential class `essentialClass`**: `mem_essentialClass_iff`, `zero_mem_essentialClass`, and
   block upper-triangularity (`augConsensusMatrix_eq_zero_of_not_mem_mem`).
2. **Essential-class submatrix dynamics**: column-stochasticity, irreducibility
   (`submatrixClass_augConsensusMatrix_isIrreducible`), primitivity
   (`submatrixClass_augConsensusMatrix_isPrimitive`), and nilpotency on the complement
   (`pow_submatrixClass_compl_eq_zero`).
3. **Augmented stationary distribution**: `IsAugStationaryVec`,
   `existsUnique_isAugStationaryVec`, and `augStationaryVec` with positivity on `essentialClass`.
-/

@[expose] public section

open scoped Matrix NNReal

namespace Papers.arxiv_2510_02889

/-! ### 1. Essential-class decomposition and submatrix dynamics -/

section EssentialClass

/-- The essential class of augmented indices `(r, i) : Fin (τbar + 1) × Fin n`: all slot-`0` indices
`(0, i)` together with delayed slots `(r, i)` from which some positive-weight delayed edge
emanates at slot `s ≥ r`. -/
def essentialClass {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) : Set (Fin (τbar + 1) × Fin n) :=
  {a | a.1.1 = 0 ∨ ∃ s : Fin (τbar + 1), a.1.1 ≤ s.1 ∧ ∃ j, 0 < delayBlock C τ s.1 a.2 j}

/-- Definitional unfolding of `essentialClass`. -/
theorem essentialClass_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) :
    essentialClass C τ τbar =
      {a | a.1.1 = 0 ∨ ∃ s : Fin (τbar + 1), a.1.1 ≤ s.1 ∧ ∃ j, 0 < delayBlock C τ s.1 a.2 j} :=
  rfl

/-- Membership characterization for `essentialClass`. -/
@[simp, grind =]
theorem mem_essentialClass_iff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) (a : Fin (τbar + 1) × Fin n) :
    a ∈ essentialClass C τ τbar ↔
      a.1.1 = 0 ∨ ∃ s : Fin (τbar + 1), a.1.1 ≤ s.1 ∧ ∃ j, 0 < delayBlock C τ s.1 a.2 j :=
  Iff.rfl

/-- Every slot-`0` index `(0, i)` lies in `essentialClass C τ τbar`. -/
theorem zero_mem_essentialClass {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) (i : Fin n) : (0, i) ∈ essentialClass C τ τbar :=
  Or.inl rfl

/-- When `C` is nonnegative, `augConsensusMatrix C τ` has zero entries from `Eᶜ` into `E`, making
it block upper-triangular with respect to `E` and `Eᶜ`. -/
theorem augConsensusMatrix_eq_zero_of_not_mem_mem {n τbar : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) {τ : Fin n → Fin n → ℕ} {a b : Fin (τbar + 1) × Fin n}
    (ha : a ∉ essentialClass C τ τbar) (hb : b ∈ essentialClass C τ τbar) :
    augConsensusMatrix (τbar := τbar) C τ a b = 0 := by
  rw [mem_essentialClass_iff] at ha hb
  push Not at ha
  simp only [augConsensusMatrix_apply]
  split_ifs with h0 h1
  · exact le_antisymm (ha.2 a.1 le_rfl b.2) (delayBlock_nonneg hC τ a.1.1 a.2 b.2)
  · by_cases hij : a.2 = b.2
    · exfalso
      rcases hb with hb0 | ⟨s, hbs, j, hpos⟩
      · omega
      · exact not_lt_of_ge (ha.2 s (by omega) j) (hij ▸ hpos)
    · simp [hij]
  · rfl

/-- The principal submatrix of `augConsensusMatrix C τ` on `essentialClass C τ τbar` is
column-stochastic whenever `C` is column-stochastic and delays are bounded by `τbar`. -/
theorem submatrixClass_augConsensusMatrix_mem_colStochastic {n τbar : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    [Fintype (essentialClass C τ τbar)] [DecidableEq (essentialClass C τ τbar)] :
    Matrix.submatrixClass (augConsensusMatrix (τbar := τbar) C τ) (essentialClass C τ τbar) ∈
      Matrix.colStochastic ℝ (essentialClass C τ τbar) := by
  have haug := augConsensusMatrix_mem_colStochastic (τbar := τbar) hC hτ
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun a b ↦ Matrix.nonneg_of_mem_colStochastic haug, fun b ↦ ?_⟩
  let E := essentialClass C τ τbar
  let T : Finset (Fin (τbar + 1) × Fin n) :=
    (Finset.univ : Finset E).map ⟨Subtype.val, Subtype.coe_injective⟩
  have hsum_T : ∑ a : E, Matrix.submatrixClass (augConsensusMatrix (τbar := τbar) C τ) E a b =
      ∑ a ∈ T, augConsensusMatrix (τbar := τbar) C τ a b.1 := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun a _ ↦ rfl
  rw [hsum_T]
  have hsum_univ : ∑ a ∈ T, augConsensusMatrix (τbar := τbar) C τ a b.1 =
      ∑ a : Fin (τbar + 1) × Fin n, augConsensusMatrix (τbar := τbar) C τ a b.1 := by
    refine Finset.sum_subset (Finset.subset_univ T) fun a _ haT ↦ ?_
    have haE : a ∉ E := fun ha ↦ haT (Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩)
    exact augConsensusMatrix_eq_zero_of_not_mem_mem
      (fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hC) haE b.2
  rw [hsum_univ]
  exact Matrix.sum_col_of_mem_colStochastic haug b.1

private lemma submatrixClass_pow_chain {n τbar : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (τ : Fin n → Fin n → ℕ)
    [Fintype (essentialClass C τ τbar)] [DecidableEq (essentialClass C τ τbar)]
    {s : Fin (τbar + 1)} {i j' : Fin n} (hs : 0 < delayBlock C τ s.1 i j') :
    ∀ d : ℕ, ∀ (t₁ t₂ : Fin (τbar + 1)) (ht₁ : (t₁, i) ∈ essentialClass C τ τbar)
      (ht₂ : (t₂, i) ∈ essentialClass C τ τbar),
      t₁.1 ≤ t₂.1 → t₂.1 ≤ s.1 → t₂.1 - t₁.1 = d →
      0 < (Matrix.submatrixClass (augConsensusMatrix (τbar := τbar) C τ)
        (essentialClass C τ τbar) ^ d) ⟨(t₁, i), ht₁⟩ ⟨(t₂, i), ht₂⟩ := by
  let E := essentialClass C τ τbar
  let B := Matrix.submatrixClass (augConsensusMatrix (τbar := τbar) C τ) E
  have hBnn : ∀ a b : E, 0 ≤ B a b := fun a b ↦ augConsensusMatrix_nonneg hC τ a.1 b.1
  intro d
  induction d with
  | zero =>
    intro t₁ t₂ ht₁ ht₂ hle _ hdiff
    have heq : t₁ = t₂ := Fin.ext (by omega)
    subst heq
    have hsub : (⟨(t₁, i), ht₁⟩ : E) = ⟨(t₁, i), ht₂⟩ := Subtype.ext rfl
    rw [hsub, pow_zero, Matrix.one_apply_eq]
    exact zero_lt_one
  | succ d ih =>
    intro t₁ t₂ ht₁ ht₂ hle hts hdiff
    have ht₁_lt : t₁.1 < τbar := by have := s.2; omega
    let t₁' : Fin (τbar + 1) := ⟨t₁.1 + 1, Nat.lt_succ_of_le (by omega)⟩
    have ht₁' : (t₁', i) ∈ E := Or.inr ⟨s, by dsimp [t₁']; omega, j', hs⟩
    have hstep : 0 < B ⟨(t₁, i), ht₁⟩ ⟨(t₁', i), ht₁'⟩ := by
      change 0 < augConsensusMatrix (τbar := τbar) C τ (t₁, i) (t₁', i)
      simp [augConsensusMatrix_apply, t₁']
    have hih := ih t₁' t₂ ht₁' ht₂ (by dsimp [t₁']; omega) hts (by dsimp [t₁']; omega)
    rw [show d + 1 = 1 + d by omega]
    exact Matrix.pow_apply_add_pos_of_pos hBnn (by simpa using hstep) hih

/-- If `C` is irreducible and all delays are bounded by `τbar`, then the principal submatrix of
`augConsensusMatrix C τ` on `essentialClass C τ τbar` is irreducible. -/
theorem submatrixClass_augConsensusMatrix_isIrreducible {n τbar : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ}
    (hτ : ∀ i j, τ i j ≤ τbar) :
    (Matrix.submatrixClass (augConsensusMatrix (τbar := τbar) C τ)
      (essentialClass C τ τbar)).IsIrreducible := by
  classical
  let E := essentialClass C τ τbar
  let B := Matrix.submatrixClass (augConsensusMatrix (τbar := τbar) C τ) E
  have hCnn : ∀ i j, 0 ≤ C i j := hC_irr.nonneg
  have hBnn : ∀ a b : E, 0 ≤ B a b := fun a b ↦ augConsensusMatrix_nonneg hCnn τ a.1 b.1
  rw [Matrix.isIrreducible_iff_forall_hasAccess hBnn]
  have hdirect : ∀ i j : Fin n, 0 < C i j →
      Matrix.HasAccess B ⟨(0, i), zero_mem_essentialClass C τ τbar i⟩
        ⟨(0, j), zero_mem_essentialClass C τ τbar j⟩ := by
    intro i j hij
    let s : Fin (τbar + 1) := ⟨τ i j, Nat.lt_succ_of_le (hτ i j)⟩
    have hs_pos : 0 < delayBlock C τ s.1 i j := by simp [s, hij]
    have hsE : (s, i) ∈ E := Or.inr ⟨s, le_rfl, j, hs_pos⟩
    have hchain := submatrixClass_pow_chain hCnn τ hs_pos s.1 0 s
      (zero_mem_essentialClass C τ τbar i) hsE (Nat.zero_le _) le_rfl (by simp)
    have hjump : 0 < B ⟨(s, i), hsE⟩ ⟨(0, j), zero_mem_essentialClass C τ τbar j⟩ := by
      change 0 < augConsensusMatrix (τbar := τbar) C τ (s, i) (0, j)
      simpa [augConsensusMatrix_apply] using hs_pos
    exact ⟨s.1 + 1, Nat.succ_pos _,
      Matrix.pow_apply_add_pos_of_pos hBnn hchain (by simpa using hjump)⟩
  have hslot0 : ∀ i j : Fin n,
      Matrix.HasAccess B ⟨(0, i), zero_mem_essentialClass C τ τbar i⟩
        ⟨(0, j), zero_mem_essentialClass C τ τbar j⟩ := by
    intro i j
    obtain ⟨m, hm1, hm_pos⟩ := hC_irr.hasAccess i j
    induction m generalizing i j with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos'
      · exact hdirect i j (by simpa using hm_pos)
      · rw [pow_succ, Matrix.mul_apply] at hm_pos
        obtain ⟨l, _, hl⟩ := (Finset.sum_pos_iff_of_nonneg fun l _ ↦
          mul_nonneg (Matrix.pow_apply_nonneg hCnn m i l) (hCnn l j)).mp hm_pos
        have hil : 0 < (C ^ m) i l := lt_of_le_of_ne (Matrix.pow_apply_nonneg hCnn m i l)
          fun h0 ↦ by simp [← h0] at hl
        have hlj : 0 < C l j := lt_of_le_of_ne (hCnn l j) fun h0 ↦ by simp [← h0] at hl
        exact (ih i l hm_pos' hil).trans hBnn (hdirect l j hlj)
  intro a b
  have ha_reach : ∃ j' : Fin n,
      Matrix.HasAccess B a ⟨(0, j'), zero_mem_essentialClass C τ τbar j'⟩ := by
    rcases a.2 with ha0 | ⟨s, has, j', hs_pos⟩
    · refine ⟨a.1.2, ?_⟩
      have ha_eq : a = ⟨(0, a.1.2), zero_mem_essentialClass C τ τbar a.1.2⟩ :=
        Subtype.ext (Prod.ext (Fin.ext ha0) rfl)
      rw [ha_eq]
      exact hslot0 a.1.2 a.1.2
    · have hsE : (s, a.1.2) ∈ E := Or.inr ⟨s, le_rfl, j', hs_pos⟩
      have hchain := submatrixClass_pow_chain hCnn τ hs_pos (s.1 - a.1.1.1) a.1.1 s
        a.2 hsE has le_rfl rfl
      have hjump : 0 < B ⟨(s, a.1.2), hsE⟩ ⟨(0, j'), zero_mem_essentialClass C τ τbar j'⟩ := by
        change 0 < augConsensusMatrix (τbar := τbar) C τ (s, a.1.2) (0, j')
        simpa [augConsensusMatrix_apply] using hs_pos
      exact ⟨j', s.1 - a.1.1.1 + 1, Nat.succ_pos _,
        Matrix.pow_apply_add_pos_of_pos hBnn hchain (by simpa using hjump)⟩
  obtain ⟨j', haj'⟩ := ha_reach
  have hj'b : Matrix.HasAccess B ⟨(0, j'), zero_mem_essentialClass C τ τbar j'⟩ b := by
    rcases b.2 with hb0 | ⟨s, hbs, j₂, hs_pos⟩
    · have hb_eq : b = ⟨(0, b.1.2), zero_mem_essentialClass C τ τbar b.1.2⟩ :=
        Subtype.ext (Prod.ext (Fin.ext hb0) rfl)
      rw [hb_eq]
      exact hslot0 j' b.1.2
    · obtain ⟨m, hm1, hm⟩ := hslot0 j' b.1.2
      have hchain := submatrixClass_pow_chain hCnn τ hs_pos b.1.1.1 0 b.1.1
        (zero_mem_essentialClass C τ τbar b.1.2) b.2 (Nat.zero_le _) hbs (by simp)
      refine ⟨m + b.1.1.1, by omega, Matrix.pow_apply_add_pos_of_pos hBnn hm hchain⟩
  exact haj'.trans hBnn hj'b

/-- If `C` is irreducible, all delays are bounded by `τbar`, and at least one agent has a positive
zero-delay self-loop, then the essential-class principal submatrix of `augConsensusMatrix C τ` is
primitive. -/
theorem submatrixClass_augConsensusMatrix_isPrimitive {n τbar : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ}
    (hτ : ∀ i j, τ i j ≤ τbar) (hdiag : ∃ i₀ : Fin n, 0 < delayBlock C τ 0 i₀ i₀)
    [Fintype (essentialClass C τ τbar)] [DecidableEq (essentialClass C τ τbar)] :
    (Matrix.submatrixClass (augConsensusMatrix (τbar := τbar) C τ)
      (essentialClass C τ τbar)).IsPrimitive := by
  obtain ⟨i₀, hi₀⟩ := hdiag
  refine Matrix.isPrimitive_of_isIrreducible_of_pos_diag
    (submatrixClass_augConsensusMatrix_isIrreducible hC_irr hτ)
    ⟨⟨(0, i₀), zero_mem_essentialClass C τ τbar i₀⟩, ?_⟩
  simpa [Matrix.submatrixClass_apply, augConsensusMatrix_apply] using hi₀

/-- Nilpotency on the complement of `essentialClass C τ τbar`: raising the complement principal
submatrix to power `τbar + 1` gives `0`. -/
theorem pow_submatrixClass_compl_eq_zero {n τbar : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    [Fintype ↥(essentialClass C τ τbar)ᶜ] [DecidableEq ↥(essentialClass C τ τbar)ᶜ] :
    (Matrix.submatrixClass (augConsensusMatrix (τbar := τbar) C τ)
      (essentialClass C τ τbar)ᶜ) ^ (τbar + 1) = 0 := by
  let E := essentialClass C τ τbar
  let M := Matrix.submatrixClass (augConsensusMatrix (τbar := τbar) C τ) Eᶜ
  have hshift : ∀ (k : ℕ) (a b : ↥Eᶜ), (M ^ k) a b ≠ 0 → b.1.1.1 = a.1.1.1 + k := by
    intro k
    induction k with
    | zero =>
      intro a b hab
      rw [pow_zero] at hab
      by_cases heq : a = b
      · subst heq; simp
      · simp [heq] at hab
    | succ k ih =>
      intro a b hab
      rw [pow_succ, Matrix.mul_apply] at hab
      obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
      have h1 := ih a x (left_ne_zero_of_mul hx)
      have h2 : M x b ≠ 0 := right_ne_zero_of_mul hx
      have hb0 : b.1.1.1 ≠ 0 := fun hb_zero ↦
        b.2 (Or.inl hb_zero)
      have hstep : b.1.1.1 = x.1.1.1 + 1 := by
        by_contra hne
        exact h2 (by
          change augConsensusMatrix (τbar := τbar) C τ x.1 b.1 = 0
          simp [augConsensusMatrix_apply, hb0, hne])
      omega
  ext a b
  rw [Matrix.zero_apply]
  by_contra hne
  have heq := hshift (τbar + 1) a b hne
  have hlt : b.1.1.1 < τbar + 1 := b.1.1.2
  omega

end EssentialClass

/-! ### 2. Augmented stationary distribution -/

section StationaryDistribution

/-- Predicate characterizing normalized stationary probability vectors `π` of
`augConsensusMatrix C τ`. -/
def IsAugStationaryVec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) (π : Fin (τbar + 1) × Fin n → ℝ) : Prop :=
  (∀ a, 0 ≤ π a) ∧ (∑ a, π a = 1) ∧ augConsensusMatrix (τbar := τbar) C τ *ᵥ π = π

/-- Definitional unfolding of `IsAugStationaryVec`. -/
theorem isAugStationaryVec_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) (π : Fin (τbar + 1) × Fin n → ℝ) :
    IsAugStationaryVec C τ τbar π ↔
      (∀ a, 0 ≤ π a) ∧ (∑ a, π a = 1) ∧ augConsensusMatrix (τbar := τbar) C τ *ᵥ π = π :=
  Iff.rfl

/-- Characterization of `IsAugStationaryVec`. -/
@[simp, grind =]
theorem isAugStationaryVec_iff {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) (π : Fin (τbar + 1) × Fin n → ℝ) :
    IsAugStationaryVec C τ τbar π ↔
      (∀ a, 0 ≤ π a) ∧ (∑ a, π a = 1) ∧ augConsensusMatrix (τbar := τbar) C τ *ᵥ π = π :=
  Iff.rfl

private lemma mulVec_eq_self_compl_zero {n τbar : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (τ : Fin n → Fin n → ℕ) {v : Fin (τbar + 1) × Fin n → ℝ}
    (hv : augConsensusMatrix (τbar := τbar) C τ *ᵥ v = v) :
    ∀ a ∉ essentialClass C τ τbar, v a = 0 := by
  classical
  let E := essentialClass C τ τbar
  let M := Matrix.submatrixClass (augConsensusMatrix (τbar := τbar) C τ) Eᶜ
  let v_c : ↥Eᶜ → ℝ := fun x ↦ v x.1
  have hMv : M *ᵥ v_c = v_c := by
    ext x
    have hx := congrFun hv x.1
    rw [Matrix.mulVec, dotProduct] at hx ⊢
    calc ∑ y : ↥Eᶜ, M x y * v_c y
        = ∑ y ∈ (Finset.univ : Finset ↥Eᶜ).map ⟨Subtype.val, Subtype.coe_injective⟩,
            augConsensusMatrix (τbar := τbar) C τ x.1 y * v y := by
          rw [Finset.sum_map]; rfl
      _ = ∑ y : Fin (τbar + 1) × Fin n,
            augConsensusMatrix (τbar := τbar) C τ x.1 y * v y := by
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
          have hyE : y ∈ E := by
            by_contra hyc
            exact hy (Finset.mem_map.mpr ⟨⟨y, hyc⟩, Finset.mem_univ _, rfl⟩)
          rw [augConsensusMatrix_eq_zero_of_not_mem_mem hC x.2 hyE, zero_mul]
      _ = v_c x := hx
  have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v_c = v_c := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hMv]
  have hzero : v_c = 0 := by
    have h := hpow (τbar + 1)
    rw [pow_submatrixClass_compl_eq_zero C τ, Matrix.zero_mulVec] at h
    exact h.symm
  intro a ha
  exact congrFun hzero ⟨a, ha⟩

/-- Existence and uniqueness of the stationary probability vector of `augConsensusMatrix C τ`,
which is strictly positive on `essentialClass C τ τbar` and vanishes outside it. -/
theorem existsUnique_isAugStationaryVec {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) :
    (∃! π : Fin (τbar + 1) × Fin n → ℝ, IsAugStationaryVec C τ τbar π) ∧
      ∀ π, IsAugStationaryVec C τ τbar π →
        ∀ a, (a ∈ essentialClass C τ τbar → 0 < π a) ∧
          (a ∉ essentialClass C τ τbar → π a = 0) := by
  classical
  let E := essentialClass C τ τbar
  let B := Matrix.submatrixClass (augConsensusMatrix (τbar := τbar) C τ) E
  have _ : Nonempty E := ⟨⟨(0, 0), zero_mem_essentialClass C τ τbar 0⟩⟩
  have hBcol := submatrixClass_augConsensusMatrix_mem_colStochastic (τbar := τbar) hC hτ
  have hBrow : Bᵀ ∈ Matrix.rowStochastic ℝ E :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hBcol
  have hBirr : B.IsIrreducible := submatrixClass_augConsensusMatrix_isIrreducible hC_irr hτ
  have hBTirr : Bᵀ.IsIrreducible := hBirr.transpose
  obtain ⟨πE, ⟨hπE_pos, hπE_sum, hπE_eq⟩, hπE_uniq⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hBrow hBTirr
  rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose] at hπE_eq
  let π₀ : Fin (τbar + 1) × Fin n → ℝ := fun a ↦ if h : a ∈ E then πE ⟨a, h⟩ else 0
  have hπ₀_nn : ∀ a, 0 ≤ π₀ a := fun a ↦ by
    dsimp [π₀]; split_ifs with ha
    · exact (hπE_pos ⟨a, ha⟩).le
    · exact le_rfl
  have hπ₀_sum : ∑ a, π₀ a = 1 := by
    have hsumE : ∑ a : Fin (τbar + 1) × Fin n, π₀ a = ∑ e : E, πE e := by
      have hsub : (Finset.univ.filter (· ∈ E)) =
          (Finset.univ : Finset E).map ⟨Subtype.val, Subtype.coe_injective⟩ := by
        ext a; simp
      calc ∑ a : Fin (τbar + 1) × Fin n, π₀ a
          = ∑ a : Fin (τbar + 1) × Fin n, if a ∈ E then π₀ a else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            dsimp [π₀]; split_ifs with hE <;> rfl
        _ = ∑ a ∈ Finset.univ.filter (· ∈ E), π₀ a := (Finset.sum_filter _ _).symm
        _ = ∑ e : E, πE e := by
            rw [hsub, Finset.sum_map]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            dsimp [π₀]
            split_ifs with hE
            · rfl
            · exact absurd e.2 hE
    rw [hsumE, hπE_sum]
  have hπ₀_fix : augConsensusMatrix (τbar := τbar) C τ *ᵥ π₀ = π₀ := by
    ext a
    by_cases ha : a ∈ E
    · rw [Matrix.mulVec, dotProduct]
      have h1 : ∑ b : Fin (τbar + 1) × Fin n,
          augConsensusMatrix (τbar := τbar) C τ a b * π₀ b =
          ∑ b : E, B ⟨a, ha⟩ b * πE b := by
        calc ∑ b : Fin (τbar + 1) × Fin n,
              augConsensusMatrix (τbar := τbar) C τ a b * π₀ b
            = ∑ b : Fin (τbar + 1) × Fin n,
                if b ∈ E then augConsensusMatrix (τbar := τbar) C τ a b * π₀ b else 0 :=
              Finset.sum_congr rfl fun b _ ↦ by by_cases hb : b ∈ E <;> simp [π₀, hb]
          _ = ∑ b : E, B ⟨a, ha⟩ b * πE b := by
              rw [← Finset.sum_filter]
              have hmap : (Finset.univ.filter (· ∈ E)) =
                  (Finset.univ : Finset E).map ⟨Subtype.val, Subtype.coe_injective⟩ := by
                ext b; simp
              rw [hmap, Finset.sum_map]
              exact Finset.sum_congr rfl fun b _ ↦ by simp [B, π₀, b.2]
      rw [h1]
      have h2 := congrFun hπE_eq ⟨a, ha⟩
      simpa [Matrix.mulVec, dotProduct, π₀, ha] using h2
    · rw [Matrix.mulVec, dotProduct]
      have hzero : ∑ b : Fin (τbar + 1) × Fin n,
          augConsensusMatrix (τbar := τbar) C τ a b * π₀ b = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by
          by_cases hb : b ∈ E
          · rw [augConsensusMatrix_eq_zero_of_not_mem_mem
              (fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hC) ha hb, zero_mul]
          · simp [π₀, hb]
      rw [hzero]
      simp [π₀, ha]
  have huniq : ∀ π, IsAugStationaryVec C τ τbar π → π = π₀ := by
    intro π ⟨hπ_nn, hπ_sum, hπ_fix⟩
    have hcompl := mulVec_eq_self_compl_zero
      (fun _ _ ↦ Matrix.nonneg_of_mem_colStochastic hC) τ hπ_fix
    let π_E : E → ℝ := fun e ↦ π e.1
    have hπE_fix' : π_E ᵥ* Bᵀ = π_E := by
      rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      ext e
      have he := congrFun hπ_fix e.1
      rw [Matrix.mulVec, dotProduct] at he ⊢
      have hsub : ∑ b : E, B e b * π_E b =
          ∑ b : Fin (τbar + 1) × Fin n, augConsensusMatrix (τbar := τbar) C τ e.1 b * π b := by
        calc ∑ b : E, B e b * π_E b
            = ∑ b ∈ (Finset.univ : Finset E).map ⟨Subtype.val, Subtype.coe_injective⟩,
                augConsensusMatrix (τbar := τbar) C τ e.1 b * π b := by
              rw [Finset.sum_map]; rfl
          _ = ∑ b : Fin (τbar + 1) × Fin n,
                augConsensusMatrix (τbar := τbar) C τ e.1 b * π b := by
              refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
              have hbE : b ∉ E := fun h ↦
                hb (Finset.mem_map.mpr ⟨⟨b, h⟩, Finset.mem_univ _, rfl⟩)
              rw [hcompl b hbE, mul_zero]
      rw [hsub]
      exact he
    have hπE_sum' : ∑ e : E, π_E e = 1 := by
      calc ∑ e : E, π_E e
          = ∑ b ∈ (Finset.univ : Finset E).map ⟨Subtype.val, Subtype.coe_injective⟩, π b := by
            rw [Finset.sum_map]; rfl
        _ = ∑ b : Fin (τbar + 1) × Fin n, π b := by
            refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
            have hbE : b ∉ E := fun h ↦
              hb (Finset.mem_map.mpr ⟨⟨b, h⟩, Finset.mem_univ _, rfl⟩)
            exact hcompl b hbE
        _ = 1 := hπ_sum
    have hπE_ne : π_E ≠ 0 := fun h ↦ by simp [h] at hπE_sum'
    have hstat := (Matrix.stationaryVec_eq_inv_sum_smul_of_vecMul_eq hBTirr hπE_pos hπE_sum
      (by rwa [← Matrix.mulVec_transpose, Matrix.transpose_transpose]) hπE_ne hπE_fix').2
    rw [hπE_sum', inv_one, one_smul] at hstat
    ext a
    by_cases ha : a ∈ E
    · have hval := congrFun hstat ⟨a, ha⟩
      simpa [π_E, π₀, ha] using hval
    · rw [hcompl a ha]
      simp [π₀, ha]
  refine ⟨⟨π₀, ⟨hπ₀_nn, hπ₀_sum, hπ₀_fix⟩, huniq⟩, fun π hπ a ↦ ?_⟩
  have heq := huniq π hπ
  subst heq
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · dsimp [π₀]
    split_ifs with hE
    · exact hπE_pos ⟨a, hE⟩
    · exact absurd ha hE
  · dsimp [π₀]
    split_ifs with hE
    · exact absurd hE ha
    · rfl

/-- The canonical stationary probability vector of `augConsensusMatrix C τ` on
`Fin (τbar + 1) × Fin n`. -/
noncomputable def augStationaryVec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (τ : Fin n → Fin n → ℕ) (τbar : ℕ) : Fin (τbar + 1) × Fin n → ℝ := by
  classical
  exact if h : ∃ π : Fin (τbar + 1) × Fin n → ℝ, IsAugStationaryVec C τ τbar π
    then h.choose else 0

/-- Definitional unfolding of `augStationaryVec`. -/
theorem augStationaryVec_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → Fin n → ℕ)
    (τbar : ℕ) :
    augStationaryVec C τ τbar = by
      classical
      exact if h : ∃ π : Fin (τbar + 1) × Fin n → ℝ, IsAugStationaryVec C τ τbar π
        then h.choose else 0 := rfl

/-- `augStationaryVec C τ τbar` satisfies `IsAugStationaryVec` under column-stochasticity,
irreducibility, and bounded delays. -/
theorem augStationaryVec_spec {n τbar : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) (hC_irr : C.IsIrreducible)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) :
    IsAugStationaryVec C τ τbar (augStationaryVec C τ τbar) := by
  classical
  obtain ⟨⟨π, hπ, _⟩, _⟩ := existsUnique_isAugStationaryVec hC hC_irr hτ
  rw [augStationaryVec_def]
  split_ifs with h
  · exact h.choose_spec
  · exact absurd ⟨π, hπ⟩ h

/-- Uniqueness of `augStationaryVec`: any stationary probability vector of `augConsensusMatrix C τ`
equals `augStationaryVec C τ τbar`. -/
theorem eq_augStationaryVec_of_isAugStationaryVec {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    {π : Fin (τbar + 1) × Fin n → ℝ} (hπ : IsAugStationaryVec C τ τbar π) :
    π = augStationaryVec C τ τbar := by
  obtain ⟨⟨π₀, _, huniq⟩, _⟩ := existsUnique_isAugStationaryVec hC hC_irr hτ
  exact (huniq π hπ).trans (huniq _ (augStationaryVec_spec hC hC_irr hτ)).symm

/-- Nonnegativity of `augStationaryVec`. -/
theorem augStationaryVec_nonneg {n τbar : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) (hC_irr : C.IsIrreducible)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) (a : Fin (τbar + 1) × Fin n) :
    0 ≤ augStationaryVec C τ τbar a :=
  (augStationaryVec_spec hC hC_irr hτ).1 a

/-- Probability mass `∑ a, augStationaryVec C τ τbar a = 1`. -/
theorem sum_augStationaryVec {n τbar : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) (hC_irr : C.IsIrreducible)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) :
    ∑ a, augStationaryVec C τ τbar a = 1 :=
  (augStationaryVec_spec hC hC_irr hτ).2.1

/-- Fixed-point equation `augConsensusMatrix C τ *ᵥ augStationaryVec C τ τbar = ...`. -/
theorem augConsensusMatrix_mulVec_augStationaryVec {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) :
    augConsensusMatrix (τbar := τbar) C τ *ᵥ augStationaryVec C τ τbar =
      augStationaryVec C τ τbar :=
  (augStationaryVec_spec hC hC_irr hτ).2.2

/-- Strict positivity on `essentialClass` and vanishing on its complement for
`augStationaryVec`. -/
theorem augStationaryVec_pos_iff_mem {n τbar : ℕ} [NeZero n] {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C ∈ Matrix.colStochastic ℝ (Fin n)) (hC_irr : C.IsIrreducible)
    {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar) (a : Fin (τbar + 1) × Fin n) :
    0 < augStationaryVec C τ τbar a ↔ a ∈ essentialClass C τ τbar := by
  have hspec := (existsUnique_isAugStationaryVec hC hC_irr hτ).2
    (augStationaryVec C τ τbar) (augStationaryVec_spec hC hC_irr hτ) a
  constructor
  · intro hpos
    by_contra ha
    linarith [hspec.2 ha]
  · exact hspec.1

/-- Vanishing of `augStationaryVec` outside `essentialClass`. -/
theorem augStationaryVec_eq_zero_of_not_mem {n τbar : ℕ} [NeZero n]
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ Matrix.colStochastic ℝ (Fin n))
    (hC_irr : C.IsIrreducible) {τ : Fin n → Fin n → ℕ} (hτ : ∀ i j, τ i j ≤ τbar)
    {a : Fin (τbar + 1) × Fin n} (ha : a ∉ essentialClass C τ τbar) :
    augStationaryVec C τ τbar a = 0 :=
  ((existsUnique_isAugStationaryVec hC hC_irr hτ).2
    (augStationaryVec C τ τbar) (augStationaryVec_spec hC hC_irr hτ) a).2 ha

end StationaryDistribution

end Papers.arxiv_2510_02889
