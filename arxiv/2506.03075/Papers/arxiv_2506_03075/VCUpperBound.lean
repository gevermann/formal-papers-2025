module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Chornomaz, Yonatan Koren, Shay
   Moran, Tom Waknine, "Agnostic Learning under Targeted Poisoning: Optimal Rates and the Role
   of Randomness", arXiv:2506.03075 (v1), https://arxiv.org/abs/2506.03075. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03075.UpperBound

/-!
# VC-Class Agnostic Poisoning Upper Bound via Subsample Representatives

Subsample-and-exponential-weights randomized learner and private-randomness excess error upper
bound for Vapnik–Chervonenkis concept classes under instance-targeted data poisoning, proved under
standard Lean axioms.

## Main declarations
- `Papers.arxiv-2506.03075.subsample`, `Papers.arxiv-2506.03075.subsampleCard`,
  `Papers.arxiv-2506.03075.firstHalfSample`, `Papers.arxiv-2506.03075.secondHalfSample`,
  `Papers.arxiv-2506.03075.splitSampleEquiv`, `Papers.arxiv-2506.03075.pmfExpect_samplePMF_split`.
- `Papers.arxiv-2506.03075.seedIndex`, `Papers.arxiv-2506.03075.seedRescale`,
  `Papers.arxiv-2506.03075.vcSubsampleSize`, `Papers.arxiv-2506.03075.vcLearner`.
- `Papers.arxiv-2506.03075.predStability_vcLearner_le`,
  `Papers.arxiv-2506.03075.cleanExcessError_vcLearner_le`,
  `Papers.arxiv-2506.03075.excessError_vcLearner_le`,
  `Papers.arxiv-2506.03075.exists_learner_vc_upper_bound`.

## Source correspondence
Corresponds to `arXiv-version.tex` (`arXiv:2506.03075v1`)
Section 5.1.1: ordered subsample $S_J$ (line 1050) and `\label{Lem:Upper}` (lines 1052–1157).

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2506_03075

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Ordered Subsampling -/

/-- Ordered subsample $S_J$ indexed by the strictly increasing enumeration of $J \subseteq [n]$. -/
def subsample {Z : Type*} {n : ℕ} (S : Fin n → Z) (J : Finset (Fin n)) : Fin J.card → Z :=
  fun i ↦ S (J.orderEmbOfFin rfl i)
/-- Definitional expansion of `subsample`. -/
lemma subsample_def {Z : Type*} {n : ℕ} (S : Fin n → Z) (J : Finset (Fin n)) :
    subsample S J = fun i ↦ S (J.orderEmbOfFin rfl i) := rfl
/-- Coordinate evaluation of `subsample`. -/
@[simp, grind =] theorem subsample_apply {Z : Type*} {n : ℕ} (S : Fin n → Z) (J : Finset (Fin n))
    (i : Fin J.card) : subsample S J i = S (J.orderEmbOfFin rfl i) := rfl
/-- Projecting `samplePMF D n` along `subsample · J` yields `samplePMF D J.card`. -/
@[simp] theorem samplePMF_map_subsample {Z : Type*} (D : PMF Z) {n : ℕ} (J : Finset (Fin n)) :
    (samplePMF D n).map (fun S ↦ subsample S J) = samplePMF D J.card :=
  samplePMF_map_emb D (J.orderEmbOfFin rfl).toEmbedding
/-- Fixed-cardinality ordered subsample $S_J : \mathrm{Fin}\,k \to Z$ for $|J| = k$. -/
def subsampleCard {Z : Type*} {n k : ℕ} (S : Fin n → Z) (J : {J : Finset (Fin n) // J.card = k}) :
    Fin k → Z := fun i ↦ S (J.1.orderEmbOfFin J.2 i)
/-- Definitional expansion of `subsampleCard`. -/
lemma subsampleCard_def {Z : Type*} {n k : ℕ} (S : Fin n → Z)
    (J : {J : Finset (Fin n) // J.card = k}) :
    subsampleCard S J = fun i ↦ S (J.1.orderEmbOfFin J.2 i) := rfl
/-- Coordinate evaluation of `subsampleCard`. -/
@[simp, grind =] theorem subsampleCard_apply {Z : Type*} {n k : ℕ} (S : Fin n → Z)
    (J : {J : Finset (Fin n) // J.card = k}) (i : Fin k) :
    subsampleCard S J i = S (J.1.orderEmbOfFin J.2 i) := rfl
/-- Projecting `samplePMF D n` along `subsampleCard · J` yields `samplePMF D k`. -/
@[simp] theorem samplePMF_map_subsampleCard {Z : Type*} (D : PMF Z) {n k : ℕ}
    (J : {J : Finset (Fin n) // J.card = k}) :
    (samplePMF D n).map (fun S ↦ subsampleCard S J) = samplePMF D k :=
  samplePMF_map_emb D (J.1.orderEmbOfFin J.2).toEmbedding
/-- Samples agreeing on every index in $J$ have equal `subsampleCard` projections. -/
theorem subsampleCard_eq_of_forall_mem {Z : Type*} {n k : ℕ} {S S' : Fin n → Z}
    {J : {J : Finset (Fin n) // J.card = k}} (h : ∀ i ∈ J.1, S i = S' i) :
    subsampleCard S J = subsampleCard S' J := by
  ext j; exact h _ (Finset.orderEmbOfFin_mem J.1 J.2 j)
private lemma subsampleCard_eq_iff {Z : Type*} {n k : ℕ} (S S' : Fin n → Z)
    (J : {J : Finset (Fin n) // J.card = k}) :
    subsampleCard S J = subsampleCard S' J ↔ subsample S J.1 = subsample S' J.1 := by
  rcases J with ⟨J, rfl⟩; rfl

/-! ### 2. Sample Halves, Product Splitting, and Hamming-Ball Collision Bounds -/

/-- First half $S_1 : \mathrm{Fin}\,(n / 2) \to Z$ of an $n$-sample $S$. -/
def firstHalfSample {Z : Type*} {n : ℕ} (S : Fin n → Z) : Fin (n / 2) → Z :=
  fun i ↦ S ⟨i.1, by omega⟩
/-- Definitional expansion of `firstHalfSample`. -/
lemma firstHalfSample_def {Z : Type*} {n : ℕ} (S : Fin n → Z) :
    firstHalfSample S = fun i ↦ S ⟨i.1, by omega⟩ := rfl
/-- Coordinate evaluation of `firstHalfSample`. -/
@[simp, grind =] theorem firstHalfSample_apply {Z : Type*} {n : ℕ} (S : Fin n → Z)
    (i : Fin (n / 2)) : firstHalfSample S i = S ⟨i.1, by omega⟩ := rfl
/-- Second half $S_2 : \mathrm{Fin}\,(n - n / 2) \to Z$ of an $n$-sample $S$. -/
def secondHalfSample {Z : Type*} {n : ℕ} (S : Fin n → Z) : Fin (n - n / 2) → Z :=
  fun i ↦ S ⟨n / 2 + i.1, by omega⟩
/-- Definitional expansion of `secondHalfSample`. -/
lemma secondHalfSample_def {Z : Type*} {n : ℕ} (S : Fin n → Z) :
    secondHalfSample S = fun i ↦ S ⟨n / 2 + i.1, by omega⟩ := rfl
/-- Coordinate evaluation of `secondHalfSample`. -/
@[simp, grind =] theorem secondHalfSample_apply {Z : Type*} {n : ℕ} (S : Fin n → Z)
    (i : Fin (n - n / 2)) : secondHalfSample S i = S ⟨n / 2 + i.1, by omega⟩ := rfl
/-- Equivalence splitting `Fin n` into `Fin (n / 2)` and `Fin (n - n / 2)`. -/
def splitFinEquiv (n : ℕ) : Fin (n / 2) ⊕ Fin (n - n / 2) ≃ Fin n where
  toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨n / 2 + j.1, by omega⟩)
  invFun k := if h : k.1 < n / 2 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - n / 2, by omega⟩
  left_inv x := by
    rcases x with i | j
    · simp [i.2]
    · simp [show ¬(n / 2 + j.1 < n / 2) by omega]
  right_inv k := by
    dsimp; split_ifs with h
    · rfl
    · ext; dsimp; omega
/-- Equivalence splitting an $n$-sample into `(firstHalfSample S, secondHalfSample S)`. -/
def splitSampleEquiv (Z : Type*) (n : ℕ) :
    (Fin n → Z) ≃ (Fin (n / 2) → Z) × (Fin (n - n / 2) → Z) :=
  (Equiv.arrowCongr (splitFinEquiv n) (Equiv.refl Z)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin (n / 2)) (Fin (n - n / 2)) Z)
private lemma samplePMF_split_apply {Z : Type*} (D : PMF Z) (n : ℕ) (S : Fin n → Z) : samplePMF D n
    S = samplePMF D (n / 2) (firstHalfSample S) * samplePMF D (n - n / 2) (secondHalfSample S) := by
  simp only [samplePMF_apply]
  rw [← Equiv.prod_comp (splitFinEquiv n) (fun k ↦ D (S k)), Fintype.prod_sum_type]; rfl
/-- Fubini factorization for `(firstHalfSample S, secondHalfSample S)` under `samplePMF D n`. -/
theorem pmfExpect_samplePMF_split {Z : Type*} (D : PMF Z) (n : ℕ) {F : (Fin (n / 2) → Z) → (Fin (n -
    n / 2) → Z) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ S₁ S₂, |F S₁ S₂| ≤ C) : pmfExpect (samplePMF D n)
    (fun S ↦ F (firstHalfSample S) (secondHalfSample S)) = pmfExpect (samplePMF D (n / 2)) (fun S₁ ↦
    pmfExpect (samplePMF D (n - n / 2)) (fun S₂ ↦ F S₁ S₂)) := by
  let D₁ := samplePMF D (n / 2); let D₂ := samplePMF D (n - n / 2)
  have htsum : (∑' p : (Fin (n / 2) → Z) × (Fin (n - n / 2) → Z), D₁ p.1 * D₂ p.2) ≠ ⊤ := by
    rw [tsum_prod']; simp [ENNReal.tsum_mul_left, PMF.tsum_coe]
  have hsum : Summable (fun p : (Fin (n / 2) → Z) × (Fin (n - n / 2) → Z) ↦ (D₁ p.1).toReal * ((D₂
      p.2).toReal * F p.1 p.2)) := Summable.of_norm_bounded ((ENNReal.summable_toReal
      htsum).mul_right C) fun p ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg
      ENNReal.toReal_nonneg, ← mul_assoc, ← ENNReal.toReal_mul]
    exact mul_le_mul_of_nonneg_left (hF p.1 p.2) ENNReal.toReal_nonneg
  calc pmfExpect (samplePMF D n) (fun S ↦ F (firstHalfSample S) (secondHalfSample S))
    _ = ∑' S : Fin n → Z, (D₁ (firstHalfSample S)).toReal *
          ((D₂ (secondHalfSample S)).toReal * F (firstHalfSample S) (secondHalfSample S)) := by
        rw [pmfExpect_def]; congr 1; ext S
        rw [samplePMF_split_apply, ENNReal.toReal_mul, mul_assoc]
    _ = ∑' p : (Fin (n / 2) → Z) × (Fin (n - n / 2) → Z),
          (D₁ p.1).toReal * ((D₂ p.2).toReal * F p.1 p.2) :=
        (splitSampleEquiv Z n).tsum_eq (fun p ↦ (D₁ p.1).toReal * ((D₂ p.2).toReal * F p.1 p.2))
    _ = pmfExpect D₁ (fun S₁ ↦ pmfExpect D₂ (fun S₂ ↦ F S₁ S₂)) := by
        rw [hsum.tsum_prod' fun S₁ ↦
          (summable_pmf_mul_of_bdd hC fun S₂ ↦ hF S₁ S₂).mul_left (D₁ S₁).toReal]
        simp only [pmfExpect_def, tsum_mul_left]
private lemma card_ne_le_of_mem_hammingBall {Z : Type*} {n : ℕ} {η : ℝ} {S S' : Fin n → Z} (hS' : S'
    ∈ hammingBall η S) (inst : DecidablePred fun k : Fin n ↦ ¬(S k = S' k)) : ((@Finset.filter (Fin
    n) (fun k ↦ ¬(S k = S' k)) inst Finset.univ).card : ℝ) ≤ η * (n : ℝ) := by
  let cl : DecidablePred fun k : Fin n ↦ ¬(S k = S' k) := fun _ ↦ Classical.propDecidable _
  have heq : @Finset.filter (Fin n) _ inst Finset.univ = @Finset.filter (Fin n) _ cl Finset.univ :=
    by ext k; simp only [Finset.mem_filter]
  rw [heq]; rcases Nat.eq_zero_or_pos n with hn0 | hn
  · have hemp : @Finset.filter (Fin n) _ cl Finset.univ = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun k _ ↦ by have := k.2; omega
    rw [hemp, hn0]; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdist : (n : ℝ)⁻¹ * ((@Finset.filter (Fin n) _ cl Finset.univ).card : ℝ) ≤ η := by
      rwa [← normHammingDist_def, ← mem_hammingBall_iff]
    have hmul := mul_le_mul_of_nonneg_left hdist hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_comm] at hmul

/-- When $S' \in B_\eta(S)$, `firstHalfSample` differs in at most $\eta n$ coordinates. -/
theorem card_filter_firstHalfSample_ne_le {Z : Type*} [DecidableEq Z] {n : ℕ} {η : ℝ}
    {S S' : Fin n → Z} (hS' : S' ∈ hammingBall η S) : ((Finset.univ.filter fun i : Fin (n / 2) ↦
      firstHalfSample S i ≠ firstHalfSample S' i).card : ℝ) ≤ η * (n : ℝ) :=
  (Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun i : Fin (n / 2) ↦ (⟨i.1, by omega⟩ : Fin n))
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))).trans
    (card_ne_le_of_mem_hammingBall hS' _)

/-- If $S' \in B_\eta(S)$ and $\eta \ge 0$, `secondHalfSample S'` lies in $B_{2\eta}$ around
`secondHalfSample S`. -/
theorem secondHalfSample_mem_hammingBall {Z : Type*} {n : ℕ} {η : ℝ} (hη : 0 ≤ η) {S S' : Fin n → Z}
    (hS' : S' ∈ hammingBall η S) : secondHalfSample S' ∈ hammingBall (2 * η) (secondHalfSample S) :=
    by
  rw [mem_hammingBall_iff, normHammingDist_def]
  let inst2 : DecidablePred (fun j : Fin (n - n / 2) ↦ ¬(secondHalfSample S j = secondHalfSample S'
    j)) := fun _ ↦ Classical.propDecidable _
  let instFull : DecidablePred (fun k : Fin n ↦ ¬(S k = S' k)) := fun _ ↦ Classical.propDecidable _
  rcases Nat.eq_zero_or_pos (n - n / 2) with hn2_zero | hn2_pos
  · have hemp : @Finset.filter (Fin (n - n / 2)) _ inst2 Finset.univ = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j _ ↦ by have := j.2; omega
    change ((n - n / 2 : ℕ) : ℝ)⁻¹ *
      ((@Finset.filter (Fin (n - n / 2)) _ inst2 Finset.univ).card : ℝ) ≤ 2 * η
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
  · have hn2_rpos : (0 : ℝ) < ((n - n / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hn2_pos
    have hn_le : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - n / 2))
    have hcard : (@Finset.filter (Fin (n - n / 2)) _ inst2 Finset.univ).card ≤ (@Finset.filter (Fin
        n) _ instFull Finset.univ).card :=
      Finset.card_le_card_of_injOn (fun j : Fin (n - n / 2) ↦ (⟨n / 2 + j.1, by omega⟩ : Fin n))
        (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    have hcard_r : ((@Finset.filter (Fin (n - n / 2)) _ inst2 Finset.univ).card : ℝ) ≤ 2 * η * ((n -
        n / 2 : ℕ) : ℝ) := (Nat.cast_le.mpr hcard).trans ((card_ne_le_of_mem_hammingBall hS'
      instFull).trans (by nlinarith))
    change ((n - n / 2 : ℕ) : ℝ)⁻¹ *
      ((@Finset.filter (Fin (n - n / 2)) _ inst2 Finset.univ).card : ℝ) ≤ 2 * η
    exact (mul_le_mul_of_nonneg_left hcard_r (inv_nonneg.mpr hn2_rpos.le)).trans_eq
      (by field_simp [hn2_rpos.ne'])

/-- Uniform $k$-subsample collision bound over `(Finset.univ : Finset (Fin n₁)).powersetCard k`. -/
theorem avg_powersetCard_subsample_ne_le {Z : Type*} [DecidableEq Z] {n₁ k : ℕ} (hk : 1 ≤ k) (hkn₁ :
    k ≤ n₁) (S₁ S₁' : Fin n₁ → Z) : (((Finset.univ : Finset (Fin n₁)).powersetCard k).card : ℝ)⁻¹ *
    (∑ J ∈ (Finset.univ : Finset (Fin n₁)).powersetCard k, if subsample S₁ J = subsample S₁' J then
    (0 : ℝ) else 1) ≤ (k : ℝ) * ((Finset.univ.filter fun i : Fin n₁ ↦ S₁ i ≠ S₁' i).card : ℝ) / (n₁
    : ℝ) := by
  set P := (Finset.univ : Finset (Fin n₁)).powersetCard k
  let I : Finset (Fin n₁) := Finset.univ.filter fun i : Fin n₁ ↦ S₁ i ≠ S₁' i
  have hn₁ : 1 ≤ n₁ := hk.trans hkn₁; have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  have hP_card : P.card = n₁.choose k := by simp [P]
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := hP_card ▸ Nat.cast_pos.mpr (Nat.choose_pos hkn₁)
  have hpt : ∀ J ∈ P, (if subsample S₁ J = subsample S₁' J then (0 : ℝ) else 1) ≤ ∑ i ∈ I, if i ∈ J
      then (1 : ℝ) else 0 := fun J _ ↦ by
    split_ifs with hEq; · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    obtain ⟨i₀, hi₀J, hi₀ne⟩ : ∃ i ∈ J, S₁ i ≠ S₁' i := by
      by_contra hall; push Not at hall
      exact hEq (by ext j; exact hall _ (Finset.orderEmbOfFin_mem J rfl j))
    exact (le_of_eq (by simp [hi₀J] : (1 : ℝ) = if i₀ ∈ J then 1 else 0)).trans
      (Finset.single_le_sum (f := fun i ↦ if i ∈ J then (1 : ℝ) else 0)
        (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀ne⟩))
  have h_each_i : ∀ i : Fin n₁, (∑ J ∈ P, if i ∈ J then (1 : ℝ) else 0) ≤ ((n₁ - 1).choose (k - 1) :
      ℝ) := fun i ↦ by
    rw [Finset.sum_boole]
    have hcard_le : (P.filter fun J ↦ i ∈ J).card ≤ ((Finset.univ.erase i).powersetCard (k -
        1)).card := Finset.card_le_card_of_injOn (fun J : Finset (Fin n₁) ↦ J.erase i) (fun J hJ ↦
        by
          obtain ⟨hJP, hiJ⟩ := Finset.mem_filter.mp hJ
          exact Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp
            hx).1, Finset.mem_univ x⟩,
              by rw [Finset.card_erase_of_mem hiJ, (Finset.mem_powersetCard.mp hJP).2]⟩)
        fun J₁ hJ₁ J₂ hJ₂ hEq ↦ by
          dsimp at hEq
          rw [← Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hJ₁)).2, hEq,
            Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hJ₂)).2]
    exact_mod_cast hcard_le.trans_eq (by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin])
  have hsum_le : (∑ J ∈ P, if subsample S₁ J = subsample S₁' J then (0 : ℝ) else 1) ≤ (I.card : ℝ) *
      ((n₁ - 1).choose (k - 1) : ℝ) := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_comm]; exact (Finset.sum_le_sum fun i _ ↦ h_each_i i).trans_eq (by simp)
  have hchoose_id : (n₁ : ℝ) * ((n₁ - 1).choose (k - 1) : ℝ) = (P.card : ℝ) * (k : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq (n₁ - 1) (k - 1)
    rw [Nat.sub_add_cancel hn₁, Nat.sub_add_cancel hk, ← hP_card] at hnat; exact_mod_cast hnat
  refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hP_pos.le)).trans_eq ?_
  rw [eq_div_iff hn₁_pos.ne', show (P.card : ℝ)⁻¹ * ((I.card : ℝ) * ((n₁ - 1).choose (k - 1) : ℝ)) *
      (n₁ : ℝ) = (P.card : ℝ)⁻¹ * ((n₁ : ℝ) * ((n₁ - 1).choose (k - 1) : ℝ)) * (I.card : ℝ) by ring,
    hchoose_id, ← mul_assoc, inv_mul_cancel₀ hP_pos.ne', one_mul]

/-! ### 3. Seed Splitting and the Subsample-Representative VC Learner -/

/-- Partition index `j ∈ Fin M` extracted from $r \in [0, 1]$ across $M \ge 1$ equal intervals. -/
def seedIndex {M : ℕ} (hM : 1 ≤ M) (r : ℝ) : Fin M := ⟨min (M - 1) ⌊(M : ℝ) * max 0 r⌋₊, by omega⟩
/-- Definitional expansion of `seedIndex`. -/
lemma seedIndex_def {M : ℕ} (hM : 1 ≤ M) (r : ℝ) :
    seedIndex hM r = ⟨min (M - 1) ⌊(M : ℝ) * max 0 r⌋₊, by omega⟩ := rfl
/-- Local affine rescaling $M r - j$ on the $j$-th subinterval $(j / M, (j + 1) / M)$. -/
def seedRescale (M : ℕ) (j : ℕ) (r : ℝ) : ℝ := (M : ℝ) * r - (j : ℝ)
/-- Definitional expansion of `seedRescale`. -/
lemma seedRescale_def (M : ℕ) (j : ℕ) (r : ℝ) : seedRescale M j r = (M : ℝ) * r - (j : ℝ) := rfl
private def seedCell (M : ℕ) (j : Fin M) : Set ℝ := Set.Ioo ((j.1 : ℝ) / (M : ℝ)) (((j.1 : ℝ) + 1) /
  (M : ℝ))
private lemma seedIndex_eq_of_mem_seedCell {M : ℕ} (hM : 1 ≤ M) {j : Fin M} {r : ℝ} (hr : r ∈
    seedCell M j) : seedIndex hM r = j := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM; obtain ⟨hl, hu⟩ := hr
  have hr_pos : 0 < r := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg j.1) hM_pos.le) hl
  have hMr_gt : (j.1 : ℝ) < (M : ℝ) * r := (mul_div_cancel₀ (j.1 : ℝ) hM_pos.ne') ▸
    mul_lt_mul_of_pos_left hl hM_pos
  have hMr_lt : (M : ℝ) * r < ((j.1 + 1 : ℕ) : ℝ) := by
    have := mul_lt_mul_of_pos_left hu hM_pos
    rw [mul_div_cancel₀ _ hM_pos.ne'] at this; exact_mod_cast this
  have hfl_ge := Nat.le_floor hMr_gt.le; have hfl_lt := (Nat.floor_lt (by positivity)).mpr hMr_lt
  have hfl_eq : ⌊(M : ℝ) * max 0 r⌋₊ = j.1 := by rw [max_eq_right hr_pos.le]; omega
  ext; simp only [seedIndex_def, hfl_eq]; have := j.2; omega
/-- Measurability of `seedIndex hM : ℝ → Fin M`. -/
theorem measurable_seedIndex {M : ℕ} (hM : 1 ≤ M) : Measurable (seedIndex hM) := by
  have hmono : Monotone (seedIndex hM) := fun _ _ hr ↦ min_le_min_left (M - 1) (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (max_le_max_left 0 hr) (Nat.cast_nonneg M)))
  intro s _; rw [show seedIndex hM ⁻¹' s = ⋃ j ∈ s, seedIndex hM ⁻¹' ({j} : Set (Fin M)) by
    ext; simp]; refine MeasurableSet.biUnion s.to_countable fun j _ ↦ ?_
  rw [show seedIndex hM ⁻¹' ({j} : Set (Fin M)) =
      {r : ℝ | seedIndex hM r ≤ j} \ {r : ℝ | seedIndex hM r < j} by
    ext r; refine ⟨fun hr ↦ ?_, fun ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2)⟩
    have heq : seedIndex hM r = j := hr
    exact ⟨heq.le, fun hlt : seedIndex hM r < j ↦ lt_irrefl j (heq ▸ hlt)⟩]
  exact (⟨fun _ _ _ hy _ hz ↦ (hmono hz.2).trans hy⟩ : Set.OrdConnected {r : ℝ | seedIndex hM r ≤
    j}).measurableSet.diff (⟨fun _ _ _ hy _ hz ↦ (hmono hz.2).trans_lt hy⟩ : Set.OrdConnected {r : ℝ
    | seedIndex hM r < j}).measurableSet
/-- Measurability of `r ↦ decide (seedRescale M (seedIndex hM r).1 r ≤ p (seedIndex hM r))`. -/
theorem measurable_decide_seedRescale_le {M : ℕ} (hM : 1 ≤ M) (p : Fin M → ℝ) : Measurable (fun r :
    ℝ ↦ decide (seedRescale M (seedIndex hM r).1 r ≤ p (seedIndex hM r))) := by
  let g (r : ℝ) : ℝ := (M : ℝ) * r - (((seedIndex hM r).1 : ℝ) + p (seedIndex hM r))
  have hg_meas : Measurable g := (continuous_const.mul continuous_id).measurable.sub
    ((measurable_of_countable (fun j : Fin M ↦ (j.1 : ℝ) + p j)).comp (measurable_seedIndex hM))
  rw [show (fun r : ℝ ↦ decide (seedRescale M (seedIndex hM r).1 r ≤ p (seedIndex hM r))) =
      fun r : ℝ ↦ if g r ∈ Set.Iic 0 then true else false by
    ext r; simp only [seedRescale_def, Set.mem_Iic, g]
    by_cases h : (M : ℝ) * r - ((seedIndex hM r).1 : ℝ) ≤ p (seedIndex hM r) <;> simp [h, show (M :
      ℝ) * r - (((seedIndex hM r).1 : ℝ) + p (seedIndex hM r)) ≤ 0 ↔
        (M : ℝ) * r - ((seedIndex hM r).1 : ℝ) ≤ p (seedIndex hM r) by
          constructor <;> intro <;> linarith]]
  exact Measurable.ite (hg_meas measurableSet_Iic) measurable_const measurable_const
private lemma lintegral_seedMeasure_eq_sum_seedCell {M : ℕ} (hM : 1 ≤ M) (F : ℝ → ℝ≥0∞) : (∫⁻ r, F r
    ∂seedMeasure) = ∑ j : Fin M, ∫⁻ r in seedCell M j, F r ∂volume := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let U : Set ℝ := ⋃ j ∈ (Finset.univ : Finset (Fin M)), seedCell M j
  have hU_sub : U ⊆ Set.Icc (0 : ℝ) 1 := fun r hr ↦ by
    simp only [U, Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hr; obtain ⟨j, hl, hu⟩ := hr
    exact ⟨(div_nonneg (Nat.cast_nonneg j.1) hM_pos.le).trans hl.le, hu.le.trans ((div_le_one
      hM_pos).mpr (by exact_mod_cast j.2) )⟩
  have hdiff_sub : Set.Icc (0 : ℝ) 1 \ U ⊆ (fun k : ℕ ↦ (k : ℝ) / (M : ℝ)) '' (Finset.range (M + 1)
      : Set ℕ) := by
    rintro r ⟨⟨hr0, hr1⟩, hrU⟩; rcases eq_or_lt_of_le hr1 with rfl | hr_lt
    · exact ⟨M, by simp, by simp [hM_pos.ne']⟩
    · let k : ℕ := ⌊(M : ℝ) * r⌋₊
      have hk_lt : k < M := (Nat.floor_lt (mul_nonneg hM_pos.le hr0)).mpr (by nlinarith)
      have hkl : (k : ℝ) / (M : ℝ) ≤ r := (div_le_iff₀ hM_pos).mpr
        (by linarith [Nat.floor_le (mul_nonneg hM_pos.le hr0)])
      have hku : r < ((k : ℝ) + 1) / (M : ℝ) := (lt_div_iff₀ hM_pos).mpr
        (by linarith [Nat.lt_floor_add_one ((M : ℝ) * r)])
      rcases eq_or_lt_of_le hkl with hkeq | hgt
      · exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), hkeq⟩
      · exact (hrU (Set.mem_iUnion₂.mpr ⟨⟨k, hk_lt⟩, Finset.mem_univ _, hgt, hku⟩)).elim
  have hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint (seedCell M) := by
    intro j₁ _ j₂ _ hne; rw [Function.onFun, Set.disjoint_iff]; rintro r ⟨⟨hl₁, hu₁⟩, ⟨hl₂, hu₂⟩⟩
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
    · linarith [div_le_div_of_nonneg_right (by exact_mod_cast hlt : (j₁.1 : ℝ) + 1 ≤ j₂.1)
        hM_pos.le]
    · exact hne (Fin.ext heq)
    · linarith [div_le_div_of_nonneg_right (by exact_mod_cast hgt : (j₂.1 : ℝ) + 1 ≤ j₁.1)
        hM_pos.le]
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ioo
  rw [show seedMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl,
    ← Set.union_sdiff_cancel hU_sub, lintegral_union (measurableSet_Icc.diff hU_meas)
      disjoint_sdiff_self_right, setLIntegral_measure_zero _ _ (measure_mono_null hdiff_sub
      (((Finset.finite_toSet _).image _).measure_zero volume)), add_zero,
    lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo]
/-- Exact seed-expectation identity for partitioned threshold indicators on $[0, 1]$. -/
theorem seedExpect_ite_seedRescale_le {M : ℕ} (hM : 1 ≤ M) {p : Fin M → ℝ} (hp : ∀ j, p j ∈ Set.Icc
    (0 : ℝ) 1) : seedExpect (fun r ↦ if decide (seedRescale M (seedIndex hM r).1 r ≤ p (seedIndex hM
    r)) then (1 : ℝ) else 0) = (M : ℝ)⁻¹ * ∑ j : Fin M, p j := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [seedExpect_def, lintegral_seedMeasure_eq_sum_seedCell hM]
  have hcell : ∀ j : Fin M, (∫⁻ r in seedCell M j, ENNReal.ofReal (if decide (seedRescale M
      (seedIndex hM r).1 r ≤ p (seedIndex hM r)) then (1 : ℝ) else 0) ∂volume) = ENNReal.ofReal (p j
      / (M : ℝ)) := fun j ↦ by
    let S : Set ℝ := Set.Iic (((j.1 : ℝ) + p j) / (M : ℝ))
    have hcongr : Set.EqOn (fun r ↦ ENNReal.ofReal (if decide (seedRescale M (seedIndex hM r).1 r ≤
        p (seedIndex hM r)) then (1 : ℝ) else 0)) (S.indicator (1 : ℝ → ℝ≥0∞)) (seedCell M j) := fun
        r hr ↦ by
      dsimp only; rw [seedIndex_eq_of_mem_seedCell hM hr]
      have hiff : seedRescale M j.1 r ≤ p j ↔ r ∈ S := by
        simp only [seedRescale_def, S, Set.mem_Iic, le_div_iff₀ hM_pos]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      by_cases h : r ∈ S <;> simp [h, show (seedRescale M j.1 r ≤ p j) ↔ r ∈ S from hiff]
    rw [setLIntegral_congr_fun (s := seedCell M j) measurableSet_Ioo hcongr,
      lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    rcases eq_or_lt_of_le (hp j).2 with h1 | hlt
    · rw [Set.inter_eq_right.mpr fun r hr ↦ by rw [h1]; exact le_of_lt hr.2,
        seedCell, Real.volume_Ioo, h1]; congr 1; field_simp [hM_pos.ne']; ring
    · rw [show S ∩ seedCell M j = Set.Ioc ((j.1 : ℝ) / (M : ℝ)) (((j.1 : ℝ) + p j) / (M : ℝ)) by
        ext r; simp only [S, seedCell, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt
          (div_lt_div_of_pos_right (by linarith) hM_pos)⟩⟩,
        Real.volume_Ioc]; congr 1; field_simp [hM_pos.ne']; ring
  simp_rw [hcell]; rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (hp j).1 hM_pos.le,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ div_nonneg (hp j).1 hM_pos.le), ←
    Finset.sum_div, div_eq_inv_mul]
/-- Exact coupled discrepancy identity for partitioned threshold rules on $[0, 1]$. -/
theorem seedExpect_labelLoss_seedRescale_le {M : ℕ} (hM : 1 ≤ M) {p₁ p₂ : Fin M → ℝ} (hp₁ : ∀ j, p₁
    j ∈ Set.Icc (0 : ℝ) 1) (hp₂ : ∀ j, p₂ j ∈ Set.Icc (0 : ℝ) 1) : seedExpect (fun r ↦ labelLoss
    (decide (seedRescale M (seedIndex hM r).1 r ≤ p₁ (seedIndex hM r))) (decide (seedRescale M
    (seedIndex hM r).1 r ≤ p₂ (seedIndex hM r)))) = (M : ℝ)⁻¹ * ∑ j : Fin M, |p₁ j - p₂ j| := by
  let pMin (j : Fin M) := min (p₁ j) (p₂ j); let pMax (j : Fin M) := max (p₁ j) (p₂ j)
  have hpMin (j) : pMin j ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min (hp₁ j).1 (hp₂ j).1, (min_le_left _
    _).trans (hp₁ j).2⟩
  have hpMax (j) : pMax j ∈ Set.Icc (0 : ℝ) 1 := ⟨(hp₁ j).1.trans (le_max_left _ _), max_le (hp₁
    j).2 (hp₂ j).2⟩
  let gMin (r : ℝ) : ℝ := if decide (seedRescale M (seedIndex hM r).1 r ≤ pMin (seedIndex hM r))
    then 1 else 0
  let gLoss (r : ℝ) : ℝ := labelLoss (decide (seedRescale M (seedIndex hM r).1 r ≤ p₁ (seedIndex hM
    r))) (decide (seedRescale M (seedIndex hM r).1 r ≤ p₂ (seedIndex hM r)))
  have hpt : (fun r ↦ gMin r + gLoss r) = fun r ↦ if decide (seedRescale M (seedIndex hM r).1 r ≤
      pMax (seedIndex hM r)) then (1 : ℝ) else 0 := funext fun r ↦ by
      dsimp [gMin, gLoss, pMin, pMax]; set j := seedIndex hM r; set x := seedRescale M j.1 r
      rcases le_total (p₁ j) (p₂ j) with hle | hle
      · simp only [min_eq_left hle, max_eq_right hle]; by_cases h1 : x ≤ p₁ j
        · simp [h1, h1.trans hle]
        · by_cases h2 : x ≤ p₂ j <;> simp [h1, h2, labelLoss_eq_ite]
      · simp only [min_eq_right hle, max_eq_left hle]; by_cases h2 : x ≤ p₂ j
        · simp [h2, h2.trans hle]
        · by_cases h1 : x ≤ p₁ j <;> simp [h2, h1, labelLoss_eq_ite]
  have hadd := seedExpect_add (g₁ := gMin) (g₂ := gLoss) (C₁ := 1) (C₂ := 1)
    (fun _ _ ↦ by dsimp [gMin]; split_ifs <;> norm_num) (fun _ _ ↦ labelLoss_nonneg _ _)
    (fun _ _ ↦ by dsimp [gMin]; split_ifs <;> norm_num) (fun _ _ ↦ labelLoss_le_one _ _)
    (Measurable.ite (measurable_decide_seedRescale_le hM pMin (measurableSet_singleton true))
      measurable_const measurable_const)
  rw [hpt, seedExpect_ite_seedRescale_le hM hpMax, seedExpect_ite_seedRescale_le hM hpMin] at hadd
  have hsum_eq : (M : ℝ)⁻¹ * (∑ j : Fin M, pMax j) - (M : ℝ)⁻¹ * (∑ j : Fin M, pMin j) = (M : ℝ)⁻¹ *
      ∑ j : Fin M, |p₁ j - p₂ j| := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    dsimp [pMin, pMax]; rcases le_total (p₁ j) (p₂ j) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    · rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
  dsimp [gLoss] at hadd; linarith
/-- Subsample size $k := \lfloor \sqrt{d / (4 \eta)} \rfloor$ used by `vcLearner`. -/
def vcSubsampleSize (d : ℕ) (η : ℝ) : ℕ := ⌊√((d : ℝ) / (4 * η))⌋₊
/-- Definitional expansion of `vcSubsampleSize`. -/
lemma vcSubsampleSize_def (d : ℕ) (η : ℝ) : vcSubsampleSize d η = ⌊√((d : ℝ) / (4 * η))⌋₊ := rfl
/-- Canonical enumeration of the $k$-element subsets of `Fin n₁` by `Fin (n₁.choose k)`. -/
def powersetCardIdx (n₁ k : ℕ) : Fin (n₁.choose k) ≃ {J : Finset (Fin n₁) // J.card = k} :=
  (finCongr (by simp : n₁.choose k = ((Finset.univ : Finset (Fin n₁)).powersetCard k).card)).trans
    (((Finset.univ : Finset (Fin n₁)).powersetCard k).equivFin.symm.trans
      { toFun := fun J ↦ ⟨J.1, (Finset.mem_powersetCard.mp J.2).2⟩
        invFun := fun J ↦ ⟨J.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, J.2⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })
/-- Marginal positive-prediction probability of `finiteExpLearner` on the $j$-th $k$-subsample of
`firstHalfSample S`, evaluated on `secondHalfSample S` at $x$. -/
def vcSubMarginal {X : Type*} (H : Set (X → Bool)) (η : ℝ) {n k : ℕ} (S : Fin n → X × Bool) (x : X)
  (j : Fin ((n / 2).choose k)) : ℝ := expMarginal (sampleRepSet H (subsampleCard (firstHalfSample S)
  (powersetCardIdx (n / 2) k j))) η (secondHalfSample S) x
/-- Pointwise prediction rule underlying `vcLearner`. -/
def vcPredict {X : Type*} (H : Set (X → Bool)) (d : ℕ) (η : ℝ) {n : ℕ} : ℝ → (Fin n → X × Bool) → X
  → Bool := if hkn : 1 ≤ vcSubsampleSize d η ∧ vcSubsampleSize d η ≤ n / 2 then fun r S x ↦ decide
  (seedRescale ((n / 2).choose (vcSubsampleSize d η)) (seedIndex (Nat.choose_pos hkn.2) r).1 r ≤
  vcSubMarginal H η S x (seedIndex (Nat.choose_pos hkn.2) r)) else fun _ _ _ ↦ false
private lemma dite_eval_pos {α : Sort*} {P : Prop} [Decidable P] (h : P) (t : P → α) (e : ¬P → α) :
    dite P t e = t h := by split_ifs; rfl
private lemma dite_eval_neg {α : Sort*} {P : Prop} [Decidable P] (h : ¬P) (t : P → α) (e : ¬P → α) :
    dite P t e = e h := by split_ifs; rfl
/-- Coupled subsample-and-exponential-weights randomized learner $\mathcal{A}$ for a concept class
$\mathcal{H}$ of VC dimension $d$ under poisoning budget $\eta$. -/
def vcLearner {X : Type*} (H : Set (X → Bool)) (d : ℕ) (η : ℝ) : RandomizedLearner X where
  predict := vcPredict H d η
  measurable_predict {n} S x := by
    by_cases hkn : 1 ≤ vcSubsampleSize d η ∧ vcSubsampleSize d η ≤ n / 2
    · rw [show vcPredict H d η (n := n) = _ from dite_eval_pos hkn _ _]
      exact measurable_decide_seedRescale_le (Nat.choose_pos hkn.2) (vcSubMarginal H η S x)
    · rw [show vcPredict H d η (n := n) = fun _ _ _ ↦ false from dite_eval_neg hkn _ _]
      exact measurable_const
private lemma vcLearner_predict_of_le {X : Type*} (H : Set (X → Bool)) (d : ℕ) (η : ℝ) {n : ℕ} (hkn
    : 1 ≤ vcSubsampleSize d η ∧ vcSubsampleSize d η ≤ n / 2) (r : ℝ) (S : Fin n → X × Bool) (x : X)
    : (vcLearner H d η).predict r S x = decide (seedRescale ((n / 2).choose (vcSubsampleSize d η))
    (seedIndex (Nat.choose_pos hkn.2) r).1 r ≤ vcSubMarginal H η S x (seedIndex (Nat.choose_pos
    hkn.2) r)) := by
  change vcPredict H d η (n := n) r S x = _
  rw [show vcPredict H d η (n := n) = _ from dite_eval_pos hkn _ _]

/-! ### 4. Prediction Stability, Clean Excess Error, and Adversarial Excess Error Bounds -/
private lemma pmfExpect_le_const_add {α : Type*} {D : PMF α} {f g : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf_nn : ∀ a, 0 ≤ f a) (hg_nn : ∀ a, 0 ≤ g a) (hg_le : ∀ a, g a ≤ 1) (hle : ∀ a, f a ≤ c + g a)
    : pmfExpect D f ≤ c + pmfExpect D g := by
  refine (pmfExpect_mono_of_nonneg_le hf_nn (fun a ↦ add_le_add le_rfl (hg_le a)) hle).trans_eq ?_
  rw [pmfExpect_add (C := max c 1) (le_max_of_le_left hc)
    (fun _ ↦ by rw [abs_of_nonneg hc]; exact le_max_left _ _)
    (fun a ↦ by rw [abs_of_nonneg (hg_nn a)]; exact (hg_le a).trans (le_max_right _ _)),
    pmfExpect_const]
private lemma pmfExpect_sample_D_avg {X : Type*} (D : PMF (X × Bool)) {n k : ℕ} (hkn : k ≤ n / 2) {G
    : (Fin k → X × Bool) → (Fin (n - n / 2) → X × Bool) → X × Bool → ℝ} (hG_nn : ∀ T S₂ z, 0 ≤ G T
    S₂ z) (hG_le : ∀ T S₂ z, G T S₂ z ≤ 1) : pmfExpect (samplePMF D n) (fun S ↦ pmfExpect D (fun z ↦
    (((n / 2).choose k : ℝ))⁻¹ * ∑ j : Fin ((n / 2).choose k), G (subsampleCard (firstHalfSample S)
    (powersetCardIdx (n / 2) k j)) (secondHalfSample S) z)) = pmfExpect (samplePMF D k) (fun T ↦
    pmfExpect (samplePMF D (n - n / 2)) (fun S₂ ↦ pmfExpect D (G T S₂))) := by
  have hM_pos : (0 : ℝ) < ((n / 2).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  let F (T : Fin k → X × Bool) (S₂ : Fin (n - n / 2) → X × Bool) : ℝ := pmfExpect D (G T S₂)
  have hF_nn : ∀ T S₂, 0 ≤ F T S₂ := fun T S₂ ↦ pmfExpect_nonneg (hG_nn T S₂)
  have hF_le : ∀ T S₂, F T S₂ ≤ 1 := fun T S₂ ↦ pmfExpect_le_of_le_const (hG_nn T S₂) (hG_le T S₂)
  have hD_sum : ∀ S : Fin n → X × Bool, pmfExpect D (fun z ↦ (((n / 2).choose k : ℝ))⁻¹ * ∑ j : Fin
      ((n / 2).choose k), G (subsampleCard (firstHalfSample S) (powersetCardIdx (n / 2) k j))
      (secondHalfSample S) z) = (((n / 2).choose k : ℝ))⁻¹ * ∑ j : Fin ((n / 2).choose k), F
      (subsampleCard (firstHalfSample S) (powersetCardIdx (n / 2) k j)) (secondHalfSample S) := fun
      _ ↦ by
      rw [pmfExpect_const_mul, pmfExpect_finset_sum D Finset.univ zero_le_one fun _ _ z ↦ by
        rw [abs_of_nonneg (hG_nn _ _ z)]; exact hG_le _ _ z]
  simp_rw [hD_sum]; rw [pmfExpect_const_mul, pmfExpect_finset_sum (samplePMF D n) Finset.univ
    zero_le_one fun _ _ _ ↦ by rw [abs_of_nonneg (hF_nn _ _)]; exact hF_le _ _]
  have h_each : ∀ j : Fin ((n / 2).choose k), pmfExpect (samplePMF D n) (fun S ↦ F (subsampleCard
      (firstHalfSample S) (powersetCardIdx (n / 2) k j)) (secondHalfSample S)) = pmfExpect
      (samplePMF D k) (fun T ↦ pmfExpect (samplePMF D (n - n / 2)) (F T)) := fun j ↦ by
    rw [pmfExpect_samplePMF_split D n zero_le_one (F := fun S₁ S₂ ↦ F (subsampleCard S₁
      (powersetCardIdx (n / 2) k j)) S₂)
      fun _ S₂ ↦ by rw [abs_of_nonneg (hF_nn _ S₂)]; exact hF_le _ S₂]
    have hmap := pmfExpect_map (samplePMF D (n / 2)) (fun S₁ ↦ subsampleCard S₁ (powersetCardIdx (n
        / 2) k j)) (f := fun T ↦ pmfExpect (samplePMF D (n - n / 2)) (F T)) zero_le_one fun T ↦ by
        rw [abs_of_nonneg (pmfExpect_nonneg (hF_nn T))]
        exact pmfExpect_le_of_le_const (hF_nn T) (hF_le T)
    rw [samplePMF_map_subsampleCard D (powersetCardIdx (n / 2) k j)] at hmap; exact hmap.symm
  simp only [h_each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
private lemma abs_avg_sub_labelToReal {M : ℕ} (hM : 1 ≤ M) {q : Fin M → ℝ} (hq : ∀ j, q j ∈ Set.Icc
    (0 : ℝ) 1) (y : Bool) : |(M : ℝ)⁻¹ * (∑ j : Fin M, q j) - labelToReal y| = (M : ℝ)⁻¹ * ∑ j : Fin
    M, |q j - labelToReal y| := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  cases y with
  | false =>
    simp only [labelToReal_false, sub_zero]; rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr
      hM_pos.le) (Finset.sum_nonneg fun j _ ↦ (hq j).1))]
    exact congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ (abs_of_nonneg (hq j).1).symm)
  | true =>
    simp only [labelToReal_true]
    have hle : (M : ℝ)⁻¹ * (∑ j : Fin M, q j) ≤ 1 := (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
      fun j _ ↦ (hq j).2).trans_eq (by simp) ) (inv_nonneg.mpr hM_pos.le)).trans_eq (inv_mul_cancel₀
      hM_pos.ne')
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, show (∑ j : Fin M, |q j - 1|) =
      ∑ j : Fin M, (1 - q j) from Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (hq j).2), neg_sub],
      Finset.sum_sub_distrib, mul_sub]; simp [inv_mul_cancel₀ hM_pos.ne']

/-- Clean expected loss factorization of `vcLearner` onto $k$-subsample representative sets. -/
theorem learnerLoss_vcLearner_eq {X : Type*} (H : Set (X → Bool)) (d : ℕ) (η : ℝ) (D : PMF (X ×
    Bool)) {n : ℕ} (hkn : 1 ≤ vcSubsampleSize d η ∧ vcSubsampleSize d η ≤ n / 2) : learnerLoss D
    (vcLearner H d η) n = pmfExpect (samplePMF D (vcSubsampleSize d η)) (fun T ↦ learnerLoss D
    (finiteExpLearner (sampleRepSet H T) η) (n - n / 2)) := by
  let k := vcSubsampleSize d η; have hM : 1 ≤ (n / 2).choose k := Nat.choose_pos hkn.2
  have hmarg (S : Fin n → X × Bool) (x : X) : (vcLearner H d η).marginal S x = (((n / 2).choose k :
      ℝ))⁻¹ * ∑ j : Fin ((n / 2).choose k), vcSubMarginal H η S x j := by
    rw [RandomizedLearner.marginal_def, show (fun r : ℝ ↦ labelToReal ((vcLearner H d η).predict r S
      x)) = fun r ↦ if decide (seedRescale ((n / 2).choose k) (seedIndex hM r).1 r ≤
        vcSubMarginal H η S x (seedIndex hM r)) then (1 : ℝ) else 0 by
      ext r; rw [vcLearner_predict_of_le H d η hkn r S x, labelToReal_def]]
    exact seedExpect_ite_seedRescale_le hM fun _ ↦ expMarginal_mem_Icc _ η _ x
  have hpt (S : Fin n → X × Bool) (z : X × Bool) : seedExpect (fun r ↦ labelLoss ((vcLearner H d
      η).predict r S z.1) z.2) = (((n / 2).choose k : ℝ))⁻¹ * ∑ j : Fin ((n / 2).choose k),
      seedExpect (fun r ↦ labelLoss ((finiteExpLearner (sampleRepSet H (subsampleCard
      (firstHalfSample S) (powersetCardIdx (n / 2) k j))) η).predict r (secondHalfSample S) z.1)
      z.2) := by
    have h_in (j : Fin ((n / 2).choose k)) : seedExpect (fun r ↦ labelLoss ((finiteExpLearner
        (sampleRepSet H (subsampleCard (firstHalfSample S) (powersetCardIdx (n / 2) k j)))
        η).predict r (secondHalfSample S) z.1) z.2) = |vcSubMarginal H η S z.1 j - labelToReal z.2|
        := by
      rw [seedExpect_labelLoss_eq_abs_marginal_sub, marginal_finiteExpLearner]; rfl
    simp_rw [h_in]; rw [seedExpect_labelLoss_eq_abs_marginal_sub, hmarg S z.1]
    exact abs_avg_sub_labelToReal hM (fun _ ↦ expMarginal_mem_Icc _ η _ _) z.2
  rw [learnerLoss_def]; simp_rw [hpt]; simp only [learnerLoss_def]
  exact pmfExpect_sample_D_avg D hkn.2 (G := fun T S₂ z ↦ seedExpect (fun r ↦ labelLoss
    ((finiteExpLearner (sampleRepSet H T) η).predict r S₂ z.1) z.2)) (fun _ _ _ ↦ seedExpect_nonneg
    _) (fun _ _ _ ↦ seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _)
private lemma avg_subsampleCard_firstHalf_ne_le {Z : Type*} [DecidableEq Z] {n k : ℕ} {η : ℝ} (hη :
    0 ≤ η) (hn5 : 5 ≤ n) (hkn : 1 ≤ k ∧ k ≤ n / 2) {S S' : Fin n → Z} (hS' : S' ∈ hammingBall η S) :
    (((n / 2).choose k : ℝ))⁻¹ * (∑ j : Fin ((n / 2).choose k), if subsampleCard (firstHalfSample S)
    (powersetCardIdx (n / 2) k j) = subsampleCard (firstHalfSample S') (powersetCardIdx (n / 2) k j)
    then (0 : ℝ) else 1) ≤ (5 / 2) * (k : ℝ) * η := by
  let P := (Finset.univ : Finset (Fin (n / 2))).powersetCard k
  have hP_card : P.card = (n / 2).choose k := by simp [P]
  have hbij : (∑ j : Fin ((n / 2).choose k), if subsampleCard (firstHalfSample S) (powersetCardIdx
    (n / 2) k j) = subsampleCard (firstHalfSample S') (powersetCardIdx (n / 2) k j) then (0 : ℝ)
    else 1) = ∑ J ∈ P, if subsample (firstHalfSample S) J = subsample (firstHalfSample S') J then (0
    : ℝ) else 1 := Finset.sum_bij (fun (j : Fin ((n / 2).choose k)) _ ↦ (powersetCardIdx (n / 2) k
    j).1) (fun j _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (powersetCardIdx (n / 2) k
    j).2⟩) (fun _ _ _ _ h ↦ (powersetCardIdx (n / 2) k).injective (Subtype.ext h)) (fun J hJ ↦
    ⟨(powersetCardIdx (n / 2) k).symm ⟨J, (Finset.mem_powersetCard.mp hJ).2⟩,
        Finset.mem_univ _, by simp⟩) fun _ _ ↦ by simp only [subsampleCard_eq_iff]
  rw [hbij, ← hP_card]; have hn1_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ratio : (n : ℝ) ≤ (5 / 2) * ((n / 2 : ℕ) : ℝ) := by
    have : (2 : ℝ) * (n : ℝ) ≤ 5 * ((n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * n ≤ 5 * (n / 2))
    linarith
  refine (avg_powersetCard_subsample_ne_le hkn.1 hkn.2 (firstHalfSample S) (firstHalfSample
    S')).trans ((div_le_iff₀ hn1_pos).mpr ?_)
  exact (mul_le_mul_of_nonneg_left ((card_filter_firstHalfSample_ne_le hS').trans
    (mul_le_mul_of_nonneg_left hn_ratio hη)) (Nat.cast_nonneg k)).trans_eq (by ring)

/-- Prediction stability reduction for `vcLearner` via subsample collision and $2\eta$-stability. -/
theorem predStability_vcLearner_le_sum {X : Type*} (H : Set (X → Bool)) (d : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (D : PMF (X × Bool)) {n : ℕ} (hn5 : 5 ≤ n) (hkn : 1 ≤ vcSubsampleSize d η ∧ vcSubsampleSize d η
    ≤ n / 2) : predStability (vcLearner H d η) D η n ≤ (5 / 2) * (vcSubsampleSize d η : ℝ) * η +
    pmfExpect (samplePMF D (vcSubsampleSize d η)) (fun T ↦ predStability (finiteExpLearner
    (sampleRepSet H T) η) D (2 * η) (n - n / 2)) := by
  classical
  let k := vcSubsampleSize d η; have hM : 1 ≤ (n / 2).choose k := Nat.choose_pos hkn.2
  have hM_pos : (0 : ℝ) < ((n / 2).choose k : ℝ) := Nat.cast_pos.mpr hM
  let subJ := powersetCardIdx (n / 2) k
  let stabTerm (T : Fin k → X × Bool) (S₂ : Fin (n - n / 2) → X × Bool) (z : X × Bool) : ℝ := sSup
    ((fun S₂' ↦ seedExpect (fun r ↦ labelLoss ((finiteExpLearner (sampleRepSet H T) η).predict r S₂'
    z.1) ((finiteExpLearner (sampleRepSet H T) η).predict r S₂ z.1))) '' hammingBall (2 * η) S₂)
  have hstab_nn : ∀ T S₂ z, 0 ≤ stabTerm T S₂ z := fun _ _ _ ↦ by
    refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩; exact seedExpect_nonneg _
  have hstab_le : ∀ T S₂ z, stabTerm T S₂ z ≤ 1 := fun _ _ _ ↦ by
    refine Real.sSup_le ?_ zero_le_one; rintro _ ⟨_, _, rfl⟩
    exact seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _
  let avgStab (S : Fin n → X × Bool) (z : X × Bool) : ℝ := (((n / 2).choose k : ℝ))⁻¹ * ∑ j : Fin
    ((n / 2).choose k), stabTerm (subsampleCard (firstHalfSample S) (subJ j)) (secondHalfSample S) z
  have hpt (S : Fin n → X × Bool) (z : X × Bool) : sSup ((fun S' ↦ seedExpect (fun r ↦ labelLoss
      ((vcLearner H d η).predict r S' z.1) ((vcLearner H d η).predict r S z.1))) '' hammingBall η S)
      ≤ (5 / 2) * (k : ℝ) * η + avgStab S z := by
    refine csSup_le ((hammingBall_nonempty hη S).image _) ?_; rintro _ ⟨S', hS', rfl⟩; dsimp only
    have hp' (j : Fin ((n / 2).choose k)) : vcSubMarginal H η S' z.1 j ∈ Set.Icc (0 : ℝ) 1 :=
      expMarginal_mem_Icc _ η _ _
    have hp (j : Fin ((n / 2).choose k)) : vcSubMarginal H η S z.1 j ∈ Set.Icc (0 : ℝ) 1 :=
      expMarginal_mem_Icc _ η _ _
    rw [show (fun r : ℝ ↦ labelLoss ((vcLearner H d η).predict r S' z.1) ((vcLearner H d η).predict
      r S z.1)) = fun r ↦ labelLoss (decide (seedRescale ((n / 2).choose k) (seedIndex hM r).1 r ≤
      vcSubMarginal H η S' z.1 (seedIndex hM r))) (decide (seedRescale ((n / 2).choose k) (seedIndex
      hM r).1 r ≤ vcSubMarginal H η S z.1 (seedIndex hM r))) by
      ext r; rw [vcLearner_predict_of_le H d η hkn, vcLearner_predict_of_le H d η hkn],
      seedExpect_labelLoss_seedRescale_le hM hp' hp]
    have hterm (j : Fin ((n / 2).choose k)) : |vcSubMarginal H η S' z.1 j - vcSubMarginal H η S z.1
        j| ≤ (if subsampleCard (firstHalfSample S) (subJ j) = subsampleCard (firstHalfSample S')
        (subJ j) then (0 : ℝ) else 1) + stabTerm (subsampleCard (firstHalfSample S) (subJ j))
        (secondHalfSample S) z := by
      by_cases hsub : subsampleCard (firstHalfSample S) (subJ j) = subsampleCard (firstHalfSample
        S') (subJ j)
      · rw [ite_eq_left hsub, zero_add]
        change |expMarginal (sampleRepSet H (subsampleCard (firstHalfSample S') (subJ j))) η
          (secondHalfSample S') z.1 - expMarginal (sampleRepSet H (subsampleCard (firstHalfSample S)
          (subJ j))) η (secondHalfSample S) z.1| ≤ _
        rw [← hsub, ← seedExpect_labelLoss_ofMarginal_eq_abs_sub (expMarginal_mem_Icc _ η _ _)
          (expMarginal_mem_Icc _ η _ _), ← finiteExpLearner_def]
        exact le_csSup
          ⟨1, by rintro _ ⟨_, _, rfl⟩; exact seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _⟩
          ⟨secondHalfSample S', secondHalfSample_mem_hammingBall hη hS', rfl⟩
      · rw [ite_eq_right hsub]
        have habs : |vcSubMarginal H η S' z.1 j - vcSubMarginal H η S z.1 j| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(hp' j).1, (hp j).2], by linarith [(hp' j).2, (hp j).1]⟩
        linarith [hstab_nn (subsampleCard (firstHalfSample S) (subJ j)) (secondHalfSample S) z]
    have hsum_split := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      hterm j) (inv_nonneg.mpr hM_pos.le)
    rw [Finset.sum_add_distrib, mul_add] at hsum_split; dsimp only [avgStab, subJ] at hsum_split ⊢
    linarith [avg_subsampleCard_firstHalf_ne_le hη hn5 hkn hS']
  have hC₀_nn : 0 ≤ (5 / 2) * (k : ℝ) * η := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg
    k)) hη
  have havg_nn (S) (z) : 0 ≤ avgStab S z := mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg
    fun _ _ ↦ hstab_nn _ _ z)
  have havg_le (S) (z) : avgStab S z ≤ 1 := (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun _ _ ↦
    hstab_le _ _ z).trans_eq (by simp) ) (inv_nonneg.mpr hM_pos.le)).trans_eq (inv_mul_cancel₀
    hM_pos.ne')
  have hsup_nn (S : Fin n → X × Bool) (z : X × Bool) : 0 ≤ sSup ((fun S' ↦ seedExpect (fun r ↦
      labelLoss ((vcLearner H d η).predict r S' z.1) ((vcLearner H d η).predict r S z.1))) ''
      hammingBall η S) := by
    refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩; exact seedExpect_nonneg _
  rw [predStability_def]
  refine (pmfExpect_le_const_add hC₀_nn (fun S ↦ pmfExpect_nonneg (hsup_nn S)) (fun S ↦
    pmfExpect_nonneg (havg_nn S)) (fun S ↦ pmfExpect_le_of_le_const (havg_nn S) (havg_le S)) fun S ↦
    pmfExpect_le_const_add hC₀_nn (hsup_nn S) (havg_nn S) (havg_le S) (hpt S)).trans_eq ?_
  congr 1; simp_rw [predStability_def]; exact pmfExpect_sample_D_avg D hkn.2 hstab_nn hstab_le
private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-1 / 2)) (Real.exp_pos (1 / 2)).le
    rw [← Real.exp_add, show (1 / 2 : ℝ) + -1 / 2 = 0 by ring, Real.exp_zero] at h; linarith
  have h := pow_le_pow_left₀ (Real.exp_pos (1 / 2)).le hexp_half 2
  rwa [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num,
    show (2 : ℝ) ^ 2 = 4 by norm_num] at h
private lemma sqrt_div_four_mul_two_sqrt {d : ℕ} {η : ℝ} (hη₀ : 0 < η) : √((d : ℝ) / (4 * η)) * (2 *
    √(η * (d : ℝ))) = (d : ℝ) := by
  refine (sq_eq_sq₀ (by positivity) (Nat.cast_nonneg d)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hη₀.ne']; ring
private lemma two_mul_log_exp_div_two_sqrt_le {d : ℕ} {η : ℝ} (hd : 1 ≤ d) (hη₀ : 0 < η) : 2 *
    Real.log (Real.exp 1 / (2 * √(η * (d : ℝ)))) ≤ Real.log (Real.exp 1 / (η * (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have harg_pos : 0 < Real.exp 1 / (2 * √(η * (d : ℝ))) := div_pos (Real.exp_pos 1) (mul_pos
    zero_lt_two (Real.sqrt_pos.mpr (mul_pos hη₀ hd_pos)))
  have hsq_le : (Real.exp 1 / (2 * √(η * (d : ℝ)))) ^ 2 ≤ Real.exp 1 / (η * (d : ℝ)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hη₀ hd_pos).le, show (2 : ℝ) ^ 2 = 4 by norm_num,
      sq, div_le_div_iff₀ (mul_pos (by norm_num) (mul_pos hη₀ hd_pos)) (mul_pos hη₀ hd_pos)]
    have := exp_one_le_four; have := mul_pos (Real.exp_pos 1) (mul_pos hη₀ hd_pos); nlinarith
  have h := Real.log_le_log (sq_pos_of_pos harg_pos) hsq_le; rw [Real.log_pow] at h; simpa using h
private lemma log_div_antitone {b a y : ℝ} (ha : 0 < a) (hay : a ≤ y) (hb : 0 < b) (hba : Real.exp 1
    ≤ b * a) : Real.log (b * y) / y ≤ Real.log (b * a) / a := by
  have hy : 0 < y := ha.trans_le hay; have hya : 1 ≤ y / a := (one_le_div ha).mpr hay
  have h1 : 1 ≤ Real.log (b * a) := (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
    hba)
  have hc := Real.log_le_sub_one_of_pos (div_pos hy ha)
  have hly : Real.log (b * y) ≤ (y / a) * Real.log (b * a) := by
    rw [show b * y = (b * a) * (y / a) by field_simp [ha.ne'],
      Real.log_mul (by positivity) (by positivity)]; nlinarith
  rw [div_le_div_iff₀ hy ha]
  exact (mul_le_mul_of_nonneg_right hly ha.le).trans_eq
    (by rw [mul_right_comm, div_mul_cancel₀ y ha.ne', mul_comm])
private lemma vc_params_bounds {d n : ℕ} {η : ℝ} (hd : 1 ≤ d) (hη₀ : 0 < η) (hη : η < 1 / (4 * (d :
    ℝ))) (hn : 1 / η ≤ (n : ℝ)) : d ≤ vcSubsampleSize d η ∧ 5 ≤ n ∧ vcSubsampleSize d η ≤ n / 2 ∧ 1
    / (2 * η) ≤ ((n - n / 2 : ℕ) : ℝ) ∧ 2 < Real.log (Real.exp 1 / (η * (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h4ηd : 4 * (η * (d : ℝ)) < 1 := by
    have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hd_pos)).mp hη; linarith
  have h4_lt_inv : 4 < 1 / η := (lt_div_iff₀ hη₀).mpr (by nlinarith)
  have h4n : 4 < n := by exact_mod_cast h4_lt_inv.trans_le hn
  have hdk : d ≤ vcSubsampleSize d η := Nat.le_floor <| by
    rw [Real.le_sqrt (Nat.cast_nonneg d) (by positivity), le_div_iff₀ (by positivity)]; nlinarith
  have hkn2 : vcSubsampleSize d η ≤ n / 2 := by
    have hdiv_le : (d : ℝ) / (4 * η) ≤ (1 / (4 * η)) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h1 : √((d : ℝ) / (4 * η)) ≤ 1 / (4 * η) :=
      (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq (by positivity))
    have hr : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * (n / 2))
    have hinv_le : 1 / (4 * η) ≤ ((n / 2 : ℕ) : ℝ) := by
      linarith [show 1 / (4 * η) = (1 / η) / 4 by ring]
    exact_mod_cast (Nat.floor_le (Real.sqrt_nonneg _)).trans (h1.trans hinv_le)
  have hn2_ge : 1 / (2 * η) ≤ ((n - n / 2 : ℕ) : ℝ) := by
    have hr : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - n / 2))
    linarith [show 1 / (2 * η) = (1 / η) / 2 by ring]
  have hz_gt_two : 2 < Real.log (Real.exp 1 / (η * (d : ℝ))) := by
    have he_lt : Real.exp 1 * (η * (d : ℝ)) < 1 := by
      have := exp_one_le_four; have := mul_pos hη₀ hd_pos; nlinarith
    have hexp_lt : Real.exp 2 < Real.exp 1 / (η * (d : ℝ)) := by
      rw [lt_div_iff₀ (mul_pos hη₀ hd_pos),
        show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num, mul_assoc]
      exact (mul_lt_mul_of_pos_left he_lt (Real.exp_pos 1)).trans_eq (mul_one _)
    exact (Real.log_exp 2).symm.trans_lt (Real.log_lt_log (Real.exp_pos 2) hexp_lt)
  exact ⟨hdk, by omega, hkn2, hn2_ge, hz_gt_two⟩
private lemma log_card_sampleRepSet_le_half_mul {X : Type*} {H : Set (X → Bool)} {d : ℕ} {η : ℝ}
    (hvc : HasVCDimLe H d) (hd : 1 ≤ d) (hdk : d ≤ vcSubsampleSize d η) (hη₀ : 0 < η) (hη : η < 1 /
    (4 * (d : ℝ))) (T : Fin (vcSubsampleSize d η) → X × Bool) : Real.log ((sampleRepSet H T).card :
    ℝ) ≤ ((d : ℝ) / 2) * Real.log (Real.exp 1 / (η * (d : ℝ))) := by
  let k := vcSubsampleSize d η; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rcases Nat.eq_zero_or_pos (sampleRepSet H T).card with hcard0 | hcard_pos
  · rw [hcard0, Nat.cast_zero, Real.log_zero]
    have h4ηd : 4 * (η * (d : ℝ)) < 1 := by
      have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hd_pos)).mp hη; linarith
    exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div (mul_pos hη₀ hd_pos)).mpr
      (by linarith [Real.add_one_le_exp 1]) ))
  · have hsauer := card_sampleRepSet_le_exp_mul_div_pow hvc hd hdk T
    have hkd_le : (k : ℝ) / (d : ℝ) ≤ 1 / (2 * √(η * (d : ℝ))) := by
      rw [div_le_div_iff₀ hd_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hη₀ hd_pos))),
        one_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) (by positivity)
        ).trans_eq (sqrt_div_four_mul_two_sqrt hη₀)
    have hbase_le : Real.exp 1 * (k : ℝ) / (d : ℝ) ≤ Real.exp 1 / (2 * √(η * (d : ℝ))) := by
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hkd_le (Real.exp_pos 1).le).trans_eq (mul_one_div _ _)
    have hbase_pos : 0 < Real.exp 1 * (k : ℝ) / (d : ℝ) := div_pos (mul_pos (Real.exp_pos 1)
      (Nat.cast_pos.mpr (lt_of_lt_of_le hd hdk))) hd_pos
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hcard_pos) hsauer; rw [Real.log_pow] at h1
    linarith [h1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hbase_pos hbase_le) hd_pos.le),
      mul_le_mul_of_nonneg_left (two_mul_log_exp_div_two_sqrt_le hd hη₀) (half_pos hd_pos).le]
private lemma sqrt_eta_mul_log_card_le {X : Type*} {H : Set (X → Bool)} {d : ℕ} {η : ℝ} (hvc :
    HasVCDimLe H d) (hd : 1 ≤ d) (hdk : d ≤ vcSubsampleSize d η) (hη₀ : 0 < η) (hη : η < 1 / (4 * (d
    : ℝ))) (hz : 2 < Real.log (Real.exp 1 / (η * (d : ℝ)))) (T : Fin (vcSubsampleSize d η) → X ×
    Bool) : √(η * Real.log ((sampleRepSet H T).card : ℝ)) ≤ √(η * (d : ℝ)) * (Real.log (Real.exp 1 /
    (η * (d : ℝ))) / 2) := by
  let z := Real.log (Real.exp 1 / (η * (d : ℝ))); have hz_gt : 2 < z := hz
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (log_card_sampleRepSet_le_half_mul hvc hd hdk
    hη₀ hη T) hη₀.le)).trans ?_
  rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc, show ((d : ℝ) / 2) * z = (d : ℝ) * (z / 2)
    by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg d))
    hη₀.le

/-- **Prediction stability upper bound for `vcLearner`**: for VC dimension $d \ge 1$, $0 < \eta <
\frac{1}{4d}$, and $n \ge 1 / \eta$, $\lambda_n(\mathrm{vcLearner}\,\mathcal{H}\,d\,\eta \mid
\mathcal{D}, \eta) \le 4 \sqrt{\eta d} \log \frac{e}{\eta d}$. -/
theorem predStability_vcLearner_le {X : Type*} {H : Set (X → Bool)} {d : ℕ} (hvc : HasVCDim H d) (hd
    : 1 ≤ d) {η : ℝ} (hη₀ : 0 < η) (hη : η < 1 / (4 * (d : ℝ))) (D : PMF (X × Bool)) {n : ℕ} (hn : 1
    / η ≤ (n : ℝ)) : predStability (vcLearner H d η) D η n ≤ 4 * √(η * (d : ℝ)) * Real.log (Real.exp
    1 / (η * (d : ℝ))) := by
  obtain ⟨hdk, hn5, hkn2, _, hz_gt_two⟩ := vc_params_bounds hd hη₀ hη hn
  have hkn : 1 ≤ vcSubsampleSize d η ∧ vcSubsampleSize d η ≤ n / 2 := ⟨hd.trans hdk, hkn2⟩
  let s : ℝ := √(η * (d : ℝ)); let z : ℝ := Real.log (Real.exp 1 / (η * (d : ℝ)))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hη₀ (Nat.cast_pos.mpr hd))
  have hkη_le : (vcSubsampleSize d η : ℝ) * η ≤ s / 2 := by
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) hη₀.le).trans_eq
      ((sq_eq_sq₀ (by positivity) (by positivity) ).mp ?_)
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity) , show s ^ 2 = η * (d : ℝ) from Real.sq_sqrt
      (by positivity) ]; field_simp [hη₀.ne']; ring
  have hexp_le := pmfExpect_le_of_le_const (D := samplePMF D (vcSubsampleSize d η)) (fun _ ↦
      predStability_nonneg _ D _ _) (C := 2 * s * z) fun T ↦ by
      have h1 := predStability_finiteExpLearner_two_mul_le (sampleRepSet H T) hη₀ D (n - n / 2)
      have h2 : √(η * Real.log ((sampleRepSet H T).card : ℝ)) ≤ s * (z / 2) :=
        sqrt_eta_mul_log_card_le hvc.hasVCDimLe hd hdk hη₀ hη hz_gt_two T
      linarith
  refine (predStability_vcLearner_le_sum H d hη₀.le D hn5 hkn).trans ?_
  have hz2 : 2 < z := hz_gt_two; change _ ≤ 4 * s * z; nlinarith

/-- **Clean excess error upper bound for `vcLearner`**: for VC dimension $d \ge 1$, $0 < \eta <
\frac{1}{4d}$, and $n \ge 1 / \eta$, $\mathtt{excess}_{\mathcal{H},
\mathcal{D}}(\mathrm{vcLearner}\,\mathcal{H}\,d\,\eta, n) \le 32 \sqrt{\eta d} \log \frac{e}{\eta
d}$. -/
theorem cleanExcessError_vcLearner_le {X : Type*} {H : Set (X → Bool)} {d : ℕ} (hvc : HasVCDim H d)
    (hd : 1 ≤ d) {η : ℝ} (hη₀ : 0 < η) (hη : η < 1 / (4 * (d : ℝ))) (D : PMF (X × Bool)) {n : ℕ} (hn
    : 1 / η ≤ (n : ℝ)) : cleanExcessError H D (vcLearner H d η) n ≤ 32 * √(η * (d : ℝ)) * Real.log
    (Real.exp 1 / (η * (d : ℝ))) := by
  obtain ⟨hdk, _, hkn2, hn2_ge, hz_gt_two⟩ := vc_params_bounds hd hη₀ hη hn
  have hH : H.Nonempty := hvc.nonempty; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let k := vcSubsampleSize d η; have hkn : 1 ≤ k ∧ k ≤ n / 2 := ⟨hd.trans hdk, hkn2⟩
  have hn2_pos : 0 < n - n / 2 := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hn2_ge)
  let s : ℝ := √(η * (d : ℝ)); let z : ℝ := Real.log (Real.exp 1 / (η * (d : ℝ)))
  have hz2 : 2 < z := hz_gt_two; have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hη₀ hd_pos)
  have hs_sq : s ^ 2 = η * (d : ℝ) := Real.sq_sqrt (mul_pos hη₀ hd_pos).le
  have h_emp_bound (T : Fin k → X × Bool) : √(η * Real.log ((sampleRepSet H T).card : ℝ)) + 4 *
      √(Real.log (2 * ((sampleRepSet H T).card : ℝ)) / ((n - n / 2 : ℕ) : ℝ)) ≤ 6 * s * z := by
    have hHT_ne : (sampleRepSet H T).Nonempty := sampleRepSet_nonempty hH T
    have ht1 : √(η * Real.log ((sampleRepSet H T).card : ℝ)) ≤ s * (z / 2) :=
      sqrt_eta_mul_log_card_le hvc.hasVCDimLe hd hdk hη₀ hη hz_gt_two T
    have hlogT : Real.log ((sampleRepSet H T).card : ℝ) ≤ ((d : ℝ) / 2) * z :=
      log_card_sampleRepSet_le_half_mul hvc.hasVCDimLe hd hdk hη₀ hη T
    have hlog2_le_one : Real.log 2 ≤ 1 := (Real.log_le_log zero_lt_two
      (by linarith [Real.add_one_le_exp 1]) ).trans_eq (Real.log_exp 1)
    have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlog2T : Real.log (2 * ((sampleRepSet H T).card : ℝ)) ≤ ((d : ℝ) / 2) * (z + 2) := by
      rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr hHT_ne.card_pos.ne')]; nlinarith
    have hinv_n2 : (((n - n / 2 : ℕ) : ℝ))⁻¹ ≤ 2 * η := (inv_anti₀ (by positivity : 0 < 1 / (2 * η))
      hn2_ge).trans_eq (by field_simp [hη₀.ne'])
    have hdiv_le : Real.log (2 * ((sampleRepSet H T).card : ℝ)) / ((n - n / 2 : ℕ) : ℝ) ≤ s ^ 2 * (z
        + 2) := by
      rw [div_eq_mul_inv, hs_sq]; exact (mul_le_mul hlog2T hinv_n2 (inv_nonneg.mpr (Nat.cast_nonneg
        _)) (by positivity) ).trans_eq (by ring)
    have ht2 : 4 * √(Real.log (2 * ((sampleRepSet H T).card : ℝ)) / ((n - n / 2 : ℕ) : ℝ)) ≤ (11 /
        2) * s * z := by
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) (by norm_num)).trans ?_
      rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
      have hsqrt_z : 4 * √(z + 2) ≤ (11 / 2) * z := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (sq_nonneg 4),
          Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
      nlinarith
    linarith
  have hL_le : learnerLoss D (vcLearner H d η) n ≤ (optLoss H D + 6 * s * z) + pmfExpect (samplePMF
      D k) (fun T ↦ coverRadius H (sampleRepSet H T : Set (X → Bool)) D) := by
    rw [learnerLoss_vcLearner_eq H d η D hkn]
    exact pmfExpect_le_const_add (add_nonneg (optLoss_nonneg H D) (by positivity) ) (fun _ ↦
      learnerLoss_nonneg D _ _) (fun _ ↦ coverRadius_nonneg H _ D)
      (fun T ↦ coverRadius_le_one (sampleRepSet_nonempty hH T).to_set D) fun T ↦ by
        have hHT_ne : (sampleRepSet H T).Nonempty := sampleRepSet_nonempty hH T
        have hclean := cleanExcessError_finiteExpLearner_le hHT_ne hη₀ D hn2_pos
        rw [cleanExcessError_def, sub_le_iff_le_add] at hclean
        linarith [optLoss_le_optLoss_add_coverRadius hH hHT_ne.to_set D, h_emp_bound T]
  have hcover := pmfExpect_coverRadius_sampleRepSet_le hvc hd hdk D
  have hcover_bound : 13 * (d : ℝ) / (k : ℝ) * Real.log (2 * Real.exp 1 * (k : ℝ) / (d : ℝ)) ≤ 26 *
      s * z := by
    let u : ℝ := √((d : ℝ) / (4 * η)); let a : ℝ := 1 / (4 * s); let y : ℝ := (k : ℝ) / (d : ℝ)
    have hu_eq : u = (d : ℝ) / (2 * s) := (eq_div_iff (mul_pos zero_lt_two hs_pos).ne').mpr
      (sqrt_div_four_mul_two_sqrt hη₀)
    have hlt : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn.1
    have hu_lt_2k : u < 2 * (k : ℝ) := by linarith
    have ha_lt_y : a < y := by
      have ha_eq : a = u / (2 * (d : ℝ)) := by
        rw [hu_eq]; dsimp [a]; field_simp [hs_pos.ne', hd_pos.ne']; ring
      rw [ha_eq, div_lt_div_iff₀ (mul_pos zero_lt_two hd_pos) hd_pos]
      exact (mul_lt_mul_of_pos_right hu_lt_2k hd_pos).trans_eq (by ring)
    have ha_ge_half : (1 / 2 : ℝ) ≤ a := by
      have h4s_sq : (2 * s) ^ 2 < 1 := by
        rw [mul_pow, hs_sq]
        have := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hd_pos)).mp hη; linarith
      dsimp [a]; rw [div_le_div_iff₀ zero_lt_two (by positivity)]; nlinarith
    have hratio := log_div_antitone (b := 2 * Real.exp 1) (by positivity) ha_lt_y.le (by positivity)
      (by have := Real.exp_pos 1; nlinarith)
    rw [show 13 * (d : ℝ) / (k : ℝ) * Real.log (2 * Real.exp 1 * (k : ℝ) / (d : ℝ)) =
        13 * (Real.log (2 * Real.exp 1 * y) / y) by
      dsimp [y]
      rw [show 2 * Real.exp 1 * ((k : ℝ) / (d : ℝ)) = 2 * Real.exp 1 * (k : ℝ) / (d : ℝ) by ring]
      field_simp [hd_pos.ne', (Nat.cast_pos.mpr hkn.1).ne']]
    refine ((mul_le_mul_of_nonneg_left hratio (by norm_num) ).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left (two_mul_log_exp_div_two_sqrt_le hd hη₀) (by positivity) )
    rw [show 2 * Real.exp 1 * a = Real.exp 1 / (2 * s) by
      dsimp [a]; field_simp [hs_pos.ne']; ring]; dsimp [a]; field_simp [hs_pos.ne']; ring
  rw [cleanExcessError_def]; change _ ≤ 32 * s * z; linarith

/-- **Adversarial excess error upper bound for `vcLearner`**: for VC dimension $d \ge 1$, $0 < \eta
< \frac{1}{4d}$, and $n \ge 1 / \eta$, $\mathtt{excess}_{\mathcal{H}, \mathcal{D},
\eta}(\mathrm{vcLearner}\,\mathcal{H}\,d\,\eta, n) \le 36 \sqrt{\eta d} \log \frac{e}{\eta d}$. -/
theorem excessError_vcLearner_le {X : Type*} {H : Set (X → Bool)} {d : ℕ} (hvc : HasVCDim H d) (hd :
    1 ≤ d) {η : ℝ} (hη₀ : 0 < η) (hη : η < 1 / (4 * (d : ℝ))) (D : PMF (X × Bool)) {n : ℕ} (hn : 1 /
    η ≤ (n : ℝ)) : excessError H D η (vcLearner H d η) n ≤ 36 * √(η * (d : ℝ)) * Real.log (Real.exp
    1 / (η * (d : ℝ))) := by
  linarith [excessError_le_predStability_add_cleanExcessError H D hη₀.le (vcLearner H d η) n,
    predStability_vcLearner_le hvc hd hη₀ hη D hn, cleanExcessError_vcLearner_le hvc hd hη₀ hη D hn]

/-- **VC-class agnostic poisoning upper bound**: for every concept class $\mathcal{H}$ with VC
dimension $d \ge 1$ and poisoning budget $0 < \eta < \frac{1}{4d}$, there exists a randomized
learner $\mathcal{A}$ achieving prediction stability $\le 4 \sqrt{\eta d} \log \frac{e}{\eta d}$,
clean excess error $\le 32 \sqrt{\eta d} \log \frac{e}{\eta d}$, and adversarial excess error $\le
36 \sqrt{\eta d} \log \frac{e}{\eta d}$ for all $\mathcal{D}$ and $n \ge 1 / \eta$. -/
theorem exists_learner_vc_upper_bound {X : Type*} {H : Set (X → Bool)} {d : ℕ} (hvc : HasVCDim H d)
  (hd : 1 ≤ d) {η : ℝ} (hη₀ : 0 < η) (hη : η < 1 / (4 * (d : ℝ))) : ∃ A : RandomizedLearner X, ∀ (D
  : PMF (X × Bool)) (n : ℕ), 1 / η ≤ (n : ℝ) → predStability A D η n ≤ 4 * √(η * (d : ℝ)) * Real.log
  (Real.exp 1 / (η * (d : ℝ))) ∧ cleanExcessError H D A n ≤ 32 * √(η * (d : ℝ)) * Real.log (Real.exp
  1 / (η * (d : ℝ))) ∧ excessError H D η A n ≤ 36 * √(η * (d : ℝ)) * Real.log (Real.exp 1 / (η * (d
  : ℝ))) := ⟨vcLearner H d η, fun D _n hn ↦ ⟨predStability_vcLearner_le hvc hd hη₀ hη D hn,
  cleanExcessError_vcLearner_le hvc hd hη₀ hη D hn, excessError_vcLearner_le hvc hd hη₀ hη D hn⟩⟩

end Papers.arxiv_2506_03075
