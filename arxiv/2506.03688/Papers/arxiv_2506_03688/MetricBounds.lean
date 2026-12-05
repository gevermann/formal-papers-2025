module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, "On
   irredundant orthogonal arrays", arXiv:2506.03688 (v1), https://arxiv.org/abs/2506.03688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Papers.arxiv_2506_03688.BinaryReedMullerIrOA
public import TauCeti.InformationTheory.Coding.Tetracode

/-!
# Metric Bounds on Minimum Hamming Distance and Covering Radius of IrOAs

This module formalizes Section 4.1 (Theorem 9 `\label{3}`, Corollary 3 `\label{00}`, and Theorem 10
`\label{05}`) and Section 4.2 (Theorem 11 `\label{099}`, Theorem 12, and Theorem 13) of Maryam
Bajalan and Peter Boyvalenkov, *On irredundant orthogonal arrays* (`arXiv:2506.03688v1`), on
`TauCeti.coveringRadius`, `TauCeti.hammingBallVolume`, and `Set.hammingMinDist`.

## Main declarations

* `Papers.«arxiv-2506.03688».IsOA.hammingMinDist_le_card_sub_of_one_lt_lam`: upper bound
  `d ≤ n - t` for every orthogonal array of index `lam > 1`.
* `Papers.«arxiv-2506.03688».IsOA.hammingMinDist_le_card_sub_sub_one`: Boyvalenkov–Boumova–Stoyanova
  bound `d ≤ n - t - 1` when `1 ≤ t`, `1 < lam`, and `lam * (q - 1) < (lam - 1) * (n - t)`
  (Theorem 9).
* `Papers.«arxiv-2506.03688».IsIrredundantOA.hammingMinDist_bounds_of_one_lt_lam`,
  `Papers.«arxiv-2506.03688».IsIrredundantOA.hammingMinDist_bounds_of_one_lt_lam_refined`:
  two-sided bounds on the minimum distance of an `IrOA(M, n, q, t)` with `lam > 1` (Corollary 3).
* `Papers.«arxiv-2506.03688».IsIrredundantOA.hammingMinDist_le_card_sub_sub_add_one_of_pow_le`:
  Singleton-type upper bound `d ≤ n - t - m + 1` when `lam ≥ q ^ m` and `n ≥ 2 * t + m`
  (Theorem 10).
* `Papers.«arxiv-2506.03688».not_le_hammingBallVolume_card_strength_counterexample`,
  `Papers.«arxiv-2506.03688».IsOA.pow_sub_le_lam_mul_hammingBallVolume_coveringRadius`,
  `Papers.«arxiv-2506.03688».IsIrredundantOA.pow_le_hammingBallVolume_coveringRadius`:
  counterexample to the ambient-dimension typo `V_q(t, ρ)` in `\eqref{cov-arg}` / Theorem 11
  and repaired sphere-covering inequalities with `hammingBallVolume q n ρ` (Theorem 11).
* `Papers.«arxiv-2506.03688».not_forall_coveringRadius_eq_strength_of_natCard_eq`,
  `Papers.«arxiv-2506.03688».exists_maximalStrength_irredundantOA_coveringRadius_lt_strength`,
  `Papers.«arxiv-2506.03688».IsIrredundantOA.coveringRadius_le_strength_of_natCard_eq`,
  `Papers.«arxiv-2506.03688».IsIrredundantOA.`
  `coveringRadius_eq_strength_of_natCard_eq_of_ballVolume_lt`:
  formal refutation of `ρ = t` under all standing paper hypotheses, ternary tetracode
  counterexample (`IrOA(9, 4, 3, 2)` with `ρ = 1 < 2`), and repaired covering radius
  characterization for `IrOA(q ^ (n - t), n, q, t)` (Section 4.2, Theorem 12).
* `Papers.«arxiv-2506.03688».IsIrredundantOA.half_strength_le_coveringRadius`: lower bound
  `t / 2 ≤ coveringRadius C` for every nontrivial `IrOA(M, n, q, t)` (Section 4.2, Theorem 13).
* `Papers.«arxiv-2506.03688».exists_nondegenerate_irredundantOA_for_distance_bounds`:
  non-degenerate joint-hypothesis witness for the Section 4.1 minimum distance bounds
  realized by the first-order binary Reed–Muller code `R(1, 3)`.
* `Papers.«arxiv-2506.03688».exists_nondegenerate_irredundantOA_coveringRadius_eq_strength`:
  non-degenerate joint-hypothesis witness for the Section 4.2 Theorem 12 standing hypotheses and
  equality criterion realized by the zeroth-order binary Reed–Muller code `R(0, 1)`.

## Source correspondence

* `Irredundant_Orthogonal_Arrays.tex` (`arXiv:2506.03688v1`):
  * `\label{3}` (Theorem 9): `Papers.«arxiv-2506.03688».IsOA.hammingMinDist_le_card_sub_sub_one`.
  * `\label{00}` (Corollary 3):
    `Papers.«arxiv-2506.03688».IsIrredundantOA.hammingMinDist_bounds_of_one_lt_lam`,
    `Papers.«arxiv-2506.03688».IsIrredundantOA.hammingMinDist_bounds_of_one_lt_lam_refined`.
  * `\label{05}` (Theorem 10):
    `Papers.«arxiv-2506.03688».IsIrredundantOA.hammingMinDist_le_card_sub_sub_add_one_of_pow_le`.
  * `\label{099}` (Theorem 11):
    `Papers.«arxiv-2506.03688».not_le_hammingBallVolume_card_strength_counterexample`,
    `Papers.«arxiv-2506.03688».IsOA.pow_sub_le_lam_mul_hammingBallVolume_coveringRadius`,
    `Papers.«arxiv-2506.03688».IsIrredundantOA.pow_le_hammingBallVolume_coveringRadius`.
  * Section 4.2, Theorem 12 (lines 477–491):
    `Papers.«arxiv-2506.03688».not_forall_coveringRadius_eq_strength_of_natCard_eq`,
    `Papers.«arxiv-2506.03688».exists_maximalStrength_irredundantOA_coveringRadius_lt_strength`,
    `Papers.«arxiv-2506.03688».IsIrredundantOA.coveringRadius_le_strength_of_natCard_eq`,
    `Papers.«arxiv-2506.03688».IsIrredundantOA.`
    `coveringRadius_eq_strength_of_natCard_eq_of_ballVolume_lt`.
  * Section 4.2, Theorem 13 (lines 495–505):
    `Papers.«arxiv-2506.03688».IsIrredundantOA.half_strength_le_coveringRadius`.

## Formalization notes

* Equation `\eqref{cov-arg}` and Theorem 11 (`\label{099}`, `arXiv:2506.03688v1`, lines 456–473):
  states `|C| · V_q(t, ρ) ≥ q ^ n`, `lam · V_q(t, ρ) ≥ q ^ (n - t)`, and `V_q(t, ρ) ≥ q ^ t`
  using `t` instead of the ambient block length `n` in the Hamming ball volume `V_q(n, ρ)`.
  Counterexample on `reedMullerCode (ZMod 2) 1 3` (`IrOA(16, 8, 2, 3)` with `lam = 2` and `ρ = 2`,
  where `2 * V_2(3, 2) = 14 < 32` and `V_2(3, 2) = 7 < 8`) and repaired bounds with
  `hammingBallVolume q n ρ`.
* Section 4.2, Theorem 12 (`arXiv:2506.03688v1`, lines 477–491): states that every
  `IrOA(q ^ (n - t), n, q, t)` has `ρ = t`, relying on the `V_q(t, ρ) ≥ q ^ t` inequality from
  Theorem 11. Refuted under all standing paper hypotheses by
  `not_forall_coveringRadius_eq_strength_of_natCard_eq` via `TauCeti.tetracode` (`IrOA(9, 4, 3, 2)`
  of maximal strength `2` and `1`-perfect with `ρ = 1 < 2`), with sharp bounds `t / 2 ≤ ρ ≤ t` and
  `q ^ t ≤ V_q(n, ρ)` (and `ρ = t` whenever `V_q(n, t - 1) < q ^ t`).
-/

@[expose] public section

namespace Papers.arxiv_2506_03688

open Finset Function Set TauCeti

section MinimumDistanceBounds

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- Every orthogonal array `OA(M, n, q, t)` with at least two distinct codewords and index
`1 < lam` satisfies `d ≤ n - t`. -/
theorem IsOA.hammingMinDist_le_card_sub_of_one_lt_lam
    [Finite α] {C : Set (ι → α)} {t lam : ℕ} (h : IsOA C t lam) (hC : C.Nontrivial)
    (hlam : 1 < lam) :
    Set.hammingMinDist C ≤ Fintype.card ι - t := by
  let _ : Fintype α := Fintype.ofFinite α
  have hq : 2 ≤ Fintype.card α := by
    obtain ⟨x, _, y, _, hxy⟩ := hC
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Fintype.one_lt_card_iff.mpr ⟨x i, y i, hi⟩
  have hsing := Set.natCard_le_pow_card_sub_hammingMinDist_add_one hC
  rw [h.natCard_eq] at hsing
  have hpow : Fintype.card α ^ t ≤
      Fintype.card α ^ (Fintype.card ι - Set.hammingMinDist C + 1) :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans hsing
  have hexp : t ≤ Fintype.card ι - Set.hammingMinDist C + 1 :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < Fintype.card α)).mp hpow
  have hd_le : Set.hammingMinDist C ≤ Fintype.card ι := Set.hammingMinDist_le_card
  have hne : Set.hammingMinDist C ≠ Fintype.card ι - t + 1 := by
    intro heq
    have h1 := (h.lam_eq_one_iff_hammingMinDist_eq hC).mpr heq
    omega
  omega

/-- **Theorem 9 (`\label{3}`, Boyvalenkov–Boumova–Stoyanova)**: For any orthogonal array
`OA(M, n, q, t)` with `1 ≤ t`, `1 < lam`, and `lam * (q - 1) < (lam - 1) * (n - t)`, the minimum
Hamming distance satisfies `d ≤ n - t - 1`. -/
theorem IsOA.hammingMinDist_le_card_sub_sub_one
    {C : Set (ι → α)} {t lam : ℕ} (h : IsOA C t lam)
    (ht : 1 ≤ t) (hlam : 1 < lam)
    (hineq : lam * (Fintype.card α - 1) < (lam - 1) * (Fintype.card ι - t)) :
    Set.hammingMinDist C ≤ Fintype.card ι - t - 1 := by
  classical
  by_cases hC : C.Nontrivial
  swap
  · rw [Set.not_nontrivial_iff] at hC
    have hd0 : Set.hammingMinDist C = 0 := by
      by_contra hpos
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        Set.hammingMinDist_pos_iff.mp (by omega : 0 < Set.hammingMinDist C)
      exact hxy (hC hx hy)
    rw [hd0]
    exact Nat.zero_le _
  have hq : 2 ≤ Fintype.card α := by
    obtain ⟨x, _, y, _, hxy⟩ := hC
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Fintype.one_lt_card_iff.mpr ⟨x i, y i, hi⟩
  have hd_le : Set.hammingMinDist C ≤ Fintype.card ι - t :=
    h.hammingMinDist_le_card_sub_of_one_lt_lam hC hlam
  by_contra hgt
  push Not at hgt
  have hd_eq : Set.hammingMinDist C = Fintype.card ι - t := by omega
  obtain ⟨x₀, hx₀⟩ := hC.nonempty
  obtain ⟨T, _, hT_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) h.1
  have hT_fcard : Fintype.card T = t := by
    rw [Fintype.card_coe]
    exact hT_card
  let fT : Fin t ↪ ι :=
    (Fintype.equivFinOfCardEq hT_fcard).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hrange_fT : Finset.univ.image fT = T := by
    ext i
    simp only [fT, Finset.mem_image, Finset.mem_univ, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact ((Fintype.equivFinOfCardEq hT_fcard).symm j).2
    · intro hiT
      refine ⟨(Fintype.equivFinOfCardEq hT_fcard) ⟨i, hiT⟩, ?_⟩
      simp
  -- For each `j ∈ T`, let `A j` be the set of codewords agreeing with `x₀` on `T \ {j}`
  -- and disagreeing with `x₀` at `j`.
  let A (j : ι) : Finset (ι → α) :=
    C.toFinset.filter fun c ↦ (∀ i ∈ T.erase j, c i = x₀ i) ∧ c j ≠ x₀ j
  have hA_card : ∀ j ∈ T, (A j).card = lam * (Fintype.card α - 1) := by
    intro j hjT
    have herase_card : (T.erase j).card = t - 1 := by
      rw [Finset.card_erase_of_mem hjT, hT_card]
    have herase_fcard : Fintype.card (T.erase j) = t - 1 := by
      rw [Fintype.card_coe]
      exact herase_card
    let f₁ : Fin (t - 1) ↪ ι :=
      (Fintype.equivFinOfCardEq herase_fcard).symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hoa₁ := h.of_le (Nat.sub_le t 1)
    have hsub_t : t - (t - 1) = 1 := by omega
    rw [hsub_t, pow_one] at hoa₁
    let B_all : Finset (ι → α) := C.toFinset.filter fun c ↦ ∀ i ∈ T.erase j, c i = x₀ i
    have hB_all_card : B_all.card = lam * Fintype.card α := by
      have hset : B_all = {c ∈ C | ∀ k : Fin (t - 1), c (f₁ k) = x₀ (f₁ k)}.toFinset := by
        ext c
        simp only [B_all, f₁, Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq,
          Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
        refine and_congr_right fun _ ↦ ⟨fun hall k ↦
          hall _ ((Fintype.equivFinOfCardEq herase_fcard).symm k).2, fun hall i hi ↦ ?_⟩
        have h1 := hall ((Fintype.equivFinOfCardEq herase_fcard) ⟨i, hi⟩)
        simpa using h1
      rw [hset, ← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq]
      exact hoa₁.2 f₁ (fun k ↦ x₀ (f₁ k))
    let B_eq : Finset (ι → α) := C.toFinset.filter fun c ↦ ∀ i ∈ T, c i = x₀ i
    have hB_eq_card : B_eq.card = lam := by
      have hset : B_eq = {c ∈ C | ∀ k : Fin t, c (fT k) = x₀ (fT k)}.toFinset := by
        ext c
        simp only [B_eq, fT, Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq,
          Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
        refine and_congr_right fun _ ↦ ⟨fun hall k ↦
          hall _ ((Fintype.equivFinOfCardEq hT_fcard).symm k).2, fun hall i hi ↦ ?_⟩
        have h1 := hall ((Fintype.equivFinOfCardEq hT_fcard) ⟨i, hi⟩)
        simpa using h1
      rw [hset, ← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq]
      exact h.2 fT (fun k ↦ x₀ (fT k))
    have hpart_B : B_all = A j ∪ B_eq := by
      ext c
      simp only [B_all, A, B_eq, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hcC, hall⟩
        by_cases hcj : c j = x₀ j
        · refine Or.inr ⟨hcC, fun i hiT ↦ ?_⟩
          by_cases hij : i = j
          · subst hij; exact hcj
          · exact hall i (Finset.mem_erase.mpr ⟨hij, hiT⟩)
        · exact Or.inl ⟨hcC, hall, hcj⟩
      · rintro (⟨hcC, hall, _⟩ | ⟨hcC, hall⟩)
        · exact ⟨hcC, hall⟩
        · exact ⟨hcC, fun i hi ↦ hall i (Finset.mem_of_mem_erase hi)⟩
    have hdisj_B : Disjoint (A j) B_eq := by
      rw [Finset.disjoint_left]
      intro c hcA hcB
      simp only [A, B_eq, Finset.mem_filter] at hcA hcB
      exact hcA.2.2 (hcB.2 j hjT)
    have hsum_B : B_all.card = (A j).card + B_eq.card := by
      rw [hpart_B, Finset.card_union_of_disjoint hdisj_B]
    have hmul_sub : lam * Fintype.card α = lam * (Fintype.card α - 1) + lam := by
      have : Fintype.card α = (Fintype.card α - 1) + 1 := by omega
      conv_lhs => rw [this, mul_add, mul_one]
    omega
  have hdisj_A : (T : Set ι).PairwiseDisjoint A := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint (A j₁) (A j₂)
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [A, Finset.mem_filter] at hc₁ hc₂
    exact hc₁.2.2 (hc₂.2.1 j₁ (Finset.mem_erase.mpr ⟨hne, hj₁⟩))
  let C₁ : Finset (ι → α) := T.biUnion A
  have hC₁_card : C₁.card = t * (lam * (Fintype.card α - 1)) := by
    rw [Finset.card_biUnion hdisj_A, Finset.sum_congr rfl hA_card, Finset.sum_const, hT_card,
      smul_eq_mul]
  -- Every `c ∈ C₁` agrees with `x₀` on at most `1` coordinate outside `T`.
  have hC₁_agree_compl : ∀ c ∈ C₁,
      ((Finset.univ \ T).filter fun i ↦ c i = x₀ i).card ≤ 1 := by
    intro c hcC₁
    obtain ⟨j, hjT, hcAj⟩ := Finset.mem_biUnion.mp hcC₁
    simp only [A, Finset.mem_filter] at hcAj
    have hc_ne_x₀ : c ≠ x₀ := fun h0 ↦ hcAj.2.2 (by rw [h0])
    have hd_le_c : Fintype.card ι - t ≤ hammingDist x₀ c := by
      rw [← hd_eq]
      exact Set.hammingMinDist_le hx₀ (Set.mem_toFinset.mp hcAj.1) hc_ne_x₀.symm
    have hagree_all : (Finset.univ.filter fun i ↦ c i = x₀ i).card ≤ t := by
      have hcomp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ι)) (fun i ↦ c i = x₀ i)
      rw [Finset.card_univ] at hcomp
      have hhd : (Finset.univ.filter fun i ↦ ¬ c i = x₀ i).card = hammingDist x₀ c := by
        simp only [hammingDist, ne_eq, eq_comm]
      omega
    have hdisj_parts : Disjoint (T.erase j) ((Finset.univ \ T).filter fun i ↦ c i = x₀ i) := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have hiT : i ∈ T := Finset.mem_of_mem_erase hi₁
      have hnotT : i ∉ T := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi₂).1).2
      exact hnotT hiT
    have hunion_sub : (T.erase j) ∪ ((Finset.univ \ T).filter fun i ↦ c i = x₀ i) ⊆
        Finset.univ.filter fun i ↦ c i = x₀ i := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi₁ | hi₂
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcAj.2.1 i hi₁⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi₂).2⟩
    have hcard_union := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_parts,
      Finset.card_erase_of_mem hjT, hT_card] at hcard_union
    omega
  -- Double count pairs `(i, c)` with `i ∈ univ \ T`, `c ∈ C₁`, and `c i = x₀ i`.
  let P : Finset (ι × (ι → α)) :=
    ((Finset.univ \ T) ×ˢ C₁).filter fun p ↦ p.2 p.1 = x₀ p.1
  have hP_upper : P.card ≤ C₁.card := by
    have hpartP := Finset.card_eq_sum_card_fiberwise
      (f := fun p : ι × (ι → α) ↦ p.2) (s := P) (t := C₁)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
    rw [hpartP]
    calc
      ∑ c ∈ C₁, (P.filter fun p ↦ p.2 = c).card
        ≤ ∑ _c ∈ C₁, 1 := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          have hfib_sub : (P.filter fun p ↦ p.2 = c).image Prod.fst ⊆
              (Finset.univ \ T).filter fun i ↦ c i = x₀ i := by
            intro i hi
            obtain ⟨⟨i', c'⟩, hp, rfl⟩ := Finset.mem_image.mp hi
            simp only [P, Finset.mem_filter, Finset.mem_product] at hp
            rcases hp with ⟨⟨⟨hi_sdiff, _⟩, hagree⟩, rfl⟩
            exact Finset.mem_filter.mpr ⟨hi_sdiff, hagree⟩
          calc
            (P.filter fun p ↦ p.2 = c).card =
                ((P.filter fun p ↦ p.2 = c).image Prod.fst).card := by
              rw [Finset.card_image_of_injOn]
              intro p₁ hp₁ p₂ hp₂ hfst
              exact Prod.ext hfst
                ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
            _ ≤ ((Finset.univ \ T).filter fun i ↦ c i = x₀ i).card :=
              Finset.card_le_card hfib_sub
            _ ≤ 1 := hC₁_agree_compl c hc
      _ = C₁.card := by simp
  have hP_lower : (Fintype.card ι - t) * (t * (lam - 1)) ≤ P.card := by
    have hpartP := Finset.card_eq_sum_card_fiberwise
      (f := fun p : ι × (ι → α) ↦ p.1) (s := P) (t := Finset.univ \ T)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    have hcard_sdiff : (Finset.univ \ T).card = Fintype.card ι - t := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hT_card]
    rw [hpartP, ← hcard_sdiff]
    calc
      (Finset.univ \ T).card * (t * (lam - 1)) =
          ∑ _i ∈ Finset.univ \ T, t * (lam - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ \ T, (P.filter fun p ↦ p.1 = i).card := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hnotT : i ∉ T := (Finset.mem_sdiff.mp hi).2
        let D_slice : Finset (ι → α) := C₁.filter fun c ↦ c i = x₀ i
        have hD_le : D_slice.card ≤ (P.filter fun p ↦ p.1 = i).card := by
          refine Finset.card_le_card_of_injOn (fun c ↦ (i, c))
            (fun c hc ↦ ?_)
            (fun c₁ _ c₂ _ h ↦ (Prod.mk.inj h).2)
          have hc' := Finset.mem_filter.mp hc
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hc'.1⟩, hc'.2⟩, rfl⟩
        have hbi_sub : T.biUnion (fun j ↦ (A j).filter fun c ↦ c i = x₀ i) ⊆ D_slice := by
          intro c hc
          obtain ⟨j, hjT, hcj⟩ := Finset.mem_biUnion.mp hc
          simp only [Finset.mem_filter] at hcj
          simp only [D_slice, C₁, Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨⟨j, hjT, hcj.1⟩, hcj.2⟩
        have hdisj_slice : (T : Set ι).PairwiseDisjoint
            (fun j ↦ (A j).filter fun c ↦ c i = x₀ i) := by
          intro j₁ hj₁ j₂ hj₂ hne
          exact (hdisj_A hj₁ hj₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hfiber_j : ∀ j ∈ T, ((A j).filter fun c ↦ c i = x₀ i).card = lam - 1 := by
          intro j hjT
          let Ti : Finset ι := insert i (T.erase j)
          have hi_not_erase : i ∉ T.erase j := fun hm ↦ hnotT (Finset.mem_of_mem_erase hm)
          have hTi_card : Ti.card = t := by
            rw [Finset.card_insert_of_notMem hi_not_erase, Finset.card_erase_of_mem hjT, hT_card]
            omega
          have hTi_fcard : Fintype.card Ti = t := by
            rw [Fintype.card_coe]
            exact hTi_card
          let fTi : Fin t ↪ ι :=
            (Fintype.equivFinOfCardEq hTi_fcard).symm.toEmbedding.trans
              (Function.Embedding.subtype _)
          let E_all : Finset (ι → α) := C.toFinset.filter fun c ↦ ∀ u ∈ Ti, c u = x₀ u
          have hE_all_card : E_all.card = lam := by
            have hset : E_all = {c ∈ C | ∀ k : Fin t, c (fTi k) = x₀ (fTi k)}.toFinset := by
              ext c
              simp only [E_all, fTi, Finset.mem_filter, Set.mem_toFinset, Set.mem_ofPred_eq,
                Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
              refine and_congr_right fun _ ↦ ⟨fun hall k ↦
                hall _ ((Fintype.equivFinOfCardEq hTi_fcard).symm k).2, fun hall u hu ↦ ?_⟩
              have h1 := hall ((Fintype.equivFinOfCardEq hTi_fcard) ⟨u, hu⟩)
              simpa using h1
            rw [hset, ← Set.ncard_eq_toFinset_card', ← Nat.card_coe_set_eq]
            exact h.2 fTi (fun k ↦ x₀ (fTi k))
          have hE_split : E_all = insert x₀ ((A j).filter fun c ↦ c i = x₀ i) := by
            ext c
            simp only [E_all, A, Finset.mem_filter, Finset.mem_insert, Set.mem_toFinset]
            constructor
            · rintro ⟨hcC, hall⟩
              by_cases hcx₀ : c = x₀
              · exact Or.inl hcx₀
              · have hi_mem : i ∈ Ti := Finset.mem_insert_self i _
                refine Or.inr ⟨⟨hcC, fun u hu ↦ hall u (Finset.mem_insert_of_mem hu), ?_⟩,
                  hall i hi_mem⟩
                intro hcj
                have hd_le_c : Fintype.card ι - t ≤ hammingDist x₀ c := by
                  rw [← hd_eq]
                  exact Set.hammingMinDist_le hx₀ hcC (Ne.symm hcx₀)
                have hagree_all : (Finset.univ.filter fun u ↦ c u = x₀ u).card ≤ t := by
                  have hcomp := Finset.card_filter_add_card_filter_not
                    (s := (Finset.univ : Finset ι)) (fun u ↦ c u = x₀ u)
                  rw [Finset.card_univ] at hcomp
                  have hhd : (Finset.univ.filter fun u ↦ ¬ c u = x₀ u).card = hammingDist x₀ c := by
                    simp only [hammingDist, ne_eq, eq_comm]
                  omega
                have hsub_Ti1 : insert j Ti ⊆ Finset.univ.filter fun u ↦ c u = x₀ u := by
                  intro u hu
                  rcases Finset.mem_insert.mp hu with huj | huTi
                  · subst huj
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcj⟩
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hall u huTi⟩
                have hj_not_Ti : j ∉ Ti := by
                  simp only [Ti, Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false,
                    false_and, or_false]
                  rintro rfl
                  exact hnotT hjT
                have hcard_ins := Finset.card_le_card hsub_Ti1
                rw [Finset.card_insert_of_notMem hj_not_Ti, hTi_card] at hcard_ins
                omega
            · rintro (rfl | ⟨⟨hcC, hall, _⟩, hci⟩)
              · exact ⟨hx₀, fun _ _ ↦ rfl⟩
              · refine ⟨hcC, fun u hu ↦ ?_⟩
                simp only [Ti, Finset.mem_insert] at hu
                rcases hu with rfl | hu'
                · exact hci
                · exact hall u hu'
          have hx₀_notMem : x₀ ∉ (A j).filter fun c ↦ c i = x₀ i := by
            simp [A]
          rw [hE_split, Finset.card_insert_of_notMem hx₀_notMem] at hE_all_card
          omega
        calc
          t * (lam - 1) = ∑ _j ∈ T, (lam - 1) := by rw [Finset.sum_const, hT_card, smul_eq_mul]
          _ = ∑ j ∈ T, ((A j).filter fun c ↦ c i = x₀ i).card :=
              Finset.sum_congr rfl fun j hj ↦ (hfiber_j j hj).symm
          _ = (T.biUnion fun j ↦ (A j).filter fun c ↦ c i = x₀ i).card :=
              (Finset.card_biUnion hdisj_slice).symm
          _ ≤ D_slice.card := Finset.card_le_card hbi_sub
          _ ≤ (P.filter fun p ↦ p.1 = i).card := hD_le
  have hprod_le : t * ((Fintype.card ι - t) * (lam - 1)) ≤
      t * (lam * (Fintype.card α - 1)) := by
    calc
      t * ((Fintype.card ι - t) * (lam - 1)) = (Fintype.card ι - t) * (t * (lam - 1)) := by ring
      _ ≤ P.card := hP_lower
      _ ≤ C₁.card := hP_upper
      _ = t * (lam * (Fintype.card α - 1)) := hC₁_card
  have hcancel := Nat.le_of_mul_le_mul_left hprod_le ht
  rw [mul_comm (Fintype.card ι - t) (lam - 1)] at hcancel
  omega

omit [Fintype α] in
/-- **Corollary 3(1) (`\label{00}`)**: For any irredundant orthogonal array `IrOA(M, n, q, t)` with
at least two distinct codewords and index `1 < lam`, `t + 1 ≤ d ≤ n - t`. -/
theorem IsIrredundantOA.hammingMinDist_bounds_of_one_lt_lam
    [Finite α] {C : Set (ι → α)} {t lam : ℕ} (h : IsIrredundantOA C t lam) (hC : C.Nontrivial)
    (hlam : 1 < lam) :
    t + 1 ≤ Set.hammingMinDist C ∧ Set.hammingMinDist C ≤ Fintype.card ι - t :=
  ⟨(h.1.isIrredundantOA_iff_succ_le_hammingMinDist hC).mp h,
    h.1.hammingMinDist_le_card_sub_of_one_lt_lam hC hlam⟩

/-- **Corollary 3(2) (`\label{00}`)**: For any irredundant orthogonal array `IrOA(M, n, q, t)`
(`2 ≤ q`) with `1 ≤ t`, `1 < lam`, and `lam * (q - 1) < (lam - 1) * (n - t)`, we have
`t + 1 ≤ d ≤ n - t - 1` (which in particular implies `2 * t + 2 ≤ n`). -/
theorem IsIrredundantOA.hammingMinDist_bounds_of_one_lt_lam_refined
    {C : Set (ι → α)} {t lam : ℕ} (h : IsIrredundantOA C t lam)
    (hq : 2 ≤ Fintype.card α) (ht : 1 ≤ t) (hlam : 1 < lam)
    (hineq : lam * (Fintype.card α - 1) < (lam - 1) * (Fintype.card ι - t)) :
    t + 1 ≤ Set.hammingMinDist C ∧ Set.hammingMinDist C ≤ Fintype.card ι - t - 1 := by
  have hC : C.Nontrivial := h.1.nontrivial hq (by omega) (Or.inl ht)
  exact ⟨(h.1.isIrredundantOA_iff_succ_le_hammingMinDist hC).mp h,
    h.1.hammingMinDist_le_card_sub_sub_one ht hlam hineq⟩

/-- **Theorem 10 (`\label{05}`)**: Suppose `C` is an `IrOA(M, n, q, t)` (`2 ≤ q`) with `1 < lam`,
`q ^ m ≤ lam`, and `2 * t + m ≤ n`. Then `d ≤ n - t - m + 1`. -/
theorem IsIrredundantOA.hammingMinDist_le_card_sub_sub_add_one_of_pow_le
    {C : Set (ι → α)} {t lam m : ℕ} (h : IsIrredundantOA C t lam)
    (hq : 2 ≤ Fintype.card α) (hlam : 1 < lam)
    (hpow_lam : Fintype.card α ^ m ≤ lam) (hn : 2 * t + m ≤ Fintype.card ι) :
    Set.hammingMinDist C ≤ Fintype.card ι - t - m + 1 := by
  have hC : C.Nontrivial := h.1.nontrivial hq (by omega) (Or.inr hlam)
  have hsing := Set.natCard_le_pow_card_sub_hammingMinDist_add_one hC
  rw [h.1.natCard_eq] at hsing
  have hpow : Fintype.card α ^ (t + m) ≤
      Fintype.card α ^ (Fintype.card ι - Set.hammingMinDist C + 1) := by
    calc
      Fintype.card α ^ (t + m) = Fintype.card α ^ m * Fintype.card α ^ t := by
        rw [pow_add, mul_comm]
      _ ≤ lam * Fintype.card α ^ t := Nat.mul_le_mul_right _ hpow_lam
      _ ≤ Fintype.card α ^ (Fintype.card ι - Set.hammingMinDist C + 1) := hsing
  have hexp : t + m ≤ Fintype.card ι - Set.hammingMinDist C + 1 :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < Fintype.card α)).mp hpow
  have hd_le : Set.hammingMinDist C ≤ Fintype.card ι := Set.hammingMinDist_le_card
  omega

end MinimumDistanceBounds

section CoveringRadiusBounds

/-- **Counterexample to Equation `\eqref{cov-arg}` and Theorem 11 (`\label{099}`) with `t`**:
The first-order binary Reed–Muller code `reedMullerCode (ZMod 2) 1 3` (`[8, 4, 4]_2`) is an
`IrOA(16, 8, 2, 3)` of maximal strength `t = 3`, index `lam = 2`, and covering radius `ρ = 2`.
Using `t = 3` instead of `n = 8` in `V_q(·, ρ)` fails: `16 * V_2(3, 2) = 112 < 256 = 2 ^ 8`,
`2 * V_2(3, 2) = 14 < 32 = 2 ^ (8 - 3)`, and `V_2(3, 2) = 7 < 8 = 2 ^ 3`. -/
theorem not_le_hammingBallVolume_card_strength_counterexample :
    let C : Set (Fin 8 → ZMod 2) :=
      (reedMullerCode (ZMod 2) 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2)).image
        (fun f i ↦ f ((Fintype.equivFin (Fin 3 → ZMod 2)).symm i))
    IsMaximalStrengthOA C 3 2 ∧
      IsIrredundantOA C 3 2 ∧
      coveringRadius C = 2 ∧
      Nat.card C * hammingBallVolume 2 3 (coveringRadius C) < 2 ^ 8 ∧
      2 * hammingBallVolume 2 3 (coveringRadius C) < 2 ^ (8 - 3) ∧
      hammingBallVolume 2 3 (coveringRadius C) < 2 ^ 3 := by
  classical
  let e : Fin 8 ≃ (Fin 3 → ZMod 2) := (Fintype.equivFin (Fin 3 → ZMod 2)).symm
  let C₀ : Set ((Fin 3 → ZMod 2) → ZMod 2) :=
    (reedMullerCode (ZMod 2) 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2))
  let C : Set (Fin 8 → ZMod 2) := C₀.image (fun f i ↦ f (e i))
  have hirr₀ := reedMullerCode_zmod_two_isIrredundantOA_of_eq_two_mul_add_one (r := 1) (m := 3) rfl
  dsimp only at hirr₀
  have hdim₀ : Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) 1 3) = 4 :=
    finrank_reedMullerCode_zmod_two_of_eq_two_mul_add_one (r := 1) (m := 3) rfl
  have hirr_base : IsIrredundantOA C₀ 3 2 := by
    convert hirr₀.2.2.1 using 2
  have hirrC : IsIrredundantOA C 3 2 := by
    refine ⟨⟨by simp, fun f u ↦ ?_⟩, fun g c₁ c₂ hEq ↦ ?_⟩
    · let f₀ : Fin 3 ↪ (Fin 3 → ZMod 2) := f.trans e.toEmbedding
      have hbij : {c ∈ C | ∀ j, c (f j) = u j} ≃ {c₀ ∈ C₀ | ∀ j, c₀ (f₀ j) = u j} :=
        { toFun := fun c ↦
            ⟨fun x ↦ c.1 (e.symm x),
              by
                obtain ⟨c₀, hc₀, hc_eq⟩ := c.2.1
                convert hc₀ using 1
                ext x
                exact (congrFun hc_eq (e.symm x)).symm.trans (by simp),
              fun j ↦ by
                have := c.2.2 j
                simpa [f₀] using this⟩
          invFun := fun c₀ ↦
            ⟨fun i ↦ c₀.1 (e i), ⟨c₀.1, c₀.2.1, rfl⟩, fun j ↦ c₀.2.2 j⟩
          left_inv := fun c ↦ by
            ext i
            simp
          right_inv := fun c₀ ↦ by
            ext x
            simp }
      rw [Nat.card_congr hbij]
      exact hirr_base.1.2 f₀ u
    · obtain ⟨c₀₁, hc₀₁, hc₁_eq⟩ := c₁.2
      obtain ⟨c₀₂, hc₀₂, hc₂_eq⟩ := c₂.2
      let g₀ : Fin (Fintype.card (Fin 3 → ZMod 2) - 3) ↪ (Fin 3 → ZMod 2) :=
        (Fin.castLEEmb (by simp)).trans (g.trans e.toEmbedding)
      have hsub_eq : (⟨c₀₁, hc₀₁⟩ : C₀) = ⟨c₀₂, hc₀₂⟩ := by
        refine hirr_base.2 g₀ (funext fun j ↦ ?_)
        have hj := congrFun hEq (Fin.castLE (by simp) j)
        simpa [g₀, ← hc₁_eq, ← hc₂_eq] using hj
      have hc₀_eq : c₀₁ = c₀₂ := congrArg Subtype.val hsub_eq
      exact Subtype.ext (hc₁_eq.symm.trans (hc₀_eq ▸ hc₂_eq))
  have hC₀_ne : (reedMullerCode (ZMod 2) 1 3 : LinearCode (ZMod 2) (Fin 3 → ZMod 2)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim₀
    omega
  have hsd0 : (reedMullerCode (ZMod 2) ((1 : ℕ) : ℤ) 3).IsSelfDual := hirr₀.1
  rw [show ((1 : ℕ) : ℤ) = 1 from rfl] at hsd0
  have hdual₀_ne :
      (reedMullerCode (ZMod 2) 1 3 : LinearCode (ZMod 2) (Fin 3 → ZMod 2)).euclideanDual ≠ ⊥ := by
    rwa [hsd0.euclideanDual_eq]
  have hMax_raw := isMaximalStrengthOA_linearCode_of_euclideanDual_ne_bot hdual₀_ne
  dsimp only at hMax_raw
  have hdDual₀ :
      (((reedMullerCode (ZMod 2) 1 3 : LinearCode (ZMod 2) (Fin 3 → ZMod 2)).euclideanDual :
        Set ((Fin 3 → ZMod 2) → ZMod 2))).hammingMinDist = 4 := by
    rw [hsd0.euclideanDual_eq]
    simpa using hammingMinDist_reedMullerCode_zmod_two (r := 1) (m := 3) (by omega)
  have hMax₀ : IsMaximalStrengthOA C₀ 3 2 := by
    convert hMax_raw using 2
    · rw [hdDual₀]
    · rw [hdDual₀, hdim₀, ZMod.card]
      norm_num
  have hMaxC : IsMaximalStrengthOA C 3 2 := by
    refine ⟨hirrC.1, fun t' lam' hOA' ↦ hMax₀.2 t' lam' ⟨?_, fun f₀ u ↦ ?_⟩⟩
    · have hcard8 : Fintype.card (Fin 3 → ZMod 2) = Fintype.card (Fin 8) :=
        Fintype.card_congr e.symm
      exact hOA'.1.trans_eq hcard8.symm
    · let f : Fin t' ↪ Fin 8 := f₀.trans e.symm.toEmbedding
      have hbij : {c₀ ∈ C₀ | ∀ j, c₀ (f₀ j) = u j} ≃ {c ∈ C | ∀ j, c (f j) = u j} :=
        { toFun := fun c₀ ↦
            ⟨fun i ↦ c₀.1 (e i), ⟨c₀.1, c₀.2.1, rfl⟩, fun j ↦ by
              simpa [f] using c₀.2.2 j⟩
          invFun := fun c ↦
            ⟨fun x ↦ c.1 (e.symm x),
              by
                obtain ⟨c₀, hc₀, hc_eq⟩ := c.2.1
                convert hc₀ using 1
                ext x
                exact (congrFun hc_eq (e.symm x)).symm.trans (by simp),
              fun j ↦ by
                have := c.2.2 j
                simpa [f] using this⟩
          left_inv := fun c₀ ↦ by
            ext x
            simp
          right_inv := fun c ↦ by
            ext i
            simp }
      rw [Nat.card_congr hbij]
      exact hOA'.2 f u
  have hC_ne : C.Nonempty := ⟨0, ⟨0, (reedMullerCode (ZMod 2) 1 3).zero_mem, rfl⟩⟩
  have hC_card : Nat.card C = 16 := by
    rw [hirrC.1.natCard_eq, ZMod.card]
    norm_num
  have hcov_ge2 : 2 ≤ coveringRadius C := by
    by_contra hlt
    have hcov_le1 : coveringRadius C ≤ 1 := by omega
    have hsp := pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le hC_ne hcov_le1
    rw [hC_card, ZMod.card, Fintype.card_fin] at hsp
    norm_num [hammingBallVolume_def, Finset.sum_range_succ, hammingSphereVolume_def] at hsp
  have hcov_le2 : coveringRadius C ≤ 2 := by
    rw [coveringRadius_le_iff hC_ne]
    intro y
    let y₀ : (Fin 3 → ZMod 2) → ZMod 2 := fun x ↦ y (e.symm x)
    have h1_mem : (1 : (Fin 3 → ZMod 2) → ZMod 2) ∈ C₀ := by
      have h := eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) (r := 1) (n := 3)
        (f := (1 : MvPolynomial (Fin 3) (ZMod 2))) (by simp)
      rw [SetLike.mem_coe]
      convert h using 1
      ext x
      simp [evalFuncLinearMap_apply]
    have hx0_mem : (fun x : Fin 3 → ZMod 2 ↦ x 0) ∈ C₀ := by
      have h := eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) (r := 1) (n := 3)
        (f := MvPolynomial.X 0) (by simp)
      rw [SetLike.mem_coe]
      convert h using 1
      ext x
      simp [evalFuncLinearMap_apply]
    have hx1_mem : (fun x : Fin 3 → ZMod 2 ↦ x 1) ∈ C₀ := by
      have h := eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) (r := 1) (n := 3)
        (f := MvPolynomial.X 1) (by simp)
      rw [SetLike.mem_coe]
      convert h using 1
      ext x
      simp [evalFuncLinearMap_apply]
    have hx2_mem : (fun x : Fin 3 → ZMod 2 ↦ x 2) ∈ C₀ := by
      have h := eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) (r := 1) (n := 3)
        (f := MvPolynomial.X 2) (by simp)
      rw [SetLike.mem_coe]
      convert h using 1
      ext x
      simp [evalFuncLinearMap_apply]
    have haff_mem : ∀ (a0 a1 a2 a3 : ZMod 2),
        (fun x : Fin 3 → ZMod 2 ↦ a0 + a1 * x 0 + a2 * x 1 + a3 * x 2) ∈ C₀ := by
      intro a0 a1 a2 a3
      have hlin : (fun x : Fin 3 → ZMod 2 ↦ a0 + a1 * x 0 + a2 * x 1 + a3 * x 2) =
          a0 • (1 : (Fin 3 → ZMod 2) → ZMod 2) + a1 • (fun x ↦ x 0) +
            a2 • (fun x ↦ x 1) + a3 • (fun x ↦ x 2) := by
        ext x
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hlin]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ h1_mem) (Submodule.smul_mem _ _ hx0_mem))
        (Submodule.smul_mem _ _ hx1_mem)) (Submodule.smul_mem _ _ hx2_mem)
    have hex_aff : ∃ c₀ ∈ C₀, hammingDist y₀ c₀ ≤ 2 := by
      let b0 := y₀ 0
      let b1 := y₀ ![1, 0, 0] - y₀ 0
      let b2 := y₀ ![0, 1, 0] - y₀ 0
      let b3 := y₀ ![0, 0, 1] - y₀ 0
      let g : (Fin 3 → ZMod 2) → ZMod 2 := fun x ↦ b0 + b1 * x 0 + b2 * x 1 + b3 * x 2
      let r : (Fin 3 → ZMod 2) → ZMod 2 := fun x ↦ y₀ x - g x
      have hr_zero : r 0 = 0 ∧ r ![1, 0, 0] = 0 ∧ r ![0, 1, 0] = 0 ∧ r ![0, 0, 1] = 0 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [r, g, b0, b1, b2, b3, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h_four : ∀ (d1 d2 d3 d4 : ZMod 2),
          ∃ (s0 s1 s2 s3 : ZMod 2),
            hammingDist
              (fun x : Fin 3 → ZMod 2 ↦
                (if x = ![1, 1, 0] then d1 else 0) + (if x = ![1, 0, 1] then d2 else 0) +
                (if x = ![0, 1, 1] then d3 else 0) + (if x = ![1, 1, 1] then d4 else 0))
              (fun x ↦ s0 + s1 * x 0 + s2 * x 1 + s3 * x 2) ≤ 2 := by
        decide
      obtain ⟨s0, s1, s2, s3, hdist_r⟩ :=
        h_four (r ![1, 1, 0]) (r ![1, 0, 1]) (r ![0, 1, 1]) (r ![1, 1, 1])
      have hr_eq : r = fun x : Fin 3 → ZMod 2 ↦
          (if x = ![1, 1, 0] then r ![1, 1, 0] else 0) +
          (if x = ![1, 0, 1] then r ![1, 0, 1] else 0) +
          (if x = ![0, 1, 1] then r ![0, 1, 1] else 0) +
          (if x = ![1, 1, 1] then r ![1, 1, 1] else 0) := by
        ext x
        have hx_cases :
            x = 0 ∨ x = ![1, 0, 0] ∨ x = ![0, 1, 0] ∨ x = ![0, 0, 1] ∨
              x = ![1, 1, 0] ∨ x = ![1, 0, 1] ∨ x = ![0, 1, 1] ∨ x = ![1, 1, 1] := by
          revert x
          decide
        rcases hx_cases with h | h | h | h | h | h | h | h <;> subst h
        · rw [hr_zero.1]
          simp only [show (0 : Fin 3 → ZMod 2) ≠ ![1, 1, 0] by decide,
            show (0 : Fin 3 → ZMod 2) ≠ ![1, 0, 1] by decide,
            show (0 : Fin 3 → ZMod 2) ≠ ![0, 1, 1] by decide,
            show (0 : Fin 3 → ZMod 2) ≠ ![1, 1, 1] by decide, ↓reduceIte, add_zero]
        · rw [hr_zero.2.1]
          simp only [show (![1, 0, 0] : Fin 3 → ZMod 2) ≠ ![1, 1, 0] by decide,
            show (![1, 0, 0] : Fin 3 → ZMod 2) ≠ ![1, 0, 1] by decide,
            show (![1, 0, 0] : Fin 3 → ZMod 2) ≠ ![0, 1, 1] by decide,
            show (![1, 0, 0] : Fin 3 → ZMod 2) ≠ ![1, 1, 1] by decide, ↓reduceIte, add_zero]
        · rw [hr_zero.2.2.1]
          simp only [show (![0, 1, 0] : Fin 3 → ZMod 2) ≠ ![1, 1, 0] by decide,
            show (![0, 1, 0] : Fin 3 → ZMod 2) ≠ ![1, 0, 1] by decide,
            show (![0, 1, 0] : Fin 3 → ZMod 2) ≠ ![0, 1, 1] by decide,
            show (![0, 1, 0] : Fin 3 → ZMod 2) ≠ ![1, 1, 1] by decide, ↓reduceIte, add_zero]
        · rw [hr_zero.2.2.2]
          simp only [show (![0, 0, 1] : Fin 3 → ZMod 2) ≠ ![1, 1, 0] by decide,
            show (![0, 0, 1] : Fin 3 → ZMod 2) ≠ ![1, 0, 1] by decide,
            show (![0, 0, 1] : Fin 3 → ZMod 2) ≠ ![0, 1, 1] by decide,
            show (![0, 0, 1] : Fin 3 → ZMod 2) ≠ ![1, 1, 1] by decide, ↓reduceIte, add_zero]
        · simp only [show (![1, 1, 0] : Fin 3 → ZMod 2) ≠ ![1, 0, 1] by decide,
            show (![1, 1, 0] : Fin 3 → ZMod 2) ≠ ![0, 1, 1] by decide,
            show (![1, 1, 0] : Fin 3 → ZMod 2) ≠ ![1, 1, 1] by decide, ↓reduceIte, add_zero]
        · simp only [show (![1, 0, 1] : Fin 3 → ZMod 2) ≠ ![1, 1, 0] by decide,
            show (![1, 0, 1] : Fin 3 → ZMod 2) ≠ ![0, 1, 1] by decide,
            show (![1, 0, 1] : Fin 3 → ZMod 2) ≠ ![1, 1, 1] by decide, ↓reduceIte, zero_add,
            add_zero]
        · simp only [show (![0, 1, 1] : Fin 3 → ZMod 2) ≠ ![1, 1, 0] by decide,
            show (![0, 1, 1] : Fin 3 → ZMod 2) ≠ ![1, 0, 1] by decide,
            show (![0, 1, 1] : Fin 3 → ZMod 2) ≠ ![1, 1, 1] by decide, ↓reduceIte, zero_add,
            add_zero]
        · simp only [show (![1, 1, 1] : Fin 3 → ZMod 2) ≠ ![1, 1, 0] by decide,
            show (![1, 1, 1] : Fin 3 → ZMod 2) ≠ ![1, 0, 1] by decide,
            show (![1, 1, 1] : Fin 3 → ZMod 2) ≠ ![0, 1, 1] by decide, ↓reduceIte, zero_add]
      refine ⟨fun x ↦ (b0 + s0) + (b1 + s1) * x 0 + (b2 + s2) * x 1 + (b3 + s3) * x 2,
        haff_mem _ _ _ _, ?_⟩
      have hdist_eq :
          hammingDist y₀ (fun x ↦ (b0 + s0) + (b1 + s1) * x 0 + (b2 + s2) * x 1 + (b3 + s3) * x 2) =
            hammingDist r (fun x ↦ s0 + s1 * x 0 + s2 * x 1 + s3 * x 2) := by
        simp only [hammingDist, r, g, ne_eq]
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlin_id :
            (y₀ x - (b0 + b1 * x 0 + b2 * x 1 + b3 * x 2) = s0 + s1 * x 0 + s2 * x 1 + s3 * x 2) ↔
              (y₀ x = b0 + s0 + (b1 + s1) * x 0 + (b2 + s2) * x 1 + (b3 + s3) * x 2) := by
          constructor
          · intro hsub
            calc
              y₀ x = (y₀ x - (b0 + b1 * x 0 + b2 * x 1 + b3 * x 2)) +
                  (b0 + b1 * x 0 + b2 * x 1 + b3 * x 2) := by ring
              _ = (s0 + s1 * x 0 + s2 * x 1 + s3 * x 2) +
                  (b0 + b1 * x 0 + b2 * x 1 + b3 * x 2) := by rw [hsub]
              _ = b0 + s0 + (b1 + s1) * x 0 + (b2 + s2) * x 1 + (b3 + s3) * x 2 := by ring
          · intro heq
            rw [heq]
            ring
        exact not_congr hlin_id.symm
      rw [hdist_eq, hr_eq]
      exact hdist_r
    obtain ⟨c₀, hc₀, hdist₀⟩ := hex_aff
    refine ⟨fun i ↦ c₀ (e i), ⟨c₀, hc₀, rfl⟩, mem_hammingBall.mpr ?_⟩
    have hdist_eq : hammingDist (fun i ↦ c₀ (e i)) y = hammingDist y₀ c₀ := by
      rw [hammingDist_comm]
      simp only [hammingDist, y₀]
      refine Finset.card_bij (fun i _ ↦ e i)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simpa using hi)
        (fun i₁ _ i₂ _ h ↦ e.injective h)
        (fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply x⟩
          simpa using hx)
    omega
  have hcov_eq : coveringRadius C = 2 := le_antisymm hcov_le2 hcov_ge2
  have hvol : hammingBallVolume 2 3 2 = 7 := by
    norm_num [hammingBallVolume_def, Finset.sum_range_succ, hammingSphereVolume_def]
  dsimp only
  change IsMaximalStrengthOA C 3 2 ∧ IsIrredundantOA C 3 2 ∧ coveringRadius C = 2 ∧
    Nat.card C * hammingBallVolume 2 3 (coveringRadius C) < 2 ^ 8 ∧
    2 * hammingBallVolume 2 3 (coveringRadius C) < 2 ^ (8 - 3) ∧
    hammingBallVolume 2 3 (coveringRadius C) < 2 ^ 3
  refine ⟨hMaxC, hirrC, hcov_eq, ?_, ?_, ?_⟩
  · rw [hC_card, hcov_eq, hvol]
    norm_num
  · rw [hcov_eq, hvol]
    norm_num
  · rw [hcov_eq, hvol]
    norm_num

section GeneralCoveringBounds

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-- **Theorem 11(1) (`\label{099}`, repaired)**: Every nonempty orthogonal array `OA(M, n, q, t)`
with covering radius `ρ = coveringRadius C` satisfies
`q ^ (n - t) ≤ lam * hammingBallVolume q n ρ`. -/
theorem IsOA.pow_sub_le_lam_mul_hammingBallVolume_coveringRadius
    {C : Set (ι → α)} {t lam : ℕ} (h : IsOA C t lam) (hC : C.Nonempty) :
    Fintype.card α ^ (Fintype.card ι - t) ≤
      lam * hammingBallVolume (Fintype.card α) (Fintype.card ι) (coveringRadius C) := by
  have hsp := pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le hC
    (le_rfl (a := coveringRadius C))
  rw [h.natCard_eq] at hsp
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · have hemp : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    rcases isEmpty_or_nonempty ι with hi | ⟨⟨i₀⟩⟩
    · have hci : Fintype.card ι = 0 := Fintype.card_eq_zero
      have ht0 : t = 0 := by
        have := h.1
        omega
      subst ht0
      rw [hci] at hsp ⊢
      simpa using hsp
    · obtain ⟨c, _⟩ := hC
      exact False.elim (hemp.false (c i₀))
  · have hpow_split : Fintype.card α ^ Fintype.card ι =
        Fintype.card α ^ t * Fintype.card α ^ (Fintype.card ι - t) := by
      rw [← pow_add, Nat.add_sub_of_le h.1]
    rw [hpow_split, mul_comm lam, mul_assoc] at hsp
    exact Nat.le_of_mul_le_mul_left hsp (pow_pos hpos t)

/-- **Theorem 11(2) (`\label{099}`, repaired)**: Every nonempty irredundant orthogonal array
`IrOA(M, n, q, t)` with covering radius `ρ = coveringRadius C` satisfies
`q ^ t ≤ hammingBallVolume q n ρ`. -/
theorem IsIrredundantOA.pow_le_hammingBallVolume_coveringRadius
    {C : Set (ι → α)} {t lam : ℕ} (h : IsIrredundantOA C t lam) (hC : C.Nonempty) :
    Fintype.card α ^ t ≤
      hammingBallVolume (Fintype.card α) (Fintype.card ι) (coveringRadius C) := by
  have hsp := pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le hC
    (le_rfl (a := coveringRadius C))
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · have hemp : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    rcases isEmpty_or_nonempty ι with hi | ⟨⟨i₀⟩⟩
    · have hci : Fintype.card ι = 0 := Fintype.card_eq_zero
      have ht0 : t = 0 := by
        have := h.1.1
        omega
      have hcard0 := h.1.natCard_eq
      subst ht0
      have hlam1 : 1 ≤ lam := by
        have hposC : 0 < Nat.card C := Nat.card_pos_iff.mpr ⟨hC.to_subtype, Set.toFinite C⟩
        rw [hcard0] at hposC
        simp at hposC
        omega
      rw [hcard0] at hsp
      rw [hci] at hsp ⊢
      simp at hsp ⊢
      nlinarith
    · obtain ⟨c, _⟩ := hC
      exact False.elim (hemp.false (c i₀))
  · have hM : Nat.card C ≤ Fintype.card α ^ (Fintype.card ι - t) := h.natCard_le_pow_card_sub
    have hpow_split : Fintype.card α ^ Fintype.card ι =
        Fintype.card α ^ (Fintype.card ι - t) * Fintype.card α ^ t := by
      rw [← pow_add, Nat.sub_add_cancel h.1.le_card]
    have hle : Fintype.card α ^ (Fintype.card ι - t) * Fintype.card α ^ t ≤
        Fintype.card α ^ (Fintype.card ι - t) *
          hammingBallVolume (Fintype.card α) (Fintype.card ι) (coveringRadius C) := by
      calc
        Fintype.card α ^ (Fintype.card ι - t) * Fintype.card α ^ t =
            Fintype.card α ^ Fintype.card ι := hpow_split.symm
        _ ≤ Nat.card C *
              hammingBallVolume (Fintype.card α) (Fintype.card ι) (coveringRadius C) := hsp
        _ ≤ Fintype.card α ^ (Fintype.card ι - t) *
              hammingBallVolume (Fintype.card α) (Fintype.card ι) (coveringRadius C) :=
            Nat.mul_le_mul_right _ hM
    exact Nat.le_of_mul_le_mul_left hle (pow_pos hpos _)

/-- **Section 4.2, Theorem 13**: Every irredundant orthogonal array `IrOA(M, n, q, t)` with at
least two distinct codewords satisfies `t / 2 ≤ coveringRadius C`. -/
theorem IsIrredundantOA.half_strength_le_coveringRadius
    {C : Set (ι → α)} {t lam : ℕ} (h : IsIrredundantOA C t lam) (hC : C.Nontrivial) :
    t / 2 ≤ coveringRadius C := by
  classical
  have hd : t + 1 ≤ Set.hammingMinDist C :=
    (h.1.isIrredundantOA_iff_succ_le_hammingMinDist hC).mp h
  obtain ⟨c₁, hc₁, c₂, hc₂, hne, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
  let r : ℕ := (Set.hammingMinDist C - 1) / 2
  let E : Finset ι := Finset.univ.filter fun i ↦ c₁ i ≠ c₂ i
  have hE_card : E.card = Set.hammingMinDist C := hdist
  obtain ⟨S, hSE, hScard⟩ := Finset.exists_subset_card_eq (s := E) (n := r) (by omega)
  let y : ι → α := fun i ↦ if i ∈ S then c₂ i else c₁ i
  have hy_c₁ : hammingDist y c₁ = r := by
    have hsub : (Finset.univ.filter fun i ↦ y i ≠ c₁ i) = S := by
      ext i
      simp only [y, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hne_y
        by_contra hiS
        simp [hiS] at hne_y
      · intro hiS
        simp only [hiS, ↓reduceIte]
        exact (Finset.mem_filter.mp (hSE hiS)).2.symm
    rw [hammingDist, hsub, hScard]
  have hr_le_inf : r ≤ hammingDistInf y C := by
    obtain ⟨c, hcC, hdist_c⟩ := exists_mem_hammingDist_eq_hammingDistInf y hC.nonempty
    rw [← hdist_c]
    by_cases hcc₁ : c = c₁
    · subst hcc₁
      rw [hy_c₁]
    · have hd_cc₁ : Set.hammingMinDist C ≤ hammingDist c₁ c :=
        Set.hammingMinDist_le hc₁ hcC (Ne.symm hcc₁)
      have htri := hammingDist_triangle c₁ y c
      rw [hammingDist_comm c₁ y, hy_c₁] at htri
      omega
  have hr_le_cov : r ≤ coveringRadius C :=
    hr_le_inf.trans (hammingDistInf_le_coveringRadius hC.nonempty y)
  omega

/-- **Section 4.2, Theorem 12 (part 1, repaired)**: Every irredundant orthogonal array
`IrOA(q ^ (n - t), n, q, t)` over a nonempty alphabet (`1 ≤ q`) satisfies `coveringRadius C ≤ t`
(combining with `IsIrredundantOA.half_strength_le_coveringRadius` and
`IsIrredundantOA.pow_le_hammingBallVolume_coveringRadius` for the lower bounds
`t / 2 ≤ coveringRadius C` and `q ^ t ≤ hammingBallVolume q n (coveringRadius C)`). -/
theorem IsIrredundantOA.coveringRadius_le_strength_of_natCard_eq
    {C : Set (ι → α)} {t lam : ℕ} (h : IsIrredundantOA C t lam)
    (hq : 1 ≤ Fintype.card α) (hM : Nat.card C = Fintype.card α ^ (Fintype.card ι - t)) :
    coveringRadius C ≤ t := by
  classical
  have _ : Nonempty α := Fintype.card_pos_iff.mp hq
  have hoa' : IsOA C (Fintype.card ι - t) 1 := h.isOA_card_sub_one hM
  have hC_ne : C.Nonempty := hoa'.nonempty hq le_rfl
  rw [coveringRadius_le_iff hC_ne]
  intro y
  let g : Fin (Fintype.card ι - t) ↪ ι :=
    (Fin.castLEEmb (Nat.sub_le _ _)).trans (Fintype.equivFin ι).symm.toEmbedding
  have hex_c : ∃ c ∈ C, ∀ j : Fin (Fintype.card ι - t), c (g j) = y (g j) := by
    have h1 := hoa'.2 g (fun j ↦ y (g j))
    have hpos : 0 < Nat.card {c ∈ C | ∀ j, c (g j) = y (g j)} := by omega
    rw [Nat.card_coe_set_eq, Set.ncard_pos (Set.toFinite _)] at hpos
    obtain ⟨c, hcC, hc⟩ := hpos
    exact ⟨c, hcC, hc⟩
  obtain ⟨c, hcC, hc_agree⟩ := hex_c
  refine ⟨c, hcC, mem_hammingBall.mpr ?_⟩
  let S : Finset ι := Finset.univ.image g
  have hS_card : S.card = Fintype.card ι - t := by
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
  have hdiff_sub : (Finset.univ.filter fun i ↦ c i ≠ y i) ⊆ Finset.univ \ S := by
    intro i hi
    rw [Finset.mem_filter] at hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiS ↦ ?_⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hiS
    exact hi.2 (hc_agree j)
  calc
    hammingDist c y ≤ (Finset.univ \ S).card := Finset.card_le_card hdiff_sub
    _ = Fintype.card ι - (Fintype.card ι - t) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hS_card]
    _ = t := Nat.sub_sub_self h.1.le_card

/-- **Section 4.2, Theorem 12 (part 2, equality criterion)**: Whenever an irredundant orthogonal
array `IrOA(q ^ (n - t), n, q, t)` (`1 ≤ t`, `2 ≤ q`) additionally satisfies
`hammingBallVolume q n (t - 1) < q ^ t`, its covering radius is `coveringRadius C = t`. -/
theorem IsIrredundantOA.coveringRadius_eq_strength_of_natCard_eq_of_ballVolume_lt
    {C : Set (ι → α)} {t lam : ℕ} (h : IsIrredundantOA C t lam)
    (hq : 2 ≤ Fintype.card α) (ht : 1 ≤ t)
    (hM : Nat.card C = Fintype.card α ^ (Fintype.card ι - t))
    (hvol : hammingBallVolume (Fintype.card α) (Fintype.card ι) (t - 1) < Fintype.card α ^ t) :
    coveringRadius C = t := by
  have hle : coveringRadius C ≤ t := h.coveringRadius_le_strength_of_natCard_eq (by omega) hM
  have hC_ne : C.Nonempty := by
    have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    exact (h.isOA_card_sub_one hM).nonempty (by omega) le_rfl
  have hcov_lb := h.pow_le_hammingBallVolume_coveringRadius hC_ne
  by_contra hne
  have hlt : coveringRadius C ≤ t - 1 := by omega
  have hmono : hammingBallVolume (Fintype.card α) (Fintype.card ι) (coveringRadius C) ≤
      hammingBallVolume (Fintype.card α) (Fintype.card ι) (t - 1) := by
    rw [hammingBallVolume_def, hammingBallVolume_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun _ _ _ ↦ Nat.zero_le _)
  omega

end GeneralCoveringBounds

/-- **Counterexample to Section 4.2 Theorem 12**: The ternary tetracode `TauCeti.tetracode`
(`[4, 2, 3]_3`) is an `IrOA(9, 4, 3, 2)` of maximal strength `t = 2`, index `lam = 1`, and
cardinality `9 = 3 ^ (4 - 2)`, yet its covering radius is `coveringRadius tetracode = 1 < 2`. -/
theorem exists_maximalStrength_irredundantOA_coveringRadius_lt_strength :
    IsMaximalStrengthOA (tetracode : Set (Fin 4 → ZMod 3)) 2 1 ∧
      IsIrredundantOA (tetracode : Set (Fin 4 → ZMod 3)) 2 1 ∧
      Nat.card (tetracode : Set (Fin 4 → ZMod 3)) = 3 ^ (4 - 2) ∧
      coveringRadius (tetracode : Set (Fin 4 → ZMod 3)) = 1 := by
  have hsd := isSelfDual_tetracode
  have hd := hammingMinDist_tetracode
  have h := isIrredundantOA_of_isSelfDual hsd
  dsimp only at h
  have hirr : IsIrredundantOA (tetracode : Set (Fin 4 → ZMod 3)) 2 1 := by
    convert h.2.1 using 2 <;> simp [hd, Fintype.card_fin, ZMod.card]
  have hmax : IsMaximalStrengthOA (tetracode : Set (Fin 4 → ZMod 3)) 2 1 := by
    refine ⟨hirr.1, fun t' lam' hoa' ↦ ?_⟩
    by_contra hgt
    have hle3 : 3 ≤ t' := by omega
    have hoa3 := hoa'.of_le hle3
    have hcard3 := hoa3.natCard_eq
    rw [ZMod.card] at hcard3
    change Nat.card tetracode = lam' * 3 ^ (t' - 3) * 3 ^ 3 at hcard3
    rw [natCard_tetracode] at hcard3
    have hpos : 1 ≤ lam' * 3 ^ (t' - 3) := Nat.mul_pos (by
      by_contra h0
      have : lam' = 0 := by omega
      subst this
      simp at hcard3) (Nat.one_le_pow _ _ (by omega))
    nlinarith
  have hcard : Nat.card (tetracode : Set (Fin 4 → ZMod 3)) = 3 ^ (4 - 2) := by
    change Nat.card tetracode = 3 ^ (4 - 2)
    rw [natCard_tetracode]
    norm_num
  have hperf : IsPerfectCode (tetracode : Set (Fin 4 → ZMod 3)) 1 := by
    rw [isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq]
    refine ⟨pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist
      (by rw [hd]), ?_⟩
    rw [ZMod.card, Fintype.card_fin]
    change Nat.card tetracode * hammingBallVolume 3 4 1 = 3 ^ 4
    rw [natCard_tetracode]
    norm_num [hammingBallVolume_def, Finset.sum_range_succ, hammingSphereVolume_def]
  have hnt : (tetracode : Set (Fin 4 → ZMod 3)).Nontrivial :=
    ⟨0, tetracode.zero_mem, ![1, 0, 1, 1], SetLike.mem_coe.mpr (by simp), by decide⟩
  have hcov : coveringRadius (tetracode : Set (Fin 4 → ZMod 3)) = 1 :=
    hperf.coveringRadius_eq hnt (by simp)
  exact ⟨hmax, hirr, hcard, hcov⟩

/-- **Refutation of Section 4.2, Theorem 12 (`Irredundant_Orthogonal_Arrays.tex:477–491`,
`arXiv:2506.03688v1`)**: The compiled claim that every `IrOA(q ^ (n - t), n, q, t)` has
covering radius `ρ = t` is false even under all standing paper hypotheses (`2 ≤ q`, `1 ≤ t`,
`2 * t ≤ n`, `C.Nontrivial`, `IsMaximalStrengthOA C t lam`, `IsIrredundantOA C t lam`, and
`Nat.card C = q ^ (n - t)`), as witnessed by `TauCeti.tetracode` (`ρ = 1 < 2`). -/
theorem not_forall_coveringRadius_eq_strength_of_natCard_eq :
    ¬ ∀ {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
        {C : Set (ι → α)} {t lam : ℕ},
        2 ≤ Fintype.card α →
        1 ≤ t →
        2 * t ≤ Fintype.card ι →
        C.Nontrivial →
        IsMaximalStrengthOA C t lam →
        IsIrredundantOA C t lam →
        Nat.card C = Fintype.card α ^ (Fintype.card ι - t) →
        coveringRadius C = t := by
  intro h
  have htetra := exists_maximalStrength_irredundantOA_coveringRadius_lt_strength
  have hnt : (tetracode : Set (Fin 4 → ZMod 3)).Nontrivial :=
    ⟨0, tetracode.zero_mem, ![1, 0, 1, 1], SetLike.mem_coe.mpr (by simp), by decide⟩
  have hcov := h (ι := Fin 4) (α := ZMod 3) (C := (tetracode : Set (Fin 4 → ZMod 3)))
    (t := 2) (lam := 1) (by simp [ZMod.card]) (by omega) (by simp) hnt
    htetra.1 htetra.2.1 (by simpa [ZMod.card, Fintype.card_fin] using htetra.2.2.1)
  omega

end CoveringRadiusBounds

section JointWitnesses

/-- Non-degenerate joint-hypothesis witness for the Section 4.1 minimum distance bounds
(Theorem 9, Corollary 3(1)–(2), and Theorem 10): the first-order binary Reed–Muller code
`reedMullerCode (ZMod 2) 1 3` (`[8, 4, 4]_2`) forms a nontrivial `IrOA(16, 8, 2, 3)` with
`q = 2`, `t = 3`, `lam = 2`, `m = 1`, `2 * (2 - 1) < (2 - 1) * (8 - 3)`, `2 ^ 1 ≤ 2`, and
`2 * 3 + 1 ≤ 8`, attaining minimum Hamming distance `4`. -/
theorem exists_nondegenerate_irredundantOA_for_distance_bounds :
    ∃ (C : Set ((Fin 3 → ZMod 2) → ZMod 2)),
      C.Nontrivial ∧
        IsIrredundantOA C 3 2 ∧
        2 ≤ Fintype.card (ZMod 2) ∧
        1 ≤ 3 ∧
        1 < 2 ∧
        2 * (Fintype.card (ZMod 2) - 1) <
          (2 - 1) * (Fintype.card (Fin 3 → ZMod 2) - 3) ∧
        Fintype.card (ZMod 2) ^ 1 ≤ 2 ∧
        2 * 3 + 1 ≤ Fintype.card (Fin 3 → ZMod 2) ∧
        Set.hammingMinDist C = 4 := by
  let C : Set ((Fin 3 → ZMod 2) → ZMod 2) :=
    (reedMullerCode (ZMod 2) 1 3 : Set ((Fin 3 → ZMod 2) → ZMod 2))
  have hrm := reedMullerCode_zmod_two_isIrredundantOA_of_eq_two_mul_add_one (r := 1) (m := 3) rfl
  dsimp only at hrm
  have hirr : IsIrredundantOA C 3 2 := by
    convert hrm.2.2.1 using 2
  have hq : 2 ≤ Fintype.card (ZMod 2) := by simp [ZMod.card]
  have hC : C.Nontrivial := hirr.1.nontrivial hq (by omega) (Or.inl (by omega))
  have hd : Set.hammingMinDist C = 4 := by
    simpa [C] using hammingMinDist_reedMullerCode_zmod_two (r := 1) (m := 3) (by omega)
  refine ⟨C, hC, hirr, hq, by omega, by omega, ?_, ?_, ?_, hd⟩ <;>
    simp [ZMod.card]

/-- Non-degenerate joint-hypothesis witness for the Section 4.2 Theorem 12 standing hypotheses and
covering radius equality criterion
(`IsIrredundantOA.coveringRadius_eq_strength_of_natCard_eq_of_ballVolume_lt`): the zeroth-order
binary Reed–Muller code `reedMullerCode (ZMod 2) 0 1` (`[2, 1, 2]_2`) forms a nontrivial
maximal-strength `IrOA(2, 2, 2, 1)` with `M = 2 = 2 ^ (2 - 1)` and
`hammingBallVolume 2 2 0 = 1 < 2 = 2 ^ 1`, yielding `coveringRadius C = 1`. -/
theorem exists_nondegenerate_irredundantOA_coveringRadius_eq_strength :
    ∃ (C : Set ((Fin 1 → ZMod 2) → ZMod 2)),
      C.Nontrivial ∧
        IsMaximalStrengthOA C 1 1 ∧
        IsIrredundantOA C 1 1 ∧
        2 ≤ Fintype.card (ZMod 2) ∧
        1 ≤ 1 ∧
        2 * 1 ≤ Fintype.card (Fin 1 → ZMod 2) ∧
        Nat.card C = Fintype.card (ZMod 2) ^ (Fintype.card (Fin 1 → ZMod 2) - 1) ∧
        hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin 1 → ZMod 2)) (1 - 1) <
          Fintype.card (ZMod 2) ^ 1 ∧
        coveringRadius C = 1 := by
  let C : Set ((Fin 1 → ZMod 2) → ZMod 2) :=
    (reedMullerCode (ZMod 2) 0 1 : Set ((Fin 1 → ZMod 2) → ZMod 2))
  have hrm := reedMullerCode_zmod_two_isIrredundantOA_of_eq_two_mul_add_one (r := 0) (m := 1) rfl
  dsimp only at hrm
  have hirr : IsIrredundantOA C 1 1 := by
    convert hrm.2.2.1 using 2
  have hMax : IsMaximalStrengthOA C 1 1 := by
    refine ⟨hirr.1, fun t' lam' hOA' ↦ ?_⟩
    have hcard1 := hirr.1.natCard_eq
    have hcard2 := hOA'.natCard_eq
    have hle2 : t' ≤ 2 := by simpa using hOA'.le_card
    by_contra hgt
    have ht'2 : t' = 2 := by omega
    rw [ht'2] at hcard2
    simp [ZMod.card] at hcard1 hcard2
    omega
  have hq : 2 ≤ Fintype.card (ZMod 2) := by simp [ZMod.card]
  have hC : C.Nontrivial := hirr.1.nontrivial hq (by omega) (Or.inl (by omega))
  have hM : Nat.card C = Fintype.card (ZMod 2) ^ (Fintype.card (Fin 1 → ZMod 2) - 1) := by
    rw [hirr.1.natCard_eq]
    simp [ZMod.card]
  have hvol :
      hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin 1 → ZMod 2)) (1 - 1) <
        Fintype.card (ZMod 2) ^ 1 := by
    simp [ZMod.card, hammingBallVolume_def]
  have hcov : coveringRadius C = 1 :=
    hirr.coveringRadius_eq_strength_of_natCard_eq_of_ballVolume_lt hq le_rfl hM hvol
  exact ⟨C, hC, hMax, hirr, hq, le_rfl, by simp, hM, hvol, hcov⟩

end JointWitnesses

end Papers.arxiv_2506_03688
