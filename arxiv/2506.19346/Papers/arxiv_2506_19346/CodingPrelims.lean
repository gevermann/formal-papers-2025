module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Two classes
   of NMDS codes from Roth-Lempel codes", arXiv:2506.19346 (v1),
   https://arxiv.org/abs/2506.19346v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.InformationTheory.Hamming
import TauCeti.InformationTheory.Coding.Duality

/-!
# MDS Equivalences, NMDS Weight Distributions, and Skipped-Vandermonde Determinants

This module formalizes Lemmas 2.1, 2.2, and 2.6 from Section 2 of Zhonghao Liang and Qunying Liao,
*"Two classes of NMDS codes from Roth-Lempel codes"* (`arXiv:2506.19346v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2506_19346.mds_tfae`: equivalence of the MDS property for a proper nonzero
  linear code, linear independence of every `k` columns of a full-row-rank generator matrix,
  linear independence of every `n - k` columns of a parity-check matrix, and the MDS property of
  the Euclidean dual.
* `Papers.arxiv_2506_19346.weightDistribution_min_eq_euclideanDual`,
  `Papers.arxiv_2506_19346.weightDistribution_eq_of_isNMDS`,
  `Papers.arxiv_2506_19346.weightDistribution_euclideanDual_eq_of_isNMDS`: equality
  `A_{n - k} = A_k⊥` and closed-form weight distributions of an `[n, k, n - k]` NMDS code and
  its Euclidean dual.
* `Papers.arxiv_2506_19346.vandermondeSkipLast`,
  `Papers.arxiv_2506_19346.det_vandermondeSkipLast`: determinant of the `n × n` Vandermonde-type
  matrix skipping the `(n - 1)`-st power.
-/

public section

namespace Papers.arxiv_2506_19346

open scoped Matrix Polynomial

/-! ### Section 2.1: MDS Code Equivalences -/

/-- **Lemma 2.1**: For a proper nonzero `[n, k]` linear code `C` with
full-row-rank generator matrix `G` and parity-check matrix `H`, the following are equivalent:
(1) `C` is MDS;
(2) every `k` columns of `G` are linearly independent;
(3) every `n - k` columns of `H` are linearly independent;
(4) `C.euclideanDual` is MDS. -/
theorem mds_tfae {F ι κ ρ : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [Fintype κ]
    {C : TauCeti.LinearCode F ι} {G : Matrix κ ι F} {H : Matrix ρ ι F}
    (hbot : C ≠ ⊥) (htop : C ≠ ⊤)
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hH : C.IsParityCheckMatrix H) :
    [ TauCeti.IsMDS C,
      ∀ s : Set ι, s.ncard = Module.finrank F C → LinearIndepOn F G.col s,
      ∀ t : Set ι, t.ncard = Fintype.card ι - Module.finrank F C → LinearIndepOn F H.col t,
      TauCeti.IsMDS C.euclideanDual ].TFAE := by
  tfae_have 1 ↔ 2 :=
    TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hbot hG hli
  tfae_have 1 ↔ 3 :=
    TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hbot hH
  tfae_have 1 ↔ 4 :=
    TauCeti.isMDS_iff_isMDS_euclideanDual hbot htop
  tfae_finish

/-! ### Section 2.2: Weight Distribution of NMDS Codes -/

section NMDSWeight

private lemma card_shorten_compl_eq_pow {F ι : Type*} [Field F] [Fintype F]
    [Finite ι] (C : TauCeti.LinearCode F ι) (S : Finset ι) :
    Nat.card {c : ι → F // c ∈ C ∧ ∀ i ∈ S, c i = 0} =
      Fintype.card F ^ Module.finrank F (TauCeti.shorten C (Sᶜ : Set ι)) := by
  classical
  cases nonempty_fintype ι
  let e : {c : ι → F // c ∈ C ∧ ∀ i ∈ S, c i = 0} ≃ TauCeti.shorten C (Sᶜ : Set ι) :=
    { toFun := fun c ↦ ⟨fun j ↦ c.1 j.1, TauCeti.mem_shorten.mpr
        ⟨c.1, c.2.1, fun i hi ↦ c.2.2 i (by simpa using hi), fun _ ↦ rfl⟩⟩
      invFun := fun y ↦ ⟨Subtype.val.extend y.1 0,
        TauCeti.mem_shorten_iff_extend_mem.mp y.2,
        fun i hi ↦ Function.extend_val_apply' (p := (· ∈ (Sᶜ : Set ι))) (by simpa using hi)⟩
      left_inv := fun c ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i ∈ S
        · dsimp only
          rw [Function.extend_val_apply' (p := (· ∈ (Sᶜ : Set ι))) (by simpa using hi),
            c.2.2 i hi]
          simp
        · exact Function.extend_val_apply (by simpa using hi)
      right_inv := fun y ↦ Subtype.ext <| funext fun j ↦
        Function.extend_val_apply j.2 }
  rw [← Module.card_eq_pow_finrank, Nat.card_eq_fintype_card, ← Fintype.card_congr e]

private lemma finrank_shorten_compl_eq {F ι : Type*} [Field F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) {k : ℕ} (hk : Module.finrank F C = k) (S : Finset ι) :
    Module.finrank F (TauCeti.shorten C (Sᶜ : Set ι)) + (Fintype.card ι - k) =
      (Fintype.card ι - S.card) +
        Module.finrank F (TauCeti.shorten C.euclideanDual (S : Set ι)) := by
  classical
  have h1 := Submodule.finrank_add_finrank_euclideanDual (TauCeti.shorten C (Sᶜ : Set ι))
  rw [TauCeti.euclideanDual_shorten] at h1
  have heq : (↥(S : Set ι)ᶜ) ≃ {i : ι // ¬ i ∈ S} := Equiv.subtypeEquivRight (fun _ ↦ Iff.rfl)
  rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_coe] at h1
  have h2 := TauCeti.finrank_puncture_add_finrank_shorten_compl C.euclideanDual (Sᶜ : Set ι)
  rw [compl_compl] at h2
  have h3 := Submodule.finrank_add_finrank_euclideanDual C
  rw [hk] at h3
  omega

private lemma shorten_eq_bot_of_card_lt_hammingMinDist {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {D : TauCeti.LinearCode F ι} {S : Finset ι}
    (hS : S.card < (D : Set (ι → F)).hammingMinDist) :
    TauCeti.shorten D (S : Set ι) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  obtain ⟨x, hxD, hx0, hxy⟩ := TauCeti.mem_shorten.mp hy
  have hx_zero : x = 0 := by
    by_contra hne
    have hsupp : Finset.univ.filter (fun i ↦ x i ≠ 0) ⊆ S := fun i hi ↦ by
      by_contra hiS
      exact (Finset.mem_filter.mp hi).2 (hx0 i hiS)
    have hwt : hammingNorm x ≤ S.card := (Finset.card_le_card hsupp).trans (by simp)
    have hd_le := Set.hammingMinDist_le_hammingNorm D.zero_mem hxD hne
    omega
  ext j
  rw [← hxy j, hx_zero, Pi.zero_apply]
  rfl

private lemma card_zero_coords {F ι : Type*} [Zero F] [DecidableEq F] [Fintype ι] (c : ι → F) :
    (Finset.univ.filter fun i ↦ c i = 0).card = Fintype.card ι - hammingNorm c := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i ↦ c i = 0)
  rw [Finset.card_univ] at h
  have hnorm : hammingNorm c = (Finset.univ.filter fun i ↦ ¬ c i = 0).card := rfl
  omega

private lemma double_count_nonzero_vanishing {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (C : TauCeti.LinearCode F ι) {k r : ℕ}
    (hk_lt : k < Fintype.card ι)
    (hd : (C : Set (ι → F)).hammingMinDist = Fintype.card ι - k) (hr : r ≤ k) :
    ∑ S ∈ (Finset.univ : Finset ι).powersetCard (k - r),
      (Fintype.card F ^ Module.finrank F (TauCeti.shorten C (Sᶜ : Set ι)) - 1) =
    ∑ m ∈ Finset.range (r + 1),
      (C : Set (ι → F)).weightDistribution (Fintype.card ι - k + m) * (k - m).choose (r - m) := by
  classical
  let C₀ := Finset.univ.filter fun c : ι → F ↦ c ∈ C ∧ c ≠ 0
  have hS_cnt : ∀ S : Finset ι,
      (C₀.filter fun c ↦ ∀ i ∈ S, c i = 0).card =
        Fintype.card F ^ Module.finrank F (TauCeti.shorten C (Sᶜ : Set ι)) - 1 := by
    intro S
    have h0_mem : (0 : ι → F) ∈ Finset.univ.filter fun c : ι → F ↦ c ∈ C ∧ ∀ i ∈ S, c i = 0 := by
      simp
    have herase : (Finset.univ.filter fun c : ι → F ↦ c ∈ C ∧ ∀ i ∈ S, c i = 0).erase 0 =
        C₀.filter fun c ↦ ∀ i ∈ S, c i = 0 := by
      ext c
      simp only [C₀, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← herase, Finset.card_erase_of_mem h0_mem, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card, card_shorten_compl_eq_pow C S]
  have hswap : ∑ S ∈ (Finset.univ : Finset ι).powersetCard (k - r),
      (C₀.filter fun c ↦ ∀ i ∈ S, c i = 0).card =
      ∑ c ∈ C₀, ((Finset.univ.filter fun i ↦ c i = 0).powersetCard (k - r)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.subset_iff]
    tauto
  have hwt_eq : ∀ w : ℕ, 0 < w → (C : Set (ι → F)).weightDistribution w =
      (C₀.filter fun c ↦ hammingNorm c = w).card := by
    intro w hw
    rw [Set.weightDistribution_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun c _ ↦ c) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro c hc
      simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨⟨hc.1, fun h0 ↦ ?_⟩, hc.2⟩
      rw [h0, hammingNorm_zero] at hc
      omega
    · intro c hc
      simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact ⟨c, ⟨hc.1.1, hc.2⟩, rfl⟩
  have hc_range : ∀ c ∈ C₀, hammingNorm c - (Fintype.card ι - k) ∈ Finset.range (r + 1) ∨
      ((Finset.univ.filter fun i ↦ c i = 0).powersetCard (k - r)).card = 0 := by
    intro c hc
    simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hd_le : Fintype.card ι - k ≤ hammingNorm c :=
      hd ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem hc.1 hc.2
    have hwt_le : hammingNorm c ≤ Fintype.card ι := hammingNorm_le_card_fintype
    by_cases hm : hammingNorm c - (Fintype.card ι - k) ≤ r
    · exact Or.inl (Finset.mem_range_succ_iff.mpr hm)
    · right
      rw [Finset.card_powersetCard, card_zero_coords]
      exact Nat.choose_eq_zero_of_lt (by omega)
  simp_rw [← hS_cnt]
  rw [hswap]
  have hsplit : ∑ c ∈ C₀, ((Finset.univ.filter fun i ↦ c i = 0).powersetCard (k - r)).card =
      ∑ c ∈ C₀ with hammingNorm c - (Fintype.card ι - k) ∈ Finset.range (r + 1),
        ((Finset.univ.filter fun i ↦ c i = 0).powersetCard (k - r)).card := by
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    split_ifs with hmem
    · rfl
    · exact (hc_range c hc).resolve_left hmem
  rw [hsplit, ← Finset.sum_fiberwise_of_maps_to
    (g := fun c ↦ hammingNorm c - (Fintype.card ι - k))
    (fun _ hc ↦ (Finset.mem_filter.mp hc).2)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ r := Finset.mem_range_succ_iff.mp hm
  have hterm : ∀ c ∈ (C₀.filter fun c ↦
      hammingNorm c - (Fintype.card ι - k) ∈ Finset.range (r + 1)).filter
        (fun c ↦ hammingNorm c - (Fintype.card ι - k) = m),
      ((Finset.univ.filter fun i ↦ c i = 0).powersetCard (k - r)).card =
        (k - m).choose (r - m) := by
    intro c hc
    have hc' := Finset.mem_filter.mp hc
    have hm_eq : hammingNorm c - (Fintype.card ι - k) = m := hc'.2
    have hc0 := Finset.mem_filter.mp hc'.1
    have hcC := Finset.mem_filter.mp hc0.1
    have hd_le : Fintype.card ι - k ≤ hammingNorm c :=
      hd ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem hcC.2.1 hcC.2.2
    have hwt_le : hammingNorm c ≤ Fintype.card ι := hammingNorm_le_card_fintype
    rw [Finset.card_powersetCard, card_zero_coords]
    have hsub_eq : Fintype.card ι - hammingNorm c = k - m := by omega
    rw [hsub_eq, ← Nat.choose_symm (by omega : r - m ≤ k - m)]
    congr 1
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hwt_eq _ (by omega)]
  congr 2
  ext c
  simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨hcC, hc0⟩, _⟩, hwt⟩
    have hd_le : Fintype.card ι - k ≤ hammingNorm c :=
      hd ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem hcC hc0
    exact ⟨⟨hcC, hc0⟩, by omega⟩
  · rintro ⟨⟨hcC, hc0⟩, hwt⟩
    have hwt_le : hammingNorm c ≤ Fintype.card ι := hammingNorm_le_card_fintype
    exact ⟨⟨⟨hcC, hc0⟩, Finset.mem_range_succ_iff.mpr (by omega)⟩, by omega⟩

/-- **Lemma 2.2 (`\label{NMDSweight}`, first claim)**: An `[n, k, n - k]` NMDS code `C` and its
Euclidean dual `C⊥` have the same number of minimum-weight codewords: `A_{n - k} = A_k⊥`. -/
theorem weightDistribution_min_eq_euclideanDual {F ι : Type*} [Field F] [Finite F]
    [DecidableEq F] [Fintype ι] {C : TauCeti.LinearCode F ι} {k : ℕ}
    (hbot : C ≠ ⊥) (htop : C ≠ ⊤) (hk : Module.finrank F C = k)
    (hd : (C : Set (ι → F)).hammingMinDist = Fintype.card ι - k)
    (hd_dual : (C.euclideanDual : Set (ι → F)).hammingMinDist = k) :
    (C : Set (ι → F)).weightDistribution (Fintype.card ι - k) =
      (C.euclideanDual : Set (ι → F)).weightDistribution k := by
  classical
  cases nonempty_fintype F
  have hk_lt : k < Fintype.card ι := by
    have hlt := Submodule.finrank_lt htop
    rw [hk, Module.finrank_fintype_fun_eq_card] at hlt
    exact hlt
  have h1 := double_count_nonzero_vanishing C hk_lt hd (Nat.zero_le k)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    exact hbot (Submodule.finrank_eq_zero.mp hk)
  have hdual_lt : Fintype.card ι - k < Fintype.card ι := by omega
  have hd_dual' : (C.euclideanDual : Set (ι → F)).hammingMinDist =
      Fintype.card ι - (Fintype.card ι - k) := by omega
  have h2 := double_count_nonzero_vanishing C.euclideanDual hdual_lt hd_dual'
    (Nat.zero_le (Fintype.card ι - k))
  simp only [Nat.sub_zero, zero_add, Finset.range_one, Finset.sum_singleton, add_zero,
    Nat.choose_zero_right, mul_one] at h1 h2
  have h_bij : ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
      (Fintype.card F ^ Module.finrank F (TauCeti.shorten C (Sᶜ : Set ι)) - 1) =
      ∑ T ∈ (Finset.univ : Finset ι).powersetCard (Fintype.card ι - k),
      (Fintype.card F ^ Module.finrank F (TauCeti.shorten C.euclideanDual (Tᶜ : Set ι)) - 1) := by
    refine Finset.sum_bij (fun S _ ↦ Finset.univ \ S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_univ _, by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS.2]⟩
    · intro S₁ _ S₂ _ h
      have h1' := congrArg (fun U : Finset ι ↦ Finset.univ \ U) h
      simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₁),
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ S₂)] using h1'
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      refine ⟨Finset.univ \ T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ T)⟩
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hT.2]
      omega
    · intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hdim := finrank_shorten_compl_eq C hk S
      have hset : (((Finset.univ \ S : Finset ι) : Set ι)ᶜ) = (S : Set ι) := by
        ext x; simp
      rw [hset]
      congr 2
      omega
  rw [← h1, h_bij, h2, Nat.sub_sub_self (Nat.le_of_lt hk_lt)]

/-- **Lemma 2.2 (`\label{NMDSweight}`, equation `\eqref{ANMDS}`)**: For an `[n, k, n - k]` NMDS
code `C` and `1 ≤ ℓ ≤ k`, the weight multiplicity `A_{n - k + ℓ}` is determined explicitly by
`q`, `n`, `k`, `ℓ`, and `A_{n - k}`. -/
theorem weightDistribution_eq_of_isNMDS {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {C : TauCeti.LinearCode F ι} {k ℓ : ℕ}
    (hk : Module.finrank F C = k)
    (hd : (C : Set (ι → F)).hammingMinDist = Fintype.card ι - k)
    (hd_dual : (C.euclideanDual : Set (ι → F)).hammingMinDist = k)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    ((C : Set (ι → F)).weightDistribution (Fintype.card ι - k + ℓ) : ℤ) =
      ((Fintype.card ι).choose (k - ℓ) : ℤ) *
        ∑ j ∈ Finset.range ℓ,
          (-1 : ℤ) ^ j * ((Fintype.card ι - k + ℓ).choose j : ℤ) *
            ((Fintype.card F : ℤ) ^ (ℓ - j) - 1) +
      (-1 : ℤ) ^ ℓ * (k.choose ℓ : ℤ) *
        ((C : Set (ι → F)).weightDistribution (Fintype.card ι - k) : ℤ) := by
  have hk_lt : k < Fintype.card ι := by
    by_contra hge
    have hle := Submodule.finrank_le C
    rw [hk, Module.finrank_fintype_fun_eq_card] at hle
    have heq : k = Fintype.card ι := by omega
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    rw [hk, heq] at hsum
    have hdual_bot : C.euclideanDual = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    rw [hdual_bot] at hd_dual
    change ((⊥ : Submodule F (ι → F)) : Set (ι → F)).hammingMinDist = k at hd_dual
    simp at hd_dual
    omega
  have hk_le : k ≤ Fintype.card ι := Nat.le_of_lt hk_lt
  let n := Fintype.card ι
  let q : ℤ := Fintype.card F
  let A : ℕ → ℤ := fun m ↦ ((C : Set (ι → F)).weightDistribution (n - k + m) : ℤ)
  let f : ℕ → ℤ := fun r ↦ ∑ m ∈ Finset.range (r + 1), A m * ((k - m).choose (r - m) : ℤ)
  have hf_zero : f 0 = A 0 := by simp [f]
  have hf_pos : ∀ r, 1 ≤ r → r ≤ k → f r = (n.choose (k - r) : ℤ) * (q ^ r - 1) := by
    intro r hr1 hrk
    have hnat := double_count_nonzero_vanishing C hk_lt hd hrk
    have hdim : ∀ S ∈ (Finset.univ : Finset ι).powersetCard (k - r),
        Module.finrank F (TauCeti.shorten C (Sᶜ : Set ι)) = r := by
      intro S hS
      have hScard : S.card = k - r := (Finset.mem_powersetCard.mp hS).2
      have hsh_bot := shorten_eq_bot_of_card_lt_hammingMinDist
        (D := C.euclideanDual) (S := S) (by omega)
      have hrel := finrank_shorten_compl_eq C hk S
      rw [hsh_bot, finrank_bot, add_zero] at hrel
      omega
    have hsum_lhs : ∑ S ∈ (Finset.univ : Finset ι).powersetCard (k - r),
        (Fintype.card F ^ Module.finrank F (TauCeti.shorten C (Sᶜ : Set ι)) - 1) =
        n.choose (k - r) * (Fintype.card F ^ r - 1) := by
      rw [Finset.sum_congr rfl fun S hS ↦ by rw [hdim S hS]]
      simp [Finset.card_powersetCard, n]
    rw [hsum_lhs] at hnat
    have hint := congrArg (fun x : ℕ ↦ (x : ℤ)) hnat
    push_cast [Nat.one_le_pow r (Fintype.card F) Fintype.card_pos] at hint
    exact hint.symm
  have hinv : ∑ r ∈ Finset.range (ℓ + 1),
      (-1 : ℤ) ^ (ℓ - r) * ((k - r).choose (ℓ - r) : ℤ) * f r = A ℓ := by
    simp_rw [f, Finset.mul_sum]
    have hsig1 : ∑ r ∈ Finset.range (ℓ + 1), ∑ m ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (ℓ - r) * ((k - r).choose (ℓ - r) : ℤ) *
          (A m * ((k - m).choose (r - m) : ℤ)) =
        ∑ p ∈ (Finset.range (ℓ + 1)).sigma (fun r ↦ Finset.range (r + 1)),
          (-1 : ℤ) ^ (ℓ - p.1) * ((k - p.1).choose (ℓ - p.1) : ℤ) *
            (A p.2 * ((k - p.2).choose (p.1 - p.2) : ℤ)) :=
      (Finset.sum_sigma (Finset.range (ℓ + 1)) (fun r ↦ Finset.range (r + 1))
        (fun p ↦ (-1 : ℤ) ^ (ℓ - p.1) * ((k - p.1).choose (ℓ - p.1) : ℤ) *
          (A p.2 * ((k - p.2).choose (p.1 - p.2) : ℤ)))).symm
    rw [hsig1]
    have hbij : ∑ p ∈ (Finset.range (ℓ + 1)).sigma (fun r ↦ Finset.range (r + 1)),
        (-1 : ℤ) ^ (ℓ - p.1) * ((k - p.1).choose (ℓ - p.1) : ℤ) *
          (A p.2 * ((k - p.2).choose (p.1 - p.2) : ℤ)) =
        ∑ m ∈ Finset.range (ℓ + 1), A m *
          ∑ j ∈ Finset.range (ℓ - m + 1),
            (-1 : ℤ) ^ ((ℓ - m) - j) * ((k - (m + j)).choose ((ℓ - m) - j) : ℤ) *
              ((k - m).choose j : ℤ) := by
      have hsig2 : ∑ m ∈ Finset.range (ℓ + 1), A m *
            ∑ j ∈ Finset.range (ℓ - m + 1),
              (-1 : ℤ) ^ ((ℓ - m) - j) * ((k - (m + j)).choose ((ℓ - m) - j) : ℤ) *
                ((k - m).choose j : ℤ) =
          ∑ q' ∈ (Finset.range (ℓ + 1)).sigma (fun m ↦ Finset.range (ℓ - m + 1)),
            A q'.1 * ((-1 : ℤ) ^ ((ℓ - q'.1) - q'.2) *
              ((k - (q'.1 + q'.2)).choose ((ℓ - q'.1) - q'.2) : ℤ) *
              ((k - q'.1).choose q'.2 : ℤ)) := by
        simp_rw [Finset.mul_sum]
        exact (Finset.sum_sigma (Finset.range (ℓ + 1)) (fun m ↦ Finset.range (ℓ - m + 1))
          (fun q' ↦ A q'.1 * ((-1 : ℤ) ^ ((ℓ - q'.1) - q'.2) *
            ((k - (q'.1 + q'.2)).choose ((ℓ - q'.1) - q'.2) : ℤ) *
            ((k - q'.1).choose q'.2 : ℤ)))).symm
      rw [hsig2]
      refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hr, hm⟩
        have hr' := Finset.mem_range_succ_iff.mp hr
        have hm' := Finset.mem_range_succ_iff.mp hm
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_range_succ_iff.mpr (by dsimp; omega),
           Finset.mem_range_succ_iff.mpr (by dsimp; omega)⟩
      · intro p₁ hp₁ p₂ hp₂ h
        have hm₁ := Finset.mem_range_succ_iff.mp (Finset.mem_sigma.mp hp₁).2
        have hm₂ := Finset.mem_range_succ_iff.mp (Finset.mem_sigma.mp hp₂).2
        have hfst : p₁.2 = p₂.2 := congrArg Sigma.fst h
        have hsnd : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by simpa using congrArg Sigma.snd h
        rcases p₁ with ⟨r₁, m₁⟩
        rcases p₂ with ⟨r₂, m₂⟩
        dsimp at hfst hsnd hm₁ hm₂
        have hr_eq : r₁ = r₂ := by omega
        subst hfst hr_eq
        rfl
      · intro q' hq'
        rcases Finset.mem_sigma.mp hq' with ⟨hm, hj⟩
        have hm' := Finset.mem_range_succ_iff.mp hm
        have hj' := Finset.mem_range_succ_iff.mp hj
        refine ⟨⟨q'.1 + q'.2, q'.1⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_range_succ_iff.mpr (by dsimp; omega),
           Finset.mem_range_succ_iff.mpr (by dsimp; omega)⟩, ?_⟩
        ext <;> simp
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hr, hm⟩
        have hr' := Finset.mem_range_succ_iff.mp hr
        have hm' := Finset.mem_range_succ_iff.mp hm
        dsimp only
        rw [show p.2 + (p.1 - p.2) = p.1 by omega,
          show ℓ - p.2 - (p.1 - p.2) = ℓ - p.1 by omega]
        ring
    rw [hbij]
    have hinner : ∀ m ∈ Finset.range (ℓ + 1),
        ∑ j ∈ Finset.range (ℓ - m + 1),
          (-1 : ℤ) ^ ((ℓ - m) - j) * ((k - (m + j)).choose ((ℓ - m) - j) : ℤ) *
            ((k - m).choose j : ℤ) = if m = ℓ then 1 else 0 := by
      intro m hm
      have hm' := Finset.mem_range_succ_iff.mp hm
      have hbinom : ∀ j ∈ Finset.range (ℓ - m + 1),
          ((k - (m + j)).choose ((ℓ - m) - j) : ℤ) * ((k - m).choose j : ℤ) =
            ((k - m).choose (ℓ - m) : ℤ) * ((ℓ - m).choose j : ℤ) := by
        intro j hj
        have hj' := Finset.mem_range_succ_iff.mp hj
        have hnat := Nat.choose_mul (n := k - m) (k := ℓ - m) (s := j) (by omega)
        rw [show k - m - j = k - (m + j) by omega, mul_comm ((k - m).choose j)] at hnat
        exact_mod_cast hnat.symm
      calc ∑ j ∈ Finset.range (ℓ - m + 1),
              (-1 : ℤ) ^ ((ℓ - m) - j) * ((k - (m + j)).choose ((ℓ - m) - j) : ℤ) *
                ((k - m).choose j : ℤ)
          = ((k - m).choose (ℓ - m) : ℤ) *
              ∑ j ∈ Finset.range (ℓ - m + 1),
                (-1 : ℤ) ^ ((ℓ - m) - j) * ((ℓ - m).choose j : ℤ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [mul_assoc, hbinom j hj]
            ring
        _ = ((k - m).choose (ℓ - m) : ℤ) * ((1 + (-1 : ℤ)) ^ (ℓ - m)) := by
            rw [add_pow]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [one_pow, one_mul, mul_comm]
        _ = if m = ℓ then 1 else 0 := by
            by_cases hml : m = ℓ
            · subst hml
              rw [Nat.sub_self, Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_one]
              split_ifs <;> [rfl; contradiction]
            · rw [ite_eq_right (fun h ↦ absurd h hml), show (1 : ℤ) + (-1 : ℤ) = 0 by ring,
                zero_pow (show ℓ - m ≠ 0 by omega), mul_zero]
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [hinner m hm]]
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.range (ℓ + 1)) ℓ (fun m ↦ A m)]
    split_ifs with hmem
    · rfl
    · exact absurd (Finset.mem_range_succ_iff.mpr (le_refl ℓ)) hmem
  rw [show ((C : Set (ι → F)).weightDistribution (Fintype.card ι - k + ℓ) : ℤ) = A ℓ from rfl,
    ← hinv, Finset.sum_range_succ', Nat.sub_zero, Nat.sub_zero, hf_zero]
  have hpos_sum : ∑ x ∈ Finset.range ℓ,
      (-1 : ℤ) ^ (ℓ - (x + 1)) * ((k - (x + 1)).choose (ℓ - (x + 1)) : ℤ) * f (x + 1) =
      (n.choose (k - ℓ) : ℤ) *
        ∑ j ∈ Finset.range ℓ, (-1 : ℤ) ^ j * ((n - k + ℓ).choose j : ℤ) * (q ^ (ℓ - j) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ ↦ ℓ - (x + 1)) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := Finset.mem_range.mp hx
      exact Finset.mem_range.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ h
      have hx₁' := Finset.mem_range.mp hx₁
      have hx₂' := Finset.mem_range.mp hx₂
      omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨ℓ - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro x hx
      have hx' := Finset.mem_range.mp hx
      rw [hf_pos (x + 1) (by omega) (by omega), show ℓ - (ℓ - (x + 1)) = x + 1 by omega]
      have hnat : n.choose (k - (x + 1)) * (k - (x + 1)).choose (ℓ - (x + 1)) =
          n.choose (k - ℓ) * (n - (k - ℓ)).choose (ℓ - (x + 1)) := by
        have h1 := Nat.choose_mul (n := n) (k := k - (x + 1)) (s := k - ℓ) (by omega)
        have h2 := Nat.choose_symm (n := k - (x + 1)) (k := ℓ - (x + 1)) (by omega)
        rw [show k - (x + 1) - (ℓ - (x + 1)) = k - ℓ by omega] at h2
        rw [h2] at h1
        rw [show k - (x + 1) - (k - ℓ) = ℓ - (x + 1) by omega] at h1
        exact h1
      rw [show n - (k - ℓ) = n - k + ℓ by omega] at hnat
      have hint : (n.choose (k - (x + 1)) : ℤ) * ((k - (x + 1)).choose (ℓ - (x + 1)) : ℤ) =
          (n.choose (k - ℓ) : ℤ) * ((n - k + ℓ).choose (ℓ - (x + 1)) : ℤ) := by
        exact_mod_cast hnat
      calc (-1 : ℤ) ^ (ℓ - (x + 1)) * ((k - (x + 1)).choose (ℓ - (x + 1)) : ℤ) *
              ((n.choose (k - (x + 1)) : ℤ) * (q ^ (x + 1) - 1))
          = (-1 : ℤ) ^ (ℓ - (x + 1)) *
              ((n.choose (k - (x + 1)) : ℤ) * ((k - (x + 1)).choose (ℓ - (x + 1)) : ℤ)) *
              (q ^ (x + 1) - 1) := by ring
        _ = (n.choose (k - ℓ) : ℤ) *
              ((-1 : ℤ) ^ (ℓ - (x + 1)) * ((n - k + ℓ).choose (ℓ - (x + 1)) : ℤ) *
                (q ^ (x + 1) - 1)) := by rw [hint]; ring
  rw [hpos_sum]
  dsimp [A, n, q]

/-- **Lemma 2.2 (`\label{NMDSweight}`, equation `\eqref{DNMDS}`)**: For an `[n, k, n - k]` NMDS
code `C` and `1 ≤ ℓ ≤ n - k`, the dual weight multiplicity `A_{k + ℓ}⊥` is determined explicitly
by `q`, `n`, `k`, `ℓ`, and `A_k⊥`. -/
theorem weightDistribution_euclideanDual_eq_of_isNMDS {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {C : TauCeti.LinearCode F ι} {k ℓ : ℕ}
    (hk : Module.finrank F C = k)
    (hd : (C : Set (ι → F)).hammingMinDist = Fintype.card ι - k)
    (hd_dual : (C.euclideanDual : Set (ι → F)).hammingMinDist = k)
    (hℓ1 : 1 ≤ ℓ) (hℓnk : ℓ ≤ Fintype.card ι - k) :
    ((C.euclideanDual : Set (ι → F)).weightDistribution (k + ℓ) : ℤ) =
      ((Fintype.card ι).choose (k + ℓ) : ℤ) *
        ∑ j ∈ Finset.range ℓ,
          (-1 : ℤ) ^ j * ((k + ℓ).choose j : ℤ) * ((Fintype.card F : ℤ) ^ (ℓ - j) - 1) +
      (-1 : ℤ) ^ ℓ * ((Fintype.card ι - k).choose ℓ : ℤ) *
        ((C.euclideanDual : Set (ι → F)).weightDistribution k : ℤ) := by
  have hk_le : k ≤ Fintype.card ι := by
    have hle := Submodule.finrank_le C
    rw [hk, Module.finrank_fintype_fun_eq_card] at hle
    exact hle
  have hdual_rank : Module.finrank F C.euclideanDual = Fintype.card ι - k := by
    have := Submodule.finrank_add_finrank_euclideanDual C
    omega
  have hd_dual' : (C.euclideanDual : Set (ι → F)).hammingMinDist =
      Fintype.card ι - (Fintype.card ι - k) := by
    rw [hd_dual, Nat.sub_sub_self hk_le]
  have hd_dual2 : (C.euclideanDual.euclideanDual : Set (ι → F)).hammingMinDist =
      Fintype.card ι - k := by
    rw [Submodule.euclideanDual_euclideanDual, hd]
  have h := weightDistribution_eq_of_isNMDS (C := C.euclideanDual) (k := Fintype.card ι - k)
    hdual_rank hd_dual' hd_dual2 hℓ1 hℓnk
  have hchoose : (Fintype.card ι).choose (Fintype.card ι - k - ℓ) =
      (Fintype.card ι).choose (k + ℓ) := by
    rw [← Nat.choose_symm (by omega : Fintype.card ι - k - ℓ ≤ Fintype.card ι)]
    congr 1
    omega
  rwa [Nat.sub_sub_self hk_le, hchoose] at h

end NMDSWeight

/-! ### Section 2.5: Determinant of the `(n - 1)`-Skipped Vandermonde -/

section VandermondeSkipLast

/-- The `n × n` Vandermonde-type matrix whose `(i, j)`-entry is `x j ^ i` for `i < n - 1` and
`x j ^ n` for `i = n - 1` (skipping the `(n - 1)`-st power row). -/
def vandermondeSkipLast {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i : ℕ) < n - 1 then x j ^ (i : ℕ) else x j ^ n

/-- Entry formula for `vandermondeSkipLast`. -/
@[simp, grind =]
theorem vandermondeSkipLast_apply {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R)
    (i j : Fin n) :
    vandermondeSkipLast x i j = if (i : ℕ) < n - 1 then x j ^ (i : ℕ) else x j ^ n :=
  (rfl)

/-- **Lemma 2.6**: For `1 ≤ n` and `x : Fin n → R` over any commutative
ring `R`, `(vandermondeSkipLast x).det = (∑ t : Fin n, x t) * (Matrix.vandermonde x).det`. -/
theorem det_vandermondeSkipLast {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (x : Fin n → R) :
    (vandermondeSkipLast x).det = (∑ t : Fin n, x t) * (Matrix.vandermonde x).det := by
  let v : Fin (n + 1) → R[X] := Fin.snoc (fun j ↦ Polynomial.C (x j)) Polynomial.X
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R[X] := (Matrix.vandermonde v)ᵀ
  have hdet_prod : M.det =
      Polynomial.C (Matrix.vandermonde x).det *
        ∏ a : Fin n, (Polynomial.X - Polynomial.C (x a)) := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde, Fin.prod_univ_castSucc]
    have hlast : ∏ j ∈ Finset.Ioi (Fin.last n), (v j - v (Fin.last n)) = 1 := by
      have hemp : Finset.Ioi (Fin.last n) = ∅ := by ext j; simp [Fin.le_last]
      rw [hemp, Finset.prod_empty]
    rw [hlast, mul_one]
    have hsplit : ∀ a : Fin n,
        (∏ j ∈ Finset.Ioi a.castSucc, (v j - v a.castSucc)) =
          (∏ b ∈ Finset.Ioi a, (Polynomial.C (x b) - Polynomial.C (x a))) *
            (Polynomial.X - Polynomial.C (x a)) := by
      intro a
      have hset : Finset.Ioi a.castSucc =
          insert (Fin.last n) ((Finset.Ioi a).image Fin.castSucc) := by
        ext j
        refine Fin.lastCases ?_ (fun b ↦ ?_) j
        · simp [Fin.castSucc_lt_last]
        · simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, Fin.le_last]
      have hinj : Set.InjOn (Fin.castSucc : Fin n → Fin (n + 1)) (Finset.Ioi a) :=
        fun _ _ _ _ h ↦ Fin.castSucc_injective n h
      rw [hset, Finset.prod_insert (by simp), Finset.prod_image hinj]
      simp [v, mul_comm]
    simp_rw [hsplit, Finset.prod_mul_distrib, ← map_sub, ← map_prod, Matrix.det_vandermonde]
  have hcoeff1 : M.det.coeff (n - 1) = (Matrix.vandermonde x).det * (-∑ t : Fin n, x t) := by
    have hcp := Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin n)) x
      (by simp; omega)
    simp only [Finset.card_univ, Fintype.card_fin] at hcp
    rw [hdet_prod, Polynomial.coeff_C_mul, hcp]
  have hcoeff2 : M.det.coeff (n - 1) = -(vandermondeSkipLast x).det := by
    rw [Matrix.det_succ_column M (Fin.last n), Polynomial.finsetSum_coeff]
    have hterm : ∀ i : Fin (n + 1),
        ((-1 : R[X]) ^ ((i : ℕ) + (Fin.last n : ℕ)) * M i (Fin.last n) *
          (M.submatrix i.succAbove (Fin.last n).succAbove).det).coeff (n - 1) =
        if n - 1 = (i : ℕ) then -(vandermondeSkipLast x).det else 0 := by
      intro i
      have hM_last : M i (Fin.last n) = Polynomial.X ^ (i : ℕ) := by
        simp [M, v, Matrix.vandermonde_apply]
      let A_i : Matrix (Fin n) (Fin n) R :=
        Matrix.of fun r j ↦ x j ^ (i.succAbove r : ℕ)
      have hsub : M.submatrix i.succAbove (Fin.last n).succAbove = A_i.map Polynomial.C := by
        ext r j
        simp [M, A_i, v, Matrix.vandermonde_apply]
      have hdet_sub : (M.submatrix i.succAbove (Fin.last n).succAbove).det =
          Polynomial.C A_i.det := by
        rw [hsub]
        exact (RingHom.map_det Polynomial.C A_i).symm
      have hsign_poly : (-1 : R[X]) ^ ((i : ℕ) + (Fin.last n : ℕ)) =
          Polynomial.C ((-1 : R) ^ ((i : ℕ) + n)) := by
        simp [Fin.val_last]
      rw [hM_last, hdet_sub, hsign_poly, mul_comm (Polynomial.C ((-1 : R) ^ ((i : ℕ) + n))),
        mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ (i : ℕ)), Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      split_ifs with hi
      · have hodd : Odd ((i : ℕ) + n) := ⟨n - 1, by omega⟩
        rw [hodd.neg_one_pow, neg_one_mul, neg_inj]
        congr 1
        ext r j
        simp only [A_i, vandermondeSkipLast, Matrix.of_apply]
        have hr_lt : (r : ℕ) < n := r.isLt
        have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hi.symm
        rw [hi_eq]
        split_ifs with hlt
        · have hsucc : (⟨n - 1, by omega⟩ : Fin (n + 1)).succAbove r = r.castSucc :=
            Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hlt)
          rw [hsucc, Fin.val_castSucc]
        · have hge : n - 1 ≤ (r : ℕ) := by omega
          have hsucc : (⟨n - 1, by omega⟩ : Fin (n + 1)).succAbove r = r.succ :=
            Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hge)
          rw [hsucc, Fin.val_succ]
          congr 1
          omega
      · rfl
    simp_rw [hterm]
    let i₀ : Fin (n + 1) := ⟨n - 1, by omega⟩
    have hcond : ∀ i : Fin (n + 1), (n - 1 = (i : ℕ)) ↔ i = i₀ :=
      fun i ↦ ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (congrArg Fin.val h).symm⟩
    simp_rw [hcond]
    rw [Finset.sum_ite_eq' Finset.univ i₀ (fun _ ↦ -(vandermondeSkipLast x).det)]
    simp
  rw [hcoeff1] at hcoeff2
  have hneg := congrArg Neg.neg hcoeff2
  simpa [mul_comm] using hneg.symm

end VandermondeSkipLast

end Papers.arxiv_2506_19346
