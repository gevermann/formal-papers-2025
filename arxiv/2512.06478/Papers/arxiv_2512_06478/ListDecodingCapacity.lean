module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhu Sudan, "Algebra in Algorithmic Coding
   Theory", arXiv:2512.06478 (v1), https://arxiv.org/abs/2512.06478. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06478.CodingBounds
public import Papers.arxiv_2512_06478.GuruswamiSudan
public import Papers.arxiv_2512_06478.ReedSolomonListDecoding

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Combinatorial and Constant-Alphabet List-Decoding Capacity, Remainder Codes, and Tensor Codes

This module formalizes the bridge theorems connecting the algebraic Reed–Solomon list-decoding
theorems to the channel list-decoding predicate `IsListDecoder`, the combinatorial list-decoding
capacity theorem (achievability via the probabilistic counting method and the converse rate
bound), the constant-alphabet list-decoding capacity theorem, the ideal-theoretic polynomial
remainder code framework of Bhandari–Harsha–Kumar–Sudan, and the tensor product code construction
of Elias and Hemenway–Ron-Zewi–Wootters.

## Main declarations

* `Papers.«arxiv-2512.06478».exists_isListDecoder_iff_card_ball_le`: necessary and sufficient
  Hamming-ball cardinality criterion for the existence of a `(p, L)`-list decoder.
* `Papers.«arxiv-2512.06478».rsAgreementCount_add_hammingDist`,
  `Papers.«arxiv-2512.06478».one_sub_normHammingDist_rsEncode_mul_card`: exact additive and
  normalized identities relating `rsAgreementCount` and Hamming distance from `rsEncode`.
* `Papers.«arxiv-2512.06478».exists_basic_rs_isListDecoder`,
  `Papers.«arxiv-2512.06478».exists_weighted_rs_isListDecoder`,
  `Papers.«arxiv-2512.06478».exists_guruswami_sudan_rs_isListDecoder`: existence of channel
  `IsListDecoder` schemes for Reed–Solomon codes at the basic `(1 - p) n > k \sqrt{n}`,
  weighted `(1 - p) n > \sqrt{2 k n}`, and Guruswami–Sudan `(1 - p) n > \sqrt{k n}` thresholds.
* `Papers.«arxiv-2512.06478».combinatorial_list_decoding_capacity_achievability`,
  `Papers.«arxiv-2512.06478».combinatorial_list_decoding_capacity_hasCodingScheme`,
  `Papers.«arxiv-2512.06478».combinatorial_list_decoding_capacity_converse`,
  `Papers.«arxiv-2512.06478».combinatorial_list_decoding_capacity`: the combinatorial
  list-decoding capacity theorem establishing that `1 - p` is the exact threshold rate for
  list decoding from a `p`-fraction of adversarial errors with polynomially bounded list size.
* `Papers.«arxiv-2512.06478».constant_alphabet_list_decoding_capacity`: existence of
  capacity-approaching list-decodable coding schemes over constant-sized alphabets of cardinality
  `q \le 2^{4 \lceil 1 / \epsilon^2 \rceil + 4}`.
* `Papers.«arxiv-2512.06478».polyRemainderEncode`,
  `Papers.«arxiv-2512.06478».polyRemainderEncode_X_sub_C`,
  `Papers.«arxiv-2512.06478».eval_polyRemainderEncode_of_dvd`,
  `Papers.«arxiv-2512.06478».eval_polyRemainderEncode_foldedBundle`: ideal-theoretic polynomial
  remainder encoding `P(X) \bmod E_i(X)` generalizing Reed–Solomon and Folded Reed–Solomon codes.
* `Papers.«arxiv-2512.06478».tensorCode`,
  `Papers.«arxiv-2512.06478».mul_le_hammingNorm_of_mem_tensorCode`,
  `Papers.«arxiv-2512.06478».mul_le_hammingDist_of_mem_tensorCode`,
  `Papers.«arxiv-2512.06478».hammingNorm_tensorOuterProd`: tensor product of linear codes
  `C_1 \otimes C_2`, the product minimum-weight and minimum-distance theorems, and sharpness on
  rank-one outer products.

## Source correspondence

* `arxiv-v2.tex`:
  Sections 4–5 (lines 477–602, Reed–Solomon list-decoding bridges to `IsListDecoder`),
  Section 6 (lines 603–620, Theorem 6.1 `\label{thm:comb-list-dec-cap}`),
  Section 7 (lines 708–748, Theorem 7.1 `\label{thm:const-alph-cap}`, ideal-theoretic polynomial
  remainder codes, and tensor product codes).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_06478

open Polynomial

/-! ### Section 1: List-Decoder Existence Criterion and Reed–Solomon List-Decoding Bridges -/

section RSListDecoderBridges

/-- A finite set `B : Finset M` over a nonempty type `M` is contained in the range of a list
`f : Fin L → M` if and only if `B.card ≤ L`. -/
private theorem exists_fin_cover_iff_card_le {M : Type*} [Nonempty M]
    {L : ℕ} (B : Finset M) :
    (∃ f : Fin L → M, ∀ m ∈ B, m ∈ Set.range f) ↔ B.card ≤ L := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    have hsub : B ⊆ Finset.univ.image f := fun m hm ↦ by
      obtain ⟨j, rfl⟩ := hf m hm; exact Finset.mem_image_of_mem f (Finset.mem_univ j)
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  · intro hB
    let e := B.equivFin.symm
    let m₀ : M := Classical.arbitrary M
    refine ⟨fun j ↦ if h : j.1 < B.card then (e ⟨j.1, h⟩).1 else m₀, fun m hm ↦ ?_⟩
    let idx := B.equivFin ⟨m, hm⟩
    refine ⟨⟨idx.1, idx.2.trans_le hB⟩, ?_⟩
    dsimp only; split_ifs with h
    · exact congrArg Subtype.val (B.equivFin.symm_apply_apply ⟨m, hm⟩)
    · exact False.elim (h idx.2)

/-- **Combinatorial Hamming-ball criterion for `(p, L)`-list decodability**: for a nonempty finite
message space `M`, an encoding map `E : M → (ι → A)` admits a `(p, L)`-list decoder
`D : (ι → A) → (Fin L → M)` if and only if for every received word `y : ι → A`, at most `L`
messages `m : M` have `normHammingDist (E m) y ≤ p`. -/
theorem exists_isListDecoder_iff_card_ball_le
    {ι A M : Type*} [Fintype ι] [DecidableEq A] [Fintype M] [Nonempty M]
    {p : ℝ} {L : ℕ} (E : M → (ι → A)) :
    (∃ D : (ι → A) → (Fin L → M), IsListDecoder p E D) ↔
      ∀ y : ι → A, (Finset.univ.filter fun m : M ↦ normHammingDist (E m) y ≤ p).card ≤ L := by
  constructor
  · rintro ⟨D, hD⟩ y
    have hball := (isListDecoder_iff_forall_normHammingDist_le E D).mp hD
    exact (exists_fin_cover_iff_card_le _).mp
      ⟨D y, fun m hm ↦ hball m y (Finset.mem_filter.mp hm).2⟩
  · intro hcard
    have hex : ∀ y : ι → A, ∃ f : Fin L → M,
        ∀ m ∈ Finset.univ.filter (fun m : M ↦ normHammingDist (E m) y ≤ p), m ∈ Set.range f :=
      fun y ↦ (exists_fin_cover_iff_card_le _).mpr (hcard y)
    refine ⟨fun y ↦ Classical.choose (hex y),
      (isListDecoder_iff_forall_normHammingDist_le E _).mpr fun m y hmy ↦ ?_⟩
    exact Classical.choose_spec (hex y) m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmy⟩)

/-- For any evaluation set `S : Finset F`, received word `r : S → F`, and message `m : Fin k → F`,
the agreement count of `rsMsgPoly m` with `r` plus the Hamming distance between `rsEncode S k m`
and `r` equals `S.card`. -/
theorem rsAgreementCount_add_hammingDist {F : Type*} [Semiring F] [DecidableEq F]
    (S : Finset F) (r : S → F) {k : ℕ} (m : Fin k → F) :
    rsAgreementCount S r (rsMsgPoly m) + hammingDist (rsEncode S k m) r = S.card := by
  have heq : hammingDist (rsEncode S k m) r =
      (S.attach.filter fun a ↦ ¬((rsMsgPoly m).eval a.1 = r a)).card := by
    simp only [hammingDist, rsEncode_apply, Finset.univ_eq_attach]
  rw [rsAgreementCount_def, rsAgreementSet_def, heq,
    Finset.card_filter_add_card_filter_not, Finset.card_attach]

/-- When `0 < S.card`, the agreement count of `rsMsgPoly m` with `r : S → F` equals
`(1 - normHammingDist (rsEncode S k m) r) * S.card`. -/
theorem one_sub_normHammingDist_rsEncode_mul_card {F : Type*} [Semiring F] [DecidableEq F]
    (S : Finset F) (r : S → F) {k : ℕ} (m : Fin k → F) (hS : 0 < S.card) :
    (1 - normHammingDist (rsEncode S k m) r) * (S.card : ℝ) =
      (rsAgreementCount S r (rsMsgPoly m) : ℝ) := by
  have hS_ne : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have hadd : (rsAgreementCount S r (rsMsgPoly m) : ℝ) +
      (hammingDist (rsEncode S k m) r : ℝ) = (S.card : ℝ) := by
    exact_mod_cast rsAgreementCount_add_hammingDist S r m
  rw [normHammingDist_def, Fintype.card_coe, sub_mul, one_mul, div_mul_cancel₀ _ hS_ne]; linarith

/-- Coefficient extraction map sending a polynomial `P ∈ F[X]` to its first `k` coefficients
`(P.coeff 0, …, P.coeff (k - 1)) : Fin k → F`. -/
def rsPolyToMsg {F : Type*} [Semiring F] (k : ℕ) (P : Polynomial F) : Fin k → F :=
  fun i ↦ P.coeff (i : ℕ)

/-- Defining formula for `rsPolyToMsg`. -/
theorem rsPolyToMsg_def {F : Type*} [Semiring F] (k : ℕ) (P : Polynomial F) :
    rsPolyToMsg k P = fun i : Fin k ↦ P.coeff (i : ℕ) := (rfl)

/-- Applying `rsPolyToMsg k` to `rsMsgPoly m` recovers the message `m`. -/
@[simp, grind =]
theorem rsPolyToMsg_rsMsgPoly {F : Type*} [Semiring F] {k : ℕ} (m : Fin k → F) :
    rsPolyToMsg k (rsMsgPoly m) = m := funext fun i ↦ coeff_rsMsgPoly_fin m i

/-- **Basic Reed–Solomon list-decoder bridge**: if `0 < S.card`, `1 ≤ k`, and
`(k : ℝ) * \sqrt{|S|} < (1 - p) * |S|`, there exists a list decoder
`D : (S → F) → (Fin (Nat.sqrt S.card) → (Fin k → F))` satisfying
`IsListDecoder p (rsEncode S k) D`. -/
theorem exists_basic_rs_isListDecoder {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (hS : 0 < S.card) {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : (k : ℝ) * Real.sqrt (S.card : ℝ) < (1 - p) * (S.card : ℝ)) :
    ∃ D : (S → F) → (Fin (Nat.sqrt S.card) → (Fin k → F)),
      IsListDecoder p (rsEncode S k) D := by
  have hex : ∀ r : S → F, ∃ f : Fin (Nat.sqrt S.card) → (Fin k → F),
      ∀ m : Fin k → F, normHammingDist (rsEncode S k m) r ≤ p → m ∈ Set.range f := fun r ↦ by
    obtain ⟨Q, -, -, -, hQ_card, hQ_dec⟩ := basic_rs_list_decoding S r hk
    let B : Finset (Fin k → F) := (rsDecodedList Q k).image (rsPolyToMsg k)
    obtain ⟨f, hf⟩ := (exists_fin_cover_iff_card_le B).mpr (Finset.card_image_le.trans hQ_card)
    refine ⟨f, fun m hdist ↦ hf m ?_⟩
    have hag_eq := one_sub_normHammingDist_rsEncode_mul_card S r m hS
    have hag_ge : (1 - p) * (S.card : ℝ) ≤ (rsAgreementCount S r (rsMsgPoly m) : ℝ) := by
      rw [← hag_eq]; exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg S.card)
    have hmem := (hQ_dec (rsMsgPoly m) (rsMsgPoly_mem_degreeLT m) (hp.trans_le hag_ge)).2
    exact Finset.mem_image.mpr ⟨rsMsgPoly m, hmem, rsPolyToMsg_rsMsgPoly m⟩
  exact ⟨fun r ↦ Classical.choose (hex r),
    (isListDecoder_iff_forall_normHammingDist_le (rsEncode S k) _).mpr
      fun m r hmr ↦ Classical.choose_spec (hex r) m hmr⟩

/-- **Weighted-degree Reed–Solomon list-decoder bridge**: if `0 < S.card`, `1 ≤ k`, and
`\sqrt{2 k |S|} < (1 - p) * |S|`, there exists a list size `L ≤ Nat.sqrt (2 * k * S.card)` with
`0 < L` and a list decoder `D : (S → F) → (Fin L → (Fin k → F))` satisfying
`IsListDecoder p (rsEncode S k) D`. -/
theorem exists_weighted_rs_isListDecoder {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (hS : 0 < S.card) {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : Real.sqrt (2 * (k : ℝ) * (S.card : ℝ)) < (1 - p) * (S.card : ℝ)) :
    ∃ L : ℕ, 0 < L ∧ L ≤ Nat.sqrt (2 * k * S.card) ∧
      ∃ D : (S → F) → (Fin L → (Fin k → F)), IsListDecoder p (rsEncode S k) D := by
  let L := Nat.sqrt (2 * k * S.card)
  have hL_pos : 0 < L := Nat.sqrt_pos.mpr (Nat.mul_pos (by omega) hS)
  refine ⟨L, hL_pos, le_rfl, ?_⟩
  have hex : ∀ r : S → F, ∃ f : Fin L → (Fin k → F),
      ∀ m : Fin k → F, normHammingDist (rsEncode S k m) r ≤ p → m ∈ Set.range f := fun r ↦ by
    obtain ⟨Q, -, -, -, hQ_card, hQ_dec⟩ := weighted_rs_list_decoding S r hk
    let B : Finset (Fin k → F) := (rsDecodedList Q k).image (rsPolyToMsg k)
    obtain ⟨f, hf⟩ := (exists_fin_cover_iff_card_le B).mpr (Finset.card_image_le.trans hQ_card)
    refine ⟨f, fun m hdist ↦ hf m ?_⟩
    have hag_eq := one_sub_normHammingDist_rsEncode_mul_card S r m hS
    have hag_ge : (1 - p) * (S.card : ℝ) ≤ (rsAgreementCount S r (rsMsgPoly m) : ℝ) := by
      rw [← hag_eq]; exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg S.card)
    have hmem := (hQ_dec (rsMsgPoly m) (rsMsgPoly_mem_degreeLT m) (hp.trans_le hag_ge)).2
    exact Finset.mem_image.mpr ⟨rsMsgPoly m, hmem, rsPolyToMsg_rsMsgPoly m⟩
  exact ⟨fun r ↦ Classical.choose (hex r),
    (isListDecoder_iff_forall_normHammingDist_le (rsEncode S k) _).mpr
      fun m r hmr ↦ Classical.choose_spec (hex r) m hmr⟩

/-- **Guruswami–Sudan Reed–Solomon list-decoder bridge**: if `0 < S.card`, `1 ≤ k`, and
`\sqrt{k |S|} < (1 - p) * |S|`, there exists a positive polynomially bounded list size
`0 < L ≤ Nat.sqrt ((k * S.card + 1) * (k * S.card + 2) * k * S.card)` and a list decoder
`D : (S → F) → (Fin L → (Fin k → F))` satisfying `IsListDecoder p (rsEncode S k) D`. -/
theorem exists_guruswami_sudan_rs_isListDecoder {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (hS : 0 < S.card) {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : Real.sqrt ((k : ℝ) * (S.card : ℝ)) < (1 - p) * (S.card : ℝ)) :
    ∃ L : ℕ, 0 < L ∧ L ≤ Nat.sqrt ((k * S.card + 1) * (k * S.card + 2) * k * S.card) ∧
      ∃ D : (S → F) → (Fin L → (Fin k → F)), IsListDecoder p (rsEncode S k) D := by
  let t : ℕ := ⌊Real.sqrt ((k : ℝ) * (S.card : ℝ))⌋₊ + 1
  have ht : Real.sqrt ((k : ℝ) * (S.card : ℝ)) < (t : ℝ) := by
    dsimp only [t]; exact_mod_cast Nat.lt_floor_add_one (Real.sqrt ((k : ℝ) * (S.card : ℝ)))
  let L : ℕ := Nat.sqrt ((k * S.card + 1) * (k * S.card + 2) * k * S.card)
  have hL_pos : 0 < L :=
    Nat.sqrt_pos.mpr
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hk) hS)
  refine ⟨L, hL_pos, le_rfl, ?_⟩
  have hex : ∀ r : S → F, ∃ f : Fin L → (Fin k → F),
      ∀ m : Fin k → F, normHammingDist (rsEncode S k m) r ≤ p → m ∈ Set.range f := fun r ↦ by
    obtain ⟨m_mult, Q, -, hm_le, -, -, -, hQ_card, hQ_dec⟩ :=
      guruswami_sudan_rs_list_decoding S r hk ht
    have hL_ge : Nat.sqrt (m_mult * (m_mult + 1) * k * S.card) ≤ L := by
      refine Nat.sqrt_le_sqrt ?_
      have h1 : m_mult * (m_mult + 1) ≤ (k * S.card + 1) * (k * S.card + 2) :=
        Nat.mul_le_mul hm_le (Nat.add_le_add_right hm_le 1)
      exact Nat.mul_le_mul_right S.card (Nat.mul_le_mul_right k h1)
    let B : Finset (Fin k → F) := (rsDecodedList Q k).image (rsPolyToMsg k)
    obtain ⟨f, hf⟩ :=
      (exists_fin_cover_iff_card_le B).mpr (Finset.card_image_le.trans (hQ_card.trans hL_ge))
    refine ⟨f, fun m hdist ↦ hf m ?_⟩
    have hag_eq := one_sub_normHammingDist_rsEncode_mul_card S r m hS
    have hag_gt : Real.sqrt ((k : ℝ) * (S.card : ℝ)) <
        (rsAgreementCount S r (rsMsgPoly m) : ℝ) := by
      refine hp.trans_le ?_; rw [← hag_eq]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg S.card)
    have ht_le : t ≤ rsAgreementCount S r (rsMsgPoly m) :=
      Nat.succ_le_of_lt ((Nat.floor_lt (Real.sqrt_nonneg _)).mpr hag_gt)
    have hmem := (hQ_dec (rsMsgPoly m) (rsMsgPoly_mem_degreeLT m) ht_le).2
    exact Finset.mem_image.mpr ⟨rsMsgPoly m, hmem, rsPolyToMsg_rsMsgPoly m⟩
  exact ⟨fun r ↦ Classical.choose (hex r),
    (isListDecoder_iff_forall_normHammingDist_le (rsEncode S k) _).mpr
      fun m r hmr ↦ Classical.choose_spec (hex r) m hmr⟩

end RSListDecoderBridges

/-! ### Section 2: Combinatorial List-Decoding Capacity (Probabilistic Counting and Converse) -/

section CombinatorialListDecodingCapacity

/-- The discrete Hamming ball `{x : Fin n → Fin q | hammingDist x y ≤ r}` of radius `r` around
`y : Fin n → Fin q`. -/
def discreteHammingBall {n q : ℕ} (y : Fin n → Fin q) (r : ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun x ↦ hammingDist x y ≤ r

/-- Membership in `discreteHammingBall y r` is `hammingDist x y ≤ r`. -/
@[simp, grind =]
theorem mem_discreteHammingBall {n q : ℕ} {y x : Fin n → Fin q} {r : ℕ} :
    x ∈ discreteHammingBall y r ↔ hammingDist x y ≤ r := by simp [discreteHammingBall]

/-- Words agreeing with `y : Fin n → Fin q` outside a coordinate subset `S : Finset (Fin n)`. -/
private def wordsAgreeingOutside {n q : ℕ} (y : Fin n → Fin q) (S : Finset (Fin n)) :
    Finset (Fin n → Fin q) :=
  Fintype.piFinset fun i : Fin n ↦ if i ∈ S then Finset.univ else {y i}

private theorem card_wordsAgreeingOutside {n q : ℕ} (y : Fin n → Fin q) (S : Finset (Fin n)) :
    (wordsAgreeingOutside y S).card = q ^ S.card := by
  rw [wordsAgreeingOutside, Fintype.card_piFinset]
  have hcongr : (∏ i : Fin n, (if i ∈ S then (Finset.univ : Finset (Fin q)) else {y i}).card) =
      ∏ i : Fin n, (if i ∈ S then q else 1) :=
    Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hcongr, Fintype.prod_extend_by_one, Finset.prod_const]

/-- **Upper bound on the cardinality of a discrete Hamming ball**: for `1 ≤ q`, every Hamming ball
of radius `r` in `Fin n → Fin q` has cardinality at most `2 ^ n * q ^ r`. -/
theorem card_discreteHammingBall_le {n q : ℕ} (hq : 1 ≤ q) (y : Fin n → Fin q) (r : ℕ) :
    (discreteHammingBall y r).card ≤ 2 ^ n * q ^ r := by
  let P : Finset (Finset (Fin n)) := Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ r
  have hsub : discreteHammingBall y r ⊆ P.biUnion (wordsAgreeingOutside y) := fun x hx ↦ by
    rw [mem_discreteHammingBall] at hx
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ≠ y i
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hx⟩, ?_⟩
    rw [wordsAgreeingOutside, Fintype.mem_piFinset]; intro i; split_ifs with hiS
    · exact Finset.mem_univ (x i)
    · have hnot : ¬(x i ≠ y i) := fun hne ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      exact Finset.mem_singleton.mpr (not_ne_iff.mp hnot)
  calc (discreteHammingBall y r).card
      ≤ (P.biUnion (wordsAgreeingOutside y)).card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ P, (wordsAgreeingOutside y S).card := Finset.card_biUnion_le
    _ = ∑ S ∈ P, q ^ S.card := Finset.sum_congr rfl fun S _ ↦ card_wordsAgreeingOutside y S
    _ ≤ ∑ _S ∈ P, q ^ r :=
        Finset.sum_le_sum fun S hS ↦ Nat.pow_le_pow_right hq (Finset.mem_filter.mp hS).2
    _ = P.card * q ^ r := by simp
    _ ≤ 2 ^ n * q ^ r := by
        refine Nat.mul_le_mul_right (q ^ r) ?_
        calc P.card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
              Finset.card_le_card (Finset.subset_univ P)
          _ = 2 ^ n := by simp

/-- For a subset `S : Finset M` and target subset `B : Finset W`, the set of functions `E : M → W`
mapping every `m ∈ S` into `B`. -/
private def encodersMappingInto {M W : Type*} [Fintype M] [DecidableEq M] [Fintype W]
    (B : Finset W) (S : Finset M) : Finset (M → W) :=
  Fintype.piFinset fun m : M ↦ if m ∈ S then B else Finset.univ

private theorem card_encodersMappingInto {M W : Type*} [Fintype M] [DecidableEq M] [Fintype W]
    (B : Finset W) (S : Finset M) :
    (encodersMappingInto B S).card =
      B.card ^ S.card * (Fintype.card W) ^ (Fintype.card M - S.card) := by
  rw [encodersMappingInto, Fintype.card_piFinset]
  have hcongr : (∏ m : M, (if m ∈ S then B else (Finset.univ : Finset W)).card) =
      ∏ m : M, (if m ∈ S then B.card else Fintype.card W) :=
    Finset.prod_congr rfl fun m _ ↦ by split_ifs <;> simp
  rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hfilter1 : (Finset.univ.filter fun m : M ↦ m ∈ S) = S := by ext m; simp
  have hfilter2 : (Finset.univ.filter fun m : M ↦ m ∉ S) = Finset.univ \ S := by ext m; simp
  rw [hfilter1, hfilter2, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]

private theorem choose_le_pow (m j : ℕ) : m.choose j ≤ m ^ j := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow m j)

/-- **Probabilistic counting lemma for `(p, L)`-list-decodable encoders**: if `2 ≤ q`, `1 ≤ n`,
`L + 1 ≤ q ^ k`, `r = ⌊p * (n : ℝ)⌋₊`, and `2 * n + (k + r) * (L + 1) ≤ n * (L + 1)` with
`2 ^ (L + 2) ≤ q`, then there exists an encoder `E : (Fin k → Fin q) → (Fin n → Fin q)` and a
decoder `D : (Fin n → Fin q) → (Fin L → (Fin k → Fin q))` satisfying `IsListDecoder p E D`. -/
theorem exists_isListDecoder_of_counting_bound {q n k L : ℕ} {p : ℝ}
    (hq2 : 2 ≤ q) (hn1 : 1 ≤ n) (hLq : L + 1 ≤ q ^ k)
    (h_exp : 2 * n + (k + ⌊p * (n : ℝ)⌋₊) * (L + 1) ≤ n * (L + 1))
    (hq_pow : 2 ^ (L + 2) ≤ q) :
    ∃ (E : (Fin k → Fin q) → (Fin n → Fin q))
      (D : (Fin n → Fin q) → (Fin L → (Fin k → Fin q))),
      IsListDecoder p E D := by
  classical
  let M := Fin k → Fin q
  let W := Fin n → Fin q
  have hq1 : 1 ≤ q := by omega
  have hM_nonempty : Nonempty M := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hM_card : Fintype.card M = q ^ k := by simp [M]
  have hW_card : Fintype.card W = q ^ n := by simp [W]
  let r : ℕ := ⌊p * (n : ℝ)⌋₊
  let P_S : Finset (Finset M) := (Finset.univ : Finset M).powersetCard (L + 1)
  let Bad : Finset (M → W) :=
    (Finset.univ : Finset W).biUnion fun y ↦
      P_S.biUnion fun S ↦ encodersMappingInto (discreteHammingBall y r) S
  have hBad_card : Bad.card ≤
      q ^ (n + (k + r) * (L + 1)) * 2 ^ (n * (L + 1)) * q ^ (n * (q ^ k - (L + 1))) := by
    have hinner : ∀ y : W,
        (P_S.biUnion fun S ↦ encodersMappingInto (discreteHammingBall y r) S).card ≤
          q ^ (k * (L + 1)) * ((2 ^ n * q ^ r) ^ (L + 1) * (q ^ n) ^ (q ^ k - (L + 1))) := fun y ↦
      calc (P_S.biUnion fun S ↦ encodersMappingInto (discreteHammingBall y r) S).card
          ≤ ∑ S ∈ P_S, (encodersMappingInto (discreteHammingBall y r) S).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ P_S, ((2 ^ n * q ^ r) ^ (L + 1) * (q ^ n) ^ (q ^ k - (L + 1))) := by
            refine Finset.sum_le_sum fun S hS ↦ ?_
            rw [card_encodersMappingInto, (Finset.mem_powersetCard.mp hS).2, hW_card, hM_card]
            exact Nat.mul_le_mul_right _
              (Nat.pow_le_pow_left (card_discreteHammingBall_le hq1 y r) (L + 1))
        _ = P_S.card * ((2 ^ n * q ^ r) ^ (L + 1) * (q ^ n) ^ (q ^ k - (L + 1))) := by simp
        _ ≤ q ^ (k * (L + 1)) * ((2 ^ n * q ^ r) ^ (L + 1) * (q ^ n) ^ (q ^ k - (L + 1))) := by
            refine Nat.mul_le_mul_right _ ?_
            rw [Finset.card_powersetCard, Finset.card_univ, hM_card, pow_mul]
            exact choose_le_pow (q ^ k) (L + 1)
    calc Bad.card
        ≤ ∑ y : W, (P_S.biUnion fun S ↦ encodersMappingInto (discreteHammingBall y r) S).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y : W,
            (q ^ (k * (L + 1)) * ((2 ^ n * q ^ r) ^ (L + 1) * (q ^ n) ^ (q ^ k - (L + 1)))) :=
          Finset.sum_le_sum fun y _ ↦ hinner y
      _ = q ^ n *
            (q ^ (k * (L + 1)) * ((2 ^ n * q ^ r) ^ (L + 1) * (q ^ n) ^ (q ^ k - (L + 1)))) := by
          simp [hW_card]
      _ = q ^ (n + (k + r) * (L + 1)) * 2 ^ (n * (L + 1)) * q ^ (n * (q ^ k - (L + 1))) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          calc q ^ n * (q ^ (k * (L + 1)) * (2 ^ (n * (L + 1)) * q ^ (r * (L + 1)) *
                q ^ (n * (q ^ k - (L + 1)))))
              = (q ^ n * q ^ (k * (L + 1)) * q ^ (r * (L + 1))) * 2 ^ (n * (L + 1)) *
                  q ^ (n * (q ^ k - (L + 1))) := by ring
            _ = q ^ (n + (k + r) * (L + 1)) * 2 ^ (n * (L + 1)) *
                  q ^ (n * (q ^ k - (L + 1))) := by rw [← pow_add, ← pow_add]; congr 3; ring
  have h2_lt_q : 2 ^ (n * (L + 1)) < q ^ n := by
    calc 2 ^ (n * (L + 1))
        < 2 ^ ((L + 2) * n) := Nat.pow_lt_pow_right (by omega) (by nlinarith)
      _ = (2 ^ (L + 2)) ^ n := pow_mul 2 (L + 2) n
      _ ≤ q ^ n := Nat.pow_le_pow_left hq_pow n
  have hfactor_lt : q ^ (n + (k + r) * (L + 1)) * 2 ^ (n * (L + 1)) < q ^ (n * (L + 1)) := by
    calc q ^ (n + (k + r) * (L + 1)) * 2 ^ (n * (L + 1))
        < q ^ (n + (k + r) * (L + 1)) * q ^ n :=
          Nat.mul_lt_mul_of_pos_left h2_lt_q (Nat.pow_pos (by omega))
      _ = q ^ (2 * n + (k + r) * (L + 1)) := by rw [← pow_add]; congr 1; ring
      _ ≤ q ^ (n * (L + 1)) := Nat.pow_le_pow_right hq1 h_exp
  have htotal_eq : (Finset.univ : Finset (M → W)).card =
      q ^ (n * (L + 1)) * q ^ (n * (q ^ k - (L + 1))) := by
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, hW_card, hM_card,
      ← pow_mul, ← pow_add, ← Nat.mul_add, Nat.add_sub_of_le hLq]
  have hBad_lt : Bad.card < (Finset.univ : Finset (M → W)).card := by
    rw [htotal_eq]
    exact hBad_card.trans_lt (Nat.mul_lt_mul_of_pos_right hfactor_lt (Nat.pow_pos (by omega)))
  obtain ⟨E, -, hE_not_bad⟩ :=
    Finset.not_subset.mp (fun hsub ↦ (not_le_of_gt hBad_lt) (Finset.card_le_card hsub))
  refine ⟨E, (exists_isListDecoder_iff_card_ball_le E).mpr fun y ↦ ?_⟩
  by_contra hgt
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (Nat.not_le.mp hgt)
  apply hE_not_bad
  refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y, Finset.mem_biUnion.mpr
    ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩, ?_⟩⟩
  rw [encodersMappingInto, Fintype.mem_piFinset]; intro m; split_ifs with hmS
  · rw [mem_discreteHammingBall]
    have hnorm : normHammingDist (E m) y ≤ p := (Finset.mem_filter.mp (hS_sub hmS)).2
    rw [normHammingDist_def, Fintype.card_fin, div_le_iff₀ (by exact_mod_cast hn1)] at hnorm
    exact Nat.le_floor hnorm
  · exact Finset.mem_univ (E m)

/-- **Repetition-code list decoding for all `0 ≤ p < 1`**: for any `q ≥ 2`, `n ≥ 1`, and
`0 ≤ p < 1`, the length-`n` repetition code `E : (Fin 1 → Fin q) → (Fin n → Fin q)` sending
`m ↦ fun _ ↦ m 0` is `(p, ⌊1 / (1 - p)⌋₊ + 1)`-list-decodable. -/
theorem exists_repetition_isListDecoder_of_lt_one {q n : ℕ} {p : ℝ}
    (hq2 : 2 ≤ q) (hn1 : 1 ≤ n) (hp1 : p < 1) :
    ∃ (E : (Fin 1 → Fin q) → (Fin n → Fin q))
      (D : (Fin n → Fin q) → (Fin (⌊1 / (1 - p)⌋₊ + 1) → (Fin 1 → Fin q))),
      IsListDecoder p E D := by
  classical
  let E : (Fin 1 → Fin q) → (Fin n → Fin q) := fun m _ ↦ m 0
  have hM_nonempty : Nonempty (Fin 1 → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  refine ⟨E, (exists_isListDecoder_iff_card_ball_le E).mpr fun y ↦ ?_⟩
  let B := Finset.univ.filter fun m : Fin 1 → Fin q ↦ normHammingDist (E m) y ≤ p
  let fiber : (Fin 1 → Fin q) → Finset (Fin n) := fun m ↦
    Finset.univ.filter fun i : Fin n ↦ y i = m 0
  have hdisj : (B : Set (Fin 1 → Fin q)).PairwiseDisjoint fiber := fun m₁ _ m₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro i hi₁ hi₂
    refine hne (funext fun j ↦ ?_); rw [Subsingleton.elim j 0]
    exact ((Finset.mem_filter.mp hi₁).2).symm.trans (Finset.mem_filter.mp hi₂).2
  have hsum_le : (∑ m ∈ B, (fiber m).card) ≤ n := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  have hfiber_ge : ∀ m ∈ B, (1 - p) * (n : ℝ) ≤ ((fiber m).card : ℝ) := fun m hm ↦ by
    have hnorm : normHammingDist (E m) y ≤ p := (Finset.mem_filter.mp hm).2
    rw [normHammingDist_def, Fintype.card_fin, div_le_iff₀ (by exact_mod_cast hn1)] at hnorm
    have hadd : (fiber m).card + hammingDist (E m) y = n := by
      have heq : hammingDist (E m) y = (Finset.univ.filter fun i : Fin n ↦ ¬(y i = m 0)).card := by
        simp only [hammingDist, E]
        exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ ne_comm)
      dsimp only [fiber]
      rw [heq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have haddR : ((fiber m).card : ℝ) + (hammingDist (E m) y : ℝ) = (n : ℝ) := by
      exact_mod_cast hadd
    linarith
  have hmul_le : (B.card : ℝ) * ((1 - p) * (n : ℝ)) ≤ (n : ℝ) := by
    calc (B.card : ℝ) * ((1 - p) * (n : ℝ))
        = ∑ _m ∈ B, (1 - p) * (n : ℝ) := by simp
      _ ≤ ∑ m ∈ B, ((fiber m).card : ℝ) := Finset.sum_le_sum hfiber_ge
      _ = ((∑ m ∈ B, (fiber m).card : ℕ) : ℝ) := (Nat.cast_sum B _).symm
      _ ≤ (n : ℝ) := by exact_mod_cast hsum_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hB_div : (B.card : ℝ) ≤ 1 / (1 - p) := by
    rw [le_div_iff₀ (sub_pos.mpr hp1)]; nlinarith
  exact (Nat.le_floor hB_div).trans (Nat.le_succ _)

/-- **Zero-error unique decoding for `1 ≤ k ≤ n` and `q ≥ 2`**: for any `q ≥ 2`, `1 ≤ k ≤ n`,
and `p ≤ 0`, there exists an injective prefix encoder `E : (Fin k → Fin q) → (Fin n → Fin q)`
and a unique decoder `D : (Fin n → Fin q) → (Fin 1 → (Fin k → Fin q))` satisfying
`IsListDecoder p E D`. -/
theorem exists_zero_error_isListDecoder {q n k : ℕ} {p : ℝ}
    (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hp0 : p ≤ 0) :
    ∃ (E : (Fin k → Fin q) → (Fin n → Fin q))
      (D : (Fin n → Fin q) → (Fin 1 → (Fin k → Fin q))),
      IsListDecoder p E D := by
  let E : (Fin k → Fin q) → (Fin n → Fin q) :=
    fun m i ↦ if h : i.1 < k then m ⟨i.1, h⟩ else ⟨0, by omega⟩
  let D : (Fin n → Fin q) → (Fin 1 → (Fin k → Fin q)) := fun y _ j ↦ y (Fin.castLE hkn j)
  refine ⟨E, D, (isListDecoder_iff_forall_normHammingDist_le E D).mpr fun m y hmy ↦ ⟨0, ?_⟩⟩
  have hn : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h0 : normHammingDist (E m) y = 0 :=
    le_antisymm (hmy.trans hp0) (normHammingDist_nonneg (E m) y)
  have heq : E m = y := (normHammingDist_eq_zero_iff (E m) y).mp h0
  ext j; dsimp only [D]; rw [← heq]; dsimp only [E, Fin.val_castLE]
  split_ifs with h
  · rfl
  · exact False.elim (h j.isLt)

/-- **Combinatorial list-decoding capacity (achievability)**: for every `0 ≤ p` and `ε > 0`,
there exist a minimum alphabet threshold `q₀ = 2 ^ (⌈4 / ε⌉₊ + 3)` (`2 ≤ q₀`) and a constant
list-size bound `L_ε = ⌈4 / ε⌉₊ + 1` (`0 < L_ε`, hence polynomially bounded) such that for every
`q ≥ q₀` and all sufficiently large blocklengths `n`, there exist `k : ℕ` with
`(1 - p - ε) * (n : ℝ) ≤ (k : ℝ)` (and `1 ≤ k` whenever `0 < 1 - p - ε`), an encoder
`E : (Fin k → Fin q) → (Fin n → Fin q)`, and a decoder
`D : (Fin n → Fin q) → (Fin L_ε → (Fin k → Fin q))` satisfying `IsListDecoder p E D`. -/
theorem combinatorial_list_decoding_capacity_achievability
    {p ε : ℝ} (hp0 : 0 ≤ p) (hε : 0 < ε) :
    ∃ (q₀ L_ε : ℕ), 2 ≤ q₀ ∧ 0 < L_ε ∧ q₀ = 2 ^ (Nat.ceil (4 / ε) + 3) ∧
      L_ε = Nat.ceil (4 / ε) + 1 ∧
      ∀ q ≥ q₀, ∀ᶠ n : ℕ in Filter.atTop,
        ∃ k : ℕ, (1 - p - ε) * (n : ℝ) ≤ (k : ℝ) ∧ (0 < 1 - p - ε → 1 ≤ k) ∧
          ∃ (E : (Fin k → Fin q) → (Fin n → Fin q))
            (D : (Fin n → Fin q) → (Fin L_ε → (Fin k → Fin q))),
            IsListDecoder p E D := by
  let L_ε : ℕ := Nat.ceil (4 / ε) + 1
  let q₀ : ℕ := 2 ^ (Nat.ceil (4 / ε) + 3)
  have hL_pos : 0 < L_ε := Nat.succ_pos _
  have hq₀_ge : 2 ≤ q₀ := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (Nat.ceil (4 / ε) + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨q₀, L_ε, hq₀_ge, hL_pos, rfl, rfl, fun q hq ↦ ?_⟩
  by_cases hrate : 0 < 1 - p - ε
  · let N₀ : ℕ := max (Nat.ceil (2 / ε) + 1) (Nat.ceil (1 / (1 - p - ε)) + 1)
    refine (Filter.eventually_ge_atTop N₀).mono fun n hn ↦ ?_
    have hn_ε : Nat.ceil (2 / ε) + 1 ≤ n := (le_max_left _ _).trans hn
    have hn_r : Nat.ceil (1 / (1 - p - ε)) + 1 ≤ n := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := by omega
    let k : ℕ := Nat.ceil ((1 - p - ε) * (n : ℝ))
    have hk_ge : (1 - p - ε) * (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have hk1 : 1 ≤ k := by
      have h1 : 1 / (1 - p - ε) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / (1 - p - ε)) ≤ n))
      have hmul : 1 ≤ (1 - p - ε) * (n : ℝ) := by have := (div_le_iff₀ hrate).mp h1; linarith
      exact_mod_cast hmul.trans hk_ge
    have hLq : L_ε + 1 ≤ q ^ k := by
      have hlt : L_ε + 1 < q₀ := by
        dsimp only [L_ε, q₀]; have := (Nat.ceil (4 / ε) + 3).lt_two_pow_self; omega
      calc L_ε + 1 ≤ q₀ := hlt.le
        _ ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk1
    let r : ℕ := ⌊p * (n : ℝ)⌋₊
    have h_exp : 2 * n + (k + r) * (L_ε + 1) ≤ n * (L_ε + 1) := by
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hk_lt : (k : ℝ) < (1 - p - ε) * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hrate.le hn_nonneg)
      have hr_le : (r : ℝ) ≤ p * (n : ℝ) := Nat.floor_le (mul_nonneg hp0 hn_nonneg)
      have hε_n : 2 ≤ ε * (n : ℝ) := by
        have h1 : 2 / ε ≤ (n : ℝ) :=
          (Nat.le_ceil (2 / ε)).trans (by exact_mod_cast (by omega : Nat.ceil (2 / ε) ≤ n))
        have := (div_le_iff₀ hε).mp h1; linarith
      have hkr_le : (k : ℝ) + (r : ℝ) ≤ (1 - ε / 2) * (n : ℝ) := by linarith
      have hL_ge : 4 / ε ≤ (L_ε : ℝ) + 1 :=
        (Nat.le_ceil (4 / ε)).trans (by dsimp [L_ε]; push_cast; linarith)
      have hε_L : 2 ≤ (ε / 2) * ((L_ε : ℝ) + 1) := by have := (div_le_iff₀ hε).mp hL_ge; linarith
      have h2n_le : 2 * (n : ℝ) ≤ (ε / 2) * ((L_ε : ℝ) + 1) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hε_L hn_nonneg
      have hmul_kr : ((k : ℝ) + (r : ℝ)) * ((L_ε : ℝ) + 1) ≤
          (n : ℝ) * ((L_ε : ℝ) + 1) - (ε / 2) * ((L_ε : ℝ) + 1) * (n : ℝ) := by
        calc ((k : ℝ) + (r : ℝ)) * ((L_ε : ℝ) + 1)
            ≤ (1 - ε / 2) * (n : ℝ) * ((L_ε : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hkr_le (by positivity)
          _ = (n : ℝ) * ((L_ε : ℝ) + 1) - (ε / 2) * ((L_ε : ℝ) + 1) * (n : ℝ) := by ring
      have hreal : ((2 * n + (k + r) * (L_ε + 1) : ℕ) : ℝ) ≤ ((n * (L_ε + 1) : ℕ) : ℝ) := by
        push_cast; linarith
      exact Nat.cast_le.mp hreal
    obtain ⟨E, D, hED⟩ := exists_isListDecoder_of_counting_bound
      (hq₀_ge.trans hq) hn1 hLq h_exp hq
    exact ⟨k, hk_ge, fun _ ↦ hk1, E, D, hED⟩
  · refine (Filter.eventually_ge_atTop 1).mono fun n _hn ↦ ?_
    have hle0 : (1 - p - ε) * (n : ℝ) ≤ ((0 : ℕ) : ℝ) := by
      rw [Nat.cast_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hrate) (Nat.cast_nonneg n)
    have hq_pos : 0 < q := by linarith [hq₀_ge.trans hq]
    let E : (Fin 0 → Fin q) → (Fin n → Fin q) := fun _ _ ↦ ⟨0, hq_pos⟩
    have hM_nonempty : Nonempty (Fin 0 → Fin q) := ⟨Fin.elim0⟩
    have hcard_le : ∀ y : Fin n → Fin q,
        (Finset.univ.filter fun m : Fin 0 → Fin q ↦ normHammingDist (E m) y ≤ p).card ≤ L_ε :=
      fun _ ↦ (Finset.card_le_card (Finset.subset_univ _)).trans (by simp [L_ε])
    obtain ⟨D, hED⟩ := (exists_isListDecoder_iff_card_ball_le E).mpr hcard_le
    exact ⟨0, hle0, fun hpos ↦ False.elim (hrate hpos), E, D, hED⟩

/-- When `0 ≤ p < 1` and `0 < ε`, for every `q ≥ 2 ^ (⌈4 / ε⌉₊ + 3)` and all sufficiently large
blocklengths `n`, there exists a `(1 - p - ε, p, q, L)`-coding scheme (`HasCodingScheme`) with
constant list size `L`. -/
theorem combinatorial_list_decoding_capacity_hasCodingScheme
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hε : 0 < ε) :
    ∃ (q₀ L : ℕ), 2 ≤ q₀ ∧ 0 < L ∧
      ∀ q ≥ q₀, ∀ᶠ n : ℕ in Filter.atTop,
        HasCodingScheme (1 - p - ε) p q n L := by
  by_cases hrate : 0 < 1 - p - ε
  · obtain ⟨q₀, L_ε, hq₀, hL_pos, -, -, hach⟩ :=
      combinatorial_list_decoding_capacity_achievability hp0 hε
    refine ⟨q₀, L_ε, hq₀, hL_pos, fun q hq ↦ (hach q hq).mono ?_⟩
    rintro n ⟨k, hk_ge, hk_pos, E, D, hED⟩
    rw [hasCodingScheme_def]; exact ⟨⟨k, hk_pos hrate, hk_ge, E, D, hED⟩⟩
  · let L : ℕ := ⌊1 / (1 - p)⌋₊ + 1
    refine ⟨2, L, le_rfl, Nat.succ_pos _, fun q hq ↦ (Filter.eventually_ge_atTop 1).mono ?_⟩
    intro n hn1
    obtain ⟨E, D, hED⟩ := exists_repetition_isListDecoder_of_lt_one hq hn1 hp1
    have hR : (1 - p - ε) * (n : ℝ) ≤ ((1 : ℕ) : ℝ) := by
      rw [Nat.cast_one]
      have : (1 - p - ε) * (n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hrate) (Nat.cast_nonneg n)
      linarith
    rw [hasCodingScheme_def]; exact ⟨⟨1, Nat.zero_lt_one, hR, E, D, hED⟩⟩

/-- **Combinatorial list-decoding capacity (converse)**: for every `p ∈ [0, 1]`, `ε > 0`, and
polynomially bounded list-size function `L : ℕ → ℕ`, for all sufficiently large blocklengths `n`
and every alphabet size `q ≥ 2`, if `E : (Fin k → Fin q) → (Fin n → Fin q)` and
`D : (Fin n → Fin q) → (Fin (L n) → (Fin k → Fin q))` form a `(p, L n)`-list decoder, then
`(k : ℝ) ≤ (1 - p + ε) * (n : ℝ)`. -/
theorem combinatorial_list_decoding_capacity_converse
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε)
    {L : ℕ → ℕ} (hL : IsPolyBounded L) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (q : ℕ), 2 ≤ q → ∀ (k : ℕ)
      (E : (Fin k → Fin q) → (Fin n → Fin q))
      (D : (Fin n → Fin q) → (Fin (L n) → (Fin k → Fin q))),
      IsListDecoder p E D → (k : ℝ) ≤ (1 - p + ε) * (n : ℝ) := by
  classical
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop,
      ∃ q : ℕ, 2 ≤ q ∧ HasCodingScheme (1 - p + ε) p q n (L n) := by
    refine (hnot.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_
    rintro n ⟨h, hn1⟩
    push Not at h
    obtain ⟨q, hq, k, E, D, hED, hlt⟩ := h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hR_pos : 0 < 1 - p + ε := by linarith
    have hk_pos : 0 < k := by exact_mod_cast ((mul_pos hR_pos hn_pos).trans hlt)
    refine ⟨q, hq, ?_⟩; rw [hasCodingScheme_def]; exact ⟨⟨k, hk_pos, hlt.le, E, D, hED⟩⟩
  let q_fn : ℕ → ℕ := fun n ↦
    if h : ∃ q : ℕ, 2 ≤ q ∧ HasCodingScheme (1 - p + ε) p q n (L n)
    then Classical.choose h else 2
  have hq_fn : ∀ n : ℕ, 2 ≤ q_fn n := fun n ↦ by
    dsimp only [q_fn]; split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact le_rfl
  have hfam : ∃ᶠ n : ℕ in Filter.atTop, HasCodingScheme (1 - p + ε) p (q_fn n) n (L n) := by
    refine hfreq.mono fun n h ↦ ?_; dsimp only [q_fn]; split_ifs; exact (Classical.choose_spec h).2
  have hle := listDecoding_error_fraction_le_one_sub_rate hp0 hp1 hq_fn hL hfam
  linarith

/-- **Combinatorial list-decoding capacity theorem**: for every `p ∈ [0, 1]` and `ε > 0`,
(1) there exist `q₀ ≥ 2` and a polynomially bounded list-size function `L_ε : ℕ → ℕ` such that for
all `q ≥ q₀` and all sufficiently large `n`, there exist `k ≥ (1 - p - ε) n` (with `1 ≤ k` whenever
`0 < 1 - p - ε`) and a `(p, L_ε n)`-list decoder for an encoding function
`E : (Fin k → Fin q) → (Fin n → Fin q)`; and
(2) for every polynomially bounded `L : ℕ → ℕ`, all sufficiently large `n`, and all `q ≥ 2`, any
`(p, L n)`-list-decodable code `E : (Fin k → Fin q) → (Fin n → Fin q)` satisfies
`k ≤ (1 - p + ε) n`. -/
theorem combinatorial_list_decoding_capacity
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    (∃ (q₀ : ℕ) (L_ε : ℕ → ℕ), 2 ≤ q₀ ∧ IsPolyBounded L_ε ∧
      ∀ q ≥ q₀, ∀ᶠ n : ℕ in Filter.atTop,
        ∃ k : ℕ, (1 - p - ε) * (n : ℝ) ≤ (k : ℝ) ∧ (0 < 1 - p - ε → 1 ≤ k) ∧
          ∃ (E : (Fin k → Fin q) → (Fin n → Fin q))
            (D : (Fin n → Fin q) → (Fin (L_ε n) → (Fin k → Fin q))),
            IsListDecoder p E D) ∧
    (∀ {L : ℕ → ℕ}, IsPolyBounded L →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ (q : ℕ), 2 ≤ q → ∀ (k : ℕ)
        (E : (Fin k → Fin q) → (Fin n → Fin q))
        (D : (Fin n → Fin q) → (Fin (L n) → (Fin k → Fin q))),
        IsListDecoder p E D → (k : ℝ) ≤ (1 - p + ε) * (n : ℝ)) := by
  refine ⟨?_, fun hL ↦ combinatorial_list_decoding_capacity_converse hp0 hp1 hε hL⟩
  obtain ⟨q₀, L_c, hq₀, -, -, -, hach⟩ :=
    combinatorial_list_decoding_capacity_achievability hp0 hε
  refine ⟨q₀, fun _ ↦ L_c, hq₀, isPolyBounded_const L_c, fun q hq ↦ (hach q hq).mono ?_⟩
  rintro n ⟨k, hk_ge, hk_pos, E, D, hED⟩; exact ⟨k, hk_ge, hk_pos, E, D, hED⟩

end CombinatorialListDecodingCapacity

/-! ### Section 3: Constant-Alphabet Capacity, Ideal-Theoretic Codes, and Tensor Product Codes -/

section SubsequentDevelopments

/-- **Constant-alphabet list-decoding capacity theorem**: for every `ε > 0` and `R ∈ [0, 1]`, there
exist a constant alphabet size `q : ℕ` with `2 ≤ q ≤ 2 ^ (4 * ⌈1 / ε ^ 2⌉₊ + 4)` (so
`q = 2 ^ {O(ε ^ {-2})}`) and a polynomially bounded list-size function `L : ℕ → ℕ` such that for
infinitely many blocklengths `n` (and in fact all sufficiently large `n`), there exists an
`(R, 1 - R - ε, q, L n)`-coding scheme (as well as an `(R, max 0 (1 - R - ε), q, L n)`-coding
scheme). -/
theorem constant_alphabet_list_decoding_capacity
    {ε R : ℝ} (hε : 0 < ε) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    ∃ (q : ℕ) (L : ℕ → ℕ),
      2 ≤ q ∧ q ≤ 2 ^ (4 * Nat.ceil (1 / ε ^ 2) + 4) ∧ IsPolyBounded L ∧
      (∃ᶠ n : ℕ in Filter.atTop,
        HasCodingScheme R (1 - R - ε) q n (L n) ∧
        HasCodingScheme R (max 0 (1 - R - ε)) q n (L n)) := by
  by_cases hR_pos : 0 < R
  · by_cases hp_nonneg : 0 ≤ 1 - R - ε
    · let p : ℝ := 1 - R - ε
      obtain ⟨q₀, L_ε, hq₀_ge, _, hq₀_eq, _, hach⟩ :=
        combinatorial_list_decoding_capacity_achievability hp_nonneg hε
      have hε_le_one : ε ≤ 1 := by linarith
      have hceil_le : Nat.ceil (4 / ε) ≤ 4 * Nat.ceil (1 / ε ^ 2) := by
        rw [Nat.ceil_le]; push_cast
        have hsq : ε ^ 2 ≤ ε := by nlinarith
        have hdiv : 1 / ε ≤ 1 / ε ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hε) hsq
        have h1 : 1 / ε ^ 2 ≤ (Nat.ceil (1 / ε ^ 2) : ℝ) := Nat.le_ceil _
        have h4 : 4 / ε = 4 * (1 / ε) := by ring
        linarith
      have hq₀_le : q₀ ≤ 2 ^ (4 * Nat.ceil (1 / ε ^ 2) + 4) := by
        rw [hq₀_eq]; exact Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨q₀, fun _ ↦ L_ε, hq₀_ge, hq₀_le, isPolyBounded_const L_ε, ?_⟩
      refine Filter.Eventually.frequently ((hach q₀ le_rfl).mono ?_)
      rintro n ⟨k, hk_ge, hk_pos, E, D, hED⟩
      have hrate_eq : 1 - p - ε = R := by dsimp [p]; ring
      rw [hrate_eq] at hk_ge hk_pos
      have hscheme : HasCodingScheme R (1 - R - ε) q₀ n L_ε := by
        rw [hasCodingScheme_def]; exact ⟨⟨k, hk_pos hR_pos, hk_ge, E, D, hED⟩⟩
      exact ⟨hscheme, by rwa [max_eq_right hp_nonneg]⟩
    · refine ⟨2, fun _ ↦ 1, le_rfl,
        by calc 2 = 2 ^ 1 := (pow_one 2).symm
             _ ≤ 2 ^ (4 * Nat.ceil (1 / ε ^ 2) + 4) := Nat.pow_le_pow_right (by omega) (by omega),
        isPolyBounded_const 1, ?_⟩
      refine Filter.Eventually.frequently ((Filter.eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
      let k : ℕ := max 1 (Nat.ceil (R * (n : ℝ)))
      have hk1 : 1 ≤ k := le_max_left _ _
      have hkn : k ≤ n := by
        refine max_le hn1 (Nat.ceil_le.mpr ?_)
        calc R * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hR1 (Nat.cast_nonneg n)
          _ = (n : ℝ) := one_mul _
      have hR_le : R * (n : ℝ) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (R * (n : ℝ))))
      obtain ⟨E, D, hED0⟩ := exists_zero_error_isListDecoder (q := 2) le_rfl hk1 hkn le_rfl
      have hmax0 : max 0 (1 - R - ε) = 0 := max_eq_left (not_le.mp hp_nonneg).le
      have hscheme0 : HasCodingScheme R (max 0 (1 - R - ε)) 2 n 1 := by
        rw [hmax0, hasCodingScheme_def]; exact ⟨⟨k, hk1, hR_le, E, D, hED0⟩⟩
      have hscheme : HasCodingScheme R (1 - R - ε) 2 n 1 := by
        rw [hasCodingScheme_def]
        exact ⟨⟨k, hk1, hR_le, E, D, hED0.anti_left (not_le.mp hp_nonneg).le⟩⟩
      exact ⟨hscheme, hscheme0⟩
  · have hR_eq : R = 0 := le_antisymm (not_lt.mp hR_pos) hR0
    subst hR_eq
    let p' : ℝ := max 0 (1 - 0 - ε)
    have hp'_lt : p' < 1 := by dsimp [p']; rw [max_lt_iff]; exact ⟨zero_lt_one, by linarith⟩
    let L₀ : ℕ := ⌊1 / (1 - p')⌋₊ + 1
    refine ⟨2, fun _ ↦ L₀, le_rfl,
      by calc 2 = 2 ^ 1 := (pow_one 2).symm
           _ ≤ 2 ^ (4 * Nat.ceil (1 / ε ^ 2) + 4) := Nat.pow_le_pow_right (by omega) (by omega),
      isPolyBounded_const L₀, ?_⟩
    refine Filter.Eventually.frequently ((Filter.eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
    obtain ⟨E, D, hED⟩ := exists_repetition_isListDecoder_of_lt_one (q := 2) le_rfl hn1 hp'_lt
    have hR_le : (0 : ℝ) * (n : ℝ) ≤ ((1 : ℕ) : ℝ) := by simp
    have hscheme0 : HasCodingScheme 0 p' 2 n L₀ := by
      rw [hasCodingScheme_def]; exact ⟨⟨1, Nat.zero_lt_one, hR_le, E, D, hED⟩⟩
    have hscheme : HasCodingScheme 0 (1 - 0 - ε) 2 n L₀ := by
      rw [hasCodingScheme_def]
      exact ⟨⟨1, Nat.zero_lt_one, hR_le, E, D, hED.anti_left (le_max_right 0 (1 - 0 - ε))⟩⟩
    exact ⟨hscheme, hscheme0⟩

/-- **Ideal-theoretic polynomial remainder encoding** (Bhandari–Harsha–Kumar–Sudan): given a
family of modulus polynomials `E_mod : ι → Polynomial F`, a message `m : Fin k → F` with message
polynomial `P_m(X) = rsMsgPoly m` is encoded as `(P_m(X) \bmod E_i(X))_{i \in ι}`. -/
def polyRemainderEncode {F ι : Type*} [Field F] (E_mod : ι → Polynomial F) (k : ℕ)
    (m : Fin k → F) : ι → Polynomial F :=
  fun i ↦ (rsMsgPoly m) %ₘ (E_mod i)

/-- Defining formula for `polyRemainderEncode`. -/
theorem polyRemainderEncode_def {F ι : Type*} [Field F] (E_mod : ι → Polynomial F) (k : ℕ)
    (m : Fin k → F) :
    polyRemainderEncode E_mod k m = fun i ↦ (rsMsgPoly m) %ₘ (E_mod i) := (rfl)

/-- Pointwise coordinate evaluation of `polyRemainderEncode`. -/
@[simp, grind =]
theorem polyRemainderEncode_apply {F ι : Type*} [Field F] (E_mod : ι → Polynomial F) (k : ℕ)
    (m : Fin k → F) (i : ι) :
    polyRemainderEncode E_mod k m i = (rsMsgPoly m) %ₘ (E_mod i) := (rfl)

/-- **Reed–Solomon specialization of ideal-theoretic remainder codes**: when
`E_mod (a : S) = X - C a.1`, the remainder `(rsMsgPoly m) %ₘ (X - C a.1)` equals the constant
polynomial `C (rsEncode S k m a)`. -/
theorem polyRemainderEncode_X_sub_C {F : Type*} [Field F] (S : Finset F) (k : ℕ)
    (m : Fin k → F) (a : S) :
    polyRemainderEncode (fun b : S ↦ Polynomial.X - Polynomial.C b.1) k m a =
      Polynomial.C (rsEncode S k m a) := by
  rw [polyRemainderEncode_apply, Polynomial.modByMonic_X_sub_C_eq_C_eval, rsEncode_apply]

/-- **Degree bound for ideal-theoretic remainder codes**: whenever `E_mod i` is monic, the `i`-th
encoded remainder `polyRemainderEncode E_mod k m i` has degree strictly less than
`(E_mod i).degree`. -/
theorem degree_polyRemainderEncode_lt {F ι : Type*} [Field F] (E_mod : ι → Polynomial F)
    (k : ℕ) (m : Fin k → F) (i : ι) (hmonic : (E_mod i).Monic) :
    (polyRemainderEncode E_mod k m i).degree < (E_mod i).degree :=
  Polynomial.degree_modByMonic_lt (rsMsgPoly m) hmonic

/-- **Linear-factor evaluation recovery for ideal-theoretic remainder codes**: if
`X - C c ∣ E_mod i`, then evaluating the remainder `polyRemainderEncode E_mod k m i` at `c`
recovers `(rsMsgPoly m).eval c`. -/
theorem eval_polyRemainderEncode_of_dvd {F ι : Type*} [Field F] (E_mod : ι → Polynomial F)
    (k : ℕ) (m : Fin k → F) (i : ι) {c : F}
    (hdvd : Polynomial.X - Polynomial.C c ∣ E_mod i) :
    (polyRemainderEncode E_mod k m i).eval c = (rsMsgPoly m).eval c := by
  have hdiv := Polynomial.modByMonic_add_div (rsMsgPoly m) (E_mod i)
  have hroot : (E_mod i).eval c = 0 := Polynomial.dvd_iff_isRoot.mp hdvd
  have heval := congrArg (Polynomial.eval c) hdiv
  rw [Polynomial.eval_add, Polynomial.eval_mul, hroot, zero_mul, add_zero] at heval
  exact heval

/-- **Folded Reed–Solomon bundle specialization of ideal-theoretic remainder codes**: when
`E_mod (a : S) = ∏ j : Fin s, (X - C (ω ^ (j : ℕ) * a.1))`, evaluating the `a`-th remainder at
`ω ^ (j : ℕ) * a.1` for any `j : Fin s` recovers `(rsMsgPoly m).eval (ω ^ (j : ℕ) * a.1)`. -/
theorem eval_polyRemainderEncode_foldedBundle {F : Type*} [Field F] (S : Finset F)
    (ω : F) (s k : ℕ) (m : Fin k → F) (a : S) (j : Fin s) :
    (polyRemainderEncode
      (fun b : S ↦ ∏ l : Fin s, (Polynomial.X - Polynomial.C (ω ^ (l : ℕ) * b.1)))
      k m a).eval (ω ^ (j : ℕ) * a.1) =
      (rsMsgPoly m).eval (ω ^ (j : ℕ) * a.1) :=
  eval_polyRemainderEncode_of_dvd _ k m a (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))

/-- **Tensor product code** `C₁ \otimes C₂ ⊆ F^{ι₁ × ι₂}` (Elias; Hemenway–Ron-Zewi–Wootters):
given linear codes `C₁ : TauCeti.LinearCode F ι₁` and `C₂ : TauCeti.LinearCode F ι₂`,
`tensorCode C₁ C₂` is the linear code in `ι₁ × ι₂ → F` consisting of all matrices `M` whose
columns belong to `C₁` and whose rows belong to `C₂`. -/
def tensorCode {F ι₁ ι₂ : Type*} [CommSemiring F]
    (C₁ : TauCeti.LinearCode F ι₁) (C₂ : TauCeti.LinearCode F ι₂) :
    TauCeti.LinearCode F (ι₁ × ι₂) where
  carrier := {M : ι₁ × ι₂ → F |
    (∀ i₂ : ι₂, (fun i₁ ↦ M (i₁, i₂)) ∈ C₁) ∧
    (∀ i₁ : ι₁, (fun i₂ ↦ M (i₁, i₂)) ∈ C₂)}
  zero_mem' := ⟨fun _ ↦ C₁.zero_mem, fun _ ↦ C₂.zero_mem⟩
  add_mem' hM hN := ⟨fun i₂ ↦ C₁.add_mem (hM.1 i₂) (hN.1 i₂),
    fun i₁ ↦ C₂.add_mem (hM.2 i₁) (hN.2 i₁)⟩
  smul_mem' c _ hM := ⟨fun i₂ ↦ C₁.smul_mem c (hM.1 i₂),
    fun i₁ ↦ C₂.smul_mem c (hM.2 i₁)⟩

/-- Defining carrier characterization of `tensorCode`. -/
@[simp, grind =]
theorem mem_tensorCode_iff {F ι₁ ι₂ : Type*} [CommSemiring F]
    {C₁ : TauCeti.LinearCode F ι₁} {C₂ : TauCeti.LinearCode F ι₂} {M : ι₁ × ι₂ → F} :
    M ∈ tensorCode C₁ C₂ ↔
      (∀ i₂ : ι₂, (fun i₁ ↦ M (i₁, i₂)) ∈ C₁) ∧
      (∀ i₁ : ι₁, (fun i₂ ↦ M (i₁, i₂)) ∈ C₂) := Iff.rfl

/-- Column decomposition of the Hamming weight of a matrix `M : ι₁ × ι₂ → F`. -/
theorem hammingNorm_prod_eq_sum_col {F ι₁ ι₂ : Type*} [Zero F] [DecidableEq F]
    [Fintype ι₁] [Fintype ι₂] (M : ι₁ × ι₂ → F) :
    hammingNorm M = ∑ i₂ : ι₂, hammingNorm (fun i₁ : ι₁ ↦ M (i₁, i₂)) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_prod_type_right]

/-- Row decomposition of the Hamming weight of a matrix `M : ι₁ × ι₂ → F`. -/
theorem hammingNorm_prod_eq_sum_row {F ι₁ ι₂ : Type*} [Zero F] [DecidableEq F]
    [Fintype ι₁] [Fintype ι₂] (M : ι₁ × ι₂ → F) :
    hammingNorm M = ∑ i₁ : ι₁, hammingNorm (fun i₂ : ι₂ ↦ M (i₁, i₂)) := by
  simp only [hammingNorm, Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- **Minimum Hamming weight product theorem for tensor product codes**: if every nonzero codeword
of `C₁` has Hamming weight at least `d₁` and every nonzero codeword of `C₂` has Hamming weight at
least `d₂`, then every nonzero codeword `M ∈ tensorCode C₁ C₂` has Hamming weight at least
`d₁ * d₂`. -/
theorem mul_le_hammingNorm_of_mem_tensorCode {F ι₁ ι₂ : Type*} [CommSemiring F]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq F]
    {C₁ : TauCeti.LinearCode F ι₁} {C₂ : TauCeti.LinearCode F ι₂} {d₁ d₂ : ℕ}
    (hC₁ : ∀ x ∈ C₁, x ≠ 0 → d₁ ≤ hammingNorm x)
    (hC₂ : ∀ y ∈ C₂, y ≠ 0 → d₂ ≤ hammingNorm y)
    {M : ι₁ × ι₂ → F} (hM_mem : M ∈ tensorCode C₁ C₂) (hM_ne : M ≠ 0) :
    d₁ * d₂ ≤ hammingNorm M := by
  obtain ⟨⟨i₁₀, i₂₀⟩, hne₀⟩ := Function.ne_iff.mp hM_ne
  let r₀ : ι₂ → F := fun i₂ ↦ M (i₁₀, i₂)
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hne₀ (congrFun h0 i₂₀)
  have hd₂ : d₂ ≤ hammingNorm r₀ := hC₂ r₀ (hM_mem.2 i₁₀) hr₀_ne
  let S₂ : Finset ι₂ := Finset.univ.filter fun i₂ : ι₂ ↦ M (i₁₀, i₂) ≠ 0
  have hS₂_card : d₂ ≤ S₂.card := hd₂
  have hcol_ge : ∀ i₂ ∈ S₂, d₁ ≤ hammingNorm (fun i₁ : ι₁ ↦ M (i₁, i₂)) := by
    intro i₂ hi₂
    have hcol_ne : (fun i₁ : ι₁ ↦ M (i₁, i₂)) ≠ 0 :=
      fun h0 ↦ (Finset.mem_filter.mp hi₂).2 (congrFun h0 i₁₀)
    exact hC₁ _ (hM_mem.1 i₂) hcol_ne
  rw [hammingNorm_prod_eq_sum_col]
  calc d₁ * d₂ = d₂ * d₁ := Nat.mul_comm d₁ d₂
    _ ≤ S₂.card * d₁ := Nat.mul_le_mul_right d₁ hS₂_card
    _ = ∑ _i₂ ∈ S₂, d₁ := by simp
    _ ≤ ∑ i₂ ∈ S₂, hammingNorm (fun i₁ : ι₁ ↦ M (i₁, i₂)) := Finset.sum_le_sum hcol_ge
    _ ≤ ∑ i₂ : ι₂, hammingNorm (fun i₁ : ι₁ ↦ M (i₁, i₂)) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- **Minimum Hamming distance product theorem for tensor product codes**: over a commutative ring
`F`, if `C₁` has minimum weight at least `d₁` and `C₂` has minimum weight at least `d₂`, then any
two distinct codewords `M₁ ≠ M₂` in `tensorCode C₁ C₂` have Hamming distance at least `d₁ * d₂`. -/
theorem mul_le_hammingDist_of_mem_tensorCode {F ι₁ ι₂ : Type*} [CommRing F]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq F]
    {C₁ : TauCeti.LinearCode F ι₁} {C₂ : TauCeti.LinearCode F ι₂} {d₁ d₂ : ℕ}
    (hC₁ : ∀ x ∈ C₁, x ≠ 0 → d₁ ≤ hammingNorm x)
    (hC₂ : ∀ y ∈ C₂, y ≠ 0 → d₂ ≤ hammingNorm y)
    {M₁ M₂ : ι₁ × ι₂ → F} (hM₁ : M₁ ∈ tensorCode C₁ C₂) (hM₂ : M₂ ∈ tensorCode C₁ C₂)
    (hne : M₁ ≠ M₂) :
    d₁ * d₂ ≤ hammingDist M₁ M₂ := by
  have hdist_eq : hammingDist M₁ M₂ = hammingNorm (M₁ - M₂) := by
    simp [hammingDist, hammingNorm, sub_eq_zero]
  rw [hdist_eq]
  exact mul_le_hammingNorm_of_mem_tensorCode hC₁ hC₂
    ((tensorCode C₁ C₂).sub_mem hM₁ hM₂) (sub_ne_zero.mpr hne)

/-- Rank-one outer product matrix `(x \otimes y)(i₁, i₂) = x(i₁) y(i₂)` of two words
`x : ι₁ → F` and `y : ι₂ → F`. -/
def tensorOuterProd {F ι₁ ι₂ : Type*} [Mul F] (x : ι₁ → F) (y : ι₂ → F) : ι₁ × ι₂ → F :=
  fun p ↦ x p.1 * y p.2

/-- Defining formula for `tensorOuterProd`. -/
theorem tensorOuterProd_def {F ι₁ ι₂ : Type*} [Mul F] (x : ι₁ → F) (y : ι₂ → F) :
    tensorOuterProd x y = fun p ↦ x p.1 * y p.2 := (rfl)

/-- Pointwise evaluation of `tensorOuterProd`. -/
@[simp, grind =]
theorem tensorOuterProd_apply {F ι₁ ι₂ : Type*} [Mul F] (x : ι₁ → F) (y : ι₂ → F)
    (p : ι₁ × ι₂) :
    tensorOuterProd x y p = x p.1 * y p.2 := (rfl)

/-- If `x ∈ C₁` and `y ∈ C₂`, then their rank-one outer product `tensorOuterProd x y` belongs to
`tensorCode C₁ C₂`. -/
theorem tensorOuterProd_mem_tensorCode {F ι₁ ι₂ : Type*} [CommSemiring F]
    {C₁ : TauCeti.LinearCode F ι₁} {C₂ : TauCeti.LinearCode F ι₂}
    {x : ι₁ → F} {y : ι₂ → F} (hx : x ∈ C₁) (hy : y ∈ C₂) :
    tensorOuterProd x y ∈ tensorCode C₁ C₂ := by
  rw [mem_tensorCode_iff]
  refine ⟨fun i₂ ↦ ?_, fun i₁ ↦ ?_⟩
  · have hcol : (fun i₁ : ι₁ ↦ tensorOuterProd x y (i₁, i₂)) = y i₂ • x := by
      ext i₁; simp [mul_comm]
    rw [hcol]; exact C₁.smul_mem (y i₂) hx
  · have hrow : (fun i₂ : ι₂ ↦ tensorOuterProd x y (i₁, i₂)) = x i₁ • y := by
      ext i₂; simp
    rw [hrow]; exact C₂.smul_mem (x i₁) hy

/-- Over a domain (or any type with no zero divisors), the Hamming weight of a rank-one outer
product `tensorOuterProd x y` equals `hammingNorm x * hammingNorm y`, demonstrating sharpness of
`mul_le_hammingNorm_of_mem_tensorCode`. -/
theorem hammingNorm_tensorOuterProd {F ι₁ ι₂ : Type*} [MulZeroClass F] [NoZeroDivisors F]
    [DecidableEq F] [Fintype ι₁] [Fintype ι₂] (x : ι₁ → F) (y : ι₂ → F) :
    hammingNorm (tensorOuterProd x y) = hammingNorm x * hammingNorm y := by
  have hfilter : (Finset.univ.filter fun p : ι₁ × ι₂ ↦ tensorOuterProd x y p ≠ 0) =
      (Finset.univ.filter fun i₁ : ι₁ ↦ x i₁ ≠ 0) ×ˢ
        (Finset.univ.filter fun i₂ : ι₂ ↦ y i₂ ≠ 0) := by
    ext ⟨i₁, i₂⟩
    simp
  simp only [hammingNorm, hfilter, Finset.card_product]

end SubsequentDevelopments

end Papers.arxiv_2512_06478
