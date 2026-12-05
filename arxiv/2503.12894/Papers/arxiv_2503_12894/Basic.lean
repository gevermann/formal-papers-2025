module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, Eitan
   Yaakobi, "Function-Correcting Codes for b-Symbol Read Channels", arXiv:2503.12894,
   https://arxiv.org/abs/2503.12894. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anamika Singh, Abhay Kumar Singh, and Eitan Yaakobi, "Function-Correcting Codes for b-Symbol
Read Channels", arXiv:2503.12894v1, https://arxiv.org/abs/2503.12894. Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2503.12894/README.md.
-/

public import PaperLib.InformationTheory.Coding.BSymbol
public import PaperLib.InformationTheory.Coding.BSymbolBounds
public import Mathlib.Data.Matrix.Basic

/-!
# Preliminaries on $b$-Symbol Codes and Irregular-Distance Codes (`arXiv:2503.12894v1`, Section 2)

This module formalizes Section 2 of Anamika Singh, Abhay Kumar Singh, and Eitan Yaakobi,
*"Function-Correcting Codes for $b$-Symbol Read Channels"* (`arXiv:2503.12894v1`), inside
`namespace Papers.«arxiv-2503.12894»`, on top of the canonical upstream carriers
`TauCeti.bSymbolRead`, `TauCeti.bSymbolWeight`, `TauCeti.bSymbolDist`, `TauCeti.bSymbolMinDist`,
`TauCeti.bSymbolSphere`, and `TauCeti.bSymbolBall` (with Proposition 2.3 and the Appendix
`D_j(k, l, L_j)` counting proof living in `Papers/arxiv-2503.12894/ThreeSymbolBall.lean`):

## Main declarations

1. **$b$-symbol error correction & Hamming/$b$-symbol metric relations**:
   * `disjoint_bSymbolRead_balls_iff_le_bSymbolMinDist`,
     `eq_of_bSymbolRead_dist_le_of_le_bSymbolMinDist`: exact equivalence between unique
     $t$-$b$-symbol error correction over channel outputs `y : Fin k → Fin b → α` and
     `2 * t + 1 ≤ TauCeti.bSymbolMinDist b C` (Definition 2.3).
   * `lemma_2_1`: 3-case relation between `hammingDist x y` and `bSymbolDist b x y`.
   * `bSymbolDist_le_bSymbolDist_succ`, `prop_2_1`, `bSymbolDist_succ_eq_of_eq_card`:
     relation between `bSymbolDist b x y` and `bSymbolDist (b + 1) x y`.
2. **Cyclic zero-run partition & Example 2.1**:
   * `cyclicZeroRunEndpoints`, `cyclicZeroRunLengths`, `prop_2_2`: run-partition formula
     `d_b(x, y) = d_H(x, y) + (b - 1) * L + e`.
   * `example_2_1`: explicit binary `k = 11, b = 3` verification.
3. **Sphere-packing bound & $b$-symbol Singleton bound**:
   * `lemma_2_4`: `C.card * bSymbolBallVolume b q k t ≤ q ^ k`.
   * `bSymbol_singleton_bound`: `Nat.card C ≤ q ^ (k - d + b)` for `1 ≤ b ≤ k`, `b ≤ d`.
4. **Irregular-distance codes (Definition 2.4 & Section 3.2)**:
   * `IsIrregularDistCode`, `IsIrregularBSymbolCode`, `constOffDiagMatrix`,
     `minIrregularHammingLength`, `minIrregularBSymbolLength`, and their attainment and monotonicity
     API.
-/

public section

namespace Papers.arxiv_2503_12894

open Finset

/-! ### 1. Error Correction, Lemma 2.1, and Proposition 2.1 -/

section MetricRelations

/-- Unique $t$-$b$-symbol error decoding over channel outputs `y : Fin k → Fin b → α` when
`2 * t + 1 ≤ TauCeti.bSymbolMinDist b C` (Definition 2.3, forward direction). -/
theorem eq_of_bSymbolRead_dist_le_of_le_bSymbolMinDist {b k t : ℕ} {α : Type*} [DecidableEq α]
    {C : Set (Fin k → α)} (hd : 2 * t + 1 ≤ TauCeti.bSymbolMinDist b C)
    {y : Fin k → Fin b → α} {c₁ c₂ : Fin k → α} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h₁ : hammingDist (TauCeti.bSymbolRead b k c₁) y ≤ t)
    (h₂ : hammingDist (TauCeti.bSymbolRead b k c₂) y ≤ t) :
    c₁ = c₂ := by
  by_contra hne
  have hmin :
      2 * t + 1 ≤ hammingDist (TauCeti.bSymbolRead b k c₁) (TauCeti.bSymbolRead b k c₂) := by
    rw [← TauCeti.bSymbolDist_def]
    exact hd.trans (TauCeti.bSymbolMinDist_le (b := b) hc₁ hc₂ hne)
  have htri := hammingDist_triangle (TauCeti.bSymbolRead b k c₁) y (TauCeti.bSymbolRead b k c₂)
  rw [hammingDist_comm (TauCeti.bSymbolRead b k c₂) y] at h₂
  omega

/-- **Section 2.1, Definition 2.3 ($t$-$b$-Symbol Error-Correction Equivalence)**: A nontrivial
code `C ⊆ Fin k → α` corrects all up to `t` $b$-symbol errors over the $b$-symbol read channel
(i.e. no received $b$-symbol read vector `y : Fin k → Fin b → α` lies within Hamming distance `t`
of `bSymbolRead b k c₁` and `bSymbolRead b k c₂` for distinct codewords `c₁, c₂ ∈ C`) if and only
if `2 * t + 1 ≤ TauCeti.bSymbolMinDist b C`. -/
theorem disjoint_bSymbolRead_balls_iff_le_bSymbolMinDist {b k t : ℕ} {α : Type*} [DecidableEq α]
    {C : Set (Fin k → α)} (hC : C.Nontrivial) :
    (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ →
      ∀ y : Fin k → Fin b → α,
        ¬ (hammingDist (TauCeti.bSymbolRead b k c₁) y ≤ t ∧
           hammingDist (TauCeti.bSymbolRead b k c₂) y ≤ t)) ↔
      2 * t + 1 ≤ TauCeti.bSymbolMinDist b C := by
  refine ⟨fun hdisj ↦ ?_, fun hd c₁ hc₁ c₂ hc₂ hne y ⟨h₁, h₂⟩ ↦
    hne (eq_of_bSymbolRead_dist_le_of_le_bSymbolMinDist hd hc₁ hc₂ h₁ h₂)⟩
  rw [TauCeti.le_bSymbolMinDist_iff hC]
  intro c₁ hc₁ c₂ hc₂ hne
  by_contra hlt
  have hle : TauCeti.bSymbolDist b c₁ c₂ ≤ 2 * t := by omega
  let r₁ := TauCeti.bSymbolRead b k c₁
  let r₂ := TauCeti.bSymbolRead b k c₂
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ r₁ i ≠ r₂ i
  have hS_card : S.card = TauCeti.bSymbolDist b c₁ c₂ := by
    rw [TauCeti.bSymbolDist_def, hammingDist]
  obtain ⟨T, hTS, hT_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_right t S.card : min t S.card ≤ S.card)
  let y : Fin k → Fin b → α := fun i ↦ if i ∈ T then r₂ i else r₁ i
  have hd₁ : hammingDist r₁ y ≤ t := by
    have hsub : (Finset.univ.filter fun i : Fin k ↦ r₁ i ≠ y i) ⊆ T := by
      intro i hi
      have hne_i := (Finset.mem_filter.mp hi).2
      dsimp only [y] at hne_i
      by_contra hnT
      simp [hnT] at hne_i
    calc hammingDist r₁ y = (Finset.univ.filter fun i : Fin k ↦ r₁ i ≠ y i).card := rfl
      _ ≤ T.card := Finset.card_le_card hsub
      _ = min t S.card := hT_card
      _ ≤ t := Nat.min_le_left t S.card
  have hd₂ : hammingDist r₂ y ≤ t := by
    have hsub : (Finset.univ.filter fun i : Fin k ↦ r₂ i ≠ y i) ⊆ S \ T := by
      intro i hi
      have hne_i := (Finset.mem_filter.mp hi).2
      dsimp only [y] at hne_i
      by_cases hT : i ∈ T
      · simp [hT] at hne_i
      · simp only [hT, ↓reduceIte] at hne_i
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i.symm⟩, hT⟩
    have hsdiff : (S \ T).card = S.card - T.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS]
    calc hammingDist r₂ y = (Finset.univ.filter fun i : Fin k ↦ r₂ i ≠ y i).card := rfl
      _ ≤ (S \ T).card := Finset.card_le_card hsub
      _ = S.card - min t S.card := by rw [hsdiff, hT_card]
      _ ≤ t := by rw [hS_card] at *; omega
  exact hdisj c₁ hc₁ c₂ hc₂ hne y ⟨hd₁, hd₂⟩

/-- Codeword metric separation helper: if `2 * t + 1 ≤ TauCeti.bSymbolMinDist b C`, no word
`y : Fin k → α` lies within $b$-symbol distance `t` of two distinct codewords in `C`. -/
theorem eq_of_bSymbolDist_le_of_le_bSymbolMinDist {b k t : ℕ} {α : Type*} [DecidableEq α]
    {C : Set (Fin k → α)} (hd : 2 * t + 1 ≤ TauCeti.bSymbolMinDist b C)
    {y c₁ c₂ : Fin k → α} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h₁ : TauCeti.bSymbolDist b y c₁ ≤ t) (h₂ : TauCeti.bSymbolDist b y c₂ ≤ t) :
    c₁ = c₂ := by
  rw [TauCeti.bSymbolDist_comm b y c₁, TauCeti.bSymbolDist_def] at h₁
  rw [TauCeti.bSymbolDist_comm b y c₂, TauCeti.bSymbolDist_def] at h₂
  exact eq_of_bSymbolRead_dist_le_of_le_bSymbolMinDist hd hc₁ hc₂ h₁ h₂

private def diffIndicator {k : ℕ} {α : Type*} [DecidableEq α] (x y : Fin k → α) : Fin k → Fin 2 :=
  fun i ↦ if x i = y i then 0 else 1

private lemma hammingNorm_diffIndicator {k : ℕ} {α : Type*} [DecidableEq α] (x y : Fin k → α) :
    hammingNorm (diffIndicator x y) = hammingDist x y := by
  rw [hammingNorm, hammingDist]
  congr 1
  ext i
  simp [diffIndicator]

private lemma bSymbolWeight_diffIndicator {b k : ℕ} {α : Type*} [DecidableEq α] (x y : Fin k → α) :
    TauCeti.bSymbolWeight b (diffIndicator x y) = TauCeti.bSymbolDist b x y := by
  rw [TauCeti.bSymbolWeight_def, TauCeti.bSymbolDist_def, hammingNorm, hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  refine not_congr ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
  · have hj := congrFun h j
    rw [TauCeti.bSymbolRead_apply] at hj ⊢
    dsimp [diffIndicator] at hj
    split_ifs at hj with heq
    · exact heq
    · exact absurd hj (by decide)
  · have hj := congrFun h j
    simp only [TauCeti.bSymbolRead_apply] at hj ⊢
    change diffIndicator x y ((TauCeti.cyclicShiftPerm k ^ j.1) i) = 0
    simp [diffIndicator, hj]

private lemma cyclicShiftPerm_pow_apply_val {n : ℕ} [NeZero n] (m : ℕ) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ m) i : ℕ) = ((i : ℕ) + m) % n := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

private lemma bSymbolWeight_eq_card_of_hammingNorm_gt {b k : ℕ} (_hb : 1 ≤ b)
    {α : Type*} [Zero α] [DecidableEq α] {y : Fin k → α} (hgt : k - b + 1 < hammingNorm y) :
    TauCeti.bSymbolWeight b y = k := by
  by_cases hk0 : k = 0
  · subst hk0
    exact Nat.le_zero.mp (TauCeti.bSymbolWeight_le b y)
  · have hne_pos : NeZero k := ⟨hk0⟩
    have hfull : ∀ i : Fin k, TauCeti.bSymbolRead b k y i ≠ 0 := by
      intro i hzero
      by_cases hbk : b ≤ k
      · let f : Fin b → Fin k := fun j ↦ ((TauCeti.cyclicShiftPerm k) ^ j.1) i
        have hf_inj : Function.Injective f := fun j₁ j₂ hj ↦ by
          have hv : (i.1 + j₁.1) % k = (i.1 + j₂.1) % k := by
            simpa only [f, cyclicShiftPerm_pow_apply_val] using congrArg Fin.val hj
          have hjmod : j₁.1 ≡ j₂.1 [MOD k] := Nat.ModEq.add_left_cancel' i.1 hv
          rw [Nat.ModEq, Nat.mod_eq_of_lt (j₁.2.trans_le hbk),
            Nat.mod_eq_of_lt (j₂.2.trans_le hbk)] at hjmod
          exact Fin.ext hjmod
        let W : Finset (Fin k) := (Finset.univ : Finset (Fin b)).image f
        have hW_card : W.card = b := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
        have hsub : (Finset.univ.filter fun m : Fin k ↦ y m ≠ 0) ⊆ Finset.univ \ W := by
          intro m hm
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmW ↦ ?_⟩
          rcases Finset.mem_image.mp hmW with ⟨j, -, rfl⟩
          exact (Finset.mem_filter.mp hm).2 (congrFun hzero j)
        have hle : hammingNorm y ≤ k - b := by
          calc hammingNorm y ≤ (Finset.univ \ W).card := Finset.card_le_card hsub
            _ = k - b := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hW_card]
        omega
      · have hkb : k < b := by omega
        have hy0 : ∀ m : Fin k, y m = 0 := fun m ↦ by
          have hmod : (i.1 + (m.1 + k - i.1) % k) % k = m.1 := by
            rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega : i.1 ≤ m.1 + k),
              Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
          have hs := congrFun hzero ⟨(m.1 + k - i.1) % k, (Nat.mod_lt _ (NeZero.pos k)).trans hkb⟩
          rw [TauCeti.bSymbolRead_apply_val,
            show (⟨_, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) = m from Fin.ext hmod] at hs
          exact hs
        have h0 : hammingNorm y = 0 := hammingNorm_eq_zero.mpr (funext hy0)
        omega
    rw [TauCeti.bSymbolWeight_def, hammingNorm,
      Finset.eq_univ_iff_forall.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfull i⟩,
      Finset.card_univ, Fintype.card_fin]

/-- **Lemma 2.1 (`\label{hamming_b_rel}`)**: Full relationship between `hammingDist x y` and
`bSymbolDist b x y` for vectors in `Fin k → F` when `1 ≤ b ≤ k`. -/
theorem lemma_2_1 {b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) {F : Type*} [DecidableEq F]
    (x y : Fin k → F) :
    (0 < hammingDist x y → hammingDist x y ≤ k - (b - 1) →
      hammingDist x y + b - 1 ≤ TauCeti.bSymbolDist b x y ∧
        TauCeti.bSymbolDist b x y ≤ b * hammingDist x y) ∧
    (k - b + 1 < hammingDist x y → TauCeti.bSymbolDist b x y = k) ∧
    (hammingDist x y = 0 → TauCeti.bSymbolDist b x y = 0) := by
  refine ⟨fun h0 hle ↦ ?_, fun hgt ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← bSymbolWeight_diffIndicator, ← hammingNorm_diffIndicator]
    exact ⟨TauCeti.hammingNorm_add_sub_one_le_bSymbolWeight hb hbk
        (hammingNorm_diffIndicator x y ▸ h0) (hammingNorm_diffIndicator x y ▸ hle),
      TauCeti.bSymbolWeight_le_mul_hammingNorm b _⟩
  · rw [← bSymbolWeight_diffIndicator]
    exact bSymbolWeight_eq_card_of_hammingNorm_gt hb (hammingNorm_diffIndicator x y ▸ hgt)
  · have hxy : x = y := hammingDist_eq_zero.mp h0
    subst hxy
    exact TauCeti.bSymbolDist_self b x

/-- Monotonicity of `bSymbolDist b` in `b`. -/
theorem bSymbolDist_le_bSymbolDist_succ (b : ℕ) {k : ℕ} {F : Type*} [DecidableEq F]
    (x y : Fin k → F) : TauCeti.bSymbolDist b x y ≤ TauCeti.bSymbolDist (b + 1) x y := by
  rw [TauCeti.bSymbolDist_def, TauCeti.bSymbolDist_def, hammingDist, hammingDist]
  refine Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hne : TauCeti.bSymbolRead b k x i ≠ TauCeti.bSymbolRead b k y i :=
    (Finset.mem_filter.mp hi).2
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  refine Function.ne_iff.mpr ⟨j.castSucc, ?_⟩
  simpa only [TauCeti.bSymbolRead_apply, Fin.val_castSucc] using hj

/-- **Proposition 2.1 (`\label{b+1_and_b}`)**: If `0 < bSymbolDist b x y < k`, then
`bSymbolDist b x y + 1 ≤ bSymbolDist (b + 1) x y`. (Also `bSymbolDist (b + 1) x y = k` when
`bSymbolDist b x y = k`.) -/
theorem prop_2_1 {b k : ℕ} {F : Type*} [DecidableEq F] (x y : Fin k → F)
    (hlt : TauCeti.bSymbolDist b x y < k) (hpos : 0 < TauCeti.bSymbolDist b x y) :
    TauCeti.bSymbolDist b x y + 1 ≤ TauCeti.bSymbolDist (b + 1) x y := by
  by_cases hk0 : k = 0
  · subst hk0; omega
  have hne_pos : NeZero k := ⟨hk0⟩
  have hxy : x ≠ y := by
    intro h; subst h; simp at hpos
  have hdiff_ne : (Finset.univ.filter fun i : Fin k ↦
      TauCeti.bSymbolRead b k x i ≠ TauCeti.bSymbolRead b k y i).Nonempty := by
    rwa [← Finset.card_pos]
  have heq_ne : (Finset.univ.filter fun i : Fin k ↦
      TauCeti.bSymbolRead b k x i = TauCeti.bSymbolRead b k y i).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have huniv : (Finset.univ.filter fun i : Fin k ↦
        TauCeti.bSymbolRead b k x i ≠ TauCeti.bSymbolRead b k y i) = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro heq
      exact Finset.notMem_empty i (hem ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    rw [TauCeti.bSymbolDist_def, hammingDist, huniv, Finset.card_univ, Fintype.card_fin] at hlt
    omega
  -- Walk backward along cyclic shifts from some matching window `i₀` until the preceding
  -- window differs or `y` differs at `i₀ + b`: since `bSymbolRead b k x i ≠ bSymbolRead b k y i`
  -- for some `i`, shifting backward finds `j` equal at `b` and distinct at `b + 1`.
  have hex : ∃ j : Fin k,
      TauCeti.bSymbolRead b k x j = TauCeti.bSymbolRead b k y j ∧
      TauCeti.bSymbolRead (b + 1) k x j ≠ TauCeti.bSymbolRead (b + 1) k y j := by
    have hnot_all : ¬ ∀ i : Fin k,
        TauCeti.bSymbolRead b k x i = TauCeti.bSymbolRead b k y i →
          TauCeti.bSymbolRead b k x (TauCeti.cyclicShiftPerm k i) =
            TauCeti.bSymbolRead b k y (TauCeti.cyclicShiftPerm k i) := by
      intro hinv
      obtain ⟨i₀, hi₀⟩ := heq_ne
      have hi₀_eq := (Finset.mem_filter.mp hi₀).2
      have hpow : ∀ m : ℕ,
          TauCeti.bSymbolRead b k x (((TauCeti.cyclicShiftPerm k) ^ m) i₀) =
            TauCeti.bSymbolRead b k y (((TauCeti.cyclicShiftPerm k) ^ m) i₀) := by
        intro m
        induction m with
        | zero => simpa using hi₀_eq
        | succ m ih => simpa [pow_succ'] using hinv _ ih
      obtain ⟨i₁, hi₁⟩ := hdiff_ne
      have hi₁_ne := (Finset.mem_filter.mp hi₁).2
      let m := (i₁.1 + k - i₀.1) % k
      have hm_eq : ((TauCeti.cyclicShiftPerm k) ^ m) i₀ = i₁ := by
        refine Fin.ext ?_
        rw [cyclicShiftPerm_pow_apply_val, Nat.add_mod_mod,
          Nat.add_sub_of_le (by omega : i₀.1 ≤ i₁.1 + k), Nat.add_mod_right,
          Nat.mod_eq_of_lt i₁.2]
      exact hi₁_ne (hm_eq ▸ hpow m)
    push Not at hnot_all
    obtain ⟨j, hj_eq, hj_shift_ne⟩ := hnot_all
    refine ⟨j, hj_eq, fun hsucc ↦ hj_shift_ne (funext fun r ↦ ?_)⟩
    by_cases hr : r.1 + 1 < b
    · have h0 := congrFun hj_eq ⟨r.1 + 1, hr⟩
      have heq_r : ((TauCeti.cyclicShiftPerm k) ^ r.1) (TauCeti.cyclicShiftPerm k j) =
          ((TauCeti.cyclicShiftPerm k) ^ (r.1 + 1)) j := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ]
      simpa only [TauCeti.bSymbolRead_apply, heq_r] using h0
    · have hr_eq : r.1 + 1 = b := by have := r.2; omega
      have hlast := congrFun hsucc ⟨b, Nat.lt_succ_self b⟩
      have heq_r : ((TauCeti.cyclicShiftPerm k) ^ r.1) (TauCeti.cyclicShiftPerm k j) =
          ((TauCeti.cyclicShiftPerm k) ^ b) j := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, hr_eq]
      simpa only [TauCeti.bSymbolRead_apply, heq_r] using hlast
  obtain ⟨j, hj_eq, hj_ne⟩ := hex
  let S_b := Finset.univ.filter fun i : Fin k ↦
    TauCeti.bSymbolRead b k x i ≠ TauCeti.bSymbolRead b k y i
  let S_succ := Finset.univ.filter fun i : Fin k ↦
    TauCeti.bSymbolRead (b + 1) k x i ≠ TauCeti.bSymbolRead (b + 1) k y i
  have hsub : insert j S_b ⊆ S_succ := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ne⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨r, hr⟩ := Function.ne_iff.mp (Finset.mem_filter.mp hiS).2
      refine Function.ne_iff.mpr ⟨r.castSucc, ?_⟩
      simpa only [TauCeti.bSymbolRead_apply, Fin.val_castSucc] using hr
  have hj_not : j ∉ S_b := by simp [S_b, hj_eq]
  rw [TauCeti.bSymbolDist_def, TauCeti.bSymbolDist_def, hammingDist, hammingDist]
  calc S_b.card + 1 = (insert j S_b).card := (Finset.card_insert_of_notMem hj_not).symm
    _ ≤ S_succ.card := Finset.card_le_card hsub

/-- Saturation case for Proposition 2.1: if `bSymbolDist b x y = k`, then
`bSymbolDist (b + 1) x y = k`. -/
theorem bSymbolDist_succ_eq_of_eq_card {b k : ℕ} {F : Type*} [DecidableEq F] (x y : Fin k → F)
    (heq : TauCeti.bSymbolDist b x y = k) :
    TauCeti.bSymbolDist (b + 1) x y = k :=
  le_antisymm (TauCeti.bSymbolDist_le (b + 1) x y)
    (calc k = TauCeti.bSymbolDist b x y := heq.symm
      _ ≤ TauCeti.bSymbolDist (b + 1) x y := bSymbolDist_le_bSymbolDist_succ b x y)

end MetricRelations

/-! ### 2. Run-Partition Formula (Proposition 2.2) & Example 2.1 -/

section RunPartition

private lemma perm_pow_mul_inv_pow {α : Type*} (g : Equiv.Perm α) (m : ℕ) :
    g ^ m * g⁻¹ ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc g ^ (m + 1) * g⁻¹ ^ (m + 1)
        = (g ^ m * g) * (g⁻¹ * g⁻¹ ^ m) := by rw [pow_succ, pow_succ']
      _ = g ^ m * ((g * g⁻¹) * g⁻¹ ^ m) := by simp only [mul_assoc]
      _ = g ^ m * g⁻¹ ^ m := by rw [mul_inv_cancel, one_mul]
      _ = 1 := ih

private lemma perm_inv_pow_mul_pow {α : Type*} (g : Equiv.Perm α) (m : ℕ) :
    g⁻¹ ^ m * g ^ m = 1 := by
  simpa only [inv_inv] using perm_pow_mul_inv_pow g⁻¹ m

private lemma cyclicShiftPerm_inv_pow_cancel {k : ℕ} (m : ℕ) (r : Fin k) :
    ((TauCeti.cyclicShiftPerm k) ^ m) (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) = r := by
  simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
    Equiv.Perm.congr_fun (perm_pow_mul_inv_pow (TauCeti.cyclicShiftPerm k) m) r

private lemma cyclicShiftPerm_inv_pow_eq_of_mod {k : ℕ} [NeZero k] (r i₀ : Fin k) :
    ((TauCeti.cyclicShiftPerm k)⁻¹ ^ ((r.1 + k - i₀.1) % k)) r = i₀ := by
  let m := (r.1 + k - i₀.1) % k
  have hsh : ((TauCeti.cyclicShiftPerm k) ^ m) i₀ = r := by
    refine Fin.ext ?_
    rw [cyclicShiftPerm_pow_apply_val, Nat.add_mod_mod,
      Nat.add_sub_of_le (by omega : i₀.1 ≤ r.1 + k), Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
  have hid : (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) * ((TauCeti.cyclicShiftPerm k) ^ m)) i₀ = i₀ :=
    (Equiv.Perm.congr_fun (perm_inv_pow_mul_pow (TauCeti.cyclicShiftPerm k) m) i₀).trans
      (by simp)
  simpa only [Equiv.Perm.mul_apply, hsh] using hid

private lemma eq_shift_pow_sub_of_lt {k : ℕ} [NeZero k] (r : Fin k) {m j : ℕ} (hjm : j ≤ m)
    (_hm_lt : m < k) :
    ((TauCeti.cyclicShiftPerm k) ^ j) (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) =
      ((TauCeti.cyclicShiftPerm k)⁻¹ ^ (m - j)) r := by
  refine Fin.ext ?_
  have hL (p : ℕ) : ((((TauCeti.cyclicShiftPerm k)⁻¹ ^ p) r : Fin k) : ℕ) + p ≡ r.1 [MOD k] := by
    have hsh := cyclicShiftPerm_inv_pow_cancel p r
    rw [← congrArg Fin.val hsh, cyclicShiftPerm_pow_apply_val]
    exact (Nat.mod_modEq _ k).symm
  have h1 := hL m
  have h2 := hL (m - j)
  rw [cyclicShiftPerm_pow_apply_val]
  have hrhs : (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r : Fin k).1 + j + (m - j) =
      (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r : Fin k).1 + m := by omega
  have hmod1 : ((((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r : Fin k).1 + j) % k + (m - j) ≡
      r.1 [MOD k] := by
    calc ((((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r : Fin k).1 + j) % k + (m - j)
        ≡ (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r : Fin k).1 + j + (m - j) [MOD k] :=
          (Nat.mod_modEq _ k).add_right _
      _ ≡ (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r : Fin k).1 + m [MOD k] := by rw [hrhs]
      _ ≡ r.1 [MOD k] := h1
  have hcancel := Nat.ModEq.add_right_cancel' (m - j) (hmod1.trans h2.symm)
  rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos k)),
    Nat.mod_eq_of_lt ((((TauCeti.cyclicShiftPerm k)⁻¹ ^ (m - j)) r).2)] at hcancel
  exact hcancel

private lemma cyclicShift_inv_eq_of_lt {k : ℕ} [NeZero k] (r : Fin k) {m : ℕ} (hm_lt : m < k) :
    ((TauCeti.cyclicShiftPerm k) ^ (m + 1)) (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) =
      TauCeti.cyclicShiftPerm k r := by
  rw [pow_succ', Equiv.Perm.mul_apply,
    eq_shift_pow_sub_of_lt r le_rfl hm_lt, Nat.sub_self, pow_zero, Equiv.Perm.one_apply]

/-- Endpoints of maximal cyclically contiguous runs of equal coordinates `{i | x i = y i}`.
A coordinate `r` is the right endpoint of such a run iff `x r = y r` and
`x (cyclicShiftPerm k r) ≠ y (cyclicShiftPerm k r)`. -/
def cyclicZeroRunEndpoints {k : ℕ} {F : Type*} [DecidableEq F] (x y : Fin k → F) :
    Finset (Fin k) :=
  if hk0 : k = 0 then ∅ else
    let _ : NeZero k := ⟨hk0⟩
    Finset.univ.filter fun r : Fin k ↦
      x r = y r ∧ x (TauCeti.cyclicShiftPerm k r) ≠ y (TauCeti.cyclicShiftPerm k r)

@[simp]
lemma mem_cyclicZeroRunEndpoints {k : ℕ} [NeZero k] {F : Type*} [DecidableEq F]
    (x y : Fin k → F) (r : Fin k) :
    r ∈ cyclicZeroRunEndpoints x y ↔
      x r = y r ∧ x (TauCeti.cyclicShiftPerm k r) ≠ y (TauCeti.cyclicShiftPerm k r) := by
  simp [cyclicZeroRunEndpoints, NeZero.ne k]

private lemma exists_cyclicShift_inv_ne {k : ℕ} [NeZero k] {F : Type*}
    {x y : Fin k → F} (hxy : x ≠ y) (r : Fin k) :
    ∃ m : ℕ, x (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) ≠
      y (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
  refine ⟨(r.1 + k - i₀.1) % k, ?_⟩
  rw [cyclicShiftPerm_inv_pow_eq_of_mod]
  exact hi₀

private noncomputable def cyclicZeroRunLenAux {k : ℕ} [NeZero k] {F : Type*} [DecidableEq F]
    (x y : Fin k → F) (hxy : x ≠ y) (r : Fin k) : ℕ := by
  classical
  exact Nat.find (exists_cyclicShift_inv_ne hxy r)

/-- Number of equal-coordinate cyclic runs of `x, y : Fin k → F` with endpoints in
`cyclicZeroRunEndpoints`. When `0 < hammingDist x y`, each maximal cyclic block of `{i | x i = y i}`
has a unique right endpoint `r` where `x r = y r` and
`x (cyclicShiftPerm k r) ≠ y (cyclicShiftPerm k r)`, and backward run length
`cyclicZeroRunLengths x y r ∈ [1, k - hammingDist x y]`. -/
noncomputable def cyclicZeroRunLengths {k : ℕ} {F : Type*} [DecidableEq F]
    (x y : Fin k → F) (r : Fin k) : ℕ :=
  if hxy : x = y then k else
    if hk0 : k = 0 then 0 else
      let _ : NeZero k := ⟨hk0⟩
      cyclicZeroRunLenAux x y hxy r

private lemma cyclicZeroRunLenAux_pos {k : ℕ} [NeZero k] {F : Type*} [DecidableEq F]
    {x y : Fin k → F} (hxy : x ≠ y) {r : Fin k} (hr : r ∈ cyclicZeroRunEndpoints x y) :
    1 ≤ cyclicZeroRunLenAux x y hxy r := by
  classical
  have h0 : x (((TauCeti.cyclicShiftPerm k)⁻¹ ^ 0) r) =
      y (((TauCeti.cyclicShiftPerm k)⁻¹ ^ 0) r) := by
    simpa using ((mem_cyclicZeroRunEndpoints x y r).mp hr).1
  by_contra hlt
  push Not at hlt
  have hz : cyclicZeroRunLenAux x y hxy r = 0 := by omega
  have hspec := Nat.find_spec (exists_cyclicShift_inv_ne hxy r)
  change x (((TauCeti.cyclicShiftPerm k)⁻¹ ^ (cyclicZeroRunLenAux x y hxy r)) r) ≠
      y (((TauCeti.cyclicShiftPerm k)⁻¹ ^ (cyclicZeroRunLenAux x y hxy r)) r) at hspec
  rw [hz] at hspec
  exact hspec h0

private lemma cyclicZeroRunLenAux_le {k : ℕ} [NeZero k] {F : Type*} [DecidableEq F]
    {x y : Fin k → F} (hxy : x ≠ y) {r : Fin k} (_hr : r ∈ cyclicZeroRunEndpoints x y) :
    cyclicZeroRunLenAux x y hxy r < k := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
  let m := (r.1 + k - i₀.1) % k
  have hm_lt : m < k := Nat.mod_lt _ (NeZero.pos k)
  have hle : cyclicZeroRunLenAux x y hxy r ≤ m := by
    change Nat.find (exists_cyclicShift_inv_ne hxy r) ≤ m
    refine Nat.find_min' (exists_cyclicShift_inv_ne hxy r) ?_
    rw [show m = (r.1 + k - i₀.1) % k from rfl, cyclicShiftPerm_inv_pow_eq_of_mod]
    exact hi₀
  exact lt_of_le_of_lt hle hm_lt

private lemma cyclicZeroRunLenAux_lt_spec {k : ℕ} [NeZero k] {F : Type*} [DecidableEq F]
    {x y : Fin k → F} (hxy : x ≠ y) (r : Fin k) {m : ℕ} (hm : m < cyclicZeroRunLenAux x y hxy r) :
    x (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) = y (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) := by
  classical
  by_contra hne
  have hle : cyclicZeroRunLenAux x y hxy r ≤ m :=
    Nat.find_min' (exists_cyclicShift_inv_ne hxy r) hne
  omega

private lemma exists_unique_endpoint_of_eq {k : ℕ} [NeZero k] {F : Type*} [DecidableEq F]
    {x y : Fin k → F} (hxy : x ≠ y) {i : Fin k} (hi : x i = y i) :
    ∃ r ∈ cyclicZeroRunEndpoints x y, ∃ m < cyclicZeroRunLenAux x y hxy r,
      i = ((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r := by
  classical
  have hex_ne : ∃ d : ℕ, x (((TauCeti.cyclicShiftPerm k) ^ (d + 1)) i) ≠
      y (((TauCeti.cyclicShiftPerm k) ^ (d + 1)) i) := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
    have hij : i ≠ j₀ := fun h ↦ hj₀ (h ▸ hi)
    let t := (j₀.1 + k - i.1) % k
    have ht_pos : 0 < t := by
      by_contra h0
      have htz : t = 0 := by omega
      have hsh : ((TauCeti.cyclicShiftPerm k) ^ t) i = j₀ := by
        refine Fin.ext ?_
        rw [cyclicShiftPerm_pow_apply_val, Nat.add_mod_mod,
          Nat.add_sub_of_le (by omega : i.1 ≤ j₀.1 + k), Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
      have hij_eq : i = j₀ := by simpa [htz] using hsh
      exact hij hij_eq
    refine ⟨t - 1, ?_⟩
    rw [Nat.sub_add_cancel ht_pos]
    have hsh : ((TauCeti.cyclicShiftPerm k) ^ t) i = j₀ := by
      refine Fin.ext ?_
      rw [cyclicShiftPerm_pow_apply_val, Nat.add_mod_mod,
        Nat.add_sub_of_le (by omega : i.1 ≤ j₀.1 + k), Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
    simpa [hsh] using hj₀
  let m₀ := Nat.find hex_ne
  let r := ((TauCeti.cyclicShiftPerm k) ^ m₀) i
  have hr_eq : ∀ d ≤ m₀,
      x (((TauCeti.cyclicShiftPerm k) ^ d) i) = y (((TauCeti.cyclicShiftPerm k) ^ d) i) := by
    intro d hd
    cases d with
    | zero => simpa using hi
    | succ d =>
      by_contra hne
      exact absurd (Nat.find_min' hex_ne hne) (by omega)
  have hr_mem : r ∈ cyclicZeroRunEndpoints x y := by
    rw [mem_cyclicZeroRunEndpoints]
    refine ⟨hr_eq m₀ le_rfl, ?_⟩
    simpa only [r, ← Equiv.Perm.mul_apply, ← pow_succ'] using Nat.find_spec hex_ne
  have hm₀_lt_k : m₀ < k := by
    by_contra hge
    push Not at hge
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
    let t := (j₀.1 + k - i.1) % k
    have hsh : ((TauCeti.cyclicShiftPerm k) ^ t) i = j₀ := by
      refine Fin.ext ?_
      rw [cyclicShiftPerm_pow_apply_val, Nat.add_mod_mod,
        Nat.add_sub_of_le (by omega : i.1 ≤ j₀.1 + k), Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
    exact hj₀ (hsh ▸ hr_eq t ((Nat.mod_lt _ (NeZero.pos k)).le.trans hge))
  have hir : i = ((TauCeti.cyclicShiftPerm k)⁻¹ ^ m₀) r := by
    have h1 : ((TauCeti.cyclicShiftPerm k)⁻¹ ^ m₀) (((TauCeti.cyclicShiftPerm k) ^ m₀) i) = i := by
      exact (Equiv.Perm.congr_fun (perm_inv_pow_mul_pow _ m₀) i).trans (by simp)
    exact h1.symm
  have hm₀_lt_len : m₀ < cyclicZeroRunLenAux x y hxy r := by
    by_contra hge
    push Not at hge
    let L := cyclicZeroRunLenAux x y hxy r
    have hL_spec := Nat.find_spec (exists_cyclicShift_inv_ne hxy r)
    change x (((TauCeti.cyclicShiftPerm k)⁻¹ ^ L) r) ≠
      y (((TauCeti.cyclicShiftPerm k)⁻¹ ^ L) r) at hL_spec
    have hm₀_le_L : L ≤ m₀ := hge
    have hL_eq : ((TauCeti.cyclicShiftPerm k)⁻¹ ^ L) r =
        ((TauCeti.cyclicShiftPerm k) ^ (m₀ - L)) i := by
      have h1 : ((TauCeti.cyclicShiftPerm k) ^ (m₀ - L)) i =
          ((TauCeti.cyclicShiftPerm k) ^ (m₀ - L)) (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m₀) r) := by
        rw [← hir]
      rw [h1, eq_shift_pow_sub_of_lt r (Nat.sub_le m₀ L) hm₀_lt_k, Nat.sub_sub_self hm₀_le_L]
    rw [hL_eq] at hL_spec
    exact hL_spec (hr_eq (m₀ - L) (Nat.sub_le m₀ L))
  exact ⟨r, hr_mem, m₀, hm₀_lt_len, hir⟩

private lemma bSymbolDist_eq_run_partition {b k : ℕ} (hb : 1 ≤ b) (_hbk : b ≤ k)
    {F : Type*} [DecidableEq F] (x y : Fin k → F) (hd0 : 0 < hammingDist x y) :
    let E := cyclicZeroRunEndpoints x y
    let A := E.filter fun r ↦ b - 1 ≤ cyclicZeroRunLengths x y r
    TauCeti.bSymbolDist b x y =
      hammingDist x y + (b - 1) * A.card +
        ∑ r ∈ E \ A, cyclicZeroRunLengths x y r := by
  classical
  have hk0 : k ≠ 0 := by omega
  have hne_pos : NeZero k := ⟨hk0⟩
  have hxy : x ≠ y := hammingDist_pos.mp hd0
  intro E A
  have hlen_eq (r : Fin k) : cyclicZeroRunLengths x y r = cyclicZeroRunLenAux x y hxy r := by
    simp [cyclicZeroRunLengths, hxy, hk0]
  have hA_eq : A = E.filter fun r ↦ b - 1 ≤ cyclicZeroRunLenAux x y hxy r := by
    ext r; simp [A, hlen_eq]
  rw [hA_eq]
  simp_rw [hlen_eq]
  let S := Finset.univ.filter fun i : Fin k ↦
    TauCeti.bSymbolRead b k x i ≠ TauCeti.bSymbolRead b k y i
  let S_diff := Finset.univ.filter fun i : Fin k ↦ x i ≠ y i
  let S_eq := S.filter fun i : Fin k ↦ x i = y i
  have hS_split : S.card = S_diff.card + S_eq.card := by
    have hsub : S_diff ⊆ S := fun i hi ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_⟩
      have h0 := congrFun heq ⟨0, hb⟩
      simp only [TauCeti.bSymbolRead_apply, pow_zero, Equiv.Perm.one_apply] at h0
      exact (Finset.mem_filter.mp hi).2 h0
    have hpart : S = S_diff ∪ S_eq := by
      ext i
      simp only [Finset.mem_union, S_diff, S_eq, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hne
        by_cases hxyi : x i = y i
        · exact Or.inr ⟨hne, hxyi⟩
        · exact Or.inl hxyi
      · rintro (hxyi | ⟨hne, -⟩)
        · intro heq
          have h0 := congrFun heq ⟨0, hb⟩
          simp only [TauCeti.bSymbolRead_apply, pow_zero, Equiv.Perm.one_apply] at h0
          exact hxyi h0
        · exact hne
    have hdisj : Disjoint S_diff S_eq := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hdiff_eq : S_diff.card = hammingDist x y := rfl
  let Φ : (Σ r : E, Fin (min (cyclicZeroRunLenAux x y hxy r.1) (b - 1))) → Fin k :=
    fun ⟨r, m⟩ ↦ ((TauCeti.cyclicShiftPerm k)⁻¹ ^ m.1) r.1
  have hΦ_mem : ∀ p, Φ p ∈ S_eq := by
    rintro ⟨⟨r, hrE⟩, ⟨m, hm⟩⟩
    have hm_len : m < cyclicZeroRunLenAux x y hxy r := lt_of_lt_of_le hm (min_le_left _ _)
    have hm_b : m < b - 1 := lt_of_lt_of_le hm (min_le_right _ _)
    have hm_k : m < k := hm_len.trans (cyclicZeroRunLenAux_le hxy hrE)
    have hxy_at_i : x (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) =
        y (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) :=
      cyclicZeroRunLenAux_lt_spec hxy r hm_len
    have hread_ne : TauCeti.bSymbolRead b k x (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) ≠
        TauCeti.bSymbolRead b k y (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) := by
      intro heq
      have hwin := congrFun heq ⟨m + 1, by omega⟩
      simp only [TauCeti.bSymbolRead_apply] at hwin
      rw [cyclicShift_inv_eq_of_lt r hm_k] at hwin
      exact ((mem_cyclicZeroRunEndpoints x y r).mp hrE).2 hwin
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hread_ne⟩, hxy_at_i⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨r₁, hr₁⟩, ⟨m₁, hm₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨m₂, hm₂⟩⟩ heq
    have hm₁_len : m₁ < cyclicZeroRunLenAux x y hxy r₁ := lt_of_lt_of_le hm₁ (min_le_left _ _)
    have hm₂_len : m₂ < cyclicZeroRunLenAux x y hxy r₂ := lt_of_lt_of_le hm₂ (min_le_left _ _)
    have hm₁_k : m₁ < k := hm₁_len.trans (cyclicZeroRunLenAux_le hxy hr₁)
    have hm₂_k : m₂ < k := hm₂_len.trans (cyclicZeroRunLenAux_le hxy hr₂)
    have hstep (r₁ r₂ : Fin k) (_hr₁ : r₁ ∈ E) (hr₂ : r₂ ∈ E) (m₁ m₂ : ℕ)
        (hm₁_len : m₁ < cyclicZeroRunLenAux x y hxy r₁)
        (_hm₂_len : m₂ < cyclicZeroRunLenAux x y hxy r₂)
        (hm₁_k : m₁ < k) (hm₂_k : m₂ < k)
        (heq : ((TauCeti.cyclicShiftPerm k)⁻¹ ^ m₁) r₁ =
          ((TauCeti.cyclicShiftPerm k)⁻¹ ^ m₂) r₂) : m₁ ≤ m₂ := by
      by_contra hgt
      push Not at hgt
      have hsh1 : ((TauCeti.cyclicShiftPerm k) ^ (m₂ + 1))
          (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m₁) r₁) =
          ((TauCeti.cyclicShiftPerm k)⁻¹ ^ (m₁ - (m₂ + 1))) r₁ :=
        eq_shift_pow_sub_of_lt r₁ hgt hm₁_k
      have hsh2 : ((TauCeti.cyclicShiftPerm k) ^ (m₂ + 1))
          (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m₂) r₂) = TauCeti.cyclicShiftPerm k r₂ :=
        cyclicShift_inv_eq_of_lt r₂ hm₂_k
      have hpt : ((TauCeti.cyclicShiftPerm k)⁻¹ ^ (m₁ - (m₂ + 1))) r₁ =
          TauCeti.cyclicShiftPerm k r₂ := by
        rw [← hsh1, ← hsh2, heq]
      have heq_at : x (((TauCeti.cyclicShiftPerm k)⁻¹ ^ (m₁ - (m₂ + 1))) r₁) =
          y (((TauCeti.cyclicShiftPerm k)⁻¹ ^ (m₁ - (m₂ + 1))) r₁) :=
        cyclicZeroRunLenAux_lt_spec hxy r₁ (by omega)
      rw [hpt] at heq_at
      exact ((mem_cyclicZeroRunEndpoints x y r₂).mp hr₂).2 heq_at
    have hm_eq : m₁ = m₂ := le_antisymm
      (hstep r₁ r₂ hr₁ hr₂ m₁ m₂ hm₁_len hm₂_len hm₁_k hm₂_k heq)
      (hstep r₂ r₁ hr₂ hr₁ m₂ m₁ hm₂_len hm₁_len hm₂_k hm₁_k heq.symm)
    have hr_eq : r₁ = r₂ := by
      apply (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m₁) : Equiv.Perm (Fin k)).injective
      dsimp only [Φ] at heq
      rw [heq, hm_eq]
    subst hr_eq
    congr 1
    exact Fin.ext hm_eq
  have hΦ_surj : ∀ i ∈ S_eq, ∃ p, Φ p = i := by
    intro i hi
    have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
    have hi_eq : x i = y i := (Finset.mem_filter.mp hi).2
    have hread_ne : TauCeti.bSymbolRead b k x i ≠ TauCeti.bSymbolRead b k y i :=
      (Finset.mem_filter.mp hiS).2
    obtain ⟨r, hrE, m, hm_len, rfl⟩ := exists_unique_endpoint_of_eq hxy hi_eq
    have hm_k : m < k := hm_len.trans (cyclicZeroRunLenAux_le hxy hrE)
    have hm_b : m < b - 1 := by
      by_contra hge
      push Not at hge
      apply hread_ne
      ext j
      simp only [TauCeti.bSymbolRead_apply]
      have hjm : j.1 ≤ m := by omega
      rw [eq_shift_pow_sub_of_lt r hjm hm_k]
      exact cyclicZeroRunLenAux_lt_spec hxy r (by omega)
    exact ⟨⟨⟨r, hrE⟩, ⟨m, lt_min hm_len hm_b⟩⟩, rfl⟩
  have hS_eq_card : S_eq.card = ∑ r ∈ E, min (cyclicZeroRunLenAux x y hxy r) (b - 1) := by
    have hbij : S_eq.card =
        Fintype.card (Σ r : E, Fin (min (cyclicZeroRunLenAux x y hxy r.1) (b - 1))) := by
      symm
      rw [← Finset.card_univ]
      exact Finset.card_bij (fun p _ ↦ Φ p) (fun p _ ↦ hΦ_mem p)
        (fun p₁ _ p₂ _ h ↦ hΦ_inj h) (fun i hi ↦ by
          obtain ⟨p, hp⟩ := hΦ_surj i hi
          exact ⟨p, Finset.mem_univ _, hp⟩)
    rw [hbij, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    rw [← Finset.sum_attach E (fun r ↦ min (cyclicZeroRunLenAux x y hxy r) (b - 1))]
    rfl
  have hsum_split : ∑ r ∈ E, min (cyclicZeroRunLenAux x y hxy r) (b - 1) =
      (b - 1) * (E.filter fun r ↦ b - 1 ≤ cyclicZeroRunLenAux x y hxy r).card +
        ∑ r ∈ E \ E.filter (fun r ↦ b - 1 ≤ cyclicZeroRunLenAux x y hxy r),
          cyclicZeroRunLenAux x y hxy r := by
    let B := E.filter fun r ↦ b - 1 ≤ cyclicZeroRunLenAux x y hxy r
    have hB_sub : B ⊆ E := Finset.filter_subset _ E
    rw [← Finset.sum_sdiff hB_sub]
    have hB_sum : ∑ r ∈ B, min (cyclicZeroRunLenAux x y hxy r) (b - 1) = (b - 1) * B.card := by
      calc ∑ r ∈ B, min (cyclicZeroRunLenAux x y hxy r) (b - 1)
          = ∑ _r ∈ B, (b - 1) := Finset.sum_congr rfl fun r hr ↦
              min_eq_right (Finset.mem_filter.mp hr).2
        _ = (b - 1) * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hC_sum : ∑ r ∈ E \ B, min (cyclicZeroRunLenAux x y hxy r) (b - 1) =
        ∑ r ∈ E \ B, cyclicZeroRunLenAux x y hxy r := by
      refine Finset.sum_congr rfl fun r hr ↦ min_eq_left ?_
      have hrE := (Finset.mem_sdiff.mp hr).1
      have hrB := (Finset.mem_sdiff.mp hr).2
      simp only [B, Finset.mem_filter, not_and, not_le] at hrB
      exact (hrB hrE).le
    rw [hB_sum, hC_sum, add_comm]
  change S.card = _
  rw [hS_split, hdiff_eq, hS_eq_card, hsum_split, add_assoc]

/-- **Proposition 2.2**: For any two vectors `x, y : Fin k → F` satisfying `0 < hammingDist x y`
(with `1 ≤ b ≤ k`), letting `E = cyclicZeroRunEndpoints x y` index the maximal cyclic contiguous
runs of `{i | x i = y i}` and `A ⊆ E` be the subcollection of runs of length at least `b - 1`, we
have
`bSymbolDist b x y = hammingDist x y + (b - 1) * A.card + ∑ r ∈ E \ A, cyclicZeroRunLengths x y r`.
-/
theorem prop_2_2 {b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) {F : Type*} [DecidableEq F]
    (x y : Fin k → F) (hd0 : 0 < hammingDist x y) :
    let E := cyclicZeroRunEndpoints x y
    let A := E.filter fun r ↦ b - 1 ≤ cyclicZeroRunLengths x y r
    TauCeti.bSymbolDist b x y =
      hammingDist x y + (b - 1) * A.card + ∑ r ∈ E \ A, cyclicZeroRunLengths x y r :=
  bSymbolDist_eq_run_partition hb hbk x y hd0

lemma cyclicZeroRunLengths_pos {k : ℕ} [NeZero k] {F : Type*} [DecidableEq F]
    {x y : Fin k → F} (hxy : x ≠ y) {r : Fin k} (hr : r ∈ cyclicZeroRunEndpoints x y) :
    1 ≤ cyclicZeroRunLengths x y r := by
  simpa [cyclicZeroRunLengths, hxy, NeZero.ne k] using cyclicZeroRunLenAux_pos hxy hr

lemma cyclicZeroRunLengths_lt {k : ℕ} [NeZero k] {F : Type*} [DecidableEq F]
    {x y : Fin k → F} (hxy : x ≠ y) {r : Fin k} (hr : r ∈ cyclicZeroRunEndpoints x y) :
    cyclicZeroRunLengths x y r < k := by
  simpa [cyclicZeroRunLengths, hxy, NeZero.ne k] using cyclicZeroRunLenAux_le hxy hr

lemma cyclicZeroRunLengths_spec_ne {k : ℕ} [NeZero k] {F : Type*} [DecidableEq F]
    {x y : Fin k → F} (hxy : x ≠ y) (r : Fin k) :
    x (((TauCeti.cyclicShiftPerm k)⁻¹ ^ cyclicZeroRunLengths x y r) r) ≠
      y (((TauCeti.cyclicShiftPerm k)⁻¹ ^ cyclicZeroRunLengths x y r) r) := by
  classical
  have hlen : cyclicZeroRunLengths x y r = cyclicZeroRunLenAux x y hxy r := by
    simp [cyclicZeroRunLengths, hxy, NeZero.ne k]
  rw [hlen]
  exact Nat.find_spec (exists_cyclicShift_inv_ne hxy r)

lemma cyclicZeroRunLengths_spec_eq {k : ℕ} [NeZero k] {F : Type*} [DecidableEq F]
    {x y : Fin k → F} (hxy : x ≠ y) (r : Fin k) {m : ℕ}
    (hm : m < cyclicZeroRunLengths x y r) :
    x (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) = y (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) := by
  classical
  have hlen : cyclicZeroRunLengths x y r = cyclicZeroRunLenAux x y hxy r := by
    simp [cyclicZeroRunLengths, hxy, NeZero.ne k]
  rw [hlen] at hm
  exact cyclicZeroRunLenAux_lt_spec hxy r hm

lemma cyclicZeroRunLengths_eq_of_spec {k : ℕ} [NeZero k] {F : Type*} [DecidableEq F]
    {x y : Fin k → F} (hxy : x ≠ y) (r : Fin k) (c : ℕ)
    (hc_ne : x (((TauCeti.cyclicShiftPerm k)⁻¹ ^ c) r) ≠
      y (((TauCeti.cyclicShiftPerm k)⁻¹ ^ c) r))
    (hc_lt : ∀ m < c,
      x (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r) = y (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m) r)) :
    cyclicZeroRunLengths x y r = c := by
  classical
  have hlen : cyclicZeroRunLengths x y r = cyclicZeroRunLenAux x y hxy r := by
    simp [cyclicZeroRunLengths, hxy, NeZero.ne k]
  rw [hlen]
  exact (Nat.find_eq_iff (exists_cyclicShift_inv_ne hxy r)).mpr
    ⟨hc_ne, fun m hm ↦ not_not.mpr (hc_lt m hm)⟩

lemma sum_cyclicZeroRunLengths_eq_card_sub_hammingDist {k : ℕ} [NeZero k] {F : Type*}
    [DecidableEq F] {x y : Fin k → F} (hxy : x ≠ y) :
    ∑ r ∈ cyclicZeroRunEndpoints x y, cyclicZeroRunLengths x y r = k - hammingDist x y := by
  classical
  let E := cyclicZeroRunEndpoints x y
  let Z := Finset.univ.filter fun i : Fin k ↦ x i = y i
  have hlen_eq (r : Fin k) : cyclicZeroRunLengths x y r = cyclicZeroRunLenAux x y hxy r := by
    simp [cyclicZeroRunLengths, hxy, NeZero.ne k]
  let Φ : (Σ r : E, Fin (cyclicZeroRunLenAux x y hxy r.1)) → Fin k :=
    fun ⟨r, m⟩ ↦ ((TauCeti.cyclicShiftPerm k)⁻¹ ^ m.1) r.1
  have hΦ_mem : ∀ p, Φ p ∈ Z := fun ⟨⟨r, _⟩, ⟨m, hm⟩⟩ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, cyclicZeroRunLenAux_lt_spec hxy r hm⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨r₁, hr₁⟩, ⟨m₁, hm₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨m₂, hm₂⟩⟩ heq
    have hm₁_k : m₁ < k := hm₁.trans (cyclicZeroRunLenAux_le hxy hr₁)
    have hm₂_k : m₂ < k := hm₂.trans (cyclicZeroRunLenAux_le hxy hr₂)
    have hstep (r₁ r₂ : Fin k) (_hr₁ : r₁ ∈ E) (hr₂ : r₂ ∈ E) (m₁ m₂ : ℕ)
        (hm₁_len : m₁ < cyclicZeroRunLenAux x y hxy r₁)
        (_hm₂_len : m₂ < cyclicZeroRunLenAux x y hxy r₂)
        (hm₁_k : m₁ < k) (hm₂_k : m₂ < k)
        (heq : ((TauCeti.cyclicShiftPerm k)⁻¹ ^ m₁) r₁ =
          ((TauCeti.cyclicShiftPerm k)⁻¹ ^ m₂) r₂) : m₁ ≤ m₂ := by
      by_contra hgt
      push Not at hgt
      have hsh1 : ((TauCeti.cyclicShiftPerm k) ^ (m₂ + 1))
          (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m₁) r₁) =
          ((TauCeti.cyclicShiftPerm k)⁻¹ ^ (m₁ - (m₂ + 1))) r₁ :=
        eq_shift_pow_sub_of_lt r₁ hgt hm₁_k
      have hsh2 : ((TauCeti.cyclicShiftPerm k) ^ (m₂ + 1))
          (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m₂) r₂) = TauCeti.cyclicShiftPerm k r₂ :=
        cyclicShift_inv_eq_of_lt r₂ hm₂_k
      have hpt : ((TauCeti.cyclicShiftPerm k)⁻¹ ^ (m₁ - (m₂ + 1))) r₁ =
          TauCeti.cyclicShiftPerm k r₂ := by
        rw [← hsh1, ← hsh2, heq]
      have heq_at := cyclicZeroRunLenAux_lt_spec hxy r₁ (by omega : m₁ - (m₂ + 1) < _)
      rw [hpt] at heq_at
      exact ((mem_cyclicZeroRunEndpoints x y r₂).mp hr₂).2 heq_at
    have hm_eq : m₁ = m₂ := le_antisymm
      (hstep r₁ r₂ hr₁ hr₂ m₁ m₂ hm₁ hm₂ hm₁_k hm₂_k heq)
      (hstep r₂ r₁ hr₂ hr₁ m₂ m₁ hm₂ hm₁ hm₂_k hm₁_k heq.symm)
    have hr_eq : r₁ = r₂ := by
      apply (((TauCeti.cyclicShiftPerm k)⁻¹ ^ m₁) : Equiv.Perm (Fin k)).injective
      dsimp only [Φ] at heq
      rw [heq, hm_eq]
    subst hr_eq
    congr 1
    exact Fin.ext hm_eq
  have hΦ_surj : ∀ i ∈ Z, ∃ p, Φ p = i := by
    intro i hi
    obtain ⟨r, hrE, m, hm, rfl⟩ := exists_unique_endpoint_of_eq hxy (Finset.mem_filter.mp hi).2
    exact ⟨⟨⟨r, hrE⟩, ⟨m, hm⟩⟩, rfl⟩
  have hbij : Z.card = Fintype.card (Σ r : E, Fin (cyclicZeroRunLenAux x y hxy r.1)) := by
    symm
    rw [← Finset.card_univ]
    exact Finset.card_bij (fun p _ ↦ Φ p) (fun p _ ↦ hΦ_mem p)
      (fun p₁ _ p₂ _ h ↦ hΦ_inj h) (fun i hi ↦ by
        obtain ⟨p, hp⟩ := hΦ_surj i hi
        exact ⟨p, Finset.mem_univ _, hp⟩)
  have hZ_add : Z.card + hammingDist x y = k := by
    have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun i : Fin k ↦ x i = y i)
    simpa [Z, hammingDist, Fintype.card_fin] using hs
  have hsum : ∑ r ∈ E, cyclicZeroRunLengths x y r = Z.card := by
    simp_rw [hlen_eq]
    rw [hbij, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_attach E (fun r ↦ cyclicZeroRunLenAux x y hxy r)).symm
  change ∑ r ∈ E, cyclicZeroRunLengths x y r = k - hammingDist x y
  rw [hsum]
  omega

/-- **Example 2.1**: Let `k = 11, b = 3`, `x = ![1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0]`, and `y = 0` over
`Fin 2`. Then `hammingDist x y = 4`, `A.card = 1` (the run of length `5 ≥ 2` at positions `6..10`),
`∑ r ∈ E \ A, len r = 2` (two length-`1` runs at positions `1` and `3`), and
`bSymbolDist 3 x y = 8`. -/
theorem example_2_1 :
    let x : Fin 11 → Fin 2 := ![1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0]
    let y : Fin 11 → Fin 2 := 0
    let E := cyclicZeroRunEndpoints x y
    let A := E.filter fun r ↦ 3 - 1 ≤ cyclicZeroRunLengths x y r
    hammingDist x y = 4 ∧
      TauCeti.bSymbolDist 3 x y = 8 ∧
      E.card = 3 ∧
      A.card = 1 ∧
      (∑ r ∈ E \ A, cyclicZeroRunLengths x y r) = 2 := by
  intro x y E A
  have hxy : x ≠ y := fun h ↦ by have := congrFun h 0; revert this; decide
  have hE : E = {1, 3, 10} := by decide
  have hlen1 : cyclicZeroRunLengths x y 1 = 1 :=
    cyclicZeroRunLengths_eq_of_spec hxy 1 1 (by decide) (by decide)
  have hlen3 : cyclicZeroRunLengths x y 3 = 1 :=
    cyclicZeroRunLengths_eq_of_spec hxy 3 1 (by decide) (by decide)
  have hlen10 : cyclicZeroRunLengths x y 10 = 5 :=
    cyclicZeroRunLengths_eq_of_spec hxy 10 5 (by decide) (by decide)
  have hA : A = {10} := by
    ext r
    simp only [A, hE, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases (by decide +revert : r = 1 ∨ r = 3 ∨ r = 10 ∨ (r ≠ 1 ∧ r ≠ 3 ∧ r ≠ 10)) with
      rfl | rfl | rfl | ⟨hn1, hn3, hn10⟩
    · simp [hlen1]
    · simp [hlen3]
    · simp [hlen10]
    · simp [hn1, hn3, hn10]
  have hsdiff : E \ A = {1, 3} := by
    rw [hE, hA]; decide
  have hsum : ∑ r ∈ E \ A, cyclicZeroRunLengths x y r = 2 := by
    rw [hsdiff, Finset.sum_pair (by decide : (1 : Fin 11) ≠ 3), hlen1, hlen3]
  exact ⟨by decide, by decide, by rw [hE]; decide, by rw [hA]; decide, hsum⟩

end RunPartition

/-! ### 3. Sphere-Packing Bound (Lemma 2.4) and $b$-Symbol Singleton Bound -/

section ClassicalBSymbolBounds

/-- **Lemma 2.4 (`\label{sphere_packing}`)**: For any $q$-ary $b$-symbol code
`C : Finset (Fin k → F)` (`Fintype.card F = q`) correcting `t` $b$-symbol errors (i.e. pairwise
$b$-symbol distance at least `2 * t + 1` between distinct codewords), we have
`C.card * bSymbolBallVolume b q k t ≤ q ^ k`. -/
theorem lemma_2_4 {b k t q : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = q) {C : Finset (Fin k → F)}
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * t + 1 ≤ TauCeti.bSymbolDist b x y) :
    C.card * TauCeti.bSymbolBallVolume b q k t ≤ q ^ k := by
  by_cases hne : C.Nonempty
  · have hdisj : (C : Set (Fin k → F)).PairwiseDisjoint (fun c ↦ TauCeti.bSymbolBall b c t) := by
      intro c₁ hc₁ c₂ hc₂ hne_c
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rw [TauCeti.mem_bSymbolBall] at hy₁
      rw [TauCeti.mem_bSymbolBall, TauCeti.bSymbolDist_comm] at hy₂
      have htri := TauCeti.bSymbolDist_triangle b c₁ y c₂
      have hd := hdist c₁ hc₁ c₂ hc₂ hne_c
      omega
    have hunion_card : (C.biUnion fun c ↦ TauCeti.bSymbolBall b c t).card =
        C.card * TauCeti.bSymbolBallVolume b q k t := by
      rw [Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ h ↦ hdisj hc₁ hc₂ h)]
      calc ∑ c ∈ C, (TauCeti.bSymbolBall b c t).card
          = ∑ _c ∈ C, TauCeti.bSymbolBallVolume b q k t :=
            Finset.sum_congr rfl fun c _ ↦ TauCeti.card_bSymbolBall_eq b q hq c t
        _ = C.card * TauCeti.bSymbolBallVolume b q k t := by
            rw [Finset.sum_const, smul_eq_mul]
    have hsub : (C.biUnion fun c ↦ TauCeti.bSymbolBall b c t).card ≤
        (Finset.univ : Finset (Fin k → F)).card :=
      Finset.card_le_univ _
    rw [hunion_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hq] at hsub
    exact hsub
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

/-- **$b$-symbol Singleton bound** (Ding–Zhang–Ge 2018, cited in Section 4, Lemma 4.4 proof):
for `1 ≤ b ≤ k`, `b ≤ d`, and any nontrivial code `C : Set (Fin k → F)` (`Fintype.card F = q`)
with `d ≤ bSymbolMinDist b C`, we have `Nat.card C ≤ q ^ (k - d + b)`. -/
theorem bSymbol_singleton_bound {b k d q : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) (hbd : b ≤ d)
    {F : Type*} [Fintype F] [DecidableEq F] (hq : Fintype.card F = q)
    {C : Set (Fin k → F)} (hC : C.Nontrivial) (hd : d ≤ TauCeti.bSymbolMinDist b C) :
    Nat.card C ≤ q ^ (k - d + b) := by
  classical
  have hdk_le : d ≤ k := by
    obtain ⟨x, hx, y, hy, hne⟩ := hC
    exact (hd.trans (TauCeti.bSymbolMinDist_le hx hy hne)).trans (TauCeti.bSymbolDist_le b x y)
  let drop : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 < d - b
  have hdrop_card : drop.card ≤ d - b := by
    have hmap : drop ⊆ (Finset.univ : Finset (Fin (d - b))).image
        fun j : Fin (d - b) ↦ ⟨j.1, by have := j.2; omega⟩ := by
      intro i hi
      exact Finset.mem_image.mpr ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _,
        Fin.ext rfl⟩
    exact (Finset.card_le_card hmap).trans (Finset.card_image_le.trans (by simp))
  let keep : Set (Fin k) := {i : Fin k | d - b ≤ i.1}
  have hinj : Function.Injective (fun x : C ↦ fun i : keep ↦ x.1 i) := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    by_contra hne
    have hxy_val : x ≠ y := fun h ↦ hne (Subtype.ext h)
    have hdist_ge : d ≤ TauCeti.bSymbolDist b x y :=
      hd.trans (TauCeti.bSymbolMinDist_le hx hy hxy_val)
    have heq_keep : ∀ i : Fin k, d - b ≤ i.1 → x i = y i := fun i hi ↦
      congrFun hxy ⟨i, hi⟩
    have hne_pos : NeZero k := ⟨by omega⟩
    let B₁ : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ k - (b - 1) ≤ j.1
    let B₂ : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ j.1 < d - b
    have hsub : (Finset.univ.filter fun j : Fin k ↦
        TauCeti.bSymbolRead b k x j ≠ TauCeti.bSymbolRead b k y j) ⊆ B₁ ∪ B₂ := by
      intro j hj
      have hj_ne := (Finset.mem_filter.mp hj).2
      obtain ⟨s, hs⟩ := Function.ne_iff.mp hj_ne
      rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val] at hs
      have hlt_drop : (j.1 + s.1) % k < d - b := by
        by_contra hge
        push Not at hge
        exact hs (heq_keep _ hge)
      by_cases hwrap : j.1 + s.1 < k
      · rw [Nat.mod_eq_of_lt hwrap] at hlt_drop
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := s.2; omega⟩)
    have hB1 : B₁.card ≤ b - 1 := by
      have hmap : B₁ ⊆ (Finset.univ : Finset (Fin (b - 1))).image
          fun t : Fin (b - 1) ↦ ⟨k - (b - 1) + t.1, by have := t.2; omega⟩ := by
        intro j hj
        have hj1 := (Finset.mem_filter.mp hj).2
        have hj2 := j.2
        exact Finset.mem_image.mpr
          ⟨⟨j.1 - (k - (b - 1)), by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
      exact (Finset.card_le_card hmap).trans (Finset.card_image_le.trans (by simp))
    have hB2 : B₂.card ≤ d - b := hdrop_card
    have hle : TauCeti.bSymbolDist b x y ≤ (d - b) + (b - 1) := by
      rw [TauCeti.bSymbolDist_def, hammingDist]
      calc (Finset.univ.filter fun j : Fin k ↦
              TauCeti.bSymbolRead b k x j ≠ TauCeti.bSymbolRead b k y j).card
          ≤ (B₁ ∪ B₂).card := Finset.card_le_card hsub
        _ ≤ B₁.card + B₂.card := Finset.card_union_le B₁ B₂
        _ ≤ (b - 1) + (d - b) := Nat.add_le_add hB1 hB2
        _ = (d - b) + (b - 1) := Nat.add_comm _ _
    omega
  have hcard_le : Nat.card C ≤ Nat.card (keep → F) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective _ hinj
  have hkeep_card : Fintype.card keep = k - (d - b) := by
    classical
    have hfilter : (Finset.univ.filter fun i : Fin k ↦ d - b ≤ i.1).card = k - (d - b) := by
      have hbij : (Finset.univ : Finset (Fin (k - (d - b)))).card =
          (Finset.univ.filter fun i : Fin k ↦ d - b ≤ i.1).card := by
        refine Finset.card_bij
          (fun t _ ↦ ⟨(d - b) + t.1, by have := t.2; omega⟩)
          (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩)
          (fun t₁ _ t₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          (fun i hi ↦ ⟨⟨i.1 - (d - b), by have := (Finset.mem_filter.mp hi).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by
              have := (Finset.mem_filter.mp hi).2; simp; omega)⟩)
      rw [← hbij, Finset.card_univ, Fintype.card_fin]
    simpa [keep, Fintype.card_subtype] using hfilter
  calc Nat.card C ≤ Nat.card (keep → F) := hcard_le
    _ = Fintype.card (keep → F) := Nat.card_eq_fintype_card
    _ = q ^ (k - (d - b)) := by rw [Fintype.card_fun, hkeep_card, hq]
    _ = q ^ (k - d + b) := by congr 1; omega

end ClassicalBSymbolBounds

/-! ### 4. Irregular-Distance Codes (Definition 2.4 & Section 3.2) -/

section IrregularCodes

/-- **Definition 2.4 (`\cite{premlal2024function}`, Hamming)**: A finite indexed family
`p : Fin M → Fin r → F` is a `B`-irregular Hamming distance code (`B`-code) of length `r` for
`B : Matrix (Fin M) (Fin M) ℕ` iff `B i j ≤ hammingDist (p i) (p j)` for all `i ≠ j`. -/
def IsIrregularDistCode {M r : ℕ} {F : Type*} [DecidableEq F]
    (B : Matrix (Fin M) (Fin M) ℕ) (p : Fin M → Fin r → F) : Prop :=
  ∀ i j : Fin M, i ≠ j → B i j ≤ hammingDist (p i) (p j)

@[simp, grind =]
theorem isIrregularDistCode_iff {M r : ℕ} {F : Type*} [DecidableEq F]
    (B : Matrix (Fin M) (Fin M) ℕ) (p : Fin M → Fin r → F) :
    IsIrregularDistCode B p ↔ ∀ i j : Fin M, i ≠ j → B i j ≤ hammingDist (p i) (p j) :=
  Iff.rfl

/-- **Section 3.2 Definition (`B_b`-code)**: `p : Fin M → Fin r → F` is a `B`-irregular
$b$-symbol distance code (`B_b`-code) of length `r` iff `B i j ≤ bSymbolDist b (p i) (p j)` for
all `i ≠ j`. -/
def IsIrregularBSymbolCode (b : ℕ) {M r : ℕ} {F : Type*} [DecidableEq F]
    (B : Matrix (Fin M) (Fin M) ℕ) (p : Fin M → Fin r → F) : Prop :=
  ∀ i j : Fin M, i ≠ j → B i j ≤ TauCeti.bSymbolDist b (p i) (p j)

@[simp, grind =]
theorem isIrregularBSymbolCode_iff (b : ℕ) {M r : ℕ} {F : Type*} [DecidableEq F]
    (B : Matrix (Fin M) (Fin M) ℕ) (p : Fin M → Fin r → F) :
    IsIrregularBSymbolCode b B p ↔
      ∀ i j : Fin M, i ≠ j → B i j ≤ TauCeti.bSymbolDist b (p i) (p j) :=
  Iff.rfl

/-- All-off-diagonal `D` matrix of order `M` with `0` on the diagonal (for `N_H(M, D)` and
`N_b(M, D)`). -/
def constOffDiagMatrix (M D : ℕ) : Matrix (Fin M) (Fin M) ℕ :=
  Matrix.of fun i j ↦ if i = j then 0 else D

@[simp, grind =]
theorem constOffDiagMatrix_apply (M D : ℕ) (i j : Fin M) :
    constOffDiagMatrix M D i j = if i = j then 0 else D := by
  simp [constOffDiagMatrix]

/-- Smallest nonnegative length `r` for which a `B`-irregular Hamming distance code over `F`
exists (`N_H(B)`). -/
noncomputable def minIrregularHammingLength (F : Type*) [DecidableEq F]
    {M : ℕ} (B : Matrix (Fin M) (Fin M) ℕ) : ℕ :=
  sInf {r : ℕ | ∃ p : Fin M → Fin r → F, IsIrregularDistCode B p}

/-- Smallest nonnegative length `r` for which a `B`-irregular $b$-symbol distance code over `F`
exists (`N_b(B)`). -/
noncomputable def minIrregularBSymbolLength (F : Type*) [DecidableEq F] (b : ℕ)
    {M : ℕ} (B : Matrix (Fin M) (Fin M) ℕ) : ℕ :=
  sInf {r : ℕ | ∃ p : Fin M → Fin r → F, IsIrregularBSymbolCode b B p}

theorem exists_isIrregularDistCode_of_ne_zero {F : Type*} [DecidableEq F]
    (hF : Nontrivial F) {M : ℕ} (B : Matrix (Fin M) (Fin M) ℕ) :
    ({r : ℕ | ∃ p : Fin M → Fin r → F, IsIrregularDistCode B p}).Nonempty := by
  classical
  obtain ⟨a, c, hac⟩ := hF
  let D := (Finset.univ : Finset (Fin M × Fin M)).sup fun ij ↦ B ij.1 ij.2
  refine ⟨M * D, fun i t ↦ if i.1 * D ≤ t.1 ∧ t.1 < (i.1 + 1) * D then a else c, fun i j hij ↦ ?_⟩
  have hB : B i j ≤ D := Finset.le_sup (f := fun ij : Fin M × Fin M ↦ B ij.1 ij.2)
    (Finset.mem_univ (i, j))
  let f : Fin D → Fin (M * D) := fun u ↦ ⟨i.1 * D + u.1, by
    have hi : i.1 + 1 ≤ M := i.2
    have hmul : (i.1 + 1) * D ≤ M * D := Nat.mul_le_mul_right D hi
    have hu : i.1 * D + u.1 < i.1 * D + D := Nat.add_lt_add_left u.2 _
    rw [← Nat.succ_mul] at hu
    exact lt_of_lt_of_le hu hmul⟩
  have hf_inj : Function.Injective f := fun u₁ u₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
  let W : Finset (Fin (M * D)) := (Finset.univ : Finset (Fin D)).image f
  have hW_card : W.card = D := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hsub : W ⊆ Finset.univ.filter fun t : Fin (M * D) ↦
      (if i.1 * D ≤ t.1 ∧ t.1 < (i.1 + 1) * D then a else c) ≠
        (if j.1 * D ≤ t.1 ∧ t.1 < (j.1 + 1) * D then a else c) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨u, -, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hi1 : i.1 * D ≤ i.1 * D + u.1 ∧ i.1 * D + u.1 < (i.1 + 1) * D := by
      have hu : u.1 < D := u.2
      rw [Nat.add_mul, one_mul]
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hu _⟩
    have hj1 : ¬ (j.1 * D ≤ i.1 * D + u.1 ∧ i.1 * D + u.1 < (j.1 + 1) * D) := by
      intro ⟨h1, h2⟩
      have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      rcases lt_or_gt_of_ne hij_val with hlt | hgt
      · have : (i.1 + 1) * D ≤ j.1 * D := Nat.mul_le_mul_right D hlt
        omega
      · have : (j.1 + 1) * D ≤ i.1 * D := Nat.mul_le_mul_right D hgt
        omega
    simp [f, hi1, hj1, hac]
  have hcard : D ≤ hammingDist
      (fun t : Fin (M * D) ↦ if i.1 * D ≤ t.1 ∧ t.1 < (i.1 + 1) * D then a else c)
      (fun t : Fin (M * D) ↦ if j.1 * D ≤ t.1 ∧ t.1 < (j.1 + 1) * D then a else c) := by
    rw [hammingDist]
    calc D = W.card := hW_card.symm
      _ ≤ _ := Finset.card_le_card hsub
  exact hB.trans hcard

theorem exists_isIrregularBSymbolCode_of_nontrivial {F : Type*} [DecidableEq F]
    (hF : Nontrivial F) {b : ℕ} (hb : 1 ≤ b) {M : ℕ} (B : Matrix (Fin M) (Fin M) ℕ) :
    ({r : ℕ | ∃ p : Fin M → Fin r → F, IsIrregularBSymbolCode b B p}).Nonempty := by
  obtain ⟨r, p, hp⟩ := exists_isIrregularDistCode_of_ne_zero hF B
  refine ⟨r, p, fun i j hij ↦ ?_⟩
  have hmono : ∀ n, 1 ≤ n → hammingDist (p i) (p j) ≤ TauCeti.bSymbolDist n (p i) (p j) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    induction m with
    | zero => rw [TauCeti.bSymbolDist_one]
    | succ m ih => exact (ih (Nat.succ_pos _)).trans (bSymbolDist_le_bSymbolDist_succ (m + 1) _ _)
  exact (hp i j hij).trans (hmono b hb)

theorem exists_isIrregularBSymbolCode_minIrregularBSymbolLength {F : Type*} [DecidableEq F]
    (hF : Nontrivial F) {b : ℕ} (hb : 1 ≤ b) {M : ℕ} (B : Matrix (Fin M) (Fin M) ℕ) :
    ∃ p : Fin M → Fin (minIrregularBSymbolLength F b B) → F, IsIrregularBSymbolCode b B p :=
  Nat.sInf_mem (exists_isIrregularBSymbolCode_of_nontrivial hF hb B)

theorem minIrregularBSymbolLength_le {F : Type*} [DecidableEq F] {b M r : ℕ}
    {B : Matrix (Fin M) (Fin M) ℕ} {p : Fin M → Fin r → F} (hp : IsIrregularBSymbolCode b B p) :
    minIrregularBSymbolLength F b B ≤ r :=
  Nat.sInf_le ⟨p, hp⟩

theorem minIrregularDistLength_le {F : Type*} [DecidableEq F] {M r : ℕ}
    {B : Matrix (Fin M) (Fin M) ℕ} {p : Fin M → Fin r → F} (hp : IsIrregularDistCode B p) :
    minIrregularHammingLength F B ≤ r :=
  Nat.sInf_le ⟨p, hp⟩

theorem exists_isIrregularDistCode_minIrregularHammingLength {F : Type*} [DecidableEq F]
    (hF : Nontrivial F) {M : ℕ} (B : Matrix (Fin M) (Fin M) ℕ) :
    ∃ p : Fin M → Fin (minIrregularHammingLength F B) → F, IsIrregularDistCode B p :=
  Nat.sInf_mem (exists_isIrregularDistCode_of_ne_zero hF B)

theorem minIrregularBSymbolLength_mono {F : Type*} [DecidableEq F] (hF : Nontrivial F)
    {b : ℕ} (hb : 1 ≤ b) {M : ℕ} {B₁ B₂ : Matrix (Fin M) (Fin M) ℕ}
    (hle : ∀ i j : Fin M, i ≠ j → B₁ i j ≤ B₂ i j) :
    minIrregularBSymbolLength F b B₁ ≤ minIrregularBSymbolLength F b B₂ := by
  obtain ⟨p, hp⟩ := exists_isIrregularBSymbolCode_minIrregularBSymbolLength hF hb B₂
  exact minIrregularBSymbolLength_le fun i j hij ↦ (hle i j hij).trans (hp i j hij)

theorem minIrregularBSymbolLength_reindex {F : Type*} [DecidableEq F] (hF : Nontrivial F)
    {b : ℕ} (hb : 1 ≤ b) {M M' : ℕ} (σ : Fin M → Fin M') (hσ : Function.Injective σ)
    (B : Matrix (Fin M') (Fin M') ℕ) :
    minIrregularBSymbolLength F b (Matrix.of fun i j ↦ B (σ i) (σ j)) ≤
      minIrregularBSymbolLength F b B := by
  obtain ⟨p, hp⟩ := exists_isIrregularBSymbolCode_minIrregularBSymbolLength hF hb B
  exact minIrregularBSymbolLength_le fun i j hij ↦ hp (σ i) (σ j) (hσ.ne hij)

end IrregularCodes

end Papers.arxiv_2503_12894
