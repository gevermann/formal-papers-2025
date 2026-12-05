module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyanendra K. Verma, Nupur Patanker, Abhay
   Kumar Singh, "Code size constraints in b-symbol read channels: A bound analysis",
   arXiv:2504.10088, https://arxiv.org/abs/2504.10088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BSymbol
public import PaperLib.InformationTheory.Coding.JohnsonElias

/-!
# Preliminaries for Code Size Constraints in $b$-Symbol Read Channels (`arXiv:2504.10088`, §2)

Formalization of Section 2 (`\label{pre}`, lines 158–215) of Verma, Patanker, and Singh,
*Code Size Constraints in $b$-symbol Read Channels: A Bound Analysis* (`arXiv:2504.10088`), built on
the foundations in `PaperLib.InformationTheory.Coding.BSymbol` and
`PaperLib.InformationTheory.Coding.JohnsonElias`:

1. **Finite-field ambient word spaces and $b$-symbol metric API**: ambient spaces `Fin n → F`
   over a finite field `F` (whose cardinality `q = Fintype.card F` is automatically a prime power
   with `2 ≤ q`), the linear $b$-symbol read map `TauCeti.bSymbolRead b n`, weight
   `TauCeti.bSymbolWeight`, distance `TauCeti.bSymbolDist`, scalar invariance of $b$-symbol weight,
   and minimum $b$-symbol distance `TauCeti.bSymbolMinDist` (including its minimum-nonzero-weight
   characterization for linear codes).
2. **$b = 1$ reduction to the Hamming metric**: exact identifications of $1$-symbol spheres, balls,
   volumes, and extremal code sizes `maxBSymbolCodeCard 1 q n d = maxHammingCodeCard q n d` and
   `maxBSymbolConstWeightCodeCard 1 q n d w = maxHammingConstWeightCodeCard q n d w`.
3. **Ding–Zhang–Ge comparison bounds**: the codeword weight bounds
   `hammingNorm y + b - 1 ≤ bSymbolWeight b y ≤ b * hammingNorm y` whenever
   `0 < hammingNorm y ≤ n - (b - 1)` and the corresponding minimum-distance bounds
   `C.hammingMinDist + b - 1 ≤ bSymbolMinDist b C ≤ b * C.hammingMinDist`.
4. **Liu–Pan $b$-symbol Singleton bound**: for every linear code `C : LinearCode F (Fin n)` and
   `b : ℕ`, `bSymbolMinDist b (C : Set (Fin n → F)) ≤ min (n - Module.finrank F C + b) n`
   (and `Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) ≤ n + b`).
5. **Center independence and extremal code sizes**: center independence of $b$-symbol spheres and
   balls over `F`, universal upper bounds and attainment over `F` for `A_b(n, d, q)` and
   `A_b(n, d, w, q)`, and concrete `[Nontrivial]` witnesses on `ZMod 2`.

## Main declarations

* `Papers.arxiv_2504_10088.card_field_isPrimePow`,
  `Papers.arxiv_2504_10088.two_le_card_field`,
  `Papers.arxiv_2504_10088.bSymbolRead_eq_zero_iff`,
  `Papers.arxiv_2504_10088.bSymbolReadLinearMap_injective`,
  `Papers.arxiv_2504_10088.bSymbolWeight_smul_of_ne_zero`,
  `Papers.arxiv_2504_10088.bSymbolMinDist_eq_sInf_bSymbolWeight`,
  `Papers.arxiv_2504_10088.exists_bSymbolWeight_eq_bSymbolMinDist`,
  `Papers.arxiv_2504_10088.bSymbolMinDist_le_bSymbolWeight`,
  `Papers.arxiv_2504_10088.le_bSymbolMinDist_iff_bSymbolWeight`.
* `bSymbolSphere_one`, `bSymbolBall_one`, `bSymbolSphereVolume_one`, `bSymbolBallVolume_one`,
  `maxBSymbolCodeCard_one_eq_maxHammingCodeCard`,
  `maxBSymbolConstWeightCodeCard_one_eq_maxHammingConstWeightCodeCard`.
* `Papers.arxiv_2504_10088.hammingNorm_add_sub_one_le_bSymbolWeight_le`,
  `Papers.arxiv_2504_10088.bSymbolDist_le_mul_hammingDist`,
  `Papers.arxiv_2504_10088.hammingMinDist_add_sub_one_le_bSymbolMinDist_le`.
* `Papers.arxiv_2504_10088.bSymbolMinDist_le_min_sub_finrank_add`,
  `Papers.arxiv_2504_10088.finrank_add_bSymbolMinDist_le_add`.
* `Papers.arxiv_2504_10088.card_bSymbolBall_eq_volume`,
  `Papers.arxiv_2504_10088.card_bSymbolSphere_eq_volume`,
  `Papers.arxiv_2504_10088.card_bSymbolBall_eq_card_bSymbolBall`,
  `Papers.arxiv_2504_10088.card_bSymbolSphere_eq_card_bSymbolSphere`.
* `Papers.arxiv_2504_10088.card_le_maxBSymbolCodeCard_over_field`,
  `Papers.arxiv_2504_10088.card_le_maxBSymbolCodeCard_of_minDist`,
  `Papers.arxiv_2504_10088.card_le_maxBSymbolConstWeightCodeCard_over_field`,
  `Papers.arxiv_2504_10088.card_le_maxBSymbolConstWeightCodeCard_of_minDist`,
  `Papers.arxiv_2504_10088.exists_bSymbolCode_card_eq_over_field`,
  `Papers.arxiv_2504_10088.exists_bSymbolCode_minDist_card_eq_over_field`,
  `Papers.arxiv_2504_10088.exists_bSymbolConstWeightCode_card_eq_over_field`.
* `Papers.arxiv_2504_10088.bSymbolCode_four_two_zmod_two_mds_witness`,
  `Papers.arxiv_2504_10088.bSymbolCode_four_two_zmod_two_lower_witness`,
  `Papers.arxiv_2504_10088.bSymbolCode_four_one_zmod_two_small_dim_witness`,
  `Papers.arxiv_2504_10088.maxBSymbolCodeCard_two_card_zmod_two_four_four`,
  `Papers.arxiv_2504_10088.maxBSymbolConstWeightCodeCard_two_card_zmod_two_four_four_four`.

## Source correspondence

`Nupur_trial.tex` (Section 2, `\label{pre}`, lines 158–215):
* Lines 160–173 (finite field $\mathbb{F}_q$, read map $\pi$, $w_b$, $d_b$, $d_b(C)$, $b = 1$
  reduction): `card_field_isPrimePow`, `two_le_card_field`, `bSymbolRead_eq_zero_iff`,
  `bSymbolReadLinearMap_injective`, `bSymbolWeight_smul_of_ne_zero`,
  `bSymbolMinDist_eq_sInf_bSymbolWeight`, `exists_bSymbolWeight_eq_bSymbolMinDist`,
  `bSymbolMinDist_le_bSymbolWeight`, `le_bSymbolMinDist_iff_bSymbolWeight`.
* Line 176 (Ding–Zhang–Ge Proposition 2.2): `hammingNorm_add_sub_one_le_bSymbolWeight_le`,
  `hammingMinDist_add_sub_one_le_bSymbolMinDist_le`.
* Line 187 (Liu–Pan $b$-symbol Singleton bound): `bSymbolMinDist_le_min_sub_finrank_add`,
  `finrank_add_bSymbolMinDist_le_add`.
* Lines 189–192 ($b$-balls, $b$-spheres, center independence): `card_bSymbolBall_eq_volume`,
  `card_bSymbolSphere_eq_volume`, `card_bSymbolBall_eq_card_bSymbolBall`,
  `card_bSymbolSphere_eq_card_bSymbolSphere`, `bSymbolSphere_one`, `bSymbolBall_one`,
  `bSymbolSphereVolume_one`, `bSymbolBallVolume_one`.
* Lines 209–214 (extremal code sizes $A_b(n, d, q)$, $A_b(n, d, w, q)$, $b = 1$ reduction):
  `maxBSymbolCodeCard_one_eq_maxHammingCodeCard`,
  `maxBSymbolConstWeightCodeCard_one_eq_maxHammingConstWeightCodeCard`,
  `card_le_maxBSymbolCodeCard_over_field`, `card_le_maxBSymbolCodeCard_of_minDist`,
  `card_le_maxBSymbolConstWeightCodeCard_over_field`,
  `card_le_maxBSymbolConstWeightCodeCard_of_minDist`,
  `exists_bSymbolCode_card_eq_over_field`, `exists_bSymbolCode_minDist_card_eq_over_field`,
  `exists_bSymbolConstWeightCode_card_eq_over_field`.

-/

@[expose] public section

namespace Papers.arxiv_2504_10088

open TauCeti

/-! ### 1. Finite-field word spaces, $b$-symbol read map, weight, and minimum distance -/

section FieldAndBasic

/-- The cardinality `Fintype.card F` of any finite field `F` is a prime power. -/
theorem card_field_isPrimePow (F : Type*) [Field F] [Fintype F] :
    IsPrimePow (Fintype.card F) :=
  FiniteField.isPrimePow_card F

/-- Every finite field `F` has at least `2` elements. -/
theorem two_le_card_field (F : Type*) [Field F] [Fintype F] :
    2 ≤ Fintype.card F :=
  Fintype.one_lt_card

/-- For `1 ≤ b`, the $b$-symbol read map sends a word `y : Fin n → F` to `0` iff `y = 0`. -/
@[simp]
theorem bSymbolRead_eq_zero_iff {b n : ℕ} (hb : 1 ≤ b) {F : Type*} [Zero F] {y : Fin n → F} :
    bSymbolRead b n y = 0 ↔ y = 0 := by
  rw [← bSymbolRead_zero b n (α := F)]
  exact (bSymbolRead_injective hb n F).eq_iff

/-- Over any field `F`, the linear $b$-symbol read map `bSymbolReadLinearMap b n F F` is
injective whenever `1 ≤ b`. -/
theorem bSymbolReadLinearMap_injective {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (F : Type*) [Field F] :
    Function.Injective (bSymbolReadLinearMap b n F F) :=
  bSymbolRead_injective hb n F

/-- Scaling by a nonzero scalar preserves $b$-symbol weight over a division ring. -/
@[simp]
theorem bSymbolWeight_smul_of_ne_zero (b : ℕ) {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    {c : F} (hc : c ≠ 0) (y : Fin n → F) :
    bSymbolWeight b (c • y) = bSymbolWeight b y := by
  refine le_antisymm (bSymbolWeight_smul_le b c y) ?_
  calc
    bSymbolWeight b y = bSymbolWeight b (c⁻¹ • (c • y)) := by rw [inv_smul_smul₀ hc]
    _ ≤ bSymbolWeight b (c • y) := bSymbolWeight_smul_le b c⁻¹ (c • y)

/-- For a linear code `C : LinearCode F (Fin n)`, `bSymbolMinDist b (C : Set (Fin n → F))` equals
the least $b$-symbol weight of a nonzero codeword in `C` (`0` when `C = ⊥`). -/
theorem bSymbolMinDist_eq_sInf_bSymbolWeight (b : ℕ) {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (C : LinearCode F (Fin n)) :
    bSymbolMinDist b (C : Set (Fin n → F)) =
      sInf {d | ∃ x ∈ C, x ≠ 0 ∧ bSymbolWeight b x = d} := by
  rw [bSymbolMinDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x - y, C.sub_mem hx hy, sub_ne_zero.mpr hxy,
      (bSymbolDist_eq_bSymbolWeight_sub b x y).symm⟩
  · rintro ⟨x, hx, hx0, rfl⟩
    exact ⟨x, hx, 0, C.zero_mem, hx0, bSymbolDist_zero_right b x⟩

/-- Every nonzero linear code `C : LinearCode F (Fin n)` attains its minimum $b$-symbol distance
at some nonzero codeword `x ∈ C`. -/
theorem exists_bSymbolWeight_eq_bSymbolMinDist (b : ℕ) {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧ bSymbolWeight b x = bSymbolMinDist b (C : Set (Fin n → F)) := by
  rw [bSymbolMinDist_eq_sInf_bSymbolWeight]
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  exact Nat.sInf_mem (s := {d | ∃ x ∈ C, x ≠ 0 ∧ bSymbolWeight b x = d}) ⟨_, x, hx, hx0, rfl⟩

/-- The minimum $b$-symbol distance of a linear code is bounded above by the $b$-symbol weight of
any nonzero codeword. -/
theorem bSymbolMinDist_le_bSymbolWeight (b : ℕ) {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    {C : LinearCode F (Fin n)} {x : Fin n → F} (hx : x ∈ C) (hx0 : x ≠ 0) :
    bSymbolMinDist b (C : Set (Fin n → F)) ≤ bSymbolWeight b x := by
  simpa only [bSymbolDist_zero_right] using bSymbolMinDist_le hx C.zero_mem hx0

/-- Weight characterization of lower bounds on `bSymbolMinDist` for a nonzero linear code. -/
theorem le_bSymbolMinDist_iff_bSymbolWeight (b : ℕ) {n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ bSymbolMinDist b (C : Set (Fin n → F)) ↔ ∀ x ∈ C, x ≠ 0 → d ≤ bSymbolWeight b x := by
  refine ⟨fun hd x hx hx0 ↦ hd.trans (bSymbolMinDist_le_bSymbolWeight b hx hx0), fun hd ↦ ?_⟩
  obtain ⟨x, hx, hx0, hwt⟩ := exists_bSymbolWeight_eq_bSymbolMinDist b hC
  exact hwt ▸ hd x hx hx0

end FieldAndBasic

/-! ### 2. Reduction to the Hamming metric at `b = 1` -/

section OneSymbolReduction

/-- At `b = 1`, the $1$-symbol sphere `bSymbolSphere 1 a r` coincides with `hammingSphere a r`. -/
@[simp]
theorem bSymbolSphere_one {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (a : Fin n → α) (r : ℕ) :
    bSymbolSphere 1 a r = hammingSphere a r := by
  ext y
  simp

/-- At `b = 1`, the closed $1$-symbol ball `bSymbolBall 1 a r` coincides with `hammingBall a r`. -/
@[simp]
theorem bSymbolBall_one {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (a : Fin n → α) (r : ℕ) :
    bSymbolBall 1 a r = hammingBall a r := by
  ext y
  simp

/-- For `1 ≤ q`, the $1$-symbol sphere volume equals `hammingSphereVolume q n r`. -/
theorem bSymbolSphereVolume_one {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    bSymbolSphereVolume 1 q n r = hammingSphereVolume q n r := by
  have : NeZero q := ⟨by omega⟩
  have h := card_bSymbolSphere 1 (0 : Fin n → Fin q) r
  simp only [Fintype.card_fin] at h
  rw [← h, bSymbolSphere_one, card_hammingSphere]
  simp

/-- For `1 ≤ q`, the closed $1$-symbol ball volume equals `hammingBallVolume q n r`. -/
theorem bSymbolBallVolume_one {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    bSymbolBallVolume 1 q n r = hammingBallVolume q n r := by
  have : NeZero q := ⟨by omega⟩
  have h := card_bSymbolBall 1 (0 : Fin n → Fin q) r
  simp only [Fintype.card_fin] at h
  rw [← h, bSymbolBall_one, card_hammingBall]
  simp

/-- At `b = 1`, the extremal $1$-symbol code size `A_1(n, d, q)` coincides with the extremal
Hamming code size `A_H(n, d, q)`. -/
@[simp]
theorem maxBSymbolCodeCard_one_eq_maxHammingCodeCard (q n d : ℕ) :
    maxBSymbolCodeCard 1 q n d = maxHammingCodeCard q n d := by
  classical
  rw [maxBSymbolCodeCard_def, maxHammingCodeCard_eq_sup_nonempty]
  congr 1
  ext C
  simp

/-- At `b = 1`, the extremal constant-$1$-symbol-weight code size `A_1(n, d, w, q)` coincides with
the extremal constant-Hamming-weight code size `A_H(n, d, w, q)`. -/
@[simp]
theorem maxBSymbolConstWeightCodeCard_one_eq_maxHammingConstWeightCodeCard (q n d w : ℕ) :
    maxBSymbolConstWeightCodeCard 1 q n d w = maxHammingConstWeightCodeCard q n d w := by
  classical
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [maxBSymbolConstWeightCodeCard_zero_alphabet, maxHammingConstWeightCodeCard_zero_alphabet]
  · have : NeZero q := ⟨Nat.ne_of_gt hq⟩
    rw [maxBSymbolConstWeightCodeCard_def, maxHammingConstWeightCodeCard_def]
    congr 1
    ext C
    simp

end OneSymbolReduction

/-! ### 3. Ding–Zhang–Ge bounds relating Hamming and $b$-symbol metrics -/

section DingZhangGeBounds

private lemma bSymbolDist_eq_bSymbolWeight_indicator {b n : ℕ} {α : Type*} [DecidableEq α]
    (x y : Fin n → α) :
    bSymbolDist b x y =
      bSymbolWeight b (fun i : Fin n ↦ if x i = y i then (0 : ZMod 2) else 1) := by
  rw [bSymbolDist_def, bSymbolWeight_def, hammingDist, hammingNorm]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  refine not_congr ⟨fun hxy ↦ ?_, fun hz ↦ ?_⟩
  · ext j
    have hij := congrFun hxy j
    simp only [bSymbolRead_apply] at hij
    simp only [bSymbolRead_apply, Pi.zero_apply, hij, ↓reduceIte]
  · ext j
    have hij := congrFun hz j
    simp only [bSymbolRead_apply, Pi.zero_apply] at hij
    simp only [bSymbolRead_apply]
    by_contra hne
    simp [hne] at hij

private lemma hammingDist_eq_hammingNorm_indicator {n : ℕ} {α : Type*} [DecidableEq α]
    (x y : Fin n → α) :
    hammingDist x y =
      hammingNorm (fun i : Fin n ↦ if x i = y i then (0 : ZMod 2) else 1) := by
  rw [hammingDist, hammingNorm]
  congr 1
  ext i
  by_cases hi : x i = y i <;> simp [hi]

private lemma bSymbolWeight_eq_card_of_sub_lt_hammingNorm {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    {α : Type*} [Zero α] [DecidableEq α] {y : Fin n → α}
    (hgt : n - (b - 1) < hammingNorm y) :
    bSymbolWeight b y = n := by
  have hne_pos : NeZero n := ⟨by omega⟩
  have hfull : ∀ i : Fin n, bSymbolRead b n y i ≠ 0 := by
    intro i hzero
    let f : Fin b → Fin n := fun j ↦ ⟨(i.1 + j.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hj
      have hv := congrArg Fin.val hj
      dsimp only [f] at hv
      have hmod : Nat.ModEq n (i.1 + j₁.1) (i.1 + j₂.1) := hv
      have hc := Nat.ModEq.add_left_cancel' i.1 hmod
      have h1 : j₁.1 < n := j₁.2.trans_le hbn
      have h2 : j₂.1 < n := j₂.2.trans_le hbn
      change j₁.1 % n = j₂.1 % n at hc
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hc
      exact Fin.ext hc
    let S : Finset (Fin n) := Finset.univ.image f
    have hS_card : S.card = b := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hsub : Finset.univ.filter (fun k : Fin n ↦ y k ≠ 0) ⊆ Finset.univ \ S := by
      intro k hk
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun hkS ↦ ?_⟩
      rcases Finset.mem_image.mp hkS with ⟨j, -, rfl⟩
      have hj0 := congrFun hzero j
      rw [bSymbolRead_apply_val] at hj0
      exact (Finset.mem_filter.mp hk).2 hj0
    have hle : hammingNorm y ≤ n - b := by
      calc
        hammingNorm y ≤ (Finset.univ \ S).card := Finset.card_le_card hsub
        _ = n - b := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hS_card]
    omega
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ bSymbolRead b n y i ≠ 0) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfull i⟩
  rw [bSymbolWeight_def, hammingNorm, hfilt, Finset.card_univ, Fintype.card_fin]

/-- **Ding–Zhang–Ge weight comparison**: for `1 ≤ b ≤ n` and any word `y : Fin n → F` with
`0 < hammingNorm y ≤ n - (b - 1)`,
`hammingNorm y + b - 1 ≤ bSymbolWeight b y ≤ b * hammingNorm y`. -/
theorem hammingNorm_add_sub_one_le_bSymbolWeight_le {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    {F : Type*} [Zero F] [DecidableEq F] {y : Fin n → F} (hy0 : 0 < hammingNorm y)
    (hyle : hammingNorm y ≤ n - (b - 1)) :
    hammingNorm y + b - 1 ≤ bSymbolWeight b y ∧ bSymbolWeight b y ≤ b * hammingNorm y :=
  ⟨hammingNorm_add_sub_one_le_bSymbolWeight hb hbn hy0 hyle, bSymbolWeight_le_mul_hammingNorm b y⟩

/-- Upper bound on $b$-symbol distance in terms of Hamming distance:
`bSymbolDist b x y ≤ b * hammingDist x y`. -/
theorem bSymbolDist_le_mul_hammingDist (b : ℕ) {n : ℕ} {F : Type*} [DecidableEq F]
    (x y : Fin n → F) :
    bSymbolDist b x y ≤ b * hammingDist x y := by
  rw [bSymbolDist_eq_bSymbolWeight_indicator, hammingDist_eq_hammingNorm_indicator]
  exact bSymbolWeight_le_mul_hammingNorm b _

/-- **Ding–Zhang–Ge minimum-distance comparison**: for any nontrivial code `C : Set (Fin n → F)`
with `1 ≤ b ≤ n` and `C.hammingMinDist ≤ n - (b - 1)`,
`C.hammingMinDist + b - 1 ≤ bSymbolMinDist b C ≤ b * C.hammingMinDist`. -/
theorem hammingMinDist_add_sub_one_le_bSymbolMinDist_le {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    {F : Type*} [DecidableEq F] {C : Set (Fin n → F)} (hC : C.Nontrivial)
    (hd : C.hammingMinDist ≤ n - (b - 1)) :
    C.hammingMinDist + b - 1 ≤ bSymbolMinDist b C ∧ bSymbolMinDist b C ≤ b * C.hammingMinDist := by
  refine ⟨?_, ?_⟩
  · refine (le_bSymbolMinDist_iff hC).mpr fun u hu v hv huv ↦ ?_
    let z : Fin n → ZMod 2 := fun i ↦ if u i = v i then 0 else 1
    have hzd : hammingNorm z = hammingDist u v := (hammingDist_eq_hammingNorm_indicator u v).symm
    have hzw : bSymbolWeight b z = bSymbolDist b u v :=
      (bSymbolDist_eq_bSymbolWeight_indicator u v).symm
    have hz0 : 0 < hammingNorm z := by
      rw [hzd]
      exact hammingDist_pos.mpr huv
    have hmin_le : C.hammingMinDist ≤ hammingNorm z := by
      rw [hzd]
      exact Set.hammingMinDist_le hu hv huv
    rw [← hzw]
    by_cases hle : hammingNorm z ≤ n - (b - 1)
    · have hlb := hammingNorm_add_sub_one_le_bSymbolWeight hb hbn hz0 hle
      omega
    · push Not at hle
      have hfull := bSymbolWeight_eq_card_of_sub_lt_hammingNorm hb hbn hle
      omega
  · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
    calc
      bSymbolMinDist b C ≤ bSymbolDist b x y := bSymbolMinDist_le hx hy hxy
      _ ≤ b * hammingDist x y := bSymbolDist_le_mul_hammingDist b x y
      _ = b * C.hammingMinDist := by rw [hdist]

end DingZhangGeBounds

/-! ### 4. The $b$-symbol Singleton bound for linear codes (`Nupur_trial.tex:187`) -/

section SingletonBound

private lemma bSymbolMinDist_zero_eq_zero {n : ℕ} {α : Type*} [DecidableEq α]
    (C : Set (Fin n → α)) : bSymbolMinDist 0 C = 0 := by
  rcases C.subsingleton_or_nontrivial with hC | ⟨x, hx, y, hy, hxy⟩
  · exact bSymbolMinDist_eq_zero_of_subsingleton hC
  · have hread : bSymbolRead 0 n x = bSymbolRead 0 n y := by
      ext i j
      exact Fin.elim0 j
    have hdist0 : bSymbolDist 0 x y = 0 := by
      rw [bSymbolDist_def, hread, hammingDist_self]
    exact Nat.eq_zero_of_le_zero ((bSymbolMinDist_le hx hy hxy).trans_eq hdist0)

/-- **Liu–Pan $b$-symbol Singleton bound**: for any `b : ℕ` and any linear code
`C : LinearCode F (Fin n)`,
`bSymbolMinDist b (C : Set (Fin n → F)) ≤ min (n - Module.finrank F C + b) n`. -/
theorem bSymbolMinDist_le_min_sub_finrank_add (b : ℕ) {n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (C : LinearCode F (Fin n)) :
    bSymbolMinDist b (C : Set (Fin n → F)) ≤ min (n - Module.finrank F C + b) n := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [bSymbolMinDist_zero_eq_zero]
    exact Nat.zero_le _
  refine le_min ?_ (bSymbolMinDist_le_card b (C : Set (Fin n → F)))
  set k : ℕ := Module.finrank F C
  have hk_le : k ≤ n := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le C
  by_cases hkb : k < b
  · have hle : n ≤ n - k + b := by omega
    exact (bSymbolMinDist_le_card b (C : Set (Fin n → F))).trans hle
  · push Not at hkb
    have hne_pos : NeZero n := ⟨by omega⟩
    let proj : C →ₗ[F] (Fin (k - 1) → F) :=
      { toFun := fun c j ↦ (c : Fin n → F) ⟨j.1, by omega⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hnot_inj : ¬ Function.Injective proj := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
      change k ≤ k - 1 at hle
      omega
    have hker : ∃ c : C, c ≠ 0 ∧ proj c = 0 := by
      by_contra hno
      push Not at hno
      exact hnot_inj ((injective_iff_map_eq_zero proj).mpr fun c hc ↦
        by_contra fun hne ↦ hno c hne hc)
    obtain ⟨⟨c, hcC⟩, hc_ne, hproj⟩ := hker
    have hc0 : c ≠ 0 := fun h ↦ hc_ne (Subtype.ext h)
    have hvan : ∀ i : Fin n, i.1 < k - 1 → c i = 0 := fun i hi ↦ by
      have hi' := congrFun hproj ⟨i.1, hi⟩
      simpa only [proj, LinearMap.coe_mk, AddHom.coe_mk, Fin.eta, Pi.zero_apply] using hi'
    let Z : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k - b
    have hZ_card : Z.card = k - b := by
      rw [← Fintype.card_fin (k - b), ← Finset.card_univ]
      refine Finset.card_bij (fun (i : Fin n) hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ :
          Fin (k - b))) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro _ _ _ _ h
        exact Fin.ext (congrArg (Fin.val : Fin (k - b) → ℕ) h)
      · intro j _
        refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    have hZ_zero : ∀ i ∈ Z, bSymbolRead b n c i = 0 := by
      intro i hi
      have hik : i.1 < k - b := (Finset.mem_filter.mp hi).2
      ext j
      rw [bSymbolRead_apply_val]
      have hlt_kb : i.1 + j.1 < k - 1 := by omega
      have hlt_n : i.1 + j.1 < n := by omega
      have hmod : (i.1 + j.1) % n = i.1 + j.1 := Nat.mod_eq_of_lt hlt_n
      exact hvan ⟨(i.1 + j.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
        (by dsimp only; rw [hmod]; exact hlt_kb)
    have hsub : (Finset.univ.filter fun i : Fin n ↦ bSymbolRead b n c i ≠ 0) ⊆ Finset.univ \ Z := by
      intro i hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiZ ↦ ?_⟩
      exact (Finset.mem_filter.mp hi).2 (hZ_zero i hiZ)
    have hwt : bSymbolWeight b c ≤ n - k + b := by
      calc
        bSymbolWeight b c ≤ (Finset.univ \ Z).card := Finset.card_le_card hsub
        _ = n - (k - b) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hZ_card]
        _ = n - k + b := by omega
    exact (bSymbolMinDist_le_bSymbolWeight b hcC hc0).trans hwt

/-- Additive form of the Liu–Pan $b$-symbol Singleton bound: for any `b : ℕ` and any linear code
`C : LinearCode F (Fin n)`, `Module.finrank F C + bSymbolMinDist b C ≤ n + b`. -/
theorem finrank_add_bSymbolMinDist_le_add (b : ℕ) {n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (C : LinearCode F (Fin n)) :
    Module.finrank F C + bSymbolMinDist b (C : Set (Fin n → F)) ≤ n + b := by
  have hle : Module.finrank F C ≤ n := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le C
  have hs := (bSymbolMinDist_le_min_sub_finrank_add b C).trans (min_le_left _ _)
  omega

end SingletonBound

/-! ### 5. Center independence of $b$-symbol spheres and balls (`Nupur_trial.tex:189–192`) -/

section CenterIndependence

/-- **Center independence of closed $b$-symbol balls**: over any finite alphabet `F`, the closed
$b$-symbol ball of radius `r` centered at `a : Fin n → F` has cardinality
`bSymbolBallVolume b (Fintype.card F) n r`. -/
theorem card_bSymbolBall_eq_volume (b : ℕ) {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (a : Fin n → F) (r : ℕ) :
    (bSymbolBall b a r).card = bSymbolBallVolume b (Fintype.card F) n r :=
  card_bSymbolBall b a r

/-- **Center independence of $b$-symbol spheres**: over any finite alphabet `F`, the $b$-symbol
sphere of radius `r` centered at `a : Fin n → F` has cardinality
`bSymbolSphereVolume b (Fintype.card F) n r`. -/
theorem card_bSymbolSphere_eq_volume (b : ℕ) {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (a : Fin n → F) (r : ℕ) :
    (bSymbolSphere b a r).card = bSymbolSphereVolume b (Fintype.card F) n r :=
  card_bSymbolSphere b a r

/-- Two closed $b$-symbol balls of the same radius `r` around arbitrary centers `a₁, a₂ : Fin n → F`
have the same cardinality. -/
theorem card_bSymbolBall_eq_card_bSymbolBall (b : ℕ) {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (a₁ a₂ : Fin n → F) (r : ℕ) :
    (bSymbolBall b a₁ r).card = (bSymbolBall b a₂ r).card := by
  rw [card_bSymbolBall_eq_volume, card_bSymbolBall_eq_volume]

/-- Two $b$-symbol spheres of the same radius `r` around arbitrary centers `a₁, a₂ : Fin n → F`
have the same cardinality. -/
theorem card_bSymbolSphere_eq_card_bSymbolSphere (b : ℕ) {n : ℕ} {F : Type*} [Fintype F]
    [DecidableEq F] (a₁ a₂ : Fin n → F) (r : ℕ) :
    (bSymbolSphere b a₁ r).card = (bSymbolSphere b a₂ r).card := by
  rw [card_bSymbolSphere_eq_volume, card_bSymbolSphere_eq_volume]

end CenterIndependence

/-! ### 6. Extremal code sizes $A_b(n, d, q)$ and $A_b(n, d, w, q)$ (`Nupur_trial.tex:209–214`) -/

section ExtremalSizes

/-- Every code `C : Finset (Fin n → F)` with pairwise $b$-symbol distance at least `d` has
cardinality at most `maxBSymbolCodeCard b (Fintype.card F) n d`. -/
theorem card_le_maxBSymbolCodeCard_over_field {b n d : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {C : Finset (Fin n → F)} (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y) :
    C.card ≤ maxBSymbolCodeCard b (Fintype.card F) n d :=
  card_le_maxBSymbolCodeCard rfl hdist

/-- Every code `C : Finset (Fin n → F)` with `d ≤ bSymbolMinDist b (C : Set (Fin n → F))` has
cardinality at most `maxBSymbolCodeCard b (Fintype.card F) n d`. -/
theorem card_le_maxBSymbolCodeCard_of_minDist {b n d : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {C : Finset (Fin n → F)} (hd : d ≤ bSymbolMinDist b (C : Set (Fin n → F))) :
    C.card ≤ maxBSymbolCodeCard b (Fintype.card F) n d :=
  card_le_maxBSymbolCodeCard_over_field fun _ hx _ hy hxy ↦ hd.trans (bSymbolMinDist_le hx hy hxy)

/-- Every constant-$b$-symbol-weight-`w` code `C : Finset (Fin n → F)` with pairwise $b$-symbol
distance at least `d` has cardinality at most
`maxBSymbolConstWeightCodeCard b (Fintype.card F) n d w`. -/
theorem card_le_maxBSymbolConstWeightCodeCard_over_field {b n d w : ℕ} {F : Type*} [Fintype F]
    [Zero F] [DecidableEq F] {C : Finset (Fin n → F)} (hwt : ∀ c ∈ C, bSymbolWeight b c = w)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y) :
    C.card ≤ maxBSymbolConstWeightCodeCard b (Fintype.card F) n d w :=
  card_le_maxBSymbolConstWeightCodeCard rfl hwt hdist

/-- Every constant-$b$-symbol-weight-`w` code `C : Finset (Fin n → F)` with
`d ≤ bSymbolMinDist b (C : Set (Fin n → F))` has cardinality at most
`maxBSymbolConstWeightCodeCard b (Fintype.card F) n d w`. -/
theorem card_le_maxBSymbolConstWeightCodeCard_of_minDist {b n d w : ℕ} {F : Type*} [Fintype F]
    [Zero F] [DecidableEq F] {C : Finset (Fin n → F)} (hwt : ∀ c ∈ C, bSymbolWeight b c = w)
    (hd : d ≤ bSymbolMinDist b (C : Set (Fin n → F))) :
    C.card ≤ maxBSymbolConstWeightCodeCard b (Fintype.card F) n d w :=
  card_le_maxBSymbolConstWeightCodeCard_over_field hwt
    fun _ hx _ hy hxy ↦ hd.trans (bSymbolMinDist_le hx hy hxy)

private lemma bSymbolDist_piCongrRight_alphabet {b n : ℕ} {α β : Type*} [DecidableEq α]
    [DecidableEq β] (σ : α ≃ β) (x y : Fin n → α) :
    bSymbolDist b (Equiv.piCongrRight (fun _ ↦ σ) x) (Equiv.piCongrRight (fun _ ↦ σ) y) =
      bSymbolDist b x y := by
  rw [bSymbolDist_def, bSymbolDist_def]
  exact hammingDist_comp (γ := fun _ ↦ Fin b → α) (β := fun _ ↦ Fin b → β)
    (fun _ a j ↦ σ (a j)) (fun _ a₁ a₂ h ↦ funext fun j ↦ σ.injective (congrFun h j))
    (x := bSymbolRead b n x) (y := bSymbolRead b n y)

/-- Attainment of `maxBSymbolCodeCard b (Fintype.card F) n d` by a nonempty code in `Fin n → F`. -/
theorem exists_bSymbolCode_card_eq_over_field (b n d : ℕ) (F : Type*) [Nonempty F] [Fintype F]
    [DecidableEq F] :
    ∃ C : Finset (Fin n → F), C.Nonempty ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y) ∧
      C.card = maxBSymbolCodeCard b (Fintype.card F) n d := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  obtain ⟨C₀, hne, hdist, hcard⟩ := exists_bSymbolCode_card_eq_maxBSymbolCodeCard b hq n d
  let σ : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let Φ : (Fin n → Fin (Fintype.card F)) ≃ (Fin n → F) := Equiv.piCongrRight fun _ ↦ σ
  refine ⟨C₀.image Φ, hne.image Φ, ?_, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (congrArg Φ h)
    rw [bSymbolDist_piCongrRight_alphabet]
    exact hdist x hx y hy hxy
  · rw [Finset.card_image_of_injective _ Φ.injective, hcard]

/-- Over a finite field `F`, whenever `1 ≤ b` and `d ≤ n`,
`maxBSymbolCodeCard b (Fintype.card F) n d` is attained by a nonempty code `C : Finset (Fin n → F)`
satisfying `d ≤ bSymbolMinDist b C`. -/
theorem exists_bSymbolCode_minDist_card_eq_over_field {b n d : ℕ} (hb : 1 ≤ b) (hdn : d ≤ n)
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∃ C : Finset (Fin n → F), C.Nonempty ∧ d ≤ bSymbolMinDist b (C : Set (Fin n → F)) ∧
      C.card = maxBSymbolCodeCard b (Fintype.card F) n d := by
  obtain ⟨C, hne, hdist, hcard⟩ := exists_bSymbolCode_card_eq_over_field b n d F
  refine ⟨C, hne, ?_, hcard⟩
  cases n with
  | zero =>
    have hd0 : d = 0 := Nat.le_zero.mp hdn
    subst hd0
    exact Nat.zero_le _
  | succ m =>
    let x₀ : Fin (m + 1) → F := 0
    let x₁ : Fin (m + 1) → F := fun _ ↦ 1
    have hx01 : x₀ ≠ x₁ := fun h ↦ zero_ne_one (congrFun h 0)
    have hdist01 : bSymbolDist b x₀ x₁ = m + 1 := by
      refine le_antisymm (bSymbolDist_le b x₀ x₁) ?_
      have hfull : (Finset.univ.filter fun i : Fin (m + 1) ↦
          bSymbolRead b (m + 1) x₀ i ≠ bSymbolRead b (m + 1) x₁ i) = Finset.univ := by
        refine Finset.eq_univ_iff_forall.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro heq
        have h0 := congrFun heq ⟨0, hb⟩
        simp only [bSymbolRead_apply, x₀, x₁, Pi.zero_apply] at h0
        exact zero_ne_one h0
      rw [bSymbolDist_def, hammingDist, hfull, Finset.card_univ, Fintype.card_fin]
    have hpair : ({x₀, x₁} : Finset (Fin (m + 1) → F)).card ≤
        maxBSymbolCodeCard b (Fintype.card F) (m + 1) d := by
      refine card_le_maxBSymbolCodeCard_over_field ?_
      rintro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact hdn.trans hdist01.symm.le
      · rw [bSymbolDist_comm]
        exact hdn.trans hdist01.symm.le
      · exact absurd rfl huv
    rw [Finset.card_pair hx01, ← hcard] at hpair
    obtain ⟨a, ha, b', hb', hab⟩ := Finset.one_lt_card.mp (show 1 < C.card by omega)
    have hnt : (C : Set (Fin (m + 1) → F)).Nontrivial := ⟨a, ha, b', hb', hab⟩
    exact (le_bSymbolMinDist_iff hnt).mpr fun x hx y hy hxy ↦ hdist x hx y hy hxy

/-- Attainment of `maxBSymbolConstWeightCodeCard b (Fintype.card F) n d w` by a nonempty
constant-$b$-symbol-weight-`w` code in `Fin n → F` whenever
`0 < bSymbolSphereVolume b (Fintype.card F) n w`. -/
theorem exists_bSymbolConstWeightCode_card_eq_over_field {b n d w : ℕ} (F : Type*)
    [Zero F] [Fintype F] [DecidableEq F]
    (hw : 0 < bSymbolSphereVolume b (Fintype.card F) n w) :
    ∃ C : Finset (Fin n → F), C.Nonempty ∧ (∀ c ∈ C, bSymbolWeight b c = w) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y) ∧
      C.card = maxBSymbolConstWeightCodeCard b (Fintype.card F) n d w := by
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  have : NeZero (Fintype.card F) := ⟨Nat.ne_of_gt hpos⟩
  obtain ⟨C₀, hne, hwt, hdist, hcard⟩ :=
    exists_bSymbolConstWeightCode_card_eq b (Fintype.card F) n d w hw
  let σ₀ : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let σ : Fin (Fintype.card F) ≃ F := σ₀.trans (Equiv.swap (σ₀ 0) 0)
  have hσ0 : σ 0 = 0 := by simp [σ]
  let Φ : (Fin n → Fin (Fintype.card F)) ≃ (Fin n → F) := Equiv.piCongrRight fun _ ↦ σ
  refine ⟨C₀.image Φ, hne.image Φ, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
    have hweq : bSymbolWeight b (Φ c) = bSymbolWeight b c := by
      rw [bSymbolWeight_def, bSymbolWeight_def]
      exact hammingNorm_comp (γ := fun _ ↦ Fin b → Fin (Fintype.card F))
        (β := fun _ ↦ Fin b → F) (fun _ a j ↦ σ (a j))
        (fun _ a₁ a₂ h ↦ funext fun j ↦ σ.injective (congrFun h j))
        (fun _ ↦ funext fun _ ↦ hσ0) (x := bSymbolRead b n c)
    exact hweq.trans (hwt c hc)
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (congrArg Φ h)
    rw [bSymbolDist_piCongrRight_alphabet]
    exact hdist x hx y hy hxy
  · rw [Finset.card_image_of_injective _ Φ.injective, hcard]

end ExtremalSizes

/-! ### 7. Concrete `[Nontrivial]` witnesses on `ZMod 2` -/

section ConcreteWitnesses

private lemma finrank_span_pair_zmod_two {n : ℕ} {g₁ g₂ : Fin n → ZMod 2}
    (hli : LinearIndependent (ZMod 2) ![g₁, g₂]) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({g₁, g₂} : Set (Fin n → ZMod 2))) = 2 := by
  have hrange : ({g₁, g₂} : Set (Fin n → ZMod 2)) = Set.range ![g₁, g₂] := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]

private lemma mem_span_pair_zmod_two_cases {n : ℕ} {g₁ g₂ x : Fin n → ZMod 2}
    (hx : x ∈ Submodule.span (ZMod 2) ({g₁, g₂} : Set (Fin n → ZMod 2))) :
    x = 0 ∨ x = g₁ ∨ x = g₂ ∨ x = g₁ + g₂ := by
  have hrange : ({g₁, g₂} : Set (Fin n → ZMod 2)) = Set.range ![g₁, g₂] := by
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  rw [hrange, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  rw [Fin.sum_univ_two]
  have hbool : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hbool (c 0) with h0 | h0 <;> rcases hbool (c 1) with h1 | h1 <;> simp [h0, h1]

/-- **Positive MDS and Hamming-comparison upper witness** on `ZMod 2`: the `[4, 2]_2` linear code
generated by `![1, 0, 1, 0]` and `![0, 1, 0, 1]` has dimension `2`, Hamming minimum distance `2`,
and $2$-symbol minimum distance `4`, attaining both the Liu–Pan $b$-symbol Singleton bound
`min (4 - 2 + 2) 4 = 4` and the Ding–Zhang–Ge upper bound `2 * d_H(C) = 4`. -/
theorem bSymbolCode_four_two_zmod_two_mds_witness :
    let g₁ : Fin 4 → ZMod 2 := ![1, 0, 1, 0]
    let g₂ : Fin 4 → ZMod 2 := ![0, 1, 0, 1]
    let C : LinearCode (ZMod 2) (Fin 4) := Submodule.span (ZMod 2) {g₁, g₂}
    C ≠ ⊥ ∧ Module.finrank (ZMod 2) C = 2 ∧
      (C : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 ∧
      bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = 4 ∧
      bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = min (4 - Module.finrank (ZMod 2) C + 2) 4 ∧
      bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) =
        2 * (C : Set (Fin 4 → ZMod 2)).hammingMinDist := by
  intro g₁ g₂ C
  have hg₁ : g₁ ∈ C := Submodule.subset_span (by simp)
  have hg₁_ne : g₁ ≠ 0 := by decide
  have hC_ne : C ≠ ⊥ := fun h ↦ hg₁_ne (by simpa [h] using hg₁)
  have hli : LinearIndependent (ZMod 2) ![g₁, g₂] := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_
    have ha0 := congrFun ha 0
    have ha1 := congrFun ha 1
    simp only [Fin.sum_univ_two, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, Finset.sum_apply, Pi.smul_apply, g₁, g₂] at ha0 ha1
    fin_cases i
    · simpa [mul_comm] using ha0
    · simpa [mul_comm] using ha1
  have hdim : Module.finrank (ZMod 2) C = 2 := finrank_span_pair_zmod_two hli
  have hh_le : (C : Set (Fin 4 → ZMod 2)).hammingMinDist ≤ 2 :=
    (Set.hammingMinDist_le_hammingNorm C.zero_mem hg₁ hg₁_ne).trans_eq (by decide)
  have hh_ge : 2 ≤ (C : Set (Fin 4 → ZMod 2)).hammingMinDist := by
    have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
    rw [show (C : Set (Fin 4 → ZMod 2)) = (C.toAddSubgroup : Set (Fin 4 → ZMod 2)) from rfl,
      Set.le_hammingMinDist_iff_hammingNorm hC']
    intro x hx hx0
    rcases mem_span_pair_zmod_two_cases hx with rfl | rfl | rfl | rfl
    · exact absurd rfl hx0
    · decide
    · decide
    · decide
  have hh_eq : (C : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 := le_antisymm hh_le hh_ge
  have hb_le : bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) ≤ 4 :=
    (bSymbolMinDist_le_bSymbolWeight 2 hg₁ hg₁_ne).trans_eq (by decide)
  have hb_ge : 4 ≤ bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) := by
    rw [le_bSymbolMinDist_iff_bSymbolWeight 2 hC_ne]
    intro x hx hx0
    rcases mem_span_pair_zmod_two_cases hx with rfl | rfl | rfl | rfl
    · exact absurd rfl hx0
    · decide
    · decide
    · decide
  have hb_eq : bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = 4 := le_antisymm hb_le hb_ge
  refine ⟨hC_ne, hdim, hh_eq, hb_eq, ?_, ?_⟩
  · rw [hb_eq, hdim]; decide
  · rw [hb_eq, hh_eq]

/-- **Ding–Zhang–Ge lower-bound sharpness and strict Singleton witness** on `ZMod 2`: the `[4, 2]_2`
linear code generated by `![1, 1, 0, 0]` and `![0, 0, 1, 1]` has `d_H(C) = 2` and `d_2(C) = 3`,
attaining equality in `d_H(C) + b - 1 ≤ d_2(C)` while staying strictly below `min (4 - 2 + 2) 4`. -/
theorem bSymbolCode_four_two_zmod_two_lower_witness :
    let g₁ : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
    let g₂ : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
    let C : LinearCode (ZMod 2) (Fin 4) := Submodule.span (ZMod 2) {g₁, g₂}
    C ≠ ⊥ ∧ Module.finrank (ZMod 2) C = 2 ∧
      (C : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 ∧
      bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = 3 ∧
      bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) =
        (C : Set (Fin 4 → ZMod 2)).hammingMinDist + 2 - 1 ∧
      bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) < min (4 - Module.finrank (ZMod 2) C + 2) 4 := by
  intro g₁ g₂ C
  have hg₁ : g₁ ∈ C := Submodule.subset_span (by simp)
  have hg₁_ne : g₁ ≠ 0 := by decide
  have hC_ne : C ≠ ⊥ := fun h ↦ hg₁_ne (by simpa [h] using hg₁)
  have hli : LinearIndependent (ZMod 2) ![g₁, g₂] := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_
    have ha0 := congrFun ha 0
    have ha2 := congrFun ha 2
    simp only [Fin.sum_univ_two, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, Finset.sum_apply, Pi.smul_apply, g₁, g₂] at ha0 ha2
    fin_cases i
    · simpa [mul_comm] using ha0
    · simpa [mul_comm] using ha2
  have hdim : Module.finrank (ZMod 2) C = 2 := finrank_span_pair_zmod_two hli
  have hh_le : (C : Set (Fin 4 → ZMod 2)).hammingMinDist ≤ 2 :=
    (Set.hammingMinDist_le_hammingNorm C.zero_mem hg₁ hg₁_ne).trans_eq (by decide)
  have hh_ge : 2 ≤ (C : Set (Fin 4 → ZMod 2)).hammingMinDist := by
    have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
    rw [show (C : Set (Fin 4 → ZMod 2)) = (C.toAddSubgroup : Set (Fin 4 → ZMod 2)) from rfl,
      Set.le_hammingMinDist_iff_hammingNorm hC']
    intro x hx hx0
    rcases mem_span_pair_zmod_two_cases hx with rfl | rfl | rfl | rfl
    · exact absurd rfl hx0
    · decide
    · decide
    · decide
  have hh_eq : (C : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 := le_antisymm hh_le hh_ge
  have hb_le : bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) ≤ 3 :=
    (bSymbolMinDist_le_bSymbolWeight 2 hg₁ hg₁_ne).trans_eq (by decide)
  have hb_ge : 3 ≤ bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) := by
    rw [le_bSymbolMinDist_iff_bSymbolWeight 2 hC_ne]
    intro x hx hx0
    rcases mem_span_pair_zmod_two_cases hx with rfl | rfl | rfl | rfl
    · exact absurd rfl hx0
    · decide
    · decide
    · decide
  have hb_eq : bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = 3 := le_antisymm hb_le hb_ge
  refine ⟨hC_ne, hdim, hh_eq, hb_eq, ?_, ?_⟩
  · rw [hb_eq, hh_eq]
  · rw [hb_eq, hdim]; decide

/-- **Small-dimension `min` activation and weight-comparison sharpness witness** on `ZMod 2`: the
`[4, 1]_2` repetition code spanned by `![1, 1, 1, 1]` has `d_H(C) = 4 > 4 - (2 - 1)` and
`d_2(C) = 4`, so `min (4 - 1 + 2) 4 = 4` is achieved while `d_2(C) < d_H(C) + 2 - 1`. -/
theorem bSymbolCode_four_one_zmod_two_small_dim_witness :
    let g : Fin 4 → ZMod 2 := ![1, 1, 1, 1]
    let C : LinearCode (ZMod 2) (Fin 4) := Submodule.span (ZMod 2) {g}
    C ≠ ⊥ ∧ Module.finrank (ZMod 2) C = 1 ∧
      (C : Set (Fin 4 → ZMod 2)).hammingMinDist = 4 ∧
      bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = 4 ∧
      bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = min (4 - Module.finrank (ZMod 2) C + 2) 4 ∧
      bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) <
        (C : Set (Fin 4 → ZMod 2)).hammingMinDist + 2 - 1 := by
  intro g C
  have hg : g ∈ C := Submodule.subset_span (Set.mem_singleton g)
  have hg_ne : g ≠ 0 := by decide
  have hC_ne : C ≠ ⊥ := fun h ↦ hg_ne (by simpa [h] using hg)
  have hdim : Module.finrank (ZMod 2) C = 1 := finrank_span_singleton hg_ne
  have hh_eq : (C : Set (Fin 4 → ZMod 2)).hammingMinDist = 4 := by
    refine le_antisymm ?_ ?_
    · exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hg hg_ne).trans_eq (by decide)
    · have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
      rw [show (C : Set (Fin 4 → ZMod 2)) = (C.toAddSubgroup : Set (Fin 4 → ZMod 2)) from rfl,
        Set.le_hammingMinDist_iff_hammingNorm hC']
      intro x hx hx0
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      fin_cases a
      · exact absurd (zero_smul (ZMod 2) g) hx0
      · decide
  have hb_eq : bSymbolMinDist 2 (C : Set (Fin 4 → ZMod 2)) = 4 := by
    refine le_antisymm ?_ ?_
    · exact (bSymbolMinDist_le_bSymbolWeight 2 hg hg_ne).trans_eq (by decide)
    · rw [le_bSymbolMinDist_iff_bSymbolWeight 2 hC_ne]
      intro x hx hx0
      rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
      fin_cases a
      · exact absurd (zero_smul (ZMod 2) g) hx0
      · decide
  refine ⟨hC_ne, hdim, hh_eq, hb_eq, ?_, ?_⟩
  · rw [hb_eq, hdim]; decide
  · rw [hb_eq, hh_eq]; omega

private lemma injOn_firstTwo_of_bSymbolDist_four {C : Finset (Fin 4 → Fin 2)}
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 4 ≤ bSymbolDist 2 x y) :
    Set.InjOn (fun x : Fin 4 → Fin 2 ↦ (x 0, x 1)) C := by
  intro x hx y hy hpair
  by_contra hxy
  have hd4 : bSymbolDist 2 x y = 4 := le_antisymm (bSymbolDist_le 2 x y) (hdist x hx y hy hxy)
  have hfilt : (Finset.univ.filter fun i : Fin 4 ↦
      bSymbolRead 2 4 x i ≠ bSymbolRead 2 4 y i) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [bSymbolDist_def, hammingDist] at hd4
    simpa [Fintype.card_fin] using hd4
  have hmem0 : bSymbolRead 2 4 x 0 ≠ bSymbolRead 2 4 y 0 := by
    have h0 := (Finset.ext_iff.mp hfilt 0).mpr (Finset.mem_univ 0)
    exact (Finset.mem_filter.mp h0).2
  apply hmem0
  funext j
  fin_cases j
  · rw [bSymbolRead_apply_val, bSymbolRead_apply_val]
    exact congrArg Prod.fst hpair
  · rw [bSymbolRead_apply_val, bSymbolRead_apply_val]
    exact congrArg Prod.snd hpair

/-- Exact extremal $2$-symbol code size over `ZMod 2`: `A_2(4, 4, 2) = 4`. -/
theorem maxBSymbolCodeCard_two_card_zmod_two_four_four :
    maxBSymbolCodeCard 2 (Fintype.card (ZMod 2)) 4 4 = 4 := by
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hq]
  refine le_antisymm ?_ ?_
  · obtain ⟨C, _, hdist, hcard⟩ :=
      exists_bSymbolCode_card_eq_maxBSymbolCodeCard 2 (by decide : 1 ≤ 2) 4 4
    rw [← hcard]
    have hinj := injOn_firstTwo_of_bSymbolDist_four hdist
    calc
      C.card ≤ (Finset.univ : Finset (Fin 2 × Fin 2)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = 4 := by decide
  · let C : Finset (Fin 4 → ZMod 2) := {0, ![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 1, 1, 1]}
    have hcard : C.card = 4 := by decide
    have hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 4 ≤ bSymbolDist 2 x y := by decide
    calc
      4 = C.card := hcard.symm
      _ ≤ maxBSymbolCodeCard 2 (Fintype.card (ZMod 2)) 4 4 :=
        card_le_maxBSymbolCodeCard_over_field hdist
      _ = maxBSymbolCodeCard 2 2 4 4 := by rw [hq]

/-- Exact extremal constant-$2$-symbol-weight code size over `ZMod 2`: `A_2(4, 4, 4, 2) = 3`. -/
theorem maxBSymbolConstWeightCodeCard_two_card_zmod_two_four_four_four :
    maxBSymbolConstWeightCodeCard 2 (Fintype.card (ZMod 2)) 4 4 4 = 3 := by
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hq]
  refine le_antisymm ?_ ?_
  · by_cases hw : 0 < bSymbolSphereVolume 2 2 4 4
    · obtain ⟨C, _, hwt, hdist, hcard⟩ :=
        exists_bSymbolConstWeightCode_card_eq 2 2 4 4 4 hw
      rw [← hcard]
      have hinj := injOn_firstTwo_of_bSymbolDist_four hdist
      have hne0 : ∀ c ∈ C, (c 0, c 1) ≠ ((0, 0) : Fin 2 × Fin 2) := by
        intro c hc hpair
        have hwtc : bSymbolWeight 2 c = 4 := hwt c hc
        have h0 : bSymbolRead 2 4 c 0 = 0 := by
          funext j
          fin_cases j
          · rw [bSymbolRead_apply_val]
            exact congrArg Prod.fst hpair
          · rw [bSymbolRead_apply_val]
            exact congrArg Prod.snd hpair
        have hsub : (Finset.univ.filter fun i : Fin 4 ↦ bSymbolRead 2 4 c i ≠ 0) ⊆
            Finset.univ.erase 0 := by
          intro i hi
          refine Finset.mem_erase.mpr ⟨fun hi0 ↦ ?_, Finset.mem_univ i⟩
          subst hi0
          exact (Finset.mem_filter.mp hi).2 h0
        have hle3 : bSymbolWeight 2 c ≤ 3 := by
          calc
            bSymbolWeight 2 c ≤ (Finset.univ.erase (0 : Fin 4)).card := Finset.card_le_card hsub
            _ = 3 := by decide
        omega
      calc
        C.card ≤ ((Finset.univ : Finset (Fin 2 × Fin 2)).erase (0, 0)).card :=
          Finset.card_le_card_of_injOn _
            (fun c hc ↦ Finset.mem_erase.mpr ⟨hne0 c hc, Finset.mem_univ _⟩) hinj
        _ = 3 := by decide
    · have h0 : bSymbolSphereVolume 2 2 4 4 = 0 := by omega
      have hC_zero : maxBSymbolConstWeightCodeCard 2 2 4 4 4 = 0 := by
        rw [maxBSymbolConstWeightCodeCard_def]
        have hempty : (Finset.univ.filter fun C : Finset (Fin 4 → Fin 2) ↦
            C.Nonempty ∧ (∀ c ∈ C, bSymbolWeight 2 c = 4) ∧
              ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 4 ≤ bSymbolDist 2 x y) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro C hC
          obtain ⟨⟨c, hc⟩, hwtc, _⟩ := (Finset.mem_filter.mp hC).2
          have hmem : c ∈ bSymbolSphere 2 (0 : Fin 4 → Fin 2) 4 := by
            rw [mem_bSymbolSphere, bSymbolDist_zero_left]
            exact hwtc c hc
          have hpos : 0 < bSymbolSphereVolume 2 2 4 4 := by
            rw [bSymbolSphereVolume_eq_card, Finset.card_pos]
            exact ⟨c, hmem⟩
          omega
        rw [hempty]
        simp
      omega
  · let C : Finset (Fin 4 → ZMod 2) := {![1, 0, 1, 0], ![0, 1, 0, 1], ![1, 1, 1, 1]}
    have hcard : C.card = 3 := by decide
    have hwt : ∀ c ∈ C, bSymbolWeight 2 c = 4 := by decide
    have hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 4 ≤ bSymbolDist 2 x y := by decide
    calc
      3 = C.card := hcard.symm
      _ ≤ maxBSymbolConstWeightCodeCard 2 (Fintype.card (ZMod 2)) 4 4 4 :=
        card_le_maxBSymbolConstWeightCodeCard_over_field hwt hdist
      _ = maxBSymbolConstWeightCodeCard 2 2 4 4 4 := by rw [hq]

end ConcreteWitnesses

end Papers.arxiv_2504_10088
