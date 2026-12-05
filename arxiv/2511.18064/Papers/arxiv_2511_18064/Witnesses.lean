module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szil\' ard Gy. R\' ev\' esz, Imre Z. Ruzsa,
   "Densitometria I. Discrete groups", arXiv:2511.18064, https://arxiv.org/abs/2511.18064.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18064.Commarginality
public import Papers.arxiv_2511_18064.UppermostMean

/-!
# Witness Families, Følner Sequences, and Uppermost and Lowest Densities

This module formalizes Section 6.5–6.7 (Definition 6.5 and Theorems 6.6–6.7) and Section 10
("Uppermost and lowest densities", Definition 10.1 and Theorems 10.2, 10.3, and 10.5) of
Sz. Gy. Révész and I. Z. Ruzsa, *Densitometria I. Discrete groups* (`arXiv:2511.18064v1`,
`banach-ruzsa-v4.tex` lines 668–743 and 1079–1184):

* **Sections 6.5–6.7**:
  * `Papers.arxiv_2511_18064.IsWitness`, `Papers.arxiv_2511_18064.SatisfiesWitnessRatio`:
    **Definition 6.5** and the Følner ratio condition `\eqref{tanu}`.
  * `Papers.arxiv_2511_18064.SatisfiesWitnessRatio.isWitness`,
    `Papers.arxiv_2511_18064.IsWitness.satisfiesWitnessRatio`,
    `Papers.arxiv_2511_18064.isWitness_iff_satisfiesWitnessRatio`:
    **Theorem 6.6**.
  * `Papers.arxiv_2511_18064.IsFolnerSeq`,
    `Papers.arxiv_2511_18064.IsFolnerSeq.tendsto_supVal_bAverage`,
    `Papers.arxiv_2511_18064.isFolnerSeq_of_tendsto_supVal_bAverage`,
    `Papers.arxiv_2511_18064.isFolnerSeq_iff_tendsto_supVal_bAverage`,
    `Papers.arxiv_2511_18064.exists_isFolnerSeq_iff_countable`:
    **Theorem 6.7**.
* **Section 10 (Uppermost and lowest densities)**:
  * `Papers.arxiv_2511_18064.uppermostDensity`, `Papers.arxiv_2511_18064.lowestDensity`,
    `Papers.arxiv_2511_18064.bAverage_indicator_apply`: **Definition 10.1**.
  * `Papers.arxiv_2511_18064.uppermostDensity_eq_iInf_supVal_bAverage`,
    `Papers.arxiv_2511_18064.uppermostDensity_eq_expansionPseudomean`:
    **Theorem 10.2**.
  * `Papers.arxiv_2511_18064.IsWitness.uppermostDensity_eq`,
    `Papers.arxiv_2511_18064.satisfiesWitnessRatio_of_forall_uppermostDensity_eq`,
    `Papers.arxiv_2511_18064.forall_uppermostDensity_eq_iff_isWitness`:
    **Theorem 10.3**.
  * `Papers.arxiv_2511_18064.IsFolnerSeq.tendsto_uppermostDensity`:
    **Theorem 10.5**.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18064

open Set Filter
open scoped ENNReal Pointwise Topology lp

variable {G : Type*} [AddCommGroup G]

/-! ### Definition 6.5 and Theorem 6.6: Witness collections -/

/-- **Definition 6.5** (`\label{tanudef}`, `banach-ruzsa-v4.tex` lines 668–672):
A nonempty collection `ℬ` of nonempty finite subsets of `G` is a *witness* if for every
`f : ℓ^∞(G, ℝ)`, `uppermostMean f = ⨅ B : ℬ, supVal (bAverage B.1 f)`. -/
structure IsWitness (ℬ : Set (Finset G)) : Prop where
  nonempty : ℬ.Nonempty
  all_nonempty : ∀ B ∈ ℬ, B.Nonempty
  uppermostMean_eq : ∀ f : ℓ^∞(G, ℝ), uppermostMean f = ⨅ B : ℬ, supVal (bAverage B.1 f)

theorem isWitness_iff {ℬ : Set (Finset G)} :
    IsWitness ℬ ↔
      ℬ.Nonempty ∧ (∀ B ∈ ℬ, B.Nonempty) ∧
        ∀ f : ℓ^∞(G, ℝ), uppermostMean f = ⨅ B : ℬ, supVal (bAverage B.1 f) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- The Følner expansion ratio condition `\eqref{tanu}` / `\eqref{tanu2}`
(`banach-ruzsa-v4.tex` lines 675–678 and 1101–1104):
`ℬ` is a nonempty collection of nonempty finite subsets of `G` such that
`inf_{B ∈ ℬ} |B + T| / |B| = 1` for every nonempty finite set `T ⊆ G`. -/
def SatisfiesWitnessRatio [DecidableEq G] (ℬ : Set (Finset G)) : Prop :=
  ℬ.Nonempty ∧ (∀ B ∈ ℬ, B.Nonempty) ∧
    ∀ T : Finset G, T.Nonempty → (⨅ B : ℬ, ((B.1 + T).card : ℝ) / (B.1.card : ℝ)) = 1

theorem satisfiesWitnessRatio_def [DecidableEq G] (ℬ : Set (Finset G)) :
    SatisfiesWitnessRatio ℬ =
      (ℬ.Nonempty ∧ (∀ B ∈ ℬ, B.Nonempty) ∧
        ∀ T : Finset G, T.Nonempty → (⨅ B : ℬ, ((B.1 + T).card : ℝ) / (B.1.card : ℝ)) = 1) := by
  rfl

@[simp]
theorem satisfiesWitnessRatio_iff [DecidableEq G] {ℬ : Set (Finset G)} :
    SatisfiesWitnessRatio ℬ ↔
      ℬ.Nonempty ∧ (∀ B ∈ ℬ, B.Nonempty) ∧
        ∀ T : Finset G, T.Nonempty → (⨅ B : ℬ, ((B.1 + T).card : ℝ) / (B.1.card : ℝ)) = 1 :=
  Iff.rfl

theorem SatisfiesWitnessRatio.nonempty [DecidableEq G] {ℬ : Set (Finset G)}
    (h : SatisfiesWitnessRatio ℬ) : ℬ.Nonempty := h.1

theorem SatisfiesWitnessRatio.all_nonempty [DecidableEq G] {ℬ : Set (Finset G)}
    (h : SatisfiesWitnessRatio ℬ) : ∀ B ∈ ℬ, B.Nonempty := h.2.1

theorem SatisfiesWitnessRatio.iInf_card_add_div_eq_one [DecidableEq G] {ℬ : Set (Finset G)}
    (h : SatisfiesWitnessRatio ℬ) {T : Finset G} (hT : T.Nonempty) :
    (⨅ B : ℬ, ((B.1 + T).card : ℝ) / (B.1.card : ℝ)) = 1 := h.2.2 T hT

private theorem card_le_card_add_right_of_nonempty [DecidableEq G] (B : Finset G) {T : Finset G}
    (hT : T.Nonempty) : B.card ≤ (B + T).card := by
  obtain ⟨t₀, ht₀⟩ := hT
  have hsub : B.image (· + t₀) ⊆ B + T := fun x hx ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx; exact Finset.add_mem_add hb ht₀
  rw [← Finset.card_image_of_injective B (add_left_injective t₀)]
  exact Finset.card_le_card hsub

private theorem one_le_card_add_div [DecidableEq G] {B T : Finset G}
    (hB : B.Nonempty) (hT : T.Nonempty) :
    (1 : ℝ) ≤ ((B + T).card : ℝ) / (B.card : ℝ) := by
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  rw [le_div_iff₀ hB_pos, one_mul]
  exact_mod_cast card_le_card_add_right_of_nonempty B hT

private theorem bddBelow_card_add_div [DecidableEq G] {ℬ : Set (Finset G)}
    (h_all : ∀ B ∈ ℬ, B.Nonempty) {T : Finset G} (hT : T.Nonempty) :
    BddBelow (range fun B : ℬ ↦ ((B.1 + T).card : ℝ) / (B.1.card : ℝ)) := by
  refine ⟨1, ?_⟩; rintro _ ⟨B, rfl⟩; exact one_le_card_add_div (h_all B.1 B.2) hT

theorem SatisfiesWitnessRatio.exists_card_add_div_lt [DecidableEq G] {ℬ : Set (Finset G)}
    (h : SatisfiesWitnessRatio ℬ) {T : Finset G} (hT : T.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B ∈ ℬ, ((B + T).card : ℝ) / (B.card : ℝ) < 1 + δ := by
  have : Nonempty ℬ := h.nonempty.to_subtype
  have hlt : (⨅ B : ℬ, ((B.1 + T).card : ℝ) / (B.1.card : ℝ)) < 1 + δ := by
    rw [h.iInf_card_add_div_eq_one hT]; linarith
  obtain ⟨B, hB⟩ := exists_lt_of_ciInf_lt hlt
  exact ⟨B.1, B.2, hB⟩

private theorem bddBelow_supVal_bAverage_on {ℬ : Set (Finset G)}
    (h_all : ∀ B ∈ ℬ, B.Nonempty) (f : ℓ^∞(G, ℝ)) :
    BddBelow (range fun B : ℬ ↦ supVal (bAverage B.1 f)) := by
  refine ⟨uppermostMean f, ?_⟩; rintro _ ⟨B, rfl⟩
  exact uppermostMean_le_of_isConvexTranslateComb
    (isConvexTranslateComb_bAverage (h_all B.1 B.2) f)

private theorem exists_lt_of_lt_supVal' {f : ℓ^∞(G, ℝ)} {a : ℝ} (h : a < supVal f) :
    ∃ x : G, a < f x := by
  rw [supVal_def] at h; exact (lt_ciSup_iff (bddAbove_range f)).mp h

private theorem bddAbove_expansionInner' [DecidableEq G] (f : ℓ^∞(G, ℝ))
    (T : {T : Finset G // T.Nonempty}) :
    BddAbove (range fun B : {B : Finset G // B.Nonempty} ↦
      ((B.1 + T.1).card : ℝ)⁻¹ * ∑ b ∈ B.1, f b) := by
  refine ⟨‖f‖, ?_⟩; rintro _ ⟨B, rfl⟩
  have hBT_pos : (0 : ℝ) < ((B.1 + T.1).card : ℝ) := by exact_mod_cast (B.2.add T.2).card_pos
  have hB_le : (B.1.card : ℝ) ≤ ((B.1 + T.1).card : ℝ) := by
    exact_mod_cast card_le_card_add_right_of_nonempty B.1 T.2
  calc
    ((B.1 + T.1).card : ℝ)⁻¹ * ∑ b ∈ B.1, f b
        ≤ ((B.1 + T.1).card : ℝ)⁻¹ * ∑ _b ∈ B.1, ‖f‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ apply_le_norm f b) (by positivity)
    _ = ((B.1 + T.1).card : ℝ)⁻¹ * ((B.1.card : ℝ) * ‖f‖) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((B.1 + T.1).card : ℝ)⁻¹ * (((B.1 + T.1).card : ℝ) * ‖f‖) := by gcongr
    _ = ‖f‖ := inv_mul_cancel_left₀ (ne_of_gt hBT_pos) ‖f‖

/-- Sufficiency in **Theorem 6.6** (`\label{tanufelt}`, `banach-ruzsa-v4.tex` lines 674–682)
for nonnegative functions `f ≥ 0`. -/
private theorem SatisfiesWitnessRatio.uppermostMean_eq_of_nonneg [DecidableEq G]
    {ℬ : Set (Finset G)} (h : SatisfiesWitnessRatio ℬ)
    {f : ℓ^∞(G, ℝ)} (hf : ∀ x : G, 0 ≤ f x) :
    uppermostMean f = ⨅ B : ℬ, supVal (bAverage B.1 f) := by
  have : Nonempty ℬ := h.nonempty.to_subtype
  have hle : uppermostMean f ≤ ⨅ B : ℬ, supVal (bAverage B.1 f) :=
    le_ciInf fun B ↦ uppermostMean_le_of_isConvexTranslateComb
      (isConvexTranslateComb_bAverage (h.all_nonempty B.1 B.2) f)
  apply le_antisymm hle
  set M₁ : ℝ := ⨅ B : ℬ, supVal (bAverage B.1 f)
  have hM₁_nonneg : 0 ≤ M₁ := (isUpperMean_uppermostMean.nonneg_of_nonneg hf).trans hle
  rw [uppermostMean_eq_expansionPseudomean_of_nonneg hf, expansionPseudomean_def]
  have : Nonempty {T : Finset G // T.Nonempty} := ⟨⟨{0}, Finset.singleton_nonempty 0⟩⟩
  refine le_ciInf fun T ↦ ?_
  rcases eq_or_lt_of_le hM₁_nonneg with hM₁_zero | hM₁_pos
  · rw [← hM₁_zero]
    let B₀ : {B : Finset G // B.Nonempty} := ⟨{0}, Finset.singleton_nonempty 0⟩
    refine (mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ ↦ hf b)).trans
      (le_ciSup (bddAbove_expansionInner' f T) B₀)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / (2 * M₁)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨C, hC_mem, hCT_div_lt⟩ := h.exists_card_add_div_lt T.2 hδ
    have hC_ne : C.Nonempty := h.all_nonempty C hC_mem
    have hC_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hC_ne.card_pos
    have hCT_lt : ((C + T.1).card : ℝ) < (1 + δ) * (C.card : ℝ) :=
      (div_lt_iff₀ hC_pos).mp hCT_div_lt
    have hlt_sup : M₁ / (1 + δ) < supVal (bAverage C f) :=
      (div_lt_self hM₁_pos (by linarith)).trans_le
        (ciInf_le (bddBelow_supVal_bAverage_on h.all_nonempty f) ⟨C, hC_mem⟩)
    obtain ⟨t, ht⟩ := exists_lt_of_lt_supVal' hlt_sup
    let B : Finset G := C.image (· + t)
    have hB_ne : B.Nonempty := hC_ne.image _
    have hB_sum : (∑ b ∈ B, f b) = (C.card : ℝ) * bAverage C f t := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ add_left_injective t h, bAverage_apply,
        ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hC_pos), one_mul]
    have hBT_card : (B + T.1).card = (C + T.1).card := by
      have heq : B + T.1 = (C + T.1).image (· + t) := by
        ext x; simp only [B, Finset.mem_add, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨c, hc, rfl⟩, s, hs, rfl⟩; exact ⟨c + s, ⟨c, hc, s, hs, rfl⟩, by abel⟩
        · rintro ⟨_, ⟨c, hc, s, hs, rfl⟩, rfl⟩; exact ⟨c + t, ⟨c, hc, rfl⟩, s, hs, by abel⟩
      rw [heq, Finset.card_image_of_injective _ (add_left_injective t)]
    have hBT_pos : (0 : ℝ) < ((B + T.1).card : ℝ) := by exact_mod_cast (hB_ne.add T.2).card_pos
    have hsum_ge : (C.card : ℝ) * (M₁ / (1 + δ)) ≤ ∑ b ∈ B, f b := by
      rw [hB_sum]; exact mul_le_mul_of_nonneg_left ht.le hC_pos.le
    have hquot_ge : M₁ / (1 + δ) ^ 2 ≤ ((B + T.1).card : ℝ)⁻¹ * ∑ b ∈ B, f b := by
      calc
        M₁ / (1 + δ) ^ 2 = ((1 + δ) * (C.card : ℝ))⁻¹ * ((C.card : ℝ) * (M₁ / (1 + δ))) := by
          field_simp
        _ ≤ ((B + T.1).card : ℝ)⁻¹ * ∑ b ∈ B, f b :=
          mul_le_mul (inv_anti₀ hBT_pos (by rw [hBT_card]; exact hCT_lt.le))
            hsum_ge (by positivity) (by positivity)
    have hδ_bound : M₁ - ε ≤ M₁ / (1 + δ) ^ 2 := by
      have hε_eq : ε = 2 * M₁ * δ := by dsimp [δ]; rw [mul_div_cancel₀ _ (by positivity)]
      rw [hε_eq, le_div_iff₀ (by positivity)]
      have hring : M₁ - (M₁ - 2 * M₁ * δ) * (1 + δ) ^ 2 = M₁ * δ ^ 2 * (3 + 2 * δ) := by ring
      have hpos : 0 ≤ M₁ * δ ^ 2 * (3 + 2 * δ) := by positivity
      linarith
    have hle_sup := le_ciSup (bddAbove_expansionInner' f T) ⟨B, hB_ne⟩
    dsimp at hle_sup; linarith

/-- **Theorem 6.6 (sufficiency)** (`\label{tanufelt}`, `banach-ruzsa-v4.tex` lines 674–682):
If `ℬ` satisfies the Følner ratio condition `SatisfiesWitnessRatio ℬ`, then `ℬ` is a witness. -/
theorem SatisfiesWitnessRatio.isWitness [DecidableEq G] {ℬ : Set (Finset G)}
    (h : SatisfiesWitnessRatio ℬ) : IsWitness ℬ where
  nonempty := h.nonempty
  all_nonempty := h.all_nonempty
  uppermostMean_eq := fun f ↦ by
    have : Nonempty ℬ := h.nonempty.to_subtype
    have hf' : ∀ x : G, 0 ≤ (f + const G ‖f‖) x := fun x ↦ by
      rw [lp.coeFn_add, Pi.add_apply, const_apply]; linarith [neg_norm_le_apply f x]
    have h1 := h.uppermostMean_eq_of_nonneg hf'
    rw [uppermostMean_add_const] at h1
    apply le_antisymm
    · exact le_ciInf fun B ↦ uppermostMean_le_of_isConvexTranslateComb
        (isConvexTranslateComb_bAverage (h.all_nonempty B.1 B.2) f)
    · have h2 : (⨅ B : ℬ, supVal (bAverage B.1 f)) + ‖f‖ ≤ uppermostMean f + ‖f‖ := by
        rw [h1]; refine le_ciInf fun B ↦ ?_
        rw [bAverage_add_const (h.all_nonempty B.1 B.2), supVal_add_const]
        exact add_le_add_left (ciInf_le (bddBelow_supVal_bAverage_on h.all_nonempty f) B) ‖f‖
      linarith

private theorem card_add_image_sub [DecidableEq G] (B T : Finset G) (t₀ : G) :
    (B + T.image (· - t₀)).card = (B + T).card := by
  have heq : B + T.image (· - t₀) = (B + T).image (· - t₀) := by
    ext x; simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, _, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨b + s, ⟨b, hb, s, hs, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨b, hb, s, hs, rfl⟩, rfl⟩; exact ⟨b, hb, s - t₀, ⟨s, hs, rfl⟩, by abel⟩
  rw [heq, Finset.card_image_of_injective _ sub_left_injective]

/-- **Theorem 6.6 (necessity)** (`\label{tanufelt}`, `banach-ruzsa-v4.tex` lines 674–679 and
684–704):
In an infinite commutative group `G`, every witness collection `ℬ` satisfies
`SatisfiesWitnessRatio ℬ`. -/
theorem IsWitness.satisfiesWitnessRatio [Infinite G] [DecidableEq G] {ℬ : Set (Finset G)}
    (h : IsWitness ℬ) : SatisfiesWitnessRatio ℬ := by
  classical
  refine ⟨h.nonempty, h.all_nonempty, fun T hT ↦ ?_⟩
  have : Nonempty ℬ := h.nonempty.to_subtype
  have hge_one : (1 : ℝ) ≤ ⨅ B : ℬ, ((B.1 + T).card : ℝ) / (B.1.card : ℝ) :=
    le_ciInf fun B ↦ one_le_card_add_div (h.all_nonempty B.1 B.2) hT
  by_contra hne
  have hc_gt : 1 < ⨅ B : ℬ, ((B.1 + T).card : ℝ) / (B.1.card : ℝ) :=
    lt_of_le_of_ne hge_one (Ne.symm hne)
  set c : ℝ := ⨅ B : ℬ, ((B.1 + T).card : ℝ) / (B.1.card : ℝ)
  obtain ⟨t₀, ht₀⟩ := id hT
  let T' : Finset G := T.image (· - t₀)
  have h0_mem : (0 : G) ∈ T' := Finset.mem_image.mpr ⟨t₀, ht₀, sub_self t₀⟩
  have hBT'_card : ∀ B : Finset G, (B + T').card = (B + T).card :=
    fun B ↦ card_add_image_sub B T t₀
  obtain ⟨t, hdisj⟩ := exists_disjoint_translates_of_finset_family ℬ T'
  let S : ℬ → Finset G := fun B ↦ (B.1 + T').image (· + t B)
  have hS_coe : ∀ B : ℬ, (S B : Set G) = ((B.1 + T' : Finset G) : Set G).image (· + t B) :=
    fun B ↦ by simp [S]
  have hS_eq : ∀ {B₁ B₂ : ℬ} {x : G}, x ∈ S B₁ → x ∈ S B₂ → B₁ = B₂ := by
    intro B₁ B₂ x hx₁ hx₂
    by_contra hneB
    have hd : Disjoint (S B₁ : Set G) (S B₂ : Set G) := by
      rw [hS_coe B₁, hS_coe B₂]; exact hdisj hneB
    exact Set.disjoint_left.mp hd hx₁ hx₂
  have hS_mem : ∀ (B : ℬ) {x : G}, x ∈ S B → ∃ y ∈ B.1.image (· + t B), x - y ∈ T' := by
    intro B x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, s, hs, rfl⟩ := Finset.mem_add.mp hu
    refine ⟨b + t B, Finset.mem_image_of_mem _ hb, ?_⟩
    have : b + s + t B - (b + t B) = s := by abel
    rwa [this]
  let z : G → G := fun x ↦
    if hex : ∃ B : ℬ, x ∈ S B then
      Classical.choose (hS_mem (Classical.choose hex) (Classical.choose_spec hex))
    else x
  have hz_sub_mem : ∀ x : G, x - z x ∈ T' := fun x ↦ by
    dsimp [z]; split_ifs with hex
    · exact (Classical.choose_spec (hS_mem (Classical.choose hex) (Classical.choose_spec hex))).2
    · simpa using h0_mem
  have hz_mem_B : ∀ (B : ℬ) {x : G}, x ∈ S B → z x ∈ B.1.image (· + t B) := by
    intro B x hx
    have hex : ∃ B' : ℬ, x ∈ S B' := ⟨B, hx⟩
    have hB_eq : Classical.choose hex = B := hS_eq (Classical.choose_spec hex) hx
    have hmem :=
      (Classical.choose_spec (hS_mem (Classical.choose hex) (Classical.choose_spec hex))).1
    have hzx : z x =
        Classical.choose (hS_mem (Classical.choose hex) (Classical.choose_spec hex)) := by
      dsimp [z]; exact dite_eq_left hex
    rw [hzx, ← hB_eq]; exact hmem
  let F : G × G → ℝ := fun p ↦ if z p.2 = p.1 then 1 else 0
  have hF_nonneg : ∀ y x : G, 0 ≤ F (y, x) := fun y x ↦ by dsimp [F]; split_ifs <;> positivity
  have hF_supp : ∀ y x : G, F (y, x) ≠ 0 → y - x ∈ -T' := fun y x hne ↦ by
    have hzx : z x = y := by by_contra hnot; exact hne (by simp [F, hnot])
    rw [Finset.mem_neg]; exact ⟨x - z x, hz_sub_mem x, by rw [← hzx]; abel⟩
  let f : ℓ^∞(G, ℝ) :=
    ⟨fun y ↦ ∑ b ∈ -T', F (y, y - b), memℓp_infty ⟨((-T').card : ℝ), by
      rintro _ ⟨y, rfl⟩; simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg (Finset.sum_nonneg fun b _ ↦ hF_nonneg y (y - b))]
      calc
        (∑ b ∈ -T', F (y, y - b)) ≤ ∑ _b ∈ -T', (1 : ℝ) :=
          Finset.sum_le_sum fun b _ ↦ by dsimp [F]; split_ifs <;> norm_num
        _ = ((-T').card : ℝ) := by simp⟩⟩
  have hcomm : IsCommarginal f (const G 1) := by
    rw [isCommarginal_iff_finset]
    refine ⟨F, -T', ⟨1, ?_⟩, hF_supp, fun _ ↦ rfl, fun x ↦ ?_⟩
    · rintro _ ⟨p, rfl⟩; dsimp [F]; split_ifs <;> simp
    · have hmem : z x - x ∈ -T' := by
        rw [Finset.mem_neg]; exact ⟨x - z x, hz_sub_mem x, by abel⟩
      have heq : (∑ b ∈ -T', F (b + x, x)) =
          ∑ b ∈ -T', if b = z x - x then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp [F]
        exact if_congr ⟨fun h ↦ by rw [h, add_sub_cancel_right],
          fun h ↦ by rw [h, sub_add_cancel]⟩ rfl rfl
      rw [heq, Finset.sum_ite_eq' (-T') (z x - x),
        ite_eq_left_iff.mpr fun hnot ↦ (hnot hmem).elim, const_apply]
  have hMf : uppermostMean f = 1 := by
    rw [hcomm.upperMean_eq isUpperMean_uppermostMean, isUpperMean_uppermostMean.norming 1]
  have h_le_fy : ∀ (B : ℬ) (y : G), (∑ x ∈ S B, F (y, x)) ≤ f y := fun B y ↦ by
    let emb : G ↪ G := ⟨fun b ↦ y - b, fun _ _ h ↦ sub_right_injective h⟩
    have hfy_map : f y = ∑ x ∈ (-T').map emb, F (y, x) := by
      change (∑ b ∈ -T', F (y, y - b)) = _; rw [Finset.sum_map]; rfl
    rw [hfy_map]
    have h1 : (∑ x ∈ S B, F (y, x)) = ∑ x ∈ S B ∩ (-T').map emb, F (y, x) := by
      symm; refine Finset.sum_subset Finset.inter_subset_left fun x hxSB hxnot ↦ ?_
      by_contra hne; apply hxnot; rw [Finset.mem_inter]
      exact ⟨hxSB, Finset.mem_map.mpr ⟨y - x, hF_supp y x hne, sub_sub_cancel y x⟩⟩
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun x _ _ ↦ hF_nonneg y x
  have h_sup_ge : ∀ B : ℬ, c ≤ supVal (bAverage B.1 f) := fun B ↦ by
    have hB_ne : B.1.Nonempty := h.all_nonempty B.1 B.2
    have hB_pos : (0 : ℝ) < (B.1.card : ℝ) := by exact_mod_cast hB_ne.card_pos
    have hsum_ge : ((B.1 + T).card : ℝ) ≤ ∑ y ∈ B.1.image (· + t B), f y := by
      have hcard_SB : (S B).card = (B.1 + T).card := by
        dsimp [S]; rw [Finset.card_image_of_injective _ (add_left_injective (t B)), hBT'_card]
      rw [← hcard_SB]
      calc
        ((S B).card : ℝ) = ∑ _x ∈ S B, (1 : ℝ) := by simp
        _ = ∑ x ∈ S B, ∑ y ∈ B.1.image (· + t B), F (y, x) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          dsimp [F]
          rw [Finset.sum_ite_eq (B.1.image (· + t B)) (z x),
            ite_eq_left_iff.mpr fun hnot ↦ (hnot (hz_mem_B B hx)).elim]
        _ = ∑ y ∈ B.1.image (· + t B), ∑ x ∈ S B, F (y, x) := Finset.sum_comm
        _ ≤ ∑ y ∈ B.1.image (· + t B), f y := Finset.sum_le_sum fun y _ ↦ h_le_fy B y
    have hsum_img : (∑ y ∈ B.1.image (· + t B), f y) = ∑ b ∈ B.1, f (b + t B) :=
      Finset.sum_image fun _ _ _ _ h ↦ add_left_injective (t B) h
    have hbAvg_ge : ((B.1 + T).card : ℝ) / (B.1.card : ℝ) ≤ bAverage B.1 f (t B) := by
      rw [bAverage_apply, ← hsum_img, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    exact (ciInf_le (bddBelow_card_add_div h.all_nonempty hT) B).trans
      (hbAvg_ge.trans (le_supVal (bAverage B.1 f) (t B)))
  have hMf_ge : c ≤ uppermostMean f := by rw [h.uppermostMean_eq f]; exact le_ciInf h_sup_ge
  linarith

/-- **Theorem 6.6** (`\label{tanufelt}`, `banach-ruzsa-v4.tex` lines 674–679):
In an infinite commutative group `G`, a collection `ℬ` of finite subsets of `G` is a witness if and
only if it satisfies `SatisfiesWitnessRatio ℬ`. -/
theorem isWitness_iff_satisfiesWitnessRatio [Infinite G] [DecidableEq G]
    {ℬ : Set (Finset G)} :
    IsWitness ℬ ↔ SatisfiesWitnessRatio ℬ :=
  ⟨IsWitness.satisfiesWitnessRatio, SatisfiesWitnessRatio.isWitness⟩

/-! ### Theorem 6.7: Følner sequences and countability -/

/-- The Følner sequence condition `\eqref{elnyel}` (`banach-ruzsa-v4.tex` lines 710–713):
`B : ℕ → Finset G` is a sequence of nonempty finite sets such that
`|(B_i + t) \ B_i| / |B_i| → 0` as `i → ∞` for every `t ∈ G`. -/
def IsFolnerSeq [DecidableEq G] (B : ℕ → Finset G) : Prop :=
  (∀ i : ℕ, (B i).Nonempty) ∧
    ∀ t : G, Tendsto (fun i : ℕ ↦ (((B i).image (· + t) \ B i).card : ℝ) / ((B i).card : ℝ))
      atTop (𝓝 0)

theorem isFolnerSeq_def [DecidableEq G] (B : ℕ → Finset G) :
    IsFolnerSeq B =
      ((∀ i : ℕ, (B i).Nonempty) ∧
        ∀ t : G, Tendsto (fun i : ℕ ↦ (((B i).image (· + t) \ B i).card : ℝ) / ((B i).card : ℝ))
          atTop (𝓝 0)) := by
  rfl

@[simp]
theorem isFolnerSeq_iff [DecidableEq G] {B : ℕ → Finset G} :
    IsFolnerSeq B ↔
      (∀ i : ℕ, (B i).Nonempty) ∧
        ∀ t : G, Tendsto (fun i : ℕ ↦ (((B i).image (· + t) \ B i).card : ℝ) / ((B i).card : ℝ))
          atTop (𝓝 0) :=
  Iff.rfl

private theorem card_add_le_card_add_sum_sdiff [DecidableEq G] (B T : Finset G) :
    (B + T).card ≤ B.card + ∑ t ∈ T, (B.image (· + t) \ B).card := by
  have hsub : B + T ⊆ B ∪ T.biUnion (fun t ↦ B.image (· + t) \ B) := by
    intro x hx
    obtain ⟨b, hb, t, ht, rfl⟩ := Finset.mem_add.mp hx
    rw [Finset.mem_union]
    by_cases hxB : b + t ∈ B
    · exact Or.inl hxB
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨t, ht,
        Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hb, hxB⟩⟩)
  calc
    (B + T).card ≤ (B ∪ T.biUnion (fun t ↦ B.image (· + t) \ B)).card :=
      Finset.card_le_card hsub
    _ ≤ B.card + (T.biUnion (fun t ↦ B.image (· + t) \ B)).card := Finset.card_union_le _ _
    _ ≤ B.card + ∑ t ∈ T, (B.image (· + t) \ B).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _

private theorem card_add_pair_zero_eq [DecidableEq G] (B : Finset G) (t : G) :
    (B + ({0, t} : Finset G)).card = B.card + (B.image (· + t) \ B).card := by
  have heq : B + ({0, t} : Finset G) = B ∪ (B.image (· + t) \ B) := by
    ext x
    simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, s, rfl | hst, rfl⟩
      · rw [add_zero]; exact Or.inl hb
      · rw [hst]
        by_cases hx : b + t ∈ B
        · exact Or.inl hx
        · exact Or.inr ⟨⟨b, hb, rfl⟩, hx⟩
    · rintro (hx | ⟨⟨b, hb, rfl⟩, _⟩)
      · exact ⟨x, hx, 0, Or.inl rfl, add_zero x⟩
      · exact ⟨b, hb, t, Or.inr rfl, rfl⟩
  rw [heq, Finset.card_union_of_disjoint Finset.disjoint_sdiff]

private theorem tendsto_finset_sum_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun i : ℕ ↦ ∑ a ∈ s, f a i) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem exists_ge_of_infinite {I : Set ℕ} (hI : I.Infinite) (N : ℕ) :
    ∃ i ∈ I, N ≤ i := by
  by_contra hnot
  push Not at hnot
  refine hI ((Finset.range N).finite_toSet.subset fun i hi ↦ ?_)
  rw [Finset.mem_coe, Finset.mem_range]
  exact hnot i hi

/-- Under `IsFolnerSeq B`, `|B_i + T| / |B_i| → 1` for every nonempty finite set `T ⊆ G`
(`banach-ruzsa-v4.tex` lines 724–726). -/
theorem IsFolnerSeq.tendsto_card_add_div [DecidableEq G] {B : ℕ → Finset G}
    (hB : IsFolnerSeq B) {T : Finset G} (hT : T.Nonempty) :
    Tendsto (fun i : ℕ ↦ ((B i + T).card : ℝ) / ((B i).card : ℝ)) atTop (𝓝 1) := by
  have hlow : ∀ i : ℕ, (1 : ℝ) ≤ ((B i + T).card : ℝ) / ((B i).card : ℝ) :=
    fun i ↦ one_le_card_add_div (hB.1 i) hT
  have hhigh : ∀ i : ℕ,
      ((B i + T).card : ℝ) / ((B i).card : ℝ) ≤
        1 + ∑ t ∈ T, (((B i).image (· + t) \ B i).card : ℝ) / ((B i).card : ℝ) := by
    intro i
    have hBi_pos : (0 : ℝ) < ((B i).card : ℝ) := by exact_mod_cast (hB.1 i).card_pos
    have hle : ((B i + T).card : ℝ) ≤
        ((B i).card : ℝ) + ∑ t ∈ T, (((B i).image (· + t) \ B i).card : ℝ) := by
      exact_mod_cast card_add_le_card_add_sum_sdiff (B i) T
    calc
      ((B i + T).card : ℝ) / ((B i).card : ℝ)
          ≤ (((B i).card : ℝ) + ∑ t ∈ T, (((B i).image (· + t) \ B i).card : ℝ)) /
              ((B i).card : ℝ) := div_le_div_of_nonneg_right hle hBi_pos.le
      _ = 1 + ∑ t ∈ T, (((B i).image (· + t) \ B i).card : ℝ) / ((B i).card : ℝ) := by
        rw [add_div, div_self (ne_of_gt hBi_pos), Finset.sum_div]
  have htend_up : Tendsto
      (fun i : ℕ ↦ 1 + ∑ t ∈ T, (((B i).image (· + t) \ B i).card : ℝ) / ((B i).card : ℝ))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_finset_sum_zero T fun t _ ↦ hB.2 t)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_up hlow hhigh

/-- Under `IsFolnerSeq B`, every infinite subcollection `B '' I` (`I ⊆ ℕ` infinite) satisfies
`SatisfiesWitnessRatio` (`banach-ruzsa-v4.tex` lines 726–727). -/
theorem IsFolnerSeq.satisfiesWitnessRatio_image_of_infinite [DecidableEq G] {B : ℕ → Finset G}
    (hB : IsFolnerSeq B) {I : Set ℕ} (hI : I.Infinite) :
    SatisfiesWitnessRatio (B '' I) := by
  refine ⟨hI.nonempty.image B, ?_, fun T hT ↦ ?_⟩
  · rintro _ ⟨i, _, rfl⟩; exact hB.1 i
  · have : Nonempty (B '' I) := (hI.nonempty.image B).to_subtype
    have h_all : ∀ C ∈ B '' I, C.Nonempty := by rintro _ ⟨i, _, rfl⟩; exact hB.1 i
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev := (hB.tendsto_card_add_div hT).eventually
        (gt_mem_nhds (lt_add_of_pos_right (1 : ℝ) hε))
      rw [eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      obtain ⟨i, hiI, hNi⟩ := exists_ge_of_infinite hI N
      exact (ciInf_le (bddBelow_card_add_div h_all hT) ⟨B i, ⟨i, hiI, rfl⟩⟩).trans (hN i hNi).le
    · exact le_ciInf fun C ↦ one_le_card_add_div (h_all C.1 C.2) hT

/-- Under `IsFolnerSeq B`, every infinite subcollection `B '' I` (`I ⊆ ℕ` infinite) is a witness
(`banach-ruzsa-v4.tex` lines 726–729). -/
theorem IsFolnerSeq.isWitness_image_of_infinite [DecidableEq G] {B : ℕ → Finset G}
    (hB : IsFolnerSeq B) {I : Set ℕ} (hI : I.Infinite) :
    IsWitness (B '' I) :=
  (hB.satisfiesWitnessRatio_image_of_infinite hI).isWitness

/-- **Theorem 6.7 (convergence)** (`\label{sorozattanu}`, `banach-ruzsa-v4.tex` lines 710–716 and
724–729):
If `B : ℕ → Finset G` is a Følner sequence, then `supVal (bAverage (B i) f) → uppermostMean f`
as `i → ∞` for every `f : ℓ^∞(G, ℝ)`. -/
theorem IsFolnerSeq.tendsto_supVal_bAverage [DecidableEq G] {B : ℕ → Finset G}
    (hB : IsFolnerSeq B) (f : ℓ^∞(G, ℝ)) :
    Tendsto (fun i : ℕ ↦ supVal (bAverage (B i) f)) atTop (𝓝 (uppermostMean f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin : {i : ℕ | uppermostMean f + ε / 2 ≤ supVal (bAverage (B i) f)}.Finite := by
    by_contra hinf
    change Set.Infinite _ at hinf
    have hw := (hB.isWitness_image_of_infinite hinf).uppermostMean_eq f
    have : Nonempty (B '' {i : ℕ | uppermostMean f + ε / 2 ≤ supVal (bAverage (B i) f)}) :=
      (hinf.nonempty.image B).to_subtype
    have hge : uppermostMean f + ε / 2 ≤
        ⨅ C : B '' {i : ℕ | uppermostMean f + ε / 2 ≤ supVal (bAverage (B i) f)},
          supVal (bAverage C.1 f) := by
      refine le_ciInf ?_; rintro ⟨_, ⟨i, hi, rfl⟩⟩; exact hi
    linarith
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun i hi ↦ ?_⟩
  have hlt : supVal (bAverage (B i) f) < uppermostMean f + ε / 2 := by
    by_contra hge; push Not at hge; have := hN hge; omega
  have hge_low : uppermostMean f ≤ supVal (bAverage (B i) f) :=
    uppermostMean_le_of_isConvexTranslateComb (isConvexTranslateComb_bAverage (hB.1 i) f)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge_low)]
  linarith

/-- **Theorem 6.7 (necessity)** (`\label{sorozattanu}`, `banach-ruzsa-v4.tex` lines 718 and
731–733):
In an infinite commutative group `G`, if `B : ℕ → Finset G` is a sequence of nonempty finite sets
such that `supVal (bAverage (B i) f) → uppermostMean f` for every `f : ℓ^∞(G, ℝ)`, then `B` is a
Følner sequence. -/
theorem isFolnerSeq_of_tendsto_supVal_bAverage [Infinite G] [DecidableEq G]
    {B : ℕ → Finset G} (hB_ne : ∀ i : ℕ, (B i).Nonempty)
    (htend : ∀ f : ℓ^∞(G, ℝ),
      Tendsto (fun i : ℕ ↦ supVal (bAverage (B i) f)) atTop (𝓝 (uppermostMean f))) :
    IsFolnerSeq B := by
  refine ⟨hB_ne, fun t ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : ℕ → ℝ := fun i ↦ (((B i).image (· + t) \ B i).card : ℝ) / ((B i).card : ℝ)
  have hr_nonneg : ∀ i : ℕ, 0 ≤ r i := fun i ↦ by positivity
  have hfin : {i : ℕ | ε / 2 ≤ r i}.Finite := by
    by_contra hinf
    change Set.Infinite _ at hinf
    let I : Set ℕ := {i : ℕ | ε / 2 ≤ r i}
    have h_all : ∀ C ∈ B '' I, C.Nonempty := by rintro _ ⟨i, _, rfl⟩; exact hB_ne i
    have : Nonempty (B '' I) := (hinf.nonempty.image B).to_subtype
    have hw : IsWitness (B '' I) := by
      refine ⟨hinf.nonempty.image B, h_all, fun f ↦ ?_⟩
      apply le_antisymm
      · exact le_ciInf fun C ↦ uppermostMean_le_of_isConvexTranslateComb
          (isConvexTranslateComb_bAverage (h_all C.1 C.2) f)
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        have hev := (htend f).eventually
          (gt_mem_nhds (lt_add_of_pos_right (uppermostMean f) hδ))
        rw [eventually_atTop] at hev
        obtain ⟨N, hN⟩ := hev
        obtain ⟨i, hiI, hNi⟩ := exists_ge_of_infinite hinf N
        exact (ciInf_le (bddBelow_supVal_bAverage_on h_all f) ⟨B i, ⟨i, hiI, rfl⟩⟩).trans
          (hN i hNi).le
    have hrat := hw.satisfiesWitnessRatio
    have hT_eq := hrat.iInf_card_add_div_eq_one (Finset.insert_nonempty 0 {t})
    have hT_ge : 1 + ε / 2 ≤
        ⨅ C : B '' I, ((C.1 + ({0, t} : Finset G)).card : ℝ) / (C.1.card : ℝ) := by
      refine le_ciInf ?_
      rintro ⟨_, ⟨i, hi, rfl⟩⟩
      have hBi_pos : (0 : ℝ) < ((B i).card : ℝ) := by exact_mod_cast (hB_ne i).card_pos
      have hcard_eq :
          (((B i + ({0, t} : Finset G)).card : ℝ) / ((B i).card : ℝ)) = 1 + r i := by
        dsimp [r]
        rw [card_add_pair_zero_eq, Nat.cast_add, add_div, div_self (ne_of_gt hBi_pos)]
      rw [hcard_eq]; linarith [show ε / 2 ≤ r i from hi]
    linarith
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun i hi ↦ ?_⟩
  have hlt : r i < ε / 2 := by
    by_contra hge; push Not at hge; have := hN hge; omega
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr_nonneg i)]
  linarith

/-- **Theorem 6.7 (equivalence)** (`\label{sorozattanu}`, `banach-ruzsa-v4.tex` lines 710–718):
In an infinite commutative group `G`, a sequence `B : ℕ → Finset G` of nonempty finite sets is a
Følner sequence if and only if `supVal (bAverage (B i) f) → uppermostMean f` for every
`f : ℓ^∞(G, ℝ)`. -/
theorem isFolnerSeq_iff_tendsto_supVal_bAverage [Infinite G] [DecidableEq G]
    {B : ℕ → Finset G} (hB_ne : ∀ i : ℕ, (B i).Nonempty) :
    IsFolnerSeq B ↔
      ∀ f : ℓ^∞(G, ℝ),
        Tendsto (fun i : ℕ ↦ supVal (bAverage (B i) f)) atTop (𝓝 (uppermostMean f)) :=
  ⟨IsFolnerSeq.tendsto_supVal_bAverage, isFolnerSeq_of_tendsto_supVal_bAverage hB_ne⟩

/-- **Theorem 6.7 (countability characterization)** (`\label{sorozattanu}`, `banach-ruzsa-v4.tex`
lines 720 and 735–742):
A Følner sequence in `G` exists if and only if `G` is countable. -/
theorem exists_isFolnerSeq_iff_countable [DecidableEq G] :
    (∃ B : ℕ → Finset G, IsFolnerSeq B) ↔ Countable G := by
  classical
  constructor
  · rintro ⟨B, hB⟩
    have huniv : (Set.univ : Set G) ⊆ ⋃ i : ℕ, ((B i - B i : Finset G) : Set G) := by
      intro t _
      obtain ⟨i, hi⟩ := ((hB.2 t).eventually (gt_mem_nhds zero_lt_one)).exists
      have hBi_pos : (0 : ℝ) < ((B i).card : ℝ) := by exact_mod_cast (hB.1 i).card_pos
      have hlt_card : ((B i).image (· + t) \ B i).card < (B i).card := by
        have h1 : (((B i).image (· + t) \ B i).card : ℝ) < ((B i).card : ℝ) := by
          simpa using (div_lt_iff₀ hBi_pos).mp hi
        exact_mod_cast h1
      have hnot_disj : ¬Disjoint ((B i).image (· + t)) (B i) := by
        intro hdisj
        rw [Finset.sdiff_eq_self_of_disjoint hdisj,
          Finset.card_image_of_injective _ (add_left_injective t)] at hlt_card
        exact lt_irrefl _ hlt_card
      obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp hnot_disj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx₁
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have ht_eq : t = (b + t) - b := by abel
      rw [ht_eq]; exact Finset.sub_mem_sub hx₂ hb
    exact Set.countable_univ_iff.mp
      ((Set.countable_iUnion fun i ↦ (B i - B i).countable_toSet).mono huniv)
  · intro hG
    obtain ⟨g, hg⟩ := exists_surjective_nat G
    let T : ℕ → Finset G := fun k ↦ insert 0 ((Finset.range (k + 1)).image g)
    have hex : ∀ k : ℕ, ∃ Bk : Finset G,
        Bk.Nonempty ∧ ((T k + Bk).card : ℝ) / (Bk.card : ℝ) < 1 + 1 / ((k : ℝ) + 1) :=
      fun k ↦ exists_finset_card_add_div_lt (T k) (by positivity)
    let B : ℕ → Finset G := fun k ↦ Classical.choose (hex k)
    have hB_ne : ∀ k : ℕ, (B k).Nonempty := fun k ↦ (Classical.choose_spec (hex k)).1
    have hB_lt : ∀ k : ℕ, ((T k + B k).card : ℝ) / ((B k).card : ℝ) < 1 + 1 / ((k : ℝ) + 1) :=
      fun k ↦ (Classical.choose_spec (hex k)).2
    refine ⟨B, hB_ne, fun t ↦ ?_⟩
    obtain ⟨m, rfl⟩ := hg t
    have hbound : ∀ k : ℕ, m ≤ k →
        (((B k).image (· + g m) \ B k).card : ℝ) / ((B k).card : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
      intro k hmk
      have hsub : B k + ({0, g m} : Finset G) ⊆ T k + B k := by
        rw [add_comm (T k) (B k)]
        refine Finset.add_subset_add_left fun x hx ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩)
      have hBk_pos : (0 : ℝ) < ((B k).card : ℝ) := by exact_mod_cast (hB_ne k).card_pos
      have hcard_le :
          ((B k).card : ℝ) + (((B k).image (· + g m) \ B k).card : ℝ) ≤
            ((T k + B k).card : ℝ) := by
        have hnat := (card_add_pair_zero_eq (B k) (g m)).symm.le.trans (Finset.card_le_card hsub)
        exact_mod_cast hnat
      have hdiv_le :
          1 + (((B k).image (· + g m) \ B k).card : ℝ) / ((B k).card : ℝ) ≤
            ((T k + B k).card : ℝ) / ((B k).card : ℝ) := by
        rw [← div_self (ne_of_gt hBk_pos), ← add_div]
        exact div_le_div_of_nonneg_right hcard_le hBk_pos.le
      linarith [hB_lt k]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun _ ↦ by positivity)
      (eventually_atTop.mpr ⟨m, hbound⟩)

/-! ### Section 10: Uppermost and lowest densities (Definition 10.1, Theorems 10.2, 10.3, 10.5) -/

/-- **Definition 10.1** (`banach-ruzsa-v4.tex` lines 1081–1085):
The *uppermost density* `d*(A) = M*(1_A)` induced by the uppermost mean. -/
def uppermostDensity (A : Set G) : ℝ :=
  uppermostMean (indicator A)

theorem uppermostDensity_def (A : Set G) :
    uppermostDensity A = uppermostMean (indicator A) := by
  rfl

/-- **Definition 10.1** (`banach-ruzsa-v4.tex` lines 1081–1085):
The *lowest density* `d_*(A) = M_*(1_A)` induced by the lowest mean. -/
def lowestDensity (A : Set G) : ℝ :=
  lowestMean (indicator A)

theorem lowestDensity_def (A : Set G) :
    lowestDensity A = lowestMean (indicator A) := by
  rfl

/-- Pointwise formula for `(1_A | B)(t) = |{b ∈ B | b + t ∈ A}| / |B|`
(`banach-ruzsa-v4.tex` lines 1088 and 1108). -/
theorem bAverage_indicator_apply (B : Finset G) (A : Set G) (t : G)
    [DecidablePred (fun b : G ↦ b + t ∈ A)] :
    bAverage B (indicator A) t =
      ((B.filter (fun b ↦ b + t ∈ A)).card : ℝ) / (B.card : ℝ) := by
  rw [bAverage_apply, inv_mul_eq_div]
  congr 1
  have heq : (∑ b ∈ B, indicator A (b + t)) =
      ∑ b ∈ B, if b + t ∈ A then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h : b + t ∈ A <;> simp [h]
  rw [heq, Finset.sum_boole]

/-- **Theorem 10.2 (part 1)** (`\label{umd}`, `banach-ruzsa-v4.tex` lines 1087–1091):
`d*(A) = inf_{B ⋐ G} sup_t (1_A | B)(t)`. -/
theorem uppermostDensity_eq_iInf_supVal_bAverage (A : Set G) :
    uppermostDensity A =
      ⨅ B : {B : Finset G // B.Nonempty}, supVal (bAverage B.1 (indicator A)) :=
  uppermostMean_eq_iInf_supVal_bAverage (indicator A)

/-- **Theorem 10.2 (part 2)** (`\label{umd}`, `banach-ruzsa-v4.tex` lines 1087–1091):
`d*(A) = E(1_A) = inf_{X ⋐ G} sup_{B ⋐ G} |A ∩ B| / |B + X|`. -/
theorem uppermostDensity_eq_expansionPseudomean [DecidableEq G] (A : Set G) :
    uppermostDensity A = expansionPseudomean (indicator A) :=
  uppermostMean_eq_expansionPseudomean_of_nonneg (indicator_nonneg A)

/-- Dual formula for the lowest density `d_*(A) = sup_{B ⋐ G} inf_t (1_A | B)(t)`. -/
theorem lowestDensity_eq_iSup_infVal_bAverage (A : Set G) :
    lowestDensity A =
      ⨆ B : {B : Finset G // B.Nonempty}, infVal (bAverage B.1 (indicator A)) :=
  lowestMean_eq_iSup_infVal_bAverage (indicator A)

/-- **Theorem 10.3 (sufficiency)** (`\label{umdwitness}`, `banach-ruzsa-v4.tex` lines 1106–1108):
If `ℬ` is a witness, then `d*(A) = ⨅ B : ℬ, supVal (bAverage B.1 (indicator A))` for every
`A ⊆ G`. -/
theorem IsWitness.uppermostDensity_eq {ℬ : Set (Finset G)} (h : IsWitness ℬ) (A : Set G) :
    uppermostDensity A = ⨅ B : ℬ, supVal (bAverage B.1 (indicator A)) :=
  h.uppermostMean_eq (indicator A)

theorem SatisfiesWitnessRatio.uppermostDensity_eq [DecidableEq G] {ℬ : Set (Finset G)}
    (h : SatisfiesWitnessRatio ℬ) (A : Set G) :
    uppermostDensity A = ⨅ B : ℬ, supVal (bAverage B.1 (indicator A)) :=
  h.isWitness.uppermostDensity_eq A

/-- **Theorem 10.3 (necessity)** (`\label{umdwitness}`, `banach-ruzsa-v4.tex` lines 1109 and
1137–1164):
In an infinite commutative group `G`, if `ℬ` is a nonempty collection of nonempty finite sets such
that `d*(A) = ⨅ B : ℬ, supVal (bAverage B.1 (indicator A))` for every subset `A ⊆ G`, then `ℬ`
satisfies `SatisfiesWitnessRatio ℬ` (and is therefore a witness for all bounded functions). -/
theorem satisfiesWitnessRatio_of_forall_uppermostDensity_eq [Infinite G] [DecidableEq G]
    {ℬ : Set (Finset G)} (h_ne : ℬ.Nonempty) (h_all : ∀ B ∈ ℬ, B.Nonempty)
    (hA : ∀ A : Set G, uppermostDensity A = ⨅ B : ℬ, supVal (bAverage B.1 (indicator A))) :
    SatisfiesWitnessRatio ℬ := by
  classical
  refine ⟨h_ne, h_all, fun T hT ↦ ?_⟩
  have : Nonempty ℬ := h_ne.to_subtype
  have hge_one : (1 : ℝ) ≤ ⨅ B : ℬ, ((B.1 + T).card : ℝ) / (B.1.card : ℝ) :=
    le_ciInf fun B ↦ one_le_card_add_div (h_all B.1 B.2) hT
  by_contra hne
  have hc_gt : 1 < ⨅ B : ℬ, ((B.1 + T).card : ℝ) / (B.1.card : ℝ) :=
    lt_of_le_of_ne hge_one (Ne.symm hne)
  set c : ℝ := ⨅ B : ℬ, ((B.1 + T).card : ℝ) / (B.1.card : ℝ)
  obtain ⟨t₀, ht₀⟩ := id hT
  let T' : Finset G := T.image (· - t₀)
  have h0_mem : (0 : G) ∈ T' := Finset.mem_image.mpr ⟨t₀, ht₀, sub_self t₀⟩
  have hBT'_card : ∀ B : Finset G, (B + T').card = (B + T).card :=
    fun B ↦ card_add_image_sub B T t₀
  obtain ⟨Y, hY_tile, hTY_lt⟩ := exists_tile_card_add_div_lt T' (sub_pos.mpr hc_gt)
  obtain ⟨Z, hYZ⟩ := isTile_iff.mp hY_tile
  rw [add_sub_cancel] at hTY_lt
  set c' : ℝ := ((T' + Y).card : ℝ) / (Y.card : ℝ)
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hYZ.nonempty.card_pos
  have hc'_pos : 0 < c' := by
    have hT'_ne : T'.Nonempty := ⟨0, h0_mem⟩
    have hTY_ne : (T' + Y).Nonempty := hT'_ne.add hYZ.nonempty
    have hTY_pos : (0 : ℝ) < ((T' + Y).card : ℝ) := by exact_mod_cast hTY_ne.card_pos
    exact div_pos hTY_pos hY_pos
  obtain ⟨t, hdisj⟩ := exists_disjoint_translates_of_finset_family ℬ (T' - Y)
  let S₀ : ℬ → Finset G := fun B ↦ B.1.image (· + t B)
  have hB_unique : ∀ {B₁ B₂ : ℬ} {z : G},
      (∃ y ∈ Y, y + z ∈ S₀ B₁) → (∃ y ∈ Y, y + z ∈ S₀ B₂) → B₁ = B₂ := by
    rintro B₁ B₂ z ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
    by_contra hneB
    obtain ⟨b₁, hb₁, hb₁_eq⟩ := Finset.mem_image.mp h₁
    obtain ⟨b₂, hb₂, hb₂_eq⟩ := Finset.mem_image.mp h₂
    have hz₁ : z ∈ (((B₁.1 + (T' - Y) : Finset G) : Set G).image (· + t B₁)) := by
      refine ⟨b₁ + (0 - y₁), Finset.add_mem_add hb₁ (Finset.sub_mem_sub h0_mem hy₁), ?_⟩
      change (b₁ + (0 - y₁)) + t B₁ = z
      calc
        (b₁ + (0 - y₁)) + t B₁ = (b₁ + t B₁) - y₁ := by abel
        _ = (y₁ + z) - y₁ := by rw [hb₁_eq]
        _ = z := add_sub_cancel_left y₁ z
    have hz₂ : z ∈ (((B₂.1 + (T' - Y) : Finset G) : Set G).image (· + t B₂)) := by
      refine ⟨b₂ + (0 - y₂), Finset.add_mem_add hb₂ (Finset.sub_mem_sub h0_mem hy₂), ?_⟩
      change (b₂ + (0 - y₂)) + t B₂ = z
      calc
        (b₂ + (0 - y₂)) + t B₂ = (b₂ + t B₂) - y₂ := by abel
        _ = (y₂ + z) - y₂ := by rw [hb₂_eq]
        _ = z := add_sub_cancel_left y₂ z
    have hd : Disjoint (((B₁.1 + (T' - Y) : Finset G) : Set G).image (· + t B₁))
        (((B₂.1 + (T' - Y) : Finset G) : Set G).image (· + t B₂)) := hdisj hneB
    exact Set.disjoint_left.mp hd hz₁ hz₂
  obtain ⟨y₀, hy₀⟩ := hYZ.nonempty
  obtain ⟨a, ha_sub_mem, ha_mem_S₀⟩ :
      ∃ a : G → G, (∀ z : G, a z - z ∈ Y) ∧
        (∀ (B : ℬ) {z : G}, (∃ y ∈ Y, y + z ∈ S₀ B) → a z ∈ S₀ B) := by
    let ysel : G → G := fun z ↦
      if hex : ∃ B : ℬ, ∃ y ∈ Y, y + z ∈ S₀ B then
        Classical.choose (Classical.choose_spec hex)
      else y₀
    refine ⟨fun z ↦ ysel z + z, fun z ↦ ?_, fun B z hz ↦ ?_⟩
    · rw [add_sub_cancel_right]
      dsimp only [ysel]; split_ifs with hex
      · exact (Classical.choose_spec (Classical.choose_spec hex)).1
      · exact hy₀
    · have hex : ∃ B' : ℬ, ∃ y ∈ Y, y + z ∈ S₀ B' := ⟨B, hz⟩
      have hBeq : Classical.choose hex = B := hB_unique (Classical.choose_spec hex) hz
      have hspec := (Classical.choose_spec (Classical.choose_spec hex)).2
      have hay : ysel z + z = Classical.choose (Classical.choose_spec hex) + z := by
        dsimp only [ysel]; rw [dite_eq_left hex]
      dsimp only; rw [hay, ← hBeq]; exact hspec
  have htileCenter_a : ∀ {z : G}, z ∈ Z → hYZ.tileCenter (a z) = z :=
    fun hz ↦ (hYZ.tileCenter_eq_iff hz).mpr (ha_sub_mem _)
  let A : Set G := a '' Z
  have hmem_A_iff : ∀ x : G, x ∈ A ↔ a (hYZ.tileCenter x) = x := fun x ↦
    ⟨by rintro ⟨z, hz, rfl⟩; rw [htileCenter_a hz],
     fun hx ↦ ⟨hYZ.tileCenter x, hYZ.tileCenter_mem x, hx⟩⟩
  obtain ⟨F, hF_def⟩ : ∃ F : G × G → ℝ,
      ∀ w x : G, F (w, x) = if w = a (hYZ.tileCenter x) then (Y.card : ℝ)⁻¹ else 0 :=
    ⟨fun p ↦ if p.1 = a (hYZ.tileCenter p.2) then (Y.card : ℝ)⁻¹ else 0, fun _ _ ↦ rfl⟩
  have hF_supp : ∀ w x : G, F (w, x) ≠ 0 → w - x ∈ Y - Y := fun w x hne ↦ by
    have hw : w = a (hYZ.tileCenter x) := by
      by_contra hnot; apply hne; rw [hF_def, ite_eq_right hnot]
    have heq : w - x = (w - hYZ.tileCenter x) - (x - hYZ.tileCenter x) := by abel
    rw [heq]; refine Finset.sub_mem_sub ?_ (hYZ.sub_tileCenter_mem x)
    rw [hw]; exact ha_sub_mem (hYZ.tileCenter x)
  have hcomm_A : IsCommarginal (indicator A) (const G (Y.card : ℝ)⁻¹) := by
    rw [isCommarginal_iff_finset]
    refine ⟨F, Y - Y, ⟨(Y.card : ℝ)⁻¹, ?_⟩, hF_supp, fun w ↦ ?_, fun x ↦ ?_⟩
    · rintro _ ⟨⟨w, x⟩, rfl⟩; dsimp only; rw [hF_def]; split_ifs
      · rw [abs_of_pos (inv_pos.mpr hY_pos)]
      · rw [abs_zero]; exact inv_nonneg.mpr hY_pos.le
    · by_cases hw : w ∈ A
      · rw [indicator_apply_of_mem hw]
        have hw_eq : a (hYZ.tileCenter w) = w := (hmem_A_iff w).mp hw
        have hz₀ : hYZ.tileCenter w ∈ Z := hYZ.tileCenter_mem w
        have hiff : ∀ b : G,
            w = a (hYZ.tileCenter (w - b)) ↔
              b ∈ Y.image (fun y ↦ w - (y + hYZ.tileCenter w)) := fun b ↦ by
          rw [Finset.mem_image]
          constructor
          · intro hwb
            have htc : hYZ.tileCenter (w - b) = hYZ.tileCenter w := by
              have h1 := htileCenter_a (hYZ.tileCenter_mem (w - b))
              rw [← hwb] at h1; exact h1.symm
            refine ⟨(w - b) - hYZ.tileCenter w, ?_, by abel⟩
            rw [← htc]; exact hYZ.sub_tileCenter_mem (w - b)
          · rintro ⟨y, hy, rfl⟩
            have hsub : w - (w - (y + hYZ.tileCenter w)) = y + hYZ.tileCenter w := by abel
            rw [hsub]
            have htc : hYZ.tileCenter (y + hYZ.tileCenter w) = hYZ.tileCenter w :=
              (hYZ.tileCenter_eq_iff hz₀).mpr (by simpa using hy)
            rw [htc, hw_eq]
        let S_w : Finset G := Y.image (fun y ↦ w - (y + hYZ.tileCenter w))
        have hSw_sub : S_w ⊆ Y - Y := fun b hb ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          have heq : w - (y + hYZ.tileCenter w) = (w - hYZ.tileCenter w) - y := by abel
          rw [heq]; exact Finset.sub_mem_sub (hYZ.sub_tileCenter_mem w) hy
        have hSw_card : S_w.card = Y.card :=
          Finset.card_image_of_injective Y fun _ _ h ↦
            add_left_injective (hYZ.tileCenter w) (sub_right_injective h)
        have hsum_eq : (∑ b ∈ Y - Y, F (w, w - b)) = ∑ _b ∈ S_w, (Y.card : ℝ)⁻¹ := by
          simp_rw [hF_def, hiff]; rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSw_sub]
        rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, hSw_card, mul_inv_cancel₀ (ne_of_gt hY_pos)]
      · rw [indicator_apply_of_notMem hw]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [hF_def]
        exact ite_eq_right fun hwb ↦
          hw ⟨hYZ.tileCenter (w - b), hYZ.tileCenter_mem (w - b), hwb.symm⟩
    · have hmem : a (hYZ.tileCenter x) - x ∈ Y - Y := by
        have heq : a (hYZ.tileCenter x) - x =
            (a (hYZ.tileCenter x) - hYZ.tileCenter x) - (x - hYZ.tileCenter x) := by abel
        rw [heq]
        exact Finset.sub_mem_sub (ha_sub_mem (hYZ.tileCenter x)) (hYZ.sub_tileCenter_mem x)
      have hsum_eq : (∑ b ∈ Y - Y, F (b + x, x)) =
          ∑ b ∈ Y - Y, if b = a (hYZ.tileCenter x) - x then (Y.card : ℝ)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hF_def]
        exact if_congr ⟨fun h ↦ by rw [← h, add_sub_cancel_right],
          fun h ↦ by rw [h, sub_add_cancel]⟩ rfl rfl
      rw [hsum_eq, Finset.sum_ite_eq' (Y - Y) (a (hYZ.tileCenter x) - x),
        ite_eq_left hmem, const_apply]
  have hdA : uppermostDensity A = (Y.card : ℝ)⁻¹ := by
    rw [uppermostDensity_def, hcomm_A.upperMean_eq isUpperMean_uppermostMean,
      isUpperMean_uppermostMean.norming]
  have h_sup_ge : ∀ B : ℬ, (c / c') * (Y.card : ℝ)⁻¹ ≤
      supVal (bAverage B.1 (indicator A)) := fun B ↦ by
    have hB_ne : B.1.Nonempty := h_all B.1 B.2
    have hB_pos : (0 : ℝ) < (B.1.card : ℝ) := by exact_mod_cast hB_ne.card_pos
    let AF : Finset G := (B.1.filter (fun b ↦ b + t B ∈ A)).image (· + t B)
    have hAF_card : AF.card = (B.1.filter (fun b ↦ b + t B ∈ A)).card :=
      Finset.card_image_of_injective _ (add_left_injective (t B))
    let Z_B : Finset G := (S₀ B).image hYZ.tileCenter
    have hZB_sub : Z_B ⊆ AF.image hYZ.tileCenter := fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hex_y : ∃ y ∈ Y, y + hYZ.tileCenter x ∈ S₀ B :=
        ⟨x - hYZ.tileCenter x, hYZ.sub_tileCenter_mem x, by rw [sub_add_cancel]; exact hx⟩
      have ha_S₀ : a (hYZ.tileCenter x) ∈ S₀ B := ha_mem_S₀ B hex_y
      obtain ⟨b, hb, hb_eq⟩ := Finset.mem_image.mp ha_S₀
      have ha_A : b + t B ∈ A := by
        rw [hb_eq]; exact ⟨hYZ.tileCenter x, hYZ.tileCenter_mem x, rfl⟩
      have ha_AF : a (hYZ.tileCenter x) ∈ AF :=
        Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ha_A⟩, hb_eq⟩
      rw [← htileCenter_a (hYZ.tileCenter_mem x)]
      exact Finset.mem_image_of_mem hYZ.tileCenter ha_AF
    have hZB_card_le : Z_B.card ≤ (B.1.filter (fun b ↦ b + t B ∈ A)).card :=
      (Finset.card_le_card hZB_sub).trans (Finset.card_image_le.trans hAF_card.le)
    have hS₀T'_sub : S₀ B + T' ⊆ Z_B + (T' + Y) := fun w hw ↦ by
      obtain ⟨x, hx, s, hs, rfl⟩ := Finset.mem_add.mp hw
      have hxz : x - hYZ.tileCenter x ∈ Y := hYZ.sub_tileCenter_mem x
      have hzZB : hYZ.tileCenter x ∈ Z_B := Finset.mem_image_of_mem _ hx
      have heq : x + s = hYZ.tileCenter x + (s + (x - hYZ.tileCenter x)) := by abel
      rw [heq]; exact Finset.add_mem_add hzZB (Finset.add_mem_add hs hxz)
    have hBT_card_le :
        (B.1 + T).card ≤ (B.1.filter (fun b ↦ b + t B ∈ A)).card * (T' + Y).card := by
      have hS₀T'_card : (S₀ B + T').card = (B.1 + T).card := by
        have heq : S₀ B + T' = (B.1 + T').image (· + t B) := by
          ext w; simp only [S₀, Finset.mem_add, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨b, hb, rfl⟩, s, hs, rfl⟩; exact ⟨b + s, ⟨b, hb, s, hs, rfl⟩, by abel⟩
          · rintro ⟨_, ⟨b, hb, s, hs, rfl⟩, rfl⟩; exact ⟨b + t B, ⟨b, hb, rfl⟩, s, hs, by abel⟩
        rw [heq, Finset.card_image_of_injective _ (add_left_injective (t B)), hBT'_card]
      rw [← hS₀T'_card]
      exact (Finset.card_le_card hS₀T'_sub).trans
        (Finset.card_add_le.trans (Nat.mul_le_mul_right _ hZB_card_le))
    have hBT_real :
        c * (B.1.card : ℝ) ≤
          ((B.1.filter (fun b ↦ b + t B ∈ A)).card : ℝ) * (c' * (Y.card : ℝ)) := by
      have hc_le : c * (B.1.card : ℝ) ≤ ((B.1 + T).card : ℝ) :=
        (le_div_iff₀ hB_pos).mp (ciInf_le (bddBelow_card_add_div h_all hT) B)
      have hc'_eq : c' * (Y.card : ℝ) = ((T' + Y).card : ℝ) :=
        div_mul_cancel₀ _ (ne_of_gt hY_pos)
      rw [hc'_eq]; exact hc_le.trans (by exact_mod_cast hBT_card_le)
    have hbAvg_ge : (c / c') * (Y.card : ℝ)⁻¹ ≤ bAverage B.1 (indicator A) (t B) := by
      rw [bAverage_indicator_apply, ← div_eq_mul_inv, div_div,
        div_le_div_iff₀ (mul_pos hc'_pos hY_pos) hB_pos]
      exact hBT_real
    exact hbAvg_ge.trans (le_supVal (bAverage B.1 (indicator A)) (t B))
  have hdA_ge : (c / c') * (Y.card : ℝ)⁻¹ ≤ uppermostDensity A := by
    rw [hA A]; exact le_ciInf h_sup_ge
  rw [hdA] at hdA_ge
  have hcc'_le : c / c' ≤ 1 :=
    le_of_mul_le_mul_right (by simpa using hdA_ge) (inv_pos.mpr hY_pos)
  have hc_le_c' : c ≤ c' := (div_le_one hc'_pos).mp hcc'_le
  linarith

/-- **Theorem 10.3 (equivalence)** (`\label{umdwitness}`, `banach-ruzsa-v4.tex` lines 1106–1110):
In an infinite commutative group `G`, a nonempty family `ℬ` of nonempty finite sets witnesses the
uppermost density `d*(A)` for every subset `A ⊆ G` if and only if `ℬ` is a witness for all bounded
functions (`IsWitness ℬ`). -/
theorem forall_uppermostDensity_eq_iff_isWitness [Infinite G]
    {ℬ : Set (Finset G)} (h_ne : ℬ.Nonempty) (h_all : ∀ B ∈ ℬ, B.Nonempty) :
    (∀ A : Set G, uppermostDensity A = ⨅ B : ℬ, supVal (bAverage B.1 (indicator A))) ↔
      IsWitness ℬ := by
  classical
  exact ⟨fun h ↦ (satisfiesWitnessRatio_of_forall_uppermostDensity_eq h_ne h_all h).isWitness,
    IsWitness.uppermostDensity_eq⟩

/-- **Theorem 10.5** (`banach-ruzsa-v4.tex` lines 1170–1178):
If `B : ℕ → Finset G` is a Følner sequence, then
`supVal (bAverage (B i) (indicator A)) → uppermostDensity A` as `i → ∞` for every subset `A ⊆ G`. -/
theorem IsFolnerSeq.tendsto_uppermostDensity [DecidableEq G] {B : ℕ → Finset G}
    (hB : IsFolnerSeq B) (A : Set G) :
    Tendsto (fun i : ℕ ↦ supVal (bAverage (B i) (indicator A))) atTop (𝓝 (uppermostDensity A)) :=
  hB.tendsto_supVal_bAverage (indicator A)

end Papers.arxiv_2511_18064
