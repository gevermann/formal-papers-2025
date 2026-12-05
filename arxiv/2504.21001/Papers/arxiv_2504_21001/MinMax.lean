module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Cesar dos Santos Filho, "Regular
   orders on triangular fuzzy numbers and the weak law of trichotomy", arXiv:2504.21001 (v1),
   https://arxiv.org/abs/2504.21001v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21001.OrderDefs

import Mathlib.Tactic.Linarith

/-!
# MIN-MAX Operators, Zadeh Extension, Klir–Yuan Order, and Regularity

This module formalizes Zadeh's `MIN` and `MAX` operators on `FuzzyNumber`, establishes their
coincidence with `FuzzySet.zadehExtensionMembership` and their level-set formulas, characterizes
when `MIN(α, β)` and `MAX(α, β)` are triangular fuzzy numbers (`prop:TFNcomparaveis`), defines
the Klir–Yuan partial order `≤_KY`, and defines `MIN-MAX` compatibility
(`def:CompatibilidadeMinMax`) and regular orders (`def:OrdemRegular`).

## Main declarations

- `TriangularFuzzy.fuzzyMin`, `TriangularFuzzy.fuzzyMax`: Zadeh `MIN` and `MAX` on `FuzzyNumber`.
- `TriangularFuzzy.fuzzyMin_apply_eq_zadehExtension`,
  `TriangularFuzzy.fuzzyMax_apply_eq_zadehExtension`: pointwise Zadeh extension identities.
- `TriangularFuzzy.klirYuanRel`, `TriangularFuzzy.klirYuanRel_isPartialOrder`: Klir–Yuan order.
- `TriangularFuzzy.prop_TFNcomparaveis_repaired`,
  `TriangularFuzzy.fuzzyMin_eq_left_iff`,
  `TriangularFuzzy.prop_TFNcomparaveis_literal_counterexample`: full characterization of when
  `MIN`/`MAX` remain triangular, repairing the omitted `a = b` cases of `prop:TFNcomparaveis`.
- `TriangularFuzzy.IsMinMaxCompatible`, `TriangularFuzzy.IsRegularOrder`,
  `TriangularFuzzy.IsRegularOrder.isReasonableRankingMethod`.

## Source correspondence

Formalizes Section 2 (`sec:DefinicoesBasicas`) `MIN`/`MAX` extension, `def:CompatibilidadeMinMax`,
`prop:TFNcomparaveis`, Klir–Yuan partial order, `def:OrdemRegular`, and the remark connecting
regular orders to reasonable ranking methods (arXiv:2504.21001v1).

## Formalization Notes

- `prop:TFNcomparaveis` (ii)-(iii): under only `a ≤ b`, pairs with `a = b` outside
  `a₁ < b₁ < b₂ < a₂` (such as `α = (0, 1, 2)` and `β = (0, 1, 1)`, or `α = (0.5, 1, 2)` and
  `β = (0, 1, 3)`) still satisfy `MIN(α, β), MAX(α, β) ∈ 𝕋`, refuting literal (iii). The
  repaired statement distinguishes `a = b` from `a < b` while preserving
  `MIN(α, β) = α ↔ α ≤_KY β`.
-/

namespace Papers.arxiv_2504_21001

@[expose] public section

namespace TriangularFuzzy

open Filter PaperLib
open scoped Topology

private lemma zero_mem_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
private lemma one_mem_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- Zadeh `MIN(X, Y)` on `FuzzyNumber`, reconstructed from levelwise minima of lower and upper
endpoints. -/
noncomputable def fuzzyMin (X Y : FuzzyNumber) : FuzzyNumber :=
  FuzzyNumber.ofLevelBounds
    (fun α ↦ min (X.lower α) (Y.lower α))
    (fun α ↦ min (X.upper α) (Y.upper α))
    (fun _ hα ↦ min_le_min (X.lower_le_upper hα.2) (Y.lower_le_upper hα.2))
    (fun _ _ _ hγ hβγ ↦ min_le_min (X.lower_le_lower_of_le hβγ hγ.2)
      (Y.lower_le_lower_of_le hβγ hγ.2))
    (fun _ _ _ hγ hβγ ↦ min_le_min (X.upper_le_upper_of_le hβγ hγ.2)
      (Y.upper_le_upper_of_le hβγ hγ.2))
    (fun _ hα ↦ (X.tendsto_lower_nhdsLT hα).min (Y.tendsto_lower_nhdsLT hα))
    (fun _ hα ↦ (X.tendsto_upper_nhdsLT hα).min (Y.tendsto_upper_nhdsLT hα))
    (X.tendsto_lower_nhdsGT_zero.min Y.tendsto_lower_nhdsGT_zero)
    (X.tendsto_upper_nhdsGT_zero.min Y.tendsto_upper_nhdsGT_zero)

/-- Zadeh `MAX(X, Y)` on `FuzzyNumber`, reconstructed from levelwise maxima of lower and upper
endpoints. -/
noncomputable def fuzzyMax (X Y : FuzzyNumber) : FuzzyNumber :=
  FuzzyNumber.ofLevelBounds
    (fun α ↦ max (X.lower α) (Y.lower α))
    (fun α ↦ max (X.upper α) (Y.upper α))
    (fun _ hα ↦ max_le_max (X.lower_le_upper hα.2) (Y.lower_le_upper hα.2))
    (fun _ _ _ hγ hβγ ↦ max_le_max (X.lower_le_lower_of_le hβγ hγ.2)
      (Y.lower_le_lower_of_le hβγ hγ.2))
    (fun _ _ _ hγ hβγ ↦ max_le_max (X.upper_le_upper_of_le hβγ hγ.2)
      (Y.upper_le_upper_of_le hβγ hγ.2))
    (fun _ hα ↦ (X.tendsto_lower_nhdsLT hα).max (Y.tendsto_lower_nhdsLT hα))
    (fun _ hα ↦ (X.tendsto_upper_nhdsLT hα).max (Y.tendsto_upper_nhdsLT hα))
    (X.tendsto_lower_nhdsGT_zero.max Y.tendsto_lower_nhdsGT_zero)
    (X.tendsto_upper_nhdsGT_zero.max Y.tendsto_upper_nhdsGT_zero)

@[simp]
lemma lower_fuzzyMin (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (fuzzyMin X Y).lower α = min (X.lower α) (Y.lower α) :=
  FuzzyNumber.lower_ofLevelBounds hα

@[simp]
lemma upper_fuzzyMin (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (fuzzyMin X Y).upper α = min (X.upper α) (Y.upper α) :=
  FuzzyNumber.upper_ofLevelBounds hα

@[simp]
lemma lower_fuzzyMax (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (fuzzyMax X Y).lower α = max (X.lower α) (Y.lower α) :=
  FuzzyNumber.lower_ofLevelBounds hα

@[simp]
lemma upper_fuzzyMax (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (fuzzyMax X Y).upper α = max (X.upper α) (Y.upper α) :=
  FuzzyNumber.upper_ofLevelBounds hα

lemma levelSet_fuzzyMin (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (fuzzyMin X Y).levelSet α =
      Set.Icc (min (X.lower α) (Y.lower α)) (min (X.upper α) (Y.upper α)) :=
  FuzzyNumber.levelSet_ofLevelBounds hα

lemma levelSet_fuzzyMax (X Y : FuzzyNumber) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (fuzzyMax X Y).levelSet α =
      Set.Icc (max (X.lower α) (Y.lower α)) (max (X.upper α) (Y.upper α)) :=
  FuzzyNumber.levelSet_ofLevelBounds hα

private lemma fuzzyNumber_eq_zero_of_notMem_zeroCut (X : FuzzyNumber) {t : ℝ}
    (ht : t ∉ X.levelSet 0) : X t = 0 := by
  have hnot : t ∉ FuzzySet.fuzzySupport X Set.univ := fun hs ↦
    ht (X.levelSet_zero ▸ subset_closure hs)
  have hle : X t ≤ 0 := by
    by_contra hpos
    exact hnot (FuzzySet.mem_fuzzySupport.mpr ⟨Set.mem_univ t, not_le.mp hpos⟩)
  exact le_antisymm hle (X.nonneg t)

private lemma zadehExtension_univ_eq_zeroCut (X Y : FuzzyNumber)
    (g : (Bool → ℝ) → ℝ) (hg_surj : Function.Surjective g) (z : ℝ) :
    FuzzySet.zadehExtensionMembership (fun b : Bool ↦ cond b (X : ℝ → ℝ) (Y : ℝ → ℝ))
      (fun _ ↦ Set.univ) g z =
    FuzzySet.zadehExtensionMembership (fun b : Bool ↦ cond b (X : ℝ → ℝ) (Y : ℝ → ℝ))
      (fun b : Bool ↦ cond b (X.levelSet 0) (Y.levelSet 0)) g z := by
  classical
  let μ : Bool → ℝ → ℝ := fun b ↦ cond b (X : ℝ → ℝ) (Y : ℝ → ℝ)
  let Z : Bool → Set ℝ := fun b ↦ cond b (X.levelSet 0) (Y.levelSet 0)
  let f : (Bool → ℝ) → ℝ := fun v ↦
    Finset.univ.inf' Finset.univ_nonempty (fun b ↦ μ b (v b))
  have hf_bounds : ∀ v : Bool → ℝ, 0 ≤ f v ∧ f v ≤ 1 := by
    intro v
    have h0 : 0 ≤ f v := (Finset.le_inf'_iff _ _).mpr fun b _ ↦ by
      cases b <;> simp [μ, FuzzyNumber.nonneg]
    have h1 : f v ≤ 1 := (Finset.inf'_le _ (Finset.mem_univ true)).trans (by
      simp [μ, FuzzyNumber.le_one])
    exact ⟨h0, h1⟩
  have hf_zero : ∀ v : Bool → ℝ, v ∉ Set.pi Set.univ Z → f v = 0 := by
    intro v hv
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hv
    rcases hv with ⟨b, hb⟩
    refine le_antisymm ?_ (hf_bounds v).1
    refine (Finset.inf'_le (fun b ↦ μ b (v b)) (Finset.mem_univ b)).trans_eq ?_
    cases b
    · exact fuzzyNumber_eq_zero_of_notMem_zeroCut Y hb
    · exact fuzzyNumber_eq_zero_of_notMem_zeroCut X hb
  rw [FuzzySet.zadehExtensionMembership_apply, FuzzySet.zadehExtensionMembership_apply]
  obtain ⟨v₀, hv₀⟩ := hg_surj z
  have hne_univ : (Set.pi Set.univ (fun _ : Bool ↦ (Set.univ : Set ℝ)) ∩ g ⁻¹' {z}).Nonempty :=
    ⟨v₀, fun _ _ ↦ Set.mem_univ _, hv₀⟩
  rw [FuzzySet.extensionMembership_of_nonempty hne_univ]
  by_cases hne_Z : (Set.pi Set.univ Z ∩ g ⁻¹' {z}).Nonempty
  · rw [FuzzySet.extensionMembership_of_nonempty hne_Z]
    have hbdd : BddAbove (f '' (Set.pi Set.univ (fun _ ↦ Set.univ) ∩ g ⁻¹' {z})) :=
      ⟨1, by rintro _ ⟨v, _, rfl⟩; exact (hf_bounds v).2⟩
    have hbddZ : BddAbove (f '' (Set.pi Set.univ Z ∩ g ⁻¹' {z})) :=
      ⟨1, by rintro _ ⟨v, _, rfl⟩; exact (hf_bounds v).2⟩
    refine le_antisymm (csSup_le (hne_univ.image f) ?_) (csSup_le_csSup hbdd (hne_Z.image f) ?_)
    · rintro _ ⟨v, ⟨_, hvg⟩, rfl⟩
      by_cases hvZ : v ∈ Set.pi Set.univ Z
      · exact le_csSup hbddZ ⟨v, ⟨hvZ, hvg⟩, rfl⟩
      · change f v ≤ _
        rw [hf_zero v hvZ]
        obtain ⟨w, hwZ, hwg⟩ := hne_Z
        change 0 ≤ sSup (f '' _)
        exact (hf_bounds w).1.trans (le_csSup hbddZ ⟨w, ⟨hwZ, hwg⟩, rfl⟩)
    · exact Set.image_mono (Set.inter_subset_inter_left _ fun _ _ _ _ ↦ Set.mem_univ _)
  · rw [FuzzySet.extensionMembership_of_not_nonempty hne_Z]
    have himg : f '' (Set.pi Set.univ (fun _ : Bool ↦ (Set.univ : Set ℝ)) ∩ g ⁻¹' {z}) = {0} := by
      ext r
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, ⟨_, hvg⟩, rfl⟩
        exact hf_zero v fun hvZ ↦ hne_Z ⟨v, ⟨hvZ, hvg⟩⟩
      · rintro rfl
        exact ⟨v₀, ⟨fun _ ↦ trivial, hv₀⟩,
          hf_zero v₀ fun hvZ ↦ hne_Z ⟨v₀, ⟨hvZ, hv₀⟩⟩⟩
    rw [himg, csSup_singleton]

private lemma zadehExtension_bounds (X Y : FuzzyNumber) (g : (Bool → ℝ) → ℝ) (z : ℝ) :
    0 ≤ FuzzySet.zadehExtensionMembership (fun b : Bool ↦ cond b (X : ℝ → ℝ) (Y : ℝ → ℝ))
      (fun _ ↦ Set.univ) g z ∧
    FuzzySet.zadehExtensionMembership (fun b : Bool ↦ cond b (X : ℝ → ℝ) (Y : ℝ → ℝ))
      (fun _ ↦ Set.univ) g z ≤ 1 := by
  classical
  rw [FuzzySet.zadehExtensionMembership_apply]
  by_cases hne : (Set.pi Set.univ (fun _ : Bool ↦ (Set.univ : Set ℝ)) ∩ g ⁻¹' {z}).Nonempty
  · rw [FuzzySet.extensionMembership_of_nonempty hne]
    have hbdd : BddAbove ((fun v : Bool → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty
          (fun b ↦ cond b (X : ℝ → ℝ) (Y : ℝ → ℝ) (v b))) ''
        (Set.pi Set.univ (fun _ : Bool ↦ (Set.univ : Set ℝ)) ∩ g ⁻¹' {z})) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      exact (Finset.inf'_le _ (Finset.mem_univ true)).trans (by simp [FuzzyNumber.le_one])
    refine ⟨?_, csSup_le (hne.image _) ?_⟩
    · obtain ⟨v, hv⟩ := hne
      refine le_trans ((Finset.le_inf'_iff _ _).mpr fun b _ ↦ ?_) (le_csSup hbdd ⟨v, hv, rfl⟩)
      cases b <;> simp [FuzzyNumber.nonneg]
    · rintro _ ⟨v, _, rfl⟩
      exact (Finset.inf'_le _ (Finset.mem_univ true)).trans (by simp [FuzzyNumber.le_one])
  · rw [FuzzySet.extensionMembership_of_not_nonempty hne]
    exact ⟨le_rfl, zero_le_one⟩

private lemma apply_eq_sSup_alphaCut_of_bounds {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    (t : ℝ) :
    f t = sSup ({(0 : ℝ)} ∪
      {α : ℝ | α ∈ Set.Ioc (0 : ℝ) 1 ∧ t ∈ FuzzySet.alphaCut f Set.univ α}) := by
  let S : Set ℝ :=
    {(0 : ℝ)} ∪ {α : ℝ | α ∈ Set.Ioc (0 : ℝ) 1 ∧ t ∈ FuzzySet.alphaCut f Set.univ α}
  have hne : S.Nonempty := ⟨0, Or.inl rfl⟩
  have hbdd : BddAbove S := ⟨1, fun α hα ↦ by
    rcases hα with rfl | ⟨hα, _⟩
    · exact zero_le_one
    · exact hα.2⟩
  refine le_antisymm ?_ (csSup_le hne fun α hα ↦ ?_)
  · by_cases hpos : 0 < f t
    · exact le_csSup hbdd (Or.inr ⟨⟨hpos, (hf t).2⟩,
        (FuzzySet.mem_alphaCut_of_pos hpos).mpr ⟨Set.mem_univ t, le_rfl⟩⟩)
    · have ht0 : f t = 0 := le_antisymm (not_lt.mp hpos) (hf t).1
      rw [ht0]
      exact le_csSup hbdd (Or.inl rfl)
  · rcases hα with rfl | ⟨hα, htmem⟩
    · exact (hf t).1
    · exact ((FuzzySet.mem_alphaCut_of_pos hα.1).mp htmem).2

private lemma alphaCut_on_zeroCut_eq (X : FuzzyNumber) {a : ℝ} (ha : 0 < a) :
    FuzzySet.alphaCut (X : ℝ → ℝ) (X.levelSet 0) a = X.levelSet a := by
  rw [FuzzySet.alphaCut_of_pos ha, X.levelSet_of_pos ha]
  ext t
  simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hta
  exact X.levelSet_antitone ha.le ((X.mem_levelSet_of_pos ha).mpr hta)

private lemma min_image_Icc_prod {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (fun v : Bool → ℝ ↦ min (v true) (v false)) ''
      Set.pi Set.univ (fun b : Bool ↦ cond b (Set.Icc a₁ a₂) (Set.Icc b₁ b₂)) =
      Set.Icc (min a₁ b₁) (min a₂ b₂) := by
  ext z
  simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have ht := hv true
    have hf := hv false
    simp only [Bool.cond_true, Bool.cond_false] at ht hf
    exact ⟨min_le_min ht.1 hf.1, min_le_min ht.2 hf.2⟩
  · rintro ⟨hz1, hz2⟩
    refine ⟨fun b ↦ cond b (max a₁ z) (max b₁ z), fun b ↦ ?_, ?_⟩
    · cases b
      · simp only [Bool.cond_false]
        exact ⟨le_max_left _ _, max_le hb (hz2.trans (min_le_right _ _))⟩
      · simp only [Bool.cond_true]
        exact ⟨le_max_left _ _, max_le ha (hz2.trans (min_le_left _ _))⟩
    · simp only [Bool.cond_true, Bool.cond_false]
      rw [← max_min_distrib_right]
      exact max_eq_right hz1

private lemma max_image_Icc_prod {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (fun v : Bool → ℝ ↦ max (v true) (v false)) ''
      Set.pi Set.univ (fun b : Bool ↦ cond b (Set.Icc a₁ a₂) (Set.Icc b₁ b₂)) =
      Set.Icc (max a₁ b₁) (max a₂ b₂) := by
  ext z
  simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have ht := hv true
    have hf := hv false
    simp only [Bool.cond_true, Bool.cond_false] at ht hf
    exact ⟨max_le_max ht.1 hf.1, max_le_max ht.2 hf.2⟩
  · rintro ⟨hz1, hz2⟩
    refine ⟨fun b ↦ cond b (min a₂ z) (min b₂ z), fun b ↦ ?_, ?_⟩
    · cases b
      · simp only [Bool.cond_false]
        exact ⟨le_min hb (hz1.trans' (le_max_right _ _)), min_le_left _ _⟩
      · simp only [Bool.cond_true]
        exact ⟨le_min ha (hz1.trans' (le_max_left _ _)), min_le_left _ _⟩
    · simp only [Bool.cond_true, Bool.cond_false]
      rw [← min_max_distrib_right]
      exact min_eq_right hz2

private lemma alphaCut_zadeh_eq_image (X Y : FuzzyNumber) (g : (Bool → ℝ) → ℝ)
    (hg : Continuous g) (hg_surj : Function.Surjective g) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    FuzzySet.alphaCut
      (FuzzySet.zadehExtensionMembership (fun b : Bool ↦ cond b (X : ℝ → ℝ) (Y : ℝ → ℝ))
        (fun _ ↦ Set.univ) g)
      Set.univ a =
    g '' Set.pi Set.univ (fun b : Bool ↦ cond b (X.levelSet a) (Y.levelSet a)) := by
  let μ : Bool → ℝ → ℝ := fun b ↦ cond b (X : ℝ → ℝ) (Y : ℝ → ℝ)
  let Z : Bool → Set ℝ := fun b ↦ cond b (X.levelSet 0) (Y.levelSet 0)
  let D : Set (Bool → ℝ) := Set.pi Set.univ Z
  let μJoint : (Bool → ℝ) → ℝ := fun v ↦
    Finset.univ.inf' Finset.univ_nonempty (fun b ↦ μ b (v b))
  have hfun_eq :
      FuzzySet.zadehExtensionMembership μ (fun _ ↦ Set.univ) g =
      FuzzySet.extensionMembership μJoint D g := by
    ext z
    exact zadehExtension_univ_eq_zeroCut X Y g hg_surj z
  have hD_closed : IsClosed D := isClosed_set_pi fun b _ ↦ by
    cases b <;> dsimp [Z]
    · exact Y.isClosed_levelSet 0
    · exact X.isClosed_levelSet 0
  have hD_compact : IsCompact D := isCompact_univ_pi fun b ↦ by
    cases b <;> dsimp [Z]
    · exact Y.isCompact_levelSet 0
    · exact X.isCompact_levelSet 0
  have hvalid : FuzzySet.IsUnitIntervalValued μJoint D := ⟨fun v _ ↦ by
    refine ⟨(Finset.le_inf'_iff _ _).mpr fun b _ ↦ ?_,
      (Finset.inf'_le _ (Finset.mem_univ true)).trans ?_⟩
    · cases b <;> simp [μ, FuzzyNumber.nonneg]
    · simp [μ, FuzzyNumber.le_one]⟩
  have hμClosed : ∀ c : ℝ, 0 < c → IsClosed {v : Bool → ℝ | v ∈ D ∧ c ≤ μJoint v} := by
    intro c hc
    have h_eq : {v : Bool → ℝ | v ∈ D ∧ c ≤ μJoint v} =
        D ∩ ((fun v : Bool → ℝ ↦ v true) ⁻¹' X.levelSet c) ∩
          ((fun v : Bool → ℝ ↦ v false) ⁻¹' Y.levelSet c) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, μJoint,
        X.mem_levelSet_of_pos hc, Y.mem_levelSet_of_pos hc]
      rw [Finset.le_inf'_iff]
      constructor
      · rintro ⟨hvD, hle⟩
        exact ⟨⟨hvD, hle true (Finset.mem_univ true)⟩, hle false (Finset.mem_univ false)⟩
      · rintro ⟨⟨hvD, hX⟩, hY⟩
        refine ⟨hvD, fun b _ ↦ ?_⟩
        cases b <;> simpa [μ] using ‹_›
    rw [h_eq]
    exact (hD_closed.inter ((X.isClosed_levelSet c).preimage (continuous_apply true))).inter
      ((Y.isClosed_levelSet c).preimage (continuous_apply false))
  have h0_compact : IsCompact (FuzzySet.alphaCut μJoint D 0) :=
    hD_compact.of_isClosed_subset (FuzzySet.isClosed_alphaCut_of_isClosed_superlevel hμClosed 0)
      (FuzzySet.alphaCut_subset_domain hD_closed 0)
  rw [hfun_eq, FuzzySet.alphaCut_extensionMembership_eq_image_of_isClosed_superlevel
    hD_closed h0_compact hvalid hμClosed hg.continuousOn ha.le]
  have hni : FuzzySet.IsNonInteractiveAlphaCut μJoint μ Z :=
    (FuzzySet.isNonInteractiveMembership_iff_isNonInteractiveAlphaCut hvalid fun b ↦ ⟨fun t _ ↦ by
      cases b <;> simp [μ, FuzzyNumber.mem_Icc]⟩).mp fun v _ ↦ rfl
  rw [hni a ha.le ha1]
  congr 1
  ext v
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
  refine forall_congr' fun b ↦ ?_
  cases b
  · simp only [Z, μ, Bool.cond_false, alphaCut_on_zeroCut_eq Y ha]
  · simp only [Z, μ, Bool.cond_true, alphaCut_on_zeroCut_eq X ha]

/-- Coincidence of `fuzzyMin X Y` with Zadeh's `MIN` extension principle. -/
theorem fuzzyMin_apply_eq_zadehExtension (X Y : FuzzyNumber) (z : ℝ) :
    (fuzzyMin X Y : ℝ → ℝ) z =
      FuzzySet.zadehExtensionMembership (fun b : Bool ↦ cond b (X : ℝ → ℝ) (Y : ℝ → ℝ))
        (fun _ ↦ Set.univ) (fun v ↦ min (v true) (v false)) z := by
  let g : (Bool → ℝ) → ℝ := fun v ↦ min (v true) (v false)
  have hg : Continuous g := (continuous_apply true).min (continuous_apply false)
  have hg_surj : Function.Surjective g := fun r ↦ ⟨fun _ ↦ r, min_self r⟩
  rw [FuzzyNumber.apply_eq_sSup_levelSet,
    apply_eq_sSup_alphaCut_of_bounds (zadehExtension_bounds X Y g)]
  congr 2
  ext a
  refine and_congr_right fun ha ↦ ?_
  rw [FuzzyNumber.levelSet_def, alphaCut_zadeh_eq_image X Y g hg hg_surj ha.1 ha.2,
    ← FuzzyNumber.levelSet_def, levelSet_fuzzyMin X Y ⟨ha.1.le, ha.2⟩,
    X.levelSet_eq_Icc ha.2, Y.levelSet_eq_Icc ha.2]
  have himg := min_image_Icc_prod (X.lower_le_upper ha.2) (Y.lower_le_upper ha.2)
  simp only [g]
  rw [← himg]

/-- Coincidence of `fuzzyMax X Y` with Zadeh's `MAX` extension principle. -/
theorem fuzzyMax_apply_eq_zadehExtension (X Y : FuzzyNumber) (z : ℝ) :
    (fuzzyMax X Y : ℝ → ℝ) z =
      FuzzySet.zadehExtensionMembership (fun b : Bool ↦ cond b (X : ℝ → ℝ) (Y : ℝ → ℝ))
        (fun _ ↦ Set.univ) (fun v ↦ max (v true) (v false)) z := by
  let g : (Bool → ℝ) → ℝ := fun v ↦ max (v true) (v false)
  have hg : Continuous g := (continuous_apply true).max (continuous_apply false)
  have hg_surj : Function.Surjective g := fun r ↦ ⟨fun _ ↦ r, max_self r⟩
  rw [FuzzyNumber.apply_eq_sSup_levelSet,
    apply_eq_sSup_alphaCut_of_bounds (zadehExtension_bounds X Y g)]
  congr 2
  ext a
  refine and_congr_right fun ha ↦ ?_
  rw [FuzzyNumber.levelSet_def, alphaCut_zadeh_eq_image X Y g hg hg_surj ha.1 ha.2,
    ← FuzzyNumber.levelSet_def, levelSet_fuzzyMax X Y ⟨ha.1.le, ha.2⟩,
    X.levelSet_eq_Icc ha.2, Y.levelSet_eq_Icc ha.2]
  have himg := max_image_Icc_prod (X.lower_le_upper ha.2) (Y.lower_le_upper ha.2)
  simp only [g]
  rw [← himg]

/-- Klir–Yuan partial order `≤_KY` on $\mathbb{T}$ (`prop:TFNcomparaveis` / Sec. 2.2). -/
def klirYuanRel (α β : TriangularFuzzy) : Prop :=
  α.lo ≤ β.lo ∧ α.mid ≤ β.mid ∧ α.hi ≤ β.hi

lemma klirYuanRel_def (α β : TriangularFuzzy) :
    klirYuanRel α β = (α.lo ≤ β.lo ∧ α.mid ≤ β.mid ∧ α.hi ≤ β.hi) := rfl

@[simp]
lemma klirYuanRel_iff {α β : TriangularFuzzy} :
    klirYuanRel α β ↔ α.lo ≤ β.lo ∧ α.mid ≤ β.mid ∧ α.hi ≤ β.hi := Iff.rfl

theorem klirYuanRel_isPartialOrder : IsPartialOrder TriangularFuzzy klirYuanRel where
  refl _ := ⟨le_rfl, le_rfl, le_rfl⟩
  trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩
  antisymm _ _ h₁ h₂ :=
    ext_coords (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2.1 h₂.2.1) (le_antisymm h₁.2.2 h₂.2.2)

private lemma triangular_lower_eval (α : TriangularFuzzy) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    α.val.lower c = α.lo + c * (α.mid - α.lo) := by
  have hmk := congrArg (fun X : FuzzyNumber ↦ X.lower c)
    (congrArg TriangularFuzzy.val (triangular_lo_mid_hi α))
  rw [val_triangular, FuzzyNumber.lower_triangular _ _ _ _ _ hc] at hmk
  exact hmk.symm

private lemma triangular_upper_eval (α : TriangularFuzzy) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    α.val.upper c = α.hi - c * (α.hi - α.mid) := by
  have hmk := congrArg (fun X : FuzzyNumber ↦ X.upper c)
    (congrArg TriangularFuzzy.val (triangular_lo_mid_hi α))
  rw [val_triangular, FuzzyNumber.upper_triangular _ _ _ _ _ hc] at hmk
  exact hmk.symm

theorem fuzzyMin_eq_left_iff (α β : TriangularFuzzy) :
    fuzzyMin α.val β.val = α.val ↔ klirYuanRel α β := by
  rw [klirYuanRel_iff]
  constructor
  · intro h
    have h0 := congrArg (fun X : FuzzyNumber ↦ X.lower 0) h
    have h1 := congrArg (fun X : FuzzyNumber ↦ X.lower 1) h
    have hu0 := congrArg (fun X : FuzzyNumber ↦ X.upper 0) h
    simp only [lower_fuzzyMin, upper_fuzzyMin, zero_mem_Icc, one_mem_Icc, min_eq_left_iff]
      at h0 h1 hu0
    exact ⟨h0, h1, hu0⟩
  · rintro ⟨hlo, hmid, hhi⟩
    refine FuzzyNumber.ext_bounds fun c hc ↦ ?_
    simp only [lower_fuzzyMin, upper_fuzzyMin, hc, triangular_lower_eval α hc,
      triangular_lower_eval β hc, triangular_upper_eval α hc, triangular_upper_eval β hc]
    have hc0 : 0 ≤ c := hc.1
    have hc1 : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
    exact ⟨min_eq_left (by nlinarith), min_eq_left (by nlinarith)⟩

theorem fuzzyMax_eq_right_iff (α β : TriangularFuzzy) :
    fuzzyMax α.val β.val = β.val ↔ klirYuanRel α β := by
  rw [klirYuanRel_iff]
  constructor
  · intro h
    have h0 := congrArg (fun X : FuzzyNumber ↦ X.lower 0) h
    have h1 := congrArg (fun X : FuzzyNumber ↦ X.lower 1) h
    have hu0 := congrArg (fun X : FuzzyNumber ↦ X.upper 0) h
    simp only [lower_fuzzyMax, upper_fuzzyMax, zero_mem_Icc, one_mem_Icc, max_eq_right_iff]
      at h0 h1 hu0
    exact ⟨h0, h1, hu0⟩
  · rintro ⟨hlo, hmid, hhi⟩
    refine FuzzyNumber.ext_bounds fun c hc ↦ ?_
    simp only [lower_fuzzyMax, upper_fuzzyMax, hc, triangular_lower_eval α hc,
      triangular_lower_eval β hc, triangular_upper_eval α hc, triangular_upper_eval β hc]
    have hc0 : 0 ≤ c := hc.1
    have hc1 : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
    exact ⟨max_eq_right (by nlinarith), max_eq_right (by nlinarith)⟩

private lemma fuzzyMin_not_isTriangular_of_mid_lt {α β : TriangularFuzzy}
    (hmid : α.mid < β.mid) (hneg : ¬ (α.lo ≤ β.lo ∧ α.hi ≤ β.hi)) :
    ¬ IsTriangular (fuzzyMin α.val β.val) := by
  rintro ⟨x₁, x, x₂, hx₁, hx₂, hX⟩
  have hx1_eq : x₁ = min α.lo β.lo := by
    have h := congrArg (fun Z : FuzzyNumber ↦ Z.lower 0) hX
    simpa [lower_fuzzyMin, FuzzyNumber.lower_triangular, zero_mem_Icc, lo_def] using h.symm
  have hx_eq : x = α.mid := by
    have h := congrArg (fun Z : FuzzyNumber ↦ Z.lower 1) hX
    rw [lower_fuzzyMin _ _ one_mem_Icc, FuzzyNumber.lower_triangular _ _ _ _ _ one_mem_Icc,
      ← mid_def, ← mid_def, min_eq_left hmid.le] at h
    linarith
  have hx2_eq : x₂ = min α.hi β.hi := by
    have h := congrArg (fun Z : FuzzyNumber ↦ Z.upper 0) hX
    simpa [upper_fuzzyMin, FuzzyNumber.upper_triangular, zero_mem_Icc, hi_def] using h.symm
  rw [not_and_or, not_le, not_le] at hneg
  rcases hneg with hlo | hhi
  · let c := (α.lo - β.lo) / ((α.lo - β.lo) + (β.mid - α.mid))
    have hden : 0 < (α.lo - β.lo) + (β.mid - α.mid) := by linarith
    have hc0 : 0 < c := div_pos (by linarith) hden
    have hc1 : c < 1 := (div_lt_one hden).mpr (by linarith)
    have hcIcc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0.le, hc1.le⟩
    have hval := congrArg (fun Z : FuzzyNumber ↦ Z.lower c) hX
    simp only [lower_fuzzyMin, hcIcc, triangular_lower_eval α hcIcc,
      triangular_lower_eval β hcIcc, FuzzyNumber.lower_triangular, hx1_eq, hx_eq,
      min_eq_right hlo.le] at hval
    have hc_eq : c * ((α.lo - β.lo) + (β.mid - α.mid)) = α.lo - β.lo :=
      div_mul_cancel₀ _ hden.ne'
    have hcross : α.lo + c * (α.mid - α.lo) = β.lo + c * (β.mid - β.lo) := by linarith
    rw [hcross, min_self] at hval
    nlinarith
  · let c := (α.hi - β.hi) / ((α.hi - β.hi) + (β.mid - α.mid))
    have hden : 0 < (α.hi - β.hi) + (β.mid - α.mid) := by linarith
    have hc0 : 0 < c := div_pos (by linarith) hden
    have hc1 : c < 1 := (div_lt_one hden).mpr (by linarith)
    have hcIcc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0.le, hc1.le⟩
    have hval := congrArg (fun Z : FuzzyNumber ↦ Z.upper c) hX
    simp only [upper_fuzzyMin, hcIcc, triangular_upper_eval α hcIcc,
      triangular_upper_eval β hcIcc, FuzzyNumber.upper_triangular, hx2_eq, hx_eq,
      min_eq_right hhi.le] at hval
    have hc_eq : c * ((α.hi - β.hi) + (β.mid - α.mid)) = α.hi - β.hi :=
      div_mul_cancel₀ _ hden.ne'
    have hcross : α.hi - c * (α.hi - α.mid) = β.hi - c * (β.hi - β.mid) := by linarith
    rw [hcross, min_self] at hval
    nlinarith

private lemma fuzzyMax_not_isTriangular_of_mid_lt {α β : TriangularFuzzy}
    (hmid : α.mid < β.mid) (hneg : ¬ (α.lo ≤ β.lo ∧ α.hi ≤ β.hi)) :
    ¬ IsTriangular (fuzzyMax α.val β.val) := by
  rintro ⟨x₁, x, x₂, hx₁, hx₂, hX⟩
  have hx1_eq : x₁ = max α.lo β.lo := by
    have h := congrArg (fun Z : FuzzyNumber ↦ Z.lower 0) hX
    simpa [lower_fuzzyMax, FuzzyNumber.lower_triangular, zero_mem_Icc, lo_def] using h.symm
  have hx_eq : x = β.mid := by
    have h := congrArg (fun Z : FuzzyNumber ↦ Z.lower 1) hX
    rw [lower_fuzzyMax _ _ one_mem_Icc, FuzzyNumber.lower_triangular _ _ _ _ _ one_mem_Icc,
      ← mid_def, ← mid_def, max_eq_right hmid.le] at h
    linarith
  have hx2_eq : x₂ = max α.hi β.hi := by
    have h := congrArg (fun Z : FuzzyNumber ↦ Z.upper 0) hX
    simpa [upper_fuzzyMax, FuzzyNumber.upper_triangular, zero_mem_Icc, hi_def] using h.symm
  rw [not_and_or, not_le, not_le] at hneg
  rcases hneg with hlo | hhi
  · let c := (α.lo - β.lo) / ((α.lo - β.lo) + (β.mid - α.mid))
    have hden : 0 < (α.lo - β.lo) + (β.mid - α.mid) := by linarith
    have hc0 : 0 < c := div_pos (by linarith) hden
    have hc1 : c < 1 := (div_lt_one hden).mpr (by linarith)
    have hcIcc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0.le, hc1.le⟩
    have hval := congrArg (fun Z : FuzzyNumber ↦ Z.lower c) hX
    simp only [lower_fuzzyMax, hcIcc, triangular_lower_eval α hcIcc,
      triangular_lower_eval β hcIcc, FuzzyNumber.lower_triangular, hx1_eq, hx_eq,
      max_eq_left hlo.le] at hval
    have hc_eq : c * ((α.lo - β.lo) + (β.mid - α.mid)) = α.lo - β.lo :=
      div_mul_cancel₀ _ hden.ne'
    have hcross : α.lo + c * (α.mid - α.lo) = β.lo + c * (β.mid - β.lo) := by linarith
    rw [hcross, max_self] at hval
    nlinarith
  · let c := (α.hi - β.hi) / ((α.hi - β.hi) + (β.mid - α.mid))
    have hden : 0 < (α.hi - β.hi) + (β.mid - α.mid) := by linarith
    have hc0 : 0 < c := div_pos (by linarith) hden
    have hc1 : c < 1 := (div_lt_one hden).mpr (by linarith)
    have hcIcc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0.le, hc1.le⟩
    have hval := congrArg (fun Z : FuzzyNumber ↦ Z.upper c) hX
    simp only [upper_fuzzyMax, hcIcc, triangular_upper_eval α hcIcc,
      triangular_upper_eval β hcIcc, FuzzyNumber.upper_triangular, hx2_eq, hx_eq,
      max_eq_left hhi.le] at hval
    have hc_eq : c * ((α.hi - β.hi) + (β.mid - α.mid)) = α.hi - β.hi :=
      div_mul_cancel₀ _ hden.ne'
    have hcross : α.hi - c * (α.hi - α.mid) = β.hi - c * (β.hi - β.mid) := by linarith
    rw [hcross, max_self] at hval
    nlinarith

private lemma fuzzyMin_eq_triangular_of_mid_eq {α β : TriangularFuzzy} (heq : α.mid = β.mid) :
    fuzzyMin α.val β.val = FuzzyNumber.triangular (min α.lo β.lo) α.mid (min α.hi β.hi)
      (min_le_of_left_le α.lo_le_mid)
      (le_min α.mid_le_hi (by rw [heq]; exact β.mid_le_hi)) := by
  refine FuzzyNumber.ext_bounds fun c hc ↦ ?_
  simp only [lower_fuzzyMin, upper_fuzzyMin, hc, triangular_lower_eval α hc,
    triangular_lower_eval β hc, triangular_upper_eval α hc, triangular_upper_eval β hc,
    FuzzyNumber.lower_triangular, FuzzyNumber.upper_triangular, ← heq]
  have hc0 : 0 ≤ c := hc.1
  have hc1 : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
  rcases le_total α.lo β.lo with hlo | hlo <;> rcases le_total α.hi β.hi with hhi | hhi
  · simp only [min_eq_left hlo, min_eq_left hhi]
    exact ⟨min_eq_left (by nlinarith), min_eq_left (by nlinarith)⟩
  · simp only [min_eq_left hlo, min_eq_right hhi]
    exact ⟨min_eq_left (by nlinarith), min_eq_right (by nlinarith)⟩
  · simp only [min_eq_right hlo, min_eq_left hhi]
    exact ⟨min_eq_right (by nlinarith), min_eq_left (by nlinarith)⟩
  · simp only [min_eq_right hlo, min_eq_right hhi]
    exact ⟨min_eq_right (by nlinarith), min_eq_right (by nlinarith)⟩

private lemma fuzzyMax_eq_triangular_of_mid_eq {α β : TriangularFuzzy} (heq : α.mid = β.mid) :
    fuzzyMax α.val β.val = FuzzyNumber.triangular (max α.lo β.lo) α.mid (max α.hi β.hi)
      (max_le α.lo_le_mid (by rw [heq]; exact β.lo_le_mid))
      (le_max_of_le_left α.mid_le_hi) := by
  refine FuzzyNumber.ext_bounds fun c hc ↦ ?_
  simp only [lower_fuzzyMax, upper_fuzzyMax, hc, triangular_lower_eval α hc,
    triangular_lower_eval β hc, triangular_upper_eval α hc, triangular_upper_eval β hc,
    FuzzyNumber.lower_triangular, FuzzyNumber.upper_triangular, ← heq]
  have hc0 : 0 ≤ c := hc.1
  have hc1 : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
  rcases le_total α.lo β.lo with hlo | hlo <;> rcases le_total α.hi β.hi with hhi | hhi
  · simp only [max_eq_right hlo, max_eq_right hhi]
    exact ⟨max_eq_right (by nlinarith), max_eq_right (by nlinarith)⟩
  · simp only [max_eq_right hlo, max_eq_left hhi]
    exact ⟨max_eq_right (by nlinarith), max_eq_left (by nlinarith)⟩
  · simp only [max_eq_left hlo, max_eq_right hhi]
    exact ⟨max_eq_left (by nlinarith), max_eq_right (by nlinarith)⟩
  · simp only [max_eq_left hlo, max_eq_left hhi]
    exact ⟨max_eq_left (by nlinarith), max_eq_left (by nlinarith)⟩

/-- Repaired classification theorem (`prop:TFNcomparaveis`) for `fuzzyMin` and `fuzzyMax` of two
triangular fuzzy numbers `α, β` with `α.mid ≤ β.mid`. -/
theorem prop_TFNcomparaveis_repaired (α β : TriangularFuzzy) (hmid : α.mid ≤ β.mid) :
    (α.lo ≤ β.lo ∧ α.hi ≤ β.hi →
      fuzzyMin α.val β.val = α.val ∧ fuzzyMax α.val β.val = β.val) ∧
    (α.mid = β.mid →
      IsTriangular (fuzzyMin α.val β.val) ∧ IsTriangular (fuzzyMax α.val β.val)) ∧
    ((α.mid = β.mid ∧ ((α.lo < β.lo ∧ β.hi < α.hi) ∨ (β.lo < α.lo ∧ α.hi < β.hi))) →
      IsTriangular (fuzzyMin α.val β.val) ∧ IsTriangular (fuzzyMax α.val β.val) ∧
      fuzzyMin α.val β.val ∉ ({α.val, β.val} : Set FuzzyNumber) ∧
      fuzzyMax α.val β.val ∉ ({α.val, β.val} : Set FuzzyNumber)) ∧
    (α.mid < β.mid ∧ ¬ (α.lo ≤ β.lo ∧ α.hi ≤ β.hi) →
      ¬ IsTriangular (fuzzyMin α.val β.val) ∧ ¬ IsTriangular (fuzzyMax α.val β.val)) := by
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ?_, fun heq ↦ ?_, fun ⟨heq, hstrict⟩ ↦ ?_, fun ⟨hlt, hneg⟩ ↦ ?_⟩
  · have hky : klirYuanRel α β := ⟨hlo, hmid, hhi⟩
    exact ⟨(fuzzyMin_eq_left_iff α β).mpr hky, (fuzzyMax_eq_right_iff α β).mpr hky⟩
  · exact ⟨⟨_, _, _, _, _, fuzzyMin_eq_triangular_of_mid_eq heq⟩,
      ⟨_, _, _, _, _, fuzzyMax_eq_triangular_of_mid_eq heq⟩⟩
  · refine ⟨⟨_, _, _, _, _, fuzzyMin_eq_triangular_of_mid_eq heq⟩,
      ⟨_, _, _, _, _, fuzzyMax_eq_triangular_of_mid_eq heq⟩, ?_, ?_⟩
    · rintro (h | h)
      · have hhi := congrArg (fun Z : FuzzyNumber ↦ Z.upper 0) h
        have hlo := congrArg (fun Z : FuzzyNumber ↦ Z.lower 0) h
        simp only [upper_fuzzyMin, lower_fuzzyMin, zero_mem_Icc, ← lo_def, ← hi_def] at hhi hlo
        rcases hstrict with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [min_le_right α.hi β.hi,
          min_le_right α.lo β.lo]
      · have hhi := congrArg (fun Z : FuzzyNumber ↦ Z.upper 0) h
        have hlo := congrArg (fun Z : FuzzyNumber ↦ Z.lower 0) h
        simp only [upper_fuzzyMin, lower_fuzzyMin, zero_mem_Icc, ← lo_def, ← hi_def] at hhi hlo
        rcases hstrict with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [min_le_left α.lo β.lo,
          min_le_left α.hi β.hi]
    · rintro (h | h)
      · have hhi := congrArg (fun Z : FuzzyNumber ↦ Z.upper 0) h
        have hlo := congrArg (fun Z : FuzzyNumber ↦ Z.lower 0) h
        simp only [upper_fuzzyMax, lower_fuzzyMax, zero_mem_Icc, ← lo_def, ← hi_def] at hhi hlo
        rcases hstrict with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [le_max_right α.lo β.lo,
          le_max_right α.hi β.hi]
      · have hhi := congrArg (fun Z : FuzzyNumber ↦ Z.upper 0) h
        have hlo := congrArg (fun Z : FuzzyNumber ↦ Z.lower 0) h
        simp only [upper_fuzzyMax, lower_fuzzyMax, zero_mem_Icc, ← lo_def, ← hi_def] at hhi hlo
        rcases hstrict with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [le_max_left α.lo β.lo,
          le_max_left α.hi β.hi]
  · exact ⟨fuzzyMin_not_isTriangular_of_mid_lt hlt hneg,
      fuzzyMax_not_isTriangular_of_mid_lt hlt hneg⟩

/-- Source erratum witness for literal `prop:TFNcomparaveis` (ii)-(iii): with `α = (0, 1, 2)` and
`β = (0, 1, 1)`, we have `α.mid ≤ β.mid`, neither literal (i) nor literal (ii) holds, yet both
`fuzzyMin α.val β.val` and `fuzzyMax α.val β.val` are triangular. -/
theorem prop_TFNcomparaveis_literal_counterexample :
    ∃ α β : TriangularFuzzy, α.mid ≤ β.mid ∧
      ¬ (α.lo ≤ β.lo ∧ α.hi ≤ β.hi) ∧
      ¬ (α.mid = β.mid ∧ α.lo < β.lo ∧ β.hi < α.hi) ∧
      IsTriangular (fuzzyMin α.val β.val) ∧ IsTriangular (fuzzyMax α.val β.val) := by
  let α := triangular 0 1 2 (by norm_num) (by norm_num)
  let β := triangular 0 1 1 (by norm_num) (by norm_num)
  refine ⟨α, β, by simp [α, β], fun h ↦ by simp [α, β] at h, fun h ↦ by simp [α, β] at h, ?_⟩
  exact (prop_TFNcomparaveis_repaired α β (by simp [α, β])).2.1 (by simp [α, β])

/-- Compatibility with `MIN-MAX` operators (`def:CompatibilidadeMinMax`). -/
def IsMinMaxCompatible (r : TriangularFuzzy → TriangularFuzzy → Prop) : Prop :=
  ∀ α β : TriangularFuzzy, fuzzyMin α.val β.val = α.val → r α β

lemma isMinMaxCompatible_def (r : TriangularFuzzy → TriangularFuzzy → Prop) :
    IsMinMaxCompatible r = ∀ α β : TriangularFuzzy, fuzzyMin α.val β.val = α.val → r α β := rfl

@[simp]
theorem isMinMaxCompatible_iff_klirYuanRel (r : TriangularFuzzy → TriangularFuzzy → Prop) :
    IsMinMaxCompatible r ↔ ∀ α β : TriangularFuzzy, klirYuanRel α β → r α β := by
  simp only [isMinMaxCompatible_def, fuzzyMin_eq_left_iff]

/-- Regular order on $\mathbb{T}$ (`def:OrdemRegular`): a total order compatible with both
arithmetic operations and `MIN-MAX` operators. -/
structure IsRegularOrder (r : TriangularFuzzy → TriangularFuzzy → Prop) : Prop where
  arith_compat : IsArithmeticCompatible r
  minmax_compat : IsMinMaxCompatible r

theorem IsRegularOrder.isReasonableRankingMethod
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) : IsReasonableRankingMethod r where
  refl := refl_of r
  trans := fun h1 h2 ↦ trans_of r h1 h2
  add_compat := hreg.arith_compat.add_compat
  smul_compat {α β t} ht hab := by
    have h0t : 0 ≤ t := by
      by_contra hlt
      have ht' : t < 0 := not_le.mp hlt
      have hky : klirYuanRel (crisp t) 0 := by simp [ht'.le]
      have hle : r (crisp t) 0 :=
        (isMinMaxCompatible_iff_klirYuanRel r).mp hreg.minmax_compat _ _ hky
      have heq : crisp t = 0 := antisymm_of r hle ht
      have h0 := congrArg mid heq
      simp at h0
      linarith
    exact hreg.arith_compat.smul_compat h0t hab
  disjoint_support_strict {α β} h := by
    have hky : klirYuanRel α β :=
      ⟨α.lo_le_hi.trans h.le |>.trans β.lo_le_mid |> fun h1 ↦ by
         linarith [α.lo_le_hi, β.lo_le_mid],
       α.mid_le_hi.trans (h.le.trans β.lo_le_mid),
       h.le.trans (β.lo_le_mid.trans β.mid_le_hi)⟩
    have hle : r α β := (isMinMaxCompatible_iff_klirYuanRel r).mp hreg.minmax_compat _ _ hky
    refine ⟨hle, fun hba ↦ ?_⟩
    have heq : α = β := antisymm_of r hle hba
    have h1 := congrArg lo heq
    linarith [α.lo_le_hi, β.lo_le_hi]

end TriangularFuzzy

end

end Papers.arxiv_2504_21001
