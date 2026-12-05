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

public import Papers.arxiv_2504_21001.MinMax

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Preorders, Partial Relations, and Total Orders on Triangular Fuzzy Numbers

This module defines the concrete preorders and orders on `TriangularFuzzy` examined in
arXiv:2504.21001v1 and establishes their order-theoretic, compatibility, positive-$0$-symmetric,
nullifying-set, and weak-trichotomy properties.

## Main declarations

- `TriangularFuzzy.le123`, `TriangularFuzzy.le132`, `TriangularFuzzy.le213`,
  `TriangularFuzzy.le231`, `TriangularFuzzy.le312`, `TriangularFuzzy.le321`: the six
  coordinate lexicographic total orders (`exa:Ordensijk`).
- `TriangularFuzzy.pessimisticPreorder`, `TriangularFuzzy.pessimisticOrder`,
  `TriangularFuzzy.optimisticPreorder`, `TriangularFuzzy.optimisticOrder`: pessimistic and
  optimistic preorders and total orders (`exa:OrdensPessimistaeOtimista`).
- `TriangularFuzzy.totalSumPreorder`, `TriangularFuzzy.totalSumOrder`,
  `TriangularFuzzy.totalSumAltOrder`: total sum preorder $\preceq_T$, total sum order $\le_T$,
  and the non-WLT variant $\le'_T$ (`exa:Pre-ordemT`).
- `TriangularFuzzy.upperSumOrder`, `TriangularFuzzy.lowerSumOrder`: upper-sum order $\le^+$ and
  lower-sum order $\le_+$ (`eq:SomaSuperior`, `eq:SomaInferior`).
- `TriangularFuzzy.molinariPartialOrder`, `TriangularFuzzy.molinariTotalPreorder`: Molinari
  relations $\preceq^w$ and $\preceq^W$ (`exa:OrdemMolinari`).

## Source correspondence

Formalizes `exa:Ordensijk` (L728-749), `exa:OrdensPessimistaeOtimista` (`eq:OrdemPessimista`,
`eq:OrdemOtmista`, L1202-1262), `exa:Pre-ordemT` (`eq:OrdemSomaTotal`, `eq:OrdemT'`, L1264-1306),
`eq:SomaSuperior` and `eq:SomaInferior` (L1567-1588), and `exa:OrdemMolinari` (L1604-1633) of
arXiv:2504.21001v1.

## Formalization Notes

- `exa:OrdemMolinari` (L1609-1616): the source asserts that
  `(a₁, a, a₂) ⪯^w (b₁, b, b₂) ↔ a ≤ b ∧ a₁ + 2a + a₂ ≤ b₁ + 2b + b₂` is a partial order on `𝕋`
  (requiring antisymmetry per `def:OrdemTotal`, L288-292). However, antisymmetry fails on every
  non-singleton nullifying class (for example `α = (-1, 0, 1)` and `β = 0`), so `⪯^w` is only a
  non-total regular preorder (`molinariPartialOrder_isPreorder`,
  `molinariPartialOrder_not_isPartialOrder`, `molinariPartialOrder_not_total`).
-/

namespace Papers.arxiv_2504_21001

public section

namespace TriangularFuzzy

/-! ## Private Infrastructure for Coordinate Preorders and Lexicographic Refinements -/

private lemma zero_smul_tfn (α : TriangularFuzzy) : (0 : ℝ) • α = 0 :=
  ext_coords
    (by rw [lo_smul_of_nonneg le_rfl, zero_mul, lo_zero])
    (by rw [mid_smul, zero_mul, mid_zero])
    (by rw [hi_smul_of_nonneg le_rfl, zero_mul, hi_zero])

private def IsLinearCoord (f : TriangularFuzzy → ℝ) : Prop :=
  (∀ α β : TriangularFuzzy, f (α + β) = f α + f β) ∧
  (∀ {t : ℝ}, 0 ≤ t → ∀ α : TriangularFuzzy, f (t • α) = t * f α) ∧
  (∀ {α β : TriangularFuzzy}, klirYuanRel α β → f α ≤ f β)

private lemma IsLinearCoord.map_add {f : TriangularFuzzy → ℝ} (hf : IsLinearCoord f) :
    ∀ α β : TriangularFuzzy, f (α + β) = f α + f β := hf.1

private lemma IsLinearCoord.map_smul {f : TriangularFuzzy → ℝ} (hf : IsLinearCoord f) :
    ∀ {t : ℝ}, 0 ≤ t → ∀ α : TriangularFuzzy, f (t • α) = t * f α := hf.2.1

private lemma IsLinearCoord.map_ky {f : TriangularFuzzy → ℝ} (hf : IsLinearCoord f) :
    ∀ {α β : TriangularFuzzy}, klirYuanRel α β → f α ≤ f β := hf.2.2

private lemma IsLinearCoord.add {f g : TriangularFuzzy → ℝ}
    (hf : IsLinearCoord f) (hg : IsLinearCoord g) : IsLinearCoord (fun α ↦ f α + g α) :=
  ⟨fun α β ↦ by dsimp only; rw [hf.map_add, hg.map_add]; ring,
   fun ht α ↦ by dsimp only; rw [hf.map_smul ht, hg.map_smul ht]; ring,
   fun h ↦ add_le_add (hf.map_ky h) (hg.map_ky h)⟩

private lemma isLinearCoord_lo : IsLinearCoord TriangularFuzzy.lo :=
  ⟨lo_add, fun ht ↦ lo_smul_of_nonneg ht, fun h ↦ (klirYuanRel_iff.mp h).1⟩

private lemma isLinearCoord_mid : IsLinearCoord TriangularFuzzy.mid :=
  ⟨mid_add, fun _ ↦ mid_smul _, fun h ↦ (klirYuanRel_iff.mp h).2.1⟩

private lemma isLinearCoord_hi : IsLinearCoord TriangularFuzzy.hi :=
  ⟨hi_add, fun ht ↦ hi_smul_of_nonneg ht, fun h ↦ (klirYuanRel_iff.mp h).2.2⟩

private lemma isLinearCoord_loMid : IsLinearCoord (fun α ↦ α.lo + α.mid) :=
  isLinearCoord_lo.add isLinearCoord_mid

private lemma isLinearCoord_midHi : IsLinearCoord (fun α ↦ α.mid + α.hi) :=
  isLinearCoord_mid.add isLinearCoord_hi

private lemma isLinearCoord_loHi : IsLinearCoord (fun α ↦ α.lo + α.hi) :=
  isLinearCoord_lo.add isLinearCoord_hi

private lemma isLinearCoord_totalSum : IsLinearCoord (fun α ↦ α.lo + α.mid + α.hi) :=
  isLinearCoord_loMid.add isLinearCoord_hi

private lemma coord1_isPreorder {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f : TriangularFuzzy → ℝ) (hr : ∀ α β, r α β ↔ f α ≤ f β) :
    IsPreorder TriangularFuzzy r where
  refl α := (hr α α).mpr le_rfl
  trans α β γ hab hbc := (hr α γ).mpr (((hr α β).mp hab).trans ((hr β γ).mp hbc))

private lemma coord1_total {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f : TriangularFuzzy → ℝ) (hr : ∀ α β, r α β ↔ f α ≤ f β) :
    Std.Total r where
  total α β := (le_total (f α) (f β)).imp (hr α β).mpr (hr β α).mpr

private lemma coord1_strictPart_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f : TriangularFuzzy → ℝ) (hr : ∀ α β, r α β ↔ f α ≤ f β) {α β : TriangularFuzzy} :
    StrictPart r α β ↔ f α < f β := by
  change Order.StrictPart r α β ↔ _
  rw [Order.strictPart_iff, hr, hr, lt_iff_le_not_ge]

private lemma coord1_isRegular {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f : TriangularFuzzy → ℝ) (hf : IsLinearCoord f) (hr : ∀ α β, r α β ↔ f α ≤ f β) :
    IsRegularOrder r where
  arith_compat :=
    { add_compat := fun γ h ↦ (hr _ _).mpr <| by
        rw [hf.map_add, hf.map_add]; linarith [(hr _ _).mp h]
      smul_compat := fun ht h ↦ (hr _ _).mpr <| by
        rw [hf.map_smul ht, hf.map_smul ht]; exact mul_le_mul_of_nonneg_left ((hr _ _).mp h) ht }
  minmax_compat := (isMinMaxCompatible_iff_klirYuanRel r).mpr fun α β hky ↦
    (hr α β).mpr (hf.map_ky hky)

private lemma lex2_refined_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f₁ f₂ : TriangularFuzzy → ℝ)
    (hr : ∀ α β, r α β ↔ f₁ α < f₁ β ∨ (f₁ α = f₁ β ∧ f₂ α ≤ f₂ β))
    (α β : TriangularFuzzy) :
    r α β ↔ Order.RefinedRel (fun x y ↦ f₁ x ≤ f₁ y) (fun x y ↦ f₂ x ≤ f₂ y) α β := by
  rw [hr, Order.refinedRel_iff, Order.strictPart_iff, lt_iff_le_not_ge]
  constructor
  · rintro (h | ⟨heq, hle⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨heq.le, heq.ge⟩, hle⟩
  · rintro (h | ⟨⟨h1, h2⟩, hle⟩)
    · exact Or.inl h
    · exact Or.inr ⟨le_antisymm h1 h2, hle⟩

private lemma lex2_isPreorder {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f₁ f₂ : TriangularFuzzy → ℝ)
    (hr : ∀ α β, r α β ↔ f₁ α < f₁ β ∨ (f₁ α = f₁ β ∧ f₂ α ≤ f₂ β)) :
    IsPreorder TriangularFuzzy r where
  refl α := (lex2_refined_iff f₁ f₂ hr α α).mpr
    (Order.RefinedRel.refl (fun x ↦ le_refl (f₁ x)) (fun x ↦ le_refl (f₂ x)) α)
  trans α β γ hab hbc := (lex2_refined_iff f₁ f₂ hr α γ).mpr <|
    Order.RefinedRel.trans (r₁ := fun x y ↦ f₁ x ≤ f₁ y) (r₂ := fun x y ↦ f₂ x ≤ f₂ y)
      (fun _ _ _ h₁ h₂ ↦ le_trans (α := ℝ) h₁ h₂)
      (fun _ _ _ h₁ h₂ ↦ le_trans (α := ℝ) h₁ h₂)
      ((lex2_refined_iff f₁ f₂ hr α β).mp hab) ((lex2_refined_iff f₁ f₂ hr β γ).mp hbc)

private lemma lex2_total {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f₁ f₂ : TriangularFuzzy → ℝ)
    (hr : ∀ α β, r α β ↔ f₁ α < f₁ β ∨ (f₁ α = f₁ β ∧ f₂ α ≤ f₂ β)) :
    Std.Total r where
  total α β := (Order.RefinedRel.total (fun x y ↦ le_total (f₁ x) (f₁ y))
    (fun x y ↦ le_total (f₂ x) (f₂ y)) α β).imp
    (lex2_refined_iff f₁ f₂ hr α β).mpr (lex2_refined_iff f₁ f₂ hr β α).mpr

private lemma lex2_strictPart_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f₁ f₂ : TriangularFuzzy → ℝ)
    (hr : ∀ α β, r α β ↔ f₁ α < f₁ β ∨ (f₁ α = f₁ β ∧ f₂ α ≤ f₂ β))
    {α β : TriangularFuzzy} :
    StrictPart r α β ↔ f₁ α < f₁ β ∨ (f₁ α = f₁ β ∧ f₂ α < f₂ β) := by
  change Order.StrictPart r α β ↔ _
  rw [Order.strictPart_iff, hr, hr]
  constructor
  · rintro ⟨h | ⟨heq, hle⟩, hnot⟩
    · exact Or.inl h
    · exact Or.inr ⟨heq, lt_of_le_not_ge hle fun hge ↦ hnot (Or.inr ⟨heq.symm, hge⟩)⟩
  · rintro (h | ⟨heq, hlt⟩)
    · exact ⟨Or.inl h, fun h' ↦ h'.elim (fun h1 ↦ by linarith) fun ⟨heq, _⟩ ↦ by linarith⟩
    · exact ⟨Or.inr ⟨heq, hlt.le⟩, fun h' ↦
        h'.elim (fun h1 ↦ by linarith) fun ⟨_, hle⟩ ↦ by linarith⟩

private lemma lex2_antisymmRel_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f₁ f₂ : TriangularFuzzy → ℝ)
    (hr : ∀ α β, r α β ↔ f₁ α < f₁ β ∨ (f₁ α = f₁ β ∧ f₂ α ≤ f₂ β))
    {α β : TriangularFuzzy} :
    AntisymmRel r α β ↔ f₁ α = f₁ β ∧ f₂ α = f₂ β := by
  constructor
  · intro ⟨h1, h2⟩
    rw [lex2_refined_iff f₁ f₂ hr] at h1 h2
    have ha := Order.antisymmRel_refinedRel_iff.mp ⟨h1, h2⟩
    exact ⟨le_antisymm ha.1.1 ha.1.2, le_antisymm ha.2.1 ha.2.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hr α β).mpr (Or.inr ⟨h1, h2.le⟩), (hr β α).mpr (Or.inr ⟨h1.symm, h2.ge⟩)⟩

private lemma lex2_isRegular {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f₁ f₂ : TriangularFuzzy → ℝ) (hf₁ : IsLinearCoord f₁) (hf₂ : IsLinearCoord f₂)
    (hr : ∀ α β, r α β ↔ f₁ α < f₁ β ∨ (f₁ α = f₁ β ∧ f₂ α ≤ f₂ β)) :
    IsRegularOrder r where
  arith_compat :=
    { add_compat := fun γ hab ↦ (hr _ _).mpr <| by
        rw [hr] at hab
        simp only [hf₁.map_add, hf₂.map_add]
        rcases hab with h1 | ⟨h1, h2⟩
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, by linarith⟩
      smul_compat := fun ht hab ↦ by
        rcases eq_or_lt_of_le ht with rfl | hpos
        · simp only [zero_smul_tfn]
          exact (lex2_isPreorder f₁ f₂ hr).refl 0
        · rw [hr] at hab ⊢
          simp only [hf₁.map_smul ht, hf₂.map_smul ht]
          rcases hab with h1 | ⟨h1, h2⟩
          · exact Or.inl (mul_lt_mul_of_pos_left h1 hpos)
          · exact Or.inr ⟨congrArg (_ * ·) h1, mul_le_mul_of_nonneg_left h2 ht⟩ }
  minmax_compat := (isMinMaxCompatible_iff_klirYuanRel r).mpr fun α β hky ↦ by
    rw [hr]
    rcases lt_or_eq_of_le (hf₁.map_ky hky) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, hf₂.map_ky hky⟩

private lemma lex3_refined_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f₁ f₂ f₃ : TriangularFuzzy → ℝ)
    (hr : ∀ α β, r α β ↔ f₁ α < f₁ β ∨
      (f₁ α = f₁ β ∧ (f₂ α < f₂ β ∨ (f₂ α = f₂ β ∧ f₃ α ≤ f₃ β))))
    (α β : TriangularFuzzy) :
    r α β ↔ Order.RefinedRel (fun x y ↦ f₁ x ≤ f₁ y)
      (Order.RefinedRel (fun x y ↦ f₂ x ≤ f₂ y) (fun x y ↦ f₃ x ≤ f₃ y)) α β := by
  rw [hr, Order.refinedRel_iff, Order.refinedRel_iff, Order.strictPart_iff, Order.strictPart_iff,
    lt_iff_le_not_ge, lt_iff_le_not_ge]
  constructor
  · rintro (h1 | ⟨he1, h2 | ⟨he2, h3⟩⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨⟨he1.le, he1.ge⟩, Or.inl h2⟩
    · exact Or.inr ⟨⟨he1.le, he1.ge⟩, Or.inr ⟨⟨he2.le, he2.ge⟩, h3⟩⟩
  · rintro (h1 | ⟨⟨h1a, h1b⟩, h2 | ⟨⟨h2a, h2b⟩, h3⟩⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨le_antisymm h1a h1b, Or.inl h2⟩
    · exact Or.inr ⟨le_antisymm h1a h1b, Or.inr ⟨le_antisymm h2a h2b, h3⟩⟩

private lemma lex3_isLinearOrder {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f₁ f₂ f₃ : TriangularFuzzy → ℝ)
    (hr : ∀ α β, r α β ↔ f₁ α < f₁ β ∨
      (f₁ α = f₁ β ∧ (f₂ α < f₂ β ∨ (f₂ α = f₂ β ∧ f₃ α ≤ f₃ β))))
    (hinj : ∀ α β, f₁ α = f₁ β → f₂ α = f₂ β → f₃ α = f₃ β → α = β) :
    IsLinearOrder TriangularFuzzy r where
  refl α := (lex3_refined_iff f₁ f₂ f₃ hr α α).mpr <|
    Order.RefinedRel.refl (fun x ↦ le_refl (f₁ x))
      (Order.RefinedRel.refl (fun x ↦ le_refl (f₂ x)) (fun x ↦ le_refl (f₃ x))) α
  trans α β γ hab hbc := (lex3_refined_iff f₁ f₂ f₃ hr α γ).mpr <|
    Order.RefinedRel.trans (r₁ := fun x y ↦ f₁ x ≤ f₁ y)
      (r₂ := Order.RefinedRel (fun x y ↦ f₂ x ≤ f₂ y) (fun x y ↦ f₃ x ≤ f₃ y))
      (fun _ _ _ h₁ h₂ ↦ le_trans (α := ℝ) h₁ h₂)
      (fun _ _ _ h₁ h₂ ↦
        Order.RefinedRel.trans (r₁ := fun x y ↦ f₂ x ≤ f₂ y) (r₂ := fun x y ↦ f₃ x ≤ f₃ y)
          (fun _ _ _ a b ↦ le_trans (α := ℝ) a b)
          (fun _ _ _ a b ↦ le_trans (α := ℝ) a b) h₁ h₂)
      ((lex3_refined_iff f₁ f₂ f₃ hr α β).mp hab) ((lex3_refined_iff f₁ f₂ f₃ hr β γ).mp hbc)
  antisymm α β hab hba := by
    rw [lex3_refined_iff f₁ f₂ f₃ hr] at hab hba
    refine Order.RefinedRel.antisymm_of_antisymmRel (fun a b ha₁ ha₂₃ ↦ ?_) hab hba
    have ha₂₃' := Order.antisymmRel_refinedRel_iff.mp ha₂₃
    exact hinj a b (le_antisymm ha₁.1 ha₁.2) (le_antisymm ha₂₃'.1.1 ha₂₃'.1.2)
      (le_antisymm ha₂₃'.2.1 ha₂₃'.2.2)
  total α β := (Order.RefinedRel.total (fun x y ↦ le_total (f₁ x) (f₁ y))
    (Order.RefinedRel.total (fun x y ↦ le_total (f₂ x) (f₂ y))
      (fun x y ↦ le_total (f₃ x) (f₃ y))) α β).imp
    (lex3_refined_iff f₁ f₂ f₃ hr α β).mpr (lex3_refined_iff f₁ f₂ f₃ hr β α).mpr

private lemma lex3_strictPart_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f₁ f₂ f₃ : TriangularFuzzy → ℝ)
    (hr : ∀ α β, r α β ↔ f₁ α < f₁ β ∨
      (f₁ α = f₁ β ∧ (f₂ α < f₂ β ∨ (f₂ α = f₂ β ∧ f₃ α ≤ f₃ β))))
    {α β : TriangularFuzzy} :
    StrictPart r α β ↔ f₁ α < f₁ β ∨
      (f₁ α = f₁ β ∧ (f₂ α < f₂ β ∨ (f₂ α = f₂ β ∧ f₃ α < f₃ β))) := by
  change Order.StrictPart r α β ↔ _
  rw [Order.strictPart_iff, hr, hr]
  constructor
  · rintro ⟨h1 | ⟨he1, h2 | ⟨he2, h3⟩⟩, hnot⟩
    · exact Or.inl h1
    · exact Or.inr ⟨he1, Or.inl h2⟩
    · refine Or.inr ⟨he1, Or.inr ⟨he2, lt_of_le_not_ge h3 fun hge ↦ ?_⟩⟩
      exact hnot (Or.inr ⟨he1.symm, Or.inr ⟨he2.symm, hge⟩⟩)
  · rintro (h1 | ⟨he1, h2 | ⟨he2, h3⟩⟩)
    · exact ⟨Or.inl h1, fun h' ↦ h'.elim (fun h1' ↦ by linarith) fun ⟨he1', _⟩ ↦ by linarith⟩
    · exact ⟨Or.inr ⟨he1, Or.inl h2⟩, fun h' ↦ h'.elim (fun h1' ↦ by linarith)
        fun ⟨_, h2'⟩ ↦ h2'.elim (fun hlt ↦ by linarith) fun ⟨he2', _⟩ ↦ by linarith⟩
    · exact ⟨Or.inr ⟨he1, Or.inr ⟨he2, h3.le⟩⟩, fun h' ↦ h'.elim (fun h1' ↦ by linarith)
        fun ⟨_, h2'⟩ ↦ h2'.elim (fun hlt ↦ by linarith) fun ⟨_, hle⟩ ↦ by linarith⟩

private lemma lex3_isArithmeticCompatible {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f₁ f₂ f₃ : TriangularFuzzy → ℝ)
    (hf₁ : IsLinearCoord f₁) (hf₂ : IsLinearCoord f₂) (hf₃ : IsLinearCoord f₃)
    (hr : ∀ α β, r α β ↔ f₁ α < f₁ β ∨
      (f₁ α = f₁ β ∧ (f₂ α < f₂ β ∨ (f₂ α = f₂ β ∧ f₃ α ≤ f₃ β))))
    (hinj : ∀ α β, f₁ α = f₁ β → f₂ α = f₂ β → f₃ α = f₃ β → α = β) :
    IsArithmeticCompatible r where
  add_compat γ hab := (hr _ _).mpr <| by
    rw [hr] at hab
    simp only [hf₁.map_add, hf₂.map_add, hf₃.map_add]
    rcases hab with h1 | ⟨he1, h2 | ⟨he2, h3⟩⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
  smul_compat ht hab := by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp only [zero_smul_tfn]
      exact (lex3_isLinearOrder f₁ f₂ f₃ hr hinj).refl 0
    · rw [hr] at hab ⊢
      simp only [hf₁.map_smul ht, hf₂.map_smul ht, hf₃.map_smul ht]
      rcases hab with h1 | ⟨he1, h2 | ⟨he2, h3⟩⟩
      · exact Or.inl (mul_lt_mul_of_pos_left h1 hpos)
      · exact Or.inr ⟨congrArg (_ * ·) he1, Or.inl (mul_lt_mul_of_pos_left h2 hpos)⟩
      · exact Or.inr ⟨congrArg (_ * ·) he1,
          Or.inr ⟨congrArg (_ * ·) he2, mul_le_mul_of_nonneg_left h3 ht⟩⟩

private lemma lex3_isMinMaxCompatible {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f₁ f₂ f₃ : TriangularFuzzy → ℝ)
    (hf₁ : IsLinearCoord f₁) (hf₂ : IsLinearCoord f₂) (hf₃ : IsLinearCoord f₃)
    (hr : ∀ α β, r α β ↔ f₁ α < f₁ β ∨
      (f₁ α = f₁ β ∧ (f₂ α < f₂ β ∨ (f₂ α = f₂ β ∧ f₃ α ≤ f₃ β)))) :
    IsMinMaxCompatible r :=
  (isMinMaxCompatible_iff_klirYuanRel r).mpr fun α β hky ↦ by
    rw [hr]
    rcases lt_or_eq_of_le (hf₁.map_ky hky) with h1 | h1
    · exact Or.inl h1
    · rcases lt_or_eq_of_le (hf₂.map_ky hky) with h2 | h2
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1, Or.inr ⟨h2, hf₃.map_ky hky⟩⟩

private lemma lex3_isRegular {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f₁ f₂ f₃ : TriangularFuzzy → ℝ)
    (hf₁ : IsLinearCoord f₁) (hf₂ : IsLinearCoord f₂) (hf₃ : IsLinearCoord f₃)
    (hr : ∀ α β, r α β ↔ f₁ α < f₁ β ∨
      (f₁ α = f₁ β ∧ (f₂ α < f₂ β ∨ (f₂ α = f₂ β ∧ f₃ α ≤ f₃ β))))
    (hinj : ∀ α β, f₁ α = f₁ β → f₂ α = f₂ β → f₃ α = f₃ β → α = β) :
    IsRegularOrder r :=
  ⟨lex3_isArithmeticCompatible f₁ f₂ f₃ hf₁ hf₂ hf₃ hr hinj,
    lex3_isMinMaxCompatible f₁ f₂ f₃ hf₁ hf₂ hf₃ hr⟩

private lemma not_wlt_of_both_strict {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (α : TriangularFuzzy) (hne : α ≠ 0) (hnot : α ∉ zeroSymmSet)
    (h1 : StrictPart r 0 α) (h2 : StrictPart r 0 (-α)) : ¬ IsWeakTrichotomy r := by
  intro hwlt
  rw [isWeakTrichotomy_def] at hwlt
  rcases hwlt α hnot with ⟨rfl, _⟩ | ⟨_, _, hna⟩ | ⟨_, ha, _⟩
  · exact hne rfl
  · exact hna h2
  · exact ha h1

private lemma not_wlt_of_neither_strict {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (α : TriangularFuzzy) (hne : α ≠ 0) (hnot : α ∉ zeroSymmSet)
    (h1 : ¬ StrictPart r 0 α) (h2 : ¬ StrictPart r 0 (-α)) : ¬ IsWeakTrichotomy r := by
  intro hwlt
  rw [isWeakTrichotomy_def] at hwlt
  rcases hwlt α hnot with ⟨rfl, _⟩ | ⟨_, ha, _⟩ | ⟨_, _, hna⟩
  · exact hne rfl
  · exact h1 ha
  · exact h2 hna

private lemma wlt_of_two_odd_coords {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (f₁ f₂ : TriangularFuzzy → ℝ)
    (hf₁_neg : ∀ α, f₁ (-α) = -f₁ α) (hf₂_neg : ∀ α, f₂ (-α) = -f₂ α)
    (hf₁_0 : f₁ 0 = 0) (hf₂_0 : f₂ 0 = 0)
    (h1 : ∀ α β, f₁ α < f₁ β → StrictPart r α β)
    (h2 : ∀ α β, f₁ α = f₁ β → f₂ α < f₂ β → StrictPart r α β)
    (h0 : ∀ α, α ∉ zeroSymmSet → f₁ α = 0 → f₂ α = 0 → α = 0) :
    IsWeakTrichotomy r := by
  rw [isWeakTrichotomy_def]
  intro α hnot
  rcases lt_trichotomy (f₁ α) 0 with hlt1 | heq1 | hgt1
  · right; right
    have hne : α ≠ 0 := fun h ↦ by simp [h, hf₁_0] at hlt1
    have hna : StrictPart r 0 (-α) := h1 0 (-α) (by rw [hf₁_0, hf₁_neg]; linarith)
    have ha0 : StrictPart r α 0 := h1 α 0 (by rw [hf₁_0]; linarith)
    exact ⟨hne, fun h ↦ Order.strictPart_asymm ha0 h, hna⟩
  · rcases lt_trichotomy (f₂ α) 0 with hlt2 | heq2 | hgt2
    · right; right
      have hne : α ≠ 0 := fun h ↦ by simp [h, hf₂_0] at hlt2
      have hna : StrictPart r 0 (-α) :=
        h2 0 (-α) (by rw [hf₁_0, hf₁_neg, heq1, neg_zero]) (by rw [hf₂_0, hf₂_neg]; linarith)
      have ha0 : StrictPart r α 0 := h2 α 0 (by rw [heq1, hf₁_0]) (by rw [hf₂_0]; linarith)
      exact ⟨hne, fun h ↦ Order.strictPart_asymm ha0 h, hna⟩
    · have hα0 : α = 0 := h0 α hnot heq1 heq2
      subst hα0
      exact Or.inl ⟨rfl, Order.strictPart_irrefl r 0, by
        rw [neg_zero_tfn]; exact Order.strictPart_irrefl r 0⟩
    · right; left
      have hne : α ≠ 0 := fun h ↦ by simp [h, hf₂_0] at hgt2
      have ha : StrictPart r 0 α := h2 0 α (by rw [hf₁_0, heq1]) (by rw [hf₂_0]; linarith)
      have hna0 : StrictPart r (-α) 0 :=
        h2 (-α) 0 (by rw [hf₁_neg, heq1, neg_zero, hf₁_0]) (by rw [hf₂_neg, hf₂_0]; linarith)
      exact ⟨hne, ha, fun h ↦ Order.strictPart_asymm hna0 h⟩
  · right; left
    have hne : α ≠ 0 := fun h ↦ by simp [h, hf₁_0] at hgt1
    have ha : StrictPart r 0 α := h1 0 α (by rw [hf₁_0]; linarith)
    have hna0 : StrictPart r (-α) 0 := h1 (-α) 0 (by rw [hf₁_neg, hf₁_0]; linarith)
    exact ⟨hne, ha, fun h ↦ Order.strictPart_asymm hna0 h⟩

/-! ## Section 1: The Six Lexicographic Orders (`exa:Ordensijk`) -/

/-- Lexicographic order $\le_{123}$ on $\mathbb{T}$ with priority $(a_1, a, a_2)$. -/
def le123 (α β : TriangularFuzzy) : Prop :=
  α.lo < β.lo ∨ (α.lo = β.lo ∧ (α.mid < β.mid ∨ (α.mid = β.mid ∧ α.hi ≤ β.hi)))

/-- Lexicographic order $\le_{132}$ on $\mathbb{T}$ with priority $(a_1, a_2, a)$. -/
def le132 (α β : TriangularFuzzy) : Prop :=
  α.lo < β.lo ∨ (α.lo = β.lo ∧ (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.mid ≤ β.mid)))

/-- Lexicographic order $\le_{213}$ on $\mathbb{T}$ with priority $(a, a_1, a_2)$. -/
def le213 (α β : TriangularFuzzy) : Prop :=
  α.mid < β.mid ∨ (α.mid = β.mid ∧ (α.lo < β.lo ∨ (α.lo = β.lo ∧ α.hi ≤ β.hi)))

/-- Lexicographic order $\le_{231}$ on $\mathbb{T}$ with priority $(a, a_2, a_1)$. -/
def le231 (α β : TriangularFuzzy) : Prop :=
  α.mid < β.mid ∨ (α.mid = β.mid ∧ (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.lo ≤ β.lo)))

/-- Lexicographic order $\le_{312}$ on $\mathbb{T}$ with priority $(a_2, a_1, a)$. -/
def le312 (α β : TriangularFuzzy) : Prop :=
  α.hi < β.hi ∨ (α.hi = β.hi ∧ (α.lo < β.lo ∨ (α.lo = β.lo ∧ α.mid ≤ β.mid)))

/-- Lexicographic order $\le_{321}$ on $\mathbb{T}$ with priority $(a_2, a, a_1)$. -/
def le321 (α β : TriangularFuzzy) : Prop :=
  α.hi < β.hi ∨ (α.hi = β.hi ∧ (α.mid < β.mid ∨ (α.mid = β.mid ∧ α.lo ≤ β.lo)))

lemma le123_def (α β : TriangularFuzzy) :
    le123 α β =
      (α.lo < β.lo ∨ (α.lo = β.lo ∧ (α.mid < β.mid ∨ (α.mid = β.mid ∧ α.hi ≤ β.hi)))) := by
  rfl

lemma le132_def (α β : TriangularFuzzy) :
    le132 α β =
      (α.lo < β.lo ∨ (α.lo = β.lo ∧ (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.mid ≤ β.mid)))) := by
  rfl

lemma le213_def (α β : TriangularFuzzy) :
    le213 α β =
      (α.mid < β.mid ∨ (α.mid = β.mid ∧ (α.lo < β.lo ∨ (α.lo = β.lo ∧ α.hi ≤ β.hi)))) := by
  rfl

lemma le231_def (α β : TriangularFuzzy) :
    le231 α β =
      (α.mid < β.mid ∨ (α.mid = β.mid ∧ (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.lo ≤ β.lo)))) := by
  rfl

lemma le312_def (α β : TriangularFuzzy) :
    le312 α β =
      (α.hi < β.hi ∨ (α.hi = β.hi ∧ (α.lo < β.lo ∨ (α.lo = β.lo ∧ α.mid ≤ β.mid)))) := by
  rfl

lemma le321_def (α β : TriangularFuzzy) :
    le321 α β =
      (α.hi < β.hi ∨ (α.hi = β.hi ∧ (α.mid < β.mid ∨ (α.mid = β.mid ∧ α.lo ≤ β.lo)))) := by
  rfl

@[simp]
theorem le123_iff {α β : TriangularFuzzy} :
    le123 α β ↔
      α.lo < β.lo ∨ (α.lo = β.lo ∧ (α.mid < β.mid ∨ (α.mid = β.mid ∧ α.hi ≤ β.hi))) := by
  exact Iff.rfl

@[simp]
theorem le132_iff {α β : TriangularFuzzy} :
    le132 α β ↔
      α.lo < β.lo ∨ (α.lo = β.lo ∧ (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.mid ≤ β.mid))) := by
  exact Iff.rfl

@[simp]
theorem le213_iff {α β : TriangularFuzzy} :
    le213 α β ↔
      α.mid < β.mid ∨ (α.mid = β.mid ∧ (α.lo < β.lo ∨ (α.lo = β.lo ∧ α.hi ≤ β.hi))) := by
  exact Iff.rfl

@[simp]
theorem le231_iff {α β : TriangularFuzzy} :
    le231 α β ↔
      α.mid < β.mid ∨ (α.mid = β.mid ∧ (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.lo ≤ β.lo))) := by
  exact Iff.rfl

@[simp]
theorem le312_iff {α β : TriangularFuzzy} :
    le312 α β ↔
      α.hi < β.hi ∨ (α.hi = β.hi ∧ (α.lo < β.lo ∨ (α.lo = β.lo ∧ α.mid ≤ β.mid))) := by
  exact Iff.rfl

@[simp]
theorem le321_iff {α β : TriangularFuzzy} :
    le321 α β ↔
      α.hi < β.hi ∨ (α.hi = β.hi ∧ (α.mid < β.mid ∨ (α.mid = β.mid ∧ α.lo ≤ β.lo))) := by
  exact Iff.rfl

theorem strictPart_le123_iff {α β : TriangularFuzzy} :
    StrictPart le123 α β ↔
      α.lo < β.lo ∨ (α.lo = β.lo ∧ (α.mid < β.mid ∨ (α.mid = β.mid ∧ α.hi < β.hi))) :=
  lex3_strictPart_iff TriangularFuzzy.lo TriangularFuzzy.mid TriangularFuzzy.hi (@le123_iff)

theorem strictPart_le132_iff {α β : TriangularFuzzy} :
    StrictPart le132 α β ↔
      α.lo < β.lo ∨ (α.lo = β.lo ∧ (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.mid < β.mid))) :=
  lex3_strictPart_iff TriangularFuzzy.lo TriangularFuzzy.hi TriangularFuzzy.mid (@le132_iff)

theorem strictPart_le213_iff {α β : TriangularFuzzy} :
    StrictPart le213 α β ↔
      α.mid < β.mid ∨ (α.mid = β.mid ∧ (α.lo < β.lo ∨ (α.lo = β.lo ∧ α.hi < β.hi))) :=
  lex3_strictPart_iff TriangularFuzzy.mid TriangularFuzzy.lo TriangularFuzzy.hi (@le213_iff)

theorem strictPart_le231_iff {α β : TriangularFuzzy} :
    StrictPart le231 α β ↔
      α.mid < β.mid ∨ (α.mid = β.mid ∧ (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.lo < β.lo))) :=
  lex3_strictPart_iff TriangularFuzzy.mid TriangularFuzzy.hi TriangularFuzzy.lo (@le231_iff)

theorem strictPart_le312_iff {α β : TriangularFuzzy} :
    StrictPart le312 α β ↔
      α.hi < β.hi ∨ (α.hi = β.hi ∧ (α.lo < β.lo ∨ (α.lo = β.lo ∧ α.mid < β.mid))) :=
  lex3_strictPart_iff TriangularFuzzy.hi TriangularFuzzy.lo TriangularFuzzy.mid (@le312_iff)

theorem strictPart_le321_iff {α β : TriangularFuzzy} :
    StrictPart le321 α β ↔
      α.hi < β.hi ∨ (α.hi = β.hi ∧ (α.mid < β.mid ∨ (α.mid = β.mid ∧ α.lo < β.lo))) :=
  lex3_strictPart_iff TriangularFuzzy.hi TriangularFuzzy.mid TriangularFuzzy.lo (@le321_iff)

theorem le123_isLinearOrder : IsLinearOrder TriangularFuzzy le123 :=
  lex3_isLinearOrder TriangularFuzzy.lo TriangularFuzzy.mid TriangularFuzzy.hi (@le123_iff)
    fun _ _ h1 h2 h3 ↦ ext_coords h1 h2 h3

theorem le132_isLinearOrder : IsLinearOrder TriangularFuzzy le132 :=
  lex3_isLinearOrder TriangularFuzzy.lo TriangularFuzzy.hi TriangularFuzzy.mid (@le132_iff)
    fun _ _ h1 h3 h2 ↦ ext_coords h1 h2 h3

theorem le213_isLinearOrder : IsLinearOrder TriangularFuzzy le213 :=
  lex3_isLinearOrder TriangularFuzzy.mid TriangularFuzzy.lo TriangularFuzzy.hi (@le213_iff)
    fun _ _ h2 h1 h3 ↦ ext_coords h1 h2 h3

theorem le231_isLinearOrder : IsLinearOrder TriangularFuzzy le231 :=
  lex3_isLinearOrder TriangularFuzzy.mid TriangularFuzzy.hi TriangularFuzzy.lo (@le231_iff)
    fun _ _ h2 h3 h1 ↦ ext_coords h1 h2 h3

theorem le312_isLinearOrder : IsLinearOrder TriangularFuzzy le312 :=
  lex3_isLinearOrder TriangularFuzzy.hi TriangularFuzzy.lo TriangularFuzzy.mid (@le312_iff)
    fun _ _ h3 h1 h2 ↦ ext_coords h1 h2 h3

theorem le321_isLinearOrder : IsLinearOrder TriangularFuzzy le321 :=
  lex3_isLinearOrder TriangularFuzzy.hi TriangularFuzzy.mid TriangularFuzzy.lo (@le321_iff)
    fun _ _ h3 h2 h1 ↦ ext_coords h1 h2 h3

theorem le123_isArithmeticCompatible : IsArithmeticCompatible le123 :=
  lex3_isArithmeticCompatible TriangularFuzzy.lo TriangularFuzzy.mid TriangularFuzzy.hi
    isLinearCoord_lo isLinearCoord_mid isLinearCoord_hi (@le123_iff)
    fun _ _ h1 h2 h3 ↦ ext_coords h1 h2 h3

theorem le132_isArithmeticCompatible : IsArithmeticCompatible le132 :=
  lex3_isArithmeticCompatible TriangularFuzzy.lo TriangularFuzzy.hi TriangularFuzzy.mid
    isLinearCoord_lo isLinearCoord_hi isLinearCoord_mid (@le132_iff)
    fun _ _ h1 h3 h2 ↦ ext_coords h1 h2 h3

theorem le213_isArithmeticCompatible : IsArithmeticCompatible le213 :=
  lex3_isArithmeticCompatible TriangularFuzzy.mid TriangularFuzzy.lo TriangularFuzzy.hi
    isLinearCoord_mid isLinearCoord_lo isLinearCoord_hi (@le213_iff)
    fun _ _ h2 h1 h3 ↦ ext_coords h1 h2 h3

theorem le231_isArithmeticCompatible : IsArithmeticCompatible le231 :=
  lex3_isArithmeticCompatible TriangularFuzzy.mid TriangularFuzzy.hi TriangularFuzzy.lo
    isLinearCoord_mid isLinearCoord_hi isLinearCoord_lo (@le231_iff)
    fun _ _ h2 h3 h1 ↦ ext_coords h1 h2 h3

theorem le312_isArithmeticCompatible : IsArithmeticCompatible le312 :=
  lex3_isArithmeticCompatible TriangularFuzzy.hi TriangularFuzzy.lo TriangularFuzzy.mid
    isLinearCoord_hi isLinearCoord_lo isLinearCoord_mid (@le312_iff)
    fun _ _ h3 h1 h2 ↦ ext_coords h1 h2 h3

theorem le321_isArithmeticCompatible : IsArithmeticCompatible le321 :=
  lex3_isArithmeticCompatible TriangularFuzzy.hi TriangularFuzzy.mid TriangularFuzzy.lo
    isLinearCoord_hi isLinearCoord_mid isLinearCoord_lo (@le321_iff)
    fun _ _ h3 h2 h1 ↦ ext_coords h1 h2 h3

theorem le231_isMinMaxCompatible : IsMinMaxCompatible le231 :=
  lex3_isMinMaxCompatible TriangularFuzzy.mid TriangularFuzzy.hi TriangularFuzzy.lo
    isLinearCoord_mid isLinearCoord_hi isLinearCoord_lo (@le231_iff)

theorem le231_isRegular : IsRegularOrder le231 :=
  ⟨le231_isArithmeticCompatible, le231_isMinMaxCompatible⟩

theorem le231_isProjectionCompatible : IsProjectionCompatible le231 := by
  rw [isProjectionCompatible_iff]
  intro α β h
  exact strictPart_le231_iff.mpr (Or.inl h)

theorem zeroSymmSet_subset_positiveSet_le231 : zeroSymmSet ⊆ positiveSet le231 := by
  intro α hα
  rw [mem_zeroSymmSet_coords_iff] at hα
  rw [mem_positiveSet_iff, strictPart_le231_iff]
  exact Or.inr ⟨by simp [hα.2.1], Or.inl (by simp [hα.2.2])⟩

theorem zeroSymmSet_subset_positiveSet_le312 : zeroSymmSet ⊆ positiveSet le312 := by
  intro α hα
  rw [mem_zeroSymmSet_coords_iff] at hα
  rw [mem_positiveSet_iff, strictPart_le312_iff]
  exact Or.inl (by simp [hα.2.2])

theorem zeroSymmSet_subset_positiveSet_le321 : zeroSymmSet ⊆ positiveSet le321 := by
  intro α hα
  rw [mem_zeroSymmSet_coords_iff] at hα
  rw [mem_positiveSet_iff, strictPart_le321_iff]
  exact Or.inl (by simp [hα.2.2])

theorem disjoint_zeroSymmSet_positiveSet_le123 : Disjoint zeroSymmSet (positiveSet le123) := by
  refine Set.disjoint_left.mpr fun α hα hpos ↦ ?_
  rw [mem_zeroSymmSet_coords_iff] at hα
  rw [mem_positiveSet_iff, strictPart_le123_iff] at hpos
  simp only [lo_zero, mid_zero, hi_zero] at hpos
  rcases hpos with h | ⟨h, _⟩ <;> linarith

theorem disjoint_zeroSymmSet_positiveSet_le132 : Disjoint zeroSymmSet (positiveSet le132) := by
  refine Set.disjoint_left.mpr fun α hα hpos ↦ ?_
  rw [mem_zeroSymmSet_coords_iff] at hα
  rw [mem_positiveSet_iff, strictPart_le132_iff] at hpos
  simp only [lo_zero, mid_zero, hi_zero] at hpos
  rcases hpos with h | ⟨h, _⟩ <;> linarith

theorem disjoint_zeroSymmSet_positiveSet_le213 : Disjoint zeroSymmSet (positiveSet le213) := by
  refine Set.disjoint_left.mpr fun α hα hpos ↦ ?_
  rw [mem_zeroSymmSet_coords_iff] at hα
  rw [mem_positiveSet_iff, strictPart_le213_iff] at hpos
  simp only [lo_zero, mid_zero, hi_zero] at hpos
  rcases hpos with h | ⟨_, h | ⟨h, _⟩⟩ <;> linarith

theorem not_isWeakTrichotomy_le123 : ¬ IsWeakTrichotomy le123 := by
  let α := triangular (-1) 2 3 (by linarith) (by linarith)
  refine not_wlt_of_neither_strict α (fun h ↦ by have := congrArg mid h; simp [α] at this)
    (fun h ↦ by rw [mem_zeroSymmSet_coords_iff] at h; simp [α] at h) ?_ ?_
  · rw [strictPart_le123_iff]; simp only [lo_zero, mid_zero, hi_zero, α, lo_triangular]
    rintro (h | ⟨h, _⟩) <;> linarith
  · rw [strictPart_le123_iff]; simp only [lo_zero, mid_zero, hi_zero, lo_neg, α, hi_triangular]
    rintro (h | ⟨h, _⟩) <;> linarith

theorem not_isWeakTrichotomy_le132 : ¬ IsWeakTrichotomy le132 := by
  let α := triangular (-1) 2 3 (by linarith) (by linarith)
  refine not_wlt_of_neither_strict α (fun h ↦ by have := congrArg mid h; simp [α] at this)
    (fun h ↦ by rw [mem_zeroSymmSet_coords_iff] at h; simp [α] at h) ?_ ?_
  · rw [strictPart_le132_iff]; simp only [lo_zero, mid_zero, hi_zero, α, lo_triangular]
    rintro (h | ⟨h, _⟩) <;> linarith
  · rw [strictPart_le132_iff]; simp only [lo_zero, mid_zero, hi_zero, lo_neg, α, hi_triangular]
    rintro (h | ⟨h, _⟩) <;> linarith

theorem not_isWeakTrichotomy_le213 : ¬ IsWeakTrichotomy le213 := by
  let β := triangular (-1) 0 2 (by linarith) (by linarith)
  refine not_wlt_of_neither_strict β (fun h ↦ by have := congrArg lo h; simp [β] at this)
    (fun h ↦ by rw [mem_zeroSymmSet_coords_iff] at h; simp [β] at h) ?_ ?_
  · rw [strictPart_le213_iff]
    simp only [lo_zero, mid_zero, hi_zero, β, mid_triangular, lo_triangular]
    rintro (h | ⟨_, h | ⟨h, _⟩⟩) <;> linarith
  · rw [strictPart_le213_iff]
    simp only [lo_zero, mid_zero, hi_zero, mid_neg, lo_neg, β, mid_triangular, hi_triangular]
    rintro (h | ⟨_, h | ⟨h, _⟩⟩) <;> linarith

theorem not_isWeakTrichotomy_le231 : ¬ IsWeakTrichotomy le231 := by
  let β := triangular (-1) 0 2 (by linarith) (by linarith)
  refine not_wlt_of_both_strict β (fun h ↦ by have := congrArg lo h; simp [β] at this)
    (fun h ↦ by rw [mem_zeroSymmSet_coords_iff] at h; simp [β] at h) ?_ ?_
  · rw [strictPart_le231_iff]; simp [β]
  · rw [strictPart_le231_iff]; simp [β]

theorem not_isWeakTrichotomy_le312 : ¬ IsWeakTrichotomy le312 := by
  let α := triangular (-1) 2 3 (by linarith) (by linarith)
  refine not_wlt_of_both_strict α (fun h ↦ by have := congrArg mid h; simp [α] at this)
    (fun h ↦ by rw [mem_zeroSymmSet_coords_iff] at h; simp [α] at h) ?_ ?_
  · rw [strictPart_le312_iff]; simp [α]
  · rw [strictPart_le312_iff]; simp [α]

theorem not_isWeakTrichotomy_le321 : ¬ IsWeakTrichotomy le321 := by
  let α := triangular (-1) 2 3 (by linarith) (by linarith)
  refine not_wlt_of_both_strict α (fun h ↦ by have := congrArg mid h; simp [α] at this)
    (fun h ↦ by rw [mem_zeroSymmSet_coords_iff] at h; simp [α] at h) ?_ ?_
  · rw [strictPart_le321_iff]; simp [α]
  · rw [strictPart_le321_iff]; simp [α]

/-- Explicit witness comparisons in `exa:Ordensijk` (L741-747): for `α = (-1, 2, 3)`, both
`α, -α ≺ 0` and `-α ≺ α` hold under `<_{123}` and `<_{132}`, while `0 ≺ α, -α` and `-α ≺ α`
hold under `<_{312}` and `<_{321}`; for `β = (-1, 0, 2)`, `β, -β <_{213} 0` and
`0 <_{231} β, -β`. -/
theorem exa_Ordensijk_witnesses :
    let α := triangular (-1) 2 3 (by norm_num) (by norm_num)
    let β := triangular (-1) 0 2 (by norm_num) (by norm_num)
    (StrictPart le123 α 0 ∧ StrictPart le123 (-α) 0 ∧ StrictPart le123 (-α) α) ∧
      (StrictPart le132 α 0 ∧ StrictPart le132 (-α) 0 ∧ StrictPart le132 (-α) α) ∧
      (StrictPart le312 0 α ∧ StrictPart le312 0 (-α) ∧ StrictPart le312 (-α) α) ∧
      (StrictPart le321 0 α ∧ StrictPart le321 0 (-α) ∧ StrictPart le321 (-α) α) ∧
      (StrictPart le213 β 0 ∧ StrictPart le213 (-β) 0) ∧
      (StrictPart le231 0 β ∧ StrictPart le231 0 (-β)) := by
  intro α β
  simp only [strictPart_le123_iff, strictPart_le132_iff, strictPart_le312_iff,
    strictPart_le321_iff, strictPart_le213_iff, strictPart_le231_iff,
    lo_zero, mid_zero, hi_zero, lo_neg, mid_neg, hi_neg,
    lo_triangular, mid_triangular, hi_triangular, α, β]
  refine ⟨⟨Or.inl (by norm_num), Or.inl (by norm_num), Or.inl (by norm_num)⟩,
    ⟨Or.inl (by norm_num), Or.inl (by norm_num), Or.inl (by norm_num)⟩,
    ⟨Or.inl (by norm_num), Or.inl (by norm_num), Or.inl (by norm_num)⟩,
    ⟨Or.inl (by norm_num), Or.inl (by norm_num), Or.inl (by norm_num)⟩,
    ⟨Or.inr ⟨by norm_num, Or.inl (by norm_num)⟩, Or.inr ⟨by norm_num, Or.inl (by norm_num)⟩⟩,
    ⟨Or.inr ⟨by norm_num, Or.inl (by norm_num)⟩, Or.inr ⟨by norm_num, Or.inl (by norm_num)⟩⟩⟩

/-! ## Section 2: Pessimistic and Optimistic Orders (`exa:OrdensPessimistaeOtimista`) -/

/-- Pessimistic total preorder $\preceq_P$ on $\mathbb{T}$, comparing $a_1 + a$. -/
def pessimisticPreorder (α β : TriangularFuzzy) : Prop :=
  α.lo + α.mid ≤ β.lo + β.mid

lemma pessimisticPreorder_def (α β : TriangularFuzzy) :
    pessimisticPreorder α β = (α.lo + α.mid ≤ β.lo + β.mid) := by
  rfl

@[simp]
theorem pessimisticPreorder_iff {α β : TriangularFuzzy} :
    pessimisticPreorder α β ↔ α.lo + α.mid ≤ β.lo + β.mid := by
  exact Iff.rfl

theorem strictPart_pessimisticPreorder_iff {α β : TriangularFuzzy} :
    StrictPart pessimisticPreorder α β ↔ α.lo + α.mid < β.lo + β.mid :=
  coord1_strictPart_iff (fun α ↦ α.lo + α.mid) (@pessimisticPreorder_iff)

theorem pessimisticPreorder_isPreorder : IsPreorder TriangularFuzzy pessimisticPreorder :=
  coord1_isPreorder (fun α ↦ α.lo + α.mid) (@pessimisticPreorder_iff)

theorem pessimisticPreorder_total : Std.Total pessimisticPreorder :=
  coord1_total (fun α ↦ α.lo + α.mid) (@pessimisticPreorder_iff)

theorem pessimisticPreorder_isRegular : IsRegularOrder pessimisticPreorder :=
  coord1_isRegular (fun α ↦ α.lo + α.mid) isLinearCoord_loMid (@pessimisticPreorder_iff)

theorem strictPart_pessimisticPreorder_zero_of_mem_zeroSymmSet
    {α : TriangularFuzzy} (hα : α ∈ zeroSymmSet) : StrictPart pessimisticPreorder α 0 := by
  rw [mem_zeroSymmSet_coords_iff] at hα
  rw [strictPart_pessimisticPreorder_iff]
  simp only [lo_zero, mid_zero, add_zero]
  linarith

theorem disjoint_zeroSymmSet_positiveSet_pessimisticPreorder :
    Disjoint zeroSymmSet (positiveSet pessimisticPreorder) := by
  refine Set.disjoint_left.mpr fun α hα hpos ↦ ?_
  exact Order.strictPart_asymm
    (strictPart_pessimisticPreorder_zero_of_mem_zeroSymmSet hα) (mem_positiveSet_iff.mp hpos)

theorem pessimisticPreorder_shuffles_nullifyingSet (α : TriangularFuzzy) :
    ∃ β ∈ nullifyingSet α, ¬ AntisymmRel pessimisticPreorder β α := by
  let β := triangular (α.lo - 1) α.mid (α.hi + 1) (by linarith [α.lo_le_mid])
    (by linarith [α.mid_le_hi])
  refine ⟨β, ?_, fun h ↦ ?_⟩
  · rw [mem_nullifyingSet_iff]; simp [β]
  · have h1 := (pessimisticPreorder_iff).mp h.2
    simp only [β, lo_triangular, mid_triangular] at h1
    linarith

/-- Pessimistic total order $\le_P$ (`eq:OrdemPessimista`) extending $\preceq_P$. -/
def pessimisticOrder (α β : TriangularFuzzy) : Prop :=
  α.lo + α.mid < β.lo + β.mid ∨
    (α.lo + α.mid = β.lo + β.mid ∧ (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.mid ≤ β.mid)))

lemma pessimisticOrder_def (α β : TriangularFuzzy) :
    pessimisticOrder α β =
      (α.lo + α.mid < β.lo + β.mid ∨
        (α.lo + α.mid = β.lo + β.mid ∧ (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.mid ≤ β.mid)))) := by
  rfl

@[simp]
theorem pessimisticOrder_iff {α β : TriangularFuzzy} :
    pessimisticOrder α β ↔
      α.lo + α.mid < β.lo + β.mid ∨
        (α.lo + α.mid = β.lo + β.mid ∧ (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.mid ≤ β.mid))) := by
  exact Iff.rfl

theorem strictPart_pessimisticOrder_iff {α β : TriangularFuzzy} :
    StrictPart pessimisticOrder α β ↔
      α.lo + α.mid < β.lo + β.mid ∨
        (α.lo + α.mid = β.lo + β.mid ∧ (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.mid < β.mid))) :=
  lex3_strictPart_iff (fun α ↦ α.lo + α.mid) TriangularFuzzy.hi TriangularFuzzy.mid
    (@pessimisticOrder_iff)

theorem pessimisticOrder_isLinearOrder : IsLinearOrder TriangularFuzzy pessimisticOrder :=
  lex3_isLinearOrder (fun α ↦ α.lo + α.mid) TriangularFuzzy.hi TriangularFuzzy.mid
    (@pessimisticOrder_iff) fun _ _ h1 h2 h3 ↦ ext_coords (by linarith) h3 h2

theorem pessimisticOrder_isRegular : IsRegularOrder pessimisticOrder :=
  lex3_isRegular (fun α ↦ α.lo + α.mid) TriangularFuzzy.hi TriangularFuzzy.mid
    isLinearCoord_loMid isLinearCoord_hi isLinearCoord_mid
    (@pessimisticOrder_iff) fun _ _ h1 h2 h3 ↦ ext_coords (by linarith) h3 h2

theorem pessimisticOrder_le_preorder {α β : TriangularFuzzy} (h : pessimisticOrder α β) :
    pessimisticPreorder α β := by
  rw [pessimisticOrder_iff] at h
  rw [pessimisticPreorder_iff]
  rcases h with h1 | ⟨h1, _⟩ <;> exact h1.le

theorem strictPart_pessimisticPreorder_imp {α β : TriangularFuzzy}
    (h : StrictPart pessimisticPreorder α β) : StrictPart pessimisticOrder α β := by
  rw [strictPart_pessimisticPreorder_iff] at h
  exact strictPart_pessimisticOrder_iff.mpr (Or.inl h)

theorem disjoint_zeroSymmSet_positiveSet_pessimisticOrder :
    Disjoint zeroSymmSet (positiveSet pessimisticOrder) := by
  refine Set.disjoint_left.mpr fun α hα hpos ↦ ?_
  rw [mem_zeroSymmSet_coords_iff] at hα
  rw [mem_positiveSet_iff, strictPart_pessimisticOrder_iff] at hpos
  simp only [lo_zero, mid_zero, hi_zero, add_zero] at hpos
  rcases hpos with h | ⟨h, _⟩ <;> linarith

theorem not_isWeakTrichotomy_pessimisticOrder : ¬ IsWeakTrichotomy pessimisticOrder := by
  let α := triangular (-1) 0 2 (by linarith) (by linarith)
  refine not_wlt_of_neither_strict α (fun h ↦ by have := congrArg lo h; simp [α] at this)
    (fun h ↦ by rw [mem_zeroSymmSet_coords_iff] at h; simp [α] at h) ?_ ?_
  · rw [strictPart_pessimisticOrder_iff]
    simp only [lo_zero, mid_zero, hi_zero, add_zero, α, lo_triangular, mid_triangular]
    rintro (h | ⟨h, _⟩) <;> linarith
  · rw [strictPart_pessimisticOrder_iff]
    simp only [lo_zero, mid_zero, hi_zero, add_zero, lo_neg, mid_neg, α, hi_triangular,
      mid_triangular]
    rintro (h | ⟨h, _⟩) <;> linarith

/-- Optimistic total preorder $\preceq_O$ on $\mathbb{T}$, comparing $a + a_2$. -/
def optimisticPreorder (α β : TriangularFuzzy) : Prop :=
  α.mid + α.hi ≤ β.mid + β.hi

lemma optimisticPreorder_def (α β : TriangularFuzzy) :
    optimisticPreorder α β = (α.mid + α.hi ≤ β.mid + β.hi) := by
  rfl

@[simp]
theorem optimisticPreorder_iff {α β : TriangularFuzzy} :
    optimisticPreorder α β ↔ α.mid + α.hi ≤ β.mid + β.hi := by
  exact Iff.rfl

theorem strictPart_optimisticPreorder_iff {α β : TriangularFuzzy} :
    StrictPart optimisticPreorder α β ↔ α.mid + α.hi < β.mid + β.hi :=
  coord1_strictPart_iff (fun α ↦ α.mid + α.hi) (@optimisticPreorder_iff)

theorem optimisticPreorder_isPreorder : IsPreorder TriangularFuzzy optimisticPreorder :=
  coord1_isPreorder (fun α ↦ α.mid + α.hi) (@optimisticPreorder_iff)

theorem optimisticPreorder_total : Std.Total optimisticPreorder :=
  coord1_total (fun α ↦ α.mid + α.hi) (@optimisticPreorder_iff)

theorem optimisticPreorder_isRegular : IsRegularOrder optimisticPreorder :=
  coord1_isRegular (fun α ↦ α.mid + α.hi) isLinearCoord_midHi (@optimisticPreorder_iff)

theorem zeroSymmSet_subset_positiveSet_optimisticPreorder :
    zeroSymmSet ⊆ positiveSet optimisticPreorder := by
  intro α hα
  rw [mem_zeroSymmSet_coords_iff] at hα
  rw [mem_positiveSet_iff, strictPart_optimisticPreorder_iff]
  simp only [mid_zero, hi_zero, add_zero]
  linarith

theorem optimisticPreorder_shuffles_nullifyingSet (α : TriangularFuzzy) :
    ∃ β ∈ nullifyingSet α, ¬ AntisymmRel optimisticPreorder β α := by
  let β := triangular (α.lo - 1) α.mid (α.hi + 1) (by linarith [α.lo_le_mid])
    (by linarith [α.mid_le_hi])
  refine ⟨β, ?_, fun h ↦ ?_⟩
  · rw [mem_nullifyingSet_iff]; simp [β]
  · have h1 := (optimisticPreorder_iff).mp h.1
    simp only [β, mid_triangular, hi_triangular] at h1
    linarith

/-- Optimistic total order $\le_O$ (`eq:OrdemOtmista`) extending $\preceq_O$. -/
def optimisticOrder (α β : TriangularFuzzy) : Prop :=
  α.mid + α.hi < β.mid + β.hi ∨
    (α.mid + α.hi = β.mid + β.hi ∧ (α.lo < β.lo ∨ (α.lo = β.lo ∧ α.mid ≤ β.mid)))

lemma optimisticOrder_def (α β : TriangularFuzzy) :
    optimisticOrder α β =
      (α.mid + α.hi < β.mid + β.hi ∨
        (α.mid + α.hi = β.mid + β.hi ∧ (α.lo < β.lo ∨ (α.lo = β.lo ∧ α.mid ≤ β.mid)))) := by
  rfl

@[simp]
theorem optimisticOrder_iff {α β : TriangularFuzzy} :
    optimisticOrder α β ↔
      α.mid + α.hi < β.mid + β.hi ∨
        (α.mid + α.hi = β.mid + β.hi ∧ (α.lo < β.lo ∨ (α.lo = β.lo ∧ α.mid ≤ β.mid))) := by
  exact Iff.rfl

theorem strictPart_optimisticOrder_iff {α β : TriangularFuzzy} :
    StrictPart optimisticOrder α β ↔
      α.mid + α.hi < β.mid + β.hi ∨
        (α.mid + α.hi = β.mid + β.hi ∧ (α.lo < β.lo ∨ (α.lo = β.lo ∧ α.mid < β.mid))) :=
  lex3_strictPart_iff (fun α ↦ α.mid + α.hi) TriangularFuzzy.lo TriangularFuzzy.mid
    (@optimisticOrder_iff)

theorem optimisticOrder_isLinearOrder : IsLinearOrder TriangularFuzzy optimisticOrder :=
  lex3_isLinearOrder (fun α ↦ α.mid + α.hi) TriangularFuzzy.lo TriangularFuzzy.mid
    (@optimisticOrder_iff) fun _ _ h1 h2 h3 ↦ ext_coords h2 h3 (by linarith)

theorem optimisticOrder_isRegular : IsRegularOrder optimisticOrder :=
  lex3_isRegular (fun α ↦ α.mid + α.hi) TriangularFuzzy.lo TriangularFuzzy.mid
    isLinearCoord_midHi isLinearCoord_lo isLinearCoord_mid
    (@optimisticOrder_iff) fun _ _ h1 h2 h3 ↦ ext_coords h2 h3 (by linarith)

theorem optimisticOrder_le_preorder {α β : TriangularFuzzy} (h : optimisticOrder α β) :
    optimisticPreorder α β := by
  rw [optimisticOrder_iff] at h
  rw [optimisticPreorder_iff]
  rcases h with h1 | ⟨h1, _⟩ <;> exact h1.le

theorem strictPart_optimisticPreorder_imp {α β : TriangularFuzzy}
    (h : StrictPart optimisticPreorder α β) : StrictPart optimisticOrder α β := by
  rw [strictPart_optimisticPreorder_iff] at h
  exact strictPart_optimisticOrder_iff.mpr (Or.inl h)

theorem zeroSymmSet_subset_positiveSet_optimisticOrder :
    zeroSymmSet ⊆ positiveSet optimisticOrder := fun _ hα ↦
  mem_positiveSet_iff.mpr <|
    strictPart_optimisticPreorder_imp
      (mem_positiveSet_iff.mp (zeroSymmSet_subset_positiveSet_optimisticPreorder hα))

theorem not_isWeakTrichotomy_optimisticOrder : ¬ IsWeakTrichotomy optimisticOrder := by
  let α := triangular (-1) 0 2 (by linarith) (by linarith)
  refine not_wlt_of_both_strict α (fun h ↦ by have := congrArg lo h; simp [α] at this)
    (fun h ↦ by rw [mem_zeroSymmSet_coords_iff] at h; simp [α] at h) ?_ ?_
  · rw [strictPart_optimisticOrder_iff]; simp [α]
  · rw [strictPart_optimisticOrder_iff]; simp [α]

/-! ## Section 3: Total Sum Preorder and Orders (`exa:Pre-ordemT`) -/

/-- Total sum preorder $\preceq_T$ on $\mathbb{T}$, comparing $a_1 + a + a_2$. -/
def totalSumPreorder (α β : TriangularFuzzy) : Prop :=
  α.lo + α.mid + α.hi ≤ β.lo + β.mid + β.hi

lemma totalSumPreorder_def (α β : TriangularFuzzy) :
    totalSumPreorder α β = (α.lo + α.mid + α.hi ≤ β.lo + β.mid + β.hi) := by
  rfl

@[simp]
theorem totalSumPreorder_iff {α β : TriangularFuzzy} :
    totalSumPreorder α β ↔ α.lo + α.mid + α.hi ≤ β.lo + β.mid + β.hi := by
  exact Iff.rfl

theorem strictPart_totalSumPreorder_iff {α β : TriangularFuzzy} :
    StrictPart totalSumPreorder α β ↔ α.lo + α.mid + α.hi < β.lo + β.mid + β.hi :=
  coord1_strictPart_iff (fun α ↦ α.lo + α.mid + α.hi) (@totalSumPreorder_iff)

theorem totalSumPreorder_isPreorder : IsPreorder TriangularFuzzy totalSumPreorder :=
  coord1_isPreorder (fun α ↦ α.lo + α.mid + α.hi) (@totalSumPreorder_iff)

theorem totalSumPreorder_total : Std.Total totalSumPreorder :=
  coord1_total (fun α ↦ α.lo + α.mid + α.hi) (@totalSumPreorder_iff)

theorem totalSumPreorder_isRegular : IsRegularOrder totalSumPreorder :=
  coord1_isRegular (fun α ↦ α.lo + α.mid + α.hi) isLinearCoord_totalSum (@totalSumPreorder_iff)

theorem nullifyingSet_subset_antisymmRel_totalSumPreorder (α : TriangularFuzzy) :
    nullifyingSet α ⊆ {β : TriangularFuzzy | AntisymmRel totalSumPreorder β α} := by
  intro β hβ
  rw [mem_nullifyingSet_iff] at hβ
  exact ⟨(totalSumPreorder_iff).mpr (by linarith [hβ.1, hβ.2]),
    (totalSumPreorder_iff).mpr (by linarith [hβ.1, hβ.2])⟩

/-- Total sum order $\le_T$ (`eq:OrdemSomaTotal`), regular and satisfying WLT. -/
def totalSumOrder (α β : TriangularFuzzy) : Prop :=
  α.lo + α.mid + α.hi < β.lo + β.mid + β.hi ∨
    (α.lo + α.mid + α.hi = β.lo + β.mid + β.hi ∧
      (α.mid < β.mid ∨ (α.mid = β.mid ∧ α.hi ≤ β.hi)))

lemma totalSumOrder_def (α β : TriangularFuzzy) :
    totalSumOrder α β =
      (α.lo + α.mid + α.hi < β.lo + β.mid + β.hi ∨
        (α.lo + α.mid + α.hi = β.lo + β.mid + β.hi ∧
          (α.mid < β.mid ∨ (α.mid = β.mid ∧ α.hi ≤ β.hi)))) := by
  rfl

@[simp]
theorem totalSumOrder_iff {α β : TriangularFuzzy} :
    totalSumOrder α β ↔
      α.lo + α.mid + α.hi < β.lo + β.mid + β.hi ∨
        (α.lo + α.mid + α.hi = β.lo + β.mid + β.hi ∧
          (α.mid < β.mid ∨ (α.mid = β.mid ∧ α.hi ≤ β.hi))) := by
  exact Iff.rfl

theorem strictPart_totalSumOrder_iff {α β : TriangularFuzzy} :
    StrictPart totalSumOrder α β ↔
      α.lo + α.mid + α.hi < β.lo + β.mid + β.hi ∨
        (α.lo + α.mid + α.hi = β.lo + β.mid + β.hi ∧
          (α.mid < β.mid ∨ (α.mid = β.mid ∧ α.hi < β.hi))) :=
  lex3_strictPart_iff (fun α ↦ α.lo + α.mid + α.hi) TriangularFuzzy.mid TriangularFuzzy.hi
    (@totalSumOrder_iff)

theorem totalSumOrder_isLinearOrder : IsLinearOrder TriangularFuzzy totalSumOrder :=
  lex3_isLinearOrder (fun α ↦ α.lo + α.mid + α.hi) TriangularFuzzy.mid TriangularFuzzy.hi
    (@totalSumOrder_iff) fun _ _ h1 h2 h3 ↦ ext_coords (by linarith) h2 h3

theorem totalSumOrder_isRegular : IsRegularOrder totalSumOrder :=
  lex3_isRegular (fun α ↦ α.lo + α.mid + α.hi) TriangularFuzzy.mid TriangularFuzzy.hi
    isLinearCoord_totalSum isLinearCoord_mid isLinearCoord_hi
    (@totalSumOrder_iff) fun _ _ h1 h2 h3 ↦ ext_coords (by linarith) h2 h3

theorem totalSumOrder_le_preorder {α β : TriangularFuzzy} (h : totalSumOrder α β) :
    totalSumPreorder α β := by
  rw [totalSumOrder_iff] at h
  rw [totalSumPreorder_iff]
  rcases h with h1 | ⟨h1, _⟩ <;> exact h1.le

theorem strictPart_totalSumPreorder_imp {α β : TriangularFuzzy}
    (h : StrictPart totalSumPreorder α β) : StrictPart totalSumOrder α β := by
  rw [strictPart_totalSumPreorder_iff] at h
  exact strictPart_totalSumOrder_iff.mpr (Or.inl h)

theorem zeroSymmSet_subset_positiveSet_totalSumOrder :
    zeroSymmSet ⊆ positiveSet totalSumOrder := by
  intro α hα
  rw [mem_zeroSymmSet_coords_iff] at hα
  rw [mem_positiveSet_iff, strictPart_totalSumOrder_iff]
  exact Or.inr ⟨by simp; linarith, Or.inr ⟨by simp [hα.2.1], by simp [hα.2.2]⟩⟩

theorem isWeakTrichotomy_totalSumOrder : IsWeakTrichotomy totalSumOrder :=
  wlt_of_two_odd_coords (fun α ↦ α.lo + α.mid + α.hi) TriangularFuzzy.mid
    (fun α ↦ by rw [lo_neg, mid_neg, hi_neg]; ring) (fun α ↦ mid_neg α)
    (by simp) (by simp)
    (fun _ _ h ↦ strictPart_totalSumOrder_iff.mpr (Or.inl h))
    (fun _ _ h1 h2 ↦ strictPart_totalSumOrder_iff.mpr (Or.inr ⟨h1, Or.inl h2⟩))
    (fun α hnot hs hm ↦ by
      have hlo : α.lo = -α.hi := by linarith
      rcases lt_or_eq_of_le (hm ▸ α.mid_le_hi) with hpos | h0
      · exact False.elim (hnot (mem_zeroSymmSet_coords_iff.mpr ⟨hlo, hm, hpos⟩))
      · exact ext_coords (by rw [lo_zero]; linarith) (by simp [hm]) (by simp [h0]))

/-- Alternative regular extension $\le'_T$ (`eq:OrdemT'`) of $\preceq_T$, violating WLT. -/
def totalSumAltOrder (α β : TriangularFuzzy) : Prop :=
  α.lo + α.mid + α.hi < β.lo + β.mid + β.hi ∨
    (α.lo + α.mid + α.hi = β.lo + β.mid + β.hi ∧
      (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.mid ≤ β.mid)))

lemma totalSumAltOrder_def (α β : TriangularFuzzy) :
    totalSumAltOrder α β =
      (α.lo + α.mid + α.hi < β.lo + β.mid + β.hi ∨
        (α.lo + α.mid + α.hi = β.lo + β.mid + β.hi ∧
          (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.mid ≤ β.mid)))) := by
  rfl

@[simp]
theorem totalSumAltOrder_iff {α β : TriangularFuzzy} :
    totalSumAltOrder α β ↔
      α.lo + α.mid + α.hi < β.lo + β.mid + β.hi ∨
        (α.lo + α.mid + α.hi = β.lo + β.mid + β.hi ∧
          (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.mid ≤ β.mid))) := by
  exact Iff.rfl

theorem strictPart_totalSumAltOrder_iff {α β : TriangularFuzzy} :
    StrictPart totalSumAltOrder α β ↔
      α.lo + α.mid + α.hi < β.lo + β.mid + β.hi ∨
        (α.lo + α.mid + α.hi = β.lo + β.mid + β.hi ∧
          (α.hi < β.hi ∨ (α.hi = β.hi ∧ α.mid < β.mid))) :=
  lex3_strictPart_iff (fun α ↦ α.lo + α.mid + α.hi) TriangularFuzzy.hi TriangularFuzzy.mid
    (@totalSumAltOrder_iff)

theorem totalSumAltOrder_isLinearOrder : IsLinearOrder TriangularFuzzy totalSumAltOrder :=
  lex3_isLinearOrder (fun α ↦ α.lo + α.mid + α.hi) TriangularFuzzy.hi TriangularFuzzy.mid
    (@totalSumAltOrder_iff) fun _ _ h1 h3 h2 ↦ ext_coords (by linarith) h2 h3

theorem totalSumAltOrder_isRegular : IsRegularOrder totalSumAltOrder :=
  lex3_isRegular (fun α ↦ α.lo + α.mid + α.hi) TriangularFuzzy.hi TriangularFuzzy.mid
    isLinearCoord_totalSum isLinearCoord_hi isLinearCoord_mid
    (@totalSumAltOrder_iff) fun _ _ h1 h3 h2 ↦ ext_coords (by linarith) h2 h3

theorem totalSumAltOrder_le_preorder {α β : TriangularFuzzy} (h : totalSumAltOrder α β) :
    totalSumPreorder α β := by
  rw [totalSumAltOrder_iff] at h
  rw [totalSumPreorder_iff]
  rcases h with h1 | ⟨h1, _⟩ <;> exact h1.le

theorem strictPart_totalSumPreorder_imp_alt {α β : TriangularFuzzy}
    (h : StrictPart totalSumPreorder α β) : StrictPart totalSumAltOrder α β := by
  rw [strictPart_totalSumPreorder_iff] at h
  exact strictPart_totalSumAltOrder_iff.mpr (Or.inl h)

theorem zeroSymmSet_subset_positiveSet_totalSumAltOrder :
    zeroSymmSet ⊆ positiveSet totalSumAltOrder := by
  intro α hα
  rw [mem_zeroSymmSet_coords_iff] at hα
  rw [mem_positiveSet_iff, strictPart_totalSumAltOrder_iff]
  exact Or.inr ⟨by simp; linarith, Or.inl (by simp [hα.2.2])⟩

theorem not_isWeakTrichotomy_totalSumAltOrder : ¬ IsWeakTrichotomy totalSumAltOrder := by
  let α := triangular (-9) 1 8 (by linarith) (by linarith)
  refine not_wlt_of_both_strict α (fun h ↦ by have := congrArg mid h; simp [α] at this)
    (fun h ↦ by rw [mem_zeroSymmSet_coords_iff] at h; simp [α] at h) ?_ ?_
  · rw [strictPart_totalSumAltOrder_iff]
    exact Or.inr ⟨by simp [α]; linarith, Or.inl (by simp [α])⟩
  · rw [strictPart_totalSumAltOrder_iff]
    exact Or.inr ⟨by simp [α]; linarith, Or.inl (by simp [α])⟩

/-! ## Section 4: Upper-Sum and Lower-Sum Orders (`eq:SomaSuperior`, `eq:SomaInferior`) -/

/-- Upper-sum order $\le^+$ (`eq:SomaSuperior`), regular, $\pi$-compatible, and WLT. -/
def upperSumOrder (α β : TriangularFuzzy) : Prop :=
  α.mid < β.mid ∨
    (α.mid = β.mid ∧ (α.lo + α.hi < β.lo + β.hi ∨ (α.lo + α.hi = β.lo + β.hi ∧ α.hi ≤ β.hi)))

lemma upperSumOrder_def (α β : TriangularFuzzy) :
    upperSumOrder α β =
      (α.mid < β.mid ∨
        (α.mid = β.mid ∧
          (α.lo + α.hi < β.lo + β.hi ∨ (α.lo + α.hi = β.lo + β.hi ∧ α.hi ≤ β.hi)))) := by
  rfl

@[simp]
theorem upperSumOrder_iff {α β : TriangularFuzzy} :
    upperSumOrder α β ↔
      α.mid < β.mid ∨
        (α.mid = β.mid ∧
          (α.lo + α.hi < β.lo + β.hi ∨ (α.lo + α.hi = β.lo + β.hi ∧ α.hi ≤ β.hi))) := by
  exact Iff.rfl

theorem strictPart_upperSumOrder_iff {α β : TriangularFuzzy} :
    StrictPart upperSumOrder α β ↔
      α.mid < β.mid ∨
        (α.mid = β.mid ∧
          (α.lo + α.hi < β.lo + β.hi ∨ (α.lo + α.hi = β.lo + β.hi ∧ α.hi < β.hi))) :=
  lex3_strictPart_iff TriangularFuzzy.mid (fun α ↦ α.lo + α.hi) TriangularFuzzy.hi
    (@upperSumOrder_iff)

theorem upperSumOrder_isLinearOrder : IsLinearOrder TriangularFuzzy upperSumOrder :=
  lex3_isLinearOrder TriangularFuzzy.mid (fun α ↦ α.lo + α.hi) TriangularFuzzy.hi
    (@upperSumOrder_iff) fun _ _ h1 h2 h3 ↦ ext_coords (by linarith) h1 h3

theorem upperSumOrder_isRegular : IsRegularOrder upperSumOrder :=
  lex3_isRegular TriangularFuzzy.mid (fun α ↦ α.lo + α.hi) TriangularFuzzy.hi
    isLinearCoord_mid isLinearCoord_loHi isLinearCoord_hi
    (@upperSumOrder_iff) fun _ _ h1 h2 h3 ↦ ext_coords (by linarith) h1 h3

theorem upperSumOrder_isProjectionCompatible : IsProjectionCompatible upperSumOrder := by
  rw [isProjectionCompatible_iff]
  intro α β h
  exact strictPart_upperSumOrder_iff.mpr (Or.inl h)

theorem zeroSymmSet_subset_positiveSet_upperSumOrder :
    zeroSymmSet ⊆ positiveSet upperSumOrder := by
  intro α hα
  rw [mem_zeroSymmSet_coords_iff] at hα
  rw [mem_positiveSet_iff, strictPart_upperSumOrder_iff]
  exact Or.inr ⟨by simp [hα.2.1], Or.inr ⟨by simp; linarith, by simp [hα.2.2]⟩⟩

theorem isWeakTrichotomy_upperSumOrder : IsWeakTrichotomy upperSumOrder :=
  wlt_of_two_odd_coords TriangularFuzzy.mid (fun α ↦ α.lo + α.hi)
    (fun α ↦ mid_neg α) (fun α ↦ by rw [lo_neg, hi_neg]; ring)
    (by simp) (by simp)
    (fun _ _ h ↦ strictPart_upperSumOrder_iff.mpr (Or.inl h))
    (fun _ _ h1 h2 ↦ strictPart_upperSumOrder_iff.mpr (Or.inr ⟨h1, Or.inl h2⟩))
    (fun α hnot hm hs ↦ by
      have hlo : α.lo = -α.hi := by linarith
      rcases lt_or_eq_of_le (hm ▸ α.mid_le_hi) with hpos | h0
      · exact False.elim (hnot (mem_zeroSymmSet_coords_iff.mpr ⟨hlo, hm, hpos⟩))
      · exact ext_coords (by rw [lo_zero]; linarith) (by simp [hm]) (by simp [h0]))

/-- Lower-sum order $\le_+$ (`eq:SomaInferior`), regular, $\pi$-compatible, and WLT. -/
def lowerSumOrder (α β : TriangularFuzzy) : Prop :=
  α.mid < β.mid ∨
    (α.mid = β.mid ∧ (α.lo + α.hi < β.lo + β.hi ∨ (α.lo + α.hi = β.lo + β.hi ∧ α.lo ≤ β.lo)))

lemma lowerSumOrder_def (α β : TriangularFuzzy) :
    lowerSumOrder α β =
      (α.mid < β.mid ∨
        (α.mid = β.mid ∧
          (α.lo + α.hi < β.lo + β.hi ∨ (α.lo + α.hi = β.lo + β.hi ∧ α.lo ≤ β.lo)))) := by
  rfl

@[simp]
theorem lowerSumOrder_iff {α β : TriangularFuzzy} :
    lowerSumOrder α β ↔
      α.mid < β.mid ∨
        (α.mid = β.mid ∧
          (α.lo + α.hi < β.lo + β.hi ∨ (α.lo + α.hi = β.lo + β.hi ∧ α.lo ≤ β.lo))) := by
  exact Iff.rfl

theorem strictPart_lowerSumOrder_iff {α β : TriangularFuzzy} :
    StrictPart lowerSumOrder α β ↔
      α.mid < β.mid ∨
        (α.mid = β.mid ∧
          (α.lo + α.hi < β.lo + β.hi ∨ (α.lo + α.hi = β.lo + β.hi ∧ α.lo < β.lo))) :=
  lex3_strictPart_iff TriangularFuzzy.mid (fun α ↦ α.lo + α.hi) TriangularFuzzy.lo
    (@lowerSumOrder_iff)

theorem lowerSumOrder_isLinearOrder : IsLinearOrder TriangularFuzzy lowerSumOrder :=
  lex3_isLinearOrder TriangularFuzzy.mid (fun α ↦ α.lo + α.hi) TriangularFuzzy.lo
    (@lowerSumOrder_iff) fun _ _ h1 h2 h3 ↦ ext_coords h3 h1 (by linarith)

theorem lowerSumOrder_isRegular : IsRegularOrder lowerSumOrder :=
  lex3_isRegular TriangularFuzzy.mid (fun α ↦ α.lo + α.hi) TriangularFuzzy.lo
    isLinearCoord_mid isLinearCoord_loHi isLinearCoord_lo
    (@lowerSumOrder_iff) fun _ _ h1 h2 h3 ↦ ext_coords h3 h1 (by linarith)

theorem lowerSumOrder_isProjectionCompatible : IsProjectionCompatible lowerSumOrder := by
  rw [isProjectionCompatible_iff]
  intro α β h
  exact strictPart_lowerSumOrder_iff.mpr (Or.inl h)

theorem disjoint_zeroSymmSet_positiveSet_lowerSumOrder :
    Disjoint zeroSymmSet (positiveSet lowerSumOrder) := by
  refine Set.disjoint_left.mpr fun α hα hpos ↦ ?_
  rw [mem_zeroSymmSet_coords_iff] at hα
  rw [mem_positiveSet_iff, strictPart_lowerSumOrder_iff] at hpos
  simp only [lo_zero, mid_zero, hi_zero, add_zero] at hpos
  rcases hpos with h | ⟨_, h | ⟨_, h⟩⟩ <;> linarith

theorem isWeakTrichotomy_lowerSumOrder : IsWeakTrichotomy lowerSumOrder :=
  wlt_of_two_odd_coords TriangularFuzzy.mid (fun α ↦ α.lo + α.hi)
    (fun α ↦ mid_neg α) (fun α ↦ by rw [lo_neg, hi_neg]; ring)
    (by simp) (by simp)
    (fun _ _ h ↦ strictPart_lowerSumOrder_iff.mpr (Or.inl h))
    (fun _ _ h1 h2 ↦ strictPart_lowerSumOrder_iff.mpr (Or.inr ⟨h1, Or.inl h2⟩))
    (fun α hnot hm hs ↦ by
      have hlo : α.lo = -α.hi := by linarith
      rcases lt_or_eq_of_le (hm ▸ α.mid_le_hi) with hpos | h0
      · exact False.elim (hnot (mem_zeroSymmSet_coords_iff.mpr ⟨hlo, hm, hpos⟩))
      · exact ext_coords (by rw [lo_zero]; linarith) (by simp [hm]) (by simp [h0]))

/-! ## Section 5: Molinari Relations (`exa:OrdemMolinari`) -/

/-- Molinari relation $\preceq^w$ on $\mathbb{T}$ (`exa:OrdemMolinari`). Note that despite being
called a partial order in the source, it is a regular partial preorder failing antisymmetry on
every non-singleton nullifying class. -/
def molinariPartialOrder (α β : TriangularFuzzy) : Prop :=
  α.mid ≤ β.mid ∧ α.lo + 2 * α.mid + α.hi ≤ β.lo + 2 * β.mid + β.hi

lemma molinariPartialOrder_def (α β : TriangularFuzzy) :
    molinariPartialOrder α β =
      (α.mid ≤ β.mid ∧ α.lo + 2 * α.mid + α.hi ≤ β.lo + 2 * β.mid + β.hi) := by
  rfl

@[simp]
theorem molinariPartialOrder_iff {α β : TriangularFuzzy} :
    molinariPartialOrder α β ↔
      α.mid ≤ β.mid ∧ α.lo + 2 * α.mid + α.hi ≤ β.lo + 2 * β.mid + β.hi := by
  exact Iff.rfl

theorem molinariPartialOrder_isPreorder : IsPreorder TriangularFuzzy molinariPartialOrder where
  refl _ := ⟨le_rfl, le_rfl⟩
  trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem molinariPartialOrder_isRegular : IsRegularOrder molinariPartialOrder where
  arith_compat :=
    { add_compat := fun γ h ↦ (molinariPartialOrder_iff).mpr
        ⟨by simp only [mid_add]; linarith [h.1],
         by simp only [lo_add, mid_add, hi_add]; linarith [h.2]⟩
      smul_compat := fun ht h ↦ (molinariPartialOrder_iff).mpr
        ⟨by simp only [mid_smul]; exact mul_le_mul_of_nonneg_left h.1 ht,
         by simp only [lo_smul_of_nonneg ht, mid_smul, hi_smul_of_nonneg ht]
            nlinarith [h.2]⟩ }
  minmax_compat := (isMinMaxCompatible_iff_klirYuanRel molinariPartialOrder).mpr fun α β hky ↦
    ⟨(klirYuanRel_iff.mp hky).2.1,
     by have h := klirYuanRel_iff.mp hky; linarith [h.1, h.2.1, h.2.2]⟩

theorem antisymmRel_molinariPartialOrder_eq_nullifyingSet (α : TriangularFuzzy) :
    {β : TriangularFuzzy | AntisymmRel molinariPartialOrder β α} = nullifyingSet α := by
  ext β
  simp only [Set.mem_ofPred_eq, mem_nullifyingSet_iff]
  constructor
  · rintro ⟨hba, hab⟩
    rw [molinariPartialOrder_iff] at hba hab
    have hm : β.mid = α.mid := le_antisymm hba.1 hab.1
    exact ⟨hm, by linarith [hba.2, hab.2]⟩
  · rintro ⟨hm, hs⟩
    exact ⟨⟨hm.le, by linarith⟩, ⟨hm.ge, by linarith⟩⟩

/-- Erratum witness for `exa:OrdemMolinari` (L1610): `molinariPartialOrder` is not
antisymmetric (`α = (-1, 0, 1)` and `β = 0` are mutually `⪯^w`-comparable yet distinct). -/
theorem molinariPartialOrder_not_antisymm : ¬ Std.Antisymm molinariPartialOrder := by
  intro h
  let α := triangular (-1) 0 1 (by linarith) (by linarith)
  have heq : α = 0 := h.antisymm α 0
    ⟨by simp [α], by simp [α]⟩ ⟨by simp [α], by simp [α]⟩
  have hlo := congrArg lo heq
  simp [α] at hlo

theorem molinariPartialOrder_not_isPartialOrder :
    ¬ IsPartialOrder TriangularFuzzy molinariPartialOrder := fun h ↦
  molinariPartialOrder_not_antisymm ⟨h.antisymm⟩

theorem molinariPartialOrder_not_total : ¬ Std.Total molinariPartialOrder := by
  intro h
  let α := triangular 0 0 2 (by linarith) (by linarith)
  let β := triangular (-2) 1 1 (by linarith) (by linarith)
  rcases h.total α β with h1 | h2
  · have hsum := h1.2
    simp [α, β] at hsum
  · have hmid := h2.1
    simp [α, β] at hmid
    linarith

/-- Molinari total preorder $\preceq^W$ on $\mathbb{T}$ (`exa:OrdemMolinari`). -/
def molinariTotalPreorder (α β : TriangularFuzzy) : Prop :=
  α.mid < β.mid ∨ (α.mid = β.mid ∧ α.lo + α.hi ≤ β.lo + β.hi)

lemma molinariTotalPreorder_def (α β : TriangularFuzzy) :
    molinariTotalPreorder α β =
      (α.mid < β.mid ∨ (α.mid = β.mid ∧ α.lo + α.hi ≤ β.lo + β.hi)) := by
  rfl

@[simp]
theorem molinariTotalPreorder_iff {α β : TriangularFuzzy} :
    molinariTotalPreorder α β ↔
      α.mid < β.mid ∨ (α.mid = β.mid ∧ α.lo + α.hi ≤ β.lo + β.hi) := by
  exact Iff.rfl

theorem strictPart_molinariTotalPreorder_iff {α β : TriangularFuzzy} :
    StrictPart molinariTotalPreorder α β ↔
      α.mid < β.mid ∨ (α.mid = β.mid ∧ α.lo + α.hi < β.lo + β.hi) :=
  lex2_strictPart_iff TriangularFuzzy.mid (fun α ↦ α.lo + α.hi) (@molinariTotalPreorder_iff)

theorem molinariTotalPreorder_isPreorder : IsPreorder TriangularFuzzy molinariTotalPreorder :=
  lex2_isPreorder TriangularFuzzy.mid (fun α ↦ α.lo + α.hi) (@molinariTotalPreorder_iff)

theorem molinariTotalPreorder_total : Std.Total molinariTotalPreorder :=
  lex2_total TriangularFuzzy.mid (fun α ↦ α.lo + α.hi) (@molinariTotalPreorder_iff)

theorem molinariTotalPreorder_isRegular : IsRegularOrder molinariTotalPreorder :=
  lex2_isRegular TriangularFuzzy.mid (fun α ↦ α.lo + α.hi)
    isLinearCoord_mid isLinearCoord_loHi (@molinariTotalPreorder_iff)

theorem molinariTotalPreorder_isProjectionCompatible :
    IsProjectionCompatible molinariTotalPreorder := by
  rw [isProjectionCompatible_iff]
  intro α β h
  exact strictPart_molinariTotalPreorder_iff.mpr (Or.inl h)

theorem antisymmRel_molinariTotalPreorder_eq_nullifyingSet (α : TriangularFuzzy) :
    {β : TriangularFuzzy | AntisymmRel molinariTotalPreorder β α} = nullifyingSet α := by
  ext β
  simp only [Set.mem_ofPred_eq, mem_nullifyingSet_iff]
  exact lex2_antisymmRel_iff TriangularFuzzy.mid (fun α ↦ α.lo + α.hi) (@molinariTotalPreorder_iff)

theorem upperSumOrder_le_molinariTotalPreorder {α β : TriangularFuzzy} (h : upperSumOrder α β) :
    molinariTotalPreorder α β := by
  rw [upperSumOrder_iff] at h
  rw [molinariTotalPreorder_iff]
  rcases h with h1 | ⟨h1, h2 | ⟨h2, _⟩⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2.le⟩
  · exact Or.inr ⟨h1, h2.le⟩

theorem lowerSumOrder_le_molinariTotalPreorder {α β : TriangularFuzzy} (h : lowerSumOrder α β) :
    molinariTotalPreorder α β := by
  rw [lowerSumOrder_iff] at h
  rw [molinariTotalPreorder_iff]
  rcases h with h1 | ⟨h1, h2 | ⟨h2, _⟩⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2.le⟩
  · exact Or.inr ⟨h1, h2.le⟩

end TriangularFuzzy

end

end Papers.arxiv_2504_21001
