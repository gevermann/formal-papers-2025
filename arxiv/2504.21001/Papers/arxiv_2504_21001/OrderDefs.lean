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

public import Papers.arxiv_2504_21001.Triangular
public import PaperLib.Order.Extension.LexicographicRefinement
public import Mathlib.Order.Defs.Unbundled

import Mathlib.Tactic.Linarith

/-!
# Order Compatibility Predicates, Fuzzy Absolute Value, Balls, and Intervals

This module defines the paper's order-theoretic notions on `TriangularFuzzy`: the natural
projection `naturalProj` and its pullback preorder, strict part `StrictPart`, dual relations,
positive sets, reasonable ranking methods (`def:MetodoRazoavel`), arithmetic compatibility
(`def:CompatibilidadeOp.Aritm.`), weak law of trichotomy (`def:LFT`), compatibility with the
natural projection (`def:CompProjNatural`), fuzzy absolute value and fuzzy distance
(`def:ValorAbsolutoDifuso`), open/closed fuzzy balls, and order intervals.

## Main declarations

- `TriangularFuzzy.naturalProj`, `TriangularFuzzy.naturalProjPreorder`: natural projection
  `π : 𝕋 → ℝ` and its pullback preorder `⪯_π`.
- `TriangularFuzzy.StrictPart`, `TriangularFuzzy.dualRel`, `TriangularFuzzy.positiveSet`.
- `TriangularFuzzy.IsReasonableRankingMethod`, `TriangularFuzzy.IsArithmeticCompatible`,
  `TriangularFuzzy.IsWeakTrichotomy`, `TriangularFuzzy.IsProjectionCompatible`.
- `TriangularFuzzy.fuzzyAbs`, `TriangularFuzzy.fuzzyDist`, `TriangularFuzzy.InducesFuzzyAbs`.
- `TriangularFuzzy.openFuzzyBall`, `TriangularFuzzy.closedFuzzyBall`,
  `TriangularFuzzy.IsOrderInterval`, `TriangularFuzzy.openOrderInterval`,
  `TriangularFuzzy.closedOrderInterval`, `TriangularFuzzy.halfOpenRightInterval`,
  `TriangularFuzzy.halfOpenLeftInterval`.

## Source correspondence

Formalizes Section 2 (`sec:DefinicoesBasicas`) order compatibility predicates,
`def:MetodoRazoavel`, `rem` (L262-271), `def:OrdemTotal`, `def:LFT`,
`def:CompatibilidadeOp.Aritm.`, `def:ProjNatural`, `def:CompProjNatural`,
`def:ValorAbsolutoDifuso`, open/closed balls, and intervals of arXiv:2504.21001v1.

## Formalization Notes

- `def:MetodoRazoavel` (iv): the source prints `\beta + \gamma \preceq \alpha + \gamma`, which
  contradicts (vi) (`0 \prec 1`); formalized with `\alpha + \gamma \preceq \beta + \gamma` and
  accompanied by `isReasonableRankingMethod_reversedSum_empty`.
- `def:ValorAbsolutoDifuso` (i): the source truncates `\alpha = \beta \in`; the exact scalar
  criterion `D(\alpha, \beta) = 0 ↔ α = β ∧ ∃ t, α = crisp t` is stated and proved in
  `fuzzyDist_eq_zero_iff` (`OrderDefs.lean`).
-/

namespace Papers.arxiv_2504_21001

@[expose] public section

namespace TriangularFuzzy

/-- Natural projection $\pi : \mathbb{T} \to \mathbb{R}$, sending $(a_1, a, a_2)$ to $a$. -/
noncomputable def naturalProj (α : TriangularFuzzy) : ℝ := α.mid

lemma naturalProj_def (α : TriangularFuzzy) : naturalProj α = α.mid := rfl

@[simp]
lemma naturalProj_apply (α : TriangularFuzzy) : naturalProj α = α.mid := rfl

/-- Pullback preorder $\preceq_\pi$ on $\mathbb{T}$ along `naturalProj`. -/
def naturalProjPreorder (α β : TriangularFuzzy) : Prop :=
  α.mid ≤ β.mid

lemma naturalProjPreorder_def (α β : TriangularFuzzy) :
    naturalProjPreorder α β = (α.mid ≤ β.mid) := rfl

@[simp]
lemma naturalProjPreorder_iff {α β : TriangularFuzzy} :
    naturalProjPreorder α β ↔ α.mid ≤ β.mid := Iff.rfl

/-- Strict part `Order.StrictPart r α β` (`α ⪯ β ∧ ¬ β ⪯ α`) on `TriangularFuzzy`. -/
abbrev StrictPart (r : TriangularFuzzy → TriangularFuzzy → Prop)
    (α β : TriangularFuzzy) : Prop :=
  Order.StrictPart r α β

lemma strictPart_naturalProjPreorder_iff {α β : TriangularFuzzy} :
    StrictPart naturalProjPreorder α β ↔ α.mid < β.mid := by
  rw [StrictPart, Order.strictPart_iff, naturalProjPreorder_iff, naturalProjPreorder_iff,
    lt_iff_le_not_ge]

/-- Dual relation $\preceq^*$ defined by $\alpha \preceq^* \beta \iff \beta \preceq \alpha$. -/
def dualRel (r : TriangularFuzzy → TriangularFuzzy → Prop) (α β : TriangularFuzzy) : Prop :=
  r β α

lemma dualRel_def (r : TriangularFuzzy → TriangularFuzzy → Prop) (α β : TriangularFuzzy) :
    dualRel r α β = r β α := rfl

@[simp]
lemma dualRel_iff {r : TriangularFuzzy → TriangularFuzzy → Prop} {α β : TriangularFuzzy} :
    dualRel r α β ↔ r β α := Iff.rfl

/-- Set of strictly positive elements $P_\preceq = \{\alpha \in \mathbb{T} \mid 0 \prec \alpha\}$.
-/
def positiveSet (r : TriangularFuzzy → TriangularFuzzy → Prop) : Set TriangularFuzzy :=
  {α : TriangularFuzzy | StrictPart r 0 α}

lemma positiveSet_def (r : TriangularFuzzy → TriangularFuzzy → Prop) :
    positiveSet r = {α : TriangularFuzzy | StrictPart r 0 α} := rfl

@[simp]
lemma mem_positiveSet_iff {r : TriangularFuzzy → TriangularFuzzy → Prop} {α : TriangularFuzzy} :
    α ∈ positiveSet r ↔ StrictPart r 0 α := Iff.rfl

/-- Wang–Kerre reasonable ranking method (`def:MetodoRazoavel`) on $\mathbb{T}$, with the
corrected monotone sum-compatibility condition `r α β → r (α + γ) (β + γ)`. -/
structure IsReasonableRankingMethod (r : TriangularFuzzy → TriangularFuzzy → Prop) : Prop where
  refl : ∀ α : TriangularFuzzy, r α α
  trans : ∀ {α β γ : TriangularFuzzy}, r α β → r β γ → r α γ
  add_compat : ∀ {α β : TriangularFuzzy} (γ : TriangularFuzzy), r α β → r (α + γ) (β + γ)
  smul_compat : ∀ {α β : TriangularFuzzy} {t : ℝ}, r 0 (crisp t) → r α β → r (t • α) (t • β)
  disjoint_support_strict : ∀ {α β : TriangularFuzzy}, α.hi < β.lo → StrictPart r α β

theorem IsReasonableRankingMethod.extends_real {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (hr : IsReasonableRankingMethod r) {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    StrictPart r (crisp t₁) (crisp t₂) :=
  hr.disjoint_support_strict (by simpa using h)

theorem IsReasonableRankingMethod.zero_le_crisp_iff
    {r : TriangularFuzzy → TriangularFuzzy → Prop} (hr : IsReasonableRankingMethod r) (t : ℝ) :
    r 0 (crisp t) ↔ 0 ≤ t := by
  constructor
  · intro h
    by_contra ht
    have hlt : t < 0 := not_le.mp ht
    have hst : StrictPart r (crisp t) 0 := hr.disjoint_support_strict (by simpa using hlt)
    exact hst.2 h
  · intro ht
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exact hr.refl 0
    · exact (hr.extends_real hpos).1

/-- Erratum witness for `def:MetodoRazoavel` (iv): no relation satisfies the literally printed
antitone sum compatibility (`r α β → r (β + γ) (α + γ)`) together with disjoint-support
strictness (vi). -/
theorem isReasonableRankingMethod_reversedSum_empty
    (r : TriangularFuzzy → TriangularFuzzy → Prop)
    (hrev : ∀ {α β : TriangularFuzzy} (γ : TriangularFuzzy), r α β → r (β + γ) (α + γ))
    (hsupp : ∀ {α β : TriangularFuzzy}, α.hi < β.lo → StrictPart r α β) : False := by
  have h01 : StrictPart r 0 (crisp 1) := hsupp (by simp)
  have h10 : r (crisp 1 + 0) (0 + 0) := hrev 0 h01.1
  simp only [add_zero] at h10
  exact h01.2 h10

/-- Compatibility with arithmetic operations (`def:CompatibilidadeOp.Aritm.`). -/
structure IsArithmeticCompatible (r : TriangularFuzzy → TriangularFuzzy → Prop) : Prop where
  add_compat : ∀ {α β : TriangularFuzzy} (γ : TriangularFuzzy), r α β → r (α + γ) (β + γ)
  smul_compat : ∀ {α β : TriangularFuzzy} {t : ℝ}, 0 ≤ t → r α β → r (t • α) (t • β)

theorem IsArithmeticCompatible.dual {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (hr : IsArithmeticCompatible r) : IsArithmeticCompatible (dualRel r) where
  add_compat γ h := hr.add_compat γ h
  smul_compat ht h := hr.smul_compat ht h

theorem IsArithmeticCompatible.strict_add_compat {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (hr : IsArithmeticCompatible r)
    {α β : TriangularFuzzy} (γ : TriangularFuzzy) (h : StrictPart r α β) :
    StrictPart r (α + γ) (β + γ) := by
  refine ⟨hr.add_compat γ h.1, fun hba ↦ ?_⟩
  have heq : α + γ = β + γ := antisymm_of r (hr.add_compat γ h.1) hba
  exact h.2 (by rw [add_right_cancel heq]; exact refl_of r β)

theorem IsArithmeticCompatible.add_cancel {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (hr : IsArithmeticCompatible r)
    {α β γ : TriangularFuzzy} (h : r (α + γ) (β + γ)) : r α β := by
  rcases total_of r α β with hab | hba
  · exact hab
  · have heq : α + γ = β + γ := antisymm_of r h (hr.add_compat γ hba)
    rw [add_right_cancel heq]
    exact refl_of r β

/-- Weak Law of Trichotomy (`def:LFT`). -/
def IsWeakTrichotomy (r : TriangularFuzzy → TriangularFuzzy → Prop) : Prop :=
  ∀ α : TriangularFuzzy, α ∉ zeroSymmSet →
    (α = 0 ∧ ¬ StrictPart r 0 α ∧ ¬ StrictPart r 0 (-α)) ∨
    (α ≠ 0 ∧ StrictPart r 0 α ∧ ¬ StrictPart r 0 (-α)) ∨
    (α ≠ 0 ∧ ¬ StrictPart r 0 α ∧ StrictPart r 0 (-α))

lemma isWeakTrichotomy_def (r : TriangularFuzzy → TriangularFuzzy → Prop) :
    IsWeakTrichotomy r =
      ∀ α : TriangularFuzzy, α ∉ zeroSymmSet →
        (α = 0 ∧ ¬ StrictPart r 0 α ∧ ¬ StrictPart r 0 (-α)) ∨
        (α ≠ 0 ∧ StrictPart r 0 α ∧ ¬ StrictPart r 0 (-α)) ∨
        (α ≠ 0 ∧ ¬ StrictPart r 0 α ∧ StrictPart r 0 (-α)) := rfl

theorem dualRel_isLinearOrder {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] : IsLinearOrder TriangularFuzzy (dualRel r) :=
  { refl := fun _ ↦ refl_of r _
    trans := fun _ _ _ h1 h2 ↦ trans_of r h2 h1
    antisymm := fun _ _ h1 h2 ↦ antisymm_of r h2 h1
    total := fun a b ↦ total_of r b a }

theorem IsWeakTrichotomy.dual {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (hwlt : IsWeakTrichotomy r) :
    IsWeakTrichotomy (dualRel r) := by
  intro α hα
  rcases hwlt α hα with ⟨rfl, _, _⟩ | ⟨hne, h0a, hn⟩ | ⟨hne, hn, h0na⟩
  · left
    simp only [neg_zero_tfn, true_and, StrictPart, Order.strictPart_iff, dualRel_iff]
    exact ⟨fun h ↦ h.2 h.1, fun h ↦ h.2 h.1⟩
  · right; right
    have hna0 : StrictPart r (-α) 0 := by
      have hr : r (-α) 0 := by
        by_contra h
        exact hn ⟨(total_of r 0 (-α)).resolve_right h, h⟩
      refine ⟨hr, fun h0 ↦ ?_⟩
      have heq : (-α) = 0 := antisymm_of r hr h0
      exact hne (by simpa [neg_zero_tfn] using congrArg (-·) heq)
    exact ⟨hne, fun h ↦ h0a.2 h.1, hna0⟩
  · right; left
    have ha0 : StrictPart r α 0 := by
      have hr : r α 0 := by
        by_contra h
        exact hn ⟨(total_of r 0 α).resolve_right h, h⟩
      exact ⟨hr, fun h0 ↦ hne (antisymm_of r hr h0)⟩
    exact ⟨hne, ha0, fun h ↦ h0na.2 h.1⟩

/-- Compatibility with the natural projection (`def:CompProjNatural`). -/
def IsProjectionCompatible (r : TriangularFuzzy → TriangularFuzzy → Prop) : Prop :=
  ∀ α β : TriangularFuzzy, α.mid < β.mid → StrictPart r α β

lemma isProjectionCompatible_def (r : TriangularFuzzy → TriangularFuzzy → Prop) :
    IsProjectionCompatible r =
      ∀ α β : TriangularFuzzy, α.mid < β.mid → StrictPart r α β := rfl

@[simp]
theorem isProjectionCompatible_iff {r : TriangularFuzzy → TriangularFuzzy → Prop} :
    IsProjectionCompatible r ↔ ∀ α β : TriangularFuzzy, α.mid < β.mid → StrictPart r α β :=
  Iff.rfl

/-- Fuzzy absolute value $|\alpha|_\preceq = \max_\preceq \{\alpha, -\alpha\}$. -/
noncomputable def fuzzyAbs (r : TriangularFuzzy → TriangularFuzzy → Prop)
    (α : TriangularFuzzy) : TriangularFuzzy :=
  by classical exact if r (-α) α then α else -α

lemma fuzzyAbs_def (r : TriangularFuzzy → TriangularFuzzy → Prop) (α : TriangularFuzzy) :
    fuzzyAbs r α = by classical exact if r (-α) α then α else -α := rfl

theorem fuzzyAbs_eq_self_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] {α : TriangularFuzzy} :
    fuzzyAbs r α = α ↔ r (-α) α := by
  classical
  rw [fuzzyAbs_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun heq ↦ by rw [heq] at h; exact absurd (refl_of r α) h, fun h2 ↦ absurd h2 h⟩

theorem fuzzyAbs_eq_neg_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] {α : TriangularFuzzy} :
    fuzzyAbs r α = -α ↔ r α (-α) := by
  classical
  rw [fuzzyAbs_def]
  split_ifs with h
  · exact ⟨fun heq ↦ heq ▸ refl_of r _, fun h2 ↦ antisymm_of r h2 h⟩
  · exact ⟨fun _ ↦ (total_of r α (-α)).resolve_right h, fun _ ↦ rfl⟩

theorem le_fuzzyAbs {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (α : TriangularFuzzy) :
    r α (fuzzyAbs r α) := by
  classical
  rw [fuzzyAbs_def]
  split_ifs with h
  · exact refl_of r α
  · exact (total_of r α (-α)).resolve_right h

theorem neg_le_fuzzyAbs {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (α : TriangularFuzzy) :
    r (-α) (fuzzyAbs r α) := by
  classical
  rw [fuzzyAbs_def]
  split_ifs with h
  · exact h
  · exact refl_of r (-α)

@[simp]
theorem fuzzyAbs_neg {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (α : TriangularFuzzy) :
    fuzzyAbs r (-α) = fuzzyAbs r α := by
  classical
  rw [fuzzyAbs_def, fuzzyAbs_def, neg_neg_tfn]
  split_ifs with h1 h2 h2
  · exact antisymm_of r h2 h1
  · rfl
  · rfl
  · exact absurd (total_of r α (-α)) (not_or.mpr ⟨h1, h2⟩)

/-- Definiteness `|α|_⪯ = 0 ↔ α = 0` for any total order. -/
@[simp]
theorem fuzzyAbs_eq_zero_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (α : TriangularFuzzy) :
    fuzzyAbs r α = 0 ↔ α = 0 := by
  constructor
  · intro h
    rw [fuzzyAbs_def] at h
    split_ifs at h
    · exact h
    · simpa [neg_zero_tfn] using congrArg (-·) h
  · rintro rfl
    exact fuzzyAbs_eq_self_iff.mpr (by rw [neg_zero_tfn]; exact refl_of r 0)

/-- Fuzzy distance $D_\preceq(\alpha, \beta) = |\alpha - \beta|_\preceq$. -/
noncomputable def fuzzyDist (r : TriangularFuzzy → TriangularFuzzy → Prop)
    (α β : TriangularFuzzy) : TriangularFuzzy :=
  fuzzyAbs r (α - β)

lemma fuzzyDist_def (r : TriangularFuzzy → TriangularFuzzy → Prop) (α β : TriangularFuzzy) :
    fuzzyDist r α β = fuzzyAbs r (α - β) := rfl

@[simp]
theorem fuzzyDist_apply (r : TriangularFuzzy → TriangularFuzzy → Prop) (α β : TriangularFuzzy) :
    fuzzyDist r α β = fuzzyAbs r (α - β) := rfl

/-- Exact zero-distance criterion `D_⪯(α, β) = 0 ↔ α = β ∧ ∃ t : ℝ, α = crisp t`
(repairing the truncated print `\alpha = \beta \in` in `def:ValorAbsolutoDifuso` (i)). -/
theorem fuzzyDist_eq_zero_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (α β : TriangularFuzzy) :
    fuzzyDist r α β = 0 ↔ α = β ∧ ∃ t : ℝ, α = crisp t := by
  rw [fuzzyDist_apply, fuzzyAbs_eq_zero_iff]
  constructor
  · intro h
    have hlo := congrArg lo h
    have hmid := congrArg mid h
    have hhi := congrArg hi h
    simp only [lo_sub, mid_sub, hi_sub, lo_zero, mid_zero, hi_zero] at hlo hmid hhi
    have hα : α.lo = α.mid ∧ α.mid = α.hi := by
      have := α.lo_le_mid; have := α.mid_le_hi
      have := β.lo_le_mid; have := β.mid_le_hi
      exact ⟨by linarith, by linarith⟩
    have heq : α = β := ext_coords (by linarith) (by linarith) (by linarith)
    exact ⟨heq, α.mid, ext_coords (by simp [hα.1]) (by simp) (by simp [hα.2])⟩
  · rintro ⟨rfl, t, rfl⟩
    rw [← crisp_sub, sub_self, crisp_zero]

/-- Symmetry `D_⪯(α, β) = D_⪯(β, α)` for any total order. -/
theorem fuzzyDist_symm {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (α β : TriangularFuzzy) :
    fuzzyDist r α β = fuzzyDist r β α := by
  rw [fuzzyDist_apply, fuzzyDist_apply, ← neg_sub_tfn α β, fuzzyAbs_neg]

/-- Predicate that a total order induces a well-behaved fuzzy absolute value
(`def:ValorAbsolutoDifuso`). -/
structure InducesFuzzyAbs (r : TriangularFuzzy → TriangularFuzzy → Prop) : Prop where
  nonneg : ∀ α : TriangularFuzzy, r 0 (fuzzyAbs r α)
  smul_hom : ∀ (t : ℝ) (α : TriangularFuzzy), fuzzyAbs r (t • α) = |t| • fuzzyAbs r α
  add_le : ∀ α β : TriangularFuzzy, r (fuzzyAbs r (α + β)) (fuzzyAbs r α + fuzzyAbs r β)
  triangle : ∀ α β γ : TriangularFuzzy,
    r (fuzzyAbs r (α - γ)) (fuzzyAbs r (α - β) + fuzzyAbs r (β - γ))

/-- Positivity `0 ⪯ D_⪯(α, β)` for any order inducing a fuzzy absolute value. -/
theorem InducesFuzzyAbs.fuzzyDist_nonneg {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (h : InducesFuzzyAbs r) (α β : TriangularFuzzy) : r 0 (fuzzyDist r α β) :=
  h.nonneg (α - β)

/-- Triangle inequality `D_⪯(α, γ) ⪯ D_⪯(α, β) + D_⪯(β, γ)` for any order inducing a fuzzy
absolute value. -/
theorem InducesFuzzyAbs.fuzzyDist_triangle {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (h : InducesFuzzyAbs r) (α β γ : TriangularFuzzy) :
    r (fuzzyDist r α γ) (fuzzyDist r α β + fuzzyDist r β γ) :=
  h.triangle α β γ

/-- Open fuzzy ball $\mathcal{B}_\preceq(\beta, \gamma) =
\{\alpha \in \mathbb{T} \mid |\alpha - \beta|_\preceq \prec \gamma\}$. -/
def openFuzzyBall (r : TriangularFuzzy → TriangularFuzzy → Prop)
    (β γ : TriangularFuzzy) : Set TriangularFuzzy :=
  {α : TriangularFuzzy | StrictPart r (fuzzyAbs r (α - β)) γ}

/-- Closed fuzzy ball $\overline{\mathcal{B}_\preceq}(\beta, \gamma) =
\{\alpha \in \mathbb{T} \mid |\alpha - \beta|_\preceq \preceq \gamma\}$. -/
def closedFuzzyBall (r : TriangularFuzzy → TriangularFuzzy → Prop)
    (β γ : TriangularFuzzy) : Set TriangularFuzzy :=
  {α : TriangularFuzzy | r (fuzzyAbs r (α - β)) γ}

@[simp]
lemma mem_openFuzzyBall_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    {β γ α : TriangularFuzzy} :
    α ∈ openFuzzyBall r β γ ↔ StrictPart r (fuzzyAbs r (α - β)) γ := Iff.rfl

@[simp]
lemma mem_closedFuzzyBall_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    {β γ α : TriangularFuzzy} :
    α ∈ closedFuzzyBall r β γ ↔ r (fuzzyAbs r (α - β)) γ := Iff.rfl

/-- Set-theoretic order interval predicate on $\mathbb{T}$. -/
def IsOrderInterval (r : TriangularFuzzy → TriangularFuzzy → Prop)
    (I : Set TriangularFuzzy) : Prop :=
  ∀ ⦃α β γ : TriangularFuzzy⦄, α ∈ I → β ∈ I → StrictPart r α γ → StrictPart r γ β → γ ∈ I

@[simp]
lemma isOrderInterval_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    {I : Set TriangularFuzzy} :
    IsOrderInterval r I ↔
      ∀ ⦃α β γ : TriangularFuzzy⦄, α ∈ I → β ∈ I →
        StrictPart r α γ → StrictPart r γ β → γ ∈ I := Iff.rfl

/-- Open order interval $(\alpha, \beta)_\preceq$. -/
def openOrderInterval (r : TriangularFuzzy → TriangularFuzzy → Prop)
    (α β : TriangularFuzzy) : Set TriangularFuzzy :=
  {γ : TriangularFuzzy | StrictPart r α γ ∧ StrictPart r γ β}

/-- Closed order interval $[\alpha, \beta]_\preceq$. -/
def closedOrderInterval (r : TriangularFuzzy → TriangularFuzzy → Prop)
    (α β : TriangularFuzzy) : Set TriangularFuzzy :=
  {γ : TriangularFuzzy | r α γ ∧ r γ β}

/-- Half-open order interval $[\alpha, \beta)_\preceq$. -/
def halfOpenRightInterval (r : TriangularFuzzy → TriangularFuzzy → Prop)
    (α β : TriangularFuzzy) : Set TriangularFuzzy :=
  {γ : TriangularFuzzy | r α γ ∧ StrictPart r γ β}

/-- Half-open order interval $(\alpha, \beta]_\preceq$. -/
def halfOpenLeftInterval (r : TriangularFuzzy → TriangularFuzzy → Prop)
    (α β : TriangularFuzzy) : Set TriangularFuzzy :=
  {γ : TriangularFuzzy | StrictPart r α γ ∧ r γ β}

@[simp]
lemma mem_openOrderInterval_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    {α β γ : TriangularFuzzy} :
    γ ∈ openOrderInterval r α β ↔ StrictPart r α γ ∧ StrictPart r γ β := Iff.rfl

@[simp]
lemma mem_closedOrderInterval_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    {α β γ : TriangularFuzzy} :
    γ ∈ closedOrderInterval r α β ↔ r α γ ∧ r γ β := Iff.rfl

@[simp]
lemma mem_halfOpenRightInterval_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    {α β γ : TriangularFuzzy} :
    γ ∈ halfOpenRightInterval r α β ↔ r α γ ∧ StrictPart r γ β := Iff.rfl

@[simp]
lemma mem_halfOpenLeftInterval_iff {r : TriangularFuzzy → TriangularFuzzy → Prop}
    {α β γ : TriangularFuzzy} :
    γ ∈ halfOpenLeftInterval r α β ↔ StrictPart r α γ ∧ r γ β := Iff.rfl

end TriangularFuzzy

end

end Papers.arxiv_2504_21001
