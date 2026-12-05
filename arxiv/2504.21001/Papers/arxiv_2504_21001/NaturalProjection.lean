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

public import Papers.arxiv_2504_21001.NullifyingAndWLT
public import Papers.arxiv_2504_21001.ConcreteOrders

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compatibility with the Natural Projection, Uniqueness, and Molinari Extensions

This module formalizes Section 5 (`sec:CompatibilidadeProjNatural`) of arXiv:2504.21001v1:
the fiberwise characterization of total orders compatible with the natural projection, the
symmetric difference identity for their positive sets, the characterization of positive sets for
regular projection-compatible orders (`prop:PositivosNumaOrdemNormal`), the properties of the
lower-sum positive set (including a counterexample to the unguarded inclusion claim), the
uniqueness theorem (`thm:UnicidadeOrdemNormalLFT`) showing that $\le^+$ and $\le_+$ are the only
regular projection-compatible WLT orders, the extensions of Molinari's total preorder $\preceq^W$
(`exa:OrdemMolinari`, including a counterexample when arithmetic compatibility is omitted), and
the invariance of the induced fuzzy absolute value (`thm:OrdensRegularesCompativeisProjNatural`).

## Main declarations

- `TriangularFuzzy.lem_CaracOrdensPreservadasPelaProjNatural`,
  `TriangularFuzzy.isProjectionCompatible_iff_exists_pair_fiberOrder`,
  `TriangularFuzzy.isProjectionCompatible_iff_exists_coord_fiberOrder`: fiber characterization of
  projection-compatible total orders.
- `TriangularFuzzy.posMid_subset_positiveSet`,
  `TriangularFuzzy.symmDiff_positiveSet_of_isProjectionCompatible`: positive sets differ only on
  $\pi^{-1}(0)$.
- `TriangularFuzzy.normalWLTPositiveSet`, `TriangularFuzzy.prop_PositivosNumaOrdemNormal`,
  `TriangularFuzzy.isWeakTrichotomy_iff_positiveSet_eq_normalWLTPositiveSet`,
  `TriangularFuzzy.positiveSet_upperSumOrder_eq`: positive set bounds and WLT characterization.
- `TriangularFuzzy.not_inducesFuzzyAbs_lowerSumOrder`,
  `TriangularFuzzy.positiveSet_lowerSumOrder_subset_of_isWeakTrichotomy`,
  `TriangularFuzzy.lowerSumOrder_posSet_not_subset_every_regular_projCompat`: lower-sum positive
  set behavior and erratum witness.
- `TriangularFuzzy.thm_UnicidadeOrdemNormalLFT`: uniqueness of $\le^+$ and $\le_+$ among regular
  projection-compatible WLT orders.
- `TriangularFuzzy.upperSumOrder_inducesFuzzyAbs`,
  `TriangularFuzzy.molinari_arithCompat_extensions`,
  `TriangularFuzzy.molinari_unique_arithCompat_fuzzyAbs_extension`,
  `TriangularFuzzy.molinariSplitOrder`: extensions of Molinari's total preorder $\preceq^W$.
- `TriangularFuzzy.fuzzyAbs_eq_upperSumOrder_of_regular_projCompat`,
  `TriangularFuzzy.thm_OrdensRegularesCompativeisProjNatural`: invariance and nonnegativity of
  `fuzzyAbs r`.

## Source correspondence

Formalizes `lem:CaracOrdensPreservadasPelaProjNatural` (L1472-1506), the symmetric difference
remark (L1508-1522), `prop:PositivosNumaOrdemNormal` (L1524-1559), the lower-sum positive-set
discussion (L1585-1588), `thm:UnicidadeOrdemNormalLFT` (L1591-1595), `exa:OrdemMolinari`
(L1634-1641), and `thm:OrdensRegularesCompativeisProjNatural` (L1643-1671) of arXiv:2504.21001v1.

## Formalization Notes

- Section 5 (L1587-1588): the source asserts that $P_{\le_+} \subseteq P_\preceq$ for every
  regular order $\preceq$ compatible with $\pi$. Without the weak law of trichotomy, this fails
  for $\le_{213}$ at $\alpha = (-1, 0, 2) \in P_{\le_+} \setminus P_{\le_{213}}$
  (`lowerSumOrder_posSet_not_subset_every_regular_projCompat`). The inclusion holds for all
  regular $\pi$-compatible WLT orders (`positiveSet_lowerSumOrder_subset_of_isWeakTrichotomy`).
- `exa:OrdemMolinari` (L1636-1640): the source states unconditionally that $\le^+$ and $\le_+$
  are the only total-order extensions of $\preceq^W$ on $\mathbb{T}$, using `th:OrdemNosAnuladores`
  which requires arithmetic compatibility. Without arithmetic compatibility, `molinariSplitOrder`
  (agreeing with $\le^+$ on $a \ge 0$ and $\le_+$ on $a < 0$) is a third total-order extension of
  $\preceq^W$ that also induces a fuzzy absolute value (`molinariSplitOrder_extends_molinari`,
  `molinariSplitOrder_ne_upper_and_lower`, `molinariSplitOrder_inducesFuzzyAbs`). Under
  arithmetic compatibility, $\le^+$ and $\le_+$ are indeed the unique extensions
  (`molinari_arithCompat_extensions`).
-/

namespace Papers.arxiv_2504_21001

public section

namespace TriangularFuzzy

/-! ## Section 1: Characterization of Projection-Compatible Total Orders -/

/-- Fiberwise characterization of total orders compatible with the natural projection
(`lem:CaracOrdensPreservadasPelaProjNatural`, subtype form). -/
theorem lem_CaracOrdensPreservadasPelaProjNatural
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r] :
    IsProjectionCompatible r ↔
      ∃ fiberOrder : ∀ a : ℝ,
        {p : ℝ × ℝ // p.1 ≤ a ∧ a ≤ p.2} → {p : ℝ × ℝ // p.1 ≤ a ∧ a ≤ p.2} → Prop,
        (∀ a : ℝ, IsLinearOrder {p : ℝ × ℝ // p.1 ≤ a ∧ a ≤ p.2} (fiberOrder a)) ∧
        ∀ α β : TriangularFuzzy,
          r α β ↔ α.mid < β.mid ∨
            ∃ h : α.mid = β.mid,
              fiberOrder α.mid ⟨(α.lo, α.hi), α.lo_le_mid, α.mid_le_hi⟩
                ⟨(β.lo, β.hi), h ▸ β.lo_le_mid, h ▸ β.mid_le_hi⟩ := by
  constructor
  · intro hproj
    let fiberOrder : ∀ a : ℝ,
        {p : ℝ × ℝ // p.1 ≤ a ∧ a ≤ p.2} → {p : ℝ × ℝ // p.1 ≤ a ∧ a ≤ p.2} → Prop :=
      fun a p q ↦
        r (triangular p.1.1 a p.1.2 p.2.1 p.2.2) (triangular q.1.1 a q.1.2 q.2.1 q.2.2)
    refine ⟨fiberOrder, fun a ↦ ?_, fun α β ↦ ?_⟩
    · exact
        { refl := fun p ↦ refl_of r _
          trans := fun _ _ _ hpq hqs ↦ trans_of r hpq hqs
          antisymm := fun p q hpq hqp ↦ by
            have heq := antisymm_of r hpq hqp
            have h1 := congrArg lo heq
            have h2 := congrArg hi heq
            simp only [lo_triangular, hi_triangular] at h1 h2
            exact Subtype.ext (Prod.ext h1 h2)
          total := fun p q ↦ total_of r _ _ }
    · constructor
      · intro hr
        rcases lt_trichotomy α.mid β.mid with hlt | heq | hgt
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, ?_⟩
          have hα : triangular α.lo α.mid α.hi α.lo_le_mid α.mid_le_hi = α :=
            triangular_lo_mid_hi α
          have hβ : triangular β.lo α.mid β.hi (heq ▸ β.lo_le_mid) (heq ▸ β.mid_le_hi) = β :=
            ext_coords (by simp) (by simp [heq]) (by simp)
          dsimp only [fiberOrder]
          rwa [hα, hβ]
        · have hst := (isProjectionCompatible_iff.mp hproj) β α hgt
          exact absurd hr ((Order.strictPart_iff).mp hst).2
      · rintro (hlt | ⟨heq, hfib⟩)
        · exact ((Order.strictPart_iff).mp ((isProjectionCompatible_iff.mp hproj) α β hlt)).1
        · have hα : triangular α.lo α.mid α.hi α.lo_le_mid α.mid_le_hi = α :=
            triangular_lo_mid_hi α
          have hβ : triangular β.lo α.mid β.hi (heq ▸ β.lo_le_mid) (heq ▸ β.mid_le_hi) = β :=
            ext_coords (by simp) (by simp [heq]) (by simp)
          dsimp only [fiberOrder] at hfib
          rwa [hα, hβ] at hfib
  · rintro ⟨fiberOrder, _, hchar⟩
    rw [isProjectionCompatible_iff]
    intro α β hlt
    refine (Order.strictPart_iff).mpr ⟨(hchar α β).mpr (Or.inl hlt), fun hba ↦ ?_⟩
    rcases (hchar β α).mp hba with hgt | ⟨heq, _⟩ <;> linarith

/-- Non-subtype fiberwise characterization of total orders compatible with the natural projection
(`lem:CaracOrdensPreservadasPelaProjNatural`). -/
theorem isProjectionCompatible_iff_exists_pair_fiberOrder
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r] :
    IsProjectionCompatible r ↔
      ∃ fiberOrder : ℝ → (ℝ × ℝ) → (ℝ × ℝ) → Prop,
        (∀ a : ℝ, IsLinearOrder {p : ℝ × ℝ // p.1 ≤ a ∧ a ≤ p.2}
          (fun p q ↦ fiberOrder a p.1 q.1)) ∧
        ∀ α β : TriangularFuzzy,
          r α β ↔ α.mid < β.mid ∨ (α.mid = β.mid ∧ fiberOrder α.mid (α.lo, α.hi) (β.lo, β.hi)) := by
  constructor
  · intro hproj
    obtain ⟨fSub, hlin, hchar⟩ := lem_CaracOrdensPreservadasPelaProjNatural.mp hproj
    let fiberOrder : ℝ → (ℝ × ℝ) → (ℝ × ℝ) → Prop := fun a p q ↦
      ∃ (hp : p.1 ≤ a ∧ a ≤ p.2) (hq : q.1 ≤ a ∧ a ≤ q.2), fSub a ⟨p, hp⟩ ⟨q, hq⟩
    have hsub_iff : ∀ (a : ℝ) (p q : {p : ℝ × ℝ // p.1 ≤ a ∧ a ≤ p.2}),
        fiberOrder a p.1 q.1 ↔ fSub a p q := by
      intro a p q
      exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨p.2, q.2, h⟩⟩
    refine ⟨fiberOrder, fun a ↦ ?_, fun α β ↦ ?_⟩
    · have : IsLinearOrder {p : ℝ × ℝ // p.1 ≤ a ∧ a ≤ p.2} (fSub a) := hlin a
      exact
        { refl := fun p ↦ (hsub_iff a p p).mpr (refl_of (fSub a) p)
          trans := fun p q s hpq hqs ↦
            (hsub_iff a p s).mpr (trans_of (fSub a) ((hsub_iff a p q).mp hpq)
              ((hsub_iff a q s).mp hqs))
          antisymm := fun p q hpq hqp ↦
            antisymm_of (fSub a) ((hsub_iff a p q).mp hpq) ((hsub_iff a q p).mp hqp)
          total := fun p q ↦ (total_of (fSub a) p q).imp (hsub_iff a p q).mpr (hsub_iff a q p).mpr }
    · refine (hchar α β).trans (or_congr_right ?_)
      constructor
      · rintro ⟨heq, hfib⟩
        exact ⟨heq, ⟨α.lo_le_mid, α.mid_le_hi⟩, ⟨heq ▸ β.lo_le_mid, heq ▸ β.mid_le_hi⟩, hfib⟩
      · rintro ⟨heq, _, _, hfib⟩
        exact ⟨heq, hfib⟩
  · rintro ⟨fiberOrder, hlin, hchar⟩
    refine lem_CaracOrdensPreservadasPelaProjNatural.mpr
      ⟨fun a p q ↦ fiberOrder a p.1 q.1, hlin, fun α β ↦ ?_⟩
    refine (hchar α β).trans (or_congr_right ?_)
    exact ⟨fun ⟨heq, hfib⟩ ↦ ⟨heq, hfib⟩, fun ⟨heq, hfib⟩ ↦ ⟨heq, hfib⟩⟩

/-- Coordinate-triple fiberwise characterization of total orders compatible with the natural
projection (`lem:CaracOrdensPreservadasPelaProjNatural`). -/
theorem isProjectionCompatible_iff_exists_coord_fiberOrder
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r] :
    IsProjectionCompatible r ↔
      ∃ fiberOrder : ℝ → (ℝ × ℝ) → (ℝ × ℝ) → Prop,
        (∀ a : ℝ, IsLinearOrder {p : ℝ × ℝ // p.1 ≤ a ∧ a ≤ p.2}
          (fun p q ↦ fiberOrder a p.1 q.1)) ∧
        ∀ {x₁ a y₁ x₂ b y₂ : ℝ} (hx₁ : x₁ ≤ a) (hy₁ : a ≤ y₁) (hx₂ : x₂ ≤ b) (hy₂ : b ≤ y₂),
          r (triangular x₁ a y₁ hx₁ hy₁) (triangular x₂ b y₂ hx₂ hy₂) ↔
            a < b ∨ (a = b ∧ fiberOrder a (x₁, y₁) (x₂, y₂)) := by
  rw [isProjectionCompatible_iff_exists_pair_fiberOrder]
  refine exists_congr fun fiberOrder ↦ and_congr_right fun _ ↦
    ⟨fun h x₁ a y₁ x₂ b y₂ hx₁ hy₁ hx₂ hy₂ ↦ ?_, fun h α β ↦ ?_⟩
  · simpa only [lo_triangular, mid_triangular, hi_triangular] using
      h (triangular x₁ a y₁ hx₁ hy₁) (triangular x₂ b y₂ hx₂ hy₂)
  · have h' := h α.lo_le_mid α.mid_le_hi β.lo_le_mid β.mid_le_hi
    simpa only [triangular_lo_mid_hi] using h'

/-- Every element with strictly positive mode belongs to the positive set of a
projection-compatible relation. -/
theorem posMid_subset_positiveSet {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (hproj : IsProjectionCompatible r) :
    {α : TriangularFuzzy | 0 < α.mid} ⊆ positiveSet r := by
  intro α hα
  rw [Set.mem_ofPred_eq] at hα
  rw [mem_positiveSet_iff]
  exact (isProjectionCompatible_iff.mp hproj) 0 α (by simpa only [mid_zero] using hα)

/-- The positive sets of two projection-compatible total orders differ only on the fiber
$\pi^{-1}(0)$ (symmetric difference remark, L1508-1522). -/
theorem symmDiff_positiveSet_of_isProjectionCompatible
    {r₁ r₂ : TriangularFuzzy → TriangularFuzzy → Prop}
    (hproj₁ : IsProjectionCompatible r₁) (hproj₂ : IsProjectionCompatible r₂) :
    symmDiff (positiveSet r₁) (positiveSet r₂) =
      symmDiff {α : TriangularFuzzy | α.mid = 0 ∧ StrictPart r₁ 0 α}
        {α : TriangularFuzzy | α.mid = 0 ∧ StrictPart r₂ 0 α} := by
  ext α
  simp only [Set.mem_symmDiff, mem_positiveSet_iff, Set.mem_ofPred_eq]
  rcases lt_trichotomy α.mid 0 with hlt | hzero | hgt
  · have hn1 : ¬ StrictPart r₁ 0 α := Order.strictPart_asymm
      ((isProjectionCompatible_iff.mp hproj₁) α 0 (by simpa only [mid_zero] using hlt))
    have hn2 : ¬ StrictPart r₂ 0 α := Order.strictPart_asymm
      ((isProjectionCompatible_iff.mp hproj₂) α 0 (by simpa only [mid_zero] using hlt))
    have hne : α.mid ≠ 0 := hlt.ne
    exact ⟨fun h ↦ by
        rcases h with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact absurd h1 hn1; exact absurd h2 hn2],
      fun h ↦ by rcases h with ⟨⟨hm, _⟩, _⟩ | ⟨⟨hm, _⟩, _⟩ <;> exact absurd hm hne⟩
  · simp [hzero]
  · have hp1 : StrictPart r₁ 0 α := mem_positiveSet_iff.mp (posMid_subset_positiveSet hproj₁ hgt)
    have hp2 : StrictPart r₂ 0 α := mem_positiveSet_iff.mp (posMid_subset_positiveSet hproj₂ hgt)
    have hne : α.mid ≠ 0 := hgt.ne'
    exact ⟨fun h ↦ by
        rcases h with ⟨_, h2⟩ | ⟨_, h1⟩ <;> [exact absurd hp2 h2; exact absurd hp1 h1],
      fun h ↦ by rcases h with ⟨⟨hm, _⟩, _⟩ | ⟨⟨hm, _⟩, _⟩ <;> exact absurd hm hne⟩

/-! ## Section 2: Positive Elements in Regular Projection-Compatible Orders -/

/-- The canonical positive set $\pi^{-1}((0, \infty)) \cup \{(x, 0, y) \in \pi^{-1}(0) \mid
-x \le y \text{ and } y > 0\}$ of a regular projection-compatible WLT order with $I_0 \subseteq P$
(`prop:PositivosNumaOrdemNormal`). -/
def normalWLTPositiveSet : Set TriangularFuzzy :=
  {α | 0 < α.mid} ∪ {α | α.mid = 0 ∧ 0 < α.hi ∧ -α.lo ≤ α.hi}

lemma normalWLTPositiveSet_def :
    normalWLTPositiveSet = {α | 0 < α.mid} ∪ {α | α.mid = 0 ∧ 0 < α.hi ∧ -α.lo ≤ α.hi} := by rfl

@[simp]
theorem mem_normalWLTPositiveSet_iff {α : TriangularFuzzy} :
    α ∈ normalWLTPositiveSet ↔ 0 < α.mid ∨ (α.mid = 0 ∧ 0 < α.hi ∧ -α.lo ≤ α.hi) :=
  Iff.rfl

/-- Lower inclusion in `prop:PositivosNumaOrdemNormal`: `normalWLTPositiveSet ⊆ positiveSet r`. -/
theorem normalWLTPositiveSet_subset_positiveSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hproj : IsProjectionCompatible r)
    (hpos : zeroSymmSet ⊆ positiveSet r) :
    normalWLTPositiveSet ⊆ positiveSet r := by
  intro α hα
  rw [mem_normalWLTPositiveSet_iff] at hα
  rcases hα with hmid | ⟨hmid, hhi, hsum⟩
  · exact posMid_subset_positiveSet hproj hmid
  · refine zeroFiber_nonnegSum_subset_positiveSet hreg.minmax_compat hpos ?_
    refine ⟨?_, by linarith, hhi⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff, naturalProj_apply]
    exact hmid

/-- Upper inclusion in `prop:PositivosNumaOrdemNormal`: `positiveSet r ⊆ positiveSet le231`. -/
theorem positiveSet_subset_le231
    {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (hreg : IsRegularOrder r) (hproj : IsProjectionCompatible r) :
    positiveSet r ⊆ positiveSet le231 := by
  intro α hα
  rw [mem_positiveSet_iff] at hα ⊢
  rw [strictPart_le231_iff]
  simp only [lo_zero, mid_zero, hi_zero]
  rcases lt_trichotomy α.mid 0 with hlt | hzero | hgt
  · have hst := (isProjectionCompatible_iff.mp hproj) α 0 (by simpa only [mid_zero] using hlt)
    exact absurd hα (Order.strictPart_asymm hst)
  · refine Or.inr ⟨hzero.symm, Or.inl ?_⟩
    have hhi0 : 0 ≤ α.hi := hzero ▸ α.mid_le_hi
    rcases lt_or_eq_of_le hhi0 with hpos | hhi_eq
    · exact hpos
    · have hky : klirYuanRel α 0 :=
        ⟨by simp [hzero ▸ α.lo_le_mid], by simp [hzero], by simp [hhi_eq]⟩
      have hle : r α 0 := (isMinMaxCompatible_iff_klirYuanRel r).mp hreg.minmax_compat α 0 hky
      exact absurd hle ((Order.strictPart_iff).mp hα).2
  · exact Or.inl hgt

/-- Weak trichotomy characterization in `prop:PositivosNumaOrdemNormal`: for a regular
projection-compatible total order with $I_0 \subseteq P_\preceq$, WLT holds if and only if
$P_\preceq$ equals `normalWLTPositiveSet`. -/
theorem isWeakTrichotomy_iff_positiveSet_eq_normalWLTPositiveSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hproj : IsProjectionCompatible r)
    (hpos : zeroSymmSet ⊆ positiveSet r) :
    IsWeakTrichotomy r ↔ positiveSet r = normalWLTPositiveSet := by
  constructor
  · intro hwlt
    refine Set.Subset.antisymm (fun α hα ↦ ?_)
      (normalWLTPositiveSet_subset_positiveSet hreg hproj hpos)
    have h231 := positiveSet_subset_le231 hreg hproj hα
    rw [mem_positiveSet_iff, strictPart_le231_iff] at h231
    simp only [lo_zero, mid_zero, hi_zero] at h231
    rw [mem_normalWLTPositiveSet_iff]
    rcases h231 with hgt | ⟨hzero, hhi | ⟨hhi, hlo⟩⟩
    · exact Or.inl hgt
    · refine Or.inr ⟨hzero.symm, hhi, ?_⟩
      by_contra hnot
      have hlt_sum : -α.lo > α.hi := not_le.mp hnot
      have hnot_symm : α ∉ zeroSymmSet := by
        rw [mem_zeroSymmSet_coords_iff]
        intro ⟨heq, _, _⟩
        linarith
      have hneg_mem : -α ∈ normalWLTPositiveSet := by
        rw [mem_normalWLTPositiveSet_iff]
        refine Or.inr ⟨by simp [hzero.symm], by simp [lt_trans hhi hlt_sum], by simp [hlt_sum.le]⟩
      have hneg_pos : StrictPart r 0 (-α) :=
        mem_positiveSet_iff.mp (normalWLTPositiveSet_subset_positiveSet hreg hproj hpos hneg_mem)
      rw [isWeakTrichotomy_def] at hwlt
      rcases hwlt α hnot_symm with ⟨_, h0, _⟩ | ⟨_, _, hna⟩ | ⟨_, ha, _⟩
      · exact h0 (mem_positiveSet_iff.mp hα)
      · exact hna hneg_pos
      · exact ha (mem_positiveSet_iff.mp hα)
    · exfalso
      have hlo_le : α.lo ≤ 0 := hzero ▸ α.lo_le_mid
      linarith
  · intro heq
    rw [isWeakTrichotomy_def]
    intro α hnot
    rcases lt_trichotomy α.mid 0 with hlt | hzero | hgt
    · right; right
      have hne : α ≠ 0 := fun h ↦ by simp [h] at hlt
      have hneg_pos : StrictPart r 0 (-α) := by
        rw [← mem_positiveSet_iff, heq, mem_normalWLTPositiveSet_iff]
        exact Or.inl (by simp [hlt])
      have hnot_pos : ¬ StrictPart r 0 α := by
        rw [← mem_positiveSet_iff, heq, mem_normalWLTPositiveSet_iff]
        rintro (h | ⟨h, _⟩) <;> linarith
      exact ⟨hne, hnot_pos, hneg_pos⟩
    · rcases lt_trichotomy (α.lo + α.hi) 0 with hsum_lt | hsum_eq | hsum_gt
      · right; right
        have hne : α ≠ 0 := fun h ↦ by simp [h] at hsum_lt
        have hneg_hi : 0 < (-α).hi := by
          have : 0 ≤ α.hi := hzero ▸ α.mid_le_hi
          simp only [hi_neg]
          linarith
        have hneg_pos : StrictPart r 0 (-α) := by
          rw [← mem_positiveSet_iff, heq, mem_normalWLTPositiveSet_iff]
          exact Or.inr ⟨by simp [hzero], hneg_hi, by simp only [lo_neg, hi_neg]; linarith⟩
        have hnot_pos : ¬ StrictPart r 0 α := by
          rw [← mem_positiveSet_iff, heq, mem_normalWLTPositiveSet_iff]
          rintro (h | ⟨_, _, h⟩) <;> linarith
        exact ⟨hne, hnot_pos, hneg_pos⟩
      · left
        have hhi0 : α.hi = 0 := by
          by_contra hne_hi
          have hhi_pos : 0 < α.hi := lt_of_le_of_ne (hzero ▸ α.mid_le_hi) (Ne.symm hne_hi)
          exact hnot (mem_zeroSymmSet_coords_iff.mpr ⟨by linarith, hzero, hhi_pos⟩)
        have hα0 : α = 0 :=
          ext_coords (by rw [lo_zero]; linarith) (by simp [hzero]) (by simp [hhi0])
        subst hα0
        exact ⟨rfl, Order.strictPart_irrefl r 0, by
          rw [neg_zero_tfn]; exact Order.strictPart_irrefl r 0⟩
      · right; left
        have hne : α ≠ 0 := fun h ↦ by simp [h] at hsum_gt
        have hhi_pos : 0 < α.hi := by
          have : α.lo ≤ 0 := hzero ▸ α.lo_le_mid
          linarith
        have hpos_α : StrictPart r 0 α := by
          rw [← mem_positiveSet_iff, heq, mem_normalWLTPositiveSet_iff]
          exact Or.inr ⟨hzero, hhi_pos, by linarith⟩
        have hnot_neg : ¬ StrictPart r 0 (-α) := by
          rw [← mem_positiveSet_iff, heq, mem_normalWLTPositiveSet_iff]
          simp only [mid_neg, hi_neg, lo_neg]
          rintro (h | ⟨_, _, h⟩) <;> linarith
        exact ⟨hne, hpos_α, hnot_neg⟩
    · right; left
      have hne : α ≠ 0 := fun h ↦ by simp [h] at hgt
      have hpos_α : StrictPart r 0 α := by
        rw [← mem_positiveSet_iff, heq, mem_normalWLTPositiveSet_iff]
        exact Or.inl hgt
      have hnot_neg : ¬ StrictPart r 0 (-α) := by
        rw [← mem_positiveSet_iff, heq, mem_normalWLTPositiveSet_iff]
        simp only [mid_neg]
        rintro (h | ⟨h, _⟩) <;> linarith
      exact ⟨hne, hpos_α, hnot_neg⟩

/-- Combined statement of `prop:PositivosNumaOrdemNormal` (L1524-1535). -/
theorem prop_PositivosNumaOrdemNormal
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hproj : IsProjectionCompatible r)
    (hpos : zeroSymmSet ⊆ positiveSet r) :
    (normalWLTPositiveSet ⊆ positiveSet r ∧ positiveSet r ⊆ positiveSet le231) ∧
    (IsWeakTrichotomy r ↔ positiveSet r = normalWLTPositiveSet) :=
  ⟨⟨normalWLTPositiveSet_subset_positiveSet hreg hproj hpos,
    positiveSet_subset_le231 hreg hproj⟩,
   isWeakTrichotomy_iff_positiveSet_eq_normalWLTPositiveSet hreg hproj hpos⟩

/-- The positive set of the upper-sum order $\le^+$ equals `normalWLTPositiveSet`. -/
theorem positiveSet_upperSumOrder_eq : positiveSet upperSumOrder = normalWLTPositiveSet := by
  have := upperSumOrder_isLinearOrder
  exact (isWeakTrichotomy_iff_positiveSet_eq_normalWLTPositiveSet
    upperSumOrder_isRegular upperSumOrder_isProjectionCompatible
    zeroSymmSet_subset_positiveSet_upperSumOrder).mp isWeakTrichotomy_upperSumOrder

/-! ## Section 3: Lower-Sum Positive Set, Repaired Inclusion, and Erratum Witness -/

/-- Explicit characterization of the positive set of `lowerSumOrder`. -/
theorem mem_positiveSet_lowerSumOrder_iff {α : TriangularFuzzy} :
    α ∈ positiveSet lowerSumOrder ↔ 0 < α.mid ∨ (α.mid = 0 ∧ 0 < α.lo + α.hi) := by
  rw [mem_positiveSet_iff, strictPart_lowerSumOrder_iff]
  simp only [lo_zero, mid_zero, hi_zero, add_zero]
  constructor
  · rintro (h | ⟨hmid, hsum | ⟨_, hlo⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hmid.symm, hsum⟩
    · exfalso
      have : α.lo ≤ 0 := hmid ▸ α.lo_le_mid
      linarith
  · rintro (h | ⟨hmid, hsum⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hmid.symm, Or.inl hsum⟩

/-- The lower-sum order $\le_+$ does not induce a fuzzy absolute value (L1585-1586). -/
theorem not_inducesFuzzyAbs_lowerSumOrder : ¬ InducesFuzzyAbs lowerSumOrder := by
  intro hind
  let δ := triangular (-1) 0 1 (by norm_num) (by norm_num)
  have hneg_δ : -δ = δ := ext_coords (by simp [δ]) (by simp [δ]) (by simp [δ])
  have hst : StrictPart lowerSumOrder δ 0 := by
    rw [strictPart_lowerSumOrder_iff]
    exact Or.inr ⟨by simp [δ], Or.inr ⟨by simp [δ], by simp [δ]⟩⟩
  have hnonneg : lowerSumOrder 0 (fuzzyAbs lowerSumOrder δ) := hind.nonneg δ
  have habs : fuzzyAbs lowerSumOrder δ = δ := by
    have := lowerSumOrder_isLinearOrder
    exact (fuzzyAbs_eq_self_iff).mpr (by rw [hneg_δ]; exact refl_of lowerSumOrder δ)
  rw [habs] at hnonneg
  exact ((Order.strictPart_iff).mp hst).2 hnonneg

/-- Repaired inclusion for L1587-1588: when a regular $\pi$-compatible total order `r`
satisfies the weak law of trichotomy, `positiveSet lowerSumOrder ⊆ positiveSet r`. -/
theorem positiveSet_lowerSumOrder_subset_of_isWeakTrichotomy
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hproj : IsProjectionCompatible r) (hwlt : IsWeakTrichotomy r) :
    positiveSet lowerSumOrder ⊆ positiveSet r := by
  intro α hα
  rw [mem_positiveSet_lowerSumOrder_iff] at hα
  rcases hα with hgt | ⟨hmid, hsum⟩
  · exact posMid_subset_positiveSet hproj hgt
  · rcases (prop_CompatibilidadeComPositivos hreg.arith_compat).1 with hpos | hdisj
    · refine normalWLTPositiveSet_subset_positiveSet hreg hproj hpos ?_
      rw [mem_normalWLTPositiveSet_iff]
      have hlo_le : α.lo ≤ 0 := hmid ▸ α.lo_le_mid
      exact Or.inr ⟨hmid, by linarith, by linarith⟩
    · rw [mem_positiveSet_iff]
      have hle : r 0 α := ((regular_wlt_rel_iff_of_mid_eq hreg hwlt (by simp [hmid])).2 hdisj).mpr
        (Or.inl (by simp [hsum]))
      refine (Order.strictPart_iff).mpr ⟨hle, fun hα0 ↦ ?_⟩
      have heq : α = 0 := antisymm_of r hα0 hle
      simp [heq] at hsum

/-- `le213` is compatible with `MIN-MAX` operators. -/
theorem le213_isMinMaxCompatible : IsMinMaxCompatible le213 := by
  rw [isMinMaxCompatible_iff_klirYuanRel]
  intro α β hky
  rw [klirYuanRel_iff] at hky
  rw [le213_iff]
  rcases lt_or_eq_of_le hky.2.1 with hmid | hmid
  · exact Or.inl hmid
  · rcases lt_or_eq_of_le hky.1 with hlo | hlo
    · exact Or.inr ⟨hmid, Or.inl hlo⟩
    · exact Or.inr ⟨hmid, Or.inr ⟨hlo, hky.2.2⟩⟩

/-- `le213` is a regular total order. -/
theorem le213_isRegular : IsRegularOrder le213 :=
  ⟨le213_isArithmeticCompatible, le213_isMinMaxCompatible⟩

/-- `le213` is compatible with the natural projection. -/
theorem le213_isProjectionCompatible : IsProjectionCompatible le213 := by
  rw [isProjectionCompatible_iff]
  intro α β h
  exact strictPart_le213_iff.mpr (Or.inl h)

/-- Source erratum witness for L1587-1588: `le213` is a regular total order compatible with the
natural projection, yet `positiveSet lowerSumOrder` is not contained in `positiveSet le213`
(witnessed by $\alpha = (-1, 0, 2)$). -/
theorem lowerSumOrder_posSet_not_subset_every_regular_projCompat :
    IsLinearOrder TriangularFuzzy le213 ∧ IsRegularOrder le213 ∧
      IsProjectionCompatible le213 ∧ ¬ (positiveSet lowerSumOrder ⊆ positiveSet le213) := by
  refine ⟨le213_isLinearOrder, le213_isRegular, le213_isProjectionCompatible, fun hsub ↦ ?_⟩
  let α := triangular (-1) 0 2 (by norm_num) (by norm_num)
  have hmem : α ∈ positiveSet lowerSumOrder := by
    rw [mem_positiveSet_lowerSumOrder_iff]
    exact Or.inr ⟨by simp [α], by simp [α]⟩
  have h213 := hsub hmem
  rw [mem_positiveSet_iff, strictPart_le213_iff] at h213
  simp only [lo_zero, mid_zero, hi_zero, α, mid_triangular, lo_triangular, hi_triangular] at h213
  rcases h213 with h | ⟨_, h | ⟨h, _⟩⟩ <;> linarith

/-! ## Section 4: Uniqueness of Regular Projection-Compatible WLT Orders -/

/-- Uniqueness theorem (`thm:UnicidadeOrdemNormalLFT`): the upper-sum order $\le^+$ and the
lower-sum order $\le_+$ are the only regular total orders on $\mathbb{T}$ compatible with the
natural projection and satisfying the weak law of trichotomy. -/
theorem thm_UnicidadeOrdemNormalLFT
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hproj : IsProjectionCompatible r) (hwlt : IsWeakTrichotomy r) :
    r = upperSumOrder ∨ r = lowerSumOrder := by
  rcases (prop_CompatibilidadeComPositivos hreg.arith_compat).1 with hpos | hdisj
  · left
    funext α β
    apply propext
    rcases lt_trichotomy α.mid β.mid with hlt | hmid | hgt
    · have hr : r α β :=
        ((Order.strictPart_iff).mp ((isProjectionCompatible_iff.mp hproj) α β hlt)).1
      exact ⟨fun _ ↦ upperSumOrder_iff.mpr (Or.inl hlt), fun _ ↦ hr⟩
    · rw [upperSumOrder_iff, ((regular_wlt_rel_iff_of_mid_eq hreg hwlt hmid).1 hpos)]
      constructor
      · intro h
        exact Or.inr ⟨hmid, h⟩
      · rintro (hlt | ⟨_, h⟩)
        · linarith
        · exact h
    · have hst := (isProjectionCompatible_iff.mp hproj) β α hgt
      have hnr : ¬ r α β := ((Order.strictPart_iff).mp hst).2
      have hnu : ¬ upperSumOrder α β := by
        rw [upperSumOrder_iff]
        rintro (hlt | ⟨heq, _⟩) <;> linarith
      exact ⟨fun h ↦ absurd h hnr, fun h ↦ absurd h hnu⟩
  · right
    funext α β
    apply propext
    rcases lt_trichotomy α.mid β.mid with hlt | hmid | hgt
    · have hr : r α β :=
        ((Order.strictPart_iff).mp ((isProjectionCompatible_iff.mp hproj) α β hlt)).1
      exact ⟨fun _ ↦ lowerSumOrder_iff.mpr (Or.inl hlt), fun _ ↦ hr⟩
    · rw [lowerSumOrder_iff, ((regular_wlt_rel_iff_of_mid_eq hreg hwlt hmid).2 hdisj)]
      constructor
      · intro h
        exact Or.inr ⟨hmid, h⟩
      · rintro (hlt | ⟨_, h⟩)
        · linarith
        · exact h
    · have hst := (isProjectionCompatible_iff.mp hproj) β α hgt
      have hnr : ¬ r α β := ((Order.strictPart_iff).mp hst).2
      have hnl : ¬ lowerSumOrder α β := by
        rw [lowerSumOrder_iff]
        rintro (hlt | ⟨heq, _⟩) <;> linarith
      exact ⟨fun h ↦ absurd h hnr, fun h ↦ absurd h hnl⟩

/-! ## Section 5: Extensions of Molinari's Total Preorder (`exa:OrdemMolinari`) -/

private lemma fuzzyAbs_upperSumOrder_eq_self_of_mid_pos {α : TriangularFuzzy} (h : 0 < α.mid) :
    fuzzyAbs upperSumOrder α = α := by
  have := upperSumOrder_isLinearOrder
  exact (fuzzyAbs_eq_self_iff).mpr (upperSumOrder_iff.mpr (Or.inl (by simp [h])))

private lemma fuzzyAbs_upperSumOrder_eq_neg_of_mid_neg {α : TriangularFuzzy} (h : α.mid < 0) :
    fuzzyAbs upperSumOrder α = -α := by
  have := upperSumOrder_isLinearOrder
  exact (fuzzyAbs_eq_neg_iff).mpr (upperSumOrder_iff.mpr (Or.inl (by simp [h])))

private lemma fuzzyAbs_upperSumOrder_eq_self_of_mid_zero_nonneg {α : TriangularFuzzy}
    (hmid : α.mid = 0) (hsum : 0 ≤ α.lo + α.hi) :
    fuzzyAbs upperSumOrder α = α := by
  have := upperSumOrder_isLinearOrder
  refine (fuzzyAbs_eq_self_iff).mpr (upperSumOrder_iff.mpr (Or.inr ⟨by simp [hmid], ?_⟩))
  simp only [lo_neg, hi_neg]
  rcases lt_or_eq_of_le (by linarith : -α.hi + -α.lo ≤ α.lo + α.hi) with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, by linarith⟩

private lemma fuzzyAbs_upperSumOrder_eq_neg_of_mid_zero_neg {α : TriangularFuzzy}
    (hmid : α.mid = 0) (hsum : α.lo + α.hi < 0) :
    fuzzyAbs upperSumOrder α = -α := by
  have := upperSumOrder_isLinearOrder
  refine (fuzzyAbs_eq_neg_iff).mpr (upperSumOrder_iff.mpr (Or.inr ⟨by simp [hmid], Or.inl ?_⟩))
  simp only [lo_neg, hi_neg]
  linarith

private lemma mid_fuzzyAbs_upperSumOrder (α : TriangularFuzzy) :
    (fuzzyAbs upperSumOrder α).mid = |α.mid| := by
  rcases lt_trichotomy α.mid 0 with hlt | hzero | hgt
  · rw [fuzzyAbs_upperSumOrder_eq_neg_of_mid_neg hlt, mid_neg, abs_of_neg hlt]
  · rw [hzero, abs_zero]
    rcases le_or_gt 0 (α.lo + α.hi) with hsum | hsum
    · rw [fuzzyAbs_upperSumOrder_eq_self_of_mid_zero_nonneg hzero hsum, hzero]
    · rw [fuzzyAbs_upperSumOrder_eq_neg_of_mid_zero_neg hzero hsum, mid_neg, hzero, neg_zero]
  · rw [fuzzyAbs_upperSumOrder_eq_self_of_mid_pos hgt, abs_of_pos hgt]

private lemma nonneg_mid_fuzzyAbs_upperSumOrder (α : TriangularFuzzy) :
    0 ≤ (fuzzyAbs upperSumOrder α).mid := by
  rw [mid_fuzzyAbs_upperSumOrder]
  exact abs_nonneg α.mid

private lemma lo_add_hi_fuzzyAbs_upperSumOrder_of_mid_zero
    {α : TriangularFuzzy} (hmid : α.mid = 0) :
    (fuzzyAbs upperSumOrder α).lo + (fuzzyAbs upperSumOrder α).hi = |α.lo + α.hi| := by
  rcases le_or_gt 0 (α.lo + α.hi) with hsum | hsum
  · rw [fuzzyAbs_upperSumOrder_eq_self_of_mid_zero_nonneg hmid hsum, abs_of_nonneg hsum]
  · rw [fuzzyAbs_upperSumOrder_eq_neg_of_mid_zero_neg hmid hsum, lo_neg, hi_neg, abs_of_neg hsum]
    ring

private lemma hi_fuzzyAbs_upperSumOrder_of_mid_zero {α : TriangularFuzzy} (hmid : α.mid = 0) :
    (fuzzyAbs upperSumOrder α).hi = max α.hi (-α.lo) := by
  rcases le_or_gt 0 (α.lo + α.hi) with hsum | hsum
  · rw [fuzzyAbs_upperSumOrder_eq_self_of_mid_zero_nonneg hmid hsum,
      max_eq_left (by linarith : -α.lo ≤ α.hi)]
  · rw [fuzzyAbs_upperSumOrder_eq_neg_of_mid_zero_neg hmid hsum, hi_neg,
      max_eq_right (by linarith : α.hi ≤ -α.lo)]

private lemma fuzzyAbs_upperSumOrder_smul_of_pos {t : ℝ} (ht : 0 < t) (α : TriangularFuzzy) :
    fuzzyAbs upperSumOrder (t • α) = t • fuzzyAbs upperSumOrder α := by
  have hneg : -(t • α) = t • (-α) := ext_coords
    (by simp only [lo_neg, lo_smul_of_nonneg ht.le, hi_smul_of_nonneg ht.le]; ring)
    (by simp only [mid_neg, mid_smul]; ring)
    (by simp only [hi_neg, hi_smul_of_nonneg ht.le, lo_smul_of_nonneg ht.le]; ring)
  rcases lt_trichotomy α.mid 0 with hlt | hzero | hgt
  · have hlt' : (t • α).mid < 0 := by rw [mid_smul]; exact mul_neg_of_pos_of_neg ht hlt
    rw [fuzzyAbs_upperSumOrder_eq_neg_of_mid_neg hlt', fuzzyAbs_upperSumOrder_eq_neg_of_mid_neg hlt,
      hneg]
  · have hzero' : (t • α).mid = 0 := by rw [mid_smul, hzero, mul_zero]
    have hsum_eq : (t • α).lo + (t • α).hi = t * (α.lo + α.hi) := by
      rw [lo_smul_of_nonneg ht.le, hi_smul_of_nonneg ht.le]; ring
    rcases le_or_gt 0 (α.lo + α.hi) with hsum | hsum
    · rw [fuzzyAbs_upperSumOrder_eq_self_of_mid_zero_nonneg hzero'
            (by rw [hsum_eq]; exact mul_nonneg ht.le hsum),
          fuzzyAbs_upperSumOrder_eq_self_of_mid_zero_nonneg hzero hsum]
    · rw [fuzzyAbs_upperSumOrder_eq_neg_of_mid_zero_neg hzero'
            (by rw [hsum_eq]; exact mul_neg_of_pos_of_neg ht hsum),
          fuzzyAbs_upperSumOrder_eq_neg_of_mid_zero_neg hzero hsum, hneg]
  · have hgt' : 0 < (t • α).mid := by rw [mid_smul]; exact mul_pos ht hgt
    rw [fuzzyAbs_upperSumOrder_eq_self_of_mid_pos hgt',
      fuzzyAbs_upperSumOrder_eq_self_of_mid_pos hgt]

private lemma fuzzyAbs_upperSumOrder_add_le_of_nonneg_mid {α β : TriangularFuzzy}
    (hα : 0 ≤ α.mid) (hβ : 0 ≤ β.mid) :
    upperSumOrder (fuzzyAbs upperSumOrder (α + β))
      (fuzzyAbs upperSumOrder α + fuzzyAbs upperSumOrder β) := by
  have := upperSumOrder_isLinearOrder
  rcases eq_or_lt_of_le hα with hα0 | hα_pos
  · rcases eq_or_lt_of_le hβ with hβ0 | hβ_pos
    · have hab0 : (α + β).mid = 0 := by rw [mid_add, ← hα0, ← hβ0, add_zero]
      rw [upperSumOrder_iff]
      refine Or.inr ⟨?_, ?_⟩
      · rw [mid_add, mid_fuzzyAbs_upperSumOrder, mid_fuzzyAbs_upperSumOrder,
          mid_fuzzyAbs_upperSumOrder, ← hα0, ← hβ0, hab0, abs_zero, add_zero]
      · have hsum_le : (fuzzyAbs upperSumOrder (α + β)).lo + (fuzzyAbs upperSumOrder (α + β)).hi ≤
            (fuzzyAbs upperSumOrder α + fuzzyAbs upperSumOrder β).lo +
              (fuzzyAbs upperSumOrder α + fuzzyAbs upperSumOrder β).hi := by
          rw [lo_add, hi_add, lo_add_hi_fuzzyAbs_upperSumOrder_of_mid_zero hab0]
          have hA := lo_add_hi_fuzzyAbs_upperSumOrder_of_mid_zero (α := α) hα0.symm
          have hB := lo_add_hi_fuzzyAbs_upperSumOrder_of_mid_zero (α := β) hβ0.symm
          have hsum_abs : |(α + β).lo + (α + β).hi| ≤ |α.lo + α.hi| + |β.lo + β.hi| := by
            rw [lo_add, hi_add]
            have heq : (α.lo + β.lo) + (α.hi + β.hi) = (α.lo + α.hi) + (β.lo + β.hi) := by ring
            rw [heq]
            exact abs_add_le (α.lo + α.hi) (β.lo + β.hi)
          linarith
        rcases lt_or_eq_of_le hsum_le with hlt | heq
        · exact Or.inl hlt
        · refine Or.inr ⟨heq, ?_⟩
          rw [hi_add, hi_fuzzyAbs_upperSumOrder_of_mid_zero hab0,
            hi_fuzzyAbs_upperSumOrder_of_mid_zero hα0.symm,
            hi_fuzzyAbs_upperSumOrder_of_mid_zero hβ0.symm, hi_add, lo_add]
          exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
            (by linarith [le_max_right α.hi (-α.lo), le_max_right β.hi (-β.lo)])
    · have hab_pos : 0 < (α + β).mid := by rw [mid_add]; linarith
      rw [fuzzyAbs_upperSumOrder_eq_self_of_mid_pos hab_pos,
        fuzzyAbs_upperSumOrder_eq_self_of_mid_pos hβ_pos]
      simpa only [add_comm α (fuzzyAbs upperSumOrder α), add_comm β] using
        upperSumOrder_isRegular.arith_compat.add_compat β (le_fuzzyAbs (r := upperSumOrder) α)
  · rcases eq_or_lt_of_le hβ with hβ0 | hβ_pos
    · have hab_pos : 0 < (α + β).mid := by rw [mid_add]; linarith
      rw [fuzzyAbs_upperSumOrder_eq_self_of_mid_pos hab_pos,
        fuzzyAbs_upperSumOrder_eq_self_of_mid_pos hα_pos]
      simpa only [add_comm β (fuzzyAbs upperSumOrder β), add_comm α] using
        upperSumOrder_isRegular.arith_compat.add_compat α (le_fuzzyAbs (r := upperSumOrder) β)
    · have hab_pos : 0 < (α + β).mid := by rw [mid_add]; linarith
      rw [fuzzyAbs_upperSumOrder_eq_self_of_mid_pos hab_pos,
        fuzzyAbs_upperSumOrder_eq_self_of_mid_pos hα_pos,
        fuzzyAbs_upperSumOrder_eq_self_of_mid_pos hβ_pos]
      exact refl_of upperSumOrder (α + β)

private lemma fuzzyAbs_upperSumOrder_le_of_nullifying_shrink {z w : TriangularFuzzy}
    (hmid : z.mid = w.mid) (hsum : z.lo + z.hi = w.lo + w.hi) (hhi : z.hi ≤ w.hi) :
    upperSumOrder (fuzzyAbs upperSumOrder z) (fuzzyAbs upperSumOrder w) := by
  have hlo : w.lo ≤ z.lo := by linarith
  rcases lt_trichotomy z.mid 0 with hlt | hzero | hgt
  · have hw : w.mid < 0 := hmid ▸ hlt
    rw [fuzzyAbs_upperSumOrder_eq_neg_of_mid_neg hlt, fuzzyAbs_upperSumOrder_eq_neg_of_mid_neg hw,
      upperSumOrder_iff]
    exact Or.inr ⟨by simp [hmid], Or.inr ⟨by simp only [lo_neg, hi_neg]; linarith,
      by simp only [hi_neg]; linarith⟩⟩
  · have hw : w.mid = 0 := hmid ▸ hzero
    rcases le_or_gt 0 (z.lo + z.hi) with hpos | hneg
    · have hw_pos : 0 ≤ w.lo + w.hi := hsum ▸ hpos
      rw [fuzzyAbs_upperSumOrder_eq_self_of_mid_zero_nonneg hzero hpos,
        fuzzyAbs_upperSumOrder_eq_self_of_mid_zero_nonneg hw hw_pos, upperSumOrder_iff]
      exact Or.inr ⟨hmid, Or.inr ⟨hsum, hhi⟩⟩
    · have hw_neg : w.lo + w.hi < 0 := hsum ▸ hneg
      rw [fuzzyAbs_upperSumOrder_eq_neg_of_mid_zero_neg hzero hneg,
        fuzzyAbs_upperSumOrder_eq_neg_of_mid_zero_neg hw hw_neg, upperSumOrder_iff]
      exact Or.inr ⟨by simp [hmid], Or.inr ⟨by simp only [lo_neg, hi_neg]; linarith,
        by simp only [hi_neg]; linarith⟩⟩
  · have hw : 0 < w.mid := hmid ▸ hgt
    rw [fuzzyAbs_upperSumOrder_eq_self_of_mid_pos hgt, fuzzyAbs_upperSumOrder_eq_self_of_mid_pos hw,
      upperSumOrder_iff]
    exact Or.inr ⟨hmid, Or.inr ⟨hsum, hhi⟩⟩

private lemma fuzzyAbs_upperSumOrder_add_le (α β : TriangularFuzzy) :
    upperSumOrder (fuzzyAbs upperSumOrder (α + β))
      (fuzzyAbs upperSumOrder α + fuzzyAbs upperSumOrder β) := by
  have := upperSumOrder_isLinearOrder
  rcases lt_trichotomy α.mid 0 with hα_neg | hα_zero | hα_pos
  · rcases lt_trichotomy β.mid 0 with hβ_neg | hβ_zero | hβ_pos
    · have h := fuzzyAbs_upperSumOrder_add_le_of_nonneg_mid
        (α := -α) (β := -β) (by simp [hα_neg.le]) (by simp [hβ_neg.le])
      have hneg_add : -α + -β = -(α + β) := (neg_add_tfn α β).symm
      rwa [hneg_add, fuzzyAbs_neg, fuzzyAbs_neg, fuzzyAbs_neg] at h
    · have h := fuzzyAbs_upperSumOrder_add_le_of_nonneg_mid
        (α := -α) (β := -β) (by simp [hα_neg.le]) (by simp [hβ_zero])
      have hneg_add : -α + -β = -(α + β) := (neg_add_tfn α β).symm
      rwa [hneg_add, fuzzyAbs_neg, fuzzyAbs_neg, fuzzyAbs_neg] at h
    · rw [upperSumOrder_iff]
      refine Or.inl ?_
      rw [mid_add, mid_fuzzyAbs_upperSumOrder, mid_fuzzyAbs_upperSumOrder,
        mid_fuzzyAbs_upperSumOrder, mid_add, abs_of_neg hα_neg, abs_of_pos hβ_pos]
      rcases le_total 0 (α.mid + β.mid) with hsum | hsum
      · rw [abs_of_nonneg hsum]; linarith
      · rw [abs_of_nonpos hsum]; linarith
  · rcases le_total 0 β.mid with hβ_nonneg | hβ_neg
    · exact fuzzyAbs_upperSumOrder_add_le_of_nonneg_mid (by simp [hα_zero]) hβ_nonneg
    · have h := fuzzyAbs_upperSumOrder_add_le_of_nonneg_mid
        (α := -α) (β := -β) (by simp [hα_zero]) (by simp [hβ_neg])
      have hneg_add : -α + -β = -(α + β) := (neg_add_tfn α β).symm
      rwa [hneg_add, fuzzyAbs_neg, fuzzyAbs_neg, fuzzyAbs_neg] at h
  · rcases lt_trichotomy β.mid 0 with hβ_neg | hβ_zero | hβ_pos
    · rw [upperSumOrder_iff]
      refine Or.inl ?_
      rw [mid_add, mid_fuzzyAbs_upperSumOrder, mid_fuzzyAbs_upperSumOrder,
        mid_fuzzyAbs_upperSumOrder, mid_add, abs_of_pos hα_pos, abs_of_neg hβ_neg]
      rcases le_total 0 (α.mid + β.mid) with hsum | hsum
      · rw [abs_of_nonneg hsum]; linarith
      · rw [abs_of_nonpos hsum]; linarith
    · exact fuzzyAbs_upperSumOrder_add_le_of_nonneg_mid hα_pos.le (by simp [hβ_zero])
    · exact fuzzyAbs_upperSumOrder_add_le_of_nonneg_mid hα_pos.le hβ_pos.le

/-- The upper-sum order $\le^+$ induces a fuzzy absolute value (`InducesFuzzyAbs upperSumOrder`). -/
theorem upperSumOrder_inducesFuzzyAbs : InducesFuzzyAbs upperSumOrder where
  nonneg α := by
    rcases lt_trichotomy α.mid 0 with hlt | hzero | hgt
    · rw [fuzzyAbs_upperSumOrder_eq_neg_of_mid_neg hlt, upperSumOrder_iff]
      exact Or.inl (by simp [hlt])
    · rcases le_or_gt 0 (α.lo + α.hi) with hsum | hsum
      · rw [fuzzyAbs_upperSumOrder_eq_self_of_mid_zero_nonneg hzero hsum, upperSumOrder_iff]
        refine Or.inr ⟨by simp [hzero], ?_⟩
        simp only [lo_zero, hi_zero, add_zero]
        rcases lt_or_eq_of_le hsum with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, by linarith [hzero ▸ α.mid_le_hi]⟩
      · rw [fuzzyAbs_upperSumOrder_eq_neg_of_mid_zero_neg hzero hsum, upperSumOrder_iff]
        refine Or.inr ⟨by simp [hzero], Or.inl ?_⟩
        simp only [lo_zero, hi_zero, add_zero, lo_neg, hi_neg]
        linarith
    · rw [fuzzyAbs_upperSumOrder_eq_self_of_mid_pos hgt, upperSumOrder_iff]
      exact Or.inl (by simp [hgt])
  smul_hom t α := by
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hpos : 0 < -t := neg_pos.mpr hlt
      have hneg_smul : t • α = (-t) • (-α) := ext_coords
        (by rw [lo_smul_of_nonpos hlt.le, lo_smul_of_nonneg hpos.le, lo_neg]; ring)
        (by rw [mid_smul, mid_smul, mid_neg]; ring)
        (by rw [hi_smul_of_nonpos hlt.le, hi_smul_of_nonneg hpos.le, hi_neg]; ring)
      have := upperSumOrder_isLinearOrder
      rw [abs_of_neg hlt, hneg_smul, fuzzyAbs_upperSumOrder_smul_of_pos hpos (-α), fuzzyAbs_neg]
    · simp only [abs_zero]
      have h0 : (0 : ℝ) • α = 0 := ext_coords
        (by rw [lo_smul_of_nonneg le_rfl, zero_mul, lo_zero])
        (by rw [mid_smul, zero_mul, mid_zero])
        (by rw [hi_smul_of_nonneg le_rfl, zero_mul, hi_zero])
      have habs0 : (0 : ℝ) • fuzzyAbs upperSumOrder α = 0 := ext_coords
        (by rw [lo_smul_of_nonneg le_rfl, zero_mul, lo_zero])
        (by rw [mid_smul, zero_mul, mid_zero])
        (by rw [hi_smul_of_nonneg le_rfl, zero_mul, hi_zero])
      rw [h0, habs0, fuzzyAbs_upperSumOrder_eq_self_of_mid_zero_nonneg (by simp) (by simp)]
    · rw [abs_of_pos hgt, fuzzyAbs_upperSumOrder_smul_of_pos hgt α]
  add_le α β := fuzzyAbs_upperSumOrder_add_le α β
  triangle α β γ := by
    have := upperSumOrder_isLinearOrder
    have hstep := fuzzyAbs_upperSumOrder_le_of_nullifying_shrink
      (z := α - γ) (w := (α - β) + (β - γ))
      (by simp only [mid_sub, mid_add]; ring)
      (by simp only [lo_sub, hi_sub, lo_add, hi_add]; ring)
      (by simp only [hi_sub, hi_add]; linarith [β.lo_le_hi])
    exact trans_of upperSumOrder hstep (fuzzyAbs_upperSumOrder_add_le (α - β) (β - γ))

/-- Arithmetic-compatible total-order extensions of Molinari's total preorder $\preceq^W$
(`exa:OrdemMolinari`, L1634-1638): under arithmetic compatibility, the only such extensions are
$\le^+$ and $\le_+$. -/
theorem molinari_arithCompat_extensions
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r)
    (hext : ∀ α β : TriangularFuzzy, StrictPart molinariTotalPreorder α β → StrictPart r α β) :
    r = upperSumOrder ∨ r = lowerSumOrder := by
  rcases (prop_CompatibilidadeComPositivos hr).1 with hpos | hdisj
  · left
    funext α β
    apply propext
    rcases lt_trichotomy α.mid β.mid with hmid_lt | hmid_eq | hmid_gt
    · have hst := hext α β (strictPart_molinariTotalPreorder_iff.mpr (Or.inl hmid_lt))
      exact ⟨fun _ ↦ upperSumOrder_iff.mpr (Or.inl hmid_lt),
        fun _ ↦ ((Order.strictPart_iff).mp hst).1⟩
    · rcases lt_trichotomy (α.lo + α.hi) (β.lo + β.hi) with hsum_lt | hsum_eq | hsum_gt
      · have hst := hext α β
          (strictPart_molinariTotalPreorder_iff.mpr (Or.inr ⟨hmid_eq, hsum_lt⟩))
        exact ⟨fun _ ↦ upperSumOrder_iff.mpr (Or.inr ⟨hmid_eq, Or.inl hsum_lt⟩),
          fun _ ↦ ((Order.strictPart_iff).mp hst).1⟩
      · have hβ : β ∈ nullifyingSet α := mem_nullifyingSet_iff.mpr ⟨hmid_eq.symm, hsum_eq.symm⟩
        have hord := ((th_OrdemNosAnuladores hr (self_mem_nullifyingSet α) hβ).1 hpos)
        rw [hord, upperSumOrder_iff]
        exact ⟨fun h ↦ Or.inr ⟨hmid_eq, Or.inr ⟨hsum_eq, h⟩⟩,
          fun h ↦ by rcases h with h | ⟨_, h | ⟨_, h⟩⟩ <;> linarith⟩
      · have hst := hext β α
          (strictPart_molinariTotalPreorder_iff.mpr (Or.inr ⟨hmid_eq.symm, hsum_gt⟩))
        have hnr : ¬ r α β := ((Order.strictPart_iff).mp hst).2
        have hnu : ¬ upperSumOrder α β := by
          rw [upperSumOrder_iff]
          rintro (h | ⟨_, h | ⟨h, _⟩⟩) <;> linarith
        exact ⟨fun h ↦ absurd h hnr, fun h ↦ absurd h hnu⟩
    · have hst := hext β α (strictPart_molinariTotalPreorder_iff.mpr (Or.inl hmid_gt))
      have hnr : ¬ r α β := ((Order.strictPart_iff).mp hst).2
      have hnu : ¬ upperSumOrder α β := by
        rw [upperSumOrder_iff]
        rintro (h | ⟨h, _⟩) <;> linarith
      exact ⟨fun h ↦ absurd h hnr, fun h ↦ absurd h hnu⟩
  · right
    funext α β
    apply propext
    rcases lt_trichotomy α.mid β.mid with hmid_lt | hmid_eq | hmid_gt
    · have hst := hext α β (strictPart_molinariTotalPreorder_iff.mpr (Or.inl hmid_lt))
      exact ⟨fun _ ↦ lowerSumOrder_iff.mpr (Or.inl hmid_lt),
        fun _ ↦ ((Order.strictPart_iff).mp hst).1⟩
    · rcases lt_trichotomy (α.lo + α.hi) (β.lo + β.hi) with hsum_lt | hsum_eq | hsum_gt
      · have hst := hext α β
          (strictPart_molinariTotalPreorder_iff.mpr (Or.inr ⟨hmid_eq, hsum_lt⟩))
        exact ⟨fun _ ↦ lowerSumOrder_iff.mpr (Or.inr ⟨hmid_eq, Or.inl hsum_lt⟩),
          fun _ ↦ ((Order.strictPart_iff).mp hst).1⟩
      · have hβ : β ∈ nullifyingSet α := mem_nullifyingSet_iff.mpr ⟨hmid_eq.symm, hsum_eq.symm⟩
        have hord := ((th_OrdemNosAnuladores hr (self_mem_nullifyingSet α) hβ).2 hdisj).2
        rw [hord, lowerSumOrder_iff]
        exact ⟨fun h ↦ Or.inr ⟨hmid_eq, Or.inr ⟨hsum_eq, h⟩⟩,
          fun h ↦ by rcases h with h | ⟨_, h | ⟨_, h⟩⟩ <;> linarith⟩
      · have hst := hext β α
          (strictPart_molinariTotalPreorder_iff.mpr (Or.inr ⟨hmid_eq.symm, hsum_gt⟩))
        have hnr : ¬ r α β := ((Order.strictPart_iff).mp hst).2
        have hnl : ¬ lowerSumOrder α β := by
          rw [lowerSumOrder_iff]
          rintro (h | ⟨_, h | ⟨h, _⟩⟩) <;> linarith
        exact ⟨fun h ↦ absurd h hnr, fun h ↦ absurd h hnl⟩
    · have hst := hext β α (strictPart_molinariTotalPreorder_iff.mpr (Or.inl hmid_gt))
      have hnr : ¬ r α β := ((Order.strictPart_iff).mp hst).2
      have hnl : ¬ lowerSumOrder α β := by
        rw [lowerSumOrder_iff]
        rintro (h | ⟨h, _⟩) <;> linarith
      exact ⟨fun h ↦ absurd h hnr, fun h ↦ absurd h hnl⟩

/-- Among arithmetic-compatible total orders extending Molinari's total preorder $\preceq^W$, the
upper-sum order $\le^+$ is the unique one inducing a fuzzy absolute value (`exa:OrdemMolinari`,
L1638-1640). -/
theorem molinari_unique_arithCompat_fuzzyAbs_extension
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r)
    (hext : ∀ α β : TriangularFuzzy, StrictPart molinariTotalPreorder α β → StrictPart r α β)
    (habs : InducesFuzzyAbs r) :
    r = upperSumOrder := by
  rcases molinari_arithCompat_extensions hr hext with rfl | rfl
  · rfl
  · exact absurd habs not_inducesFuzzyAbs_lowerSumOrder

/-- Split total order extending Molinari's total preorder $\preceq^W$: coincides with
`upperSumOrder` on fibers with `0 ≤ mid` and with `lowerSumOrder` on fibers with `mid < 0`. -/
def molinariSplitOrder (α β : TriangularFuzzy) : Prop :=
  α.mid < β.mid ∨
    (α.mid = β.mid ∧
      (α.lo + α.hi < β.lo + β.hi ∨
        (α.lo + α.hi = β.lo + β.hi ∧
          ((0 ≤ α.mid ∧ α.hi ≤ β.hi) ∨ (α.mid < 0 ∧ α.lo ≤ β.lo)))))

lemma molinariSplitOrder_def (α β : TriangularFuzzy) :
    molinariSplitOrder α β =
      (α.mid < β.mid ∨
        (α.mid = β.mid ∧
          (α.lo + α.hi < β.lo + β.hi ∨
            (α.lo + α.hi = β.lo + β.hi ∧
              ((0 ≤ α.mid ∧ α.hi ≤ β.hi) ∨ (α.mid < 0 ∧ α.lo ≤ β.lo)))))) := by rfl

@[simp]
theorem molinariSplitOrder_iff {α β : TriangularFuzzy} :
    molinariSplitOrder α β ↔
      α.mid < β.mid ∨
        (α.mid = β.mid ∧
          (α.lo + α.hi < β.lo + β.hi ∨
            (α.lo + α.hi = β.lo + β.hi ∧
              ((0 ≤ α.mid ∧ α.hi ≤ β.hi) ∨ (α.mid < 0 ∧ α.lo ≤ β.lo))))) := Iff.rfl

/-- On fibers with `0 ≤ α.mid`, `molinariSplitOrder` coincides with `upperSumOrder`. -/
theorem molinariSplitOrder_eq_upperSumOrder_of_nonneg {α : TriangularFuzzy} (hα : 0 ≤ α.mid)
    (β : TriangularFuzzy) :
    molinariSplitOrder α β ↔ upperSumOrder α β := by
  rw [molinariSplitOrder_iff, upperSumOrder_iff]
  refine or_congr_right (and_congr_right fun _ ↦ or_congr_right (and_congr_right fun _ ↦ ?_))
  constructor
  · rintro (⟨_, hhi⟩ | ⟨hlt, _⟩)
    · exact hhi
    · linarith
  · intro hhi
    exact Or.inl ⟨hα, hhi⟩

/-- On fibers with `α.mid < 0`, `molinariSplitOrder` coincides with `lowerSumOrder`. -/
theorem molinariSplitOrder_eq_lowerSumOrder_of_neg {α : TriangularFuzzy} (hα : α.mid < 0)
    (β : TriangularFuzzy) :
    molinariSplitOrder α β ↔ lowerSumOrder α β := by
  rw [molinariSplitOrder_iff, lowerSumOrder_iff]
  refine or_congr_right (and_congr_right fun _ ↦ or_congr_right (and_congr_right fun _ ↦ ?_))
  constructor
  · rintro (⟨hge, _⟩ | ⟨_, hlo⟩)
    · linarith
    · exact hlo
  · intro hlo
    exact Or.inr ⟨hα, hlo⟩

private lemma molinariSplitOrder_mid_le {α β : TriangularFuzzy} (h : molinariSplitOrder α β) :
    α.mid ≤ β.mid := by
  rw [molinariSplitOrder_iff] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- `molinariSplitOrder` is a total order on `TriangularFuzzy`. -/
theorem molinariSplitOrder_isLinearOrder : IsLinearOrder TriangularFuzzy molinariSplitOrder where
  refl α := by
    rcases le_total 0 α.mid with hα | hα
    · exact (molinariSplitOrder_eq_upperSumOrder_of_nonneg hα α).mpr
        (upperSumOrder_isLinearOrder.refl α)
    · rcases eq_or_lt_of_le hα with h0 | hlt
      · exact (molinariSplitOrder_eq_upperSumOrder_of_nonneg h0.ge α).mpr
          (upperSumOrder_isLinearOrder.refl α)
      · exact (molinariSplitOrder_eq_lowerSumOrder_of_neg hlt α).mpr
          (lowerSumOrder_isLinearOrder.refl α)
  trans α β γ hab hbc := by
    have h1 := molinariSplitOrder_mid_le hab
    have h2 := molinariSplitOrder_mid_le hbc
    rcases le_or_gt 0 α.mid with hα | hα
    · have hβ : 0 ≤ β.mid := hα.trans h1
      rw [molinariSplitOrder_eq_upperSumOrder_of_nonneg hα] at hab ⊢
      rw [molinariSplitOrder_eq_upperSumOrder_of_nonneg hβ] at hbc
      exact upperSumOrder_isLinearOrder.trans α β γ hab hbc
    · rcases le_or_gt 0 β.mid with hβ | hβ
      · exact molinariSplitOrder_iff.mpr (Or.inl (by linarith))
      · rw [molinariSplitOrder_eq_lowerSumOrder_of_neg hα] at hab ⊢
        rw [molinariSplitOrder_eq_lowerSumOrder_of_neg hβ] at hbc
        exact lowerSumOrder_isLinearOrder.trans α β γ hab hbc
  antisymm α β hab hba := by
    have h1 := molinariSplitOrder_mid_le hab
    have h2 := molinariSplitOrder_mid_le hba
    rcases le_or_gt 0 α.mid with hα | hα
    · have hβ : 0 ≤ β.mid := by linarith
      rw [molinariSplitOrder_eq_upperSumOrder_of_nonneg hα] at hab
      rw [molinariSplitOrder_eq_upperSumOrder_of_nonneg hβ] at hba
      exact upperSumOrder_isLinearOrder.antisymm α β hab hba
    · have hβ : β.mid < 0 := by linarith
      rw [molinariSplitOrder_eq_lowerSumOrder_of_neg hα] at hab
      rw [molinariSplitOrder_eq_lowerSumOrder_of_neg hβ] at hba
      exact lowerSumOrder_isLinearOrder.antisymm α β hab hba
  total α β := by
    rcases le_or_gt 0 α.mid with hα | hα
    · rcases le_or_gt 0 β.mid with hβ | hβ
      · exact (upperSumOrder_isLinearOrder.total α β).imp
          (molinariSplitOrder_eq_upperSumOrder_of_nonneg hα β).mpr
          (molinariSplitOrder_eq_upperSumOrder_of_nonneg hβ α).mpr
      · exact Or.inr (molinariSplitOrder_iff.mpr (Or.inl (by linarith)))
    · rcases le_or_gt 0 β.mid with hβ | hβ
      · exact Or.inl (molinariSplitOrder_iff.mpr (Or.inl (by linarith)))
      · exact (lowerSumOrder_isLinearOrder.total α β).imp
          (molinariSplitOrder_eq_lowerSumOrder_of_neg hα β).mpr
          (molinariSplitOrder_eq_lowerSumOrder_of_neg hβ α).mpr

/-- `molinariSplitOrder` extends Molinari's total preorder $\preceq^W$. -/
theorem molinariSplitOrder_extends_molinari :
    ∀ α β : TriangularFuzzy,
      StrictPart molinariTotalPreorder α β → StrictPart molinariSplitOrder α β := by
  intro α β h
  rw [strictPart_molinariTotalPreorder_iff] at h
  change Order.StrictPart molinariSplitOrder α β
  rw [Order.strictPart_iff, molinariSplitOrder_iff, molinariSplitOrder_iff]
  rcases h with hlt | ⟨heq, hsum⟩
  · refine ⟨Or.inl hlt, ?_⟩
    rintro (h1 | ⟨heq', _⟩) <;> linarith
  · refine ⟨Or.inr ⟨heq, Or.inl hsum⟩, ?_⟩
    rintro (h1 | ⟨_, h2 | ⟨h2, _⟩⟩) <;> linarith

/-- `molinariSplitOrder` differs from both `upperSumOrder` and `lowerSumOrder`, witnessing that
without arithmetic compatibility `exa:OrdemMolinari` (L1636-1640) admits additional total-order
extensions of $\preceq^W$. -/
theorem molinariSplitOrder_ne_upper_and_lower :
    molinariSplitOrder ≠ upperSumOrder ∧ molinariSplitOrder ≠ lowerSumOrder := by
  constructor
  · intro heq
    let α := triangular (-2) (-1) 0 (by norm_num) (by norm_num)
    let β := triangular (-1) (-1) (-1) (by norm_num) (by norm_num)
    have hsplit : molinariSplitOrder α β := by
      rw [molinariSplitOrder_eq_lowerSumOrder_of_neg (by simp [α]), lowerSumOrder_iff]
      exact Or.inr ⟨by simp [α, β], Or.inr ⟨by simp [α, β]; norm_num, by simp [α, β]⟩⟩
    rw [heq, upperSumOrder_iff] at hsplit
    simp only [α, β, mid_triangular, lo_triangular, hi_triangular] at hsplit
    rcases hsplit with h | ⟨_, h | ⟨_, h⟩⟩ <;> linarith
  · intro heq
    let α := triangular 0 0 0 (by norm_num) (by norm_num)
    let β := triangular (-1) 0 1 (by norm_num) (by norm_num)
    have hsplit : molinariSplitOrder α β := by
      rw [molinariSplitOrder_eq_upperSumOrder_of_nonneg (by simp [α]), upperSumOrder_iff]
      exact Or.inr ⟨by simp [α, β], Or.inr ⟨by simp [α, β], by simp [α, β]⟩⟩
    rw [heq, lowerSumOrder_iff] at hsplit
    simp only [α, β, mid_triangular, lo_triangular, hi_triangular] at hsplit
    rcases hsplit with h | ⟨_, h | ⟨_, h⟩⟩ <;> linarith

/-- `molinariSplitOrder` induces the exact same fuzzy absolute value as `upperSumOrder`. -/
theorem fuzzyAbs_molinariSplitOrder_eq :
    fuzzyAbs molinariSplitOrder = fuzzyAbs upperSumOrder := by
  have := molinariSplitOrder_isLinearOrder
  have := upperSumOrder_isLinearOrder
  funext α
  rcases lt_trichotomy α.mid 0 with hlt | hzero | hgt
  · have h1 : molinariSplitOrder α (-α) := molinariSplitOrder_iff.mpr (Or.inl (by simp [hlt]))
    have h2 : upperSumOrder α (-α) := upperSumOrder_iff.mpr (Or.inl (by simp [hlt]))
    rw [(fuzzyAbs_eq_neg_iff).mpr h1, (fuzzyAbs_eq_neg_iff).mpr h2]
  · have hnonneg : 0 ≤ (-α).mid := by simp [hzero]
    by_cases h : upperSumOrder (-α) α
    · have h' : molinariSplitOrder (-α) α :=
        (molinariSplitOrder_eq_upperSumOrder_of_nonneg hnonneg α).mpr h
      rw [(fuzzyAbs_eq_self_iff).mpr h', (fuzzyAbs_eq_self_iff).mpr h]
    · have h' : ¬ molinariSplitOrder (-α) α := fun h' ↦
        h ((molinariSplitOrder_eq_upperSumOrder_of_nonneg hnonneg α).mp h')
      have hle1 : molinariSplitOrder α (-α) := (total_of molinariSplitOrder α (-α)).resolve_right h'
      have hle2 : upperSumOrder α (-α) := (total_of upperSumOrder α (-α)).resolve_right h
      rw [(fuzzyAbs_eq_neg_iff).mpr hle1, (fuzzyAbs_eq_neg_iff).mpr hle2]
  · have h1 : molinariSplitOrder (-α) α := molinariSplitOrder_iff.mpr (Or.inl (by simp [hgt]))
    have h2 : upperSumOrder (-α) α := upperSumOrder_iff.mpr (Or.inl (by simp [hgt]))
    rw [(fuzzyAbs_eq_self_iff).mpr h1, (fuzzyAbs_eq_self_iff).mpr h2]

/-- `molinariSplitOrder` induces a fuzzy absolute value (`InducesFuzzyAbs molinariSplitOrder`),
refuting the unguarded uniqueness claim in `exa:OrdemMolinari` (L1638-1640) when arithmetic
compatibility is omitted. -/
theorem molinariSplitOrder_inducesFuzzyAbs : InducesFuzzyAbs molinariSplitOrder where
  nonneg α := by
    rw [fuzzyAbs_molinariSplitOrder_eq,
      molinariSplitOrder_eq_upperSumOrder_of_nonneg (by simp)]
    exact upperSumOrder_inducesFuzzyAbs.nonneg α
  smul_hom t α := by
    rw [fuzzyAbs_molinariSplitOrder_eq]
    exact upperSumOrder_inducesFuzzyAbs.smul_hom t α
  add_le α β := by
    rw [fuzzyAbs_molinariSplitOrder_eq,
      molinariSplitOrder_eq_upperSumOrder_of_nonneg (nonneg_mid_fuzzyAbs_upperSumOrder (α + β))]
    exact upperSumOrder_inducesFuzzyAbs.add_le α β
  triangle α β γ := by
    rw [fuzzyAbs_molinariSplitOrder_eq,
      molinariSplitOrder_eq_upperSumOrder_of_nonneg (nonneg_mid_fuzzyAbs_upperSumOrder (α - γ))]
    exact upperSumOrder_inducesFuzzyAbs.triangle α β γ

/-! ## Section 6: Invariance of Fuzzy Absolute Value (`thm:OrdensRegularesCompativeisProjNatural`)
-/

/-- Every regular total order on $\mathbb{T}$ compatible with the natural projection satisfies
`fuzzyAbs r = fuzzyAbs upperSumOrder`. -/
theorem fuzzyAbs_eq_upperSumOrder_of_regular_projCompat
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hproj : IsProjectionCompatible r) :
    fuzzyAbs r = fuzzyAbs upperSumOrder := by
  have := upperSumOrder_isLinearOrder
  funext α
  rcases lt_trichotomy α.mid 0 with hlt | hzero | hgt
  · have hr : r α (-α) := ((Order.strictPart_iff).mp
      ((isProjectionCompatible_iff.mp hproj) α (-α) (by simp [hlt]))).1
    have hu : upperSumOrder α (-α) := upperSumOrder_iff.mpr (Or.inl (by simp [hlt]))
    rw [(fuzzyAbs_eq_neg_iff).mpr hr, (fuzzyAbs_eq_neg_iff).mpr hu]
  · rcases lt_trichotomy (α.lo + α.hi) 0 with hsum_neg | hsum_zero | hsum_pos
    · have hky : klirYuanRel α (-α) :=
        ⟨by simp; linarith, by simp [hzero], by simp; linarith⟩
      have hr : r α (-α) := (isMinMaxCompatible_iff_klirYuanRel r).mp hreg.minmax_compat α (-α) hky
      have hu : upperSumOrder α (-α) :=
        (isMinMaxCompatible_iff_klirYuanRel upperSumOrder).mp
          upperSumOrder_isRegular.minmax_compat α (-α) hky
      rw [(fuzzyAbs_eq_neg_iff).mpr hr, (fuzzyAbs_eq_neg_iff).mpr hu]
    · have hneg_eq : -α = α :=
        ext_coords (by rw [lo_neg]; linarith) (by simp [hzero]) (by rw [hi_neg]; linarith)
      rw [(fuzzyAbs_eq_self_iff).mpr (by rw [hneg_eq]; exact refl_of r α),
        (fuzzyAbs_eq_self_iff).mpr (by rw [hneg_eq]; exact refl_of upperSumOrder α)]
    · have hky : klirYuanRel (-α) α :=
        ⟨by simp; linarith, by simp [hzero], by simp; linarith⟩
      have hr : r (-α) α := (isMinMaxCompatible_iff_klirYuanRel r).mp hreg.minmax_compat (-α) α hky
      rw [(fuzzyAbs_eq_self_iff).mpr hr,
        fuzzyAbs_upperSumOrder_eq_self_of_mid_zero_nonneg hzero hsum_pos.le]
  · have hr : r (-α) α := ((Order.strictPart_iff).mp
      ((isProjectionCompatible_iff.mp hproj) (-α) α (by simp [hgt]))).1
    have hu : upperSumOrder (-α) α := upperSumOrder_iff.mpr (Or.inl (by simp [hgt]))
    rw [(fuzzyAbs_eq_self_iff).mpr hr, (fuzzyAbs_eq_self_iff).mpr hu]

/-- Invariance and nonnegativity of fuzzy absolute value
(`thm:OrdensRegularesCompativeisProjNatural`): every regular total order on $\mathbb{T}$
compatible with the natural projection and admitting positive $0$-symmetric numbers induces the
exact same nonnegative fuzzy absolute value as $\le^+$. -/
theorem thm_OrdensRegularesCompativeisProjNatural
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hproj : IsProjectionCompatible r)
    (hpos : zeroSymmSet ⊆ positiveSet r) :
    fuzzyAbs r = fuzzyAbs upperSumOrder ∧ ∀ α : TriangularFuzzy, r 0 (fuzzyAbs r α) := by
  have heq : fuzzyAbs r = fuzzyAbs upperSumOrder :=
    fuzzyAbs_eq_upperSumOrder_of_regular_projCompat hreg hproj
  refine ⟨heq, fun α ↦ ?_⟩
  rw [heq]
  set β := fuzzyAbs upperSumOrder α
  have h0 : upperSumOrder 0 β := upperSumOrder_inducesFuzzyAbs.nonneg α
  rw [upperSumOrder_iff] at h0
  rcases h0 with hmid | ⟨hmid, hsum⟩
  · exact ((Order.strictPart_iff).mp
      ((isProjectionCompatible_iff.mp hproj) 0 β (by simpa using hmid))).1
  · simp only [mid_zero] at hmid
    by_cases hβ0 : β = 0
    · rw [hβ0]
      exact refl_of r 0
    · have hsum_nn : 0 ≤ β.lo + β.hi := by
        simp only [lo_zero, hi_zero, add_zero] at hsum
        rcases hsum with h | ⟨h, _⟩ <;> linarith
      have hhi_pos : 0 < β.hi := by
        by_contra hle
        have hhi0 : β.hi = 0 := le_antisymm (not_lt.mp hle) (hmid ▸ β.mid_le_hi)
        have hlo0 : β.lo = 0 := le_antisymm (hmid ▸ β.lo_le_mid) (by linarith)
        exact hβ0 (ext_coords (by simp [hlo0]) (by simp [hmid]) (by simp [hhi0]))
      have hmem : β ∈ positiveSet r :=
        zeroFiber_nonnegSum_subset_positiveSet hreg.minmax_compat hpos
          ⟨by simp [naturalProj_apply, hmid], hsum_nn, hhi_pos⟩
      exact ((Order.strictPart_iff).mp (mem_positiveSet_iff.mp hmem)).1

end TriangularFuzzy

end

end Papers.arxiv_2504_21001
