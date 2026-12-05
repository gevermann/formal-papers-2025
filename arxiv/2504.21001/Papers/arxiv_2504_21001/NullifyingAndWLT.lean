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
# Nullifying Sets, Weak Law of Trichotomy, and Fiber Characterization

This module formalizes the order-theoretic structure of nullifying sets, the weak law of
trichotomy (WLT), and the characterization of regular WLT orders along the fibers of the natural
projection on `TriangularFuzzy`.

## Main declarations

- `TriangularFuzzy.HasPosZeroSymm`, `TriangularFuzzy.prop_CompatibilidadeComPositivos`: dichotomy
  between having positive $0$-symmetric numbers and being disjoint from $P_\preceq$.
- `TriangularFuzzy.th_OrdemNosAnuladores`: restriction of an arithmetic-compatible total order to
  each nullifying set.
- `TriangularFuzzy.nullifyingMin`, `TriangularFuzzy.nullifyingMin_le`,
  `TriangularFuzzy.le_nullifyingMax`, `TriangularFuzzy.nullifyingMin_neg`,
  `TriangularFuzzy.exists_add_zeroSymm_of_mem_nullifyingSet`: extremal elements of nullifying sets.
- `TriangularFuzzy.cor_PropriedadeNormaLTP`, `TriangularFuzzy.converse_norm_witness_zeroSymm`:
  positivity of differences and failure of the naive converse.
- `TriangularFuzzy.prop_PropriedadeReciproca`, `TriangularFuzzy.cor_AnuladoresSaoIntervalos`:
  reciprocity across distinct nullifying sets and interval property under WLT.
- `TriangularFuzzy.thm_Compat_Op_AritmeticaseLFTePositivos`: uniqueness of arithmetic-compatible
  WLT orders with a given positive set.
- `TriangularFuzzy.verticalStrip_subset_ge`, `TriangularFuzzy.horizontalStrip_subset_le`,
  `TriangularFuzzy.zeroFiber_nonnegSum_subset_positiveSet`,
  `TriangularFuzzy.posFiber_ge_two_mul_subset_positiveSet`,
  `TriangularFuzzy.regular_wlt_rel_iff_of_mid_eq`,
  `TriangularFuzzy.thm_OrdensCompativeisSobreAsFibras`,
  `TriangularFuzzy.thm_Intro_fiberCharacterization`: fiber strips, positive fiber subsets, and
  complete characterization on each fiber $\pi^{-1}(t)$.

## Source correspondence

Formalizes `prop:CompatibilidadeComPositivos`, `th:OrdemNosAnuladores`,
`obs:ElementosMinimaisAnuladores`, `obs:Min(-alpha)`, `cor:PropriedadeNormaLTP` (and its converse
remark), `prop:PropriedadeReciproca`, `cor:AnuladoresSaoIntervalos`,
`thm:Compat.Op.AritmeticaseLFTePositivos`, the Section 4 fiber strips and positive fiber subsets,
`thm:OrdensCompativeisSobreAsFibras`, and the Introduction fiber theorem of arXiv:2504.21001v1.
-/

namespace Papers.arxiv_2504_21001

public section

namespace TriangularFuzzy

/-- An order `r` on $\mathbb{T}$ has positive $0$-symmetric numbers if there exists
$\alpha \in I_0$ with $0 \prec \alpha$. -/
def HasPosZeroSymm (r : TriangularFuzzy → TriangularFuzzy → Prop) : Prop :=
  ∃ α ∈ zeroSymmSet, StrictPart r 0 α

lemma hasPosZeroSymm_def (r : TriangularFuzzy → TriangularFuzzy → Prop) :
    HasPosZeroSymm r = ∃ α ∈ zeroSymmSet, StrictPart r 0 α := by rfl

@[simp]
theorem hasPosZeroSymm_iff {r : TriangularFuzzy → TriangularFuzzy → Prop} :
    HasPosZeroSymm r ↔ ∃ α ∈ zeroSymmSet, StrictPart r 0 α := Iff.rfl

private lemma strictPart_smul_of_pos {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (hr : IsArithmeticCompatible r)
    {t : ℝ} (ht : 0 < t) {α β : TriangularFuzzy} (h : StrictPart r α β) :
    StrictPart r (t • α) (t • β) := by
  simp only [Order.strictPart_iff] at h ⊢
  refine ⟨hr.smul_compat ht.le h.1, fun hba ↦ h.2 ?_⟩
  have hinv : r (t⁻¹ • (t • β)) (t⁻¹ • (t • α)) := hr.smul_compat (inv_pos.mpr ht).le hba
  rwa [← mul_smul, ← mul_smul, inv_mul_cancel₀ ht.ne', one_smul, one_smul] at hinv

private lemma strictPart_zero_of_ne {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] {α : TriangularFuzzy} (hne : α ≠ 0) :
    StrictPart r α 0 ↔ ¬ StrictPart r 0 α := by
  refine ⟨fun h ↦ Order.strictPart_asymm h, fun h ↦ ?_⟩
  have hr : r α 0 := (Order.not_strictPart_iff).mp h
  exact (Order.strictPart_iff).mpr ⟨hr, fun h0 ↦ hne (antisymm_of r hr h0)⟩

private lemma zeroSymmSet_subset_positiveSet_dual_iff
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r] :
    zeroSymmSet ⊆ positiveSet (dualRel r) ↔ Disjoint zeroSymmSet (positiveSet r) := by
  rw [Set.disjoint_left]
  refine ⟨fun h α hα hp ↦ ?_, fun h α hα ↦ ?_⟩
  · have hdual := (Order.strictPart_iff).mp (mem_positiveSet_iff.mp (h hα))
    rw [dualRel_iff] at hdual
    have hp' := (Order.strictPart_iff).mp (mem_positiveSet_iff.mp hp)
    exact hp'.2 hdual.1
  · have hnp := h hα
    rw [mem_positiveSet_iff] at hnp ⊢
    simp only [Order.strictPart_iff, dualRel_iff]
    have hne : α ≠ 0 := ((mem_zeroSymmSet_iff).mp hα).1
    have hr : r α 0 := (Order.not_strictPart_iff).mp hnp
    exact ⟨hr, fun h0 ↦ hne (antisymm_of r hr h0)⟩

private lemma zero_le_sub_self {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (hpos : zeroSymmSet ⊆ positiveSet r)
    (α : TriangularFuzzy) : r 0 (α - α) := by
  by_cases h0 : α - α = 0
  · rw [h0]
    exact refl_of r 0
  · have hmem : α - α ∈ zeroSymmSet := mem_zeroSymmSet_iff.mpr ⟨h0, (neg_sub_tfn α α).symm⟩
    have hst : StrictPart r 0 (α - α) := (mem_positiveSet_iff.mp (hpos hmem))
    exact ((Order.strictPart_iff).mp hst).1

private lemma le_zero_sub_self {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (hdisj : Disjoint zeroSymmSet (positiveSet r))
    (α : TriangularFuzzy) : r (α - α) 0 :=
  @zero_le_sub_self (dualRel r) dualRel_isLinearOrder
    (zeroSymmSet_subset_positiveSet_dual_iff.mpr hdisj) α

/-- An arithmetic-compatible relation has positive $0$-symmetric numbers if and only if
$I_0 \subseteq P_\preceq$. -/
theorem hasPosZeroSymm_iff_zeroSymmSet_subset {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (hr : IsArithmeticCompatible r) :
    HasPosZeroSymm r ↔ zeroSymmSet ⊆ positiveSet r := by
  rw [hasPosZeroSymm_iff]
  constructor
  · rintro ⟨α, hα, h0α⟩ β hβ
    obtain ⟨t, ht, rfl⟩ := exists_pos_smul_eq_of_mem_zeroSymmSet hα hβ
    rw [mem_positiveSet_iff]
    simpa only [smul_zero] using strictPart_smul_of_pos hr ht h0α
  · intro hsub
    let δ := triangular (-1) 0 1 (by norm_num) (by norm_num)
    have hδ : δ ∈ zeroSymmSet := by
      rw [mem_zeroSymmSet_coords_iff]
      simp [δ]
    exact ⟨δ, hδ, mem_positiveSet_iff.mp (hsub hδ)⟩

/-- Not having positive $0$-symmetric numbers is equivalent to $I_0 \cap P_\preceq = \emptyset$. -/
theorem not_hasPosZeroSymm_iff_disjoint {r : TriangularFuzzy → TriangularFuzzy → Prop} :
    ¬ HasPosZeroSymm r ↔ Disjoint zeroSymmSet (positiveSet r) := by
  rw [hasPosZeroSymm_iff, Set.disjoint_left]
  simp only [mem_positiveSet_iff, not_exists, not_and]

/-- Dichotomy for $I_0$ and positive/negative characterisations under arithmetic compatibility
(`prop:CompatibilidadeComPositivos`). -/
theorem prop_CompatibilidadeComPositivos
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) :
    (zeroSymmSet ⊆ positiveSet r ∨ Disjoint zeroSymmSet (positiveSet r)) ∧
    (zeroSymmSet ⊆ positiveSet r ↔
      ∀ α : TriangularFuzzy, α = 0 ∨ StrictPart r 0 α ∨ StrictPart r 0 (-α)) ∧
    (Disjoint zeroSymmSet (positiveSet r) ↔
      ∀ α : TriangularFuzzy, α = 0 ∨ StrictPart r α 0 ∨ StrictPart r (-α) 0) := by
  have h1 : zeroSymmSet ⊆ positiveSet r ∨ Disjoint zeroSymmSet (positiveSet r) := by
    by_cases h : HasPosZeroSymm r
    · exact Or.inl ((hasPosZeroSymm_iff_zeroSymmSet_subset hr).mp h)
    · exact Or.inr (not_hasPosZeroSymm_iff_disjoint.mp h)
  have h2 : ∀ (s : TriangularFuzzy → TriangularFuzzy → Prop)
      [IsLinearOrder TriangularFuzzy s], IsArithmeticCompatible s →
      (zeroSymmSet ⊆ positiveSet s ↔
        ∀ α : TriangularFuzzy, α = 0 ∨ StrictPart s 0 α ∨ StrictPart s 0 (-α)) := by
    intro s _ hs
    constructor
    · intro hsub α
      by_cases h0 : α = 0
      · exact Or.inl h0
      · by_cases hp : StrictPart s 0 α
        · exact Or.inr (Or.inl hp)
        · right; right
          have ha0 : StrictPart s α 0 := (strictPart_zero_of_ne h0).mpr hp
          have hadd : StrictPart s (α - α) (-α) := by
            rw [sub_eq_add_neg]
            simpa only [zero_add] using hs.strict_add_compat (-α) ha0
          exact Order.StrictPart.of_rel_trans (zero_le_sub_self hsub α) hadd
    · intro h α hα
      rw [mem_zeroSymmSet_iff] at hα
      rw [mem_positiveSet_iff]
      rcases h α with rfl | hp | hn
      · exact absurd rfl hα.1
      · exact hp
      · rwa [← hα.2] at hn
  refine ⟨h1, h2 r hr, ?_⟩
  rw [← zeroSymmSet_subset_positiveSet_dual_iff, @h2 (dualRel r) dualRel_isLinearOrder hr.dual]
  refine forall_congr' fun α ↦ or_congr_right (or_congr ?_ ?_)
  · simp [Order.strictPart_iff]
  · simp [Order.strictPart_iff]

private lemma strictPart_of_mem_nullifyingSet_of_hi_lt
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hpos : zeroSymmSet ⊆ positiveSet r)
    {α α' α'' : TriangularFuzzy} (hα' : α' ∈ nullifyingSet α)
    (hα'' : α'' ∈ nullifyingSet α) (hlt : α'.hi < α''.hi) :
    StrictPart r α' α'' := by
  rw [mem_nullifyingSet_iff] at hα' hα''
  let t := α''.hi - α'.hi
  have ht : 0 < t := sub_pos.mpr hlt
  let δ := triangular (-t) 0 t (by linarith) ht.le
  have hδ : δ ∈ zeroSymmSet := by
    rw [mem_zeroSymmSet_coords_iff]
    simp [δ, ht]
  have h0δ : StrictPart r 0 δ := mem_positiveSet_iff.mp (hpos hδ)
  have hadd : α' + δ = α'' := ext_coords
    (by simp only [lo_add, lo_triangular, δ, t]; linarith)
    (by simp only [mid_add, mid_triangular, add_zero, δ]; linarith)
    (by simp only [hi_add, hi_triangular, δ, t]; ring)
  simpa only [zero_add, add_comm δ α', hadd] using hr.strict_add_compat α' h0δ

private lemma rel_iff_hi_le_of_mem_nullifyingSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hpos : zeroSymmSet ⊆ positiveSet r)
    {α α' α'' : TriangularFuzzy} (hα' : α' ∈ nullifyingSet α)
    (hα'' : α'' ∈ nullifyingSet α) :
    r α' α'' ↔ α'.hi ≤ α''.hi := by
  constructor
  · intro hr'
    by_contra hnot
    have hst := strictPart_of_mem_nullifyingSet_of_hi_lt hr hpos hα'' hα' (not_le.mp hnot)
    exact ((Order.strictPart_iff).mp hst).2 hr'
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact ((Order.strictPart_iff).mp
        (strictPart_of_mem_nullifyingSet_of_hi_lt hr hpos hα' hα'' hlt)).1
    · rw [mem_nullifyingSet_iff] at hα' hα''
      have heq' : α' = α'' := ext_coords (by linarith) (by linarith) heq
      rw [heq']
      exact refl_of r α''

/-- Order characterization within each nullifying set `N_ull(α)` (`th:OrdemNosAnuladores`). -/
theorem th_OrdemNosAnuladores
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) {α α' α'' : TriangularFuzzy}
    (hα' : α' ∈ nullifyingSet α) (hα'' : α'' ∈ nullifyingSet α) :
    (zeroSymmSet ⊆ positiveSet r → (r α' α'' ↔ α'.hi ≤ α''.hi)) ∧
    (Disjoint zeroSymmSet (positiveSet r) →
      (r α' α'' ↔ α''.hi ≤ α'.hi) ∧ (r α' α'' ↔ α'.lo ≤ α''.lo)) := by
  refine ⟨fun hpos ↦ rel_iff_hi_le_of_mem_nullifyingSet hr hpos hα' hα'', fun hdisj ↦ ?_⟩
  have hdual := @rel_iff_hi_le_of_mem_nullifyingSet (dualRel r) dualRel_isLinearOrder
    hr.dual (zeroSymmSet_subset_positiveSet_dual_iff.mpr hdisj) α α'' α' hα'' hα'
  rw [dualRel_iff] at hdual
  refine ⟨hdual, hdual.trans ?_⟩
  rw [mem_nullifyingSet_iff] at hα' hα''
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Canonical extremal element of the nullifying set `N_ull(α)`, serving as its minimum when
$I_0 \subseteq P_\preceq$ and its maximum when $I_0 \cap P_\preceq = \emptyset$
(`obs:ElementosMinimaisAnuladores`). -/
noncomputable def nullifyingMin (α : TriangularFuzzy) : TriangularFuzzy := by
  classical
  exact if h : α.lo + α.hi ≤ 2 * α.mid then
    triangular (α.lo + α.hi - α.mid) α.mid α.mid (by linarith) le_rfl
  else
    triangular α.mid α.mid (α.lo + α.hi - α.mid) le_rfl (by linarith)

lemma nullifyingMin_def (α : TriangularFuzzy) :
    nullifyingMin α = by
      classical
      exact if h : α.lo + α.hi ≤ 2 * α.mid then
        triangular (α.lo + α.hi - α.mid) α.mid α.mid (by linarith) le_rfl
      else
        triangular α.mid α.mid (α.lo + α.hi - α.mid) le_rfl (by linarith) := by rfl

@[simp]
lemma lo_nullifyingMin (α : TriangularFuzzy) :
    (nullifyingMin α).lo = min (α.lo + α.hi - α.mid) α.mid := by
  rw [nullifyingMin_def]
  split_ifs with h
  · simp [min_eq_left (by linarith : α.lo + α.hi - α.mid ≤ α.mid)]
  · simp [min_eq_right (by linarith : α.mid ≤ α.lo + α.hi - α.mid)]

@[simp]
lemma mid_nullifyingMin (α : TriangularFuzzy) :
    (nullifyingMin α).mid = α.mid := by
  rw [nullifyingMin_def]
  split_ifs <;> simp

@[simp]
lemma hi_nullifyingMin (α : TriangularFuzzy) :
    (nullifyingMin α).hi = max (α.lo + α.hi - α.mid) α.mid := by
  rw [nullifyingMin_def]
  split_ifs with h
  · simp [max_eq_right (by linarith : α.lo + α.hi - α.mid ≤ α.mid)]
  · simp [max_eq_left (by linarith : α.mid ≤ α.lo + α.hi - α.mid)]

theorem nullifyingMin_eq_of_le {α : TriangularFuzzy} (h : α.lo + α.hi ≤ 2 * α.mid) :
    nullifyingMin α =
      triangular (α.lo + α.hi - α.mid) α.mid α.mid (by linarith) le_rfl :=
  ext_coords (by simp [min_eq_left (by linarith : α.lo + α.hi - α.mid ≤ α.mid)])
    (by simp) (by simp [max_eq_right (by linarith : α.lo + α.hi - α.mid ≤ α.mid)])

theorem nullifyingMin_eq_of_ge {α : TriangularFuzzy} (h : 2 * α.mid ≤ α.lo + α.hi) :
    nullifyingMin α =
      triangular α.mid α.mid (α.lo + α.hi - α.mid) le_rfl (by linarith) :=
  ext_coords (by simp [min_eq_right (by linarith : α.mid ≤ α.lo + α.hi - α.mid)])
    (by simp) (by simp [max_eq_left (by linarith : α.mid ≤ α.lo + α.hi - α.mid)])

theorem nullifyingMin_mem (α : TriangularFuzzy) : nullifyingMin α ∈ nullifyingSet α := by
  rw [mem_nullifyingSet_iff]
  refine ⟨by simp, ?_⟩
  simp only [lo_nullifyingMin, hi_nullifyingMin]
  rw [min_add_max]
  ring

private lemma hi_nullifyingMin_le_hi {α β : TriangularFuzzy} (hβ : β ∈ nullifyingSet α) :
    (nullifyingMin α).hi ≤ β.hi := by
  rw [mem_nullifyingSet_iff] at hβ
  rw [hi_nullifyingMin, max_le_iff]
  exact ⟨by linarith [β.lo_le_mid], by linarith [β.mid_le_hi]⟩

/-- `nullifyingMin α` is the minimum of `N_ull(α)` when $I_0 \subseteq P_\preceq$. -/
theorem nullifyingMin_le {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (hr : IsArithmeticCompatible r)
    (hpos : zeroSymmSet ⊆ positiveSet r) {α β : TriangularFuzzy}
    (hβ : β ∈ nullifyingSet α) : r (nullifyingMin α) β :=
  ((th_OrdemNosAnuladores hr (nullifyingMin_mem α) hβ).1 hpos).mpr (hi_nullifyingMin_le_hi hβ)

/-- `nullifyingMin α` is the maximum of `N_ull(α)` when $I_0 \cap P_\preceq = \emptyset$. -/
theorem le_nullifyingMax {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (hr : IsArithmeticCompatible r)
    (hdisj : Disjoint zeroSymmSet (positiveSet r)) {α β : TriangularFuzzy}
    (hβ : β ∈ nullifyingSet α) : r β (nullifyingMin α) :=
  ((th_OrdemNosAnuladores hr hβ (nullifyingMin_mem α)).2 hdisj).1.mpr (hi_nullifyingMin_le_hi hβ)

/-- Negation equivariance of `nullifyingMin` (`obs:Min(-alpha)`). -/
theorem nullifyingMin_neg (α : TriangularFuzzy) : nullifyingMin (-α) = -nullifyingMin α := by
  refine ext_coords ?_ (by simp) ?_
  · simp only [lo_nullifyingMin, lo_neg, mid_neg, hi_neg, hi_nullifyingMin]
    rcases le_total (α.lo + α.hi - α.mid) α.mid with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]
    · rw [max_eq_left h, min_eq_left (by linarith)]
      ring
  · simp only [hi_nullifyingMin, lo_neg, mid_neg, hi_neg, lo_nullifyingMin]
    rcases le_total (α.lo + α.hi - α.mid) α.mid with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith)]

/-- Every element of `N_ull(α)` is either `nullifyingMin α` or `nullifyingMin α + δ` for some
$\delta \in I_0$. -/
theorem exists_add_zeroSymm_of_mem_nullifyingSet {α β : TriangularFuzzy}
    (hβ : β ∈ nullifyingSet α) :
    β = nullifyingMin α ∨ ∃ δ ∈ zeroSymmSet, β = nullifyingMin α + δ := by
  have hmem : β ∈ {γ ∈ nullifyingSet (nullifyingMin α) | (nullifyingMin α).hi ≤ γ.hi} := by
    refine ⟨?_, hi_nullifyingMin_le_hi hβ⟩
    rwa [← nullifyingSet_eq_iff.mpr (nullifyingMin_mem α)]
  rw [← add_nullifyingSet_zero (nullifyingMin α), Set.mem_image] at hmem
  rcases hmem with ⟨δ, hδ, rfl⟩
  rw [nullifyingSet_zero, Set.mem_union, Set.mem_singleton_iff] at hδ
  rcases hδ with hδ | rfl
  · exact Or.inr ⟨δ, hδ, rfl⟩
  · exact Or.inl (add_zero _)

/-- Difference `β - α = 0` holds if and only if `α = β` and `α` is a crisp real number. -/
theorem sub_eq_zero_iff (α β : TriangularFuzzy) :
    β - α = 0 ↔ α = β ∧ ∃ t : ℝ, α = crisp t := by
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

/-- Positivity of differences under `α ⪯ β` (`cor:PropriedadeNormaLTP`). -/
theorem cor_PropriedadeNormaLTP
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) {α β : TriangularFuzzy} (h : r α β) :
    (zeroSymmSet ⊆ positiveSet r → r 0 (β - α)) ∧
    (Disjoint zeroSymmSet (positiveSet r) → r (α - β) 0) ∧
    (β - α = 0 ↔ α = β ∧ ∃ t : ℝ, α = crisp t) := by
  refine ⟨fun hpos ↦ ?_, fun hdisj ↦ ?_, sub_eq_zero_iff α β⟩
  · have hadd : r (α - α) (β - α) := by
      simpa only [sub_eq_add_neg] using hr.add_compat (-α) h
    exact trans_of r (zero_le_sub_self hpos α) hadd
  · have hadd : r (α - β) (β - β) := by
      simpa only [sub_eq_add_neg] using hr.add_compat (-β) h
    exact trans_of r hadd (le_zero_sub_self hdisj β)

/-- Witness for the failure of the naive converse of `cor:PropriedadeNormaLTP`: when
$I_0 \subseteq P_\preceq$ and $\beta = \alpha + \delta$ with $\delta \in I_0$, both
$0 \prec \beta - \alpha$ and $0 \prec \alpha - \beta$ hold. -/
theorem converse_norm_witness_zeroSymm
    {r : TriangularFuzzy → TriangularFuzzy → Prop} (hpos : zeroSymmSet ⊆ positiveSet r)
    {α β δ : TriangularFuzzy} (hδ : δ ∈ zeroSymmSet) (hβ : β = α + δ) :
    StrictPart r 0 (β - α) ∧ StrictPart r 0 (α - β) := by
  subst hβ
  rw [mem_zeroSymmSet_coords_iff] at hδ
  have h1 : (α + δ) - α ∈ zeroSymmSet := by
    rw [mem_zeroSymmSet_coords_iff]
    simp only [lo_sub, lo_add, hi_sub, hi_add, mid_sub, mid_add, hδ.1, hδ.2.1]
    exact ⟨by ring, by ring, by linarith [α.lo_le_hi, hδ.2.2]⟩
  have h2 : α - (α + δ) ∈ zeroSymmSet := by
    rw [mem_zeroSymmSet_coords_iff]
    simp only [lo_sub, lo_add, hi_sub, hi_add, mid_sub, mid_add, hδ.1, hδ.2.1]
    exact ⟨by ring, by ring, by linarith [α.lo_le_hi, hδ.2.2]⟩
  exact ⟨mem_positiveSet_iff.mp (hpos h1), mem_positiveSet_iff.mp (hpos h2)⟩

private lemma strictPart_neg_iff_of_wlt {r : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r] (hwlt : IsWeakTrichotomy r)
    {γ : TriangularFuzzy} (hγ : γ ∉ zeroSymmSet) (hne : γ ≠ 0) :
    StrictPart r 0 γ ↔ StrictPart r (-γ) 0 := by
  have hneg : -γ ≠ 0 := fun h ↦ hne (by simpa [neg_zero_tfn] using congrArg (-·) h)
  rw [isWeakTrichotomy_def] at hwlt
  rcases hwlt γ hγ with ⟨rfl, _, _⟩ | ⟨_, h0, hn⟩ | ⟨_, hn, h0⟩
  · exact absurd rfl hne
  · exact ⟨fun _ ↦ (strictPart_zero_of_ne hneg).mpr hn, fun _ ↦ h0⟩
  · exact ⟨fun h ↦ absurd h hn, fun h ↦ absurd h (Order.strictPart_asymm h0)⟩

private lemma not_mem_zeroSymmSet_sub_of_ne {α β : TriangularFuzzy}
    (hne : nullifyingSet α ≠ nullifyingSet β) :
    (α - β ∉ zeroSymmSet ∧ α - β ≠ 0) ∧ (β - α ∉ zeroSymmSet ∧ β - α ≠ 0) := by
  have h1 : α - β ∉ zeroSymmSet ∪ {0} := by
    have hnot : β ∉ nullifyingSet α := fun h ↦ hne (nullifyingSet_eq_iff.mpr h)
    rwa [nullifyingSet_def] at hnot
  have h2 : β - α ∉ zeroSymmSet ∪ {0} := by
    have hnot : α ∉ nullifyingSet β := fun h ↦ hne.symm (nullifyingSet_eq_iff.mpr h)
    rwa [nullifyingSet_def] at hnot
  rw [Set.mem_union, Set.mem_singleton_iff, not_or] at h1 h2
  exact ⟨h1, h2⟩

private lemma prop_PropriedadeReciproca_pos
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    (hpos : zeroSymmSet ⊆ positiveSet r) {α β : TriangularFuzzy}
    (hne : nullifyingSet α ≠ nullifyingSet β) :
    ((StrictPart r α β ↔ StrictPart r 0 (β - α)) ∧
     (StrictPart r α β ↔ StrictPart r (α - β) 0) ∧
     (StrictPart r α β ↔ StrictPart r (-β) (-α))) ∧
    ((StrictPart r α β → ∀ β' ∈ nullifyingSet β, StrictPart r α β') ∧
     (StrictPart r β α → ∀ β' ∈ nullifyingSet β, StrictPart r β' α)) := by
  have hdiff {x y : TriangularFuzzy} (hxy : nullifyingSet x ≠ nullifyingSet y) :
      StrictPart r x y ↔ StrictPart r 0 (y - x) := by
    have ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := not_mem_zeroSymmSet_sub_of_ne hxy
    constructor
    · intro h
      have hr0 : r 0 (y - x) := (cor_PropriedadeNormaLTP hr ((Order.strictPart_iff).mp h).1).1 hpos
      exact (Order.strictPart_iff).mpr ⟨hr0, fun hle ↦ h2' (antisymm_of r hle hr0)⟩
    · intro h
      have hsub : StrictPart r (x - y) 0 := by
        simpa only [neg_sub_tfn] using (strictPart_neg_iff_of_wlt hwlt h2 h2').mp h
      have hadd : StrictPart r ((x - y) + y) (0 + y) := hr.strict_add_compat y hsub
      have heq : (x - y) + y = x + (y - y) := by
        rw [sub_eq_add_neg, add_assoc, add_comm (-y) y, ← sub_eq_add_neg]
      rw [heq, zero_add] at hadd
      exact Order.StrictPart.of_rel_trans
        (by simpa only [zero_add, add_comm (y - y) x] using
          hr.add_compat x (zero_le_sub_self hpos y)) hadd
  have hiff12 : ∀ {x y : TriangularFuzzy}, nullifyingSet x ≠ nullifyingSet y →
      (StrictPart r x y ↔ StrictPart r 0 (y - x)) ∧
      (StrictPart r x y ↔ StrictPart r (x - y) 0) ∧
      (StrictPart r x y ↔ StrictPart r (-y) (-x)) := by
    intro x y hxy
    have ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := not_mem_zeroSymmSet_sub_of_ne hxy
    have hneg_ne : nullifyingSet (-y) ≠ nullifyingSet (-x) := by
      have heq : (-y) - (-x) = x - y := ext_coords (by simp; ring) (by simp; ring) (by simp; ring)
      intro heqN
      have hmem : -x ∈ nullifyingSet (-y) := heqN ▸ self_mem_nullifyingSet (-x)
      rw [nullifyingSet_def, Set.mem_ofPred_eq, heq] at hmem
      exact absurd hmem (by rw [Set.mem_union, Set.mem_singleton_iff, not_or]; exact ⟨h1, h1'⟩)
    have hxy0 := hdiff hxy
    have hxy_sub : StrictPart r x y ↔ StrictPart r (x - y) 0 := by
      refine hxy0.trans ?_
      simpa only [neg_sub_tfn] using strictPart_neg_iff_of_wlt hwlt h2 h2'
    have hxy_neg : StrictPart r x y ↔ StrictPart r (-y) (-x) := by
      have hneg := hdiff hneg_ne
      have heq : (-x) - (-y) = y - x := ext_coords (by simp; ring) (by simp; ring) (by simp; ring)
      rw [heq] at hneg
      exact hxy0.trans hneg.symm
    exact ⟨hxy0, hxy_sub, hxy_neg⟩
  have hzero : ∀ {γ δ : TriangularFuzzy}, γ ∉ nullifyingSet 0 → δ ∈ nullifyingSet 0 →
      (StrictPart r γ 0 → StrictPart r γ δ) ∧ (StrictPart r 0 γ → StrictPart r δ γ) := by
    intro γ δ hγ hδ
    have hr0δ : r 0 δ := by
      rw [nullifyingSet_zero, Set.mem_union, Set.mem_singleton_iff] at hδ
      rcases hδ with hδ | rfl
      · exact ((Order.strictPart_iff).mp (mem_positiveSet_iff.mp (hpos hδ))).1
      · exact refl_of r 0
    have hγ' : γ ∉ zeroSymmSet ∧ γ ≠ 0 := by
      rw [nullifyingSet_zero, Set.mem_union, Set.mem_singleton_iff, not_or] at hγ
      exact hγ
    refine ⟨fun h ↦ Order.StrictPart.trans_rel h hr0δ, fun h ↦ ?_⟩
    have hδ_neg : -δ = δ := by
      rw [nullifyingSet_zero, Set.mem_union, Set.mem_singleton_iff] at hδ
      rcases hδ with hδ | rfl
      · exact ((mem_zeroSymmSet_iff).mp hδ).2.symm
      · exact neg_zero_tfn
    have hδγ_ne : nullifyingSet δ ≠ nullifyingSet γ := by
      rw [← nullifyingSet_eq_iff.mpr hδ]
      exact fun heq ↦ hγ (heq ▸ self_mem_nullifyingSet γ)
    have hnegγ : StrictPart r (-γ) 0 := (strictPart_neg_iff_of_wlt hwlt hγ'.1 hγ'.2).mp h
    have hnegγ_δ : StrictPart r (-γ) (-δ) := by
      rw [hδ_neg]
      exact Order.StrictPart.trans_rel hnegγ hr0δ
    exact ((hiff12 hδγ_ne).2.2).mpr hnegγ_δ
  refine ⟨hiff12 hne, fun hαβ β' hβ' ↦ ?_, fun hβα β' hβ' ↦ ?_⟩
  · have hne' : nullifyingSet α ≠ nullifyingSet β' := by
      rw [← nullifyingSet_eq_iff.mpr hβ']
      exact hne
    have hαβ'0 : α - β' ∉ nullifyingSet 0 := by
      have hnot : β' ∉ nullifyingSet α := fun h ↦ hne' (nullifyingSet_eq_iff.mpr h)
      rw [mem_nullifyingSet_iff] at hnot ⊢
      simp only [mid_zero, lo_zero, hi_zero, mid_sub, lo_sub, hi_sub, add_zero]
      intro ⟨h1, h2⟩
      exact hnot ⟨by linarith, by linarith⟩
    have hββ'0 : β - β' ∈ nullifyingSet 0 := by
      rw [mem_nullifyingSet_iff] at hβ' ⊢
      simp only [mid_sub, lo_sub, hi_sub, mid_zero, lo_zero, hi_zero, add_zero, hβ'.1]
      exact ⟨sub_self _, by linarith [hβ'.2]⟩
    have hadd : StrictPart r (α - β') (β - β') := by
      simpa only [sub_eq_add_neg] using hr.strict_add_compat (-β') hαβ
    have hnot0 : ¬ StrictPart r 0 (α - β') := fun hpos' ↦
      Order.strictPart_asymm ((hzero hαβ'0 hββ'0).2 hpos') hadd
    have hne0 : α - β' ≠ 0 := fun h0 ↦ hαβ'0 (h0 ▸ self_mem_nullifyingSet 0)
    exact ((hiff12 hne').2.1).mpr ((strictPart_zero_of_ne hne0).mpr hnot0)
  · have hne' : nullifyingSet β' ≠ nullifyingSet α := by
      rw [← nullifyingSet_eq_iff.mpr hβ']
      exact hne.symm
    have hββ'0 : β - β' ∈ nullifyingSet 0 := by
      rw [mem_nullifyingSet_iff] at hβ' ⊢
      simp only [mid_sub, lo_sub, hi_sub, mid_zero, lo_zero, hi_zero, add_zero, hβ'.1]
      exact ⟨sub_self _, by linarith [hβ'.2]⟩
    have hr0 : r 0 (β - β') := by
      rw [nullifyingSet_zero, Set.mem_union, Set.mem_singleton_iff] at hββ'0
      rcases hββ'0 with hδ | h0
      · exact ((Order.strictPart_iff).mp (mem_positiveSet_iff.mp (hpos hδ))).1
      · rw [h0]
        exact refl_of r 0
    have hadd : StrictPart r (β - β') (α - β') := by
      simpa only [sub_eq_add_neg] using hr.strict_add_compat (-β') hβα
    exact ((hiff12 hne').1).mpr (Order.StrictPart.of_rel_trans hr0 hadd)

/-- Reciprocity property for arithmetic-compatible orders satisfying WLT
(`prop:PropriedadeReciproca`). -/
theorem prop_PropriedadeReciproca
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r)
    {α β : TriangularFuzzy} (hne : nullifyingSet α ≠ nullifyingSet β) :
    ((StrictPart r α β ↔ StrictPart r 0 (β - α)) ∧
     (StrictPart r α β ↔ StrictPart r (α - β) 0) ∧
     (StrictPart r α β ↔ StrictPart r (-β) (-α))) ∧
    ((StrictPart r α β → ∀ β' ∈ nullifyingSet β, StrictPart r α β') ∧
     (StrictPart r β α → ∀ β' ∈ nullifyingSet β, StrictPart r β' α)) := by
  rcases (prop_CompatibilidadeComPositivos hr).1 with hpos | hdisj
  · exact prop_PropriedadeReciproca_pos hr hwlt hpos hne
  · have hdual1 := @prop_PropriedadeReciproca_pos (dualRel r) dualRel_isLinearOrder
      hr.dual hwlt.dual (zeroSymmSet_subset_positiveSet_dual_iff.mpr hdisj) β α hne.symm
    have hdual2 := @prop_PropriedadeReciproca_pos (dualRel r) dualRel_isLinearOrder
      hr.dual hwlt.dual (zeroSymmSet_subset_positiveSet_dual_iff.mpr hdisj) α β hne
    have hflip : ∀ x y : TriangularFuzzy, StrictPart (dualRel r) x y ↔ StrictPart r y x := by
      intro x y; simp [Order.strictPart_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simpa only [hflip] using hdual1.1.2.1
    · simpa only [hflip] using hdual1.1.1
    · simpa only [hflip] using hdual1.1.2.2
    · intro h β' hβ'
      exact (hflip β' α).mp (hdual2.2.2 ((hflip β α).mpr h) β' hβ')
    · intro h β' hβ'
      exact (hflip α β').mp (hdual2.2.1 ((hflip α β).mpr h) β' hβ')

/-- Every nullifying set `N_ull(α)` and `I_0` are order intervals under arithmetic compatibility
and WLT (`cor:AnuladoresSaoIntervalos`). -/
theorem cor_AnuladoresSaoIntervalos
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hwlt : IsWeakTrichotomy r) :
    (∀ α : TriangularFuzzy, IsOrderInterval r (nullifyingSet α)) ∧
    IsOrderInterval r zeroSymmSet := by
  have hint : ∀ α : TriangularFuzzy, IsOrderInterval r (nullifyingSet α) := by
    intro α β₁ β₂ γ hβ₁ hβ₂ h1 h2
    by_contra hγ
    have hne : nullifyingSet γ ≠ nullifyingSet β₁ := by
      rw [← nullifyingSet_eq_iff.mpr hβ₁]
      exact fun h ↦ hγ (h ▸ self_mem_nullifyingSet γ)
    have hβ₂' : β₂ ∈ nullifyingSet β₁ := by
      rwa [← nullifyingSet_eq_iff.mpr hβ₁]
    have h2' := ((prop_PropriedadeReciproca hr hwlt hne).2.2 h1) β₂ hβ₂'
    exact Order.strictPart_asymm h2' h2
  refine ⟨hint, fun β₁ β₂ γ hβ₁ hβ₂ h1 h2 ↦ ?_⟩
  have hmem0 : γ ∈ nullifyingSet 0 := by
    refine hint 0 ?_ ?_ h1 h2
    · rw [nullifyingSet_zero]; exact Or.inl hβ₁
    · rw [nullifyingSet_zero]; exact Or.inl hβ₂
  rw [nullifyingSet_zero, Set.mem_union, Set.mem_singleton_iff] at hmem0
  rcases hmem0 with hγ | rfl
  · exact hγ
  · exfalso
    rcases (prop_CompatibilidadeComPositivos hr).1 with hpos | hdisj
    · exact Order.strictPart_asymm (mem_positiveSet_iff.mp (hpos hβ₁)) h1
    · have hnp := Set.disjoint_left.mp hdisj hβ₂
      rw [mem_positiveSet_iff] at hnp
      exact Order.strictPart_asymm
        ((strictPart_zero_of_ne ((mem_zeroSymmSet_iff).mp hβ₂).1).mpr hnp) h2

/-- An arithmetic-compatible total order satisfying WLT is uniquely determined by its positive set
(`thm:Compat.Op.AritmeticaseLFTePositivos`). -/
theorem thm_Compat_Op_AritmeticaseLFTePositivos
    {r₁ r₂ : TriangularFuzzy → TriangularFuzzy → Prop}
    [IsLinearOrder TriangularFuzzy r₁] [IsLinearOrder TriangularFuzzy r₂]
    (hr₁ : IsArithmeticCompatible r₁) (hr₂ : IsArithmeticCompatible r₂)
    (hwlt₂ : IsWeakTrichotomy r₂) :
    positiveSet r₁ = positiveSet r₂ ↔ r₁ = r₂ := by
  constructor
  · intro hpos
    by_contra hne
    have exists_witness : ∃ α β : TriangularFuzzy, r₁ α β ∧ ¬ r₂ α β := by
      by_contra hnone
      push Not at hnone
      apply hne
      funext α β
      refine propext ⟨hnone α β, fun h2 ↦ ?_⟩
      by_contra h1
      have hr1 : r₁ β α := (total_of r₁ α β).resolve_left h1
      exact h1 ((antisymm_of r₂ h2 (hnone β α hr1)) ▸ refl_of r₁ α)
    rcases exists_witness with ⟨α, β, hr1, hnr2⟩
    have hst2 : StrictPart r₂ β α := (Order.strictPart_iff_not_swap).mpr hnr2
    have hne_null : nullifyingSet α ≠ nullifyingSet β := by
      intro heq
      have hα : α ∈ nullifyingSet α := self_mem_nullifyingSet α
      have hβ : β ∈ nullifyingSet α := heq ▸ self_mem_nullifyingSet β
      rcases (prop_CompatibilidadeComPositivos hr₁).1 with hpos₁ | hdisj₁
      · have hpos₂ : zeroSymmSet ⊆ positiveSet r₂ := hpos ▸ hpos₁
        have h1 := ((th_OrdemNosAnuladores hr₁ hα hβ).1 hpos₁).mp hr1
        have h2 := ((th_OrdemNosAnuladores hr₂ hα hβ).1 hpos₂).mpr h1
        exact hnr2 h2
      · have hdisj₂ : Disjoint zeroSymmSet (positiveSet r₂) := hpos ▸ hdisj₁
        have h1 := ((th_OrdemNosAnuladores hr₁ hα hβ).2 hdisj₁).1.mp hr1
        have h2 := ((th_OrdemNosAnuladores hr₂ hα hβ).2 hdisj₂).1.mpr h1
        exact hnr2 h2
    have ⟨⟨_, hab_ne0⟩, ⟨_, hba_ne0⟩⟩ := not_mem_zeroSymmSet_sub_of_ne hne_null
    rcases (prop_CompatibilidadeComPositivos hr₁).1 with hpos₁ | hdisj₁
    · have hr0 : r₁ 0 (β - α) := (cor_PropriedadeNormaLTP hr₁ hr1).1 hpos₁
      have hmem1 : β - α ∈ positiveSet r₁ := by
        rw [mem_positiveSet_iff]
        exact (Order.strictPart_iff).mpr ⟨hr0, fun hle ↦ hba_ne0 (antisymm_of r₁ hle hr0)⟩
      rw [hpos, mem_positiveSet_iff] at hmem1
      have hsub2 := ((prop_PropriedadeReciproca hr₂ hwlt₂ hne_null.symm).1.2.1).mp hst2
      exact Order.strictPart_asymm hmem1 hsub2
    · have hr0 : r₁ (α - β) 0 := (cor_PropriedadeNormaLTP hr₁ hr1).2.1 hdisj₁
      have hnmem1 : α - β ∉ positiveSet r₁ := by
        rw [mem_positiveSet_iff]
        exact fun h ↦ hab_ne0 (antisymm_of r₁ hr0 ((Order.strictPart_iff).mp h).1)
      have hmem2 : α - β ∈ positiveSet r₂ := by
        rw [mem_positiveSet_iff]
        exact ((prop_PropriedadeReciproca hr₂ hwlt₂ hne_null.symm).1.1).mp hst2
      exact hnmem1 (hpos ▸ hmem2)
  · rintro rfl
    rfl

/-- Unbounded vertical rectangular strip in $\pi^{-1}(a)$ above $\alpha$ under `MIN-MAX`
compatibility. -/
theorem verticalStrip_subset_ge {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (hmm : IsMinMaxCompatible r) (α : TriangularFuzzy) :
    {β : TriangularFuzzy | β ∈ naturalProj ⁻¹' {α.mid} ∧
      α.lo ≤ β.lo ∧ β.lo ≤ α.mid ∧ α.hi ≤ β.hi} ⊆ {β : TriangularFuzzy | r α β} := by
  rintro β ⟨hmid, hlo, _, hhi⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff, naturalProj_apply] at hmid
  exact (isMinMaxCompatible_iff_klirYuanRel r).mp hmm α β ⟨hlo, hmid.symm.le, hhi⟩

/-- Unbounded horizontal rectangular strip in $\pi^{-1}(a)$ below $\alpha$ under `MIN-MAX`
compatibility. -/
theorem horizontalStrip_subset_le {r : TriangularFuzzy → TriangularFuzzy → Prop}
    (hmm : IsMinMaxCompatible r) (α : TriangularFuzzy) :
    {β : TriangularFuzzy | β ∈ naturalProj ⁻¹' {α.mid} ∧
      β.lo ≤ α.lo ∧ α.mid ≤ β.hi ∧ β.hi ≤ α.hi} ⊆ {β : TriangularFuzzy | r β α} := by
  rintro β ⟨hmid, hlo, _, hhi⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff, naturalProj_apply] at hmid
  exact (isMinMaxCompatible_iff_klirYuanRel r).mp hmm β α ⟨hlo, hmid.le, hhi⟩

/-- Parametrization of the positive-sum region in the fiber $\pi^{-1}(0)$. -/
theorem zeroFiber_nonnegSum_eq_iUnion :
    {α : TriangularFuzzy | α ∈ naturalProj ⁻¹' {0} ∧ 0 ≤ α.lo + α.hi ∧ 0 < α.hi} =
      ⋃ (t : ℝ) (_ : 0 ≤ t),
        {α : TriangularFuzzy | α ∈ naturalProj ⁻¹' {0} ∧
          ∃ k : ℝ, 0 ≤ k ∧ 0 < k + t ∧ α.lo = -t ∧ α.hi = t + k} := by
  ext α
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, naturalProj_apply,
    Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hm, hsum, hhi⟩
    refine ⟨-α.lo, by linarith [α.lo_le_mid], hm, α.lo + α.hi, hsum, ?_, by ring, by ring⟩
    linarith
  · rintro ⟨t, _, hm, k, hk, hkt, hlo, hhi⟩
    exact ⟨hm, by linarith, by linarith⟩

/-- In a `MIN-MAX`-compatible total order with $I_0 \subseteq P_\preceq$, the positive-sum strip
in $\pi^{-1}(0)$ lies in $P_\preceq$. -/
theorem zeroFiber_nonnegSum_subset_positiveSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hmm : IsMinMaxCompatible r) (hpos : zeroSymmSet ⊆ positiveSet r) :
    {α : TriangularFuzzy | α ∈ naturalProj ⁻¹' {0} ∧ 0 ≤ α.lo + α.hi ∧ 0 < α.hi} ⊆
      positiveSet r := by
  rintro α ⟨hm, hsum, hhi⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff, naturalProj_apply] at hm
  rw [mem_positiveSet_iff]
  have hne : α ≠ 0 := fun h ↦ by simp [h] at hhi
  have ht : 0 ≤ -α.lo := by linarith [α.lo_le_mid]
  let δ := triangular α.lo 0 (-α.lo) (by linarith) ht
  have hr0δ : r 0 δ := by
    by_cases h0 : -α.lo = 0
    · have hδ0 : δ = 0 := ext_coords (by simp [δ]; linarith) (by simp [δ]) (by simp [δ, h0])
      rw [hδ0]
      exact refl_of r 0
    · have hδz : δ ∈ zeroSymmSet := by
        rw [mem_zeroSymmSet_coords_iff]
        simp [δ, lt_of_le_of_ne ht (Ne.symm h0)]
      exact ((Order.strictPart_iff).mp (mem_positiveSet_iff.mp (hpos hδz))).1
  have hrδα : r δ α := (isMinMaxCompatible_iff_klirYuanRel r).mp hmm δ α
    ⟨by simp [δ], by simp [δ, hm], by simp only [hi_triangular, δ]; linarith⟩
  have hr0α : r 0 α := trans_of r hr0δ hrδα
  exact (Order.strictPart_iff).mpr ⟨hr0α, fun hα0 ↦ hne (antisymm_of r hα0 hr0α)⟩

/-- Translation identity between the positive-sum region in $\pi^{-1}(0) \cup \{0\}$ and the
corresponding region in $\pi^{-1}(a)$. -/
theorem posFiber_translate_eq (a : ℝ) :
    (fun δ ↦ crisp a + δ) ''
      ({α : TriangularFuzzy | α ∈ naturalProj ⁻¹' {0} ∧ 0 ≤ α.lo + α.hi ∧ 0 < α.hi} ∪
        {0}) =
      {α : TriangularFuzzy | α ∈ naturalProj ⁻¹' {a} ∧ 2 * a ≤ α.lo + α.hi} := by
  ext α
  simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage,
    Set.mem_singleton_iff, naturalProj_apply]
  constructor
  · rintro ⟨δ, (⟨hm, hsum, _⟩ | rfl), rfl⟩
    · refine ⟨by simp [hm], ?_⟩
      simp only [lo_add, lo_crisp, hi_add, hi_crisp]
      linarith
    · refine ⟨by simp, ?_⟩
      simp only [add_zero, lo_crisp, hi_crisp]
      linarith
  · rintro ⟨hm, hsum⟩
    let δ := triangular (α.lo - a) 0 (α.hi - a)
      (by linarith [α.lo_le_mid]) (by linarith [α.mid_le_hi])
    refine ⟨δ, ?_, ext_coords (by simp [δ]) (by simp [δ, hm]) (by simp [δ])⟩
    by_cases h0 : 0 < α.hi - a
    · exact Or.inl ⟨by simp [δ], by simp only [lo_triangular, hi_triangular, δ]; linarith,
        by simp [δ, h0]⟩
    · right
      have hhi : α.hi ≤ a := by linarith [not_lt.mp h0]
      have hlo_ge : a ≤ α.lo := by linarith
      have hlo_le : α.lo ≤ a := by linarith [α.lo_le_mid]
      exact ext_coords (by simp [δ]; linarith) (by simp [δ]) (by simp [δ]; linarith)

/-- In a regular total order with $I_0 \subseteq P_\preceq$, every element of $\pi^{-1}(a)$
($a > 0$) with $a_1 + a_2 \ge 2a$ lies in $P_\preceq$. -/
theorem posFiber_ge_two_mul_subset_positiveSet
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hmm : IsMinMaxCompatible r)
    (hpos : zeroSymmSet ⊆ positiveSet r) {a : ℝ} (ha : 0 < a) :
    {α : TriangularFuzzy | α ∈ naturalProj ⁻¹' {a} ∧ 2 * a ≤ α.lo + α.hi} ⊆
      positiveSet r := by
  intro α hα
  rw [← posFiber_translate_eq a, Set.mem_image] at hα
  rcases hα with ⟨δ, hδ, rfl⟩
  have h0a : StrictPart r 0 (crisp a) := by
    have hr0a : r 0 (crisp a) := (isMinMaxCompatible_iff_klirYuanRel r).mp hmm 0 (crisp a)
      ⟨by simp [ha.le], by simp [ha.le], by simp [ha.le]⟩
    refine (Order.strictPart_iff).mpr ⟨hr0a, fun ha0 ↦ ?_⟩
    have heq : crisp a = 0 := antisymm_of r ha0 hr0a
    have hmid := congrArg mid heq
    simp only [mid_crisp, mid_zero] at hmid
    linarith
  have h0δ : r 0 δ := by
    rw [Set.mem_union, Set.mem_singleton_iff] at hδ
    rcases hδ with hδ | rfl
    · exact ((Order.strictPart_iff).mp
        (mem_positiveSet_iff.mp (zeroFiber_nonnegSum_subset_positiveSet hmm hpos hδ))).1
    · exact refl_of r 0
  have hadd : r (crisp a) (crisp a + δ) := by
    simpa only [zero_add, add_comm δ (crisp a)] using hr.add_compat (crisp a) h0δ
  exact mem_positiveSet_iff.mpr (Order.StrictPart.trans_rel h0a hadd)

private lemma strictPart_of_mid_eq_of_add_lt
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hwlt : IsWeakTrichotomy r)
    {α β : TriangularFuzzy} (hmid : α.mid = β.mid) (hlt : α.lo + α.hi < β.lo + β.hi) :
    StrictPart r α β := by
  let s := (β.lo + β.hi) - (α.lo + α.hi)
  have hs : 0 < s := sub_pos.mpr hlt
  let γ := triangular α.lo α.mid (α.hi + s) α.lo_le_mid (α.mid_le_hi.trans (by linarith))
  have hαγ : StrictPart r α γ := by
    have hrαγ : r α γ := (isMinMaxCompatible_iff_klirYuanRel r).mp hreg.minmax_compat α γ
      ⟨by simp [γ], by simp [γ], by simp only [hi_triangular, γ]; linarith⟩
    refine (Order.strictPart_iff).mpr ⟨hrαγ, fun hγα ↦ ?_⟩
    have hhi := congrArg hi (antisymm_of r hrαγ hγα)
    simp only [hi_triangular, γ] at hhi
    linarith
  have hγβ : γ ∈ nullifyingSet β := by
    rw [mem_nullifyingSet_iff]
    exact ⟨by simp [γ, hmid], by simp only [lo_triangular, hi_triangular, γ, s]; ring⟩
  have hne : nullifyingSet α ≠ nullifyingSet γ := by
    rw [ne_eq, nullifyingSet_eq_iff, mem_nullifyingSet_iff]
    simp only [lo_triangular, hi_triangular, γ]
    intro ⟨_, hsum⟩
    linarith
  have hβγ : β ∈ nullifyingSet γ := nullifyingSet_eq_iff.mp
    (nullifyingSet_eq_iff.mpr hγβ).symm
  exact (prop_PropriedadeReciproca hreg.arith_compat hwlt hne).2.1 hαγ β hβγ

/-- Coordinate-free fiber characterization of regular WLT orders along pairs with `α.mid = β.mid`
(`thm:OrdensCompativeisSobreAsFibras`). -/
theorem regular_wlt_rel_iff_of_mid_eq
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hwlt : IsWeakTrichotomy r)
    {α β : TriangularFuzzy} (hmid : α.mid = β.mid) :
    (zeroSymmSet ⊆ positiveSet r →
      (r α β ↔ α.lo + α.hi < β.lo + β.hi ∨
        (α.lo + α.hi = β.lo + β.hi ∧ α.hi ≤ β.hi))) ∧
    (Disjoint zeroSymmSet (positiveSet r) →
      (r α β ↔ α.lo + α.hi < β.lo + β.hi ∨
        (α.lo + α.hi = β.lo + β.hi ∧ α.lo ≤ β.lo))) := by
  have hlt_imp : α.lo + α.hi < β.lo + β.hi → StrictPart r α β :=
    strictPart_of_mid_eq_of_add_lt hreg hwlt hmid
  have hgt_imp : β.lo + β.hi < α.lo + α.hi → StrictPart r β α :=
    strictPart_of_mid_eq_of_add_lt hreg hwlt hmid.symm
  refine ⟨fun hpos ↦ ?_, fun hdisj ↦ ?_⟩
  · rcases lt_trichotomy (α.lo + α.hi) (β.lo + β.hi) with hlt | heq | hgt
    · exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ ((Order.strictPart_iff).mp (hlt_imp hlt)).1⟩
    · have hβ : β ∈ nullifyingSet α := mem_nullifyingSet_iff.mpr ⟨hmid.symm, heq.symm⟩
      have hord := ((th_OrdemNosAnuladores hreg.arith_compat
        (self_mem_nullifyingSet α) hβ).1 hpos)
      exact hord.trans ⟨fun h ↦ Or.inr ⟨heq, h⟩, fun h ↦ by rcases h with h | ⟨_, h⟩ <;> linarith⟩
    · have hst := hgt_imp hgt
      exact ⟨fun hr ↦ absurd hr ((Order.strictPart_iff).mp hst).2,
        fun h ↦ by rcases h with h | ⟨h, _⟩ <;> linarith⟩
  · rcases lt_trichotomy (α.lo + α.hi) (β.lo + β.hi) with hlt | heq | hgt
    · exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ ((Order.strictPart_iff).mp (hlt_imp hlt)).1⟩
    · have hβ : β ∈ nullifyingSet α := mem_nullifyingSet_iff.mpr ⟨hmid.symm, heq.symm⟩
      have hord := ((th_OrdemNosAnuladores hreg.arith_compat
        (self_mem_nullifyingSet α) hβ).2 hdisj).2
      exact hord.trans ⟨fun h ↦ Or.inr ⟨heq, h⟩, fun h ↦ by rcases h with h | ⟨_, h⟩ <;> linarith⟩
    · have hst := hgt_imp hgt
      exact ⟨fun hr ↦ absurd hr ((Order.strictPart_iff).mp hst).2,
        fun h ↦ by rcases h with h | ⟨h, _⟩ <;> linarith⟩

/-- Characterization of regular WLT orders on each fiber $\pi^{-1}(t)$ in coordinates
(`thm:OrdensCompativeisSobreAsFibras`). -/
theorem thm_OrdensCompativeisSobreAsFibras
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hreg : IsRegularOrder r) (hwlt : IsWeakTrichotomy r) (t : ℝ)
    {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : x₁ ≤ t) (hy₁ : t ≤ y₁) (hx₂ : x₂ ≤ t) (hy₂ : t ≤ y₂) :
    (zeroSymmSet ⊆ positiveSet r →
      (r (triangular x₁ t y₁ hx₁ hy₁) (triangular x₂ t y₂ hx₂ hy₂) ↔
        x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ y₁ ≤ y₂))) ∧
    (Disjoint zeroSymmSet (positiveSet r) →
      (r (triangular x₁ t y₁ hx₁ hy₁) (triangular x₂ t y₂ hx₂ hy₂) ↔
        x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ x₁ ≤ x₂))) := by
  have h := regular_wlt_rel_iff_of_mid_eq hreg hwlt
    (α := triangular x₁ t y₁ hx₁ hy₁) (β := triangular x₂ t y₂ hx₂ hy₂) (by simp)
  simpa only [lo_triangular, hi_triangular] using h

/-- Introduction theorem: fiber characterization for an arithmetic-compatible and
`MIN-MAX`-compatible total order satisfying WLT. -/
theorem thm_Intro_fiberCharacterization
    {r : TriangularFuzzy → TriangularFuzzy → Prop} [IsLinearOrder TriangularFuzzy r]
    (hr : IsArithmeticCompatible r) (hmm : IsMinMaxCompatible r) (hwlt : IsWeakTrichotomy r)
    (t : ℝ) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : x₁ ≤ t) (hy₁ : t ≤ y₁) (hx₂ : x₂ ≤ t) (hy₂ : t ≤ y₂) :
    (zeroSymmSet ⊆ positiveSet r →
      (r (triangular x₁ t y₁ hx₁ hy₁) (triangular x₂ t y₂ hx₂ hy₂) ↔
        x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ y₁ ≤ y₂))) ∧
    (Disjoint zeroSymmSet (positiveSet r) →
      (r (triangular x₁ t y₁ hx₁ hy₁) (triangular x₂ t y₂ hx₂ hy₂) ↔
        x₁ + y₁ < x₂ + y₂ ∨ (x₁ + y₁ = x₂ + y₂ ∧ x₁ ≤ x₂))) :=
  thm_OrdensCompativeisSobreAsFibras ⟨hr, hmm⟩ hwlt t hx₁ hy₁ hx₂ hy₂

end TriangularFuzzy

end

end Papers.arxiv_2504_21001
