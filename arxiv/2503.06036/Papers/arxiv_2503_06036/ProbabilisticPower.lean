module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyu Zhou, Qingguo Li, "Some Consistent
   Power Constructions", arXiv:2503.06036, https://arxiv.org/abs/2503.06036. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06036.ConsistentKegelSums
public import Papers.arxiv_2503_06036.ModifyMonad

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 5 (Part 6): Consistent Probabilistic Power Kegelspitze (`arXiv:2503.06036`)

This module formalizes the consistent probabilistic power kegelspitze `V^c_{≤ 1}(L)`
(`main.tex:759-921`) of Chengyu Zhou and Qingguo Li, *Some Consistent Power Constructions*:
- `V^c_{≤ 1}(L) = 𝒟_s(↓ η_L(L) ∩ V_s(L))` as a domain and sub o.b.d.algebra (`main.tex:761-784`);
- Corollaries 1–2 (`main.tex:786-802`) and the Formalization Note counterexample for the
  literal text omitting `↓` (`main.tex:787`);
- the Splitting-Lemma characterization of `↓ η_L(L) ∩ V_s(L)` (`main.tex:804-807`);
- the sub o.b.d.algebra closure characterization `V^c_{≤ 1}(L) = cl(η_L(L))` (`main.tex:835-841`);
- the Section 5 Main Theorem: `V^c_{≤ 1}` is the free construction from nonempty domains to
  consistent kegelspitzen `DCPO(𝕂, Ω)` (`main.tex:843-921`).

## Main definitions
- `Papers.arxiv_2503_06036.consistentProbBasis`,
  `Papers.arxiv_2503_06036.consistentProbCarrier`,
  `Papers.arxiv_2503_06036.ConsistentProbPower`: the consistent probabilistic power domain
  `V^c_{≤ 1}(L)`.
- `Papers.arxiv_2503_06036.consistentProbObda`,
  `Papers.arxiv_2503_06036.probUnitConsistent`: the consistent kegelspitze structure on
  `V^c_{≤ 1}(L)` and its unit `η^c_L : L → V^c_{≤ 1}(L)`.

## Main results
- `Papers.arxiv_2503_06036.subprobSimpleVal_le_dirac_iff`,
  `Papers.arxiv_2503_06036.mem_consistentProbBasis_iff`: Remark (`main.tex:804-807`).
- `Papers.arxiv_2503_06036.isSubObda_consistentProbCarrier`,
  `Papers.arxiv_2503_06036.isBasis_consistentProbPower`: Proposition (`main.tex:761-784`).
- `Papers.arxiv_2503_06036.consistentProbBasis_closed_bary`,
  `Papers.arxiv_2503_06036.consistentProbBasis_closed_smul`,
  `Papers.arxiv_2503_06036.dirac_not_closed_smul`: Corollary 1 (`main.tex:786-788`) and its
  Formalization Note counterexample.
- `Papers.arxiv_2503_06036.cofinal_bary_wayBelow_consistentProbBasis`,
  `Papers.arxiv_2503_06036.cofinal_smul_wayBelow_consistentProbBasis`: Corollary 2
  (`main.tex:790-802`).
- `Papers.arxiv_2503_06036.consistentProbCarrier_eq_subObdaClosure`: Proposition
  (`main.tex:835-841`).
- `Papers.arxiv_2503_06036.consistentProbPower_free`: Section 5 Main Theorem
  (`main.tex:843-921`).
-/

public section

namespace Papers.arxiv_2503_06036

open Set

universe u

private theorem isBasis_spec {α : Type*} [PartialOrder α] {B : Set α} (hB : IsBasis B) (x : α) :
    (wayBelowSet x ∩ B).Nonempty ∧
      DirectedOn (· ≤ ·) (wayBelowSet x ∩ B) ∧ IsLUB (wayBelowSet x ∩ B) x :=
  isBasis_cofinal_directed_isLUB hB Subset.rfl fun b hb ↦ ⟨b, hb, le_rfl⟩

/-! ### 1. Carrier, Splitting Characterization, and Domain Structure (`main.tex:761-807`) -/

/-- The basis `B^c = ↓ η_L(L) ∩ V_s(L)` of simple valuations bounded by some Dirac valuation
(`main.tex:762`). -/
@[expose] def consistentProbBasis (L : Type u) [PartialOrder L] [IsDomain L] :
    Set (SubprobValuation L) :=
  { σ | IsSimpleValuation σ ∧ ∃ y : L, σ ≤ subprobDirac y }

/-- The carrier `V^c_{≤ 1}(L) = 𝒟_s(↓ η_L(L) ∩ V_s(L))` (`main.tex:762`). -/
@[expose] def consistentProbCarrier (L : Type u) [PartialOrder L] [IsDomain L] :
    Set (SubprobValuation L) :=
  dirSupImage (consistentProbBasis L)

/-- The consistent probabilistic power domain `V^c_{≤ 1}(L)` (`main.tex:762`). -/
abbrev ConsistentProbPower (L : Type u) [PartialOrder L] [IsDomain L] : Type u :=
  consistentProbCarrier L

section ConsistentProbPowerCore

variable {L : Type u} [PartialOrder L] [IsDomain L]

/-- Remark (`main.tex:804-807`, part 1): a positive-weight simple valuation `∑ r_i δ_{x_i}` lies
below `δ_y` iff `x_i ≤ y` for every `i`. -/
theorem subprobSimpleVal_le_dirac_iff {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hsum : ∑ i, r i ≤ 1) {x : Fin n → L} {y : L} :
    subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x ≤ subprobDirac y ↔
      ∀ i, x i ≤ y := by
  classical
  constructor
  · intro hle i
    have hdir : subprobDirac y =
        subprobSimpleVal Finset.univ (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
          (by simp) (fun _ ↦ y) := by
      apply Subtype.ext; apply DFunLike.ext; intro U
      rw [subprobSimpleVal_apply]; simp [subprobDirac_apply]
    rw [hdir] at hle
    obtain ⟨t, _, hrow, _, hsupp⟩ :=
      (splitting_lemma (fun k ↦ le_of_lt (hr k)) (fun _ : Fin 1 ↦ zero_le_one)
        hsum (by simp)).mp hle
    have hti : t i 0 = r i := by simpa using hrow i
    exact hsupp i 0 (hti ▸ ne_of_gt (hr i))
  · intro hy U
    change (subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x).1 U ≤
      (subprobDirac y).1 U
    rw [subprobSimpleVal_apply_ofReal, subprobDirac_apply]
    by_cases hyU : y ∈ U
    · simp only [hyU, ↓reduceIte]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ∈ U), r i ≤ ∑ i : Fin n, r i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ ↦ le_of_lt (hr i))
      exact (ENNReal.ofReal_le_ofReal (h1.trans hsum)).trans (by simp)
    · simp only [hyU, ↓reduceIte]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ x i ∈ U) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hxi; exact hyU (U.isUpper (hy i) hxi)
      simp [hfilt]

/-- Remark (`main.tex:804-807`, part 2): `↓ η_L(L) ∩ V_s(L)` consists precisely of simple
valuations with positive weights summing to `≤ 1` whose support has an upper bound in `L`. -/
theorem mem_consistentProbBasis_iff {σ : SubprobValuation L} :
    σ ∈ consistentProbBasis L ↔
      ∃ (n : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hsum : ∑ i, r i ≤ 1) (x : Fin n → L),
        σ = subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x ∧
        ∃ y : L, ∀ i, x i ≤ y := by
  constructor
  · rintro ⟨⟨n, r, hr, hsum, x, rfl⟩, y, hle⟩
    exact ⟨n, r, hr, hsum, x, rfl, y, (subprobSimpleVal_le_dirac_iff hr hsum).mp hle⟩
  · rintro ⟨n, r, hr, hsum, x, rfl, y, hy⟩
    exact ⟨⟨n, r, hr, hsum, x, rfl⟩, y, (subprobSimpleVal_le_dirac_iff hr hsum).mpr hy⟩

/-- Every simple valuation way-below an element `μ ∈ V^c_{≤ 1}(L)` belongs to `B^c`
(`main.tex:766-768`). -/
theorem wayBelow_simple_mem_consistentProbBasis {μ σ : SubprobValuation L}
    (hμ : μ ∈ consistentProbCarrier L) (hσ : IsSimpleValuation σ) (hwb : WayBelow σ μ) :
    σ ∈ consistentProbBasis L := by
  rcases hμ with ⟨D, hDsub, hDne, hDdir, hDlub⟩
  obtain ⟨d, hd, hσd⟩ := hwb hDne hDdir hDlub le_rfl
  obtain ⟨_, y, hdy⟩ := hDsub hd
  exact ⟨hσ, y, hσd.trans hdy⟩

/-- `V^c_{≤ 1}(L)` is closed under directed suprema in `𝒱_{≤ 1}(L)` (`main.tex:769-771`). -/
theorem dirSupClosed_consistentProbCarrier :
    DirSupClosed (consistentProbCarrier L) := by
  intro A hAsub hAne hAdir ν hAlub
  let U : Set (SubprobValuation L) := ⋃ μ ∈ A, wayBelowSet μ ∩ { σ | IsSimpleValuation σ }
  have hUsub : U ⊆ consistentProbBasis L := by
    intro σ hσ
    rcases mem_iUnion₂.mp hσ with ⟨μ, hμA, hwb, hsimp⟩
    exact wayBelow_simple_mem_consistentProbBasis (hAsub hμA) hsimp hwb
  have hUne : U.Nonempty := by
    obtain ⟨μ, hμA⟩ := hAne
    obtain ⟨σ, hσ⟩ := (isBasis_spec (isBasis_simpleValuations (L := L)) μ).1
    exact ⟨σ, mem_biUnion hμA hσ⟩
  have hUdir : DirectedOn (· ≤ ·) U := by
    intro σ₁ h₁ σ₂ h₂
    rcases mem_iUnion₂.mp h₁ with ⟨μ₁, hμ₁A, hwb₁, hs₁⟩
    rcases mem_iUnion₂.mp h₂ with ⟨μ₂, hμ₂A, hwb₂, hs₂⟩
    obtain ⟨μ₃, hμ₃A, h₁₃, h₂₃⟩ := hAdir μ₁ hμ₁A μ₂ hμ₂A
    obtain ⟨σ₃, hσ₃, hle₁, hle₂⟩ := consistent_transfer_to_basis isBasis_simpleValuations h₁₃ h₂₃
      ⟨hwb₁, hs₁⟩ ⟨hwb₂, hs₂⟩
    exact ⟨σ₃, mem_biUnion hμ₃A hσ₃, hle₁, hle₂⟩
  have hUlub : IsLUB U ν := by
    refine ⟨?_, ?_⟩
    · intro σ hσ
      rcases mem_iUnion₂.mp hσ with ⟨μ, hμA, hwb, _⟩
      exact hwb.le.trans (hAlub.1 hμA)
    · intro w hw
      refine hAlub.2 fun μ hμA ↦ (isBasis_spec isBasis_simpleValuations μ).2.2.2 fun σ hσ ↦ ?_
      exact hw (mem_biUnion hμA hσ)
  exact ⟨U, hUsub, hUne, hUdir, hUlub⟩

/-- `V^c_{≤ 1}(L)` is a dcpo (`main.tex:771`). -/
instance instIsDcpoConsistentProbPower : IsDcpo (ConsistentProbPower L) :=
  isDcpo_subtype_of_dirSupClosed dirSupClosed_consistentProbCarrier

/-- `B^c` viewed inside `V^c_{≤ 1}(L)` is a basis of `V^c_{≤ 1}(L)` (`main.tex:771`). -/
theorem isBasis_consistentProbPower :
    IsBasis ({ x : ConsistentProbPower L | x.1 ∈ consistentProbBasis L }) := by
  refine isBasis_of_directed_subsets
    (fun μ : ConsistentProbPower L ↦
      { x : ConsistentProbPower L | WayBelow x.1 μ.1 ∧ IsSimpleValuation x.1 }) ?_ ?_ ?_ ?_
  · rintro μ x ⟨hwb, hsimp⟩
    refine ⟨?_, wayBelow_simple_mem_consistentProbBasis μ.2 hsimp hwb⟩
    intro D u hDne hDdir hDu hμu
    have hDlub' : IsLUB (Subtype.val '' D) u.1 :=
      scottContinuous_subtype_val_of_dirSupClosed dirSupClosed_consistentProbCarrier
        hDne hDdir hDu
    obtain ⟨_, ⟨d, hd, rfl⟩, hxd⟩ := hwb (hDne.image _)
      (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h)) hDlub' hμu
    exact ⟨d, hd, hxd⟩
  · intro μ
    obtain ⟨σ, hwb, hsimp⟩ := (isBasis_spec isBasis_simpleValuations μ.1).1
    have hmem : σ ∈ consistentProbCarrier L :=
      subset_dirSupImage _ (wayBelow_simple_mem_consistentProbBasis μ.2 hsimp hwb)
    exact ⟨⟨σ, hmem⟩, hwb, hsimp⟩
  · intro μ x ⟨hxwb, hxsimp⟩ y ⟨hywb, hysimp⟩
    obtain ⟨σ, ⟨hσwb, hσsimp⟩, hxσ, hyσ⟩ :=
      (isBasis_spec isBasis_simpleValuations μ.1).2.1 x.1 ⟨hxwb, hxsimp⟩ y.1 ⟨hywb, hysimp⟩
    have hmem : σ ∈ consistentProbCarrier L :=
      subset_dirSupImage _ (wayBelow_simple_mem_consistentProbBasis μ.2 hσsimp hσwb)
    exact ⟨⟨σ, hmem⟩, ⟨hσwb, hσsimp⟩, hxσ, hyσ⟩
  · intro μ
    refine ⟨fun x hx ↦ hx.1.le, fun u hu ↦ ?_⟩
    exact (isBasis_spec isBasis_simpleValuations μ.1).2.2.2 fun σ ⟨hwb, hsimp⟩ ↦
      hu (a := ⟨σ, subset_dirSupImage _ (wayBelow_simple_mem_consistentProbBasis μ.2 hsimp hwb)⟩)
        ⟨hwb, hsimp⟩

/-- `V^c_{≤ 1}(L)` is a domain (`main.tex:771`). -/
instance instIsDomainConsistentProbPower : IsDomain (ConsistentProbPower L) where
  toIsDcpo := inferInstance
  toIsContinuousPoset :=
    isContinuousPoset_iff_exists_basis.mpr ⟨_, isBasis_consistentProbPower⟩

/-- For `σ ∈ B^c` and `μ ∈ V^c_{≤ 1}(L)`, `WayBelow` inside `V^c_{≤ 1}(L)` agrees with `WayBelow`
in `𝒱_{≤ 1}(L)`. -/
theorem wayBelow_consistentProbPower_iff {σ : ConsistentProbPower L}
    (_hσ : σ.1 ∈ consistentProbBasis L) (μ : ConsistentProbPower L) :
    WayBelow σ μ ↔ WayBelow σ.1 μ.1 := by
  constructor
  · intro hwb
    let D : Set (ConsistentProbPower L) :=
      { x | WayBelow x.1 μ.1 ∧ IsSimpleValuation x.1 }
    have hDne : D.Nonempty := by
      obtain ⟨τ, hτwb, hτs⟩ := (isBasis_spec isBasis_simpleValuations μ.1).1
      exact ⟨⟨τ, subset_dirSupImage _ (wayBelow_simple_mem_consistentProbBasis μ.2 hτs hτwb)⟩,
        hτwb, hτs⟩
    have hDdir : DirectedOn (· ≤ ·) D := by
      intro x hx y hy
      obtain ⟨τ, ⟨hτwb, hτs⟩, hxτ, hyτ⟩ :=
        (isBasis_spec isBasis_simpleValuations μ.1).2.1 x.1 hx y.1 hy
      exact ⟨⟨τ, subset_dirSupImage _ (wayBelow_simple_mem_consistentProbBasis μ.2 hτs hτwb)⟩,
        ⟨hτwb, hτs⟩, hxτ, hyτ⟩
    have hDlub : IsLUB D μ :=
      ⟨fun x hx ↦ hx.1.le, fun u hu ↦
        (isBasis_spec isBasis_simpleValuations μ.1).2.2.2 fun τ ⟨hτwb, hτs⟩ ↦
          hu (a := ⟨τ, subset_dirSupImage _
            (wayBelow_simple_mem_consistentProbBasis μ.2 hτs hτwb)⟩) ⟨hτwb, hτs⟩⟩
    obtain ⟨x, hxD, hσx⟩ := hwb hDne hDdir hDlub le_rfl
    exact WayBelow.le_trans hσx hxD.1
  · intro hwb D u hDne hDdir hDu hμu
    have hDlub' : IsLUB (Subtype.val '' D) u.1 :=
      scottContinuous_subtype_val_of_dirSupClosed dirSupClosed_consistentProbCarrier
        hDne hDdir hDu
    obtain ⟨_, ⟨d, hd, rfl⟩, hσd⟩ := hwb (hDne.image _)
      (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h)) hDlub' hμu
    exact ⟨d, hd, hσd⟩

/-- Helper: `subprobBary r σ₁ σ₂ ≤ subprobDirac y` whenever `σ₁, σ₂ ≤ subprobDirac y`. -/
private theorem subprobBary_le_dirac {r : unitInterval} {σ₁ σ₂ : SubprobValuation L} {y : L}
    (h₁ : σ₁ ≤ subprobDirac y) (h₂ : σ₂ ≤ subprobDirac y) :
    subprobBary r σ₁ σ₂ ≤ subprobDirac y := by
  have heq : subprobBary r (subprobDirac y) (subprobDirac y) = subprobDirac y := by
    rw [← tBary_subprobValuation]
    exact tBary_id (subprobValuationAlgebra L) r (subprobDirac y)
  rw [← heq]
  exact (subprobBary_scottContinuous r).monotone (show (σ₁, σ₂) ≤ (subprobDirac y, subprobDirac y)
    from ⟨h₁, h₂⟩)

/-- Helper: `subprobSMul r σ ≤ subprobDirac y` whenever `σ ≤ subprobDirac y`. -/
private theorem subprobSMul_le_dirac {r : unitInterval} {σ : SubprobValuation L} {y : L}
    (h : σ ≤ subprobDirac y) : subprobSMul r σ ≤ subprobDirac y := by
  intro U
  change (subprobSMul r σ).1 U ≤ (subprobDirac y).1 U
  rw [subprobSMul_apply]
  have h1 : ENNReal.ofReal r.1 ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal r.2.2
  calc ENNReal.ofReal r.1 * σ.1 U ≤ 1 * (subprobDirac y).1 U := mul_le_mul' h1 (h U)
    _ = (subprobDirac y).1 U := one_mul _

/-- Proposition (`main.tex:761-784`): for any nonempty domain `L`, `V^c_{≤ 1}(L)` is a sub
o.b.d.algebra of `𝒱_{≤ 1}(L)` with respect to `(𝕂, Ω)`. -/
theorem isSubObda_consistentProbCarrier [Nonempty L] :
    IsSubObda ((subprobValuationAlgebra L).toObda kegelOrderBoundSystem)
      (consistentProbCarrier L) := by
  refine ⟨dirSupClosed_consistentProbCarrier, ?_, ?_⟩
  · intro f x hx
    cases f with
    | zero =>
      obtain ⟨a⟩ := ‹Nonempty L›
      have h0 : ((subprobValuationAlgebra L).toObda kegelOrderBoundSystem).op0 .zero
          (Subtype.val ∘ x) trivial = subprobZero := by
        have hfun : (Subtype.val ∘ x) = Fin.elim0 := funext fun k ↦ k.elim0
        change (subprobValuationAlgebra L).op0 .zero (Subtype.val ∘ x) = subprobZero
        rw [hfun]; exact tZero_subprobValuation
      rw [h0]
      exact subset_dirSupImage _ ⟨isSimpleValuation_zero, a,
        tZero_subprobValuation (L := L) ▸ tZero_le (subprobValuationAlgebra L) (subprobDirac a)⟩
    | bary r =>
      rcases hx with ⟨μ₃, h₁₃, h₂₃⟩
      let μ₁ := (x 0).1
      let μ₂ := (x 1).1
      have hval : ((subprobValuationAlgebra L).toObda kegelOrderBoundSystem).op0 (.bary r)
          (Subtype.val ∘ x) ⟨μ₃.1, h₁₃, h₂₃⟩ = subprobBary r μ₁ μ₂ := by
        have hfun : (Subtype.val ∘ x) = fun k : Fin 2 ↦ if k.1 = 0 then μ₁ else μ₂ := by
          ext k; fin_cases k <;> rfl
        change (subprobValuationAlgebra L).op0 (.bary r) (Subtype.val ∘ x) = subprobBary r μ₁ μ₂
        rw [hfun]; exact tBary_subprobValuation r μ₁ μ₂
      rw [hval]
      let B₁ := wayBelowSet μ₁ ∩ { σ | IsSimpleValuation σ }
      let B₂ := wayBelowSet μ₂ ∩ { σ | IsSimpleValuation σ }
      obtain ⟨hB₁ne, hB₁dir, hB₁lub⟩ := isBasis_spec isBasis_simpleValuations μ₁
      obtain ⟨hB₂ne, hB₂dir, hB₂lub⟩ := isBasis_spec isBasis_simpleValuations μ₂
      have hprod_ne : (B₁ ×ˢ B₂).Nonempty := hB₁ne.prod hB₂ne
      have hprod_dir : DirectedOn (· ≤ ·) (B₁ ×ˢ B₂) := by
        rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩
        obtain ⟨a₃, ha₃, ha13, ha23⟩ := hB₁dir a₁ ha₁ a₂ ha₂
        obtain ⟨b₃, hb₃, hb13, hb23⟩ := hB₂dir b₁ hb₁ b₂ hb₂
        exact ⟨(a₃, b₃), ⟨ha₃, hb₃⟩, ⟨ha13, hb13⟩, ⟨ha23, hb23⟩⟩
      have hprod_lub : IsLUB (B₁ ×ˢ B₂) (μ₁, μ₂) :=
        ⟨by rintro ⟨a, b⟩ ⟨ha, hb⟩; exact ⟨hB₁lub.1 ha, hB₂lub.1 hb⟩,
         fun ⟨u, v⟩ huv ↦
           ⟨hB₁lub.2 fun a ha ↦ (huv (a := (a, hB₂ne.some)) ⟨ha, hB₂ne.some_mem⟩).1,
            hB₂lub.2 fun b hb ↦ (huv (a := (hB₁ne.some, b)) ⟨hB₁ne.some_mem, hb⟩).2⟩⟩
      have hSsub : (fun p : SubprobValuation L × SubprobValuation L ↦ subprobBary r p.1 p.2) ''
          (B₁ ×ˢ B₂) ⊆ consistentProbBasis L := by
        rintro _ ⟨⟨σ₁, σ₂⟩, ⟨hσ₁, hσ₂⟩, rfl⟩
        obtain ⟨σ₃, ⟨hσ₃wb, hσ₃s⟩, h13', h23'⟩ :=
          consistent_transfer_to_basis isBasis_simpleValuations h₁₃ h₂₃ hσ₁ hσ₂
        obtain ⟨_, y, hσ₃y⟩ := wayBelow_simple_mem_consistentProbBasis μ₃.2 hσ₃s hσ₃wb
        exact ⟨isSimpleValuation_bary hσ₁.2 hσ₂.2 r, y,
          subprobBary_le_dirac (h13'.trans hσ₃y) (h23'.trans hσ₃y)⟩
      have hSlub := subprobBary_scottContinuous r hprod_ne hprod_dir hprod_lub
      exact ⟨_, hSsub, hprod_ne.image _,
        directedOn_image.mpr
          (hprod_dir.mono fun _ _ h ↦ (subprobBary_scottContinuous r).monotone h),
        hSlub⟩
  · intro g x
    cases g
    let r : unitInterval := x.param ⟨0, by decide⟩ () rfl
    let μ : ConsistentProbPower L := x.carrier ⟨1, by decide⟩ rfl
    have hval : ((subprobValuationAlgebra L).toObda kegelOrderBoundSystem).op1 .smul
        (x.map Subtype.val) = subprobSMul r μ.1 := by
      have hinp : x.map Subtype.val = kegelSmulInput r μ.1 :=
        kegelSmulInput_map Subtype.val x
      change (subprobValuationAlgebra L).op1 .smul (x.map Subtype.val) = subprobSMul r μ.1
      rw [hinp]; exact tSMul_subprobValuation r μ.1
    rw [hval]
    let Bμ := wayBelowSet μ.1 ∩ { σ | IsSimpleValuation σ }
    obtain ⟨hBne, hBdir, hBlub⟩ := isBasis_spec isBasis_simpleValuations μ.1
    have hSsub : (subprobSMul r) '' Bμ ⊆ consistentProbBasis L := by
      rintro _ ⟨σ, ⟨hσwb, hσs⟩, rfl⟩
      obtain ⟨_, y, hσy⟩ := wayBelow_simple_mem_consistentProbBasis μ.2 hσs hσwb
      exact ⟨isSimpleValuation_smul hσs r, y, subprobSMul_le_dirac hσy⟩
    have hpair_lub : IsLUB ((fun σ ↦ (r, σ)) '' Bμ) (r, μ.1) :=
      ⟨by rintro _ ⟨σ, hσ, rfl⟩; exact ⟨le_rfl, hBlub.1 hσ⟩,
       fun ⟨s, w⟩ hsw ↦
         ⟨(hsw ⟨hBne.some, hBne.some_mem, rfl⟩).1,
          hBlub.2 fun σ hσ ↦ (hsw ⟨σ, hσ, rfl⟩).2⟩⟩
    have hSlub : IsLUB ((subprobSMul r) '' Bμ) (subprobSMul r μ.1) := by
      have hsc := subprobSMul_scottContinuous (L := L) (hBne.image _)
        (directedOn_image.mpr (hBdir.mono fun _ _ h ↦ ⟨le_rfl, h⟩)) hpair_lub
      simpa only [image_image] using hsc
    have hmono : Monotone (subprobSMul (L := L) r) :=
      fun a b hab ↦ subprobSMul_scottContinuous.monotone (show (r, a) ≤ (r, b) from ⟨le_rfl, hab⟩)
    exact ⟨_, hSsub, hBne.image _,
      directedOn_image.mpr (hBdir.mono fun _ _ h ↦ hmono h), hSlub⟩

end ConsistentProbPowerCore

/-- The consistent kegelspitze structure on `V^c_{≤ 1}(L)` (`main.tex:763`). -/
@[expose] noncomputable def consistentProbObda (L : Type u) [PartialOrder L] [IsDomain L]
    [Nonempty L] : ConsistentKegelspitze (ConsistentProbPower L) :=
  subObda ((subprobValuationAlgebra L).toObda kegelOrderBoundSystem)
    isSubObda_consistentProbCarrier

section ConsistentProbPowerCorollaries

variable {L : Type u} [PartialOrder L] [IsDomain L]

/-- The unit `η^c_L : L → V^c_{≤ 1}(L)` (`main.tex:844`). -/
@[expose] noncomputable def probUnitConsistent (x : L) : ConsistentProbPower L :=
  ⟨subprobDirac x, subset_dirSupImage _ ⟨isSimpleValuation_dirac x, x, le_rfl⟩⟩

/-- `η^c_L` is Scott continuous. -/
theorem probUnitConsistent_scottContinuous :
    ScottContinuous (probUnitConsistent (L := L)) :=
  scottContinuous_codRestrict_of_dirSupClosed subprobDirac_scottContinuous _

/-! ### 2. Corollaries 1–2 and Formalization Note Counterexample (`main.tex:786-802`) -/

/-- Corollary 1 (part 1, `main.tex:786-788`, repaired for `B^c = ↓ η_L(L) ∩ V_s(L)`): the basis
`B^c` is closed under consistent convex combination `+_r`. -/
theorem consistentProbBasis_closed_bary (r : unitInterval) {σ₁ σ₂ : SubprobValuation L}
    (h₁ : σ₁ ∈ consistentProbBasis L) (h₂ : σ₂ ∈ consistentProbBasis L)
    (hb : ∃ σ₃ ∈ consistentProbBasis L, σ₁ ≤ σ₃ ∧ σ₂ ≤ σ₃) :
    subprobBary r σ₁ σ₂ ∈ consistentProbBasis L := by
  obtain ⟨σ₃, ⟨_, y, hσ₃y⟩, h₁₃, h₂₃⟩ := hb
  exact ⟨isSimpleValuation_bary h₁.1 h₂.1 r, y,
    subprobBary_le_dirac (h₁₃.trans hσ₃y) (h₂₃.trans hσ₃y)⟩

/-- Corollary 1 (part 2, `main.tex:786-788`, repaired for `B^c = ↓ η_L(L) ∩ V_s(L)`): the basis
`B^c` is closed under scalar multiplication. -/
theorem consistentProbBasis_closed_smul (r : unitInterval) {σ : SubprobValuation L}
    (h : σ ∈ consistentProbBasis L) : subprobSMul r σ ∈ consistentProbBasis L := by
  obtain ⟨hsimp, y, hσy⟩ := h
  exact ⟨isSimpleValuation_smul hsimp r, y, subprobSMul_le_dirac hσy⟩

/-- Formalization Note (`main.tex:787`): omitting the downward-closure symbol `↓` in
`η_L(L) ∩ V_s(L)` makes Corollary 1 false for every nonempty domain `L`, because
`(1/2) • δ_a ∉ η_L(L)`. -/
theorem dirac_not_closed_smul [Nonempty L] :
    ∃ (r : unitInterval) (a : L), subprobSMul r (subprobDirac a) ∉ range (subprobDirac (L := L)) :=
  by
  obtain ⟨a⟩ := ‹Nonempty L›
  refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, a, ?_⟩
  rintro ⟨b, hb⟩
  classical
  have htop := congrArg (fun μ : SubprobValuation L ↦ μ.1 (⊤ : ScottOpen L)) hb
  rw [subprobSMul_apply, subprobDirac_apply, subprobDirac_apply] at htop
  have ha : a ∈ (⊤ : ScottOpen L) := trivial
  have hb' : b ∈ (⊤ : ScottOpen L) := trivial
  simp only [ha, hb', ↓reduceIte, mul_one] at htop
  have hreal := congrArg ENNReal.toReal htop
  norm_num at hreal

/-- Corollary 2 (part 1, `main.tex:790-796`, repaired for `B^c = ↓ η_L(L) ∩ V_s(L)`): for
consistent `μ₁, μ₂ ≤ μ₃` in `V^c_{≤ 1}(L)`, `{ r v₁ + (1 - r) v₂ | vᵢ ∈ ↡ μᵢ ∩ B^c }` is a
nonempty directed subset of `↡ (r μ₁ + (1 - r) μ₂) ∩ B^c` that is cofinal in
`↡ (r μ₁ + (1 - r) μ₂)`. -/
theorem cofinal_bary_wayBelow_consistentProbBasis (r : unitInterval)
    {μ₁ μ₂ μ₃ : ConsistentProbPower L} (h₁₃ : μ₁ ≤ μ₃) (h₂₃ : μ₂ ≤ μ₃) :
    let S : Set (SubprobValuation L) :=
      { σ | ∃ v₁ ∈ wayBelowSet μ₁.1 ∩ consistentProbBasis L,
            ∃ v₂ ∈ wayBelowSet μ₂.1 ∩ consistentProbBasis L,
            σ = subprobBary r v₁ v₂ }
    S.Nonempty ∧ DirectedOn (· ≤ ·) S ∧
      (S ⊆ wayBelowSet (subprobBary r μ₁.1 μ₂.1) ∩ consistentProbBasis L) ∧
      (∀ w : SubprobValuation L, WayBelow w (subprobBary r μ₁.1 μ₂.1) → ∃ σ ∈ S, w ≤ σ) := by
  intro S
  have hEq₁ : wayBelowSet μ₁.1 ∩ consistentProbBasis L =
      wayBelowSet μ₁.1 ∩ { σ | IsSimpleValuation σ } := by
    ext σ; exact ⟨fun ⟨hwb, h⟩ ↦ ⟨hwb, h.1⟩,
      fun ⟨hwb, hs⟩ ↦ ⟨hwb, wayBelow_simple_mem_consistentProbBasis μ₁.2 hs hwb⟩⟩
  have hEq₂ : wayBelowSet μ₂.1 ∩ consistentProbBasis L =
      wayBelowSet μ₂.1 ∩ { σ | IsSimpleValuation σ } := by
    ext σ; exact ⟨fun ⟨hwb, h⟩ ↦ ⟨hwb, h.1⟩,
      fun ⟨hwb, hs⟩ ↦ ⟨hwb, wayBelow_simple_mem_consistentProbBasis μ₂.2 hs hwb⟩⟩
  obtain ⟨h1ne, h1dir, h1lub⟩ := isBasis_spec isBasis_simpleValuations μ₁.1
  obtain ⟨h2ne, h2dir, h2lub⟩ := isBasis_spec isBasis_simpleValuations μ₂.1
  rw [← hEq₁] at h1ne h1dir h1lub
  rw [← hEq₂] at h2ne h2dir h2lub
  have hSne : S.Nonempty := by
    obtain ⟨v₁, hv₁⟩ := h1ne; obtain ⟨v₂, hv₂⟩ := h2ne
    exact ⟨subprobBary r v₁ v₂, v₁, hv₁, v₂, hv₂, rfl⟩
  have hSdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    obtain ⟨a₃, ha₃, ha13, ha23⟩ := h1dir a₁ ha₁ a₂ ha₂
    obtain ⟨b₃, hb₃, hb13, hb23⟩ := h2dir b₁ hb₁ b₂ hb₂
    exact ⟨subprobBary r a₃ b₃, ⟨a₃, ha₃, b₃, hb₃, rfl⟩,
      (subprobBary_scottContinuous r).monotone (show (a₁, b₁) ≤ (a₃, b₃) from ⟨ha13, hb13⟩),
      (subprobBary_scottContinuous r).monotone (show (a₂, b₂) ≤ (a₃, b₃) from ⟨ha23, hb23⟩)⟩
  have hSsub : S ⊆ wayBelowSet (subprobBary r μ₁.1 μ₂.1) ∩ consistentProbBasis L := by
    rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    refine ⟨wayBelow_subprobBary r hv₁.1 hv₂.1, ?_⟩
    obtain ⟨σ₃, ⟨hσ₃wb, hσ₃s⟩, h13', h23'⟩ :=
      consistent_transfer_to_basis isBasis_simpleValuations h₁₃ h₂₃
        ⟨hv₁.1, hv₁.2.1⟩ ⟨hv₂.1, hv₂.2.1⟩
    obtain ⟨_, y, hσ₃y⟩ := wayBelow_simple_mem_consistentProbBasis μ₃.2 hσ₃s hσ₃wb
    exact ⟨isSimpleValuation_bary hv₁.2.1 hv₂.2.1 r, y,
      subprobBary_le_dirac (h13'.trans hσ₃y) (h23'.trans hσ₃y)⟩
  have hSlub : IsLUB S (subprobBary r μ₁.1 μ₂.1) := by
    let B₁ := wayBelowSet μ₁.1 ∩ consistentProbBasis L
    let B₂ := wayBelowSet μ₂.1 ∩ consistentProbBasis L
    have hprod_lub : IsLUB (B₁ ×ˢ B₂) (μ₁.1, μ₂.1) :=
      ⟨by rintro ⟨a, b⟩ ⟨ha, hb⟩; exact ⟨h1lub.1 ha, h2lub.1 hb⟩,
       fun ⟨u, v⟩ huv ↦
         ⟨h1lub.2 fun a ha ↦ (huv (a := (a, h2ne.some)) ⟨ha, h2ne.some_mem⟩).1,
          h2lub.2 fun b hb ↦ (huv (a := (h1ne.some, b)) ⟨h1ne.some_mem, hb⟩).2⟩⟩
    have hprod_dir : DirectedOn (· ≤ ·) (B₁ ×ˢ B₂) := by
      rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩
      obtain ⟨a₃, ha₃, ha13, ha23⟩ := h1dir a₁ ha₁ a₂ ha₂
      obtain ⟨b₃, hb₃, hb13, hb23⟩ := h2dir b₁ hb₁ b₂ hb₂
      exact ⟨(a₃, b₃), ⟨ha₃, hb₃⟩, ⟨ha13, hb13⟩, ⟨ha23, hb23⟩⟩
    have hsc := subprobBary_scottContinuous r (h1ne.prod h2ne) hprod_dir hprod_lub
    convert hsc using 1
    ext σ; constructor
    · rintro ⟨v₁, hv₁, v₂, hv₂, rfl⟩; exact ⟨(v₁, v₂), ⟨hv₁, hv₂⟩, rfl⟩
    · rintro ⟨⟨v₁, v₂⟩, ⟨hv₁, hv₂⟩, rfl⟩; exact ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  refine ⟨hSne, hSdir, hSsub, fun w hw ↦ hw hSne hSdir hSlub le_rfl⟩

/-- Corollary 2 (part 2, `main.tex:797-802`, repaired for `B^c = ↓ η_L(L) ∩ V_s(L)`): for any
`μ ∈ V^c_{≤ 1}(L)` and `r ∈ [0, 1]`, `{ r v | v ∈ ↡ μ ∩ B^c }` is a nonempty directed subset of
`↡ (r μ) ∩ B^c` that is cofinal in `↡ (r μ)`. -/
theorem cofinal_smul_wayBelow_consistentProbBasis (r : unitInterval) (μ : ConsistentProbPower L) :
    let S : Set (SubprobValuation L) :=
      (subprobSMul r) '' (wayBelowSet μ.1 ∩ consistentProbBasis L)
    S.Nonempty ∧ DirectedOn (· ≤ ·) S ∧
      (S ⊆ wayBelowSet (subprobSMul r μ.1) ∩ consistentProbBasis L) ∧
      (∀ w : SubprobValuation L, WayBelow w (subprobSMul r μ.1) → ∃ σ ∈ S, w ≤ σ) := by
  intro S
  have hEq : wayBelowSet μ.1 ∩ consistentProbBasis L =
      wayBelowSet μ.1 ∩ { σ | IsSimpleValuation σ } := by
    ext σ; exact ⟨fun ⟨hwb, h⟩ ↦ ⟨hwb, h.1⟩,
      fun ⟨hwb, hs⟩ ↦ ⟨hwb, wayBelow_simple_mem_consistentProbBasis μ.2 hs hwb⟩⟩
  obtain ⟨hne, hdir, hlub⟩ := isBasis_spec isBasis_simpleValuations μ.1
  rw [← hEq] at hne hdir hlub
  have hmono : Monotone (subprobSMul (L := L) r) :=
    fun a b hab ↦ subprobSMul_scottContinuous.monotone (show (r, a) ≤ (r, b) from ⟨le_rfl, hab⟩)
  have hSne : S.Nonempty := hne.image _
  have hSdir : DirectedOn (· ≤ ·) S := directedOn_image.mpr (hdir.mono fun _ _ h ↦ hmono h)
  have hSsub : S ⊆ wayBelowSet (subprobSMul r μ.1) ∩ consistentProbBasis L := by
    rintro _ ⟨v, ⟨hvwb, hvB⟩, rfl⟩
    exact ⟨wayBelow_subprobSMul r hvwb, consistentProbBasis_closed_smul r hvB⟩
  have hSlub : IsLUB S (subprobSMul r μ.1) := by
    have hpair_lub : IsLUB ((fun σ ↦ (r, σ)) '' (wayBelowSet μ.1 ∩ consistentProbBasis L))
        (r, μ.1) :=
      ⟨by rintro _ ⟨σ, hσ, rfl⟩; exact ⟨le_rfl, hlub.1 hσ⟩,
       fun ⟨s, w⟩ hsw ↦
         ⟨(hsw ⟨hne.some, hne.some_mem, rfl⟩).1,
          hlub.2 fun σ hσ ↦ (hsw ⟨σ, hσ, rfl⟩).2⟩⟩
    have hsc := subprobSMul_scottContinuous (L := L) (hne.image _)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ ⟨le_rfl, h⟩)) hpair_lub
    simpa only [image_image] using hsc
  exact ⟨hSne, hSdir, hSsub, fun w hw ↦ hw hSne hSdir hSlub le_rfl⟩

/-! ### 3. Sub-o.b.d.algebra Closure Characterization (`main.tex:835-841`) -/

/-- Helper: in any total dcpo kegelspitze `B`, `kConsistentFinSum (B.toObda _)` agrees with
`kegelFinSum B`. -/
private theorem kConsistentFinSum_toObda {M : Type u} [PartialOrder M] [IsDcpo M]
    (B : DcpoAlgebra kegelTheory M) {ι : Type*} (s : Finset ι) (r : ι → ℝ) (x : ι → M)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1) (hb : ∃ u : M, ∀ i ∈ s, x i ≤ u) :
    kConsistentFinSum (B.toObda kegelOrderBoundSystem) s r x hr hsum hb =
      kegelFinSum B s r x hr hsum := by
  classical
  obtain ⟨u, hu⟩ := hb
  rw [kConsistentFinSum_eq_principalIdeal (B.toObda kegelOrderBoundSystem) s r x hr hsum u hu]
  rw [kegelFinSum_eq_list (principalIdealKegelspitze (B.toObda kegelOrderBoundSystem) u)
      s s.toList (List.Perm.refl _),
    kegelFinSum_eq_list B s s.toList (List.Perm.refl _)]
  have hval : ∀ (n : ℕ) (l : List (ℝ × Set.Iic u)), l.length = n →
      (hnn : ∀ p ∈ l, 0 ≤ p.1) → (hs : (l.map Prod.fst).sum ≤ 1) →
      (kegelTotalSum (principalIdealKegelspitze (B.toObda kegelOrderBoundSystem) u) l hnn hs).1 =
        kegelTotalSum B (l.map fun p ↦ (p.1, p.2.1))
          (by intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hnn p hp)
          (by
            have hf : (l.map fun p ↦ (p.1, p.2.1)).map Prod.fst = l.map Prod.fst := by
              rw [List.map_map]; rfl
            rw [hf]; exact hs) := by
    intro n
    induction n with
    | zero =>
      intro l hlen hnn hs
      cases l with
      | nil =>
        rw [kegelTotalSum_nil, tZero_principalIdeal]
        exact ((kegelTotalSum_congr B List.map_nil _ _ (by simp) (by simp)).trans
          (kegelTotalSum_nil B)).symm
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro l hlen hnn hs
      cases l with
      | nil => simp at hlen
      | cons p xs =>
        rcases p with ⟨a, z⟩
        have ha0 : 0 ≤ a := hnn (a, z) List.mem_cons_self
        have hxs : ∀ q ∈ xs, 0 ≤ q.1 := fun q hq ↦ hnn q (List.mem_cons_of_mem _ hq)
        have hs' : a + (xs.map Prod.fst).sum ≤ 1 := by simpa using hs
        have hxs_fst : (xs.map fun q ↦ (q.1, q.2.1)).map Prod.fst = xs.map Prod.fst := by
          rw [List.map_map]; rfl
        by_cases ha1 : a = 1
        · subst ha1
          rw [kegelTotalSum_cons_one (principalIdealKegelspitze _ u) z xs hxs hs']
          simp only [List.map_cons]
          rw [kegelTotalSum_cons_one B z.1 (xs.map fun q ↦ (q.1, q.2.1))
            (by intro q hq; rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩; exact hxs w hw)
            (by rw [hxs_fst]; exact hs')]
        · have ha_lt : a < 1 := lt_of_le_of_ne (by linarith [list_fst_sum_nonneg hxs]) ha1
          have h1a : 0 < 1 - a := by linarith
          have hsc_sum : ((scaleKegelList (1 / (1 - a)) xs).map Prod.fst).sum ≤ 1 := by
            rw [scaleKegelList_sum, one_div_mul_eq_div]
            exact (div_le_one h1a).mpr (by linarith)
          rw [kegelTotalSum_cons_lt_one (principalIdealKegelspitze _ u) a z xs ha0 ha_lt hxs hs',
            tBary_principalIdeal]
          simp only [List.map_cons]
          rw [kegelTotalSum_cons_lt_one B a z.1 (xs.map fun q ↦ (q.1, q.2.1)) ha0 ha_lt
            (by intro q hq; rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩; exact hxs w hw)
            (by rw [hxs_fst]; exact hs')]
          have htail := ih (scaleKegelList (1 / (1 - a)) xs)
            (by rw [scaleKegelList_length]; simp only [List.length_cons] at hlen; omega)
            (by
              intro q hq; rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩
              exact mul_nonneg (div_nonneg zero_le_one (le_of_lt h1a)) (hxs w hw))
            hsc_sum
          change tBary B ⟨a, ha0, le_of_lt ha_lt⟩ z.1 _ = _
          rw [htail]
          congr 1
          exact kegelTotalSum_congr B
            (scaleKegelList_map_snd (1 / (1 - a)) xs Subtype.val).symm _ _ _ _
  rw [hval _ _ rfl _ _]
  refine kegelTotalSum_congr B ?_ _ _ _ _
  refine List.ext_getElem (by simp) fun k h₁ h₂ ↦ ?_
  simp only [List.length_map] at h₁ h₂
  simp only [List.getElem_map]
  have hmem : s.toList[k] ∈ s := Finset.mem_toList.mp (List.getElem_mem h₂)
  simp [hmem]

/-- Helper: `kConsistentFinSum` of Dirac valuations in `consistentProbObda L` evaluates to
`subprobSimpleVal`. -/
private theorem kConsistentFinSum_consistentProbObda_val [Nonempty L] {ι : Type*} (s : Finset ι)
    (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i) (hsum : ∑ i ∈ s, r i ≤ 1) (x : ι → L)
    (hb : ∃ u : ConsistentProbPower L, ∀ i ∈ s, probUnitConsistent (x i) ≤ u) :
    (kConsistentFinSum (consistentProbObda L) s r (fun i ↦ probUnitConsistent (x i)) hr hsum hb).1 =
      subprobSimpleVal s r hr hsum x := by
  let inc : ObdaHom (consistentProbObda L)
      ((subprobValuationAlgebra L).toObda kegelOrderBoundSystem) :=
    { toFun := Subtype.val
      scottContinuous := scottContinuous_subtype_val_of_dirSupClosed
        dirSupClosed_consistentProbCarrier
      map_op0 := fun _ _ _ ↦ rfl
      map_op1 := fun _ _ ↦ rfl }
  have hinc := ObdaHom.map_kConsistentFinSum inc s r (fun i ↦ probUnitConsistent (x i)) hr hsum hb
  have h1 : (kConsistentFinSum (consistentProbObda L) s r
      (fun i ↦ probUnitConsistent (x i)) hr hsum hb).1 =
    kConsistentFinSum ((subprobValuationAlgebra L).toObda kegelOrderBoundSystem) s r
      (inc ∘ fun i ↦ probUnitConsistent (x i)) hr hsum
      (by
        rcases hb with ⟨u, hu⟩
        exact ⟨inc u, fun i hi ↦ inc.scottContinuous.monotone (hu i hi)⟩) := hinc
  rw [h1, kConsistentFinSum_toObda (subprobValuationAlgebra L)]
  exact kegelFinSum_subprobValuation s r hr hsum x

/-- Proposition (`main.tex:835-841`): `V^c_{≤ 1}(L)` is the sub o.b.d.algebra closure of
`η_L(L)` in `𝒱_{≤ 1}(L)`. -/
theorem consistentProbCarrier_eq_subObdaClosure [Nonempty L] :
    consistentProbCarrier L =
      subObdaClosure ((subprobValuationAlgebra L).toObda kegelOrderBoundSystem)
        (range (subprobDirac (L := L))) := by
  let A := (subprobValuationAlgebra L).toObda kegelOrderBoundSystem
  let S := subObdaClosure A (range (subprobDirac (L := L)))
  have hSsub : IsSubObda A S := isSubObda_subObdaClosure A (range subprobDirac)
  refine Subset.antisymm ?_ ?_
  · rintro μ ⟨D, hDsub, hDne, hDdir, hDlub⟩
    refine hSsub.dirSupClosed (hDsub.trans ?_) hDne hDdir hDlub
    intro σ hσ
    obtain ⟨n, r, hr, hsum, x, rfl, y, hy⟩ := mem_consistentProbBasis_iff.mp hσ
    let _ : IsDcpo S := isDcpo_subtype_of_dirSupClosed hSsub.dirSupClosed
    let AS : ConsistentKegelspitze S := subObda A hSsub
    let inc : ObdaHom AS A :=
      { toFun := Subtype.val
        scottContinuous := scottContinuous_subtype_val_of_dirSupClosed hSsub.dirSupClosed
        map_op0 := fun _ _ _ ↦ rfl
        map_op1 := fun _ _ ↦ rfl }
    let v : S := kConsistentFinSum AS Finset.univ r
      (fun i ↦ ⟨subprobDirac (x i), subset_subObdaClosure A (range subprobDirac) ⟨x i, rfl⟩⟩)
      (fun i _ ↦ le_of_lt (hr i)) hsum
      ⟨⟨subprobDirac y, subset_subObdaClosure A (range subprobDirac) ⟨y, rfl⟩⟩,
        fun i _ ↦ subprobDirac_scottContinuous.monotone (hy i)⟩
    have hv_eq : v.1 = subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x := by
      have hmap := ObdaHom.map_kConsistentFinSum inc Finset.univ r
        (fun i ↦ ⟨subprobDirac (x i), subset_subObdaClosure A (range subprobDirac) ⟨x i, rfl⟩⟩)
        (fun i _ ↦ le_of_lt (hr i)) hsum
        ⟨⟨subprobDirac y, subset_subObdaClosure A (range subprobDirac) ⟨y, rfl⟩⟩,
          fun i _ ↦ subprobDirac_scottContinuous.monotone (hy i)⟩
      have h1 : v.1 = kConsistentFinSum A Finset.univ r
          (inc ∘ fun i ↦ ⟨subprobDirac (x i),
            subset_subObdaClosure A (range subprobDirac) ⟨x i, rfl⟩⟩)
          (fun i _ ↦ le_of_lt (hr i)) hsum
          ⟨subprobDirac y, fun i _ ↦ subprobDirac_scottContinuous.monotone (hy i)⟩ := hmap
      rw [h1, kConsistentFinSum_toObda (subprobValuationAlgebra L)]
      exact kegelFinSum_subprobValuation Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x
    exact hv_eq ▸ v.2
  · exact subObdaClosure_minimal A
      (by rintro _ ⟨x, rfl⟩; exact (probUnitConsistent x).2) isSubObda_consistentProbCarrier

end ConsistentProbPowerCorollaries

/-! ### 4. Section 5 Main Theorem: Free Consistent Power Kegelspitze (`main.tex:843-921`) -/

section FreeConsistentKegelspitze

variable {L : Type u} [PartialOrder L] [IsDomain L]

/-- Evaluation map `f̂₀ : B^c → K` defined by `f̂₀(∑ r_i δ_{x_i}) = ∑ r_i f(x_i)`
(`main.tex:848-852`). -/
private noncomputable def evalProbBasis {K : Type u} [PartialOrder K] [IsDcpo K]
    (A : ConsistentKegelspitze K) {f : L → K} (hf : ScottContinuous f)
    (σ : SubprobValuation L) (hσ : σ ∈ consistentProbBasis L) : K :=
  let h := mem_consistentProbBasis_iff.mp hσ
  let r := h.choose_spec.choose
  let hr := h.choose_spec.choose_spec.choose
  let hsum := h.choose_spec.choose_spec.choose_spec.choose
  let x := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hrest := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let y := hrest.2.choose
  let hy := hrest.2.choose_spec
  kConsistentFinSum A Finset.univ r (f ∘ x) (fun i _ ↦ le_of_lt (hr i)) hsum
    ⟨f y, fun i _ ↦ hf.monotone (hy i)⟩

/-- Helper: splitting monotonicity between any two bounded simple-valuation representations
(`main.tex:854-861`). -/
private theorem kConsistentFinSum_le_of_simpleVal_le {K : Type u} [PartialOrder K] [IsDcpo K]
    (A : ConsistentKegelspitze K) {f : L → K} (hf : ScottContinuous f)
    {n₁ n₂ : ℕ} {r₁ : Fin n₁ → ℝ} {r₂ : Fin n₂ → ℝ}
    (hr₁ : ∀ i, 0 ≤ r₁ i) (hsum₁ : ∑ i, r₁ i ≤ 1)
    (hr₂ : ∀ j, 0 ≤ r₂ j) (hsum₂ : ∑ j, r₂ j ≤ 1)
    {x₁ : Fin n₁ → L} {x₂ : Fin n₂ → L}
    (hle : subprobSimpleVal Finset.univ r₁ (fun i _ ↦ hr₁ i) hsum₁ x₁ ≤
      subprobSimpleVal Finset.univ r₂ (fun j _ ↦ hr₂ j) hsum₂ x₂)
    (y : L) (hy₁ : ∀ i, x₁ i ≤ y) (hy₂ : ∀ j, x₂ j ≤ y) :
    kConsistentFinSum A Finset.univ r₁ (f ∘ x₁) (fun i _ ↦ hr₁ i) hsum₁
        ⟨f y, fun i _ ↦ hf.monotone (hy₁ i)⟩ ≤
      kConsistentFinSum A Finset.univ r₂ (f ∘ x₂) (fun j _ ↦ hr₂ j) hsum₂
        ⟨f y, fun j _ ↦ hf.monotone (hy₂ j)⟩ := by
  obtain ⟨t, ht0, hrow, hcol, hsupp⟩ := (splitting_lemma hr₁ hr₂ hsum₁ hsum₂).mp hle
  exact kConsistentFinSum_le_of_splitting A hr₁ hsum₁ hr₂ hsum₂ (f y)
    (fun i ↦ hf.monotone (hy₁ i)) (fun j ↦ hf.monotone (hy₂ j)) ht0 hrow hcol
    (fun i j hne ↦ hf.monotone (hsupp i j hne))

/-- Representation independence of `evalProbBasis` for any bounded positive-weight presentation. -/
private theorem evalProbBasis_eq_kConsistentFinSum {K : Type u} [PartialOrder K] [IsDcpo K]
    (A : ConsistentKegelspitze K) {f : L → K} (hf : ScottContinuous f)
    {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (hsum : ∑ i, r i ≤ 1) {x : Fin n → L}
    {y : L} (hy : ∀ i, x i ≤ y) (hσ : subprobSimpleVal Finset.univ r (fun i _ ↦ hr i) hsum x ∈
      consistentProbBasis L) :
    evalProbBasis A hf (subprobSimpleVal Finset.univ r (fun i _ ↦ hr i) hsum x) hσ =
      kConsistentFinSum A Finset.univ r (f ∘ x) (fun i _ ↦ hr i) hsum
        ⟨f y, fun i _ ↦ hf.monotone (hy i)⟩ := by
  classical
  unfold evalProbBasis
  set h := mem_consistentProbBasis_iff.mp hσ
  set r₀ := h.choose_spec.choose
  set hr₀ := h.choose_spec.choose_spec.choose
  set hsum₀ := h.choose_spec.choose_spec.choose_spec.choose
  set x₀ := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
  set hrest := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hreq : subprobSimpleVal Finset.univ r (fun i _ ↦ hr i) hsum x =
      subprobSimpleVal Finset.univ r₀ (fun i _ ↦ le_of_lt (hr₀ i)) hsum₀ x₀ := hrest.1
  have hle_dirac : subprobSimpleVal Finset.univ r₀ (fun i _ ↦ le_of_lt (hr₀ i)) hsum₀ x₀ ≤
      subprobDirac y := by
    rw [← hreq]
    intro U
    change (subprobSimpleVal Finset.univ r (fun i _ ↦ hr i) hsum x).1 U ≤ (subprobDirac y).1 U
    rw [subprobSimpleVal_apply_ofReal, subprobDirac_apply]
    by_cases hyU : y ∈ U
    · simp only [hyU, ↓reduceIte]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ∈ U), r i ≤ ∑ i : Fin n, r i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ ↦ hr i)
      exact (ENNReal.ofReal_le_ofReal (h1.trans hsum)).trans (by simp)
    · simp only [hyU, ↓reduceIte]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ x i ∈ U) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hxi; exact hyU (U.isUpper (hy i) hxi)
      simp [hfilt]
  have hx₀y : ∀ j, x₀ j ≤ y := (subprobSimpleVal_le_dirac_iff hr₀ hsum₀).mp hle_dirac
  refine le_antisymm ?_ ?_
  · exact kConsistentFinSum_le_of_simpleVal_le A hf (fun j ↦ le_of_lt (hr₀ j)) hsum₀ hr hsum
      (le_of_eq hreq.symm) y hx₀y hy
  · exact kConsistentFinSum_le_of_simpleVal_le A hf hr hsum (fun j ↦ le_of_lt (hr₀ j)) hsum₀
      (le_of_eq hreq) y hy hx₀y

/-- Monotonicity of `evalProbBasis` (`main.tex:861`). -/
private theorem evalProbBasis_mono {K : Type u} [PartialOrder K] [IsDcpo K]
    (A : ConsistentKegelspitze K) {f : L → K} (hf : ScottContinuous f)
    {σ₁ σ₂ : SubprobValuation L} (h₁ : σ₁ ∈ consistentProbBasis L)
    (h₂ : σ₂ ∈ consistentProbBasis L) (hle : σ₁ ≤ σ₂) :
    evalProbBasis A hf σ₁ h₁ ≤ evalProbBasis A hf σ₂ h₂ := by
  obtain ⟨n₁, r₁, hr₁, hsum₁, x₁, rfl, _, _⟩ := mem_consistentProbBasis_iff.mp h₁
  obtain ⟨n₂, r₂, hr₂, hsum₂, x₂, rfl, y₂, hy₂⟩ := mem_consistentProbBasis_iff.mp h₂
  have h1_le_y2 : ∀ i, x₁ i ≤ y₂ :=
    (subprobSimpleVal_le_dirac_iff hr₁ hsum₁).mp
      (hle.trans ((subprobSimpleVal_le_dirac_iff hr₂ hsum₂).mpr hy₂))
  rw [evalProbBasis_eq_kConsistentFinSum A hf (fun i ↦ le_of_lt (hr₁ i)) hsum₁ h1_le_y2 h₁,
    evalProbBasis_eq_kConsistentFinSum A hf (fun j ↦ le_of_lt (hr₂ j)) hsum₂ hy₂ h₂]
  exact kConsistentFinSum_le_of_simpleVal_le A hf (fun i ↦ le_of_lt (hr₁ i)) hsum₁
    (fun j ↦ le_of_lt (hr₂ j)) hsum₂ hle y₂ h1_le_y2 hy₂

/-- `evalProbBasis` sends `subprobZero` to `kZero A`. -/
private theorem evalProbBasis_zero [Nonempty L] {K : Type u} [PartialOrder K] [IsDcpo K]
    (A : ConsistentKegelspitze K) {f : L → K} (hf : ScottContinuous f)
    (h0 : (subprobZero (L := L)) ∈ consistentProbBasis L) :
    evalProbBasis A hf subprobZero h0 = kZero A := by
  obtain ⟨a⟩ := ‹Nonempty L›
  have hreq : subprobZero (L := L) =
      subprobSimpleVal Finset.univ (fun i : Fin 0 ↦ i.elim0) (fun i _ ↦ i.elim0) (by simp)
        (fun i ↦ i.elim0) := by
    apply Subtype.ext; apply DFunLike.ext; intro U
    classical
    rw [subprobSimpleVal_apply]; simp
  have h0' : subprobSimpleVal Finset.univ (fun i : Fin 0 ↦ i.elim0) (fun i _ ↦ i.elim0) (by simp)
      (fun i ↦ i.elim0) ∈ consistentProbBasis L := hreq ▸ h0
  have heq := evalProbBasis_eq_kConsistentFinSum A hf (fun i : Fin 0 ↦ i.elim0) (by simp)
    (y := a) (fun i ↦ i.elim0) h0'
  have hval : evalProbBasis A hf subprobZero h0 =
      evalProbBasis A hf (subprobSimpleVal Finset.univ (fun i : Fin 0 ↦ i.elim0)
        (fun i _ ↦ i.elim0) (by simp) (fun i ↦ i.elim0)) h0' := by
    congr 1
  classical
  rw [hval, heq, kConsistentFinSum_eq_principalIdeal A _ _ _ _ _ (f a) (fun i _ ↦ i.elim0)]
  rw [kegelFinSum_eq_list _ Finset.univ [] (by simp)]
  exact (congrArg Subtype.val ((kegelTotalSum_congr _ List.map_nil _ _ (by simp) (by simp)).trans
    (kegelTotalSum_nil _))).trans (tZero_principalIdeal A (f a))

/-- `evalProbBasis` sends `δ_x` to `f x` (`main.tex:913`). -/
private theorem evalProbBasis_dirac {K : Type u} [PartialOrder K] [IsDcpo K]
    (A : ConsistentKegelspitze K) {f : L → K} (hf : ScottContinuous f) (x : L)
    (hx : subprobDirac x ∈ consistentProbBasis L) :
    evalProbBasis A hf (subprobDirac x) hx = f x := by
  have hreq : subprobDirac x =
      subprobSimpleVal Finset.univ (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (by simp)
        (fun _ ↦ x) := by
    apply Subtype.ext; apply DFunLike.ext; intro U
    classical
    rw [subprobSimpleVal_apply]; simp [subprobDirac_apply]
  have hx' : subprobSimpleVal Finset.univ (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
      (by simp) (fun _ ↦ x) ∈ consistentProbBasis L := hreq ▸ hx
  have hval : evalProbBasis A hf (subprobDirac x) hx =
      evalProbBasis A hf (subprobSimpleVal Finset.univ (fun _ : Fin 1 ↦ (1 : ℝ))
        (fun _ _ ↦ zero_le_one) (by simp) (fun _ ↦ x)) hx' := by
    congr 1
  rw [hval, evalProbBasis_eq_kConsistentFinSum A hf (fun _ : Fin 1 ↦ zero_le_one) (by simp)
    (y := x) (fun _ ↦ le_rfl) hx']
  have huniv : (Finset.univ : Finset (Fin 1)) = {(0 : Fin 1)} := by ext i; fin_cases i; simp
  have hsing := kConsistentFinSum_singleton_one A (0 : Fin 1) (f ∘ fun _ : Fin 1 ↦ x)
  simpa only [huniv, Function.comp_apply] using hsing

/-- `evalProbBasis` preserves scalar multiplication (`main.tex:872`). -/
private theorem evalProbBasis_smul {K : Type u} [PartialOrder K] [IsDcpo K]
    (A : ConsistentKegelspitze K) {f : L → K} (hf : ScottContinuous f) (t : unitInterval)
    {σ : SubprobValuation L} (hσ : σ ∈ consistentProbBasis L) :
    evalProbBasis A hf (subprobSMul t σ) (consistentProbBasis_closed_smul t hσ) =
      kSMul A t (evalProbBasis A hf σ hσ) := by
  obtain ⟨n, r, hr, hsum, x, rfl, y, hy⟩ := mem_consistentProbBasis_iff.mp hσ
  have htr : ∀ i, 0 ≤ t.1 * r i := fun i ↦ mul_nonneg t.2.1 (le_of_lt (hr i))
  have htsum : ∑ i : Fin n, t.1 * r i ≤ 1 := by
    rw [← Finset.mul_sum]
    nlinarith [t.2.1, t.2.2, Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ le_of_lt (hr i)]
  have hreq : subprobSMul t (subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x) =
      subprobSimpleVal Finset.univ (fun i ↦ t.1 * r i) (fun i _ ↦ htr i) htsum x := by
    apply Subtype.ext; apply DFunLike.ext; intro U
    classical
    rw [subprobSMul_apply, subprobSimpleVal_apply, subprobSimpleVal_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hxi : x i ∈ U <;> simp [hxi, ENNReal.ofReal_mul t.2.1]
  have hsm' : subprobSimpleVal Finset.univ (fun i ↦ t.1 * r i) (fun i _ ↦ htr i) htsum x ∈
      consistentProbBasis L := hreq ▸ consistentProbBasis_closed_smul t hσ
  have hval : evalProbBasis A hf (subprobSMul t (subprobSimpleVal Finset.univ r
      (fun i _ ↦ le_of_lt (hr i)) hsum x)) (consistentProbBasis_closed_smul t hσ) =
      evalProbBasis A hf (subprobSimpleVal Finset.univ (fun i ↦ t.1 * r i) (fun i _ ↦ htr i)
        htsum x) hsm' := by congr 1
  rw [hval, evalProbBasis_eq_kConsistentFinSum A hf htr htsum hy hsm',
    evalProbBasis_eq_kConsistentFinSum A hf (fun i ↦ le_of_lt (hr i)) hsum hy hσ,
    kConsistentFinSum_smul]

/-- `evalProbBasis` preserves consistent barycentric combinations (`main.tex:862-871`). -/
private theorem evalProbBasis_bary {K : Type u} [PartialOrder K] [IsDcpo K]
    (A : ConsistentKegelspitze K) {f : L → K} (hf : ScottContinuous f) (t : unitInterval)
    {σ₁ σ₂ : SubprobValuation L} (h₁ : σ₁ ∈ consistentProbBasis L)
    (h₂ : σ₂ ∈ consistentProbBasis L) (hb : ∃ σ₃ ∈ consistentProbBasis L, σ₁ ≤ σ₃ ∧ σ₂ ≤ σ₃) :
    ∃ hkb : ∃ w : K, evalProbBasis A hf σ₁ h₁ ≤ w ∧ evalProbBasis A hf σ₂ h₂ ≤ w,
      evalProbBasis A hf (subprobBary t σ₁ σ₂) (consistentProbBasis_closed_bary t h₁ h₂ hb) =
        kBary A t (evalProbBasis A hf σ₁ h₁) (evalProbBasis A hf σ₂ h₂) hkb := by
  obtain ⟨σ₃, ⟨hσ₃s, z, hσ₃z⟩, h₁₃, h₂₃⟩ := hb
  obtain ⟨n₁, r₁, hr₁, hsum₁, x₁, rfl, _, _⟩ := mem_consistentProbBasis_iff.mp h₁
  obtain ⟨n₂, r₂, hr₂, hsum₂, x₂, rfl, _, _⟩ := mem_consistentProbBasis_iff.mp h₂
  have hz₁ : ∀ i, x₁ i ≤ z :=
    (subprobSimpleVal_le_dirac_iff hr₁ hsum₁).mp (h₁₃.trans hσ₃z)
  have hz₂ : ∀ j, x₂ j ≤ z :=
    (subprobSimpleVal_le_dirac_iff hr₂ hsum₂).mp (h₂₃.trans hσ₃z)
  have hev₁ := evalProbBasis_eq_kConsistentFinSum A hf (fun i ↦ le_of_lt (hr₁ i)) hsum₁ hz₁ h₁
  have hev₂ := evalProbBasis_eq_kConsistentFinSum A hf (fun j ↦ le_of_lt (hr₂ j)) hsum₂ hz₂ h₂
  have hkb : ∃ w : K, evalProbBasis A hf _ h₁ ≤ w ∧ evalProbBasis A hf _ h₂ ≤ w :=
    ⟨f z, hev₁ ▸ kConsistentFinSum_le_bound A _ _ _ _ _ (f z) (fun i _ ↦ hf.monotone (hz₁ i)),
     hev₂ ▸ kConsistentFinSum_le_bound A _ _ _ _ _ (f z) (fun j _ ↦ hf.monotone (hz₂ j))⟩
  refine ⟨hkb, ?_⟩
  let e : Fin (n₁ + n₂) ≃ Fin n₁ ⊕ Fin n₂ := finSumFinEquiv.symm
  let r : Fin (n₁ + n₂) → ℝ :=
    fun k ↦ Sum.elim (fun i ↦ t.1 * r₁ i) (fun j ↦ (1 - t.1) * r₂ j) (e k)
  let x : Fin (n₁ + n₂) → L := fun k ↦ Sum.elim x₁ x₂ (e k)
  have hr : ∀ k, 0 ≤ r k := fun k ↦ by
    dsimp only [r]; cases e k with
    | inl i => exact mul_nonneg t.2.1 (le_of_lt (hr₁ i))
    | inr j => exact mul_nonneg (sub_nonneg.mpr t.2.2) (le_of_lt (hr₂ j))
  have hsum : ∑ k : Fin (n₁ + n₂), r k ≤ 1 := by
    have h1 : ∑ k : Fin (n₁ + n₂), r k =
        ∑ s : Fin n₁ ⊕ Fin n₂, Sum.elim (fun i ↦ t.1 * r₁ i) (fun j ↦ (1 - t.1) * r₂ j) s :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [h1, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
    nlinarith [t.2.1, t.2.2, hsum₁, hsum₂]
  have hz : ∀ k, x k ≤ z := fun k ↦ by
    dsimp only [x]; cases e k with
    | inl i => exact hz₁ i
    | inr j => exact hz₂ j
  have hreq : subprobBary t
      (subprobSimpleVal Finset.univ r₁ (fun i _ ↦ le_of_lt (hr₁ i)) hsum₁ x₁)
      (subprobSimpleVal Finset.univ r₂ (fun j _ ↦ le_of_lt (hr₂ j)) hsum₂ x₂) =
      subprobSimpleVal Finset.univ r (fun k _ ↦ hr k) hsum x := by
    apply Subtype.ext; apply DFunLike.ext; intro U
    classical
    rw [subprobBary_apply, subprobSimpleVal_apply, subprobSimpleVal_apply, subprobSimpleVal_apply]
    have h1 : ∑ k : Fin (n₁ + n₂), (if x k ∈ U then ENNReal.ofReal (r k) else 0) =
        ∑ s : Fin n₁ ⊕ Fin n₂,
          if Sum.elim x₁ x₂ s ∈ U then
            ENNReal.ofReal (Sum.elim (fun i ↦ t.1 * r₁ i) (fun j ↦ (1 - t.1) * r₂ j) s)
          else 0 := Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [h1, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : x₁ i ∈ U <;> simp [h, ENNReal.ofReal_mul t.2.1]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : x₂ j ∈ U <;> simp [h, ENNReal.ofReal_mul (sub_nonneg.mpr t.2.2)]
  have hb' : subprobSimpleVal Finset.univ r (fun k _ ↦ hr k) hsum x ∈ consistentProbBasis L :=
    hreq ▸ consistentProbBasis_closed_bary t h₁ h₂ ⟨σ₃, ⟨hσ₃s, z, hσ₃z⟩, h₁₃, h₂₃⟩
  have hval : evalProbBasis A hf (subprobBary t _ _)
      (consistentProbBasis_closed_bary t h₁ h₂ ⟨σ₃, ⟨hσ₃s, z, hσ₃z⟩, h₁₃, h₂₃⟩) =
      evalProbBasis A hf (subprobSimpleVal Finset.univ r (fun k _ ↦ hr k) hsum x) hb' := by
    congr 1
  rw [hval, evalProbBasis_eq_kConsistentFinSum A hf hr hsum hz hb']
  rw [kBary_congr A rfl hev₁ hev₂ hkb
    ⟨f z, kConsistentFinSum_le_bound A _ _ _ _ _ (f z) (fun i _ ↦ hf.monotone (hz₁ i)),
      kConsistentFinSum_le_bound A _ _ _ _ _ (f z) (fun j _ ↦ hf.monotone (hz₂ j))⟩]
  rw [kConsistentFinSum_bary A t r₁ (f ∘ x₁) (fun i ↦ le_of_lt (hr₁ i)) hsum₁
    r₂ (f ∘ x₂) (fun j ↦ le_of_lt (hr₂ j)) hsum₂ (f z)
    (fun i ↦ hf.monotone (hz₁ i)) (fun j ↦ hf.monotone (hz₂ j))]
  rw [kConsistentFinSum_eq_principalIdeal A Finset.univ r (f ∘ x) (fun k _ ↦ hr k) hsum (f z)
        (fun k _ ↦ hf.monotone (hz k)),
    kConsistentFinSum_eq_principalIdeal A (Finset.univ : Finset (Fin n₁ ⊕ Fin n₂))
      (Sum.elim (fun i ↦ t.1 * r₁ i) (fun j ↦ (1 - t.1) * r₂ j)) (Sum.elim (f ∘ x₁) (f ∘ x₂))
      _ _ (f z)
      (fun a _ ↦ by cases a with
        | inl i => exact hf.monotone (hz₁ i)
        | inr j => exact hf.monotone (hz₂ j))]
  apply congrArg Subtype.val
  have hperm : ((Finset.univ : Finset (Fin (n₁ + n₂))).toList.map e).Perm
      (Finset.univ : Finset (Fin n₁ ⊕ Fin n₂)).toList := by
    refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map e.injective)
      (Finset.nodup_toList _)).mpr fun s ↦ ?_
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm s, Equiv.apply_symm_apply e s⟩
  rw [kegelFinSum_eq_list _ Finset.univ _ hperm,
    kegelFinSum_eq_list _ Finset.univ Finset.univ.toList (List.Perm.refl _)]
  refine kegelTotalSum_congr (principalIdealKegelspitze A (f z)) ?_ _ _ _ _
  rw [List.map_map]
  refine List.map_congr_left fun k _ ↦ ?_
  dsimp only [Function.comp_apply, r, x]
  simp only [Finset.mem_univ, ↓reduceDIte, Prod.mk.injEq, Subtype.mk.injEq, true_and]
  cases e k <;> rfl

/-- Section 5 Main Theorem (`main.tex:843-921`): for every nonempty domain `L`, the consistent
probabilistic power kegelspitze `(V^c_{≤ 1}(L), η^c_L)` is the free consistent kegelspitze over
`L` — every Scott-continuous map `f : L → K` into a consistent kegelspitze `A` extends uniquely
to an `ObdaHom` from `consistentProbObda L` to `A` satisfying `g ∘ η^c_L = f`. -/
theorem consistentProbPower_free [Nonempty L] {K : Type u} [PartialOrder K] [IsDcpo K]
    (A : ConsistentKegelspitze K) {f : L → K} (hf : ScottContinuous f) :
    ∃! g : ObdaHom (consistentProbObda L) A,
      ∀ x : L, g (probUnitConsistent x) = f x := by
  let B : Set (ConsistentProbPower L) := { x | x.1 ∈ consistentProbBasis L }
  let f₀ : B → K := fun b ↦ evalProbBasis A hf b.1.1 b.2
  have hf₀_mono : Monotone f₀ := fun a b hab ↦ evalProbBasis_mono A hf a.2 b.2 hab
  let fHat : ConsistentProbPower L → K := basisExtend isBasis_consistentProbPower f₀ hf₀_mono
  have hfHat_sc : ScottContinuous fHat :=
    basisExtend_scottContinuous isBasis_consistentProbPower hf₀_mono
  have hfHat_isLUB : ∀ μ : ConsistentProbPower L,
      IsLUB (f₀ '' { b : B | WayBelow b.1 μ }) (fHat μ) := fun μ ↦ by
    have hne : ({ b : B | WayBelow b.1 μ }).Nonempty := by
      obtain ⟨y, hywb, hyB⟩ := (isBasis_spec isBasis_consistentProbPower μ).1
      exact ⟨⟨y, hyB⟩, hywb⟩
    have hdir : DirectedOn (· ≤ ·) { b : B | WayBelow b.1 μ } := fun a ha b hb ↦ by
      obtain ⟨c, ⟨hcwb, hcB⟩, hac, hbc⟩ :=
        (isBasis_spec isBasis_consistentProbPower μ).2.1 a.1 ⟨ha, a.2⟩ b.1 ⟨hb, b.2⟩
      exact ⟨⟨c, hcB⟩, hcwb, hac, hbc⟩
    have heq := basisExtend_eq_dSup_of_cofinal isBasis_consistentProbPower hf₀_mono
      (x := μ) (C := { b : B | WayBelow b.1 μ }) (fun _ h ↦ h) (fun b hb ↦ ⟨b, hb, le_rfl⟩)
      hne hdir
    change IsLUB _ (basisExtend isBasis_consistentProbPower f₀ hf₀_mono μ)
    rw [heq]
    exact isLUB_dSup _ _
  -- `fHat` agrees with `f₀` on `B^c` (`main.tex:900-912`).
  have hfHat_basis : ∀ b : B, fHat b.1 = f₀ b := by
    intro b
    refine le_antisymm (basisExtend_le isBasis_consistentProbPower hf₀_mono b) ?_
    obtain ⟨n, r, hr, hsum, x, hbeq, y, hy⟩ := mem_consistentProbBasis_iff.mp b.2
    have hfb : f₀ b = kConsistentFinSum A Finset.univ r (f ∘ x) (fun i _ ↦ le_of_lt (hr i)) hsum
        ⟨f y, fun i _ ↦ hf.monotone (hy i)⟩ := by
      dsimp only [f₀]
      have hb' : subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x ∈
          consistentProbBasis L := hbeq ▸ b.2
      have hcongr : evalProbBasis A hf b.1.1 b.2 =
          evalProbBasis A hf (subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x)
            hb' := by congr 1
      exact hcongr.trans (evalProbBasis_eq_kConsistentFinSum A hf (fun i ↦ le_of_lt (hr i)) hsum
        hy hb')
    rw [hfb]
    have hDlub : ∀ i : Fin n, IsLUB (f '' wayBelowSet (x i)) (f (x i)) := fun i ↦
      hf (IsContinuousPoset.wayBelow_nonempty (x i)) (IsContinuousPoset.wayBelow_directed (x i))
        (IsContinuousPoset.wayBelow_isLUB (x i))
    have hDne : ∀ i : Fin n, (f '' wayBelowSet (x i)).Nonempty := fun i ↦
      (IsContinuousPoset.wayBelow_nonempty (x i)).image f
    have hDdir : ∀ i : Fin n, DirectedOn (· ≤ ·) (f '' wayBelowSet (x i)) := fun i ↦
      directedOn_image.mpr ((IsContinuousPoset.wayBelow_directed (x i)).mono fun _ _ h ↦
        hf.monotone h)
    have happrox := isLUB_kConsistentFinSum_approx A r hr hsum (fun i ↦ f '' wayBelowSet (x i))
      hDne hDdir (f ∘ x) hDlub (f y) (fun i ↦ hf.monotone (hy i))
    refine happrox.2 ?_
    rintro _ ⟨r', y', hr', hy', rfl⟩
    let x' : Fin n → L := fun i ↦ (hy' i).choose
    have hx'wb : ∀ i, WayBelow (x' i) (x i) := fun i ↦ (hy' i).choose_spec.1
    have hx'eq : ∀ i, f (x' i) = y' i := fun i ↦ (hy' i).choose_spec.2
    have hr'sum : ∑ i : Fin n, r' i ≤ 1 :=
      (Finset.sum_le_sum fun i _ ↦ le_of_lt (hr' i).2).trans hsum
    have hx'y : ∀ i, x' i ≤ y := fun i ↦ (hx'wb i).le.trans (hy i)
    let τ : SubprobValuation L :=
      subprobSimpleVal Finset.univ r' (fun i _ ↦ le_of_lt (hr' i).1) hr'sum x'
    have hτB : τ ∈ consistentProbBasis L :=
      mem_consistentProbBasis_iff.mpr ⟨n, r', fun i ↦ (hr' i).1, hr'sum, x', rfl, y, hx'y⟩
    let τc : B := ⟨⟨τ, subset_dirSupImage _ hτB⟩, hτB⟩
    have hτwb : WayBelow τc.1 b.1 := by
      rw [wayBelow_consistentProbPower_iff hτB b.1, hbeq]
      exact simpleValuation_wayBelow_of_lt_wayBelow (fun i ↦ (hr' i).1)
        (fun i ↦ le_of_lt (hr i)) hr'sum hsum (fun i ↦ (hr' i).2) hx'wb
    have hev : f₀ τc = kConsistentFinSum A Finset.univ r' y' (fun i _ ↦ le_of_lt (hr' i).1)
        hr'sum ⟨f y, fun i _ ↦ ((hDlub i).1 (hy' i)).trans (hf.monotone (hy i))⟩ := by
      have heq1 := evalProbBasis_eq_kConsistentFinSum A hf (fun i ↦ le_of_lt (hr' i).1) hr'sum
        hx'y hτB
      have hfx' : f ∘ x' = y' := funext hx'eq
      simpa only [f₀, τc, τ, hfx'] using heq1
    rw [← hev]
    exact (hfHat_isLUB b.1).1 ⟨τc, hτwb, rfl⟩
  -- `fHat` preserves `0`, consistent `+_r`, and `r ⋆ _` (`main.tex:880-898`).
  have hfHat_op0 : ∀ (op : kegelTheory.Op0)
      (x : Fin (kegelTheory.arity0 op) → ConsistentProbPower L)
      (hx : x ∈ (kegelOrderBoundSystem.bound op).pred (ConsistentProbPower L)),
      fHat ((consistentProbObda L).op0 op x hx) =
        A.op0 op (fHat ∘ x) ((kegelOrderBoundSystem.bound op).map_mem hfHat_sc.monotone hx) := by
    intro op x hx
    cases op with
    | zero =>
      obtain ⟨a⟩ := ‹Nonempty L›
      have h0B : (subprobZero (L := L)) ∈ consistentProbBasis L :=
        ⟨isSimpleValuation_zero, a,
          tZero_subprobValuation (L := L) ▸ tZero_le (subprobValuationAlgebra L) (subprobDirac a)⟩
      have h0eq : (consistentProbObda L).op0 .zero x hx = ⟨subprobZero, subset_dirSupImage _ h0B⟩ :=
        Subtype.ext (by
          have hfun : (Subtype.val ∘ x) = Fin.elim0 := funext fun k ↦ k.elim0
          change (subprobValuationAlgebra L).op0 .zero (Subtype.val ∘ x) = subprobZero
          rw [hfun]; exact tZero_subprobValuation)
      rw [h0eq, hfHat_basis ⟨⟨subprobZero, subset_dirSupImage _ h0B⟩, h0B⟩]
      change evalProbBasis A hf subprobZero h0B = A.op0 .zero (fHat ∘ x) trivial
      rw [evalProbBasis_zero A hf h0B]
      have hfun : (fHat ∘ x) = Fin.elim0 := funext fun k ↦ k.elim0
      change A.op0 .zero Fin.elim0 trivial = A.op0 .zero (fHat ∘ x) trivial
      congr 1; exact hfun.symm
    | bary r =>
      rcases hx with ⟨μ₃, h₁₃, h₂₃⟩
      let μ₁ := x 0
      let μ₂ := x 1
      have hval_bary : ((consistentProbObda L).op0 (.bary r) x ⟨μ₃, h₁₃, h₂₃⟩).1 =
          subprobBary r μ₁.1 μ₂.1 := by
        have hfun : (Subtype.val ∘ x) = fun k : Fin 2 ↦ if k.1 = 0 then μ₁.1 else μ₂.1 := by
          ext k; fin_cases k <;> rfl
        change (subprobValuationAlgebra L).op0 (.bary r) (Subtype.val ∘ x) =
          subprobBary r μ₁.1 μ₂.1
        rw [hfun]; exact tBary_subprobValuation r μ₁.1 μ₂.1
      obtain ⟨hSne, hSdir, hSsub, hScof⟩ :=
        cofinal_bary_wayBelow_consistentProbBasis r h₁₃ h₂₃
      let S : Set (SubprobValuation L) :=
        { σ | ∃ v₁ ∈ wayBelowSet μ₁.1 ∩ consistentProbBasis L,
              ∃ v₂ ∈ wayBelowSet μ₂.1 ∩ consistentProbBasis L,
              σ = subprobBary r v₁ v₂ }
      let C₁ : Set B := { b | WayBelow b.1 μ₁ }
      let C₂ : Set B := { b | WayBelow b.1 μ₂ }
      have hC₁ne : C₁.Nonempty := by
        obtain ⟨y, hywb, hyB⟩ := (isBasis_spec isBasis_consistentProbPower μ₁).1
        exact ⟨⟨y, hyB⟩, hywb⟩
      have hC₂ne : C₂.Nonempty := by
        obtain ⟨y, hywb, hyB⟩ := (isBasis_spec isBasis_consistentProbPower μ₂).1
        exact ⟨⟨y, hyB⟩, hywb⟩
      have hC₁dir : DirectedOn (· ≤ ·) C₁ := fun a ha b hb ↦ by
        obtain ⟨c, ⟨hcwb, hcB⟩, hac, hbc⟩ :=
          (isBasis_spec isBasis_consistentProbPower μ₁).2.1 a.1 ⟨ha, a.2⟩ b.1 ⟨hb, b.2⟩
        exact ⟨⟨c, hcB⟩, hcwb, hac, hbc⟩
      have hC₂dir : DirectedOn (· ≤ ·) C₂ := fun a ha b hb ↦ by
        obtain ⟨c, ⟨hcwb, hcB⟩, hac, hbc⟩ :=
          (isBasis_spec isBasis_consistentProbPower μ₂).2.1 a.1 ⟨ha, a.2⟩ b.1 ⟨hb, b.2⟩
        exact ⟨⟨c, hcB⟩, hcwb, hac, hbc⟩
      let C : Set B := { b | ∃ b₁ ∈ C₁, ∃ b₂ ∈ C₂, b.1.1 = subprobBary r b₁.1.1 b₂.1.1 }
      have hC_eq_S : (fun b : B ↦ b.1.1) '' C = S := by
        ext σ; constructor
        · rintro ⟨b, ⟨b₁, hb₁, b₂, hb₂, hbeq⟩, rfl⟩
          exact ⟨b₁.1.1, ⟨(wayBelow_consistentProbPower_iff b₁.2 μ₁).mp hb₁, b₁.2⟩,
            b₂.1.1, ⟨(wayBelow_consistentProbPower_iff b₂.2 μ₂).mp hb₂, b₂.2⟩, hbeq⟩
        · rintro ⟨v₁, ⟨hv₁wb, hv₁B⟩, v₂, ⟨hv₂wb, hv₂B⟩, rfl⟩
          have hmem : subprobBary r v₁ v₂ ∈ consistentProbBasis L :=
            (hSsub ⟨v₁, ⟨hv₁wb, hv₁B⟩, v₂, ⟨hv₂wb, hv₂B⟩, rfl⟩).2
          let b₁ : B := ⟨⟨v₁, subset_dirSupImage _ hv₁B⟩, hv₁B⟩
          let b₂ : B := ⟨⟨v₂, subset_dirSupImage _ hv₂B⟩, hv₂B⟩
          exact ⟨⟨⟨subprobBary r v₁ v₂, subset_dirSupImage _ hmem⟩, hmem⟩,
            ⟨b₁, (wayBelow_consistentProbPower_iff hv₁B μ₁).mpr hv₁wb,
             b₂, (wayBelow_consistentProbPower_iff hv₂B μ₂).mpr hv₂wb, rfl⟩, rfl⟩
      have hCne : C.Nonempty := by
        obtain ⟨σ, hσS⟩ := hSne
        change σ ∈ S at hσS
        rw [← hC_eq_S] at hσS
        obtain ⟨b, hbC, _⟩ := hσS; exact ⟨b, hbC⟩
      have hCdir : DirectedOn (· ≤ ·) C := by
        intro a ha b hb
        have haS : a.1.1 ∈ S := hC_eq_S ▸ ⟨a, ha, rfl⟩
        have hbS : b.1.1 ∈ S := hC_eq_S ▸ ⟨b, hb, rfl⟩
        obtain ⟨σ, hσS, haσ, hbσ⟩ := hSdir a.1.1 haS b.1.1 hbS
        change σ ∈ S at hσS
        rw [← hC_eq_S] at hσS
        obtain ⟨c, hcC, rfl⟩ := hσS
        exact ⟨c, hcC, haσ, hbσ⟩
      have hCsub : ∀ b ∈ C,
          b.1 ∈ wayBelowSet ((consistentProbObda L).op0 (.bary r) x ⟨μ₃, h₁₃, h₂₃⟩) :=
        fun b hb ↦ by
        change WayBelow b.1 ((consistentProbObda L).op0 (.bary r) x ⟨μ₃, h₁₃, h₂₃⟩)
        rw [wayBelow_consistentProbPower_iff b.2, hval_bary]
        have hbS : b.1.1 ∈ S := hC_eq_S ▸ ⟨b, hb, rfl⟩
        exact (hSsub hbS).1
      have hCcof : ∀ b : B,
          b.1 ∈ wayBelowSet ((consistentProbObda L).op0 (.bary r) x ⟨μ₃, h₁₃, h₂₃⟩) →
            ∃ c ∈ C, b ≤ c := fun b hb ↦ by
        have hwb' : WayBelow b.1.1 (subprobBary r μ₁.1 μ₂.1) := by
          rw [← hval_bary]; exact (wayBelow_consistentProbPower_iff b.2 _).mp hb
        obtain ⟨σ, hσS, hbσ⟩ := hScof b.1.1 hwb'
        change σ ∈ S at hσS
        rw [← hC_eq_S] at hσS
        obtain ⟨c, hcC, rfl⟩ := hσS
        exact ⟨c, hcC, hbσ⟩
      have hL_dSup : fHat ((consistentProbObda L).op0 (.bary r) x ⟨μ₃, h₁₃, h₂₃⟩) =
          dSup (f₀ '' C) (hCne.image f₀)
            (directedOn_image.mpr (hCdir.mono fun _ _ h ↦ hf₀_mono h)) :=
        basisExtend_eq_dSup_of_cofinal isBasis_consistentProbPower hf₀_mono hCsub hCcof hCne hCdir
      have hD₁lub : IsLUB (f₀ '' C₁) (fHat μ₁) := hfHat_isLUB μ₁
      have hD₂lub : IsLUB (f₀ '' C₂) (fHat μ₂) := hfHat_isLUB μ₂
      have hR_lub := kBary_dSup_pair A r (hC₁ne.image f₀)
        (directedOn_image.mpr (hC₁dir.mono fun _ _ h ↦ hf₀_mono h))
        (hC₂ne.image f₀) (directedOn_image.mpr (hC₂dir.mono fun _ _ h ↦ hf₀_mono h))
        hD₁lub hD₂lub (hfHat_sc.monotone h₁₃) (hfHat_sc.monotone h₂₃)
      have hset_eq : f₀ '' C =
          { q : K | ∃ (a : K) (ha : a ∈ f₀ '' C₁) (b : K) (hb : b ∈ f₀ '' C₂),
              q = kBary A r a b ⟨fHat μ₃, (hD₁lub.1 ha).trans (hfHat_sc.monotone h₁₃),
                (hD₂lub.1 hb).trans (hfHat_sc.monotone h₂₃)⟩ } := by
        ext q; constructor
        · rintro ⟨c, ⟨b₁, hb₁, b₂, hb₂, hceq⟩, rfl⟩
          have hcons : ∃ σ₃ ∈ consistentProbBasis L, b₁.1.1 ≤ σ₃ ∧ b₂.1.1 ≤ σ₃ := by
            obtain ⟨σ₃, ⟨hσ₃wb, hσ₃s⟩, h1, h2⟩ := consistent_transfer_to_basis
              isBasis_simpleValuations h₁₃ h₂₃
              ⟨(wayBelow_consistentProbPower_iff b₁.2 μ₁).mp hb₁, b₁.2.1⟩
              ⟨(wayBelow_consistentProbPower_iff b₂.2 μ₂).mp hb₂, b₂.2.1⟩
            exact ⟨σ₃, wayBelow_simple_mem_consistentProbBasis μ₃.2 hσ₃s hσ₃wb, h1, h2⟩
          obtain ⟨hkb, hbe⟩ := evalProbBasis_bary A hf r b₁.2 b₂.2 hcons
          refine ⟨f₀ b₁, ⟨b₁, hb₁, rfl⟩, f₀ b₂, ⟨b₂, hb₂, rfl⟩, ?_⟩
          have hcval : f₀ c = evalProbBasis A hf (subprobBary r b₁.1.1 b₂.1.1)
              (consistentProbBasis_closed_bary r b₁.2 b₂.2 hcons) := by
            dsimp only [f₀]; congr 1
          rw [hcval, hbe]
        · rintro ⟨_, ⟨b₁, hb₁, rfl⟩, _, ⟨b₂, hb₂, rfl⟩, rfl⟩
          have hcons : ∃ σ₃ ∈ consistentProbBasis L, b₁.1.1 ≤ σ₃ ∧ b₂.1.1 ≤ σ₃ := by
            obtain ⟨σ₃, ⟨hσ₃wb, hσ₃s⟩, h1, h2⟩ := consistent_transfer_to_basis
              isBasis_simpleValuations h₁₃ h₂₃
              ⟨(wayBelow_consistentProbPower_iff b₁.2 μ₁).mp hb₁, b₁.2.1⟩
              ⟨(wayBelow_consistentProbPower_iff b₂.2 μ₂).mp hb₂, b₂.2.1⟩
            exact ⟨σ₃, wayBelow_simple_mem_consistentProbBasis μ₃.2 hσ₃s hσ₃wb, h1, h2⟩
          have hmemB : subprobBary r b₁.1.1 b₂.1.1 ∈ consistentProbBasis L :=
            consistentProbBasis_closed_bary r b₁.2 b₂.2 hcons
          let c : B := ⟨⟨subprobBary r b₁.1.1 b₂.1.1, subset_dirSupImage _ hmemB⟩, hmemB⟩
          obtain ⟨hkb, hbe⟩ := evalProbBasis_bary A hf r b₁.2 b₂.2 hcons
          refine ⟨c, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, ?_⟩
          exact hbe.trans (kBary_congr A rfl rfl rfl hkb _)
      have hL_lub : IsLUB (f₀ '' C)
          (fHat ((consistentProbObda L).op0 (.bary r) x ⟨μ₃, h₁₃, h₂₃⟩)) := by
        rw [hL_dSup]; exact isLUB_dSup _ _
      rw [hset_eq] at hL_lub
      have hEq : fHat ((consistentProbObda L).op0 (.bary r) x ⟨μ₃, h₁₃, h₂₃⟩) =
          kBary A r (fHat μ₁) (fHat μ₂) ⟨fHat μ₃, hfHat_sc.monotone h₁₃, hfHat_sc.monotone h₂₃⟩ :=
        hL_lub.unique hR_lub
      have hfun : (fun k : Fin 2 ↦ if k.1 = 0 then fHat μ₁ else fHat μ₂) = fHat ∘ x := by
        ext k; fin_cases k <;> rfl
      refine hEq.trans ?_
      change A.op0 (.bary r) (fun k : Fin 2 ↦ if k.1 = 0 then fHat μ₁ else fHat μ₂) _ =
        A.op0 (.bary r) (fHat ∘ x) _
      congr 1
  have hfHat_op1 : ∀ (op : kegelTheory.Op1)
      (x : Op1Input kegelTheory.toDSignature (ConsistentProbPower L) op),
      fHat ((consistentProbObda L).op1 op x) = A.op1 op (x.map fHat) := by
    intro op x
    cases op
    let r : unitInterval := x.param ⟨0, by decide⟩ () rfl
    let μ : ConsistentProbPower L := x.carrier ⟨1, by decide⟩ rfl
    have hval_smul : ((consistentProbObda L).op1 .smul x).1 = subprobSMul r μ.1 := by
      have hinp : x.map Subtype.val = kegelSmulInput r μ.1 :=
        kegelSmulInput_map Subtype.val x
      change (subprobValuationAlgebra L).op1 .smul (x.map Subtype.val) = subprobSMul r μ.1
      rw [hinp]; exact tSMul_subprobValuation r μ.1
    obtain ⟨hSne, hSdir, hSsub, hScof⟩ := cofinal_smul_wayBelow_consistentProbBasis r μ
    let S : Set (SubprobValuation L) :=
      (subprobSMul r) '' (wayBelowSet μ.1 ∩ consistentProbBasis L)
    let Cμ : Set B := { b | WayBelow b.1 μ }
    have hCμne : Cμ.Nonempty := by
      obtain ⟨y, hywb, hyB⟩ := (isBasis_spec isBasis_consistentProbPower μ).1
      exact ⟨⟨y, hyB⟩, hywb⟩
    have hCμdir : DirectedOn (· ≤ ·) Cμ := fun a ha b hb ↦ by
      obtain ⟨c, ⟨hcwb, hcB⟩, hac, hbc⟩ :=
        (isBasis_spec isBasis_consistentProbPower μ).2.1 a.1 ⟨ha, a.2⟩ b.1 ⟨hb, b.2⟩
      exact ⟨⟨c, hcB⟩, hcwb, hac, hbc⟩
    let C : Set B := { b | ∃ b₁ ∈ Cμ, b.1.1 = subprobSMul r b₁.1.1 }
    have hC_eq_S : (fun b : B ↦ b.1.1) '' C = S := by
      ext σ; constructor
      · rintro ⟨b, ⟨b₁, hb₁, hbeq⟩, rfl⟩
        exact ⟨b₁.1.1, ⟨(wayBelow_consistentProbPower_iff b₁.2 μ).mp hb₁, b₁.2⟩, hbeq.symm⟩
      · rintro ⟨v, ⟨hvwb, hvB⟩, rfl⟩
        have hmem : subprobSMul r v ∈ consistentProbBasis L :=
          consistentProbBasis_closed_smul r hvB
        let b₁ : B := ⟨⟨v, subset_dirSupImage _ hvB⟩, hvB⟩
        exact ⟨⟨⟨subprobSMul r v, subset_dirSupImage _ hmem⟩, hmem⟩,
          ⟨b₁, (wayBelow_consistentProbPower_iff hvB μ).mpr hvwb, rfl⟩, rfl⟩
    have hCne : C.Nonempty := by
      obtain ⟨σ, hσS⟩ := hSne
      change σ ∈ S at hσS
      rw [← hC_eq_S] at hσS
      obtain ⟨b, hbC, _⟩ := hσS; exact ⟨b, hbC⟩
    have hCdir : DirectedOn (· ≤ ·) C := by
      intro a ha b hb
      have haS : a.1.1 ∈ S := hC_eq_S ▸ ⟨a, ha, rfl⟩
      have hbS : b.1.1 ∈ S := hC_eq_S ▸ ⟨b, hb, rfl⟩
      obtain ⟨σ, hσS, haσ, hbσ⟩ := hSdir a.1.1 haS b.1.1 hbS
      change σ ∈ S at hσS
      rw [← hC_eq_S] at hσS
      obtain ⟨c, hcC, rfl⟩ := hσS
      exact ⟨c, hcC, haσ, hbσ⟩
    have hCsub : ∀ b ∈ C, b.1 ∈ wayBelowSet ((consistentProbObda L).op1 .smul x) := fun b hb ↦ by
      change WayBelow b.1 ((consistentProbObda L).op1 .smul x)
      rw [wayBelow_consistentProbPower_iff b.2, hval_smul]
      have hbS : b.1.1 ∈ S := hC_eq_S ▸ ⟨b, hb, rfl⟩
      exact (hSsub hbS).1
    have hCcof : ∀ b : B, b.1 ∈ wayBelowSet ((consistentProbObda L).op1 .smul x) →
        ∃ c ∈ C, b ≤ c := fun b hb ↦ by
      have hwb' : WayBelow b.1.1 (subprobSMul r μ.1) := by
        rw [← hval_smul]; exact (wayBelow_consistentProbPower_iff b.2 _).mp hb
      obtain ⟨σ, hσS, hbσ⟩ := hScof b.1.1 hwb'
      change σ ∈ S at hσS
      rw [← hC_eq_S] at hσS
      obtain ⟨c, hcC, rfl⟩ := hσS
      exact ⟨c, hcC, hbσ⟩
    have hL_lub : IsLUB (f₀ '' C) (fHat ((consistentProbObda L).op1 .smul x)) := by
      change IsLUB (f₀ '' C) (basisExtend isBasis_consistentProbPower f₀ hf₀_mono
        ((consistentProbObda L).op1 .smul x))
      rw [basisExtend_eq_dSup_of_cofinal isBasis_consistentProbPower hf₀_mono
        hCsub hCcof hCne hCdir]
      exact isLUB_dSup _ _
    have hR_lub := kSMul_dSup A r (hCμne.image f₀)
      (directedOn_image.mpr (hCμdir.mono fun _ _ h ↦ hf₀_mono h)) (hfHat_isLUB μ)
    have hset_eq : f₀ '' C = (kSMul A r) '' (f₀ '' Cμ) := by
      ext q; constructor
      · rintro ⟨c, ⟨b₁, hb₁, hceq⟩, rfl⟩
        have hcval : f₀ c = evalProbBasis A hf (subprobSMul r b₁.1.1)
            (consistentProbBasis_closed_smul r b₁.2) := by dsimp only [f₀]; congr 1
        exact ⟨f₀ b₁, ⟨b₁, hb₁, rfl⟩, (hcval.trans (evalProbBasis_smul A hf r b₁.2)).symm⟩
      · rintro ⟨_, ⟨b₁, hb₁, rfl⟩, rfl⟩
        have hmem := consistentProbBasis_closed_smul r b₁.2
        let c : B := ⟨⟨subprobSMul r b₁.1.1, subset_dirSupImage _ hmem⟩, hmem⟩
        exact ⟨c, ⟨b₁, hb₁, rfl⟩, evalProbBasis_smul A hf r b₁.2⟩
    rw [hset_eq] at hL_lub
    have hEq : fHat ((consistentProbObda L).op1 .smul x) = kSMul A r (fHat μ) :=
      hL_lub.unique hR_lub
    refine hEq.trans ?_
    change A.op1 .smul (kegelSmulInput r (fHat μ)) = A.op1 .smul (x.map fHat)
    exact congrArg (A.op1 .smul) (kegelSmulInput_map fHat x).symm
  let gHat : ObdaHom (consistentProbObda L) A :=
    { toFun := fHat
      scottContinuous := hfHat_sc
      map_op0 := hfHat_op0
      map_op1 := hfHat_op1 }
  have hgHat_unit : ∀ x : L, gHat (probUnitConsistent x) = f x := fun x ↦ by
    have hdirB : subprobDirac x ∈ consistentProbBasis L := ⟨isSimpleValuation_dirac x, x, le_rfl⟩
    change fHat (probUnitConsistent x) = f x
    rw [hfHat_basis ⟨probUnitConsistent x, hdirB⟩]
    exact evalProbBasis_dirac A hf x hdirB
  refine ⟨gHat, hgHat_unit, fun g hg ↦ ?_⟩
  -- Uniqueness (`main.tex:915-921`): `g` agrees with `f₀` on every `b ∈ B^c`, hence on all `μ`.
  have hg_basis : ∀ b : B, g b.1 = f₀ b := by
    intro b
    obtain ⟨n, r, hr, hsum, x, hbeq, y, hy⟩ := mem_consistentProbBasis_iff.mp b.2
    have hbd : ∃ u : ConsistentProbPower L, ∀ i ∈ (Finset.univ : Finset (Fin n)),
        probUnitConsistent (x i) ≤ u :=
      ⟨probUnitConsistent y, fun i _ ↦ probUnitConsistent_scottContinuous.monotone (hy i)⟩
    have hb_eq : b.1 = kConsistentFinSum (consistentProbObda L) Finset.univ r
        (fun i ↦ probUnitConsistent (x i)) (fun i _ ↦ le_of_lt (hr i)) hsum hbd := by
      apply Subtype.ext
      rw [kConsistentFinSum_consistentProbObda_val Finset.univ r (fun i _ ↦ le_of_lt (hr i))
        hsum x hbd, hbeq]
    rw [hb_eq, ObdaHom.map_kConsistentFinSum g]
    have hfb : f₀ b = kConsistentFinSum A Finset.univ r (f ∘ x) (fun i _ ↦ le_of_lt (hr i)) hsum
        ⟨f y, fun i _ ↦ hf.monotone (hy i)⟩ := by
      dsimp only [f₀]
      have hb' : subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x ∈
          consistentProbBasis L := hbeq ▸ b.2
      have hcongr : evalProbBasis A hf b.1.1 b.2 =
          evalProbBasis A hf (subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x)
            hb' := by congr 1
      exact hcongr.trans (evalProbBasis_eq_kConsistentFinSum A hf (fun i ↦ le_of_lt (hr i)) hsum
        hy hb')
    rw [hfb]
    classical
    have hL := kConsistentFinSum_eq_principalIdeal A Finset.univ r
      (g ∘ fun i ↦ probUnitConsistent (x i)) (fun i _ ↦ le_of_lt (hr i)) hsum (f y)
      (fun i _ ↦ by rw [Function.comp_apply, hg]; exact hf.monotone (hy i))
    have hR := kConsistentFinSum_eq_principalIdeal A Finset.univ r (f ∘ x)
      (fun i _ ↦ le_of_lt (hr i)) hsum (f y) (fun i _ ↦ hf.monotone (hy i))
    rw [hL, hR]
    congr 1
    rw [kegelFinSum_eq_list _ Finset.univ Finset.univ.toList (List.Perm.refl _),
      kegelFinSum_eq_list _ Finset.univ Finset.univ.toList (List.Perm.refl _)]
    exact kegelTotalSum_congr _ (List.map_congr_left fun i _ ↦ by simp [hg]) _ _ _ _
  ext μ
  obtain ⟨hne, hdir, hlub⟩ := isBasis_spec isBasis_consistentProbPower μ
  have hglub := g.scottContinuous hne hdir hlub
  have hflub := gHat.scottContinuous hne hdir hlub
  have hset : g.toFun '' (wayBelowSet μ ∩ B) = gHat.toFun '' (wayBelowSet μ ∩ B) := by
    ext q; constructor
    · rintro ⟨x, ⟨hxwb, hxB⟩, rfl⟩
      exact ⟨x, ⟨hxwb, hxB⟩, (hfHat_basis ⟨x, hxB⟩).trans (hg_basis ⟨x, hxB⟩).symm⟩
    · rintro ⟨x, ⟨hxwb, hxB⟩, rfl⟩
      exact ⟨x, ⟨hxwb, hxB⟩, (hg_basis ⟨x, hxB⟩).trans (hfHat_basis ⟨x, hxB⟩).symm⟩
  rw [hset] at hglub
  exact hglub.unique hflub

end FreeConsistentKegelspitze

end Papers.arxiv_2503_06036
