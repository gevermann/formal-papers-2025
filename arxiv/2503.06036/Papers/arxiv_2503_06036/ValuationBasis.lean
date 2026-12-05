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

public import Papers.arxiv_2503_06036.Valuations

import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 5 Foundations (Part 2): Jones Simple Valuation Basis Theorem (`arXiv:2503.06036`)

This module proves Jones's Simple Valuation Basis Theorem (`main.tex:700-701`), the way-below
characterization for simple valuations, `Remark SimpValuaApprox` (`main.tex:704-707`), and
preservation of the way-below relation under `subprobSMul` and `subprobBary` (`main.tex:702`).

## Main results
- `Papers.arxiv_2503_06036.isBasis_simpleValuations`: simple valuations form a basis of
  `𝒱_{≤ 1}(L)` (`main.tex:700`).
- `Papers.arxiv_2503_06036.instIsDomainSubprobValuation`: `𝒱_{≤ 1}(L)` is a domain.
- `Papers.arxiv_2503_06036.simpleValuation_wayBelow_iff`: way-below characterization for simple
  valuations (`main.tex:701`).
- `Papers.arxiv_2503_06036.simpleValuation_wayBelow_of_lt_wayBelow`: `Remark SimpValuaApprox`
  (`main.tex:704-707`).
- `Papers.arxiv_2503_06036.wayBelow_subprobSMul`,
  `Papers.arxiv_2503_06036.wayBelow_subprobBary`: `r •` and `+_r` preserve `WayBelow`
  (`main.tex:702`).
-/

public section

namespace Papers.arxiv_2503_06036

open Set

universe u

/-! ### 5. Jones's Simple Valuation Basis Theorem and Way-Below Characterization -/

section SimpleValuationBasis

variable {L : Type u} [PartialOrder L] [IsDomain L]

/-- Real-valued restriction `m(U) = (μ U).toReal` of a subprobability valuation. -/
private noncomputable def subprobReal (μ : SubprobValuation L) (U : ScottOpen L) : ℝ :=
  (μ.1 U).toReal

private theorem subprobReal_nonneg (μ : SubprobValuation L) (U : ScottOpen L) :
    0 ≤ subprobReal μ U := ENNReal.toReal_nonneg

private theorem subprobReal_le_one (μ : SubprobValuation L) (U : ScottOpen L) :
    subprobReal μ U ≤ 1 := by
  have h := (μ.1.monotone (le_top_scottOpen U)).trans μ.2
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h)
    ENNReal.one_ne_top).mpr h |>.trans_eq ENNReal.toReal_one

private theorem subprobReal_bot (μ : SubprobValuation L) : subprobReal μ ⊥ = 0 := by
  simp [subprobReal]

private theorem subprobReal_mono (μ : SubprobValuation L) {U V : ScottOpen L} (h : U ≤ V) :
    subprobReal μ U ≤ subprobReal μ V :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((μ.1.monotone (le_top_scottOpen V)).trans μ.2)) (μ.1.monotone h)

private theorem subprobReal_modular (μ : SubprobValuation L) (U V : ScottOpen L) :
    subprobReal μ U + subprobReal μ V = subprobReal μ (U ⊔ V) + subprobReal μ (U ⊓ V) := by
  have hfin : ∀ W : ScottOpen L, μ.1 W ≠ ⊤ := fun W ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top ((μ.1.monotone (le_top_scottOpen W)).trans μ.2)
  dsimp only [subprobReal]
  rw [← ENNReal.toReal_add (hfin U) (hfin V), μ.1.apply_modular U V,
    ENNReal.toReal_add (hfin (U ⊔ V)) (hfin (U ⊓ V))]

/-- The canonical approximating simple valuations for `μ` (`main.tex:701`). -/
private def simpleApproxSet (μ : SubprobValuation L) : Set (SubprobValuation L) :=
  { σ | ∃ (n : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hsum : ∑ i, r i ≤ 1) (x : Fin n → L),
      σ = subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x ∧
      ∀ S : Finset (Fin n), S.Nonempty →
        ENNReal.ofReal (∑ i ∈ S, r i) <
          μ.1 (finsetBiUnionScottOpen S (fun i ↦ wayAboveOpen (x i))) }

/-- Every `σ ∈ simpleApproxSet μ` is way-below `μ`. -/
private theorem wayBelow_of_mem_simpleApproxSet {μ σ : SubprobValuation L}
    (hσ : σ ∈ simpleApproxSet μ) : WayBelow σ μ := by
  classical
  rcases hσ with ⟨n, r, hr, hsum, x, rfl, hlt⟩
  intro D ν hne hdir hlub hμν
  have hEq : ν = dSup D hne hdir := (dSup_eq_of_isLUB hne hdir hlub).symm
  have hpick : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ d ∈ D, ENNReal.ofReal (∑ i ∈ S, r i) <
        d.1 (finsetBiUnionScottOpen S (fun i ↦ wayAboveOpen (x i))) := by
    intro S hS
    let US := finsetBiUnionScottOpen S (fun i ↦ wayAboveOpen (x i))
    have hstrict : ENNReal.ofReal (∑ i ∈ S, r i) < ν.1 US := (hlt S hS).trans_le (hμν US)
    rw [hEq, dSup_subprobValuation_apply hne hdir US] at hstrict
    by_contra hall
    push Not at hall
    exact not_le_of_gt hstrict (iSup₂_le hall)
  have hex : ∀ ℱ : Finset (Finset (Fin n)), (∀ S ∈ ℱ, S.Nonempty) →
      ∃ d ∈ D, ∀ S ∈ ℱ, ENNReal.ofReal (∑ i ∈ S, r i) <
        d.1 (finsetBiUnionScottOpen S (fun i ↦ wayAboveOpen (x i))) := by
    intro ℱ
    induction ℱ using Finset.induction_on with
    | empty => intro _; obtain ⟨d, hd⟩ := hne; exact ⟨d, hd, by simp⟩
    | @insert A ℱ hA ih =>
      intro hℱ
      obtain ⟨d₁, hd₁, h1⟩ := ih fun S hS ↦ hℱ S (Finset.mem_insert_of_mem hS)
      obtain ⟨d₂, hd₂, h2⟩ := hpick A (hℱ A (Finset.mem_insert_self A ℱ))
      obtain ⟨d₃, hd₃, h13, h23⟩ := hdir d₁ hd₁ d₂ hd₂
      refine ⟨d₃, hd₃, fun S hS ↦ ?_⟩
      rcases Finset.mem_insert.mp hS with rfl | hSℱ
      · exact h2.trans_le (h23 _)
      · exact (h1 S hSℱ).trans_le (h13 _)
  let allNE := (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty
  obtain ⟨d, hd, hdom⟩ := hex allNE fun S hS ↦ (Finset.mem_filter.mp hS).2
  refine ⟨d, hd, fun V ↦ ?_⟩
  let S := Finset.univ.filter (fun i : Fin n ↦ x i ∈ V)
  dsimp only
  rw [subprobSimpleVal_apply_ofReal]
  by_cases hSne : S.Nonempty
  · have hsub : finsetBiUnionScottOpen S (fun i ↦ wayAboveOpen (x i)) ≤ V := by
      intro y hy
      rcases mem_finsetBiUnionScottOpen.mp hy with ⟨i, hiS, hiy⟩
      exact V.isUpper (mem_wayAboveOpen.mp hiy).le (Finset.mem_filter.mp hiS).2
    have hlt' := hdom S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne⟩)
    exact (le_of_lt hlt').trans (d.1.monotone hsub)
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    change ENNReal.ofReal (∑ i ∈ S, r i) ≤ d.1 V
    rw [hSe]; simp

/-- Finite-lattice atom mass identity for any upward-closed family of index subsets. -/
private theorem atom_mass_sum_eq (μ : SubprobValuation L) {k : ℕ} (U : Fin k → ScottOpen L) :
    let W : Finset (Fin k) → ScottOpen L := fun T ↦ finsetBiInterScottOpen T U
    let Wstr : Finset (Fin k) → ScottOpen L :=
      fun T ↦ W T ⊓ finsetBiUnionScottOpen (Finset.univ \ T) U
    let atom : Finset (Fin k) → ℝ := fun T ↦ subprobReal μ (W T) - subprobReal μ (Wstr T)
    ∀ ℱ : Finset (Finset (Fin k)),
      (∀ T ∈ ℱ, ∀ T' : Finset (Fin k), T ⊆ T' → T' ∈ ℱ) →
      subprobReal μ (finsetBiUnionScottOpen ℱ W) = ∑ T ∈ ℱ, atom T := by
  classical
  intro W Wstr atom ℱ
  have hmain : ∀ n : ℕ, ∀ ℱ : Finset (Finset (Fin k)), ℱ.card = n →
      (∀ T ∈ ℱ, ∀ T' : Finset (Fin k), T ⊆ T' → T' ∈ ℱ) →
      subprobReal μ (finsetBiUnionScottOpen ℱ W) = ∑ T ∈ ℱ, atom T := by
    intro n
    induction n with
    | zero =>
      intro ℱ hcard _
      have hℱ : ℱ = ∅ := Finset.card_eq_zero.mp hcard
      subst hℱ
      have hbot : finsetBiUnionScottOpen (∅ : Finset (Finset (Fin k))) W = ⊥ := by
        ext x; simp
      rw [hbot, subprobReal_bot, Finset.sum_empty]
    | succ n ih =>
      intro ℱ hcard hup
      have hne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨T₀, hT₀, hmin⟩ := Finset.exists_min_image ℱ Finset.card hne
      let ℱ' := ℱ.erase T₀
      have hcard' : ℱ'.card = n := by
        rw [Finset.card_erase_of_mem hT₀, hcard]; rfl
      have hup' : ∀ T ∈ ℱ', ∀ T' : Finset (Fin k), T ⊆ T' → T' ∈ ℱ' := by
        intro T hT T' hTT'
        have hTℱ : T ∈ ℱ := Finset.mem_of_mem_erase hT
        have hTne : T ≠ T₀ := Finset.ne_of_mem_erase hT
        refine Finset.mem_erase.mpr ⟨?_, hup T hTℱ T' hTT'⟩
        intro hEq
        subst hEq
        exact hTne (Finset.eq_of_subset_of_card_le hTT' (hmin T hTℱ))
      have hih := ih ℱ' hcard' hup'
      have hsup : finsetBiUnionScottOpen ℱ W = W T₀ ⊔ finsetBiUnionScottOpen ℱ' W := by
        apply SetLike.ext; intro x
        simp only [mem_finsetBiUnionScottOpen, mem_sup_scottOpen]
        constructor
        · rintro ⟨T, hT, hxT⟩
          by_cases hEq : T = T₀
          · exact Or.inl (hEq ▸ hxT)
          · exact Or.inr ⟨T, Finset.mem_erase.mpr ⟨hEq, hT⟩, hxT⟩
        · rintro (hx | ⟨T, hT, hxT⟩)
          · exact ⟨T₀, hT₀, hx⟩
          · exact ⟨T, Finset.mem_of_mem_erase hT, hxT⟩
      have hinf : W T₀ ⊓ finsetBiUnionScottOpen ℱ' W = Wstr T₀ := by
        apply SetLike.ext; intro x
        simp only [mem_inf_scottOpen, mem_finsetBiUnionScottOpen, Wstr, W,
          mem_finsetBiInterScottOpen]
        constructor
        · rintro ⟨hx₀, T, hT, hxT⟩
          refine ⟨hx₀, ?_⟩
          have hTne : T ≠ T₀ := Finset.ne_of_mem_erase hT
          have hnsub : ¬ T ⊆ T₀ := fun hsub ↦
            hTne (Finset.eq_of_subset_of_card_le hsub (hmin T (Finset.mem_of_mem_erase hT)))
          obtain ⟨j, hjT, hjT₀⟩ := Finset.not_subset.mp hnsub
          exact ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjT₀⟩, hxT j hjT⟩
        · rintro ⟨hx₀, j, hj, hxj⟩
          have hjT₀ : j ∉ T₀ := (Finset.mem_sdiff.mp hj).2
          let T' := insert j T₀
          have hT'ne : T' ≠ T₀ := fun hEq ↦ hjT₀ (hEq ▸ Finset.mem_insert_self j T₀)
          have hT'ℱ' : T' ∈ ℱ' :=
            Finset.mem_erase.mpr ⟨hT'ne, hup T₀ hT₀ T' (Finset.subset_insert j T₀)⟩
          refine ⟨hx₀, T', hT'ℱ', fun i hi ↦ ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hi₀
          · exact hxj
          · exact hx₀ i hi₀
      have hmod := subprobReal_modular μ (W T₀) (finsetBiUnionScottOpen ℱ' W)
      rw [← hsup, hinf, hih] at hmod
      have hsum_eq : ∑ T ∈ ℱ, atom T = atom T₀ + ∑ T ∈ ℱ', atom T :=
        (Finset.add_sum_erase ℱ atom hT₀).symm
      rw [hsum_eq]
      dsimp only [atom]
      linarith
  exact hmain ℱ.card ℱ rfl

/-- Core finite-family approximation lemma: for any finite family of Scott-open sets `U : Fin k →
ScottOpen L` and `ε > 0`, there is `σ ∈ simpleApproxSet μ` approximating `μ` within `ε` on every
`U j`. -/
private theorem exists_simpleApprox_finset (μ : SubprobValuation L) {k : ℕ}
    (U : Fin k → ScottOpen L) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ ∈ simpleApproxSet μ, ∀ j : Fin k, subprobReal μ (U j) - ε ≤ subprobReal σ (U j) := by
  classical
  let W : Finset (Fin k) → ScottOpen L := fun T ↦ finsetBiInterScottOpen T U
  let Wstr : Finset (Fin k) → ScottOpen L :=
    fun T ↦ W T ⊓ finsetBiUnionScottOpen (Finset.univ \ T) U
  let atom : Finset (Fin k) → ℝ := fun T ↦ subprobReal μ (W T) - subprobReal μ (Wstr T)
  let cell : Finset (Fin k) → Set L := fun T ↦ (W T : Set L) \ (Wstr T : Set L)
  have hcell_iff : ∀ (T : Finset (Fin k)) (z : L), z ∈ cell T ↔ ∀ j : Fin k, z ∈ U j ↔ j ∈ T := by
    intro T z
    simp only [cell, Set.mem_sdiff, SetLike.mem_coe, Wstr, W, mem_inf_scottOpen,
      mem_finsetBiInterScottOpen, mem_finsetBiUnionScottOpen, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hzT, hnot⟩ j
      refine ⟨fun hzj ↦ ?_, fun hjT ↦ hzT j hjT⟩
      by_contra hjnot
      exact hnot ⟨hzT, j, hjnot, hzj⟩
    · intro h
      refine ⟨fun j hj ↦ (h j).mpr hj, fun ⟨_, j, hjnot, hzj⟩ ↦ hjnot ((h j).mp hzj)⟩
  let δ : ℝ := ε / (2 * (2 ^ k : ℝ))
  have hδpos : 0 < δ := by positivity
  -- Step 1: for each `T`, pick finite `Z T ⊆ cell T` approximating `W T` over `Wstr T` within `δ`.
  have hZ_exists : ∀ T : Finset (Fin k),
      ∃ Z : Finset L, (∀ z ∈ Z, z ∈ cell T) ∧
        subprobReal μ (W T) - δ ≤
          subprobReal μ (Wstr T ⊔ finsetBiUnionScottOpen Z wayAboveOpen) := by
    intro T
    let 𝒟 : Set (ScottOpen L) :=
      { V | ∃ Z : Finset L, (∀ z ∈ Z, z ∈ cell T) ∧
          V = Wstr T ⊔ finsetBiUnionScottOpen Z wayAboveOpen }
    have h𝒟ne : 𝒟.Nonempty := ⟨Wstr T ⊔ finsetBiUnionScottOpen ∅ wayAboveOpen, ∅, by simp, rfl⟩
    have h𝒟dir : DirectedOn (· ≤ ·) 𝒟 := by
      rintro _ ⟨Z₁, hZ₁, rfl⟩ _ ⟨Z₂, hZ₂, rfl⟩
      refine ⟨Wstr T ⊔ finsetBiUnionScottOpen (Z₁ ∪ Z₂) wayAboveOpen,
        ⟨Z₁ ∪ Z₂, fun z hz ↦ (Finset.mem_union.mp hz).elim (hZ₁ z) (hZ₂ z), rfl⟩, ?_, ?_⟩
      · intro y hy
        rcases mem_sup_scottOpen.mp hy with h | h
        · exact Or.inl h
        · rcases mem_finsetBiUnionScottOpen.mp h with ⟨z, hz, hyz⟩
          exact Or.inr (mem_finsetBiUnionScottOpen.mpr ⟨z, Finset.mem_union_left Z₂ hz, hyz⟩)
      · intro y hy
        rcases mem_sup_scottOpen.mp hy with h | h
        · exact Or.inl h
        · rcases mem_finsetBiUnionScottOpen.mp h with ⟨z, hz, hyz⟩
          exact Or.inr (mem_finsetBiUnionScottOpen.mpr ⟨z, Finset.mem_union_right Z₁ hz, hyz⟩)
    have h𝒟lub : IsLUB 𝒟 (W T) := by
      refine ⟨?_, fun V hV y hy ↦ ?_⟩
      · rintro _ ⟨Z, hZ, rfl⟩
        refine sup_le_scottOpen (inf_le_left_scottOpen _ _) fun y hy ↦ ?_
        rcases mem_finsetBiUnionScottOpen.mp hy with ⟨z, hz, hyz⟩
        exact (W T).isUpper (mem_wayAboveOpen.mp hyz).le (hZ z hz).1
      · by_cases hystr : y ∈ Wstr T
        · have hmem : Wstr T ⊔ finsetBiUnionScottOpen ∅ wayAboveOpen ∈ 𝒟 := ⟨∅, by simp, rfl⟩
          exact hV hmem (Or.inl hystr)
        · obtain ⟨z, hzy, hzWT⟩ := (W T).dirSupInacc (IsContinuousPoset.wayBelow_nonempty y)
            (IsContinuousPoset.wayBelow_directed y) (IsContinuousPoset.wayBelow_isLUB y) hy
          have hznotstr : z ∉ Wstr T := fun h ↦ hystr ((Wstr T).isUpper hzy.le h)
          have hmem : Wstr T ⊔ finsetBiUnionScottOpen {z} wayAboveOpen ∈ 𝒟 :=
            ⟨{z}, fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; exact ⟨hzWT, hznotstr⟩, rfl⟩
          exact hV hmem (Or.inr (mem_finsetBiUnionScottOpen.mpr
            ⟨z, Finset.mem_singleton_self z, mem_wayAboveOpen.mpr hzy⟩))
    have hμlub := μ.1.scottContinuous h𝒟ne h𝒟dir h𝒟lub
    by_contra hall
    push Not at hall
    have hle : ∀ V ∈ 𝒟, μ.1 V ≤ ENNReal.ofReal (max 0 (subprobReal μ (W T) - δ)) := by
      rintro _ ⟨Z, hZ, rfl⟩
      have hlt := hall Z hZ
      have hfin : μ.1 (Wstr T ⊔ finsetBiUnionScottOpen Z wayAboveOpen) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top ((μ.1.monotone (le_top_scottOpen _)).trans μ.2)
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal ((le_of_lt hlt).trans (le_max_right _ _))
    have hWTle := hμlub.2 (by rintro _ ⟨V, hV, rfl⟩; exact hle V hV)
    have hWTfin : μ.1 (W T) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((μ.1.monotone (le_top_scottOpen _)).trans μ.2)
    have hreal : subprobReal μ (W T) ≤ max 0 (subprobReal μ (W T) - δ) := by
      have := (ENNReal.toReal_le_toReal hWTfin ENNReal.ofReal_ne_top).mpr hWTle
      rwa [ENNReal.toReal_ofReal (le_max_left _ _)] at this
    by_cases hpos : 0 ≤ subprobReal μ (W T) - δ
    · rw [max_eq_right hpos] at hreal; linarith
    · have h0 : subprobReal μ (W T) < δ := by linarith
      have hbad := hall ∅ (by simp)
      have hge0 : 0 ≤ subprobReal μ (Wstr T ⊔ finsetBiUnionScottOpen ∅ wayAboveOpen) :=
        subprobReal_nonneg μ _
      linarith
  choose Z hZcell hZapprox using hZ_exists
  -- Step 2: order all subsets `T : Finset (Fin k)` by decreasing cardinality via bucket sort.
  let bucket : ℕ → List (Finset (Fin k)) :=
    fun c ↦ ((Finset.univ : Finset (Finset (Fin k))).filter fun T ↦ T.card = c).toList
  let Ts : List (Finset (Fin k)) := (List.range (k + 1)).reverse.flatMap bucket
  have hTs_nodup : Ts.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun c _ ↦ Finset.nodup_toList _, ?_⟩
    refine (List.nodup_reverse.mpr List.nodup_range).imp_of_mem fun {c₁ c₂} _ _ hne T hT₁ hT₂ ↦ ?_
    have h1 : T.card = c₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp hT₁)).2
    have h2 : T.card = c₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp hT₂)).2
    exact hne (h1.symm.trans h2)
  have hTs_mem : ∀ T : Finset (Fin k), T ∈ Ts := fun T ↦ by
    refine List.mem_flatMap.mpr ⟨T.card, ?_, ?_⟩
    · rw [List.mem_reverse, List.mem_range]
      exact Nat.lt_succ_of_le ((Finset.card_le_univ T).trans_eq (Fintype.card_fin k))
    · exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ T, rfl⟩)
  have hTs_sorted : Ts.Pairwise (fun A B ↦ B.card ≤ A.card) := by
    refine List.pairwise_flatMap.mpr ⟨fun c _ ↦ ?_, ?_⟩
    · refine List.pairwise_iff_get.mpr fun i j _ ↦ ?_
      have h1 : ((bucket c).get i).card = c :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp (List.get_mem _ i))).2
      have h2 : ((bucket c).get j).card = c :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp (List.get_mem _ j))).2
      omega
    · refine (List.pairwise_reverse.mpr (List.pairwise_lt_range.imp le_of_lt)).imp
        fun {c₁ c₂} hle A hA B hB ↦ ?_
      have h1 : A.card = c₁ := (Finset.mem_filter.mp (Finset.mem_toList.mp hA)).2
      have h2 : B.card = c₂ := (Finset.mem_filter.mp (Finset.mem_toList.mp hB)).2
      omega
  -- Step 3: flatten `(T, z)` for `T ∈ Ts`, `z ∈ Z T` into a single list.
  let pairs : List (Finset (Fin k) × L) :=
    Ts.flatMap fun T ↦ (Z T).toList.map fun z ↦ (T, z)
  let N := pairs.length
  let tag : Fin N → Finset (Fin k) := fun p ↦ (pairs[p.1]).1
  let pt : Fin N → L := fun p ↦ (pairs[p.1]).2
  have hpt_cell : ∀ p : Fin N, pt p ∈ cell (tag p) := fun p ↦ by
    have hmem : pairs[p.1] ∈ pairs := List.getElem_mem p.2
    rcases List.mem_flatMap.mp hmem with ⟨T, _, hz⟩
    rcases List.mem_map.mp hz with ⟨z, hzZ, hEq⟩
    have h1 : tag p = T := congrArg Prod.fst hEq.symm
    have h2 : pt p = z := congrArg Prod.snd hEq.symm
    rw [h1, h2]
    exact hZcell T z (Finset.mem_toList.mp hzZ)
  -- Key ordering property: if `q < p` and `tag q ≠ tag p`, then `(tag p).card ≤ (tag q).card`.
  have htag_card_mono : ∀ {q p : Fin N}, q < p → (tag p).card ≤ (tag q).card := by
    intro q p hqp
    have hpw : pairs.Pairwise (fun a b ↦ b.1.card ≤ a.1.card) := by
      refine List.pairwise_flatMap.mpr ⟨fun T _ ↦ ?_, ?_⟩
      · rw [List.pairwise_map]
        exact List.pairwise_iff_get.mpr fun _ _ _ ↦ le_rfl
      · refine hTs_sorted.imp fun hcard a ha b hb ↦ ?_
        rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
        exact hcard
    exact List.pairwise_iff_getElem.mp hpw q.1 p.1 q.2 p.2 hqp
  -- Key block property: indices with `tag p = T` form a contiguous interval!
  have htag_block : ∀ {a b c : Fin N}, a ≤ b → b ≤ c → tag a = tag c → tag b = tag a := by
    intro a b c hab hbc hac
    have hno_revisit : ∀ (l : List (Finset (Fin k))), l.Nodup →
        ∀ (i j m : ℕ) (hi : i < (l.flatMap fun T ↦ (Z T).toList.map fun z ↦ (T, z)).length)
          (hj : j < (l.flatMap fun T ↦ (Z T).toList.map fun z ↦ (T, z)).length)
          (hm : m < (l.flatMap fun T ↦ (Z T).toList.map fun z ↦ (T, z)).length),
          i ≤ j → j ≤ m →
          ((l.flatMap fun T ↦ (Z T).toList.map fun z ↦ (T, z))[i]).1 =
            ((l.flatMap fun T ↦ (Z T).toList.map fun z ↦ (T, z))[m]).1 →
          ((l.flatMap fun T ↦ (Z T).toList.map fun z ↦ (T, z))[j]).1 =
            ((l.flatMap fun T ↦ (Z T).toList.map fun z ↦ (T, z))[i]).1 := by
      intro l
      induction l with
      | nil => intro _ i _ _ hi; simp at hi
      | cons T₀ tl ih =>
        intro hnodup i j m hi hj hm hij hjm him
        rw [List.nodup_cons] at hnodup
        simp only [List.flatMap_cons] at hi hj hm him ⊢
        let blk := (Z T₀).toList.map fun z ↦ (T₀, z)
        let rest := tl.flatMap fun T ↦ (Z T).toList.map fun z ↦ (T, z)
        have hi' : i < blk.length + rest.length := by simpa [blk, rest, List.length_append] using hi
        have hj' : j < blk.length + rest.length := by simpa [blk, rest, List.length_append] using hj
        have hm' : m < blk.length + rest.length := by simpa [blk, rest, List.length_append] using hm
        have hblk : ∀ (t : ℕ) (ht : t < blk.length), (blk[t]).1 = T₀ := fun t ht ↦ by
          have : blk[t] ∈ blk := List.getElem_mem ht
          rcases List.mem_map.mp this with ⟨_, _, hEq⟩
          exact (congrArg Prod.fst hEq).symm
        have hrest_ne : ∀ (t : ℕ) (ht : t < rest.length), (rest[t]).1 ≠ T₀ := fun t ht hEq ↦ by
          have : rest[t] ∈ rest := List.getElem_mem ht
          rcases List.mem_flatMap.mp this with ⟨T, hT, hz⟩
          rcases List.mem_map.mp hz with ⟨_, _, h2⟩
          have : T = T₀ := by rw [← hEq, ← h2]
          exact hnodup.1 (this ▸ hT)
        by_cases hi_lt : i < blk.length
        · have hi_eq : ((blk ++ rest)[i]).1 = T₀ := by
            rw [List.getElem_append_left hi_lt]; exact hblk i hi_lt
          have hm_lt : m < blk.length := by
            by_contra hm_ge
            have h1 : blk.length ≤ m := Nat.le_of_not_lt hm_ge
            have hmlt : m - blk.length < rest.length := by omega
            have hm_eq : ((blk ++ rest)[m]).1 = (rest[m - blk.length]'hmlt).1 := by
              rw [List.getElem_append_right h1]
            exact hrest_ne (m - blk.length) hmlt
              (hm_eq.symm.trans (him.symm.trans hi_eq))
          have hj_lt : j < blk.length := Nat.lt_of_le_of_lt hjm hm_lt
          rw [List.getElem_append_left hj_lt, List.getElem_append_left hi_lt,
            hblk j hj_lt, hblk i hi_lt]
        · have hi_ge : blk.length ≤ i := Nat.le_of_not_lt hi_lt
          have hj_ge : blk.length ≤ j := hi_ge.trans hij
          have hm_ge : blk.length ≤ m := hj_ge.trans hjm
          rw [List.getElem_append_right hj_ge, List.getElem_append_right hi_ge]
          rw [List.getElem_append_right hi_ge, List.getElem_append_right hm_ge] at him
          exact ih hnodup.2 (i - blk.length) (j - blk.length) (m - blk.length)
            (show i - blk.length < rest.length by omega)
            (show j - blk.length < rest.length by omega)
            (show m - blk.length < rest.length by omega)
            (Nat.sub_le_sub_right hij _) (Nat.sub_le_sub_right hjm _) him
    exact hno_revisit Ts hTs_nodup a.1 b.1 c.1 a.2 b.2 c.2 hab hbc hac
  -- Step 4: define greedy weights `w : Fin N → ℝ`.
  let V : Finset (Fin N) → ScottOpen L :=
    fun K ↦ finsetBiUnionScottOpen K (fun p ↦ wayAboveOpen (pt p))
  let pref : ℕ → Finset (Fin N) := fun t ↦ Finset.univ.filter (fun q : Fin N ↦ q.1 < t)
  let w : Fin N → ℝ := fun p ↦ subprobReal μ (V (pref (p.1 + 1))) - subprobReal μ (V (pref p.1))
  have hw_nn : ∀ p : Fin N, 0 ≤ w p := fun p ↦ by
    dsimp only [w]
    have hle : V (pref p.1) ≤ V (pref (p.1 + 1)) := fun y hy ↦ by
      rcases mem_finsetBiUnionScottOpen.mp hy with ⟨q, hq, hyq⟩
      exact mem_finsetBiUnionScottOpen.mpr ⟨q, Finset.mem_filter.mpr
        ⟨Finset.mem_univ q, Nat.lt_succ_of_lt (Finset.mem_filter.mp hq).2⟩, hyq⟩
    linarith [subprobReal_mono μ hle]
  -- Telescoping helper: for `a ≤ b ≤ N`, `∑_{a ≤ p < b} w p = m (V (pref b)) - m (V (pref a))`.
  have hw_tele : ∀ a b : ℕ, a ≤ b → b ≤ N →
      ∑ p ∈ Finset.univ.filter (fun q : Fin N ↦ a ≤ q.1 ∧ q.1 < b), w p =
        subprobReal μ (V (pref b)) - subprobReal μ (V (pref a)) := by
    intro a b hab hbN
    induction b with
    | zero =>
      have ha : a = 0 := Nat.le_zero.mp hab
      subst ha
      have he : Finset.univ.filter (fun q : Fin N ↦ 0 ≤ q.1 ∧ q.1 < 0) = ∅ := by
        ext q; simp
      rw [he, Finset.sum_empty, sub_self]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have he : Finset.univ.filter (fun q : Fin N ↦ b + 1 ≤ q.1 ∧ q.1 < b + 1) = ∅ := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; omega
        rw [he, Finset.sum_empty, sub_self]
      · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
        let pb : Fin N := ⟨b, hbN⟩
        have hsplit : Finset.univ.filter (fun q : Fin N ↦ a ≤ q.1 ∧ q.1 < b + 1) =
            insert pb (Finset.univ.filter (fun q : Fin N ↦ a ≤ q.1 ∧ q.1 < b)) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
            pb]
          omega
        have hnotmem : pb ∉ Finset.univ.filter (fun q : Fin N ↦ a ≤ q.1 ∧ q.1 < b) := by
          simp [pb]
        rw [hsplit, Finset.sum_insert hnotmem, ih hab' (Nat.le_of_succ_le hbN)]
        dsimp only [w, pb]
        ring
  -- Step 5: polymatroid bound `∀ K : Finset (Fin N), ∑ p ∈ K, w p ≤ subprobReal μ (V K)`.
  have hw_poly : ∀ K : Finset (Fin N), ∑ p ∈ K, w p ≤ subprobReal μ (V K) := by
    intro K
    have hind : ∀ t : ℕ, t ≤ N →
        ∑ p ∈ K ∩ pref t, w p ≤ subprobReal μ (V (K ∩ pref t)) := by
      intro t
      induction t with
      | zero =>
        intro _
        have he : pref 0 = ∅ := by ext q; simp [pref]
        rw [he, Finset.inter_empty, Finset.sum_empty]
        exact subprobReal_nonneg μ _
      | succ t ih =>
        intro htN
        let ptFin : Fin N := ⟨t, htN⟩
        have hpref_succ : pref (t + 1) = insert ptFin (pref t) := by
          ext q
          simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, ptFin]
          omega
        have hpt_not : ptFin ∉ pref t := by simp [pref, ptFin]
        have hih := ih (Nat.le_of_succ_le htN)
        by_cases hmemK : ptFin ∈ K
        · have hinter : K ∩ pref (t + 1) = insert ptFin (K ∩ pref t) := by
            rw [hpref_succ, Finset.inter_insert_of_mem hmemK]
          have hnot : ptFin ∉ K ∩ pref t := fun h ↦ hpt_not (Finset.mem_inter.mp h).2
          rw [hinter, Finset.sum_insert hnot]
          have hV1 : V (pref (t + 1)) = wayAboveOpen (pt ptFin) ⊔ V (pref t) := by
            ext y; simp [V, hpref_succ]
          have hV2 : V (insert ptFin (K ∩ pref t)) =
              wayAboveOpen (pt ptFin) ⊔ V (K ∩ pref t) := by
            ext y; simp [V]
          have hinf_le : wayAboveOpen (pt ptFin) ⊓ V (K ∩ pref t) ≤
              wayAboveOpen (pt ptFin) ⊓ V (pref t) := by
            intro y ⟨hy1, hy2⟩
            refine ⟨hy1, ?_⟩
            rcases mem_finsetBiUnionScottOpen.mp hy2 with ⟨q, hq, hyq⟩
            exact mem_finsetBiUnionScottOpen.mpr ⟨q, (Finset.mem_inter.mp hq).2, hyq⟩
          have hmod1 := subprobReal_modular μ (wayAboveOpen (pt ptFin)) (V (pref t))
          have hmod2 := subprobReal_modular μ (wayAboveOpen (pt ptFin)) (V (K ∩ pref t))
          rw [← hV1] at hmod1
          rw [← hV2] at hmod2
          have hmono := subprobReal_mono μ hinf_le
          dsimp only [w, ptFin] at hmod1 ⊢
          linarith
        · have hinter : K ∩ pref (t + 1) = K ∩ pref t := by
            rw [hpref_succ, Finset.inter_insert_of_notMem hmemK]
          rw [hinter]
          exact hih
    have hprefN : pref N = Finset.univ := by
      ext q; simp [pref]
    simpa [hprefN] using hind N le_rfl
  -- Step 6: block lower bound for every `T : Finset (Fin k)`:
  -- `∑ p with tag p = T, w p ≥ atom T - δ`.
  have hw_block : ∀ T : Finset (Fin k),
      atom T - δ ≤ ∑ p ∈ Finset.univ.filter (fun q : Fin N ↦ tag q = T), w p := by
    intro T
    let Q := Finset.univ.filter (fun q : Fin N ↦ tag q = T)
    by_cases hQne : Q.Nonempty
    · obtain ⟨pmin, hpminQ, hmin_le⟩ := Finset.exists_min_image Q (fun q : Fin N ↦ q.1) hQne
      obtain ⟨pmax, hpmaxQ, hmax_ge⟩ := Finset.exists_max_image Q (fun q : Fin N ↦ q.1) hQne
      have hQeq : Q = Finset.univ.filter (fun q : Fin N ↦ pmin.1 ≤ q.1 ∧ q.1 < pmax.1 + 1) := by
        ext q
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hq
          exact ⟨hmin_le q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩),
            Nat.lt_succ_of_le (hmax_ge q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩))⟩
        · rintro ⟨h1, h2⟩
          have h1' : pmin ≤ q := h1
          have h2' : q ≤ pmax := Nat.lt_succ_iff.mp h2
          have htmin : tag pmin = T := (Finset.mem_filter.mp hpminQ).2
          have htmax : tag pmax = T := (Finset.mem_filter.mp hpmaxQ).2
          exact (htag_block h1' h2' (htmin.trans htmax.symm)).trans htmin
      have hQtele : ∑ p ∈ Q, w p =
          subprobReal μ (V (pref (pmax.1 + 1))) - subprobReal μ (V (pref pmin.1)) := by
        rw [hQeq]
        exact hw_tele pmin.1 (pmax.1 + 1)
          (Nat.le_succ_of_le (hmin_le pmax hpmaxQ)) (Nat.succ_le_of_lt pmax.2)
      have hV_union : V (pref (pmax.1 + 1)) = V (pref pmin.1) ⊔ V Q := by
        apply SetLike.ext; intro y
        simp only [V, mem_finsetBiUnionScottOpen, mem_sup_scottOpen, pref, hQeq,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨q, hq, hyq⟩
          by_cases hlt : q.1 < pmin.1
          · exact Or.inl ⟨q, hlt, hyq⟩
          · exact Or.inr ⟨q, ⟨Nat.le_of_not_lt hlt, hq⟩, hyq⟩
        · rintro (⟨q, hq, hyq⟩ | ⟨q, ⟨_, hq⟩, hyq⟩)
          · exact ⟨q, hq.trans (Nat.lt_succ_of_le (hmin_le pmax hpmaxQ)), hyq⟩
          · exact ⟨q, hq, hyq⟩
      have hVQ_eq : V Q = finsetBiUnionScottOpen (Z T) wayAboveOpen := by
        apply SetLike.ext; intro y
        simp only [V, mem_finsetBiUnionScottOpen, Q, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨q, hqT, hyq⟩
          have hmem : pairs[q.1] ∈ pairs := List.getElem_mem q.2
          rcases List.mem_flatMap.mp hmem with ⟨T', _, hz⟩
          rcases List.mem_map.mp hz with ⟨z, hzZ, hEq⟩
          have hT'eq : T' = T := (congrArg Prod.fst hEq).trans hqT
          subst hT'eq
          have hpteq : pt q = z := congrArg Prod.snd hEq.symm
          exact ⟨z, Finset.mem_toList.mp hzZ, hpteq ▸ hyq⟩
        · rintro ⟨z, hzZ, hyz⟩
          have hmem : (T, z) ∈ pairs :=
            List.mem_flatMap.mpr
              ⟨T, hTs_mem T, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hzZ, rfl⟩⟩
          obtain ⟨i, hi, hq⟩ := List.mem_iff_getElem.mp hmem
          refine ⟨⟨i, hi⟩, congrArg Prod.fst hq, ?_⟩
          have hpteq : pt ⟨i, hi⟩ = z := congrArg Prod.snd hq
          rwa [hpteq]
      -- Key intersection bound: `V (pref pmin) ⊓ V Q ≤ Wstr T ⊓ V Q`.
      have hinf_bound : V (pref pmin.1) ⊓ V Q ≤ Wstr T ⊓ V Q := by
        intro y ⟨hyP, hyQ⟩
        refine ⟨?_, hyQ⟩
        rcases mem_finsetBiUnionScottOpen.mp hyP with ⟨q, hqP, hyq⟩
        rcases mem_finsetBiUnionScottOpen.mp hyQ with ⟨p, hpQ, hyp⟩
        have hqp : q < p := lt_of_lt_of_le (Finset.mem_filter.mp hqP).2
          (hmin_le p hpQ)
        have htagp : tag p = T := (Finset.mem_filter.mp hpQ).2
        have htag_ne : tag q ≠ T := fun hEq ↦ by
          have hqQ : q ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hEq⟩
          have := hmin_le q hqQ
          exact not_lt_of_ge this (Finset.mem_filter.mp hqP).2
        have hcard : T.card ≤ (tag q).card := htagp ▸ htag_card_mono hqp
        have hnsub : ¬ tag q ⊆ T := fun hsub ↦
          htag_ne (Finset.eq_of_subset_of_card_le hsub hcard)
        obtain ⟨j, hjq, hjT⟩ := Finset.not_subset.mp hnsub
        have hptq_Uj : pt q ∈ U j := (hcell_iff (tag q) (pt q)).mp (hpt_cell q) j |>.mpr hjq
        have hy_Uj : y ∈ U j := (U j).isUpper (mem_wayAboveOpen.mp hyq).le hptq_Uj
        have hy_WT : y ∈ W T := (W T).isUpper (mem_wayAboveOpen.mp hyp).le (htagp ▸ hpt_cell p).1
        exact ⟨hy_WT, mem_finsetBiUnionScottOpen.mpr
          ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjT⟩, hy_Uj⟩⟩
      have hmod1 := subprobReal_modular μ (V (pref pmin.1)) (V Q)
      rw [← hV_union] at hmod1
      have hmod2 := subprobReal_modular μ (Wstr T) (V Q)
      have hmono := subprobReal_mono μ hinf_bound
      have happ := hZapprox T
      rw [← hVQ_eq] at happ
      rw [hQtele]
      dsimp only [atom]
      linarith
    · have hQe : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hQne
      have hZe : Z T = ∅ := by
        by_contra hZne
        obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hZne
        have hmem : (T, z) ∈ pairs :=
          List.mem_flatMap.mpr ⟨T, hTs_mem T, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩⟩
        obtain ⟨i, hi, hq⟩ := List.mem_iff_getElem.mp hmem
        have hqQ : (⟨i, hi⟩ : Fin N) ∈ Q :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hq⟩
        rw [hQe] at hqQ
        exact Finset.notMem_empty _ hqQ
      have hbot : finsetBiUnionScottOpen (Z T) wayAboveOpen = ⊥ := by
        rw [hZe]; apply SetLike.ext; intro y; simp
      have happ := hZapprox T
      rw [hbot] at happ
      have hsup_bot : Wstr T ⊔ ⊥ = Wstr T := by apply SetLike.ext; intro y; simp
      rw [hsup_bot] at happ
      change atom T - δ ≤ ∑ p ∈ Q, w p
      rw [hQe, Finset.sum_empty]
      dsimp only [atom]
      linarith
  -- Step 7: scale by `lam ∈ (0, 1)` with `1 - lam ≤ ε / 2` and filter `w p > 0`.
  let lam : ℝ := max (1 / 2) (1 - ε / 2)
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlam_lt_one : lam < 1 := max_lt (by norm_num) (by linarith)
  have hone_sub_lam : 1 - lam ≤ ε / 2 := by
    have : 1 - ε / 2 ≤ lam := le_max_right _ _
    linarith
  let Ppos := (Finset.univ : Finset (Fin N)).filter (fun p ↦ 0 < w p)
  let e : Fin Ppos.card ≃ Ppos := (Fintype.equivFinOfCardEq (Fintype.card_coe Ppos)).symm
  let r' : Fin Ppos.card → ℝ := fun a ↦ lam * w (e a).1
  let x' : Fin Ppos.card → L := fun a ↦ pt (e a).1
  have hr'pos : ∀ a, 0 < r' a := fun a ↦
    mul_pos hlam_pos (Finset.mem_filter.mp (e a).2).2
  have hr'sum : ∑ a : Fin Ppos.card, r' a ≤ 1 := by
    have h1 : ∑ a : Fin Ppos.card, r' a = lam * ∑ p ∈ Ppos, w p := by
      rw [Finset.mul_sum, ← Finset.sum_attach Ppos (fun p ↦ lam * w p), ← Finset.univ_eq_attach]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [h1]
    have h2 : ∑ p ∈ Ppos, w p ≤ 1 := (hw_poly Ppos).trans (subprobReal_le_one μ _)
    calc lam * ∑ p ∈ Ppos, w p ≤ 1 * 1 :=
          mul_le_mul (le_of_lt hlam_lt_one) h2 (Finset.sum_nonneg fun p _ ↦ hw_nn p) zero_le_one
      _ = 1 := one_mul 1
  let σ := subprobSimpleVal Finset.univ r' (fun a _ ↦ le_of_lt (hr'pos a)) hr'sum x'
  refine ⟨σ, ⟨Ppos.card, r', hr'pos, hr'sum, x', rfl, ?_⟩, ?_⟩
  · intro S hSne
    let K : Finset (Fin N) := S.image (fun a ↦ (e a).1)
    have hsumK : ∑ a ∈ S, r' a = lam * ∑ p ∈ K, w p := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_image fun a _ b _ hab ↦ e.injective (Subtype.ext hab)
    have hKpos : 0 < ∑ p ∈ K, w p := by
      obtain ⟨a₀, ha₀⟩ := hSne
      refine Finset.sum_pos (fun p hp ↦ ?_) ⟨(e a₀).1, Finset.mem_image_of_mem _ ha₀⟩
      rcases Finset.mem_image.mp hp with ⟨a, _, rfl⟩
      exact (Finset.mem_filter.mp (e a).2).2
    have hVeq : finsetBiUnionScottOpen S (fun a ↦ wayAboveOpen (x' a)) = V K := by
      apply SetLike.ext; intro y
      simp only [V, K, x', mem_finsetBiUnionScottOpen, Finset.mem_image]
      constructor
      · rintro ⟨a, ha, hya⟩; exact ⟨(e a).1, ⟨a, ha, rfl⟩, hya⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, hya⟩; exact ⟨a, ha, hya⟩
    rw [hVeq]
    have hlt_real : ∑ a ∈ S, r' a < subprobReal μ (V K) := by
      rw [hsumK]
      have h1 : lam * ∑ p ∈ K, w p < 1 * ∑ p ∈ K, w p :=
        mul_lt_mul_of_pos_right hlam_lt_one hKpos
      rw [one_mul] at h1
      exact h1.trans_le (hw_poly K)
    have hfin : μ.1 (V K) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((μ.1.monotone (le_top_scottOpen _)).trans μ.2)
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
      (Finset.sum_nonneg fun a _ ↦ le_of_lt (hr'pos a)) hlt_real)).mpr hlt_real
  · intro j
    let ℱj : Finset (Finset (Fin k)) := Finset.univ.filter (fun T ↦ j ∈ T)
    have hℱj_up : ∀ T ∈ ℱj, ∀ T' : Finset (Fin k), T ⊆ T' → T' ∈ ℱj := fun T hT T' hTT' ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ T', hTT' (Finset.mem_filter.mp hT).2⟩
    have hO_eq : finsetBiUnionScottOpen ℱj W = U j := by
      apply SetLike.ext; intro y
      simp only [mem_finsetBiUnionScottOpen, ℱj, W, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_finsetBiInterScottOpen]
      exact ⟨fun ⟨T, hjT, hyT⟩ ↦ hyT j hjT,
        fun hyj ↦ ⟨{j}, Finset.mem_singleton_self j, fun i hi ↦ by
          rw [Finset.mem_singleton.mp hi]; exact hyj⟩⟩
    have hμUj : subprobReal μ (U j) = ∑ T ∈ ℱj, atom T := by
      rw [← hO_eq]
      exact atom_mass_sum_eq μ U ℱj hℱj_up
    have hσUj : subprobReal σ (U j) = lam * ∑ p ∈ Finset.univ.filter (fun q : Fin N ↦ pt q ∈ U j),
        w p := by
      dsimp only [subprobReal, σ]
      rw [subprobSimpleVal_toReal]
      have h1 : ∑ a ∈ Finset.univ.filter (fun a : Fin Ppos.card ↦ x' a ∈ U j), r' a =
          lam * ∑ p ∈ Ppos.filter (fun q : Fin N ↦ pt q ∈ U j), w p := by
        rw [Finset.mul_sum]
        have hbi : ∑ a ∈ Finset.univ.filter (fun a : Fin Ppos.card ↦ x' a ∈ U j),
            lam * w (e a).1 =
            ∑ a : Fin Ppos.card, if pt (e a).1 ∈ U j then lam * w (e a).1 else 0 := by
          rw [Finset.sum_filter]
        rw [hbi, Finset.sum_filter, ← Finset.sum_attach Ppos
          (fun p ↦ if pt p ∈ U j then lam * w p else 0), ← Finset.univ_eq_attach]
        exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      rw [h1]
      congr 1
      refine Finset.sum_subset (fun q hq ↦ ?_) (fun q hq hnot ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp hq).2⟩
      · have hnotpos : ¬ 0 < w q := fun hp ↦ hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q, hp⟩, (Finset.mem_filter.mp hq).2⟩)
        linarith [hw_nn q]
    have hpt_Uj : Finset.univ.filter (fun q : Fin N ↦ pt q ∈ U j) =
        ℱj.biUnion (fun T ↦ Finset.univ.filter (fun q : Fin N ↦ tag q = T)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, ℱj]
      rw [(hcell_iff (tag q) (pt q)).mp (hpt_cell q) j]
      exact ⟨fun h ↦ ⟨tag q, h, rfl⟩, fun ⟨_, hT, hEq⟩ ↦ hEq ▸ hT⟩
    have hdisj : (ℱj : Set (Finset (Fin k))).PairwiseDisjoint
        (fun T ↦ Finset.univ.filter (fun q : Fin N ↦ tag q = T)) := by
      intro T₁ _ T₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact hne ((Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2)
    have hsum_ge : subprobReal μ (U j) - ε / 2 ≤
        ∑ p ∈ Finset.univ.filter (fun q : Fin N ↦ pt q ∈ U j), w p := by
      rw [hpt_Uj, Finset.sum_biUnion hdisj]
      have h1 : ∑ T ∈ ℱj, (atom T - δ) ≤
          ∑ T ∈ ℱj, ∑ p ∈ Finset.univ.filter (fun q : Fin N ↦ tag q = T), w p :=
        Finset.sum_le_sum fun T _ ↦ hw_block T
      rw [Finset.sum_sub_distrib, ← hμUj, Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_le : (ℱj.card : ℝ) ≤ (2 ^ k : ℝ) := by
        have h2 : ℱj.card ≤ (Finset.univ : Finset (Finset (Fin k))).card :=
          Finset.card_le_card (Finset.subset_univ _)
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h2
        exact_mod_cast h2
      have hδbound : (ℱj.card : ℝ) * δ ≤ ε / 2 := by
        calc (ℱj.card : ℝ) * δ ≤ (2 ^ k : ℝ) * δ :=
              mul_le_mul_of_nonneg_right hcard_le (le_of_lt hδpos)
          _ = ε / 2 := by dsimp only [δ]; field_simp
      linarith
    rw [hσUj]
    have hmul : lam * (subprobReal μ (U j) - ε / 2) ≤
        lam * ∑ p ∈ Finset.univ.filter (fun q : Fin N ↦ pt q ∈ U j), w p :=
      mul_le_mul_of_nonneg_left hsum_ge (le_of_lt hlam_pos)
    have hmu_le1 := subprobReal_le_one μ (U j)
    have halg : subprobReal μ (U j) - ε ≤ lam * (subprobReal μ (U j) - ε / 2) := by
      nlinarith
    exact halg.trans hmul

/-- Helper: `simpleApproxSet μ` is nonempty, directed, and has LUB `μ`. -/
private theorem isLUB_simpleApproxSet (μ : SubprobValuation L) :
    (simpleApproxSet μ).Nonempty ∧ DirectedOn (· ≤ ·) (simpleApproxSet μ) ∧
      IsLUB (simpleApproxSet μ) μ := by
  classical
  refine ⟨⟨subprobZero, 0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp, Fin.elim0,
    by apply Subtype.ext; apply DFunLike.ext; intro U; simp [subprobSimpleVal_apply],
    fun S hS ↦ by exfalso; obtain ⟨i, _⟩ := hS; exact Fin.elim0 i⟩, ?_, ?_, ?_⟩
  · -- Directedness
    rintro σ₁ ⟨n₁, r₁, hr₁, hsum₁, x₁, rfl, hlt₁⟩ σ₂ ⟨n₂, r₂, hr₂, hsum₂, x₂, rfl, hlt₂⟩
    let S₁ := (Finset.univ : Finset (Finset (Fin n₁))).filter Finset.Nonempty
    let S₂ := (Finset.univ : Finset (Finset (Fin n₂))).filter Finset.Nonempty
    let U₁ : S₁ → ScottOpen L := fun S ↦ finsetBiUnionScottOpen S.1 (fun i ↦ wayAboveOpen (x₁ i))
    let U₂ : S₂ → ScottOpen L := fun T ↦ finsetBiUnionScottOpen T.1 (fun j ↦ wayAboveOpen (x₂ j))
    let gap₁ : S₁ → ℝ := fun S ↦ subprobReal μ (U₁ S) - ∑ i ∈ S.1, r₁ i
    let gap₂ : S₂ → ℝ := fun T ↦ subprobReal μ (U₂ T) - ∑ j ∈ T.1, r₂ j
    have hgap₁_pos : ∀ S : S₁, 0 < gap₁ S := fun S ↦ by
      have hlt := hlt₁ S.1 (Finset.mem_filter.mp S.2).2
      have hfin : μ.1 (U₁ S) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top ((μ.1.monotone (le_top_scottOpen _)).trans μ.2)
      have hreal : ∑ i ∈ S.1, r₁ i < subprobReal μ (U₁ S) := by
        rw [← ENNReal.ofReal_toReal hfin] at hlt
        by_contra hle
        exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (not_lt.mp hle)) hlt
      dsimp only [gap₁]; linarith
    have hgap₂_pos : ∀ T : S₂, 0 < gap₂ T := fun T ↦ by
      have hlt := hlt₂ T.1 (Finset.mem_filter.mp T.2).2
      have hfin : μ.1 (U₂ T) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top ((μ.1.monotone (le_top_scottOpen _)).trans μ.2)
      have hreal : ∑ j ∈ T.1, r₂ j < subprobReal μ (U₂ T) := by
        rw [← ENNReal.ofReal_toReal hfin] at hlt
        by_contra hle
        exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (not_lt.mp hle)) hlt
      dsimp only [gap₂]; linarith
    let gaps : Finset ℝ :=
      insert 1 ((Finset.univ.image gap₁) ∪ (Finset.univ.image gap₂))
    have hgaps_ne : gaps.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
    obtain ⟨ε, hεmem, hεmin⟩ := Finset.exists_min_image gaps id hgaps_ne
    have hεpos : 0 < ε := by
      rcases Finset.mem_insert.mp hεmem with rfl | hmem
      · exact one_pos
      · rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨S, _, rfl⟩; exact hgap₁_pos S
        · rcases Finset.mem_image.mp h2 with ⟨T, _, rfl⟩; exact hgap₂_pos T
    let e : Fin (Fintype.card (S₁ ⊕ S₂)) ≃ S₁ ⊕ S₂ := (Fintype.equivFin (S₁ ⊕ S₂)).symm
    let U : Fin (Fintype.card (S₁ ⊕ S₂)) → ScottOpen L :=
      fun k ↦ Sum.elim U₁ U₂ (e k)
    obtain ⟨σ₃, hσ₃, happrox⟩ := exists_simpleApprox_finset μ U hεpos
    refine ⟨σ₃, hσ₃, fun V ↦ ?_, fun V ↦ ?_⟩
    · -- `σ₁ V ≤ σ₃ V`
      let S := Finset.univ.filter (fun i : Fin n₁ ↦ x₁ i ∈ V)
      by_cases hSne : S.Nonempty
      · let S' : S₁ := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne⟩⟩
        have hεle : ε ≤ gap₁ S' := hεmin (gap₁ S')
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _
            (Finset.mem_univ S'))))
        have hUsub : U₁ S' ≤ V := fun y hy ↦ by
          rcases mem_finsetBiUnionScottOpen.mp hy with ⟨i, hiS, hiy⟩
          exact V.isUpper (mem_wayAboveOpen.mp hiy).le (Finset.mem_filter.mp hiS).2
        have ha := happrox (e.symm (Sum.inl S'))
        simp only [U, Equiv.apply_symm_apply, Sum.elim_inl] at ha
        have hreal : subprobReal (subprobSimpleVal Finset.univ r₁
            (fun i _ ↦ le_of_lt (hr₁ i)) hsum₁ x₁) V ≤ subprobReal σ₃ V := by
          dsimp only [subprobReal] at ha ⊢
          rw [subprobSimpleVal_toReal]
          have hmono := subprobReal_mono σ₃ hUsub
          dsimp only [subprobReal] at hmono
          dsimp only [gap₁, subprobReal, S'] at hεle
          linarith
        have hf1 : (subprobSimpleVal Finset.univ r₁ (fun i _ ↦ le_of_lt (hr₁ i)) hsum₁ x₁).1 V ≠
            ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
          (((subprobSimpleVal Finset.univ r₁ (fun i _ ↦ le_of_lt (hr₁ i)) hsum₁ x₁).1.monotone
            (le_top_scottOpen V)).trans
            (subprobSimpleVal Finset.univ r₁ (fun i _ ↦ le_of_lt (hr₁ i)) hsum₁ x₁).2)
        have hf3 : σ₃.1 V ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top ((σ₃.1.monotone (le_top_scottOpen V)).trans σ₃.2)
        exact (ENNReal.toReal_le_toReal hf1 hf3).mp hreal
      · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        dsimp only
        rw [subprobSimpleVal_apply_ofReal]
        change ENNReal.ofReal (∑ i ∈ S, r₁ i) ≤ σ₃.1 V
        rw [hSe]; simp
    · -- `σ₂ V ≤ σ₃ V`
      let T := Finset.univ.filter (fun j : Fin n₂ ↦ x₂ j ∈ V)
      by_cases hTne : T.Nonempty
      · let T' : S₂ := ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTne⟩⟩
        have hεle : ε ≤ gap₂ T' := hεmin (gap₂ T')
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_univ T'))))
        have hUsub : U₂ T' ≤ V := fun y hy ↦ by
          rcases mem_finsetBiUnionScottOpen.mp hy with ⟨j, hjT, hjy⟩
          exact V.isUpper (mem_wayAboveOpen.mp hjy).le (Finset.mem_filter.mp hjT).2
        have ha := happrox (e.symm (Sum.inr T'))
        simp only [U, Equiv.apply_symm_apply, Sum.elim_inr] at ha
        have hreal : subprobReal (subprobSimpleVal Finset.univ r₂
            (fun j _ ↦ le_of_lt (hr₂ j)) hsum₂ x₂) V ≤ subprobReal σ₃ V := by
          dsimp only [subprobReal] at ha ⊢
          rw [subprobSimpleVal_toReal]
          have hmono := subprobReal_mono σ₃ hUsub
          dsimp only [subprobReal] at hmono
          dsimp only [gap₂, subprobReal, T'] at hεle
          linarith
        have hf2 : (subprobSimpleVal Finset.univ r₂ (fun j _ ↦ le_of_lt (hr₂ j)) hsum₂ x₂).1 V ≠
            ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
          (((subprobSimpleVal Finset.univ r₂ (fun j _ ↦ le_of_lt (hr₂ j)) hsum₂ x₂).1.monotone
            (le_top_scottOpen V)).trans
            (subprobSimpleVal Finset.univ r₂ (fun j _ ↦ le_of_lt (hr₂ j)) hsum₂ x₂).2)
        have hf3 : σ₃.1 V ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top ((σ₃.1.monotone (le_top_scottOpen V)).trans σ₃.2)
        exact (ENNReal.toReal_le_toReal hf2 hf3).mp hreal
      · have hTe : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
        dsimp only
        rw [subprobSimpleVal_apply_ofReal]
        change ENNReal.ofReal (∑ j ∈ T, r₂ j) ≤ σ₃.1 V
        rw [hTe]; simp
  · -- Upper bound
    intro σ hσ
    exact (wayBelow_of_mem_simpleApproxSet hσ).le
  · -- Least upper bound
    intro ν hν V
    have hfinμ : μ.1 V ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((μ.1.monotone (le_top_scottOpen V)).trans μ.2)
    have hfinν : ν.1 V ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((ν.1.monotone (le_top_scottOpen V)).trans ν.2)
    have hreal : subprobReal μ V ≤ subprobReal ν V := by
      by_contra hlt
      push Not at hlt
      let ε := (subprobReal μ V - subprobReal ν V) / 2
      have hεpos : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨σ, hσ, ha⟩ := exists_simpleApprox_finset μ (fun _ : Fin 1 ↦ V) hεpos
      have ha0 := ha 0
      have hσν : subprobReal σ V ≤ subprobReal ν V :=
        ENNReal.toReal_mono hfinν (hν hσ V)
      dsimp only [ε] at ha0
      linarith
    exact (ENNReal.toReal_le_toReal hfinμ hfinν).mp hreal

/-- Jones's Simple Valuation Basis Theorem (`main.tex:700`): simple valuations form a basis for
`𝒱_{≤ 1}(L)`, and hence `𝒱_{≤ 1}(L)` is a domain. -/
theorem isBasis_simpleValuations :
    IsBasis { σ : SubprobValuation L | IsSimpleValuation σ } := by
  refine isBasis_of_directed_subsets simpleApproxSet ?_
    (fun μ ↦ (isLUB_simpleApproxSet μ).1)
    (fun μ ↦ (isLUB_simpleApproxSet μ).2.1)
    (fun μ ↦ (isLUB_simpleApproxSet μ).2.2)
  intro μ σ hσ
  refine ⟨wayBelow_of_mem_simpleApproxSet hσ, ?_⟩
  rcases hσ with ⟨n, r, hr, hsum, x, rfl, _⟩
  exact ⟨n, r, hr, hsum, x, rfl⟩

/-- `𝒱_{≤ 1}(L)` is a continuous poset (hence a domain). -/
instance instIsContinuousPosetSubprobValuation : IsContinuousPoset (SubprobValuation L) :=
  isContinuousPoset_iff_exists_basis.mpr ⟨_, isBasis_simpleValuations⟩

/-- `𝒱_{≤ 1}(L)` is a domain. -/
instance instIsDomainSubprobValuation : IsDomain (SubprobValuation L) where

/-- Way-below characterization for simple valuations (`main.tex:701`): a simple valuation
`∑_{i ∈ I} r_i δ_{x_i}` (with `r_i > 0`) is way-below `μ` in `𝒱_{≤ 1}(L)` iff for every nonempty
`S ⊆ I`, `∑_{i ∈ S} r_i < μ(⋃_{i ∈ S} ↟ x_i)`. -/
theorem simpleValuation_wayBelow_iff {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hsum : ∑ i, r i ≤ 1) {x : Fin n → L} {μ : SubprobValuation L} :
    WayBelow (subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x) μ ↔
      ∀ S : Finset (Fin n), S.Nonempty →
        ENNReal.ofReal (∑ i ∈ S, r i) <
          μ.1 (finsetBiUnionScottOpen S (fun i ↦ wayAboveOpen (x i))) := by
  classical
  constructor
  · intro hwb S hSne
    obtain ⟨hne, hdir, hlub⟩ := isLUB_simpleApproxSet μ
    obtain ⟨σ', ⟨m, s, hs, hsum', y, rfl, hlt'⟩, hle⟩ := hwb hne hdir hlub le_rfl
    obtain ⟨t, ht0, hrow, hcol, hsupp⟩ :=
      (splitting_lemma (fun i ↦ le_of_lt (hr i)) (fun j ↦ le_of_lt (hs j)) hsum hsum').mp hle
    let T := Finset.univ.filter (fun j : Fin m ↦ ∃ i ∈ S, 0 < t i j)
    have hTne : T.Nonempty := by
      obtain ⟨i₀, hi₀S⟩ := hSne
      by_contra hTe
      have hT0 : ∀ j : Fin m, t i₀ j = 0 := fun j ↦ by
        have hnot : ¬ 0 < t i₀ j := fun hp ↦
          hTe ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, i₀, hi₀S, hp⟩⟩
        linarith [ht0 i₀ j]
      have := hrow i₀
      simp [hT0] at this
      linarith [hr i₀]
    have hUsub : finsetBiUnionScottOpen T (fun j ↦ wayAboveOpen (y j)) ≤
        finsetBiUnionScottOpen S (fun i ↦ wayAboveOpen (x i)) := by
      intro z hz
      rcases mem_finsetBiUnionScottOpen.mp hz with ⟨j, hjT, hzj⟩
      obtain ⟨i, hiS, htpos⟩ := (Finset.mem_filter.mp hjT).2
      exact mem_finsetBiUnionScottOpen.mpr
        ⟨i, hiS, mem_wayAboveOpen.mpr
          (WayBelow.le_trans (hsupp i j (ne_of_gt htpos)) (mem_wayAboveOpen.mp hzj))⟩
    have hsum_le : ∑ i ∈ S, r i ≤ ∑ j ∈ T, s j := by
      calc ∑ i ∈ S, r i
          = ∑ i ∈ S, ∑ j : Fin m, t i j := Finset.sum_congr rfl fun i _ ↦ (hrow i).symm
        _ = ∑ j : Fin m, ∑ i ∈ S, t i j := Finset.sum_comm
        _ = ∑ j ∈ T, ∑ i ∈ S, t i j := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjnot ↦
              Finset.sum_eq_zero fun i hiS ↦ ?_
            have hnot : ¬ 0 < t i j := fun hp ↦
              hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hiS, hp⟩)
            linarith [ht0 i j]
        _ ≤ ∑ j ∈ T, s j := Finset.sum_le_sum fun j _ ↦
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              (fun i _ _ ↦ ht0 i j)).trans (hcol j)
    exact ((ENNReal.ofReal_le_ofReal hsum_le).trans_lt (hlt' T hTne)).trans_le (μ.1.monotone hUsub)
  · intro hlt
    exact wayBelow_of_mem_simpleApproxSet ⟨n, r, hr, hsum, x, rfl, hlt⟩

/-- Remark `SimpValuaApprox` (`main.tex:704-707`): if `r_i' < r_i` and `x_i' ≪ x_i` for all
`i ∈ I`, then `∑_{i ∈ I} r_i' δ_{x_i'} ≪ ∑_{i ∈ I} r_i δ_{x_i}`. -/
theorem simpleValuation_wayBelow_of_lt_wayBelow {n : ℕ} {r' r : Fin n → ℝ}
    (hr' : ∀ i, 0 < r' i) (hr : ∀ i, 0 ≤ r i) (hsum' : ∑ i, r' i ≤ 1) (hsum : ∑ i, r i ≤ 1)
    {x' x : Fin n → L} (hlt : ∀ i, r' i < r i) (hwb : ∀ i, WayBelow (x' i) (x i)) :
    WayBelow (subprobSimpleVal Finset.univ r' (fun i _ ↦ le_of_lt (hr' i)) hsum' x')
      (subprobSimpleVal Finset.univ r (fun i _ ↦ hr i) hsum x) := by
  classical
  rw [simpleValuation_wayBelow_iff hr' hsum']
  intro S hSne
  let US := finsetBiUnionScottOpen S (fun i ↦ wayAboveOpen (x' i))
  rw [subprobSimpleVal_apply_ofReal]
  have hSsub : S ⊆ Finset.univ.filter (fun i : Fin n ↦ x i ∈ US) := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      mem_finsetBiUnionScottOpen.mpr ⟨i, hi, mem_wayAboveOpen.mpr (hwb i)⟩⟩
  have h1 : ∑ i ∈ S, r' i < ∑ i ∈ S, r i :=
    Finset.sum_lt_sum_of_nonempty hSne fun i _ ↦ hlt i
  have h2 : ∑ i ∈ S, r i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ∈ US), r i :=
    Finset.sum_le_sum_of_subset_of_nonneg hSsub fun i _ _ ↦ hr i
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
    (Finset.sum_nonneg fun i _ ↦ le_of_lt (hr' i)) (h1.trans_le h2))).mpr (h1.trans_le h2)

/-- Scalar multiplication `t • _` preserves `WayBelow` on `𝒱_{≤ 1}(L)` (`main.tex:702`). -/
theorem wayBelow_subprobSMul (t : unitInterval) {ν μ : SubprobValuation L} (h : WayBelow ν μ) :
    WayBelow (subprobSMul t ν) (subprobSMul t μ) := by
  classical
  by_cases ht0 : t.1 = 0
  · have hzero : subprobSMul t ν = subprobZero := by
      apply Subtype.ext; apply DFunLike.ext; intro U; simp [subprobSMul_apply, ht0]
    rw [hzero]
    exact subprobZero_wayBelow _
  · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    obtain ⟨hne, hdir, hlub⟩ := isLUB_simpleApproxSet μ
    obtain ⟨σ, ⟨n, r, hr, hsum, x, rfl, hlt⟩, hνσ⟩ := h hne hdir hlub le_rfl
    have hmono : subprobSMul t ν ≤
        subprobSMul t (subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x) := by
      intro U
      dsimp only
      rw [subprobSMul_apply, subprobSMul_apply]
      exact mul_le_mul_right (hνσ U) _
    refine WayBelow.le_trans hmono ?_
    have hr' : ∀ i, 0 < t.1 * r i := fun i ↦ mul_pos htpos (hr i)
    have hsum' : ∑ i, t.1 * r i ≤ 1 := by
      rw [← Finset.mul_sum]
      calc t.1 * ∑ i, r i ≤ 1 * 1 := mul_le_mul t.2.2 hsum
            (Finset.sum_nonneg fun i _ ↦ le_of_lt (hr i)) zero_le_one
        _ = 1 := one_mul 1
    have heq : subprobSMul t (subprobSimpleVal Finset.univ r (fun i _ ↦ le_of_lt (hr i)) hsum x) =
        subprobSimpleVal Finset.univ (fun i ↦ t.1 * r i) (fun i _ ↦ le_of_lt (hr' i)) hsum' x := by
      apply Subtype.ext; apply DFunLike.ext; intro U
      rw [subprobSMul_apply, subprobSimpleVal_apply, subprobSimpleVal_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hxi : x i ∈ U
      · simp [hxi, ENNReal.ofReal_mul t.2.1]
      · simp [hxi]
    rw [heq, simpleValuation_wayBelow_iff hr' hsum']
    intro S hSne
    rw [← Finset.mul_sum, ENNReal.ofReal_mul t.2.1, subprobSMul_apply]
    have h1 := hlt S hSne
    have hft : ENNReal.ofReal t.1 ≠ 0 := by
      intro hz; linarith [ENNReal.ofReal_eq_zero.mp hz]
    exact ENNReal.mul_lt_mul_right hft ENNReal.ofReal_ne_top h1

/-- Convex combination `+_t` preserves `WayBelow` on `𝒱_{≤ 1}(L)` (`main.tex:702`). -/
theorem wayBelow_subprobBary (t : unitInterval) {ν₁ μ₁ ν₂ μ₂ : SubprobValuation L}
    (h₁ : WayBelow ν₁ μ₁) (h₂ : WayBelow ν₂ μ₂) :
    WayBelow (subprobBary t ν₁ ν₂) (subprobBary t μ₁ μ₂) := by
  classical
  by_cases ht0 : t.1 = 0
  · have hEq : ∀ a b : SubprobValuation L, subprobBary t a b = b := fun a b ↦ by
      apply Subtype.ext; apply DFunLike.ext; intro U; simp [subprobBary_apply, ht0]
    rw [hEq, hEq]; exact h₂
  · by_cases ht1 : t.1 = 1
    · have hEq : ∀ a b : SubprobValuation L, subprobBary t a b = a := fun a b ↦ by
        apply Subtype.ext; apply DFunLike.ext; intro U; simp [subprobBary_apply, ht1]
      rw [hEq, hEq]; exact h₁
    · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have h1tpos : 0 < 1 - t.1 := sub_pos.mpr (lt_of_le_of_ne t.2.2 ht1)
      obtain ⟨hne₁, hdir₁, hlub₁⟩ := isLUB_simpleApproxSet μ₁
      obtain ⟨σ₁, ⟨n₁, r₁, hr₁, hsum₁, x₁, rfl, hlt₁⟩, hν₁⟩ := h₁ hne₁ hdir₁ hlub₁ le_rfl
      obtain ⟨hne₂, hdir₂, hlub₂⟩ := isLUB_simpleApproxSet μ₂
      obtain ⟨σ₂, ⟨n₂, r₂, hr₂, hsum₂, x₂, rfl, hlt₂⟩, hν₂⟩ := h₂ hne₂ hdir₂ hlub₂ le_rfl
      have hmono : subprobBary t ν₁ ν₂ ≤
          subprobBary t (subprobSimpleVal Finset.univ r₁ (fun i _ ↦ le_of_lt (hr₁ i)) hsum₁ x₁)
            (subprobSimpleVal Finset.univ r₂ (fun j _ ↦ le_of_lt (hr₂ j)) hsum₂ x₂) := by
        intro U
        dsimp only
        rw [subprobBary_apply, subprobBary_apply]
        exact add_le_add (mul_le_mul_right (hν₁ U) _) (mul_le_mul_right (hν₂ U) _)
      refine WayBelow.le_trans hmono ?_
      let e : Fin (n₁ + n₂) ≃ Fin n₁ ⊕ Fin n₂ := finSumFinEquiv.symm
      let r : Fin (n₁ + n₂) → ℝ :=
        fun k ↦ Sum.elim (fun i ↦ t.1 * r₁ i) (fun j ↦ (1 - t.1) * r₂ j) (e k)
      let x : Fin (n₁ + n₂) → L := fun k ↦ Sum.elim x₁ x₂ (e k)
      have hr : ∀ k, 0 < r k := fun k ↦ by
        dsimp only [r]
        cases e k with
        | inl i => exact mul_pos htpos (hr₁ i)
        | inr j => exact mul_pos h1tpos (hr₂ j)
      have hsum : ∑ k : Fin (n₁ + n₂), r k ≤ 1 := by
        have h1 : ∑ k : Fin (n₁ + n₂), r k =
            ∑ s : Fin n₁ ⊕ Fin n₂, Sum.elim (fun i ↦ t.1 * r₁ i) (fun j ↦ (1 - t.1) * r₂ j) s :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
        rw [h1, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
        nlinarith [t.2.1, t.2.2]
      have heq : subprobBary t
          (subprobSimpleVal Finset.univ r₁ (fun i _ ↦ le_of_lt (hr₁ i)) hsum₁ x₁)
          (subprobSimpleVal Finset.univ r₂ (fun j _ ↦ le_of_lt (hr₂ j)) hsum₂ x₂) =
          subprobSimpleVal Finset.univ r (fun k _ ↦ le_of_lt (hr k)) hsum x := by
        apply Subtype.ext; apply DFunLike.ext; intro U
        rw [subprobBary_apply, subprobSimpleVal_apply, subprobSimpleVal_apply,
          subprobSimpleVal_apply]
        have h1 : ∑ k : Fin (n₁ + n₂), (if x k ∈ U then ENNReal.ofReal (r k) else 0) =
            ∑ s : Fin n₁ ⊕ Fin n₂, if Sum.elim x₁ x₂ s ∈ U then
              ENNReal.ofReal (Sum.elim (fun i ↦ t.1 * r₁ i) (fun j ↦ (1 - t.1) * r₂ j) s)
            else 0 := Fintype.sum_equiv e _ _ fun _ ↦ rfl
        rw [h1, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h : x₁ i ∈ U <;> simp [h, ENNReal.ofReal_mul t.2.1]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h : x₂ j ∈ U <;> simp [h, ENNReal.ofReal_mul (le_of_lt h1tpos)]
      rw [heq, simpleValuation_wayBelow_iff hr hsum]
      intro S hSne
      let S₁ : Finset (Fin n₁) := Finset.univ.filter fun i ↦ e.symm (Sum.inl i) ∈ S
      let S₂ : Finset (Fin n₂) := Finset.univ.filter fun j ↦ e.symm (Sum.inr j) ∈ S
      have hSsum : ∑ k ∈ S, r k = t.1 * ∑ i ∈ S₁, r₁ i + (1 - t.1) * ∑ j ∈ S₂, r₂ j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have h1 : ∑ k ∈ S, r k = ∑ k : Fin (n₁ + n₂), if k ∈ S then r k else 0 := by
          rw [← Finset.sum_filter (s := Finset.univ) (p := fun k ↦ k ∈ S)]; simp
        rw [h1]
        have h2 : ∑ k : Fin (n₁ + n₂), (if k ∈ S then r k else 0) =
            ∑ s : Fin n₁ ⊕ Fin n₂,
              if e.symm s ∈ S then
                Sum.elim (fun i ↦ t.1 * r₁ i) (fun j ↦ (1 - t.1) * r₂ j) s
              else 0 :=
          Fintype.sum_equiv e _ _ fun k ↦ by simp [r]
        rw [h2, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, S₁, S₂, Finset.sum_filter]
      let US := finsetBiUnionScottOpen S (fun k ↦ wayAboveOpen (x k))
      have hU₁ : finsetBiUnionScottOpen S₁ (fun i ↦ wayAboveOpen (x₁ i)) ≤ US := fun y hy ↦ by
        rcases mem_finsetBiUnionScottOpen.mp hy with ⟨i, hi, hyi⟩
        refine mem_finsetBiUnionScottOpen.mpr
          ⟨e.symm (Sum.inl i), (Finset.mem_filter.mp hi).2, ?_⟩
        simpa [x] using hyi
      have hU₂ : finsetBiUnionScottOpen S₂ (fun j ↦ wayAboveOpen (x₂ j)) ≤ US := fun y hy ↦ by
        rcases mem_finsetBiUnionScottOpen.mp hy with ⟨j, hj, hyj⟩
        refine mem_finsetBiUnionScottOpen.mpr
          ⟨e.symm (Sum.inr j), (Finset.mem_filter.mp hj).2, ?_⟩
        simpa [x] using hyj
      have hft : ENNReal.ofReal t.1 ≠ 0 := fun hz ↦ by linarith [ENNReal.ofReal_eq_zero.mp hz]
      have hf1t : ENNReal.ofReal (1 - t.1) ≠ 0 := fun hz ↦ by
        linarith [ENNReal.ofReal_eq_zero.mp hz]
      have hbound₁ : ENNReal.ofReal (t.1 * ∑ i ∈ S₁, r₁ i) ≤ ENNReal.ofReal t.1 * μ₁.1 US := by
        by_cases h1ne : S₁.Nonempty
        · rw [ENNReal.ofReal_mul t.2.1]
          exact le_of_lt ((ENNReal.mul_lt_mul_right hft ENNReal.ofReal_ne_top
            (hlt₁ S₁ h1ne)).trans_le (mul_le_mul_right (μ₁.1.monotone hU₁) _))
        · rw [Finset.not_nonempty_iff_eq_empty.mp h1ne]; simp
      have hbound₂ : ENNReal.ofReal ((1 - t.1) * ∑ j ∈ S₂, r₂ j) ≤
          ENNReal.ofReal (1 - t.1) * μ₂.1 US := by
        by_cases h2ne : S₂.Nonempty
        · rw [ENNReal.ofReal_mul (le_of_lt h1tpos)]
          exact le_of_lt ((ENNReal.mul_lt_mul_right hf1t ENNReal.ofReal_ne_top
            (hlt₂ S₂ h2ne)).trans_le (mul_le_mul_right (μ₂.1.monotone hU₂) _))
        · rw [Finset.not_nonempty_iff_eq_empty.mp h2ne]; simp
      rw [hSsum,
        ENNReal.ofReal_add (mul_nonneg t.2.1 (Finset.sum_nonneg fun i _ ↦ le_of_lt (hr₁ i)))
          (mul_nonneg (le_of_lt h1tpos) (Finset.sum_nonneg fun j _ ↦ le_of_lt (hr₂ j))),
        subprobBary_apply]
      obtain ⟨k₀, hk₀S⟩ := hSne
      cases hk : e k₀ with
      | inl i₀ =>
        have h1ne : S₁.Nonempty :=
          ⟨i₀, Finset.mem_filter.mpr
            ⟨Finset.mem_univ i₀, by rw [← hk, Equiv.symm_apply_apply]; exact hk₀S⟩⟩
        have hstrict₁ : ENNReal.ofReal (t.1 * ∑ i ∈ S₁, r₁ i) < ENNReal.ofReal t.1 * μ₁.1 US := by
          rw [ENNReal.ofReal_mul t.2.1]
          exact (ENNReal.mul_lt_mul_right hft ENNReal.ofReal_ne_top
            (hlt₁ S₁ h1ne)).trans_le (mul_le_mul_right (μ₁.1.monotone hU₁) _)
        exact ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hstrict₁ hbound₂
      | inr j₀ =>
        have h2ne : S₂.Nonempty :=
          ⟨j₀, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j₀, by rw [← hk, Equiv.symm_apply_apply]; exact hk₀S⟩⟩
        have hstrict₂ : ENNReal.ofReal ((1 - t.1) * ∑ j ∈ S₂, r₂ j) <
            ENNReal.ofReal (1 - t.1) * μ₂.1 US := by
          rw [ENNReal.ofReal_mul (le_of_lt h1tpos)]
          exact (ENNReal.mul_lt_mul_right hf1t ENNReal.ofReal_ne_top
            (hlt₂ S₂ h2ne)).trans_le (mul_le_mul_right (μ₂.1.monotone hU₂) _)
        exact ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top hbound₁ hstrict₂

end SimpleValuationBasis

end Papers.arxiv_2503_06036
