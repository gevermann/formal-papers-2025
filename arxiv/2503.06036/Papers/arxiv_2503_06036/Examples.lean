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

public import Papers.arxiv_2503_06036.ConsistentPlotkinIndex
public import Papers.arxiv_2503_06036.ModifyMonad
public import Papers.arxiv_2503_06036.ProbabilisticPower

import Mathlib.Tactic.NormNum

/-!
# Section 5 Closing Example and Non-Vacuity Witnesses (`arXiv:2503.06036`)

This module formalizes the closing example of Section 5 (`main.tex:923-936`) computing
`V^c_{≤ 1}({a, b})` as two unit intervals glued at `0`, together with unconditional
non-degenerate non-vacuity witnesses instantiating all three headline theorems of the paper
(`modifiedKleisliTriple_strong`, `consistentPlotkinIndexPower_free`, and
`consistentProbPower_free`) on genuine non-trivial domains and theories.

## Main definitions
- `Papers.arxiv_2503_06036.DiscreteTwo`: the two-element set `{a, b}` with the discrete order
  (`main.tex:924`).
- `Papers.arxiv_2503_06036.VUnitInterval`: the V-shaped dcpo consisting of two copies of
  `[0, 1]` glued at `0` (`main.tex:925-935`).
- `Papers.arxiv_2503_06036.consistentProbPower_discreteTwo_orderIso`: explicit order
  isomorphism `V^c_{≤ 1}({a, b}) ≃o VUnitInterval` (`main.tex:923-936`).

## Main results
- `Papers.arxiv_2503_06036.nonvacuity_consistentPlotkinIndexPower_free`: non-degenerate
  witness for the Section 4 main theorem.
- `Papers.arxiv_2503_06036.nonvacuity_consistentProbPower_free`: non-degenerate witness for
  the Section 5 main theorem.
- `Papers.arxiv_2503_06036.nonvacuity_modifiedKleisliTriple_strong`: non-degenerate witness
  for the Section 3 strong modified-monad theorem.
-/

public section

namespace Papers.arxiv_2503_06036

open Set

/-! ### 1. Example: `V^c_{≤ 1}({a, b})` (`main.tex:923-936`) -/

section DiscreteTwoExample

/-- The two-element set `{a, b}` equipped with the discrete partial order (`main.tex:924`). -/
@[ext] structure DiscreteTwo : Type where
  /-- Underlying Boolean tag (`false` for `a`, `true` for `b`). -/
  val : Bool
  deriving DecidableEq

/-- Discrete partial order on `DiscreteTwo`: `x ≤ y ↔ x = y`. -/
instance instPartialOrderDiscreteTwo : PartialOrder DiscreteTwo where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- `DiscreteTwo` is nonempty. -/
instance instNonemptyDiscreteTwo : Nonempty DiscreteTwo := ⟨⟨false⟩⟩

/-- Every directed subset of `DiscreteTwo` is a singleton, so `DiscreteTwo` is a dcpo. -/
instance instIsDcpoDiscreteTwo : IsDcpo DiscreteTwo where
  directed_has_lub {D} hne hdir := by
    obtain ⟨x, hx⟩ := hne
    have hsing : ∀ y ∈ D, y = x := fun y hy ↦ by
      obtain ⟨z, _, hxz, hyz⟩ := hdir x hx y hy
      exact hyz.trans hxz.symm
    exact ⟨x, fun y hy ↦ hsing y hy, fun u hu ↦ hu hx⟩

/-- Every element of `DiscreteTwo` is compact (`x ≪ x`), making `DiscreteTwo` a domain. -/
instance instIsDomainDiscreteTwo : IsDomain DiscreteTwo where
  toIsDcpo := inferInstance
  toIsContinuousPoset :=
    isContinuousPoset_iff_exists_basis.mpr ⟨univ, by
      refine isBasis_of_directed_subsets (fun x : DiscreteTwo ↦ {x})
        (fun x y hy ↦ ?_) (fun x ↦ singleton_nonempty x)
        (fun x a ha b hb ↦ by
          rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]
          exact ⟨x, rfl, le_rfl, le_rfl⟩) (fun x ↦ isLUB_singleton)
      rw [mem_singleton_iff.mp hy]
      refine ⟨fun D s hne _ hDs hxs ↦ ?_, trivial⟩
      obtain ⟨d, hd⟩ := hne
      have hds : d = s := hDs.1 hd
      exact ⟨d, hd, hxs.trans hds.symm⟩⟩

/-- The V-shaped dcpo in the diagram of `V^c_{≤ 1}({a, b})` (`main.tex:925-935`): two copies of
`[0, 1]` glued at `0`. -/
@[ext] structure VUnitInterval : Type where
  /-- Arm selector (`false` = `δ_a` arm, `true` = `δ_b` arm). -/
  arm : Bool
  /-- Height in `[0, 1]`. -/
  weight : unitInterval
  /-- Canonical tag at the bottom element `0`. -/
  zero_arm : weight.1 = 0 → arm = false

/-- Order on `VUnitInterval`: `0` lies below both arms, and elements on the same arm are ordered
by height. -/
instance instPartialOrderVUnitInterval : PartialOrder VUnitInterval where
  le p q := p.weight.1 = 0 ∨ (p.arm = q.arm ∧ p.weight ≤ q.weight)
  le_refl p := Or.inr ⟨rfl, le_rfl⟩
  le_trans p q r hpq hqr := by
    rcases hpq with hp0 | ⟨hpqa, hpqw⟩
    · exact Or.inl hp0
    · rcases hqr with hq0 | ⟨hqra, hqrw⟩
      · exact Or.inl (le_antisymm ((show p.weight.1 ≤ q.weight.1 from hpqw).trans hq0.le)
          p.weight.2.1)
      · exact Or.inr ⟨hpqa.trans hqra, hpqw.trans hqrw⟩
  le_antisymm p q hpq hqp := by
    rcases hpq with hp0 | ⟨hpqa, hpqw⟩
    · rcases hqp with hq0 | ⟨_, hqpw⟩
      · exact VUnitInterval.ext ((p.zero_arm hp0).trans (q.zero_arm hq0).symm)
          (Subtype.ext (hp0.trans hq0.symm))
      · have hq0 : q.weight.1 = 0 :=
          le_antisymm ((show q.weight.1 ≤ p.weight.1 from hqpw).trans hp0.le) q.weight.2.1
        exact VUnitInterval.ext ((p.zero_arm hp0).trans (q.zero_arm hq0).symm)
          (Subtype.ext (hp0.trans hq0.symm))
    · rcases hqp with hq0 | ⟨_, hqpw⟩
      · have hp0 : p.weight.1 = 0 :=
          le_antisymm ((show p.weight.1 ≤ q.weight.1 from hpqw).trans hq0.le) p.weight.2.1
        exact VUnitInterval.ext ((p.zero_arm hp0).trans (q.zero_arm hq0).symm)
          (Subtype.ext (hp0.trans hq0.symm))
      · exact VUnitInterval.ext hpqa (le_antisymm hpqw hqpw)

/-- Every singleton `{b}` is Scott open in `DiscreteTwo`. -/
private def discreteTwoSingleton (b : Bool) : ScottOpen DiscreteTwo where
  carrier := {⟨b⟩}
  isUpper := by rintro x y hxy rfl; exact hxy.symm
  dirSupInacc := fun {D} {s} hne _ hlub hs ↦ by
    obtain ⟨d, hd⟩ := hne
    have hds : d = s := hlub.1 hd
    exact ⟨d, hd, hds.trans hs⟩

private theorem mem_discreteTwoSingleton (b : Bool) (x : DiscreteTwo) :
    x ∈ discreteTwoSingleton b ↔ x = ⟨b⟩ := by
  rw [← mem_scottOpen_carrier]; rfl

/-- Helper: every `μ ∈ V^c_{≤ 1}(DiscreteTwo)` vanishes on at least one of the two singletons. -/
private theorem consistentProbPower_discreteTwo_support (μ : ConsistentProbPower DiscreteTwo) :
    μ.1.1 (discreteTwoSingleton false) = 0 ∨ μ.1.1 (discreteTwoSingleton true) = 0 := by
  classical
  by_contra h
  push Not at h
  rcases μ.2 with ⟨D, hDsub, hDne, hDdir, hDlub⟩
  have hsup_eq : ∀ U : ScottOpen DiscreteTwo,
      μ.1.1 U = ⨆ ν ∈ D, ν.1 U := fun U ↦ by
    have heq : μ.1 = dSup D hDne hDdir := (dSup_eq_of_isLUB hDne hDdir hDlub).symm
    rw [heq, dSup_subprobValuation_apply]
  have hexF : ∃ d₁ ∈ D, d₁.1 (discreteTwoSingleton false) ≠ 0 := by
    by_contra hall; push Not at hall
    apply h.1
    rw [hsup_eq]
    exact le_antisymm (iSup₂_le fun ν hν ↦ le_of_eq (hall ν hν)) zero_le
  have hexT : ∃ d₂ ∈ D, d₂.1 (discreteTwoSingleton true) ≠ 0 := by
    by_contra hall; push Not at hall
    apply h.2
    rw [hsup_eq]
    exact le_antisymm (iSup₂_le fun ν hν ↦ le_of_eq (hall ν hν)) zero_le
  obtain ⟨d₁, hd₁, hF1⟩ := hexF
  obtain ⟨d₂, hd₂, hT2⟩ := hexT
  obtain ⟨d₃, hd₃, h13, h23⟩ := hDdir d₁ hd₁ d₂ hd₂
  obtain ⟨_, y, hdy⟩ := hDsub hd₃
  cases hy : y.val with
  | false =>
    have h0 : d₃.1 (discreteTwoSingleton true) ≤ 0 := by
      have hle : d₃.1 (discreteTwoSingleton true) ≤
          (subprobDirac y).1 (discreteTwoSingleton true) :=
        hdy (discreteTwoSingleton true)
      rw [subprobDirac_apply] at hle
      have hnot : y ∉ discreteTwoSingleton true := by
        rw [mem_discreteTwoSingleton]; intro heq; rw [heq] at hy; cases hy
      simpa [hnot] using hle
    exact hT2 (le_antisymm ((h23 (discreteTwoSingleton true)).trans h0) zero_le)
  | true =>
    have h0 : d₃.1 (discreteTwoSingleton false) ≤ 0 := by
      have hle : d₃.1 (discreteTwoSingleton false) ≤
          (subprobDirac y).1 (discreteTwoSingleton false) := hdy (discreteTwoSingleton false)
      rw [subprobDirac_apply] at hle
      have hnot : y ∉ discreteTwoSingleton false := by
        rw [mem_discreteTwoSingleton]; intro heq; rw [heq] at hy; cases hy
      simpa [hnot] using hle
    exact hF1 (le_antisymm ((h13 (discreteTwoSingleton false)).trans h0) zero_le)

/-- Helper: any subprobability valuation on `DiscreteTwo` vanishing on `discreteTwoSingleton (!b)`
equals `r • δ_b` with `r = (μ {b}).toReal`. -/
private theorem subprobValuation_discreteTwo_eq_smul (μ : SubprobValuation DiscreteTwo) (b : Bool)
    (h0 : μ.1 (discreteTwoSingleton (!b)) = 0) :
    ∃ r : unitInterval, ENNReal.ofReal r.1 = μ.1 (discreteTwoSingleton b) ∧
      μ = subprobSMul r (subprobDirac ⟨b⟩) := by
  classical
  have hle1 : μ.1 (discreteTwoSingleton b) ≤ 1 :=
    (μ.1.monotone (le_top_scottOpen (discreteTwoSingleton b))).trans μ.2
  have hne_top : μ.1 (discreteTwoSingleton b) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  let r : unitInterval := ⟨(μ.1 (discreteTwoSingleton b)).toReal, ENNReal.toReal_nonneg,
    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1)⟩
  have hr_eq : ENNReal.ofReal r.1 = μ.1 (discreteTwoSingleton b) :=
    ENNReal.ofReal_toReal hne_top
  refine ⟨r, hr_eq, ?_⟩
  apply Subtype.ext; apply DFunLike.ext; intro U
  rw [subprobSMul_apply, subprobDirac_apply, hr_eq]
  have hmod : μ.1 (discreteTwoSingleton b) + μ.1 (discreteTwoSingleton (!b)) =
      μ.1 (discreteTwoSingleton b ⊔ discreteTwoSingleton (!b)) +
        μ.1 (discreteTwoSingleton b ⊓ discreteTwoSingleton (!b)) :=
    μ.1.modular (discreteTwoSingleton b) (discreteTwoSingleton (!b))
  have hinter : (discreteTwoSingleton b) ⊓ (discreteTwoSingleton (!b)) = ⊥ := by
    apply SetLike.ext; rintro ⟨v⟩
    simp only [mem_inf_scottOpen, mem_discreteTwoSingleton, mem_bot_scottOpen]
    cases b <;> cases v <;> simp
  have hunion : (discreteTwoSingleton b) ⊔ (discreteTwoSingleton (!b)) = ⊤ := by
    apply SetLike.ext; rintro ⟨v⟩
    simp only [mem_sup_scottOpen, mem_discreteTwoSingleton, mem_top_scottOpen]
    cases b <;> cases v <;> simp
  rw [hinter, hunion, μ.1.apply_bot, h0, add_zero, add_zero] at hmod
  by_cases hbU : (⟨b⟩ : DiscreteTwo) ∈ U
  · simp only [hbU, ↓reduceIte, mul_one]
    by_cases hnbU : (⟨!b⟩ : DiscreteTwo) ∈ U
    · have hUtop : U = ⊤ := by
        apply SetLike.ext; intro x; simp only [mem_top_scottOpen, iff_true]
        cases hx : x.val <;> cases hb : b <;>
          simp only [hb, Bool.not_false, Bool.not_true] at hbU hnbU <;>
          exact (show x = _ from DiscreteTwo.ext hx) ▸ ‹_›
      rw [hUtop]; exact hmod.symm
    · have hUs : U = discreteTwoSingleton b := by
        apply SetLike.ext; intro x
        rw [mem_discreteTwoSingleton]; constructor
        · intro hxU
          by_contra hne
          have hxb : x = ⟨!b⟩ := by
            apply DiscreteTwo.ext
            cases hb : b <;> cases hx : x.val <;> simp_all [DiscreteTwo.ext_iff]
          exact hnbU (hxb ▸ hxU)
        · intro hx; exact hx ▸ hbU
      rw [hUs]
  · simp only [hbU, ↓reduceIte, mul_zero]
    by_cases hnbU : (⟨!b⟩ : DiscreteTwo) ∈ U
    · have hUs : U = discreteTwoSingleton (!b) := by
        apply SetLike.ext; intro x
        rw [mem_discreteTwoSingleton]; constructor
        · intro hxU
          by_contra hne
          have hxb : x = ⟨b⟩ := by
            apply DiscreteTwo.ext
            cases hb : b <;> cases hx : x.val <;> simp_all [DiscreteTwo.ext_iff]
          exact hbU (hxb ▸ hxU)
        · intro hx; exact hx ▸ hnbU
      rw [hUs, h0]
    · have hUbot : U = ⊥ := by
        apply SetLike.ext; intro x; simp only [mem_bot_scottOpen, iff_false]
        intro hxU
        cases hb : b <;> cases hx : x.val <;>
          simp only [hb, Bool.not_false, Bool.not_true] at hbU hnbU
        · exact hbU ((DiscreteTwo.ext hx) ▸ hxU)
        · exact hnbU ((DiscreteTwo.ext hx) ▸ hxU)
        · exact hnbU ((DiscreteTwo.ext hx) ▸ hxU)
        · exact hbU ((DiscreteTwo.ext hx) ▸ hxU)
      rw [hUbot, μ.1.apply_bot]

/-- Example (`main.tex:923-936`): `V^c_{≤ 1}({a, b})` is order-isomorphic to the V-shaped dcpo
`VUnitInterval` consisting of two unit intervals glued at `0`. -/
noncomputable def consistentProbPower_discreteTwo_orderIso :
    ConsistentProbPower DiscreteTwo ≃o VUnitInterval := by
  classical
  let toFun : ConsistentProbPower DiscreteTwo → VUnitInterval := fun μ ↦
    if hT : μ.1.1 (discreteTwoSingleton true) = 0 then
      let hle1 : μ.1.1 (discreteTwoSingleton false) ≤ 1 :=
        (μ.1.1.monotone (le_top_scottOpen _)).trans μ.1.2
      ⟨false, ⟨(μ.1.1 (discreteTwoSingleton false)).toReal, ENNReal.toReal_nonneg,
        (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1)⟩, fun _ ↦ rfl⟩
    else
      let hle1 : μ.1.1 (discreteTwoSingleton true) ≤ 1 :=
        (μ.1.1.monotone (le_top_scottOpen _)).trans μ.1.2
      ⟨true, ⟨(μ.1.1 (discreteTwoSingleton true)).toReal, ENNReal.toReal_nonneg,
        (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1)⟩,
        fun h0 ↦ by
          have hne_top : μ.1.1 (discreteTwoSingleton true) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.one_ne_top hle1
          have h0' : (μ.1.1 (discreteTwoSingleton true)).toReal = 0 := h0
          have hz : μ.1.1 (discreteTwoSingleton true) = 0 := by
            have := ENNReal.ofReal_toReal hne_top
            rw [h0', ENNReal.ofReal_zero] at this; exact this.symm
          exact False.elim (hT hz)⟩
  let invFun : VUnitInterval → ConsistentProbPower DiscreteTwo := fun p ↦
    ⟨subprobSMul p.weight (subprobDirac ⟨p.arm⟩),
      subset_dirSupImage _ (consistentProbBasis_closed_smul p.weight
        (mem_consistentProbBasis_iff.mpr
          ⟨1, fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp, fun _ ↦ ⟨p.arm⟩,
            by
              apply Subtype.ext; apply DFunLike.ext; intro U
              rw [subprobDirac_apply, subprobSimpleVal_apply]; simp,
            ⟨p.arm⟩, fun _ ↦ le_rfl⟩))⟩
  have hleft : Function.LeftInverse invFun toFun := fun μ ↦ by
    apply Subtype.ext
    dsimp only [toFun, invFun]
    split_ifs with hT
    · dsimp only
      obtain ⟨r, hr_eq, hμeq⟩ := subprobValuation_discreteTwo_eq_smul μ.1 false hT
      have hr : r.1 = (μ.1.1 (discreteTwoSingleton false)).toReal := by
        rw [← hr_eq, ENNReal.toReal_ofReal r.2.1]
      refine (hμeq.trans ?_).symm
      congr 1; exact Subtype.ext hr
    · dsimp only
      have hF : μ.1.1 (discreteTwoSingleton false) = 0 :=
        (consistentProbPower_discreteTwo_support μ).resolve_right hT
      obtain ⟨r, hr_eq, hμeq⟩ := subprobValuation_discreteTwo_eq_smul μ.1 true hF
      have hr : r.1 = (μ.1.1 (discreteTwoSingleton true)).toReal := by
        rw [← hr_eq, ENNReal.toReal_ofReal r.2.1]
      refine (hμeq.trans ?_).symm
      congr 1; exact Subtype.ext hr
  have hright : Function.RightInverse invFun toFun := fun p ↦ by
    apply VUnitInterval.ext <;> dsimp only [toFun, invFun]
    · split_ifs with hT <;> dsimp only
      · cases ha : p.arm with
        | false => rfl
        | true =>
          rw [subprobSMul_apply, subprobDirac_apply] at hT
          have hmem : (⟨true⟩ : DiscreteTwo) ∈ discreteTwoSingleton true :=
            (mem_discreteTwoSingleton true ⟨true⟩).mpr rfl
          simp only [ha, hmem, ↓reduceIte, mul_one, ENNReal.ofReal_eq_zero] at hT
          exact (p.zero_arm (le_antisymm hT p.weight.2.1)).symm.trans ha
      · cases ha : p.arm with
        | false =>
          exfalso; apply hT
          rw [subprobSMul_apply, subprobDirac_apply]
          have hnot : (⟨false⟩ : DiscreteTwo) ∉ discreteTwoSingleton true := by
            rw [mem_discreteTwoSingleton]; decide
          simp [ha, hnot]
        | true => rfl
    · apply Subtype.ext
      split_ifs with hT <;> dsimp only
      · cases ha : p.arm with
        | false =>
          rw [subprobSMul_apply, subprobDirac_apply]
          have hmem : (⟨false⟩ : DiscreteTwo) ∈ discreteTwoSingleton false :=
            (mem_discreteTwoSingleton false ⟨false⟩).mpr rfl
          simp [hmem, ENNReal.toReal_ofReal p.weight.2.1]
        | true =>
          rw [subprobSMul_apply, subprobDirac_apply] at hT
          have hmem : (⟨true⟩ : DiscreteTwo) ∈ discreteTwoSingleton true :=
            (mem_discreteTwoSingleton true ⟨true⟩).mpr rfl
          simp only [ha, hmem, ↓reduceIte, mul_one, ENNReal.ofReal_eq_zero] at hT
          have hp0 : p.weight.1 = 0 := le_antisymm hT p.weight.2.1
          rw [subprobSMul_apply, subprobDirac_apply, hp0]
          simp
      · cases ha : p.arm with
        | false =>
          exfalso; apply hT
          rw [subprobSMul_apply, subprobDirac_apply]
          have hnot : (⟨false⟩ : DiscreteTwo) ∉ discreteTwoSingleton true := by
            rw [mem_discreteTwoSingleton]; decide
          simp [ha, hnot]
        | true =>
          rw [subprobSMul_apply, subprobDirac_apply]
          have hmem : (⟨true⟩ : DiscreteTwo) ∈ discreteTwoSingleton true :=
            (mem_discreteTwoSingleton true ⟨true⟩).mpr rfl
          simp [hmem, ENNReal.toReal_ofReal p.weight.2.1]
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := ?_ }
  intro μ₁ μ₂
  have hinv_mono : ∀ p q : VUnitInterval, p ≤ q → invFun p ≤ invFun q := by
    intro p q hpq
    rcases hpq with hp0 | ⟨ha, hw⟩
    · intro U
      change (subprobSMul p.weight (subprobDirac ⟨p.arm⟩)).1 U ≤ _
      rw [subprobSMul_apply, hp0]; simp
    · change subprobSMul p.weight (subprobDirac (⟨p.arm⟩ : DiscreteTwo)) ≤
        subprobSMul q.weight (subprobDirac (⟨q.arm⟩ : DiscreteTwo))
      rw [ha]
      exact subprobSMul_scottContinuous.monotone
        (show (p.weight, subprobDirac (⟨q.arm⟩ : DiscreteTwo)) ≤
          (q.weight, subprobDirac (⟨q.arm⟩ : DiscreteTwo)) from ⟨hw, le_rfl⟩)
  constructor
  · intro hle
    have h := hinv_mono (toFun μ₁) (toFun μ₂) hle
    rwa [hleft μ₁, hleft μ₂] at h
  · intro hle
    change toFun μ₁ ≤ toFun μ₂
    dsimp only [toFun]
    by_cases h1 : μ₁.1.1 (discreteTwoSingleton true) = 0 <;>
      by_cases h2 : μ₂.1.1 (discreteTwoSingleton true) = 0 <;>
      simp only [h1, h2, ↓reduceDIte]
    · right; refine ⟨rfl, ?_⟩
      change (μ₁.1.1 (discreteTwoSingleton false)).toReal ≤
        (μ₂.1.1 (discreteTwoSingleton false)).toReal
      exact ENNReal.toReal_mono
        (ne_top_of_le_ne_top ENNReal.one_ne_top
          ((μ₂.1.1.monotone (le_top_scottOpen _)).trans μ₂.1.2))
        (hle (discreteTwoSingleton false))
    · left
      have hF2 : μ₂.1.1 (discreteTwoSingleton false) = 0 :=
        (consistentProbPower_discreteTwo_support μ₂).resolve_right h2
      have hF1 : μ₁.1.1 (discreteTwoSingleton false) = 0 :=
        le_antisymm ((hle (discreteTwoSingleton false)).trans (le_of_eq hF2)) zero_le
      simp [hF1]
    · exfalso; apply h1
      exact le_antisymm ((hle (discreteTwoSingleton true)).trans (le_of_eq h2)) zero_le
    · right; refine ⟨rfl, ?_⟩
      change (μ₁.1.1 (discreteTwoSingleton true)).toReal ≤
        (μ₂.1.1 (discreteTwoSingleton true)).toReal
      exact ENNReal.toReal_mono
        (ne_top_of_le_ne_top ENNReal.one_ne_top
          ((μ₂.1.1.monotone (le_top_scottOpen _)).trans μ₂.1.2))
        (hle (discreteTwoSingleton true))

end DiscreteTwoExample

/-! ### 2. Non-Vacuity Witnesses for All Three Headline Theorems -/

section NonVacuityWitnesses

/-- Non-vacuity witness for the Section 4 main theorem (`consistentPlotkinIndexPower_free`) on the
two-element discrete domain `DiscreteTwo` with a non-constant Scott-continuous map into
`ConsistentPlotkinIndexPower DiscreteTwo`. -/
theorem nonvacuity_consistentPlotkinIndexPower_free :
    ∃ g : ObdaHom (consistentPlotkinObda DiscreteTwo) (consistentPlotkinObda DiscreteTwo),
      g (indexUnitConsistent ⟨false⟩) = indexUnitConsistent ⟨true⟩ ∧
      g (indexUnitConsistent ⟨true⟩) = indexUnitConsistent ⟨false⟩ ∧
      g (indexUnitConsistent ⟨false⟩) ≠ g (indexUnitConsistent ⟨true⟩) := by
  let f : DiscreteTwo → ConsistentPlotkinIndexPower DiscreteTwo :=
    fun b ↦ indexUnitConsistent ⟨!b.val⟩
  have hf : ScottContinuous f := fun D hne _ s hlub ↦ by
    obtain ⟨d, hd⟩ := hne
    have hsing : ∀ x ∈ D, x = s := fun x hx ↦ hlub.1 hx
    refine ⟨by rintro _ ⟨x, hx, rfl⟩; rw [hsing x hx],
      fun u hu ↦ by rw [← hsing d hd]; exact hu ⟨d, hd, rfl⟩⟩
  obtain ⟨g, hg, _⟩ := consistentPlotkinIndexPower_free (consistentPlotkinObda DiscreteTwo) hf
  refine ⟨g, hg ⟨false⟩, hg ⟨true⟩, ?_⟩
  rw [hg ⟨false⟩, hg ⟨true⟩]
  intro heq
  have hval : indexUnit (⟨true⟩ : DiscreteTwo) = indexUnit (⟨false⟩ : DiscreteTwo) :=
    congrArg Subtype.val heq
  have hmem : ({(⟨1 / 2, by norm_num⟩, (⟨true⟩ : DiscreteTwo))} :
      Multiset (PosReal × DiscreteTwo)) ∈ indexUnit (⟨true⟩ : DiscreteTwo) := by
    refine ⟨{(⟨1, one_pos⟩, ⟨true⟩)}, le_rfl, Multiset.Rel.cons ?_ Multiset.Rel.zero⟩
    refine wayBelow_prod_iff.mpr ⟨wayBelow_posReal_iff.mpr (by change (1 / 2 : ℝ) < 1; norm_num),
      fun D s hne _ hlub hle ↦ ?_⟩
    obtain ⟨d, hd⟩ := hne
    exact ⟨d, hd, hle.trans (hlub.1 hd).symm⟩
  rw [hval] at hmem
  obtain ⟨s, hs, hrel⟩ := hmem
  have hcard : s.card = 1 := by
    have := Multiset.card_eq_card_of_rel hrel
    simpa using this.symm
  have hseq : s = {(⟨1, one_pos⟩, (⟨false⟩ : DiscreteTwo))} :=
    Multiset.eq_of_le_of_card_le hs (by simp [hcard])
  rw [hseq] at hrel
  have hex : ∃ q ∈ ({(⟨1, one_pos⟩, (⟨false⟩ : DiscreteTwo))} :
      Multiset (PosReal × DiscreteTwo)),
      WayBelow (⟨1 / 2, by norm_num⟩, (⟨true⟩ : DiscreteTwo)) q := by
    have hcons : Multiset.Rel WayBelow
        (((⟨1 / 2, by norm_num⟩ : PosReal), (⟨true⟩ : DiscreteTwo)) ::ₘ
          (0 : Multiset (PosReal × DiscreteTwo)))
        ({((⟨1, one_pos⟩ : PosReal), (⟨false⟩ : DiscreteTwo))} :
          Multiset (PosReal × DiscreteTwo)) := hrel
    obtain ⟨q, bs, hab, _, hseq'⟩ := Multiset.rel_cons_left.mp hcons
    exact ⟨q, hseq' ▸ Multiset.mem_cons_self _ _, hab⟩
  obtain ⟨q, hq, hwb⟩ := hex
  rw [Multiset.mem_singleton] at hq
  have hbf : (⟨true⟩ : DiscreteTwo) = ⟨false⟩ := (wayBelow_prod_iff.mp (hq ▸ hwb)).2.le
  cases hbf

/-- Non-vacuity witness for the Section 5 main theorem (`consistentProbPower_free`) on the
two-element discrete domain `DiscreteTwo` with a non-constant Scott-continuous map into the
strictly partial consistent kegelspitze `ConsistentProbPower DiscreteTwo`. -/
theorem nonvacuity_consistentProbPower_free :
    ∃ g : ObdaHom (consistentProbObda DiscreteTwo) (consistentProbObda DiscreteTwo),
      g (probUnitConsistent ⟨false⟩) = probUnitConsistent ⟨true⟩ ∧
      g (probUnitConsistent ⟨true⟩) = probUnitConsistent ⟨false⟩ ∧
      g (probUnitConsistent ⟨false⟩) ≠ g (probUnitConsistent ⟨true⟩) := by
  classical
  let f : DiscreteTwo → ConsistentProbPower DiscreteTwo :=
    fun b ↦ probUnitConsistent ⟨!b.val⟩
  have hf : ScottContinuous f := fun D hne _ s hlub ↦ by
    obtain ⟨d, hd⟩ := hne
    have hsing : ∀ x ∈ D, x = s := fun x hx ↦ hlub.1 hx
    refine ⟨by rintro _ ⟨x, hx, rfl⟩; rw [hsing x hx],
      fun u hu ↦ by rw [← hsing d hd]; exact hu ⟨d, hd, rfl⟩⟩
  obtain ⟨g, hg, _⟩ := consistentProbPower_free (consistentProbObda DiscreteTwo) hf
  refine ⟨g, hg ⟨false⟩, hg ⟨true⟩, ?_⟩
  rw [hg ⟨false⟩, hg ⟨true⟩]
  intro heq
  have hval := congrArg (fun μ : ConsistentProbPower DiscreteTwo ↦
    μ.1.1 (discreteTwoSingleton true)) heq
  change (subprobDirac (⟨true⟩ : DiscreteTwo)).1 (discreteTwoSingleton true) =
    (subprobDirac (⟨false⟩ : DiscreteTwo)).1 (discreteTwoSingleton true) at hval
  rw [subprobDirac_apply, subprobDirac_apply] at hval
  have h1 : (⟨true⟩ : DiscreteTwo) ∈ discreteTwoSingleton true :=
    (mem_discreteTwoSingleton true ⟨true⟩).mpr rfl
  have h2 : (⟨false⟩ : DiscreteTwo) ∉ discreteTwoSingleton true := by
    rw [mem_discreteTwoSingleton]; decide
  simp [h1, h2] at hval

/-- Non-vacuity witness for Section 3 (`modifiedKleisliTriple` and
`modifiedKleisliTriple_strong`): the lifting monad `WithBot` on `DCPO` is strong and arrives at
the pointed-dcpo theory, producing a strong modified Kleisli triple with non-degenerate carrier
values. -/
theorem nonvacuity_modifiedKleisliTriple_strong :
    ∃ (T : DTheory.{0}) (P : DcpoKleisliTriple.{0}) (R : ArrivesAtTotal T P)
      (Ω : OrderBoundSystem.{0, 0} T.toDSignature) (t : DcpoStrength P),
      let A := DcpoObj.of DiscreteTwo
      ((modifiedKleisliTriple_strong R Ω t).app A A
        (⟨false⟩, (modifiedKleisliTriple R Ω).eta A ⟨true⟩)).1 ≠
      ((modifiedKleisliTriple_strong R Ω t).app A A
        (⟨true⟩, (modifiedKleisliTriple R Ω).eta A ⟨true⟩)).1 := by
  let pointedSig : DSignature.{0} :=
    { Op0 := Unit
      Op1 := PEmpty
      arity0 := fun _ ↦ 0
      arity1 := PEmpty.elim
      ParamIdx := PEmpty
      ParamCarrier := PEmpty.elim
      paramOrder := fun m ↦ PEmpty.elim m
      paramDcpo := fun m ↦ PEmpty.elim m
      theta := fun g ↦ PEmpty.elim g }
  let pointedTheory : DTheory.{0} :=
    { toDSignature := pointedSig
      laws := {DLaw.le (.op0 () Fin.elim0) (.var 0)} }
  have hBotDcpo : ∀ A : DcpoObj.{0}, IsDcpo (WithBot A) := fun A ↦
    { directed_has_lub := fun {D} hne hdir ↦ by
        by_cases hall : ∀ x ∈ D, x = ⊥
        · exact ⟨⊥, fun x hx ↦ le_of_eq (hall x hx), fun u hu ↦
            (hall hne.some hne.some_mem) ▸ hu hne.some_mem⟩
        · push Not at hall
          obtain ⟨x₀, hx₀D, hx₀ne⟩ := hall
          cases x₀ with
          | bot => exact False.elim (hx₀ne rfl)
          | coe a₀ =>
            let D' : Set A := { a | (a : WithBot A) ∈ D }
            have hD'ne : D'.Nonempty := ⟨a₀, hx₀D⟩
            have hD'dir : DirectedOn (· ≤ ·) D' := fun a ha b hb ↦ by
              obtain ⟨z, hzD, haz, hbz⟩ := hdir _ ha _ hb
              cases z with
              | bot => exact False.elim (not_le_of_gt (WithBot.bot_lt_coe a) haz)
              | coe c => exact ⟨c, hzD, WithBot.coe_le_coe.mp haz, WithBot.coe_le_coe.mp hbz⟩
            obtain ⟨s, hs⟩ := IsDcpo.directed_has_lub hD'ne hD'dir
            refine ⟨(s : WithBot A), fun x hx ↦ ?_, fun u hu ↦ ?_⟩
            · cases x with
              | bot => exact bot_le
              | coe a => exact WithBot.coe_le_coe.mpr (hs.1 hx)
            · cases u with
              | bot => exact False.elim (not_le_of_gt (WithBot.bot_lt_coe a₀) (hu hx₀D))
              | coe b =>
                exact WithBot.coe_le_coe.mpr (hs.2 fun a ha ↦ WithBot.coe_le_coe.mp (hu ha)) }
  let liftTriple : DcpoKleisliTriple.{0} :=
    { obj := fun A ↦ @DcpoObj.of (WithBot A) inferInstance (hBotDcpo A)
      eta := fun A ↦ ⟨WithBot.some, fun D hne _ s hlub ↦
        ⟨by rintro _ ⟨a, ha, rfl⟩; exact WithBot.coe_le_coe.mpr (hlub.1 ha),
         fun u hu ↦ by
           induction u using WithBot.recBotCoe with
           | bot =>
             exact False.elim (not_le_of_gt (WithBot.bot_lt_coe hne.some)
               (hu ⟨hne.some, hne.some_mem, rfl⟩))
           | coe b =>
             exact WithBot.coe_le_coe.mpr (hlub.2 fun a ha ↦
               WithBot.coe_le_coe.mp (hu ⟨a, ha, rfl⟩))⟩⟩
      ext := fun {A B} f ↦
        let fn : WithBot A → WithBot B := WithBot.recBotCoe ⊥ (fun a ↦ f a)
        ⟨fn, fun D hne hdir s hs ↦ by
          have hfn_mono : Monotone fn := fun x y hxy ↦ by
            cases x with
            | bot => exact bot_le
            | coe a =>
              cases y with
              | bot => exact False.elim (not_le_of_gt (WithBot.bot_lt_coe a) hxy)
              | coe b => exact f.scottContinuous.monotone (WithBot.coe_le_coe.mp hxy)
          refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact hfn_mono (hs.1 hx), fun u hu ↦ ?_⟩
          induction s using WithBot.recBotCoe with
          | bot => exact show (⊥ : WithBot B) ≤ u from bot_le
          | coe a =>
            let D' : Set A := { x | (x : WithBot A) ∈ D }
            have hD'ne : D'.Nonempty := by
              by_contra he
              have hall : ∀ z : WithBot A, z ∈ D → z = ⊥ := fun z hz ↦ by
                cases z with
                | bot => rfl
                | coe x => exact False.elim (he ⟨x, hz⟩)
              have hle : (a : WithBot A) ≤ ⊥ :=
                hs.2 (show (⊥ : WithBot A) ∈ upperBounds D from fun z hz ↦ le_of_eq (hall z hz))
              exact not_le_of_gt (WithBot.bot_lt_coe a) hle
            have hD'dir : DirectedOn (· ≤ ·) D' := fun x hx y hy ↦ by
              obtain ⟨z, hzD, hxz, hyz⟩ := hdir _ hx _ hy
              induction z using WithBot.recBotCoe with
              | bot => exact False.elim (not_le_of_gt (WithBot.bot_lt_coe x) hxz)
              | coe c => exact ⟨c, hzD, WithBot.coe_le_coe.mp hxz, WithBot.coe_le_coe.mp hyz⟩
            have hD'lub : IsLUB D' a :=
              ⟨fun x hx ↦ WithBot.coe_le_coe.mp (hs.1 hx), fun b hb ↦
                WithBot.coe_le_coe.mp (hs.2 fun z hz ↦ by
                  induction z using WithBot.recBotCoe with
                  | bot => exact show (⊥ : WithBot A) ≤ (b : WithBot A) from bot_le
                  | coe x => exact WithBot.coe_le_coe.mpr (hb hz))⟩
            exact (f.scottContinuous hD'ne hD'dir hD'lub).2
              (by rintro _ ⟨x, hx, rfl⟩; exact hu ⟨(x : WithBot A), hx, rfl⟩)⟩
      ext_eta := fun A ↦ by ext z; induction z using WithBot.recBotCoe <;> rfl
      ext_comp_eta := fun f ↦ by ext x; rfl
      ext_comp := fun f g ↦ by
        ext z; induction z using WithBot.recBotCoe with
        | bot => rfl
        | coe a => rfl }
  let R : ArrivesAtTotal pointedTheory liftTriple :=
    { alg := fun A ↦
        { op0 := fun _ _ ↦ (⊥ : WithBot A)
          op0_scott := fun _ _ hne _ _ _ ↦
            ⟨by rintro _ ⟨_, _, rfl⟩; exact le_rfl, fun u hu ↦ hu ⟨hne.some, hne.some_mem, rfl⟩⟩
          op1 := fun g _ ↦ PEmpty.elim g
          op1_scott := fun g ↦ PEmpty.elim g
          obeys_laws := fun l hl ρ ↦ by
            have hleq : l = DLaw.le (.op0 () Fin.elim0) (.var 0) := hl
            subst hleq; dsimp only
            exact show (⊥ : WithBot A) ≤ ρ 0 from bot_le }
      ext_map_op0 := fun _ _ _ ↦ rfl
      ext_map_op1 := fun _ g _ ↦ PEmpty.elim g }
  let Ω : OrderBoundSystem.{0, 0} pointedTheory.toDSignature :=
    totalOrderBoundSystem pointedTheory.toDSignature
  let str : DcpoStrength liftTriple :=
    { app := fun A B ↦
        let fn : A × WithBot B → WithBot (A × B) := fun p ↦
          WithBot.recBotCoe ⊥ (fun b ↦ ((p.1, b) : WithBot (A × B))) p.2
        have hfn_scott : ScottContinuous fn := fun D hne hdir ⟨a, s⟩ hs ↦ by
          have hmono : Monotone fn := fun p q hpq ↦ by
            rcases p with ⟨a₁, u₁⟩; rcases q with ⟨a₂, u₂⟩
            cases u₁ with
            | bot => exact bot_le
            | coe b₁ =>
              cases u₂ with
              | bot => exact False.elim (not_le_of_gt (WithBot.bot_lt_coe b₁) hpq.2)
              | coe b₂ => exact WithBot.coe_le_coe.mpr ⟨hpq.1, WithBot.coe_le_coe.mp hpq.2⟩
          refine ⟨by rintro _ ⟨p, hp, rfl⟩; exact hmono (hs.1 hp), fun u hu ↦ ?_⟩
          cases s with
          | bot => exact bot_le
          | coe b =>
            cases u with
            | bot =>
              have hne' : ∃ p ∈ D, p.2 ≠ ⊥ := by
                by_contra hall; push Not at hall
                have hle : (a, (b : WithBot B)) ≤ (a, ⊥) :=
                  hs.2 (fun p hp ↦ ⟨(hs.1 hp).1, le_of_eq (hall p hp)⟩)
                exact not_le_of_gt (WithBot.bot_lt_coe b) hle.2
              obtain ⟨⟨pa, pu⟩, hpD, hpne⟩ := hne'
              cases pu with
              | bot => exact False.elim (hpne rfl)
              | coe c =>
                have hbot : ((pa, c) : WithBot (A × B)) ≤ ⊥ := hu ⟨(pa, ↑c), hpD, rfl⟩
                exact False.elim (not_le_of_gt (WithBot.bot_lt_coe (pa, c)) hbot)
            | coe ab =>
              refine WithBot.coe_le_coe.mpr ⟨?_, ?_⟩
              · have hD1_lub : IsLUB (Prod.fst '' D) a :=
                  ⟨by rintro _ ⟨p, hp, rfl⟩; exact (hs.1 hp).1,
                   fun w hw ↦ (hs.2 (show (w, (b : WithBot B)) ∈ upperBounds D from
                     fun p hp ↦ ⟨hw ⟨p, hp, rfl⟩, (hs.1 hp).2⟩)).1⟩
                refine hD1_lub.2 ?_
                rintro _ ⟨p, hp, rfl⟩
                have hne' : ∃ q ∈ D, q.2 ≠ ⊥ := by
                  by_contra hall; push Not at hall
                  have hle : (a, (b : WithBot B)) ≤ (a, ⊥) :=
                    hs.2 (fun q hq ↦ ⟨(hs.1 hq).1, le_of_eq (hall q hq)⟩)
                  exact not_le_of_gt (WithBot.bot_lt_coe b) hle.2
                obtain ⟨⟨qa, qu⟩, hqD, hqne⟩ := hne'
                cases qu with
                | bot => exact False.elim (hqne rfl)
                | coe c =>
                  obtain ⟨⟨ra, ru⟩, hrD, hpr, hqr⟩ := hdir p hp (qa, ↑c) hqD
                  cases ru with
                  | bot => exact False.elim (not_le_of_gt (WithBot.bot_lt_coe c) hqr.2)
                  | coe d =>
                    have hbot : ((ra, d) : WithBot (A × B)) ≤ ↑ab := hu ⟨(ra, ↑d), hrD, rfl⟩
                    exact hpr.1.trans (WithBot.coe_le_coe.mp hbot).1
              · have hD2_lub : IsLUB (Prod.snd '' D) (b : WithBot B) :=
                  ⟨by rintro _ ⟨p, hp, rfl⟩; exact (hs.1 hp).2,
                   fun w hw ↦ (hs.2 (show (a, w) ∈ upperBounds D from
                     fun p hp ↦ ⟨(hs.1 hp).1, hw ⟨p, hp, rfl⟩⟩)).2⟩
                refine WithBot.coe_le_coe.mp (hD2_lub.2 ?_)
                rintro _ ⟨⟨pa, pu⟩, hp, rfl⟩
                cases pu with
                | bot => exact bot_le
                | coe c =>
                  have hbot : ((pa, c) : WithBot (A × B)) ≤ ↑ab := hu ⟨(pa, ↑c), hp, rfl⟩
                  exact WithBot.coe_le_coe.mpr (WithBot.coe_le_coe.mp hbot).2
        ⟨fn, hfn_scott⟩
      naturality := fun _ _ ↦ by ext ⟨_, u⟩; induction u using WithBot.recBotCoe <;> rfl
      unit_law := fun _ ↦ by ext ⟨_, u⟩; induction u using WithBot.recBotCoe <;> rfl
      assoc_law := fun _ _ _ ↦ by ext ⟨⟨_, _⟩, u⟩; induction u using WithBot.recBotCoe <;> rfl
      eta_law := fun _ _ ↦ by ext ⟨_, _⟩; rfl
      mu_law := fun _ _ ↦ by
        ext ⟨_, u⟩
        induction u using WithBot.recBotCoe with
        | bot => rfl
        | coe v => induction v using WithBot.recBotCoe <;> rfl }
  refine ⟨pointedTheory, liftTriple, R, Ω, str, ?_⟩
  intro A heq
  have h1 := modifiedKleisliTriple_strong_val R Ω str A A ⟨false⟩
    ((modifiedKleisliTriple R Ω).eta A ⟨true⟩)
  have h2 := modifiedKleisliTriple_strong_val R Ω str A A ⟨true⟩
    ((modifiedKleisliTriple R Ω).eta A ⟨true⟩)
  have h3 : str.app A A (⟨false⟩, ((modifiedKleisliTriple R Ω).eta A ⟨true⟩).1) =
      str.app A A (⟨true⟩, ((modifiedKleisliTriple R Ω).eta A ⟨true⟩).1) :=
    h1.symm.trans (heq.trans h2)
  have hpair : ((⟨false⟩ : DiscreteTwo), (⟨true⟩ : DiscreteTwo)) = (⟨true⟩, ⟨true⟩) :=
    WithBot.coe_eq_coe.mp h3
  have hf := congrArg (fun p : DiscreteTwo × DiscreteTwo ↦ p.1.val) hpair
  cases hf

end NonVacuityWitnesses

end Papers.arxiv_2503_06036
