module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Xiaodong Jia, Qingguo Li, Wei Luan, "Separating domains from
algebraic domains", arXiv:2504.04189 (submitted 2025-04-08, updated 2025-04-09),
https://arxiv.org/abs/2504.04189.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2504_04189.DyadicChain

/-!
# Separating Domains from Algebraic Domains: Main Theorem and Countable Corollary

This module completes the formalization of Jia--Li--Luan's theorem that the unit interval $[0, 1]$
is a Scott-continuous retract of every non-algebraic continuous dcpo, together with the corollary
that every countable continuous dcpo is algebraic and concrete domain-theoretic instantiations.

Given a way-below pair `hpq : WayBelow p q` in a continuous directed-complete partial order `P`
(specifically with no compact element in `[p, q]`), we assemble the coherent dyadic interpolation
family `Papers.arxiv_2504_04189.dyadicFamily hpq` into:
- the section `Papers.arxiv_2504_04189.retractSection hpq : unitInterval → P` sending `0 ↦ p` and
  `r > 0` to the directed supremum of `{dyadicFamily hpq d | d < r}`;
- the retraction `Papers.arxiv_2504_04189.retractProj hpq : P → unitInterval` sending `x` to the
  supremum in `unitInterval` of `{d ∈ Rat.dyadicUnitOpen | WayBelow (dyadicFamily hpq d) x}`.

We establish monotonicity and Scott continuity of both maps and the retraction identity
`retractProj hpq ∘ retractSection hpq = id`, yielding both the order-theoretic predicate
`Order.IsScottRetract unitInterval P` and the topological Scott-retract realization on
`Topology.WithScott`. As an immediate cardinality consequence via `unitInterval.not_countable`,
every countable continuous dcpo is algebraic. We also instantiate these results on the bottomless,
non-complete-lattice continuous non-algebraic dcpo `Set.Ioc (0 : ℝ) 1` and the countable infinite
domain `WithTop ℕ`.

## Main declarations

- `Papers.arxiv_2504_04189.retractSection`: Scott-continuous section `unitInterval → P` built from
  `Papers.arxiv_2504_04189.dyadicFamily hpq`, with
  `Papers.arxiv_2504_04189.retractSection_set_nonempty`,
  `Papers.arxiv_2504_04189.retractSection_set_directedOn`,
  `Papers.arxiv_2504_04189.retractSection_def`, `Papers.arxiv_2504_04189.retractSection_zero`,
  `Papers.arxiv_2504_04189.retractSection_of_pos`,
  `Papers.arxiv_2504_04189.isLUB_retractSection_of_pos`,
  `Papers.arxiv_2504_04189.p_le_retractSection`,
  `Papers.arxiv_2504_04189.dyadicFamily_le_retractSection`,
  `Papers.arxiv_2504_04189.retractSection_le_q`,
  `Papers.arxiv_2504_04189.retractSection_mono`, and
  `Papers.arxiv_2504_04189.scottContinuous_retractSection`.
- `Papers.arxiv_2504_04189.retractProj`: Scott-continuous retraction `P → unitInterval`, with
  `Papers.arxiv_2504_04189.retractProj_def`,
  `Papers.arxiv_2504_04189.le_retractProj_of_wayBelow`,
  `Papers.arxiv_2504_04189.retractProj_mono`,
  `Papers.arxiv_2504_04189.scottContinuous_retractProj`,
  `Papers.arxiv_2504_04189.retractProj_retractSection`, and
  `Papers.arxiv_2504_04189.retractProj_comp_retractSection`.
- `Papers.arxiv_2504_04189.isScottRetract_unitInterval_of_not_isAlgebraicPreorder`: main theorem
  proving `IsScottRetract unitInterval P` for any non-algebraic continuous dcpo `P`.
- `exists_continuousMap_retract_withScott_unitInterval_of_not_isAlgebraicPreorder`:
  topological Scott-space formulation using bundled continuous maps on `Topology.WithScott`.
- `Papers.arxiv_2504_04189.isAlgebraicPreorder_of_countable`: corollary showing every countable
  continuous dcpo is algebraic.
- `Papers.arxiv_2504_04189.isDirectedComplete_Ioc_zero_one`,
  `Papers.arxiv_2504_04189.isContinuousPreorder_Ioc_zero_one`,
  `Papers.arxiv_2504_04189.not_isAlgebraicPreorder_Ioc_zero_one`,
  `Papers.arxiv_2504_04189.isScottRetract_unitInterval_Ioc_zero_one`:
  non-vacuity witness on the bottomless, non-complete-lattice continuous non-algebraic dcpo
  `Set.Ioc (0 : ℝ) 1`.
- `Papers.arxiv_2504_04189.isAlgebraicPreorder_withTop_nat`: concrete instantiation of the
  countable-domain corollary on `WithTop ℕ`.

## Source correspondence

All references are to `main.tex`:
- Proof of the unnumbered Main Theorem (lines 78–91):
  `Papers.arxiv_2504_04189.retractSection`, `Papers.arxiv_2504_04189.retractSection_zero`,
  `Papers.arxiv_2504_04189.retractSection_of_pos`,
  `Papers.arxiv_2504_04189.isLUB_retractSection_of_pos`,
  `Papers.arxiv_2504_04189.p_le_retractSection`,
  `Papers.arxiv_2504_04189.dyadicFamily_le_retractSection`,
  `Papers.arxiv_2504_04189.retractSection_le_q`,
  `Papers.arxiv_2504_04189.retractSection_mono`,
  `Papers.arxiv_2504_04189.scottContinuous_retractSection`, `Papers.arxiv_2504_04189.retractProj`,
  `Papers.arxiv_2504_04189.le_retractProj_of_wayBelow`,
  `Papers.arxiv_2504_04189.retractProj_mono`,
  `Papers.arxiv_2504_04189.scottContinuous_retractProj`,
  `Papers.arxiv_2504_04189.retractProj_retractSection`,
  `Papers.arxiv_2504_04189.retractProj_comp_retractSection`.
- Main Theorem (unnumbered, lines 70–72):
  `Papers.arxiv_2504_04189.isScottRetract_unitInterval_of_not_isAlgebraicPreorder`,
  `exists_continuousMap_retract_withScott_unitInterval_of_not_isAlgebraicPreorder`.
- Corollary (lines 93–96): `Papers.arxiv_2504_04189.isAlgebraicPreorder_of_countable`.
-/

@[expose] public section

namespace Papers.arxiv_2504_04189

open Order

section RetractSet

variable {P : Type*} [PartialOrder P] [IsContinuousPreorder P] {p q : P}

private lemma dyadic_mem_unitInterval (d : Rat.dyadicUnitOpen) :
    (d.1 : ℝ) ∈ unitInterval :=
  ⟨Rat.cast_nonneg.mpr (Rat.pos_of_mem_dyadicUnitOpen d.2).le,
    (Rat.cast_le.mpr (Rat.lt_one_of_mem_dyadicUnitOpen d.2).le).trans_eq Rat.cast_one⟩

/-- Nonemptiness of `{dyadicFamily hpq d | d < r}` for `r ≠ 0` in `unitInterval`. -/
theorem retractSection_set_nonempty (hpq : WayBelow p q) {r : unitInterval} (hr : r ≠ 0) :
    {x : P | ∃ d : Rat.dyadicUnitOpen, (d.1 : ℝ) < (r : ℝ) ∧ dyadicFamily hpq d = x}.Nonempty := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hr)
  obtain ⟨d, hd, _, hdr⟩ := Rat.exists_mem_dyadicUnitOpen_btwn (K := ℝ) le_rfl hr_pos r.2.2
  exact ⟨dyadicFamily hpq ⟨d, hd⟩, ⟨d, hd⟩, hdr, rfl⟩

/-- Directedness of `{dyadicFamily hpq d | d < r}` for any `r : unitInterval`. -/
theorem retractSection_set_directedOn (hpq : WayBelow p q) (r : unitInterval) :
    DirectedOn (· ≤ ·)
      {x : P | ∃ d : Rat.dyadicUnitOpen, (d.1 : ℝ) < (r : ℝ) ∧ dyadicFamily hpq d = x} := by
  rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
  refine ⟨dyadicFamily hpq (max d₁ d₂), ⟨max d₁ d₂, ?_, rfl⟩,
    dyadicFamily_mono hpq (le_max_left d₁ d₂), dyadicFamily_mono hpq (le_max_right d₁ d₂)⟩
  rcases le_total d₁ d₂ with hle | hle
  · simpa [max_eq_right hle] using hd₂
  · simpa [max_eq_left hle] using hd₁

end RetractSet

section RetractSection

variable {P : Type*} [PartialOrder P] [IsDirectedComplete P] [IsContinuousPreorder P]
  {p q : P}

/-- Section `unitInterval → P` constructed from a way-below pair `hpq : WayBelow p q` by sending
`0 ↦ p` and `r > 0` to the directed supremum of `{dyadicFamily hpq d | d < r}`. -/
noncomputable def retractSection (hpq : WayBelow p q) (r : unitInterval) : P :=
  if hr : r = 0 then p
  else directedSup
    {x : P | ∃ d : Rat.dyadicUnitOpen, (d.1 : ℝ) < (r : ℝ) ∧ dyadicFamily hpq d = x}
    (retractSection_set_nonempty hpq hr) (retractSection_set_directedOn hpq r)

/-- Unfolding equation for `Papers.arxiv_2504_04189.retractSection`. -/
theorem retractSection_def (hpq : WayBelow p q) (r : unitInterval) :
    retractSection hpq r =
      if hr : r = 0 then p
      else directedSup
        {x : P | ∃ d : Rat.dyadicUnitOpen, (d.1 : ℝ) < (r : ℝ) ∧ dyadicFamily hpq d = x}
        (retractSection_set_nonempty hpq hr) (retractSection_set_directedOn hpq r) :=
  rfl

/-- At `0`, `Papers.arxiv_2504_04189.retractSection hpq` evaluates to `p`. -/
@[simp, grind =]
theorem retractSection_zero (hpq : WayBelow p q) : retractSection hpq 0 = p := by
  simp [retractSection]

/-- For `0 < r`, `Papers.arxiv_2504_04189.retractSection hpq r` equals the directed supremum of
`{dyadicFamily hpq d | d < r}`. -/
theorem retractSection_of_pos (hpq : WayBelow p q) {r : unitInterval} (hr : 0 < r)
    (hne : {x : P | ∃ d : Rat.dyadicUnitOpen, (d.1 : ℝ) < (r : ℝ) ∧
      dyadicFamily hpq d = x}.Nonempty)
    (hdir : DirectedOn (· ≤ ·)
      {x : P | ∃ d : Rat.dyadicUnitOpen, (d.1 : ℝ) < (r : ℝ) ∧ dyadicFamily hpq d = x}) :
    retractSection hpq r =
      directedSup {x : P | ∃ d : Rat.dyadicUnitOpen, (d.1 : ℝ) < (r : ℝ) ∧
        dyadicFamily hpq d = x} hne hdir := by
  simp [retractSection, hr.ne']

/-- For `0 < r`, `Papers.arxiv_2504_04189.retractSection hpq r` is a least upper bound of
`{dyadicFamily hpq d | d < r}`. -/
theorem isLUB_retractSection_of_pos (hpq : WayBelow p q) {r : unitInterval} (hr : 0 < r) :
    IsLUB {x : P | ∃ d : Rat.dyadicUnitOpen, (d.1 : ℝ) < (r : ℝ) ∧ dyadicFamily hpq d = x}
      (retractSection hpq r) := by
  rw [retractSection_of_pos hpq hr (retractSection_set_nonempty hpq hr.ne')
    (retractSection_set_directedOn hpq r)]
  exact isLUB_directedSup _ _

/-- Every value of `Papers.arxiv_2504_04189.retractSection hpq` lies above `p`. -/
theorem p_le_retractSection (hpq : WayBelow p q) (r : unitInterval) :
    p ≤ retractSection hpq r := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hpos : 0 < r := unitInterval.pos_iff_ne_zero.mpr hr
    obtain ⟨x, d, hdr, rfl⟩ := retractSection_set_nonempty hpq hr
    exact (le_dyadicFamily_left hpq d).trans
      ((isLUB_retractSection_of_pos hpq hpos).1 ⟨d, hdr, rfl⟩)

/-- For every dyadic rational `d < r`, `dyadicFamily hpq d ≤ retractSection hpq r`. -/
theorem dyadicFamily_le_retractSection (hpq : WayBelow p q) {d : Rat.dyadicUnitOpen}
    {r : unitInterval} (hdr : (d.1 : ℝ) < (r : ℝ)) :
    dyadicFamily hpq d ≤ retractSection hpq r := by
  have hd_pos : (0 : ℝ) < (d.1 : ℝ) := Rat.cast_pos.mpr (Rat.pos_of_mem_dyadicUnitOpen d.2)
  have hr_pos : 0 < r := unitInterval.coe_pos.mp (hd_pos.trans hdr)
  exact (isLUB_retractSection_of_pos hpq hr_pos).1 ⟨d, hdr, rfl⟩

/-- Every value of `Papers.arxiv_2504_04189.retractSection hpq` lies below `q`. -/
theorem retractSection_le_q (hpq : WayBelow p q) (r : unitInterval) :
    retractSection hpq r ≤ q := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa using hpq.le_of_preorder
  · refine (isLUB_retractSection_of_pos hpq (unitInterval.pos_iff_ne_zero.mpr hr)).2 ?_
    rintro _ ⟨d, _, rfl⟩
    exact dyadicFamily_le_right hpq d

/-- `Papers.arxiv_2504_04189.retractSection hpq` is monotone. -/
theorem retractSection_mono (hpq : WayBelow p q) : Monotone (retractSection hpq) := by
  intro r₁ r₂ hle
  rcases eq_or_ne r₁ 0 with rfl | hr₁
  · simpa using p_le_retractSection hpq r₂
  · refine (isLUB_retractSection_of_pos hpq (unitInterval.pos_iff_ne_zero.mpr hr₁)).2 ?_
    rintro _ ⟨d, hd, rfl⟩
    exact dyadicFamily_le_retractSection hpq (lt_of_lt_of_le hd (Subtype.coe_le_coe.mpr hle))

/-- `Papers.arxiv_2504_04189.retractSection hpq` is Scott-continuous. -/
theorem scottContinuous_retractSection (hpq : WayBelow p q) :
    ScottContinuous (retractSection hpq) := by
  intro D hDne _ r hDlub
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact retractSection_mono hpq (hDlub.1 hs)
  · rcases eq_or_ne r 0 with rfl | hr
    · obtain ⟨s, hs⟩ := hDne
      have hs0 : s = 0 := le_antisymm (hDlub.1 hs) unitInterval.nonneg'
      simpa [hs0] using hb ⟨s, hs, rfl⟩
    · refine (isLUB_retractSection_of_pos hpq (unitInterval.pos_iff_ne_zero.mpr hr)).2 ?_
      rintro _ ⟨d, hdr, rfl⟩
      let d' : unitInterval := ⟨(d.1 : ℝ), dyadic_mem_unitInterval d⟩
      have hex : ∃ s ∈ D, d' < s := by
        by_contra! hall
        exact not_lt_of_ge (hDlub.2 hall) (Subtype.coe_lt_coe.mp hdr)
      obtain ⟨s, hsD, hds⟩ := hex
      exact (dyadicFamily_le_retractSection hpq (Subtype.coe_lt_coe.mpr hds)).trans
        (hb ⟨s, hsD, rfl⟩)

end RetractSection

section RetractProj

variable {P : Type*} [PartialOrder P] [IsContinuousPreorder P] {p q : P}

/-- Retraction `P → unitInterval` associated to `hpq : WayBelow p q`, mapping `x` to the supremum
in `unitInterval` of dyadic rationals `d` with `WayBelow (dyadicFamily hpq d) x`. -/
noncomputable def retractProj (hpq : WayBelow p q) (x : P) : unitInterval :=
  sSup {r : unitInterval | ∃ d : Rat.dyadicUnitOpen, (d.1 : ℝ) = (r : ℝ) ∧
    WayBelow (dyadicFamily hpq d) x}

/-- Unfolding equation for `Papers.arxiv_2504_04189.retractProj`. -/
theorem retractProj_def (hpq : WayBelow p q) (x : P) :
    retractProj hpq x = sSup {r : unitInterval | ∃ d : Rat.dyadicUnitOpen, (d.1 : ℝ) = (r : ℝ) ∧
      WayBelow (dyadicFamily hpq d) x} :=
  rfl

/-- If `WayBelow (dyadicFamily hpq d) x` and `(d.1 : ℝ) = (r : ℝ)`, then `r ≤ retractProj hpq x`. -/
theorem le_retractProj_of_wayBelow (hpq : WayBelow p q) {d : Rat.dyadicUnitOpen}
    {r : unitInterval} (hr : (d.1 : ℝ) = (r : ℝ)) {x : P}
    (hdx : WayBelow (dyadicFamily hpq d) x) :
    r ≤ retractProj hpq x :=
  le_sSup ⟨d, hr, hdx⟩

/-- `Papers.arxiv_2504_04189.retractProj hpq` is monotone. -/
theorem retractProj_mono (hpq : WayBelow p q) : Monotone (retractProj hpq) := by
  intro x y hxy
  refine sSup_le ?_
  rintro r ⟨d, hr, hdx⟩
  exact le_retractProj_of_wayBelow hpq hr (hdx.mono le_rfl hxy)

/-- `Papers.arxiv_2504_04189.retractProj hpq` is Scott-continuous. -/
theorem scottContinuous_retractProj (hpq : WayBelow p q) :
    ScottContinuous (retractProj hpq) := by
  intro D hDne hDdir x hDlub
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact retractProj_mono hpq (hDlub.1 hc)
  · refine sSup_le ?_
    rintro r ⟨d, hdr, hdx⟩
    obtain ⟨y, hdy, hyx⟩ := hdx.exists_between
    obtain ⟨c, hcD, hyc⟩ := (wayBelow_iff.mp hyx) x hDne hDdir hDlub le_rfl
    exact (le_retractProj_of_wayBelow hpq hdr (hdy.mono le_rfl hyc)).trans (hb ⟨c, hcD, rfl⟩)

end RetractProj

section RetractInverse

variable {P : Type*} [PartialOrder P] [IsDirectedComplete P] [IsContinuousPreorder P]
  {p q : P}

/-- Pointwise left-inverse property: when `[p, q]` contains no compact element,
`retractProj hpq (retractSection hpq r) = r` for every `r : unitInterval`. -/
theorem retractProj_retractSection (hpq : WayBelow p q)
    (hno : ¬ ∃ k : P, IsCompactElement k ∧ p ≤ k ∧ k ≤ q) :
    ∀ r : unitInterval, retractProj hpq (retractSection hpq r) = r := by
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · rw [retractSection_zero]
    refine le_antisymm (sSup_le fun r' ⟨d, _, hdp⟩ ↦ ?_) unitInterval.nonneg'
    have hself : WayBelow (dyadicFamily hpq d) (dyadicFamily hpq d) :=
      hdp.mono le_rfl (le_dyadicFamily_left hpq d)
    exact absurd (wayBelow_self_iff_isCompactElement.mp hself)
      (not_isCompactElement_dyadicFamily hpq hno d)
  · have hpos : 0 < r := unitInterval.pos_iff_ne_zero.mpr hr
    refine le_antisymm ?_ ?_
    · refine sSup_le fun r' ⟨e, her', hesec⟩ ↦ ?_
      obtain ⟨_, ⟨d, hdr, rfl⟩, hed⟩ := (wayBelow_iff.mp hesec) (retractSection hpq r)
        (retractSection_set_nonempty hpq hr) (retractSection_set_directedOn hpq r)
        (isLUB_retractSection_of_pos hpq hpos) le_rfl
      have hed_rat : e ≤ d := (dyadicFamily_strictMono hpq hno).le_iff_le.mp hed
      have hed_real : (r' : ℝ) ≤ (d.1 : ℝ) := her' ▸ Rat.cast_le.mpr hed_rat
      exact Subtype.coe_le_coe.mp (hed_real.trans hdr.le)
    · by_contra! hlt
      obtain ⟨e, he, hpe, her⟩ := Rat.exists_mem_dyadicUnitOpen_btwn (K := ℝ)
        (unitInterval.nonneg (retractProj hpq (retractSection hpq r)))
        (Subtype.coe_lt_coe.mpr hlt) r.2.2
      obtain ⟨d, hd, hed, hdr⟩ := Rat.exists_mem_dyadicUnitOpen_btwn (K := ℝ)
        (Rat.cast_nonneg.mpr (Rat.pos_of_mem_dyadicUnitOpen he).le) her r.2.2
      have hwb : WayBelow (dyadicFamily hpq ⟨e, he⟩) (retractSection hpq r) :=
        (dyadicFamily_wayBelow_of_lt hpq (Subtype.coe_lt_coe.mp (Rat.cast_lt.mp hed))).mono
          le_rfl (dyadicFamily_le_retractSection hpq (d := ⟨d, hd⟩) hdr)
      let e' : unitInterval := ⟨(e : ℝ), dyadic_mem_unitInterval ⟨e, he⟩⟩
      have hle : e' ≤ retractProj hpq (retractSection hpq r) :=
        le_retractProj_of_wayBelow hpq rfl hwb
      exact not_lt_of_ge (Subtype.coe_le_coe.mpr hle) hpe

/-- Function composition left-inverse property: when `[p, q]` contains no compact element,
`retractProj hpq ∘ retractSection hpq = id`. -/
theorem retractProj_comp_retractSection (hpq : WayBelow p q)
    (hno : ¬ ∃ k : P, IsCompactElement k ∧ p ≤ k ∧ k ≤ q) :
    retractProj hpq ∘ retractSection hpq = id :=
  funext (retractProj_retractSection hpq hno)

end RetractInverse

section MainResults

/-- **Main Theorem** (Jia--Li--Luan): the unit interval `unitInterval = [0, 1]` is a
Scott-continuous retract of every non-algebraic continuous directed-complete partial order `P`. -/
theorem isScottRetract_unitInterval_of_not_isAlgebraicPreorder (P : Type*) [PartialOrder P]
    [IsDirectedComplete P] [IsContinuousPreorder P] (hnot : ¬ IsAlgebraicPreorder P) :
    IsScottRetract unitInterval P := by
  obtain ⟨p, q, hpq, hno⟩ := exists_wayBelow_no_compact_between hnot
  exact ⟨retractProj hpq, retractSection hpq, scottContinuous_retractProj hpq,
    scottContinuous_retractSection hpq, retractProj_comp_retractSection hpq hno⟩

/-- Topological Scott-space formulation of the Main Theorem: for every non-algebraic continuous
directed-complete partial order `P`, there exist continuous maps
`f : C(Topology.WithScott P, Topology.WithScott unitInterval)` and
`g : C(Topology.WithScott unitInterval, Topology.WithScott P)` satisfying
`f.comp g = ContinuousMap.id (Topology.WithScott unitInterval)`. -/
theorem exists_continuousMap_retract_withScott_unitInterval_of_not_isAlgebraicPreorder
    (P : Type*) [PartialOrder P] [IsDirectedComplete P] [IsContinuousPreorder P]
    (hnot : ¬ IsAlgebraicPreorder P) :
    ∃ (f : C(Topology.WithScott P, Topology.WithScott unitInterval))
      (g : C(Topology.WithScott unitInterval, Topology.WithScott P)),
      f.comp g = ContinuousMap.id (Topology.WithScott unitInterval) :=
  (Topology.IsScott.isScottRetract_iff_exists_continuousMap_withScott (Q := unitInterval)
    (P := P)).mp (isScottRetract_unitInterval_of_not_isAlgebraicPreorder P hnot)

/-- **Corollary** (Jia--Li--Luan): every countable continuous directed-complete partial order is
algebraic. -/
theorem isAlgebraicPreorder_of_countable (P : Type*) [PartialOrder P] [IsDirectedComplete P]
    [IsContinuousPreorder P] [Countable P] : IsAlgebraicPreorder P := by
  by_contra hnot
  exact IsScottRetract.not_of_countable_of_uncountable unitInterval.not_countable
    (isScottRetract_unitInterval_of_not_isAlgebraicPreorder P hnot)

end MainResults

section IntendedDomainWitnesses

private lemma exists_Ioc_zero_one_btwn {a b : Set.Ioc (0 : ℝ) 1} (hab : a < b) :
    ∃ m : Set.Ioc (0 : ℝ) 1, a < m ∧ m < b :=
  let m : ℝ := ((a : ℝ) + (b : ℝ)) / 2
  ⟨⟨m, a.2.1.trans (left_lt_add_div_two.mpr (Subtype.coe_lt_coe.mpr hab)),
      (add_div_two_lt_right.mpr (Subtype.coe_lt_coe.mpr hab)).le.trans b.2.2⟩,
    Subtype.coe_lt_coe.mp (left_lt_add_div_two.mpr (Subtype.coe_lt_coe.mpr hab)),
    Subtype.coe_lt_coe.mp (add_div_two_lt_right.mpr (Subtype.coe_lt_coe.mpr hab))⟩

private lemma wayBelow_Ioc_zero_one_iff {x y : Set.Ioc (0 : ℝ) 1} :
    WayBelow x y ↔ x < y := by
  constructor
  · intro hxy
    by_contra hnot
    have hyx : y ≤ x := le_of_not_gt hnot
    let D : Set (Set.Ioc (0 : ℝ) 1) := Set.Iio x
    have hx_half_mem : (x : ℝ) / 2 ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨half_pos x.2.1, (half_le_self x.2.1.le).trans x.2.2⟩
    have hDne : D.Nonempty :=
      ⟨⟨(x : ℝ) / 2, hx_half_mem⟩, Subtype.coe_lt_coe.mp (half_lt_self x.2.1)⟩
    have hDdir : DirectedOn (· ≤ ·) D := fun z₁ hz₁ z₂ hz₂ ↦
      ⟨max z₁ z₂, max_lt hz₁ hz₂, le_max_left z₁ z₂, le_max_right z₁ z₂⟩
    have hDlub : IsLUB D x := by
      refine ⟨fun z hz ↦ le_of_lt hz, fun b hb ↦ ?_⟩
      by_contra hbx
      obtain ⟨m, hbm, hmx⟩ := exists_Ioc_zero_one_btwn (lt_of_not_ge hbx)
      exact not_lt_of_ge (hb hmx) hbm
    obtain ⟨z, hzD, hxz⟩ := (wayBelow_iff.mp hxy) x hDne hDdir hDlub hyx
    exact not_lt_of_ge hxz hzD
  · intro hxy D u _ _ hlub hyu
    by_contra! hno
    exact not_lt_of_ge (hyu.trans (hlub.2 fun d hd ↦ (hno d hd).le)) hxy

/-- Intended-domain witness: the bottomless, non-complete-lattice half-open unit interval
`Set.Ioc (0 : ℝ) 1` is directed-complete. -/
theorem isDirectedComplete_Ioc_zero_one : IsDirectedComplete (Set.Ioc (0 : ℝ) 1) where
  exists_isLUB D hne _ := by
    let S : Set ℝ := Subtype.val '' D
    have hSne : S.Nonempty := hne.image Subtype.val
    have hSbdd : BddAbove S := ⟨1, by rintro _ ⟨d, _, rfl⟩; exact d.2.2⟩
    have hSlub : IsLUB S (sSup S) := isLUB_csSup hSne hSbdd
    obtain ⟨d₀, hd₀⟩ := hne
    have hmem : sSup S ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le d₀.2.1 (hSlub.1 ⟨d₀, hd₀, rfl⟩),
        hSlub.2 (by rintro _ ⟨d, _, rfl⟩; exact d.2.2)⟩
    exact ⟨⟨sSup S, hmem⟩, IsLUB.of_image Subtype.coe_le_coe hSlub⟩

/-- Intended-domain witness: `Set.Ioc (0 : ℝ) 1` is a continuous preorder. -/
theorem isContinuousPreorder_Ioc_zero_one : IsContinuousPreorder (Set.Ioc (0 : ℝ) 1) where
  nonempty_wayBelow a := by
    refine ⟨⟨(a : ℝ) / 2, half_pos a.2.1, (half_le_self a.2.1.le).trans a.2.2⟩,
      wayBelow_Ioc_zero_one_iff.mpr ?_⟩
    exact Subtype.coe_lt_coe.mp (half_lt_self a.2.1)
  directedOn_wayBelow a x₁ hx₁ x₂ hx₂ :=
    ⟨max x₁ x₂, wayBelow_Ioc_zero_one_iff.mpr
      (max_lt (wayBelow_Ioc_zero_one_iff.mp hx₁) (wayBelow_Ioc_zero_one_iff.mp hx₂)),
      le_max_left x₁ x₂, le_max_right x₁ x₂⟩
  isLUB_wayBelow a := by
    refine ⟨fun _ hx ↦ hx.le_of_preorder, fun b hb ↦ ?_⟩
    by_contra hba
    obtain ⟨m, hbm, hma⟩ := exists_Ioc_zero_one_btwn (lt_of_not_ge hba)
    exact not_lt_of_ge (hb (wayBelow_Ioc_zero_one_iff.mpr hma)) hbm

/-- Intended-domain witness: `Set.Ioc (0 : ℝ) 1` has no compact elements and therefore fails to be
algebraic. -/
theorem not_isAlgebraicPreorder_Ioc_zero_one : ¬ IsAlgebraicPreorder (Set.Ioc (0 : ℝ) 1) := by
  intro hAlg
  let one : Set.Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  obtain ⟨k, hk, _⟩ := hAlg.nonempty_compact_wayBelow one
  exact lt_irrefl k (wayBelow_Ioc_zero_one_iff.mp (wayBelow_self_iff_isCompactElement.mpr hk))

/-- Intended-domain instantiation of the Main Theorem: `unitInterval` is a Scott-continuous retract
of the bottomless, non-complete-lattice continuous non-algebraic dcpo `Set.Ioc (0 : ℝ) 1`. -/
theorem isScottRetract_unitInterval_Ioc_zero_one :
    IsScottRetract unitInterval (Set.Ioc (0 : ℝ) 1) :=
  @isScottRetract_unitInterval_of_not_isAlgebraicPreorder (Set.Ioc (0 : ℝ) 1) _
    isDirectedComplete_Ioc_zero_one isContinuousPreorder_Ioc_zero_one
    not_isAlgebraicPreorder_Ioc_zero_one

/-- Intended-domain instantiation of the Corollary: the countable infinite complete linear domain
`WithTop ℕ` (which has an infinite strictly ascending chain below `⊤`) is algebraic. -/
theorem isAlgebraicPreorder_withTop_nat : IsAlgebraicPreorder (WithTop ℕ) :=
  isAlgebraicPreorder_of_countable (WithTop ℕ)

end IntendedDomainWitnesses

end Papers.arxiv_2504_04189
