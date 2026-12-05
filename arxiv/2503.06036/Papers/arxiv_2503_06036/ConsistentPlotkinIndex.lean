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

public import Papers.arxiv_2503_06036.QuasiConeAlgebra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 2): Consistent Plotkin Index Power Domain (`arXiv:2503.06036`)

This module formalizes the second half of Section 4 (`main.tex:536-654`) of Chengyu Zhou and
Qingguo Li, *Some Consistent Power Constructions*: the consistent Plotkin index power domain
`IV^c_p(L)` as the Scott closure of the consistent principal basis `ℬ`, Claims 1–3, and the
Section 4 Main Theorem showing that `IV^c_p` is the free construction from `DOM` to
`DCPO(ℚℂ, Ω)`.

## Main definitions
- `Papers.arxiv_2503_06036.IsConsistentIndexElem`,
  `Papers.arxiv_2503_06036.consistentIndexPrincipalBasis`,
  `Papers.arxiv_2503_06036.consistentPlotkinCarrier`,
  `Papers.arxiv_2503_06036.ConsistentPlotkinIndexPower`: the consistent Plotkin index power
  domain `IV^c_p(L)` (`main.tex:536-543`).
- `Papers.arxiv_2503_06036.consistentPlotkinObda`,
  `Papers.arxiv_2503_06036.indexUnitConsistent`: the consistent dcpo quasi-cone structure on
  `IV^c_p(L)` and the unit `η^c_L : L → IV^c_p(L)`.

## Main results
- `Papers.arxiv_2503_06036.mem_consistentPlotkinCarrier_iff`: Claim 1 (`main.tex:547`).
- `Papers.arxiv_2503_06036.isBasis_consistentPlotkinIndexPower`: `ℬ` is a basis of `IV^c_p(L)`
  (`main.tex:560`).
- `Papers.arxiv_2503_06036.isSubObda_consistentPlotkinCarrier`: Claim 2 (`main.tex:562`).
- `Papers.arxiv_2503_06036.consistentPlotkinCarrier_eq_subObdaClosure`: Claim 3 (`main.tex:582`).
- `Papers.arxiv_2503_06036.consistentPlotkinIndexPower_fails_add_smul`: counterexample showing
  law (8) fails on `IV^c_p(L)` itself for every nonempty domain `L`.
- `Papers.arxiv_2503_06036.consistentPlotkinIndexPower_free`: Section 4 Main Theorem
  (`main.tex:536-653`).
-/

public section

namespace Papers.arxiv_2503_06036

open Set

universe u

/-- Consistent basis predicate (`main.tex:539-541`): `m` is either `⊥ = 0` or its `L`-components
have an upper bound in `L`. -/
@[expose] def IsConsistentIndexElem {L : Type u} [PartialOrder L]
    (m : Multiset (PosReal × L)) : Prop :=
  m = 0 ∨ ∃ u : L, ∀ p ∈ m, p.2 ≤ u

/-- `IsConsistentIndexElem` is downward closed under `indexWayBelow`. -/
theorem isConsistentIndexElem_of_indexWayBelow {L : Type u} [PartialOrder L]
    {m₁ m₂ : Multiset (PosReal × L)} (h : indexWayBelow m₁ m₂)
    (hm₂ : IsConsistentIndexElem m₂) : IsConsistentIndexElem m₁ := by
  rcases hm₂ with rfl | ⟨u, hu⟩
  · exact Or.inl (indexWayBelow_zero_right_iff.mp h)
  · refine Or.inr ⟨u, fun p hp ↦ ?_⟩
    obtain ⟨s, hs, hrel⟩ := h
    have hex : ∃ q ∈ s, WayBelow p q := by
      clear hs hu
      induction hrel with
      | zero => simp at hp
      | @cons a b as bs hab _ ih =>
        rcases Multiset.mem_cons.mp hp with rfl | hp'
        · exact ⟨b, Multiset.mem_cons_self b bs, hab⟩
        · obtain ⟨q, hq, hpq⟩ := ih hp'
          exact ⟨q, Multiset.mem_cons_of_mem hq, hpq⟩
    obtain ⟨q, hqs, hpq⟩ := hex
    exact hpq.le.2.trans (hu q (Multiset.mem_of_le hs hqs))

/-- The principal basis subset `ℬ = { ↡[(r_i, x_i)] | [(r_i, x_i)] ∈ B } ∪ { {⊥} }`
(`main.tex:541`). -/
@[expose] def consistentIndexPrincipalBasis (L : Type u) [PartialOrder L] [IsDomain L] :
    Set (PlotkinIndexPower L) :=
  principalRoundIdeal (indexAbstractBasis (PosReal × L)) '' { m | IsConsistentIndexElem m }

/-- The carrier `IV^c_p(L)` defined as the Scott closure of `ℬ` in `IV_p(L)` (`main.tex:541`). -/
@[expose] def consistentPlotkinCarrier (L : Type u) [PartialOrder L] [IsDomain L] :
    Set (PlotkinIndexPower L) :=
  scottClosure (consistentIndexPrincipalBasis L)

/-- The consistent Plotkin index power domain `IV^c_p(L)` (`main.tex:541`). -/
abbrev ConsistentPlotkinIndexPower (L : Type u) [PartialOrder L] [IsDomain L] : Type u :=
  consistentPlotkinCarrier L

section ConsistentPlotkinIndexPower

variable {L : Type u} [PartialOrder L] [IsDomain L]

/-- `IV^c_p(L)` is a domain (`main.tex:545`). -/
instance instIsDomainConsistentPlotkin : IsDomain (ConsistentPlotkinIndexPower L) :=
  isDomain_subtype_of_isScottClosed (isScottClosed_scottClosure (consistentIndexPrincipalBasis L))

/-- Claim 1 (`main.tex:547-558`): `R ∈ IV^c_p(L)` iff every `m ∈ R` is consistent. -/
theorem mem_consistentPlotkinCarrier_iff {R : PlotkinIndexPower L} :
    R ∈ consistentPlotkinCarrier L ↔ ∀ m ∈ R, IsConsistentIndexElem m := by
  constructor
  · intro hR
    rw [consistentPlotkinCarrier, IsDomain.hasOneStepProperty (PlotkinIndexPower L)] at hR
    rcases hR with ⟨D, hDsub, hDne, hDdir, hDlub⟩
    have hR_eq : R = dSup D hDne hDdir := (dSup_eq_of_isLUB hDne hDdir hDlub).symm
    intro m hm
    rw [hR_eq, mem_dSup_roundIdeal_iff] at hm
    obtain ⟨R', hR'D, hmR'⟩ := hm
    rcases hDsub hR'D with ⟨S, ⟨m₀, hm₀, rfl⟩, hR'S⟩
    exact isConsistentIndexElem_of_indexWayBelow (hR'S hmR') hm₀
  · intro hR
    obtain ⟨hne, hdir, hlub⟩ := isLUB_principalRoundIdeals R
    have hsub : principalRoundIdeal (indexAbstractBasis (PosReal × L)) '' (R : Set _) ⊆
        consistentPlotkinCarrier L := by
      rintro _ ⟨m, hm, rfl⟩
      exact subset_scottClosure _ ⟨m, hR m hm, rfl⟩
    exact (isScottClosed_scottClosure _).2 hsub hne hdir hlub

/-- Helper: the principal consistent ideals inside `R` form a nonempty directed set with LUB `R`. -/
private theorem isLUB_consistentPrincipalSubsets (R : ConsistentPlotkinIndexPower L) :
    let DR : Set (ConsistentPlotkinIndexPower L) :=
      { x | ∃ m ∈ R.1, x.1 = principalRoundIdeal (indexAbstractBasis (PosReal × L)) m }
    DR.Nonempty ∧ DirectedOn (· ≤ ·) DR ∧ IsLUB DR R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := R.1.isRoundIdeal.2.1
    exact ⟨⟨principalRoundIdeal _ m, subset_scottClosure _ ⟨m,
      mem_consistentPlotkinCarrier_iff.mp R.2 m hm, rfl⟩⟩, m, hm, rfl⟩
  · rintro x ⟨m₁, hm₁, hx⟩ y ⟨m₂, hm₂, hy⟩
    obtain ⟨m₃, hm₃, h₁₃, h₂₃⟩ := R.1.isRoundIdeal.2.2 hm₁ hm₂
    refine ⟨⟨principalRoundIdeal _ m₃, subset_scottClosure _ ⟨m₃,
      mem_consistentPlotkinCarrier_iff.mp R.2 m₃ hm₃, rfl⟩⟩, ⟨m₃, hm₃, rfl⟩, ?_, ?_⟩
    · change x.1 ≤ principalRoundIdeal _ m₃
      rw [hx]; exact principalRoundIdeal_mono h₁₃
    · change y.1 ≤ principalRoundIdeal _ m₃
      rw [hy]; exact principalRoundIdeal_mono h₂₃
  · rintro x ⟨m, hm, hx⟩
    change x.1 ≤ R.1
    rw [hx]
    intro a ha
    exact R.1.isRoundIdeal.1 ha hm
  · intro u hu
    change R.1 ≤ u.1
    intro m hm
    obtain ⟨m', hm', hmm', _⟩ := R.1.isRoundIdeal.2.2 hm hm
    have hle := hu (a := ⟨principalRoundIdeal _ m', subset_scottClosure _
      ⟨m', mem_consistentPlotkinCarrier_iff.mp R.2 m' hm', rfl⟩⟩) ⟨m', hm', rfl⟩
    exact hle hmm'

/-- `ℬ` viewed inside `IV^c_p(L)` is a basis of `IV^c_p(L)` (`main.tex:560`). -/
theorem isBasis_consistentPlotkinIndexPower :
    IsBasis ({ x : ConsistentPlotkinIndexPower L | x.1 ∈ consistentIndexPrincipalBasis L }) := by
  refine isBasis_of_directed_subsets
    (fun R : ConsistentPlotkinIndexPower L ↦
      { x : ConsistentPlotkinIndexPower L |
        ∃ m ∈ R.1, x.1 = principalRoundIdeal (indexAbstractBasis (PosReal × L)) m })
    ?_ (fun R ↦ (isLUB_consistentPrincipalSubsets R).1)
    (fun R ↦ (isLUB_consistentPrincipalSubsets R).2.1)
    (fun R ↦ (isLUB_consistentPrincipalSubsets R).2.2)
  rintro R x ⟨m, hm, hx⟩
  have hm_cons : IsConsistentIndexElem m := mem_consistentPlotkinCarrier_iff.mp R.2 m hm
  refine ⟨?_, ⟨m, hm_cons, hx.symm⟩⟩
  intro D u hDne hDdir hDu hRu
  have hDlub' : IsLUB (Subtype.val '' D) u.1 :=
    scottContinuous_subtype_val_of_dirSupClosed
      (isScottClosed_scottClosure _).2 hDne hDdir hDu
  have hwb : WayBelow x.1 R.1 := hx ▸ principalRoundIdeal_wayBelow hm
  obtain ⟨_, ⟨d, hd, rfl⟩, hxd⟩ := hwb (hDne.image _)
    (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h)) hDlub' hRu
  exact ⟨d, hd, hxd⟩

/-- Claim 2 (`main.tex:562-580`): `IV^c_p(L)` is a sub o.b.d.algebra of `IV_p(L)` with respect to
`(ℚℂ, {Ω⁺₁})`. -/
theorem isSubObda_consistentPlotkinCarrier :
    IsSubObda
      ((plotkinIndexAlgebra L).toObda (coneOrderBoundSystem upperConsistentBound))
      (consistentPlotkinCarrier L) := by
  refine ⟨(isScottClosed_scottClosure _).2, ?_, ?_⟩
  · intro f x hx
    cases f with
    | zero =>
      exact subset_scottClosure _ ⟨0, Or.inl rfl, rfl⟩
    | add =>
      rcases hx with ⟨R₃, h₁₃, h₂₃⟩
      rw [mem_consistentPlotkinCarrier_iff]
      intro m hm
      rcases mem_indexAdd_iff.mp hm with ⟨m₁, hm₁, m₂, hm₂, hm⟩
      obtain ⟨m₃, hm₃, hm₁₃, hm₂₃⟩ :=
        consistent_transfer_to_abstractBasis h₁₃ h₂₃ hm₁ hm₂
      have hm₃_cons := mem_consistentPlotkinCarrier_iff.mp R₃.2 m₃ hm₃
      rcases hm₃_cons with rfl | ⟨u, hu⟩
      · have h10 := indexWayBelow_zero_right_iff.mp hm₁₃
        have h20 := indexWayBelow_zero_right_iff.mp hm₂₃
        rw [h10, h20, zero_add] at hm
        exact Or.inl (indexWayBelow_zero_right_iff.mp hm)
      · have hbound : IsConsistentIndexElem (m₁ + m₂) := by
          refine Or.inr ⟨u, fun p hp ↦ ?_⟩
          have hsub : ∀ {a : Multiset (PosReal × L)}, indexWayBelow a m₃ →
              ∀ q ∈ a, q.2 ≤ u := by
            intro a ha q hq
            obtain ⟨s, hs, hrel⟩ := ha
            have hex : ∃ w ∈ s, WayBelow q w := by
              clear hs
              induction hrel with
              | zero => simp at hq
              | @cons c d cs ds hcd _ ih =>
                rcases Multiset.mem_cons.mp hq with rfl | hq'
                · exact ⟨d, Multiset.mem_cons_self d ds, hcd⟩
                · obtain ⟨w, hw, hqw⟩ := ih hq'
                  exact ⟨w, Multiset.mem_cons_of_mem hw, hqw⟩
            obtain ⟨w, hws, hqw⟩ := hex
            exact hqw.le.2.trans (hu w (Multiset.mem_of_le hs hws))
          rcases Multiset.mem_add.mp hp with hp₁ | hp₂
          · exact hsub hm₁₃ p hp₁
          · exact hsub hm₂₃ p hp₂
        exact isConsistentIndexElem_of_indexWayBelow hm hbound
  · intro g x
    cases g
    rw [mem_consistentPlotkinCarrier_iff]
    intro m hm
    rcases mem_indexSMul_iff.mp hm with rfl | ⟨s, _, m₁, hm₁, hm⟩
    · exact Or.inl rfl
    · have hm₁_cons :=
        mem_consistentPlotkinCarrier_iff.mp (x.carrier ⟨1, by decide⟩ rfl).2 m₁ hm₁
      have hsc_cons : IsConsistentIndexElem (indexBasisScale s m₁) := by
        rcases hm₁_cons with rfl | ⟨u, hu⟩
        · exact Or.inl (Multiset.map_zero _)
        · refine Or.inr ⟨u, fun p hp ↦ ?_⟩
          rcases Multiset.mem_map.mp hp with ⟨q, hq, rfl⟩
          exact hu q hq
      exact isConsistentIndexElem_of_indexWayBelow hm hsc_cons

end ConsistentPlotkinIndexPower

/-- The consistent dcpo quasi-cone structure on `IV^c_p(L)`. -/
@[expose] def consistentPlotkinObda (L : Type u) [PartialOrder L] [IsDomain L] :
    ConsistentQuasiCone (ConsistentPlotkinIndexPower L) :=
  subObda ((plotkinIndexAlgebra L).toObda (coneOrderBoundSystem upperConsistentBound))
    isSubObda_consistentPlotkinCarrier

section ConsistentPlotkinIndexPowerMain

variable {L : Type u} [PartialOrder L] [IsDomain L]

/-- The unit `η^c_L : L → IV^c_p(L)` (`main.tex:542`). -/
@[expose] def indexUnitConsistent (x : L) : ConsistentPlotkinIndexPower L :=
  ⟨indexUnit x, subset_scottClosure _ ⟨{(⟨1, one_pos⟩, x)}, Or.inr ⟨x, by simp⟩, rfl⟩⟩

/-- `η^c_L` is Scott continuous. -/
theorem indexUnitConsistent_scottContinuous :
    ScottContinuous (indexUnitConsistent (L := L)) :=
  scottContinuous_codRestrict_of_dirSupClosed indexUnit_scottContinuous _

/-- Formalization Note (`main.tex:456`): law (8) also fails on `IV^c_p(L)` itself for every
nonempty domain `L` (since `η^c_L(a)` and `η^c_L(a) + η^c_L(a)` are both consistent). -/
theorem consistentPlotkinIndexPower_fails_add_smul [Nonempty L] :
    ∃ x : ConsistentPlotkinIndexPower L,
      ∃ hbound : (fun k : Fin 2 ↦ if k.1 = 0 then
          (consistentPlotkinObda L).op1 ConeOp1.smul (coneSmulInput 1 x)
        else
          (consistentPlotkinObda L).op1 ConeOp1.smul (coneSmulInput 1 x)) ∈
          upperConsistentBound.pred (ConsistentPlotkinIndexPower L),
      (consistentPlotkinObda L).op1 ConeOp1.smul (coneSmulInput (1 + 1) x) ≠
        (consistentPlotkinObda L).op0 ConeOp0.add
          (fun k ↦ if k.1 = 0 then
            (consistentPlotkinObda L).op1 ConeOp1.smul (coneSmulInput 1 x)
          else
            (consistentPlotkinObda L).op1 ConeOp1.smul (coneSmulInput 1 x)) hbound := by
  obtain ⟨a⟩ := ‹Nonempty L›
  let x := indexUnitConsistent a
  refine ⟨x, ⟨x, le_of_eq (Subtype.ext (indexSMul_one _)),
    le_of_eq (Subtype.ext (indexSMul_one _))⟩, fun h ↦ ?_⟩
  have hval := congrArg Subtype.val h
  change indexSMul (1 + 1) (indexUnit a) =
    indexAdd (indexSMul 1 (indexUnit a)) (indexSMul 1 (indexUnit a)) at hval
  have h1 : indexSMul 1 (indexUnit a) = indexUnit a := indexSMul_one _
  have h2 : indexSMul (1 + 1) (indexUnit a) =
      principalRoundIdeal (indexAbstractBasis (PosReal × L)) {(⟨2, by norm_num⟩, a)} := by
    have h11 : (1 + 1 : ENNReal) = ENNReal.ofReal (2 : ℝ) := by norm_num
    rw [h11]
    exact indexSMul_ofReal_indexUnit ⟨2, by norm_num⟩ a
  have h3 : indexAdd (indexUnit a) (indexUnit a) =
      principalRoundIdeal (indexAbstractBasis (PosReal × L))
        {(⟨1, one_pos⟩, a), (⟨1, one_pos⟩, a)} :=
    indexAdd_indexUnit a a
  rw [h1, h2, h3] at hval
  obtain ⟨a', ha'⟩ := IsContinuousPoset.wayBelow_nonempty a
  let p : PosReal × L := (⟨1 / 2, by norm_num⟩, a')
  have hmem : ({p, p} : Multiset (PosReal × L)) ∈
      principalRoundIdeal (indexAbstractBasis (PosReal × L))
        {(⟨1, one_pos⟩, a), (⟨1, one_pos⟩, a)} := by
    refine ⟨{(⟨1, one_pos⟩, a), (⟨1, one_pos⟩, a)}, le_rfl, ?_⟩
    have hpq : WayBelow p (⟨1, one_pos⟩, a) :=
      wayBelow_prod_iff.mpr ⟨wayBelow_posReal_iff.mpr (by change (1 / 2 : ℝ) < 1; norm_num), ha'⟩
    exact Multiset.Rel.cons hpq (Multiset.Rel.cons hpq Multiset.Rel.zero)
  rw [← hval] at hmem
  obtain ⟨s, hs, hrel⟩ := hmem
  have hcard1 : s.card ≤ 1 := Multiset.card_le_card hs
  have hcard2 : ({p, p} : Multiset (PosReal × L)).card = s.card :=
    Multiset.card_eq_card_of_rel hrel
  simp at hcard2
  omega

/-- Helper: repeated multiset `replicate k (r, u)` lies in any sub o.b.d.algebra containing
`range indexUnit`. -/
private theorem principal_replicate_mem_subObda {S : Set (PlotkinIndexPower L)}
    (hS : IsSubObda
      ((plotkinIndexAlgebra L).toObda (coneOrderBoundSystem upperConsistentBound)) S)
    (hunit : range indexUnit ⊆ S) (r : PosReal) (u : L) (k : ℕ) :
    principalRoundIdeal (indexAbstractBasis (PosReal × L)) (Multiset.replicate k (r, u)) ∈ S := by
  have hzero : indexZero ∈ S := hS.op0_closed ConeOp0.zero Fin.elim0 trivial
  have hsingle : principalRoundIdeal (indexAbstractBasis (PosReal × L)) {(r, u)} ∈ S := by
    have h1 : indexSMul (ENNReal.ofReal r.1) (indexUnit u) ∈ S :=
      hS.op1_closed ConeOp1.smul (coneSmulInput (ENNReal.ofReal r.1) ⟨indexUnit u, hunit ⟨u, rfl⟩⟩)
    have heq : indexSMul (ENNReal.ofReal r.1) (indexUnit u) =
        principalRoundIdeal (indexAbstractBasis (PosReal × L)) {(r, u)} :=
      indexSMul_ofReal_indexUnit r u
    rwa [heq] at h1
  induction k with
  | zero => exact hzero
  | succ k ih =>
    have heq : principalRoundIdeal (indexAbstractBasis (PosReal × L))
        (Multiset.replicate (k + 1) (r, u)) =
        indexAdd (principalRoundIdeal (indexAbstractBasis (PosReal × L)) {(r, u)})
          (principalRoundIdeal (indexAbstractBasis (PosReal × L))
            (Multiset.replicate k (r, u))) := by
      rw [indexAdd_principal, Multiset.replicate_succ, Multiset.singleton_add]
    rw [heq]
    let x : Fin 2 → S := fun i ↦
      if i.1 = 0 then ⟨principalRoundIdeal _ {(r, u)}, hsingle⟩
      else ⟨principalRoundIdeal _ (Multiset.replicate k (r, u)), ih⟩
    have hx : x ∈ upperConsistentBound.pred S := by
      cases k with
      | zero =>
        refine ⟨⟨principalRoundIdeal _ {(r, u)}, hsingle⟩, le_rfl, ?_⟩
        change indexZero ≤ principalRoundIdeal _ {(r, u)}
        intro m hm; rw [mem_indexZero_iff.mp hm]; exact indexWayBelow_zero _
      | succ k' =>
        refine ⟨⟨principalRoundIdeal _ (Multiset.replicate (k' + 1) (r, u)), ih⟩, ?_, le_rfl⟩
        refine principalRoundIdeal_le_of_rel_le
          ⟨{(r, u)}, ?_, Multiset.Rel.cons le_rfl Multiset.Rel.zero⟩
        rw [Multiset.singleton_le]
        exact Multiset.mem_replicate.mpr ⟨Nat.succ_ne_zero k', rfl⟩
    exact hS.op0_closed ConeOp0.add x hx

/-- Claim 3 (`main.tex:582-597`): `IV^c_p(L)` equals the sub o.b.d.algebra closure
`cl^{(ℚℂ, Ω)}_{IV_p(L)}(η_L(L))`. -/
theorem consistentPlotkinCarrier_eq_subObdaClosure :
    consistentPlotkinCarrier L =
      subObdaClosure
        ((plotkinIndexAlgebra L).toObda (coneOrderBoundSystem upperConsistentBound))
        (range indexUnit) := by
  let A := (plotkinIndexAlgebra L).toObda (coneOrderBoundSystem upperConsistentBound)
  let cl := subObdaClosure A (range indexUnit)
  have hcl : IsSubObda A cl := isSubObda_subObdaClosure A (range indexUnit)
  have hunit : range indexUnit ⊆ cl := subset_subObdaClosure A (range indexUnit)
  refine Subset.antisymm ?_ ?_
  · have hBsub : consistentIndexPrincipalBasis L ⊆ cl := by
      rintro _ ⟨m, hm, rfl⟩
      rcases hm with rfl | ⟨u, hu⟩
      · exact hcl.op0_closed ConeOp0.zero Fin.elim0 trivial
      · let rVal : ℝ := 1 + (m.map fun p ↦ p.1.1).sum
        have hrPos : 0 < rVal := by
          have hnn : 0 ≤ (m.map fun p ↦ p.1.1).sum :=
            Multiset.sum_nonneg fun t ht ↦ by
              rcases Multiset.mem_map.mp ht with ⟨p, _, rfl⟩
              exact le_of_lt p.1.2
          dsimp only [rVal]; linarith
        let r : PosReal := ⟨rVal, hrPos⟩
        have hm_le_r : ∀ p ∈ m, p.1 ≤ r := fun p hp ↦ by
          change p.1.1 ≤ 1 + (m.map fun q ↦ q.1.1).sum
          have hmem : p.1.1 ∈ m.map fun q ↦ q.1.1 := Multiset.mem_map_of_mem _ hp
          have hle : p.1.1 ≤ (m.map fun q ↦ q.1.1).sum := by
            obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
            rw [ht, Multiset.sum_cons]
            have hnn : 0 ≤ t.sum := Multiset.sum_nonneg fun x hx ↦ by
              have hxt : x ∈ m.map fun q ↦ q.1.1 := by rw [ht]; exact Multiset.mem_cons_of_mem hx
              rcases Multiset.mem_map.mp hxt with ⟨q, _, rfl⟩
              exact le_of_lt q.1.2
            linarith
          linarith
        have hind : ∀ n : Multiset (PosReal × L),
            (∀ p ∈ n, p.1 ≤ r ∧ p.2 ≤ u) →
            principalRoundIdeal (indexAbstractBasis (PosReal × L)) n ∈ cl := by
          intro n
          induction n using Multiset.induction_on with
          | empty => intro _; exact hcl.op0_closed ConeOp0.zero Fin.elim0 trivial
          | @cons p ns ih =>
            intro hns
            have hp := hns p (Multiset.mem_cons_self p ns)
            have hns' : ∀ q ∈ ns, q.1 ≤ r ∧ q.2 ≤ u :=
              fun q hq ↦ hns q (Multiset.mem_cons_of_mem hq)
            have hp_mem : principalRoundIdeal (indexAbstractBasis (PosReal × L)) {p} ∈ cl := by
              have h1 := hcl.op1_closed ConeOp1.smul
                (coneSmulInput (ENNReal.ofReal p.1.1) ⟨indexUnit p.2, hunit ⟨p.2, rfl⟩⟩)
              change indexSMul (ENNReal.ofReal p.1.1) (indexUnit p.2) ∈ cl at h1
              have heq : indexSMul (ENNReal.ofReal p.1.1) (indexUnit p.2) =
                  principalRoundIdeal (indexAbstractBasis (PosReal × L)) {p} :=
                indexSMul_ofReal_indexUnit p.1 p.2
              rwa [heq] at h1
            have hns_mem := ih hns'
            let k := max 1 ns.card
            have hUk : principalRoundIdeal (indexAbstractBasis (PosReal × L))
                (Multiset.replicate k (r, u)) ∈ cl :=
              principal_replicate_mem_subObda hcl hunit r u k
            have hp_le : principalRoundIdeal (indexAbstractBasis (PosReal × L)) {p} ≤
                principalRoundIdeal (indexAbstractBasis (PosReal × L))
                  (Multiset.replicate k (r, u)) := by
              refine principalRoundIdeal_le_of_rel_le
                ⟨{(r, u)}, ?_, Multiset.Rel.cons hp Multiset.Rel.zero⟩
              rw [Multiset.singleton_le]
              exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
            have hns_le : principalRoundIdeal (indexAbstractBasis (PosReal × L)) ns ≤
                principalRoundIdeal (indexAbstractBasis (PosReal × L))
                  (Multiset.replicate k (r, u)) := by
              refine principalRoundIdeal_le_of_rel_le
                ⟨Multiset.replicate ns.card (r, u),
                  (Multiset.replicate_le_replicate (r, u)).mpr (le_max_right 1 ns.card),
                  Multiset.rel_replicate_right.mpr ⟨rfl, hns'⟩⟩
            have heq : principalRoundIdeal (indexAbstractBasis (PosReal × L)) (p ::ₘ ns) =
                indexAdd (principalRoundIdeal (indexAbstractBasis (PosReal × L)) {p})
                  (principalRoundIdeal (indexAbstractBasis (PosReal × L)) ns) := by
              rw [indexAdd_principal, Multiset.singleton_add]
            rw [heq]
            let x : Fin 2 → cl := fun i ↦
              if i.1 = 0 then ⟨principalRoundIdeal _ {p}, hp_mem⟩
              else ⟨principalRoundIdeal _ ns, hns_mem⟩
            exact hcl.op0_closed ConeOp0.add x ⟨⟨_, hUk⟩, hp_le, hns_le⟩
        exact hind m fun p hp ↦ ⟨hm_le_r p hp, hu p hp⟩
    intro R hR
    obtain ⟨hne, hdir, hlub⟩ := isLUB_principalRoundIdeals R
    have hsub : principalRoundIdeal (indexAbstractBasis (PosReal × L)) '' (R : Set _) ⊆ cl := by
      rintro _ ⟨m, hm, rfl⟩
      exact hBsub ⟨m, mem_consistentPlotkinCarrier_iff.mp hR m hm, rfl⟩
    exact hcl.dirSupClosed hsub hne hdir hlub
  · refine subObdaClosure_minimal A ?_ isSubObda_consistentPlotkinCarrier
    rintro _ ⟨x, rfl⟩
    exact (indexUnitConsistent x).2

end ConsistentPlotkinIndexPowerMain

section FreeConstruction

variable {L : Type u} [PartialOrder L] [IsDomain L]
variable {Q : Type u} [PartialOrder Q] [IsDcpo Q]

private noncomputable def evalConsistentBasis (A : ConsistentQuasiCone Q) {f : L → Q}
    (hf : ScottContinuous f) (m : Multiset (PosReal × L)) (hm : IsConsistentIndexElem m) : Q :=
  qMultisetSum A (m.map fun p ↦ qSMul A (ENNReal.ofReal p.1.1) (f p.2))
    (by
      rcases hm with rfl | ⟨u, hu⟩
      · exact ⟨qZero A, by simp⟩
      · refine ⟨qSMul A ⊤ (f u), fun x hx ↦ ?_⟩
        rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
        exact qSMul_mono A le_top (hf.monotone (hu p hp)))

omit [IsDomain L] in
private theorem evalConsistentBasis_zero (A : ConsistentQuasiCone Q) {f : L → Q}
    (hf : ScottContinuous f) :
    evalConsistentBasis A hf 0 (Or.inl rfl) = qZero A := by
  simp [evalConsistentBasis, qMultisetSum_zero]

omit [IsDomain L] in
private theorem evalConsistentBasis_singleton (A : ConsistentQuasiCone Q) {f : L → Q}
    (hf : ScottContinuous f) (r : PosReal) (x : L) :
    evalConsistentBasis A hf {(r, x)} (Or.inr ⟨x, by simp⟩) =
      qSMul A (ENNReal.ofReal r.1) (f x) := by
  simp [evalConsistentBasis, qMultisetSum_singleton]

private theorem evalConsistentBasis_mono (A : ConsistentQuasiCone Q) {f : L → Q}
    (hf : ScottContinuous f) {m₁ m₂ : Multiset (PosReal × L)}
    (h₁ : IsConsistentIndexElem m₁) (h₂ : IsConsistentIndexElem m₂)
    (hle : principalRoundIdeal (indexAbstractBasis (PosReal × L)) m₁ ≤
      principalRoundIdeal (indexAbstractBasis (PosReal × L)) m₂) :
    evalConsistentBasis A hf m₁ h₁ ≤ evalConsistentBasis A hf m₂ h₂ := by
  obtain ⟨s, hs, hrel⟩ := (principalRoundIdeal_le_iff_exists_rel_le m₁ m₂).mp hle
  refine qMultisetSum_mono_of_rel_le A _ _ ⟨s.map fun p ↦ qSMul A (ENNReal.ofReal p.1.1) (f p.2),
    Multiset.map_le_map hs, ?_⟩
  rw [Multiset.rel_map]
  exact hrel.mono fun p _ q _ hpq ↦
    qSMul_mono A (ENNReal.ofReal_le_ofReal hpq.1) (hf.monotone hpq.2)

omit [IsDomain L] in
private theorem evalConsistentBasis_scale (A : ConsistentQuasiCone Q) {f : L → Q}
    (hf : ScottContinuous f) (s : PosReal) (m : Multiset (PosReal × L))
    (hm : IsConsistentIndexElem m) (hms : IsConsistentIndexElem (indexBasisScale s m)) :
    evalConsistentBasis A hf (indexBasisScale s m) hms =
      qSMul A (ENNReal.ofReal s.1) (evalConsistentBasis A hf m hm) := by
  unfold evalConsistentBasis
  have hm_map : (indexBasisScale s m).map (fun p ↦ qSMul A (ENNReal.ofReal p.1.1) (f p.2)) =
      (m.map fun p ↦ qSMul A (ENNReal.ofReal p.1.1) (f p.2)).map
        (qSMul A (ENNReal.ofReal s.1)) := by
    rw [indexBasisScale_map, Multiset.map_map]
    congr 1; funext p
    simp only [Function.comp_def, PosReal.mul_val]
    rw [ENNReal.ofReal_mul (le_of_lt s.2), qSMul_mul]
  have hbd : ∃ b, ∀ x ∈ (m.map fun p ↦ qSMul A (ENNReal.ofReal p.1.1) (f p.2)).map
      (qSMul A (ENNReal.ofReal s.1)), x ≤ b := by
    rw [← hm_map]
    rcases hms with h0 | ⟨u, hu⟩
    · rw [h0]; exact ⟨qZero A, by simp⟩
    · refine ⟨qSMul A ⊤ (f u), fun x hx ↦ ?_⟩
      rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
      exact qSMul_mono A le_top (hf.monotone (hu p hp))
  exact (qMultisetSum_congr A hm_map _ hbd).trans
    (qSMul_qMultisetSum A (ENNReal.ofReal s.1) _ _ hbd).symm

omit [IsDomain L] in
private theorem evalConsistentBasis_add (A : ConsistentQuasiCone Q) {f : L → Q}
    (hf : ScottContinuous f) (m₁ m₂ : Multiset (PosReal × L))
    (h₁ : IsConsistentIndexElem m₁) (h₂ : IsConsistentIndexElem m₂)
    (h₁₂ : IsConsistentIndexElem (m₁ + m₂)) :
    ∃ hadd : ∃ u, evalConsistentBasis A hf m₁ h₁ ≤ u ∧ evalConsistentBasis A hf m₂ h₂ ≤ u,
      evalConsistentBasis A hf (m₁ + m₂) h₁₂ =
        qAdd A (evalConsistentBasis A hf m₁ h₁) (evalConsistentBasis A hf m₂ h₂) hadd := by
  unfold evalConsistentBasis
  have hm : (m₁ + m₂).map (fun p ↦ qSMul A (ENNReal.ofReal p.1.1) (f p.2)) =
      m₁.map (fun p ↦ qSMul A (ENNReal.ofReal p.1.1) (f p.2)) +
      m₂.map (fun p ↦ qSMul A (ENNReal.ofReal p.1.1) (f p.2)) :=
    Multiset.map_add _ m₁ m₂
  obtain ⟨hadd, heq⟩ := qMultisetSum_add A
    (m₁.map fun p ↦ qSMul A (ENNReal.ofReal p.1.1) (f p.2))
    (m₂.map fun p ↦ qSMul A (ENNReal.ofReal p.1.1) (f p.2))
    (by
      rw [← hm]
      rcases h₁₂ with h0 | ⟨u, hu⟩
      · rw [h0]; exact ⟨qZero A, by simp⟩
      · refine ⟨qSMul A ⊤ (f u), fun x hx ↦ ?_⟩
        rcases Multiset.mem_map.mp hx with ⟨p, hp, rfl⟩
        exact qSMul_mono A le_top (hf.monotone (hu p hp)))
  exact ⟨hadd, (qMultisetSum_congr A hm _ _).trans heq⟩

/-- Section 4 Main Theorem (`main.tex:536-653`): for every domain `L`, consistent dcpo quasi-cone
`(Q, A)`, and Scott-continuous map `f : L → Q`, there exists a unique homomorphism
`f̂ : IV^c_p(L) → Q` in `DCPO(ℚℂ, Ω)` with `f̂ ∘ η^c_L = f`. -/
theorem consistentPlotkinIndexPower_free (A : ConsistentQuasiCone Q) {f : L → Q}
    (hf : ScottContinuous f) :
    ∃! g : ObdaHom (consistentPlotkinObda L) A,
      ∀ x : L, g (indexUnitConsistent x) = f x := by
  let B' : Set (ConsistentPlotkinIndexPower L) :=
    { x | x.1 ∈ consistentIndexPrincipalBasis L }
  let f₀ : B' → Q := fun b ↦
    evalConsistentBasis A hf b.2.choose b.2.choose_spec.1
  have hf₀_eval : ∀ (m : Multiset (PosReal × L)) (hm : IsConsistentIndexElem m)
      (hmem : (⟨principalRoundIdeal (indexAbstractBasis (PosReal × L)) m,
        subset_scottClosure _ ⟨m, hm, rfl⟩⟩ : ConsistentPlotkinIndexPower L) ∈ B'),
      f₀ ⟨⟨principalRoundIdeal (indexAbstractBasis (PosReal × L)) m,
        subset_scottClosure _ ⟨m, hm, rfl⟩⟩, hmem⟩ = evalConsistentBasis A hf m hm := by
    intro m hm hmem
    have heq : principalRoundIdeal (indexAbstractBasis (PosReal × L)) hmem.choose =
        principalRoundIdeal (indexAbstractBasis (PosReal × L)) m := hmem.choose_spec.2
    exact le_antisymm
      (evalConsistentBasis_mono A hf _ hm (le_of_eq heq))
      (evalConsistentBasis_mono A hf hm _ (le_of_eq heq.symm))
  have hf₀_mono : Monotone f₀ := fun b₁ b₂ hle ↦ by
    apply evalConsistentBasis_mono A hf b₁.2.choose_spec.1 b₂.2.choose_spec.1
    rw [b₁.2.choose_spec.2, b₂.2.choose_spec.2]
    exact hle
  let fHat : ConsistentPlotkinIndexPower L → Q :=
    basisExtend isBasis_consistentPlotkinIndexPower f₀ hf₀_mono
  have hfHat_sc : ScottContinuous fHat :=
    basisExtend_scottContinuous isBasis_consistentPlotkinIndexPower hf₀_mono
  have hfHat_isLUB : ∀ R : ConsistentPlotkinIndexPower L,
      IsLUB { q : Q | ∃ (m : Multiset (PosReal × L)) (hm : m ∈ R.1),
          q = evalConsistentBasis A hf m (mem_consistentPlotkinCarrier_iff.mp R.2 m hm) }
        (fHat R) := by
    intro R
    let C : Set B' := { b | ∃ m ∈ R.1, b.1.1 = principalRoundIdeal _ m }
    have hCsub : ∀ b ∈ C, b.1 ∈ wayBelowSet R := by
      rintro b ⟨m, hm, hb⟩ D u hDne hDdir hDu hRu
      have hDlub' := scottContinuous_subtype_val_of_dirSupClosed
        (isScottClosed_scottClosure _).2 hDne hDdir hDu
      have hwb : WayBelow b.1.1 R.1 := hb ▸ principalRoundIdeal_wayBelow hm
      obtain ⟨_, ⟨d, hd, rfl⟩, hbd⟩ := hwb (hDne.image _)
        (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h)) hDlub' hRu
      exact ⟨d, hd, hbd⟩
    have hCcof : ∀ b : B', b.1 ∈ wayBelowSet R → ∃ c ∈ C, b ≤ c := by
      intro b hb
      obtain ⟨hDRne, hDRdir, hDRlub⟩ := isLUB_consistentPrincipalSubsets R
      obtain ⟨c, ⟨m, hm, hc⟩, hbc⟩ := hb hDRne hDRdir hDRlub le_rfl
      have hcB : c ∈ B' := ⟨m, mem_consistentPlotkinCarrier_iff.mp R.2 m hm, hc.symm⟩
      exact ⟨⟨c, hcB⟩, ⟨m, hm, hc⟩, hbc⟩
    have hCne : C.Nonempty := by
      obtain ⟨m, hm⟩ := R.1.isRoundIdeal.2.1
      have hcons := mem_consistentPlotkinCarrier_iff.mp R.2 m hm
      exact ⟨⟨⟨principalRoundIdeal _ m, subset_scottClosure _ ⟨m, hcons, rfl⟩⟩,
        ⟨m, hcons, rfl⟩⟩, m, hm, rfl⟩
    have hCdir : DirectedOn (· ≤ ·) C := by
      rintro a ⟨m₁, hm₁, ha⟩ b ⟨m₂, hm₂, hb⟩
      obtain ⟨m₃, hm₃, h₁₃, h₂₃⟩ := R.1.isRoundIdeal.2.2 hm₁ hm₂
      have hcons := mem_consistentPlotkinCarrier_iff.mp R.2 m₃ hm₃
      refine ⟨⟨⟨principalRoundIdeal _ m₃, subset_scottClosure _ ⟨m₃, hcons, rfl⟩⟩,
        ⟨m₃, hcons, rfl⟩⟩, ⟨m₃, hm₃, rfl⟩, ?_, ?_⟩
      · change a.1.1 ≤ _; rw [ha]; exact principalRoundIdeal_mono h₁₃
      · change b.1.1 ≤ _; rw [hb]; exact principalRoundIdeal_mono h₂₃
    have heq := basisExtend_eq_dSup_of_cofinal isBasis_consistentPlotkinIndexPower hf₀_mono
      hCsub hCcof hCne hCdir
    change fHat R = _ at heq
    rw [heq]
    have hset : f₀ '' C = { q : Q | ∃ (m : Multiset (PosReal × L)) (hm : m ∈ R.1),
        q = evalConsistentBasis A hf m (mem_consistentPlotkinCarrier_iff.mp R.2 m hm) } := by
      ext q
      constructor
      · rintro ⟨b, ⟨m, hm, hb⟩, rfl⟩
        have hcons := mem_consistentPlotkinCarrier_iff.mp R.2 m hm
        refine ⟨m, hm, ?_⟩
        have hbeq : b = ⟨⟨principalRoundIdeal _ m, subset_scottClosure _ ⟨m, hcons, rfl⟩⟩,
            ⟨m, hcons, rfl⟩⟩ := Subtype.ext (Subtype.ext hb)
        rw [hbeq]
        exact hf₀_eval m hcons ⟨m, hcons, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        have hcons := mem_consistentPlotkinCarrier_iff.mp R.2 m hm
        let b : B' := ⟨⟨principalRoundIdeal _ m, subset_scottClosure _ ⟨m, hcons, rfl⟩⟩,
          ⟨m, hcons, rfl⟩⟩
        exact ⟨b, ⟨m, hm, rfl⟩, hf₀_eval m hcons ⟨m, hcons, rfl⟩⟩
    rw [← hset]
    exact isLUB_dSup _ _
  have hzmem : indexZero ∈ consistentPlotkinCarrier L :=
    subset_scottClosure _ ⟨0, Or.inl rfl, rfl⟩
  have hfHat_zero : fHat ⟨indexZero, hzmem⟩ = qZero A := by
    have hlub := hfHat_isLUB ⟨indexZero, hzmem⟩
    have hsing : { q : Q | ∃ (m : Multiset (PosReal × L))
        (hm : m ∈ (indexZero : PlotkinIndexPower L)),
        q = evalConsistentBasis A hf m (mem_consistentPlotkinCarrier_iff.mp hzmem m hm) } =
        {qZero A} := by
      ext q; constructor
      · rintro ⟨m, hm, rfl⟩
        have hm0 : m = 0 := mem_indexZero_iff.mp hm
        subst hm0; exact evalConsistentBasis_zero A hf
      · rintro rfl; exact ⟨0, mem_indexZero_iff.mpr rfl, (evalConsistentBasis_zero A hf).symm⟩
    rw [hsing] at hlub
    exact (isLUB_singleton.unique hlub).symm
  have hfHat_add : ∀ (R₁ R₂ R₃ : ConsistentPlotkinIndexPower L) (h₁₃ : R₁ ≤ R₃) (h₂₃ : R₂ ≤ R₃)
      (h12 : indexAdd R₁.1 R₂.1 ∈ consistentPlotkinCarrier L),
      fHat ⟨indexAdd R₁.1 R₂.1, h12⟩ =
        qAdd A (fHat R₁) (fHat R₂) ⟨fHat R₃, hfHat_sc.monotone h₁₃, hfHat_sc.monotone h₂₃⟩ := by
    intro R₁ R₂ R₃ h₁₃ h₂₃ h12
    let D₁ : Set Q := { q | ∃ (m : Multiset (PosReal × L)) (hm : m ∈ R₁.1),
      q = evalConsistentBasis A hf m (mem_consistentPlotkinCarrier_iff.mp R₁.2 m hm) }
    let D₂ : Set Q := { q | ∃ (m : Multiset (PosReal × L)) (hm : m ∈ R₂.1),
      q = evalConsistentBasis A hf m (mem_consistentPlotkinCarrier_iff.mp R₂.2 m hm) }
    have h₁lub : IsLUB D₁ (fHat R₁) := hfHat_isLUB R₁
    have h₂lub : IsLUB D₂ (fHat R₂) := hfHat_isLUB R₂
    have h₁ne : D₁.Nonempty := by
      obtain ⟨m, hm⟩ := R₁.1.isRoundIdeal.2.1; exact ⟨_, m, hm, rfl⟩
    have h₂ne : D₂.Nonempty := by
      obtain ⟨m, hm⟩ := R₂.1.isRoundIdeal.2.1; exact ⟨_, m, hm, rfl⟩
    have h₁dir : DirectedOn (· ≤ ·) D₁ := by
      rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩
      obtain ⟨m₃, hm₃, h₁, h₂⟩ := R₁.1.isRoundIdeal.2.2 hm₁ hm₂
      exact ⟨_, ⟨m₃, hm₃, rfl⟩,
        evalConsistentBasis_mono A hf _ _ (principalRoundIdeal_mono h₁),
        evalConsistentBasis_mono A hf _ _ (principalRoundIdeal_mono h₂)⟩
    have h₂dir : DirectedOn (· ≤ ·) D₂ := by
      rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩
      obtain ⟨m₃, hm₃, h₁, h₂⟩ := R₂.1.isRoundIdeal.2.2 hm₁ hm₂
      exact ⟨_, ⟨m₃, hm₃, rfl⟩,
        evalConsistentBasis_mono A hf _ _ (principalRoundIdeal_mono h₁),
        evalConsistentBasis_mono A hf _ _ (principalRoundIdeal_mono h₂)⟩
    have hpair := qAdd_dSup_pair A h₁ne h₁dir h₂ne h₂dir h₁lub h₂lub
      (hfHat_sc.monotone h₁₃) (hfHat_sc.monotone h₂₃)
    have hsum_lub := hfHat_isLUB ⟨indexAdd R₁.1 R₂.1, h12⟩
    refine le_antisymm ?_ ?_
    · refine hsum_lub.2 ?_
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨m₁, hm₁, m₂, hm₂, hmm⟩ := (indexAdd_cofinal R₁.1 R₂.1).2 m hm
      have hm₁₂_mem : m₁ + m₂ ∈ indexAdd R₁.1 R₂.1 := (indexAdd_cofinal R₁.1 R₂.1).1 m₁ hm₁ m₂ hm₂
      have hm₁₂_cons := mem_consistentPlotkinCarrier_iff.mp h12 (m₁ + m₂) hm₁₂_mem
      have hle1 := evalConsistentBasis_mono A hf
        (mem_consistentPlotkinCarrier_iff.mp h12 m hm) hm₁₂_cons (principalRoundIdeal_mono hmm)
      obtain ⟨_, heq⟩ := evalConsistentBasis_add A hf m₁ m₂
        (mem_consistentPlotkinCarrier_iff.mp R₁.2 m₁ hm₁)
        (mem_consistentPlotkinCarrier_iff.mp R₂.2 m₂ hm₂) hm₁₂_cons
      rw [heq] at hle1
      exact hle1.trans (hpair.1 ⟨_, ⟨m₁, hm₁, rfl⟩, _, ⟨m₂, hm₂, rfl⟩, rfl⟩)
    · refine hpair.2 ?_
      rintro _ ⟨_, ⟨m₁, hm₁, rfl⟩, _, ⟨m₂, hm₂, rfl⟩, rfl⟩
      have hm₁₂_mem : m₁ + m₂ ∈ indexAdd R₁.1 R₂.1 := (indexAdd_cofinal R₁.1 R₂.1).1 m₁ hm₁ m₂ hm₂
      have hm₁₂_cons := mem_consistentPlotkinCarrier_iff.mp h12 (m₁ + m₂) hm₁₂_mem
      obtain ⟨_, heq⟩ := evalConsistentBasis_add A hf m₁ m₂
        (mem_consistentPlotkinCarrier_iff.mp R₁.2 m₁ hm₁)
        (mem_consistentPlotkinCarrier_iff.mp R₂.2 m₂ hm₂) hm₁₂_cons
      exact (le_of_eq heq.symm).trans (hsum_lub.1 ⟨m₁ + m₂, hm₁₂_mem, rfl⟩)
  have hfHat_smul : ∀ (r : ENNReal) (R : ConsistentPlotkinIndexPower L)
      (hrR : indexSMul r R.1 ∈ consistentPlotkinCarrier L),
      fHat ⟨indexSMul r R.1, hrR⟩ = qSMul A r (fHat R) := by
    intro r R hrR
    by_cases hr0 : r = 0
    · subst hr0
      have hzero : (⟨indexSMul 0 R.1, hrR⟩ : ConsistentPlotkinIndexPower L) =
          ⟨indexZero, subset_scottClosure _ ⟨0, Or.inl rfl, rfl⟩⟩ :=
        Subtype.ext (indexSMul_zero R.1)
      rw [hzero, hfHat_zero, qSMul_zero]
    · let DR : Set Q := { q | ∃ (m : Multiset (PosReal × L)) (hm : m ∈ R.1),
        q = evalConsistentBasis A hf m (mem_consistentPlotkinCarrier_iff.mp R.2 m hm) }
      have hDRlub : IsLUB DR (fHat R) := hfHat_isLUB R
      have hDRne : DR.Nonempty := by
        obtain ⟨m, hm⟩ := R.1.isRoundIdeal.2.1; exact ⟨_, m, hm, rfl⟩
      have hDRdir : DirectedOn (· ≤ ·) DR := by
        rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩
        obtain ⟨m₃, hm₃, h₁, h₂⟩ := R.1.isRoundIdeal.2.2 hm₁ hm₂
        exact ⟨_, ⟨m₃, hm₃, rfl⟩,
          evalConsistentBasis_mono A hf _ _ (principalRoundIdeal_mono h₁),
          evalConsistentBasis_mono A hf _ _ (principalRoundIdeal_mono h₂)⟩
      let S : Set ENNReal := { t | ∃ s : PosReal, t = ENNReal.ofReal s.1 ∧ t < r }
      have hSne : S.Nonempty := by
        by_cases htop : r = ⊤
        · exact ⟨1, ⟨1, one_pos⟩, ENNReal.ofReal_one.symm, by rw [htop]; exact ENNReal.one_lt_top⟩
        · have hrpos := ENNReal.toReal_pos hr0 htop
          refine ⟨ENNReal.ofReal (r.toReal / 2), ⟨r.toReal / 2, half_pos hrpos⟩, rfl, ?_⟩
          rw [ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt (half_pos hrpos)) htop]; linarith
      have hSdir : DirectedOn (· ≤ ·) S := fun a ha b hb ↦ by
        rcases le_total a b with h | h
        · exact ⟨b, hb, h, le_rfl⟩
        · exact ⟨a, ha, le_rfl, h⟩
      have hSlub : IsLUB S r := by
        refine ⟨by rintro _ ⟨s, rfl, hs⟩; exact le_of_lt hs, fun u hu ↦ ?_⟩
        by_contra hlt
        have hur : u < r := not_le.mp hlt
        have hu_ne_top : u ≠ ⊤ := ne_top_of_lt hur
        by_cases hrtop : r = ⊤
        · let s : PosReal := ⟨u.toReal + 1, by linarith [ENNReal.toReal_nonneg (a := u)]⟩
          have hsu : ENNReal.ofReal s.1 ≤ u :=
            hu ⟨s, rfl, by rw [hrtop]; exact ENNReal.ofReal_lt_top⟩
          have h1 : s.1 ≤ u.toReal := (ENNReal.ofReal_le_iff_le_toReal hu_ne_top).mp hsu
          change u.toReal + 1 ≤ u.toReal at h1; linarith
        · have hult : u.toReal < r.toReal := (ENNReal.toReal_lt_toReal hu_ne_top hrtop).mpr hur
          let s : PosReal := ⟨(u.toReal + r.toReal) / 2,
            by linarith [ENNReal.toReal_nonneg (a := u)]⟩
          have hsr : ENNReal.ofReal s.1 < r := by
            rw [ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt s.2) hrtop]
            change (u.toReal + r.toReal) / 2 < r.toReal; linarith
          have hsu : ENNReal.ofReal s.1 ≤ u := hu ⟨s, rfl, hsr⟩
          have h1 : s.1 ≤ u.toReal := (ENNReal.ofReal_le_iff_le_toReal hu_ne_top).mp hsu
          change (u.toReal + r.toReal) / 2 ≤ u.toReal at h1; linarith
      have hPlub : IsLUB (S ×ˢ DR) (r, fHat R) := by
        refine ⟨fun p hp ↦ ⟨hSlub.1 hp.1, hDRlub.1 hp.2⟩, fun ⟨u, v⟩ huv ↦ ⟨?_, ?_⟩⟩
        · obtain ⟨q₀, hq₀⟩ := hDRne
          exact hSlub.2 fun t ht ↦ (huv (a := (t, q₀)) ⟨ht, hq₀⟩).1
        · obtain ⟨t₀, ht₀⟩ := hSne
          exact hDRlub.2 fun q hq ↦ (huv (a := (t₀, q)) ⟨ht₀, hq⟩).2
      have hPdir : DirectedOn (· ≤ ·) (S ×ˢ DR) := by
        rintro ⟨t₁, q₁⟩ ⟨ht₁, hq₁⟩ ⟨t₂, q₂⟩ ⟨ht₂, hq₂⟩
        obtain ⟨t₃, ht₃, ht₁₃, ht₂₃⟩ := hSdir t₁ ht₁ t₂ ht₂
        obtain ⟨q₃, hq₃, hq₁₃, hq₂₃⟩ := hDRdir q₁ hq₁ q₂ hq₂
        exact ⟨(t₃, q₃), ⟨ht₃, hq₃⟩, ⟨ht₁₃, hq₁₃⟩, ⟨ht₂₃, hq₂₃⟩⟩
      have hq_lub := qSMul_scottContinuous A (hSne.prod hDRne) hPdir hPlub
      have hlub := hfHat_isLUB ⟨indexSMul r R.1, hrR⟩
      refine le_antisymm ?_ ?_
      · refine hlub.2 ?_
        rintro _ ⟨m, hm, rfl⟩
        rcases mem_indexSMul_iff.mp hm with rfl | ⟨s, hsr, m₁, hm₁, hm⟩
        · rw [evalConsistentBasis_zero]; exact qZero_le A _
        · have hsc_mem : indexBasisScale s m₁ ∈ indexSMul r R.1 := by
            obtain ⟨m₁', hm₁', h₁, _⟩ := R.1.isRoundIdeal.2.2 hm₁ hm₁
            exact mem_indexSMul_iff.mpr (Or.inr ⟨s, hsr, m₁', hm₁', indexWayBelow_scale h₁⟩)
          have hsc_cons := mem_consistentPlotkinCarrier_iff.mp hrR _ hsc_mem
          have hle := evalConsistentBasis_mono A hf
            (isConsistentIndexElem_of_indexWayBelow hm hsc_cons) hsc_cons
            (principalRoundIdeal_mono hm)
          rw [evalConsistentBasis_scale A hf s m₁ (mem_consistentPlotkinCarrier_iff.mp R.2 m₁ hm₁)
            hsc_cons] at hle
          exact hle.trans (hq_lub.1 ⟨(ENNReal.ofReal s.1, _), ⟨⟨s, rfl, hsr⟩, ⟨m₁, hm₁, rfl⟩⟩, rfl⟩)
      · refine hq_lub.2 ?_
        rintro _ ⟨⟨_, _⟩, ⟨⟨s, rfl, hsr⟩, ⟨m₁, hm₁, rfl⟩⟩, rfl⟩
        have hsc_mem : indexBasisScale s m₁ ∈ indexSMul r R.1 := by
          obtain ⟨m₁', hm₁', h₁, _⟩ := R.1.isRoundIdeal.2.2 hm₁ hm₁
          exact mem_indexSMul_iff.mpr (Or.inr ⟨s, hsr, m₁', hm₁', indexWayBelow_scale h₁⟩)
        have hsc_cons := mem_consistentPlotkinCarrier_iff.mp hrR _ hsc_mem
        change qSMul A (ENNReal.ofReal s.1)
          (evalConsistentBasis A hf m₁ (mem_consistentPlotkinCarrier_iff.mp R.2 m₁ hm₁)) ≤ _
        rw [← evalConsistentBasis_scale A hf s m₁ (mem_consistentPlotkinCarrier_iff.mp R.2 m₁ hm₁)
          hsc_cons]
        exact hlub.1 ⟨indexBasisScale s m₁, hsc_mem, rfl⟩
  have hfHat_unit : ∀ x : L, fHat (indexUnitConsistent x) = f x := by
    intro x
    have hlub := hfHat_isLUB (indexUnitConsistent x)
    let Sr : Set ENNReal := { t | ∃ s : PosReal, t = ENNReal.ofReal s.1 ∧ s.1 < 1 }
    have hSrne : Sr.Nonempty := ⟨ENNReal.ofReal (1 / 2), ⟨1 / 2, by norm_num⟩, rfl, by norm_num⟩
    have hSrdir : DirectedOn (· ≤ ·) Sr := fun a ha b hb ↦ by
      rcases le_total a b with h | h
      · exact ⟨b, hb, h, le_rfl⟩
      · exact ⟨a, ha, le_rfl, h⟩
    have hSrlub : IsLUB Sr 1 := by
      refine ⟨by
        rintro _ ⟨s, rfl, hs⟩
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hs),
        fun u hu ↦ ?_⟩
      by_contra hlt
      have hu1 : u < 1 := not_le.mp hlt
      have hu_ne : u ≠ ⊤ := ne_top_of_lt hu1
      have hult : u.toReal < 1 := by
        have := (ENNReal.toReal_lt_toReal hu_ne ENNReal.one_ne_top).mpr hu1
        simpa using this
      let s : PosReal := ⟨(u.toReal + 1) / 2, by linarith [ENNReal.toReal_nonneg (a := u)]⟩
      have hs1 : s.1 < 1 := by change (u.toReal + 1) / 2 < 1; linarith
      have hsu : ENNReal.ofReal s.1 ≤ u := hu ⟨s, rfl, hs1⟩
      have h1 : s.1 ≤ u.toReal := (ENNReal.ofReal_le_iff_le_toReal hu_ne).mp hsu
      change (u.toReal + 1) / 2 ≤ u.toReal at h1; linarith
    have hfx_lub := hf (IsContinuousPoset.wayBelow_nonempty x)
      (IsContinuousPoset.wayBelow_directed x) (IsContinuousPoset.wayBelow_isLUB x)
    have hPdir : DirectedOn (· ≤ ·) (Sr ×ˢ (f '' wayBelowSet x)) := by
      rintro ⟨t₁, q₁⟩ ⟨ht₁, ⟨y₁, hy₁, rfl⟩⟩ ⟨t₂, q₂⟩ ⟨ht₂, ⟨y₂, hy₂, rfl⟩⟩
      obtain ⟨t₃, ht₃, ht₁₃, ht₂₃⟩ := hSrdir t₁ ht₁ t₂ ht₂
      obtain ⟨y₃, hy₃, hy₁₃, hy₂₃⟩ := IsContinuousPoset.wayBelow_directed x y₁ hy₁ y₂ hy₂
      exact ⟨(t₃, f y₃), ⟨ht₃, ⟨y₃, hy₃, rfl⟩⟩, ⟨ht₁₃, hf.monotone hy₁₃⟩, ⟨ht₂₃, hf.monotone hy₂₃⟩⟩
    have hPlub : IsLUB (Sr ×ˢ (f '' wayBelowSet x)) (1, f x) := by
      refine ⟨fun p hp ↦ ⟨hSrlub.1 hp.1, hfx_lub.1 hp.2⟩, fun ⟨u, v⟩ huv ↦ ⟨?_, ?_⟩⟩
      · obtain ⟨y₀, hy₀⟩ := IsContinuousPoset.wayBelow_nonempty x
        exact hSrlub.2 fun t ht ↦ (huv (a := (t, f y₀)) ⟨ht, ⟨y₀, hy₀, rfl⟩⟩).1
      · obtain ⟨t₀, ht₀⟩ := hSrne
        exact hfx_lub.2 fun q hq ↦ (huv (a := (t₀, q)) ⟨ht₀, hq⟩).2
    have hq_lub := qSMul_scottContinuous A
      (hSrne.prod ((IsContinuousPoset.wayBelow_nonempty x).image f)) hPdir hPlub
    change IsLUB _ (qSMul A 1 (f x)) at hq_lub
    rw [qSMul_one] at hq_lub
    refine le_antisymm ?_ ?_
    · refine hlub.2 ?_
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨s, hs, hrel⟩ := hm
      rcases Multiset.le_singleton.mp hs with rfl | rfl
      · have hm0 := Multiset.rel_zero_right.mp hrel
        subst hm0; rw [evalConsistentBasis_zero]; exact qZero_le A _
      · obtain ⟨p, m', hp, hm'rel, rfl⟩ := Multiset.rel_cons_right.mp hrel
        have hm'0 := Multiset.rel_zero_right.mp hm'rel
        subst hm'0
        rw [wayBelow_prod_iff] at hp
        have hp1 : p.1.1 < 1 := wayBelow_posReal_iff.mp hp.1
        change evalConsistentBasis A hf {p} _ ≤ f x
        rw [evalConsistentBasis_singleton]
        exact hq_lub.1 ⟨(ENNReal.ofReal p.1.1, f p.2), ⟨⟨p.1, rfl, hp1⟩, ⟨p.2, hp.2, rfl⟩⟩, rfl⟩
    · refine hq_lub.2 ?_
      rintro _ ⟨⟨_, _⟩, ⟨⟨s, rfl, hs1⟩, ⟨y, hyx, rfl⟩⟩, rfl⟩
      have hmem : ({(s, y)} : Multiset (PosReal × L)) ∈ (indexUnitConsistent x).1 :=
        ⟨{(⟨1, one_pos⟩, x)}, le_rfl, Multiset.Rel.cons
          (wayBelow_prod_iff.mpr ⟨wayBelow_posReal_iff.mpr hs1, hyx⟩) Multiset.Rel.zero⟩
      change qSMul A (ENNReal.ofReal s.1) (f y) ≤ fHat (indexUnitConsistent x)
      rw [← evalConsistentBasis_singleton A hf s y]
      exact hlub.1 ⟨{(s, y)}, hmem, rfl⟩
  let gHom : ObdaHom (consistentPlotkinObda L) A := {
    toFun := fHat
    scottContinuous := hfHat_sc
    map_op0 := fun op x hx ↦ by
      cases op with
      | zero =>
        have hl : (consistentPlotkinObda L).op0 ConeOp0.zero x hx = ⟨indexZero, hzmem⟩ :=
          Subtype.ext rfl
        have hr : A.op0 ConeOp0.zero (fHat ∘ x)
            ((coneOrderBoundSystem upperConsistentBound).bound ConeOp0.zero |>.map_mem
              hfHat_sc.monotone hx) = qZero A := by
          change A.op0 ConeOp0.zero (fHat ∘ x) _ = A.op0 ConeOp0.zero Fin.elim0 trivial
          congr 1; exact funext fun k ↦ Fin.elim0 k
        rw [hl, hr]; exact hfHat_zero
      | add =>
        rcases hx with ⟨R₃, h₁₃, h₂₃⟩
        have h12 : indexAdd (x 0).1 (x 1).1 ∈ consistentPlotkinCarrier L :=
          isSubObda_consistentPlotkinCarrier.op0_closed ConeOp0.add x ⟨R₃, h₁₃, h₂₃⟩
        have hl : (consistentPlotkinObda L).op0 ConeOp0.add x ⟨R₃, h₁₃, h₂₃⟩ =
            ⟨indexAdd (x 0).1 (x 1).1, h12⟩ := Subtype.ext rfl
        have hr : A.op0 ConeOp0.add (fHat ∘ x)
            ((coneOrderBoundSystem upperConsistentBound).bound ConeOp0.add |>.map_mem
              hfHat_sc.monotone ⟨R₃, h₁₃, h₂₃⟩) =
            qAdd A (fHat (x 0)) (fHat (x 1))
              ⟨fHat R₃, hfHat_sc.monotone h₁₃, hfHat_sc.monotone h₂₃⟩ := by
          have hfn : (fHat ∘ x) = fun k : Fin 2 ↦ if k.1 = 0 then fHat (x 0) else fHat (x 1) := by
            ext k; fin_cases k <;> rfl
          change A.op0 ConeOp0.add (fHat ∘ x) _ =
            A.op0 ConeOp0.add (fun k : Fin 2 ↦ if k.1 = 0 then fHat (x 0) else fHat (x 1)) _
          congr 1
        rw [hl, hr]
        exact hfHat_add (x 0) (x 1) R₃ h₁₃ h₂₃ h12
    map_op1 := fun op x ↦ by
      cases op
      let r := x.param ⟨0, by decide⟩ PUnit.unit rfl
      let R := x.carrier ⟨1, by decide⟩ rfl
      have hrR : indexSMul r R.1 ∈ consistentPlotkinCarrier L :=
        isSubObda_consistentPlotkinCarrier.op1_closed ConeOp1.smul x
      have hl : (consistentPlotkinObda L).op1 ConeOp1.smul x = ⟨indexSMul r R.1, hrR⟩ :=
        Subtype.ext rfl
      have h1eq : Op1Input.map fHat x = coneSmulInput r (fHat R) := by
        ext k m hk
        · fin_cases k
          · rfl
          · cases hk
        · fin_cases k
          · cases m
          · rfl
      rw [hl, h1eq]
      exact hfHat_smul r R hrR
  }
  refine ⟨gHom, hfHat_unit, fun g hg ↦ ?_⟩
  have hg_zero : g ⟨indexZero, hzmem⟩ = qZero A := by
    have h := g.map_op0 ConeOp0.zero Fin.elim0 trivial
    have hl : (consistentPlotkinObda L).op0 ConeOp0.zero Fin.elim0 trivial = ⟨indexZero, hzmem⟩ :=
      Subtype.ext rfl
    have hr : A.op0 ConeOp0.zero (g.toFun ∘ Fin.elim0)
        ((coneOrderBoundSystem upperConsistentBound).bound ConeOp0.zero |>.map_mem
          g.scottContinuous.monotone trivial) = qZero A := by
      change A.op0 ConeOp0.zero (g.toFun ∘ Fin.elim0) _ = A.op0 ConeOp0.zero Fin.elim0 trivial
      congr 1; exact funext fun k ↦ Fin.elim0 k
    rwa [hl, hr] at h
  have hg_smul : ∀ (r : ENNReal) (R : ConsistentPlotkinIndexPower L)
      (h : indexSMul r R.1 ∈ consistentPlotkinCarrier L),
      g ⟨indexSMul r R.1, h⟩ = qSMul A r (g R) := by
    intro r R h
    have hm := g.map_op1 ConeOp1.smul (coneSmulInput r R)
    have hl : (consistentPlotkinObda L).op1 ConeOp1.smul (coneSmulInput r R) =
        ⟨indexSMul r R.1, h⟩ := Subtype.ext rfl
    have h1eq : Op1Input.map g.toFun (coneSmulInput r R) = coneSmulInput r (g R) := by
      ext k m hk
      · fin_cases k
        · rfl
        · cases hk
      · fin_cases k
        · cases m
        · rfl
    rw [hl, h1eq] at hm
    exact hm
  have hg_add : ∀ (R₁ R₂ R₃ : ConsistentPlotkinIndexPower L) (h₁₃ : R₁ ≤ R₃) (h₂₃ : R₂ ≤ R₃)
      (h12 : indexAdd R₁.1 R₂.1 ∈ consistentPlotkinCarrier L),
      g ⟨indexAdd R₁.1 R₂.1, h12⟩ =
        qAdd A (g R₁) (g R₂) ⟨g R₃, g.scottContinuous.monotone h₁₃,
          g.scottContinuous.monotone h₂₃⟩ := by
    intro R₁ R₂ R₃ h₁₃ h₂₃ h12
    have h := g.map_op0 ConeOp0.add (fun k : Fin 2 ↦ if k.1 = 0 then R₁ else R₂) ⟨R₃, h₁₃, h₂₃⟩
    have hl : (consistentPlotkinObda L).op0 ConeOp0.add
        (fun k : Fin 2 ↦ if k.1 = 0 then R₁ else R₂) ⟨R₃, h₁₃, h₂₃⟩ =
        ⟨indexAdd R₁.1 R₂.1, h12⟩ := Subtype.ext rfl
    have hr : A.op0 ConeOp0.add (g.toFun ∘ fun k : Fin 2 ↦ if k.1 = 0 then R₁ else R₂)
        ((coneOrderBoundSystem upperConsistentBound).bound ConeOp0.add |>.map_mem
          g.scottContinuous.monotone ⟨R₃, h₁₃, h₂₃⟩) =
        qAdd A (g R₁) (g R₂) ⟨g R₃, g.scottContinuous.monotone h₁₃,
          g.scottContinuous.monotone h₂₃⟩ := by
      have hfn : (g.toFun ∘ fun k : Fin 2 ↦ if k.1 = 0 then R₁ else R₂) =
          (fun k : Fin 2 ↦ if k.1 = 0 then g R₁ else g R₂) := by
        ext k; fin_cases k <;> rfl
      change A.op0 ConeOp0.add (g.toFun ∘ fun k : Fin 2 ↦ if k.1 = 0 then R₁ else R₂) _ =
        A.op0 ConeOp0.add (fun k : Fin 2 ↦ if k.1 = 0 then g R₁ else g R₂) _
      congr 1
    rwa [hl, hr] at h
  have hg_eval : ∀ (m : Multiset (PosReal × L)) (hm : IsConsistentIndexElem m),
      g ⟨principalRoundIdeal (indexAbstractBasis (PosReal × L)) m,
          subset_scottClosure _ ⟨m, hm, rfl⟩⟩ = evalConsistentBasis A hf m hm := by
    intro m hm
    rcases hm with rfl | ⟨u, hu⟩
    · rw [evalConsistentBasis_zero]; exact hg_zero
    · let rVal : ℝ := 1 + (m.map fun p ↦ p.1.1).sum
      have hrPos : 0 < rVal := by
        have hnn : 0 ≤ (m.map fun p ↦ p.1.1).sum :=
          Multiset.sum_nonneg fun t ht ↦ by
            rcases Multiset.mem_map.mp ht with ⟨p, _, rfl⟩
            exact le_of_lt p.1.2
        dsimp only [rVal]; linarith
      let r : PosReal := ⟨rVal, hrPos⟩
      have hm_le_r : ∀ p ∈ m, p.1 ≤ r := fun p hp ↦ by
        change p.1.1 ≤ 1 + (m.map fun q ↦ q.1.1).sum
        have hmem : p.1.1 ∈ m.map fun q ↦ q.1.1 := Multiset.mem_map_of_mem _ hp
        obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
        have hle : p.1.1 ≤ (m.map fun q ↦ q.1.1).sum := by
          rw [ht, Multiset.sum_cons]
          have hnn : 0 ≤ t.sum := Multiset.sum_nonneg fun x hx ↦ by
            have hxt : x ∈ m.map fun q ↦ q.1.1 := by rw [ht]; exact Multiset.mem_cons_of_mem hx
            rcases Multiset.mem_map.mp hxt with ⟨q, _, rfl⟩
            exact le_of_lt q.1.2
          linarith
        linarith
      have hind : ∀ n : Multiset (PosReal × L), (hn : ∀ p ∈ n, p.1 ≤ r ∧ p.2 ≤ u) →
          g ⟨principalRoundIdeal _ n,
              subset_scottClosure _ ⟨n, Or.inr ⟨u, fun p hp ↦ (hn p hp).2⟩, rfl⟩⟩ =
            evalConsistentBasis A hf n (Or.inr ⟨u, fun p hp ↦ (hn p hp).2⟩) := by
        intro n
        induction n using Multiset.induction_on with
        | empty =>
          intro _
          have hz : (⟨principalRoundIdeal _ 0,
              subset_scottClosure _ ⟨0, Or.inr ⟨u, by simp⟩, rfl⟩⟩ :
              ConsistentPlotkinIndexPower L) = ⟨indexZero, hzmem⟩ := Subtype.ext rfl
          rw [hz, hg_zero]
          exact (evalConsistentBasis_zero A hf).symm
        | @cons p ns ih =>
          intro hns
          have hp := hns p (Multiset.mem_cons_self p ns)
          have hns' : ∀ q ∈ ns, q.1 ≤ r ∧ q.2 ≤ u :=
            fun q hq ↦ hns q (Multiset.mem_cons_of_mem hq)
          let Rp : ConsistentPlotkinIndexPower L :=
            ⟨principalRoundIdeal _ {p}, subset_scottClosure _ ⟨{p}, Or.inr ⟨p.2, by simp⟩, rfl⟩⟩
          let Rns : ConsistentPlotkinIndexPower L :=
            ⟨principalRoundIdeal _ ns,
              subset_scottClosure _ ⟨ns, Or.inr ⟨u, fun q hq ↦ (hns' q hq).2⟩, rfl⟩⟩
          have hsp : g Rp = evalConsistentBasis A hf {p} (Or.inr ⟨p.2, by simp⟩) := by
            have hsm : indexSMul (ENNReal.ofReal p.1.1) (indexUnitConsistent p.2).1 ∈
                consistentPlotkinCarrier L :=
              isSubObda_consistentPlotkinCarrier.op1_closed ConeOp1.smul
                (coneSmulInput (ENNReal.ofReal p.1.1) (indexUnitConsistent p.2))
            have heq : Rp =
                ⟨indexSMul (ENNReal.ofReal p.1.1) (indexUnitConsistent p.2).1, hsm⟩ := by
              apply Subtype.ext
              exact (indexSMul_ofReal_indexUnit p.1 p.2).symm
            rw [heq, hg_smul (ENNReal.ofReal p.1.1) (indexUnitConsistent p.2) hsm, hg p.2,
              evalConsistentBasis_singleton]
          let k := max 1 ns.card
          have hUk_cons : IsConsistentIndexElem (Multiset.replicate k (r, u)) :=
            Or.inr ⟨u, fun q hq ↦ by rw [(Multiset.mem_replicate.mp hq).2]⟩
          let Uk : ConsistentPlotkinIndexPower L :=
            ⟨principalRoundIdeal _ (Multiset.replicate k (r, u)),
              subset_scottClosure _ ⟨_, hUk_cons, rfl⟩⟩
          have hp_le : Rp ≤ Uk := by
            refine principalRoundIdeal_le_of_rel_le
              ⟨{(r, u)}, ?_, Multiset.Rel.cons hp Multiset.Rel.zero⟩
            rw [Multiset.singleton_le]
            exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
          have hns_le : Rns ≤ Uk :=
            principalRoundIdeal_le_of_rel_le
              ⟨Multiset.replicate ns.card (r, u),
                (Multiset.replicate_le_replicate (r, u)).mpr (le_max_right 1 ns.card),
                Multiset.rel_replicate_right.mpr ⟨rfl, hns'⟩⟩
          have h12 : indexAdd Rp.1 Rns.1 ∈ consistentPlotkinCarrier L :=
            isSubObda_consistentPlotkinCarrier.op0_closed ConeOp0.add
              (fun i : Fin 2 ↦ if i.1 = 0 then Rp else Rns) ⟨Uk, hp_le, hns_le⟩
          have heq_sub : (⟨principalRoundIdeal _ (p ::ₘ ns),
              subset_scottClosure _ ⟨p ::ₘ ns, Or.inr ⟨u, fun q hq ↦ (hns q hq).2⟩, rfl⟩⟩ :
              ConsistentPlotkinIndexPower L) = ⟨indexAdd Rp.1 Rns.1, h12⟩ := by
            apply Subtype.ext
            dsimp only [Rp, Rns]
            rw [indexAdd_principal, Multiset.singleton_add]
          obtain ⟨hadd_ev, hadd_eq⟩ := evalConsistentBasis_add A hf {p} ns
            (Or.inr ⟨p.2, by simp⟩) (Or.inr ⟨u, fun q hq ↦ (hns' q hq).2⟩)
            (by rw [Multiset.singleton_add]; exact Or.inr ⟨u, fun q hq ↦ (hns q hq).2⟩)
          have hstep : g ⟨principalRoundIdeal _ (p ::ₘ ns),
              subset_scottClosure _ ⟨p ::ₘ ns, Or.inr ⟨u, fun q hq ↦ (hns q hq).2⟩, rfl⟩⟩ =
              qAdd A (evalConsistentBasis A hf {p} (Or.inr ⟨p.2, by simp⟩))
                (evalConsistentBasis A hf ns (Or.inr ⟨u, fun q hq ↦ (hns' q hq).2⟩)) hadd_ev := by
            refine (congrArg g heq_sub).trans ?_
            refine (hg_add Rp Rns Uk hp_le hns_le h12).trans ?_
            exact qAdd_congr A hsp (ih hns') _ hadd_ev
          rw [hstep, ← hadd_eq]
          simp only [evalConsistentBasis, Multiset.singleton_add]
      exact hind m fun p hp ↦ ⟨hm_le_r p hp, hu p hp⟩
  ext R
  obtain ⟨hDRne, hDRdir, hDRlub⟩ := isLUB_consistentPrincipalSubsets R
  have hglub : IsLUB (g '' { x | ∃ m ∈ R.1, x.1 = principalRoundIdeal _ m }) (g R) :=
    g.scottContinuous hDRne hDRdir hDRlub
  have hset : g '' { x | ∃ m ∈ R.1, x.1 = principalRoundIdeal _ m } =
      { q : Q | ∃ (m : Multiset (PosReal × L)) (hm : m ∈ R.1),
          q = evalConsistentBasis A hf m (mem_consistentPlotkinCarrier_iff.mp R.2 m hm) } := by
    ext q
    constructor
    · rintro ⟨x, ⟨m, hm, hx⟩, rfl⟩
      have hcons := mem_consistentPlotkinCarrier_iff.mp R.2 m hm
      refine ⟨m, hm, ?_⟩
      have hxeq : x = ⟨principalRoundIdeal _ m, subset_scottClosure _ ⟨m, hcons, rfl⟩⟩ :=
        Subtype.ext hx
      rw [hxeq]
      exact hg_eval m hcons
    · rintro ⟨m, hm, rfl⟩
      have hcons := mem_consistentPlotkinCarrier_iff.mp R.2 m hm
      exact ⟨⟨principalRoundIdeal _ m, subset_scottClosure _ ⟨m, hcons, rfl⟩⟩, ⟨m, hm, rfl⟩,
        hg_eval m hcons⟩
  rw [hset] at hglub
  exact hglub.unique (hfHat_isLUB R)

end FreeConstruction

end Papers.arxiv_2503_06036
