module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2503_23404.GlobalDecay
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restriction Transfer, `L^∞` Bound, and Direct Global Fourier Bounds

This module formalizes the restriction bijection `A ⊆ Ω_{z'} ↔ A' ⊆ Ω^{U', m'}`, Equation (3.3)
(`abs_normCondProb_le`, `eq:infty_norm_bd`), elementary finite-sum AM-GM
(`prod_le_div_pow_of_sum_le`), and the direct globalness Fourier coefficient bound
(`abs_fourierCoeff_normCondProb_le`) from Section 3.3 of *Multi-Pass Streaming Lower Bounds for
Approximating Max-Cut* (`arXiv:2503.23404`, `global_rectangle.tex:502-540`).
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

section RestrictionTransfer

variable {U : Type*} [Fintype U] [DecidableEq U]

private theorem ofBool_beq_neg_aux (l : EdgeLabel) (hl : l ≠ .zero) :
    EdgeLabel.ofBool (l == .neg) = l := by
  cases l
  · rfl
  · exact absurd rfl hl
  · rfl

private theorem beq_neg_ofBool_aux (b : Bool) : (EdgeLabel.ofBool b == .neg) = b := by
  cases b <;> rfl

/-- Canonical embedding `Ω^{U \ N(supp z'), m - |supp z'|} → Ω_{z'}` fixing `z'` on `supp z'`. -/
noncomputable def restrictEmbed {m : ℕ} {z' : SignedGraph U} (hz' : IsRestriction m z')
    (y' : RestrictedMatching U m (supp z')) : LabeledMatching U m :=
  embedMatching (isMatching_and_card_le_of_isRestriction hz').1
    (isMatching_and_card_le_of_isRestriction hz').2 y' (fun e => z' e.1 == .neg)

theorem restrictEmbed_mem {m : ℕ} {z' : SignedGraph U} (hz' : IsRestriction m z')
    (y' : RestrictedMatching U m (supp z')) :
    restrictEmbed hz' y' ∈ restrictedSpace m z' := by
  rw [mem_restrictedSpace]
  intro e he
  simp only [restrictEmbed]
  rw [embedMatching_apply_mem _ _ y' _ (mem_supp.mpr he)]
  exact ofBool_beq_neg_aux _ he

theorem restrictEmbed_injective {m : ℕ} {z' : SignedGraph U} (hz' : IsRestriction m z') :
    Function.Injective (restrictEmbed hz') := by
  intro y₁ y₂ h
  have hinj := embedMatching_injective (isMatching_and_card_le_of_isRestriction hz').1
    (isMatching_and_card_le_of_isRestriction hz').2 (a₁ := (y₁, _)) (a₂ := (y₂, _)) h
  exact (Prod.ext_iff.mp hinj).1

theorem restrictEmbed_surjective {m : ℕ} {z' : SignedGraph U} (hz' : IsRestriction m z')
    {y : LabeledMatching U m} (hy : y ∈ restrictedSpace m z') :
    ∃ y' : RestrictedMatching U m (supp z'), restrictEmbed hz' y' = y := by
  have hsub : supp z' ⊆ supp y.toFun := (mem_restrictedSpace.mp hy).supp_subset
  obtain ⟨⟨y', σ⟩, hEq⟩ := (embedMatchingEquiv (isMatching_and_card_le_of_isRestriction hz').1
    (isMatching_and_card_le_of_isRestriction hz').2).surjective ⟨y, hsub⟩
  have hval : embedMatching (isMatching_and_card_le_of_isRestriction hz').1
      (isMatching_and_card_le_of_isRestriction hz').2 y' σ = y :=
    (embedMatchingEquiv_apply _ _ (y', σ)).symm.trans (congrArg Subtype.val hEq)
  have hσ : σ = fun e => z' e.1 == .neg := by
    funext e
    have h1 := congrFun (congrArg LabeledMatching.toFun hval) e.1
    rw [embedMatching_apply_mem _ _ y' σ e.2] at h1
    rw [(mem_restrictedSpace.mp hy) e.1 (mem_supp.mp e.2)] at h1
    simpa only [beq_neg_ofBool_aux] using congrArg (· == .neg) h1
  subst hσ
  exact ⟨y', hval⟩

/-- Preimage `A' ⊆ Ω^{U \ N(supp z'), m - |supp z'|}` of `A ⊆ Ω_{z'}` under `restrictEmbed`. -/
noncomputable def restrictSet {m : ℕ} {z' : SignedGraph U} (hz' : IsRestriction m z')
    (A : Finset (LabeledMatching U m)) : Finset (RestrictedMatching U m (supp z')) :=
  univ.filter fun y' => restrictEmbed hz' y' ∈ A

theorem mem_restrictSet {m : ℕ} {z' : SignedGraph U} (hz' : IsRestriction m z')
    {A : Finset (LabeledMatching U m)} {y' : RestrictedMatching U m (supp z')} :
    y' ∈ restrictSet hz' A ↔ restrictEmbed hz' y' ∈ A := by
  simp [restrictSet]

theorem card_restrictSet {m : ℕ} {z' : SignedGraph U} (hz' : IsRestriction m z')
    {A : Finset (LabeledMatching U m)} (hA : A ⊆ restrictedSpace m z') :
    (restrictSet hz' A).card = A.card := by
  refine Finset.card_bij (fun y' _ => restrictEmbed hz' y') ?_ ?_ ?_
  · intro y' hy'; exact (mem_restrictSet hz').mp hy'
  · intro _ _ _ _ h; exact restrictEmbed_injective hz' h
  · intro y hy
    obtain ⟨y', rfl⟩ := restrictEmbed_surjective hz' (hA hy)
    exact ⟨y', (mem_restrictSet hz').mpr hy, rfl⟩

/-- Pulling back a `z'`-global set `A ⊆ Ω_{z'}` to `Ω^{U \ N(supp z'), m - |supp z'|}` yields a
global set (`global_rectangle.tex:503-511`). -/
theorem isGlobal_restrictSet {m : ℕ} {z' : SignedGraph U} (hz' : IsRestriction m z')
    {A : Finset (LabeledMatching U m)} (hA : IsGlobalSet z' A) :
    IsGlobal (restrictSet hz' A) := by
  classical
  rcases isGlobalSet_iff.mp hA with ⟨hAsub, hAglob⟩
  set U' := {u : U // u ∉ incidentVertices (supp z')}
  set m' := m - (supp z').card
  rw [isGlobal_iff, isGlobalSet_iff]
  refine ⟨fun _ _ => by simp, ?_⟩
  intro z₁ hz₁ _
  -- Lift `z₁ : SignedGraph U'` to `z : SignedGraph U` extending `z'`
  let z : SignedGraph U := fun e =>
    if e ∈ supp z' then z' e
    else if h2 : ∀ u ∈ e.1, u ∉ incidentVertices (supp z') then z₁ (unliftEdge e h2)
    else .zero
  have hSub : Subsumes z z' := by
    intro e he
    simp only [z, mem_supp.mpr he, ↓reduceIte]
  have hsupp_z : supp z =
      supp z' ∪ (supp z₁).map (liftEdgeEmb fun u => u ∉ incidentVertices (supp z')) := by
    ext e
    simp only [mem_supp, mem_union, mem_map, liftEdgeEmb_apply, z]
    split_ifs with h1 h2
    · simp [h1]
    · simp only [h1, false_or]
      constructor
      · intro hne; exact ⟨unliftEdge e h2, hne, liftEdge_unliftEdge e h2⟩
      · rintro ⟨e', he', rfl⟩
        have heq : unliftEdge (liftEdge e') h2 = e' :=
          liftEdge_injective (liftEdge_unliftEdge (liftEdge e') h2)
        rwa [heq]
    · simp only [h1, false_or, ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
      intro e' _ heq
      apply h2
      intro u hu
      rw [← heq] at hu
      exact ((mem_liftEdge_iff e' u).mp hu).1
  have hdisj : Disjoint (supp z')
      ((supp z₁).map (liftEdgeEmb fun u => u ∉ incidentVertices (supp z'))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_map.mp he2 with ⟨e', _, rfl⟩
    rw [liftEdgeEmb_apply] at he1
    rcases e' with ⟨x', hx'⟩
    induction x' using Sym2.ind with
    | _ a b =>
      have ha : a.1 ∈ (liftEdge ⟨s(a, b), hx'⟩).1 :=
        (mem_liftEdge_iff _ a.1).mpr ⟨a.2, Sym2.mem_mk_left a b⟩
      exact a.2 (mem_incidentVertices.mpr ⟨_, he1, ha⟩)
  have hcard_z : (supp z).card - (supp z').card = (supp z₁).card := by
    rw [hsupp_z, card_union_of_disjoint hdisj, card_map]; omega
  have hmem_iff (y' : RestrictedMatching U m (supp z')) :
      y' ∈ restrictedSpace m' z₁ ↔ restrictEmbed hz' y' ∈ restrictedSpace m z := by
    simp only [mem_restrictedSpace]
    constructor
    · intro hy' e he
      have he_mem : e ∈ supp z := mem_supp.mpr he
      rw [hsupp_z, mem_union] at he_mem
      rcases he_mem with h1 | h2
      · rw [show z e = z' e by simp only [z, h1, ↓reduceIte]]
        exact (mem_restrictedSpace.mp (restrictEmbed_mem hz' y')) e (mem_supp.mp h1)
      · rcases mem_map.mp h2 with ⟨e', he', rfl⟩
        rw [liftEdgeEmb_apply]
        have hnot1 : liftEdge e' ∉ supp z' := Finset.disjoint_right.mp hdisj
          (mem_map.mpr ⟨e', he', liftEdgeEmb_apply e'⟩)
        have hP : ∀ u ∈ (liftEdge e').1, u ∉ incidentVertices (supp z') := fun u hu =>
          ((mem_liftEdge_iff e' u).mp hu).1
        have hze : z (liftEdge e') = z₁ e' := by
          simp only [z, hnot1, ↓reduceIte, dite_eq_left hP]
          congr 1; exact liftEdge_injective (liftEdge_unliftEdge (liftEdge e') hP)
        rw [hze, restrictEmbed, embedMatching_apply_lift]
        exact hy' e' (mem_supp.mp he')
    · intro hy e' he'
      have hnot1 : liftEdge e' ∉ supp z' := Finset.disjoint_right.mp hdisj
        (mem_map.mpr ⟨e', mem_supp.mpr he', liftEdgeEmb_apply e'⟩)
      have hP : ∀ u ∈ (liftEdge e').1, u ∉ incidentVertices (supp z') := fun u hu =>
        ((mem_liftEdge_iff e' u).mp hu).1
      have hze : z (liftEdge e') = z₁ e' := by
        simp only [z, hnot1, ↓reduceIte, dite_eq_left hP]
        congr 1; exact liftEdge_injective (liftEdge_unliftEdge (liftEdge e') hP)
      have h1 := hy (liftEdge e') (by rwa [hze])
      rwa [hze, restrictEmbed, embedMatching_apply_lift] at h1
  have hz_rest : IsRestriction m z := by
    obtain ⟨y', hy'⟩ := hz₁
    exact ⟨restrictEmbed hz' y', (hmem_iff y').mp hy'⟩
  have hcard_space : (restrictedSpace m' z₁).card = (restrictedSpace m z).card := by
    refine Finset.card_bij (fun y' _ => restrictEmbed hz' y') ?_ ?_ ?_
    · intro y' hy'; exact (hmem_iff y').mp hy'
    · intro _ _ _ _ h; exact restrictEmbed_injective hz' h
    · intro y hy
      obtain ⟨y', rfl⟩ := restrictEmbed_surjective hz' (restrictedSpace_subset_of_subsumes hSub hy)
      exact ⟨y', (hmem_iff y').mpr hy, rfl⟩
  have hcard_inter :
      (restrictSet hz' A ∩ restrictedSpace m' z₁).card = (A ∩ restrictedSpace m z).card := by
    refine Finset.card_bij (fun y' _ => restrictEmbed hz' y') ?_ ?_ ?_
    · intro y' hy'
      rcases mem_inter.mp hy' with ⟨h1, h2⟩
      exact mem_inter.mpr ⟨(mem_restrictSet hz').mp h1, (hmem_iff y').mp h2⟩
    · intro _ _ _ _ h; exact restrictEmbed_injective hz' h
    · intro y hy
      rcases mem_inter.mp hy with ⟨h1, h2⟩
      obtain ⟨y', rfl⟩ := restrictEmbed_surjective hz' (hAsub h1)
      exact ⟨y', mem_inter.mpr ⟨(mem_restrictSet hz').mpr h1, (hmem_iff y').mpr h2⟩, rfl⟩
  have hcard_full : (restrictedSpace m' (zeroConstraint U')).card =
    (restrictedSpace m z').card := by
    rw [restrictedSpace_zeroConstraint, card_univ, card_restrictedSpace hz']
  have hcard_A0 : (restrictSet hz' A ∩ restrictedSpace m' (zeroConstraint U')).card =
      (A ∩ restrictedSpace m z').card := by
    rw [restrictedSpace_zeroConstraint, inter_univ, card_restrictSet hz' hAsub,
      inter_eq_left.mpr hAsub]
  have hglob := hAglob z hz_rest hSub
  rw [hcard_z] at hglob
  rw [supp_zeroConstraint, card_empty, Nat.sub_zero, hcard_inter, hcard_space, hcard_A0, hcard_full]
  exact hglob

/-- If `A ⊆ Ω_{z'}` and `x ∉ L(z')`, then `Pr[x | A] = 0` (`global_rectangle.tex:112`). -/
theorem condProb_eq_zero_of_not_mem_affineSubspace {m : ℕ} {z' : SignedGraph U}
    {A : Finset (LabeledMatching U m)} (hA : A ⊆ restrictedSpace m z')
    {x : U → Bool} (hx : x ∉ affineSubspace z') : condProb A x = 0 := by
  rw [condProb_eq]
  have hsum : ∑ y ∈ A, (if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) /
      (affineSubspace y.toFun).card = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have hnot : x ∉ affineSubspace y.toFun := fun hmem =>
      hx (affineSubspace_antitone (mem_restrictedSpace.mp (hA hy)) hmem)
    simp [hnot]
  rw [hsum, mul_zero]

/-- Conditional probability transfer across the restriction bijection (`global_rectangle.tex:538`):
for `A ⊆ Ω_{z'}` and `x ∈ L(z')`,
`2^{|U| - |supp z'|} Pr[x | A] = 2^{|U'|} Pr[x|_{U'} | A']`. -/
theorem condProb_eq_restrict {m : ℕ} {z' : SignedGraph U} (hz' : IsRestriction m z')
    (hmn : 2 * m ≤ Fintype.card U) {A : Finset (LabeledMatching U m)}
    (hA : A ⊆ restrictedSpace m z') {x : U → Bool} (hx : x ∈ affineSubspace z') :
    (2 : ℝ) ^ (Fintype.card U - (supp z').card) * condProb A x =
      (2 : ℝ) ^ Fintype.card {u : U // u ∉ incidentVertices (supp z')} *
        condProb (restrictSet hz' A) (fun u => x u.1) := by
  have hzm := (isMatching_and_card_le_of_isRestriction hz').1
  have hzc := (isMatching_and_card_le_of_isRestriction hz').2
  set U' := {u : U // u ∉ incidentVertices (supp z')}
  set m' := m - (supp z').card
  have hU'_card : Fintype.card U' = Fintype.card U - 2 * (supp z').card :=
    card_compl_incidentVertices hzm
  have hcons_iff (y' : RestrictedMatching U m (supp z')) :
      x ∈ affineSubspace (restrictEmbed hz' y').toFun ↔
        (fun u : U' => x u.1) ∈ affineSubspace y'.toFun := by
    simp only [mem_affineSubspace]
    constructor
    · intro hx' e' u' v' huv'
      have hlift_val : (liftEdge e').1 = s(u'.1, v'.1) := by
        have hu : u'.1 ∈ (liftEdge e').1 :=
          (mem_liftEdge_iff e' u'.1).mpr ⟨u'.2, huv' ▸ Sym2.mem_mk_left u' v'⟩
        have hv : v'.1 ∈ (liftEdge e').1 :=
          (mem_liftEdge_iff e' v'.1).mpr ⟨v'.2, huv' ▸ Sym2.mem_mk_right u' v'⟩
        have hne : u'.1 ≠ v'.1 := fun h =>
          e'.2 (huv'.symm ▸ Sym2.mk_isDiag_iff.mpr (Subtype.ext h))
        rcases hle : liftEdge e' with ⟨s, hs⟩
        rw [hle] at hu hv
        induction s using Sym2.ind with
        | _ a b =>
          rw [Sym2.mem_iff] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with h | h
          · exact absurd h.symm hne
          · subst h; rfl
          · subst h; exact Sym2.eq_swap
          · exact absurd h.symm hne
      have h1 := hx' (liftEdge e') u'.1 v'.1 hlift_val
      rwa [restrictEmbed, embedMatching_apply_lift] at h1
    · intro hx' e u v huv
      by_cases h1 : e ∈ supp z'
      · have hze : (restrictEmbed hz' y').toFun e = z' e :=
          (mem_restrictedSpace.mp (restrictEmbed_mem hz' y')) e (mem_supp.mp h1)
        rw [hze]
        exact (mem_affineSubspace.mp hx) e u v huv
      · by_cases h2 : ∀ w ∈ e.1, w ∉ incidentVertices (supp z')
        · have hu : u ∉ incidentVertices (supp z') := h2 u (by rw [huv]; simp)
          have hv : v ∉ incidentVertices (supp z') := h2 v (by rw [huv]; simp)
          have hlift : liftEdge (unliftEdge e h2) = e := liftEdge_unliftEdge e h2
          have hfun : (restrictEmbed hz' y').toFun e = y'.toFun (unliftEdge e h2) := by
            conv_lhs => rw [← hlift]
            exact embedMatching_apply_lift _ _ y' _ (unliftEdge e h2)
          rw [hfun]
          have huv' : (unliftEdge e h2).1 = s(⟨u, hu⟩, ⟨v, hv⟩) := by
            have hu' : (⟨u, hu⟩ : U') ∈ (unliftEdge e h2).1 :=
              ((mem_liftEdge_iff (unliftEdge e h2) u).mp
                (by rw [hlift, huv]; exact Sym2.mem_mk_left u v)).2
            have hv' : (⟨v, hv⟩ : U') ∈ (unliftEdge e h2).1 :=
              ((mem_liftEdge_iff (unliftEdge e h2) v).mp
                (by rw [hlift, huv]; exact Sym2.mem_mk_right u v)).2
            have hne : (⟨u, hu⟩ : U') ≠ ⟨v, hv⟩ := fun h =>
              e.2 (huv.symm ▸ Sym2.mk_isDiag_iff.mpr (congrArg Subtype.val h))
            rcases hun : unliftEdge e h2 with ⟨s, hs⟩
            rw [hun] at hu' hv'
            induction s using Sym2.ind with
            | _ a b =>
              rw [Sym2.mem_iff] at hu' hv'
              rcases hu' with rfl | rfl <;> rcases hv' with h | h
              · exact absurd h.symm hne
              · subst h; rfl
              · subst h; exact Sym2.eq_swap
              · exact absurd h.symm hne
          exact hx' (unliftEdge e h2) ⟨u, hu⟩ ⟨v, hv⟩ huv'
        · rw [restrictEmbed, embedMatching_apply_other _ _ y' _ h1 h2]
          simp
  rw [condProb_eq, condProb_eq, card_restrictSet hz' hA]
  have hsum_eq :
      (2 : ℝ) ^ (Fintype.card U - (supp z').card) *
        ∑ y ∈ A, (if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) /
          (affineSubspace y.toFun).card =
      (2 : ℝ) ^ Fintype.card U' *
        ∑ y' ∈ restrictSet hz' A,
          (if (fun u : U' => x u.1) ∈ affineSubspace y'.toFun then (1 : ℝ) else 0) /
            (affineSubspace y'.toFun).card := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.sum_bij (fun y' _ => restrictEmbed hz' y') ?_ ?_ ?_ ?_).symm
    · intro y' hy'; exact (mem_restrictSet hz').mp hy'
    · intro _ _ _ _ h; exact restrictEmbed_injective hz' h
    · intro y hy
      obtain ⟨y', rfl⟩ := restrictEmbed_surjective hz' (hA hy)
      exact ⟨y', (mem_restrictSet hz').mpr hy, rfl⟩
    · intro y' _
      rw [card_affineSubspace_labeledMatching, card_affineSubspace_labeledMatching]
      simp only [hcons_iff y']
      push_cast
      have hpow1 : (2 : ℝ) ^ (Fintype.card U - (supp z').card) / (2 : ℝ) ^ (Fintype.card U - m) =
          (2 : ℝ) ^ m' := by
        rw [div_eq_iff (by positivity), ← pow_add]
        congr 1; omega
      have hpow2 : (2 : ℝ) ^ Fintype.card U' / (2 : ℝ) ^ (Fintype.card U' - m') =
          (2 : ℝ) ^ m' := by
        rw [div_eq_iff (by positivity), ← pow_add]
        congr 1; omega
      split_ifs
      · rw [mul_one_div, mul_one_div]
        exact hpow2.trans hpow1.symm
      · simp
  calc (2 : ℝ) ^ (Fintype.card U - (supp z').card) *
        ((A.card : ℝ)⁻¹ * ∑ y ∈ A, (if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) /
          (affineSubspace y.toFun).card)
      = (A.card : ℝ)⁻¹ * ((2 : ℝ) ^ (Fintype.card U - (supp z').card) *
          ∑ y ∈ A, (if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) /
            (affineSubspace y.toFun).card) := by ring
    _ = (A.card : ℝ)⁻¹ * ((2 : ℝ) ^ Fintype.card U' *
          ∑ y' ∈ restrictSet hz' A,
            (if (fun u : U' => x u.1) ∈ affineSubspace y'.toFun then (1 : ℝ) else 0) /
              (affineSubspace y'.toFun).card) := by rw [hsum_eq]
    _ = _ := by ring

/-- Exact count of labeled matchings `y ∈ Ω^{U, m}` consistent with a fixed bipartition `x`:
`#{y ∈ Ω^{U, m} | x ∈ L(y)} = |ℳ_{U, m}|` (`global_rectangle.tex:81,520-522`). -/
theorem card_labeledMatching_mem_affineSubspace {m : ℕ} (x : U → Bool) :
    (univ.filter fun y : LabeledMatching U m => x ∈ affineSubspace y.toFun).card =
      (matchings U m).card := by
  refine (Finset.card_bij
    (fun M hM => labelByBipartition x M (mem_matchings.mp hM).1 (mem_matchings.mp hM).2)
    ?_ ?_ ?_).symm
  · intro M hM
    exact mem_filter.mpr ⟨mem_univ _, mem_affineSubspace_labelByBipartition x M _ _⟩
  · intro M₁ hM₁ M₂ hM₂ hEq
    have hsupp := congrArg (fun y : LabeledMatching U m => supp y.toFun) hEq
    rwa [supp_labelByBipartition, supp_labelByBipartition] at hsupp
  · intro y hy
    have hx := (mem_filter.mp hy).2
    refine ⟨supp y.toFun, mem_matchings.mpr ⟨y.isMatching_supp, y.card_supp⟩, ?_⟩
    let y₁ := labelByBipartition x (supp y.toFun) y.isMatching_supp y.card_supp
    have hy₁_supp : supp y₁.toFun = supp y.toFun := supp_labelByBipartition x _ _ _
    have hy₁_aff : x ∈ affineSubspace y₁.toFun := mem_affineSubspace_labelByBipartition x _ _ _
    ext e
    by_cases he : e ∈ supp y.toFun
    · have he1 : e ∈ supp y₁.toFun := hy₁_supp.symm ▸ he
      rcases e with ⟨e', he'⟩
      induction e' using Sym2.ind with
      | _ u v =>
        have hc1 := (mem_affineSubspace.mp hy₁_aff) ⟨s(u, v), he'⟩ u v rfl
        have hc2 := (mem_affineSubspace.mp hx) ⟨s(u, v), he'⟩ u v rfl
        have hne1 : y₁.toFun ⟨s(u, v), he'⟩ ≠ .zero := mem_supp.mp he1
        have hne2 : y.toFun ⟨s(u, v), he'⟩ ≠ .zero := mem_supp.mp he
        cases h1 : y₁.toFun ⟨s(u, v), he'⟩ <;> cases h2 : y.toFun ⟨s(u, v), he'⟩
        · rfl
        · exact absurd h2 hne2
        · exact absurd (hc2.1 h2) (hc1.2 h1)
        · exact absurd h1 hne1
        · exact absurd h1 hne1
        · exact absurd h1 hne1
        · exact absurd (hc1.1 h1) (hc2.2 h2)
        · exact absurd h2 hne2
        · rfl
    · have hz1 : y₁.toFun e = .zero := by
        by_contra h; exact he (hy₁_supp ▸ mem_supp.mpr h)
      have hz2 : y.toFun e = .zero := by by_contra h; exact he (mem_supp.mpr h)
      rw [hz1, hz2]

/-- **Equation (3.3)** (`global_rectangle.tex:523-528`, `eq:infty_norm_bd`):
for any nonempty `A ⊆ Ω^{U, m}` (`2m ≤ |U|`), the normalized bipartition density satisfies
`|2^{|U|} Pr[x | A] - 1| ≤ |Ω^{U, m}| / |A|`. -/
theorem abs_normCondProb_le {m : ℕ} (hmn : 2 * m ≤ Fintype.card U)
    {A : Finset (LabeledMatching U m)} (hAne : A.Nonempty) (x : U → Bool) :
    |(2 : ℝ) ^ Fintype.card U * condProb A x - 1| ≤
      (Fintype.card (LabeledMatching U m) : ℝ) / (A.card : ℝ) := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have h1_le : (1 : ℝ) ≤ (Fintype.card (LabeledMatching U m) : ℝ) / (A.card : ℝ) := by
    rw [one_le_div hApos]; exact_mod_cast Finset.card_le_univ A
  have hnonneg : 0 ≤ (2 : ℝ) ^ Fintype.card U * condProb A x := by
    rw [condProb_eq]
    refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun y _ => ?_))
    split_ifs <;> positivity
  have hupper : (2 : ℝ) ^ Fintype.card U * condProb A x ≤
      (Fintype.card (LabeledMatching U m) : ℝ) / (A.card : ℝ) := by
    rw [condProb_eq, div_eq_inv_mul]
    have hsum_le : ∑ y ∈ A, (if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) /
          (affineSubspace y.toFun).card ≤
        ∑ y : LabeledMatching U m,
          (if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) /
            ((2 : ℝ) ^ (Fintype.card U - m)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A) fun y _ _ => ?_).trans_eq ?_
      · split_ifs <;> positivity
      · refine sum_congr rfl fun y _ => by
          rw [card_affineSubspace_labeledMatching]; push_cast; rfl
    have hsum_eval : ∑ y : LabeledMatching U m,
          (if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) / ((2 : ℝ) ^ (Fintype.card U - m)) =
        ((matchings U m).card : ℝ) / ((2 : ℝ) ^ (Fintype.card U - m)) := by
      rw [← Finset.sum_div, Finset.sum_boole, card_labeledMatching_mem_affineSubspace x]
    have hpow : (2 : ℝ) ^ Fintype.card U *
        (((matchings U m).card : ℝ) / ((2 : ℝ) ^ (Fintype.card U - m))) =
        (Fintype.card (LabeledMatching U m) : ℝ) := by
      rw [card_labeledMatching]
      push_cast
      rw [mul_div_assoc', div_eq_iff (by positivity)]
      have hsub : Fintype.card U = m + (Fintype.card U - m) := by omega
      conv_lhs => arg 1; arg 2; rw [hsub]
      rw [pow_add]; ring
    calc (2 : ℝ) ^ Fintype.card U * ((A.card : ℝ)⁻¹ *
          ∑ y ∈ A, (if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) /
            (affineSubspace y.toFun).card)
        = (A.card : ℝ)⁻¹ * ((2 : ℝ) ^ Fintype.card U *
          ∑ y ∈ A, (if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) /
            (affineSubspace y.toFun).card) := by ring
      _ ≤ (A.card : ℝ)⁻¹ * ((2 : ℝ) ^ Fintype.card U *
          (((matchings U m).card : ℝ) / ((2 : ℝ) ^ (Fintype.card U - m)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          rwa [← hsum_eval]
      _ = (A.card : ℝ)⁻¹ * (Fintype.card (LabeledMatching U m) : ℝ) := by rw [hpow]
  rw [abs_le]
  constructor <;> linarith

end RestrictionTransfer

/-! ### Direct Globalness Fourier Bound and Elementary AM-GM -/

section DirectGlobalFourier

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Elementary AM-GM inequality on finite sums: for nonempty `s` and nonnegative `a` with
`∑ i ∈ s, a i ≤ M`, we have `∏ i ∈ s, a i ≤ (M / |s|)^{|s|}`. -/
theorem prod_le_div_pow_of_sum_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) {M : ℝ} (hsum : ∑ i ∈ s, a i ≤ M) :
    ∏ i ∈ s, a i ≤ (M / (s.card : ℝ)) ^ s.card := by
  have hspos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hM0 : 0 ≤ M := (sum_nonneg ha).trans hsum
  rcases hM0.eq_or_lt with rfl | hMpos
  · have hzero : ∑ i ∈ s, a i = 0 := le_antisymm hsum (sum_nonneg ha)
    have hcard_ne : s.card ≠ 0 := Nat.ne_of_gt hs.card_pos
    obtain ⟨i₀, hi₀⟩ := hs
    have ha0 : a i₀ = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hzero i₀ hi₀
    rw [prod_eq_zero hi₀ ha0, zero_div, zero_pow hcard_ne]
  · set c : ℝ := M / (s.card : ℝ)
    have hc : 0 < c := div_pos hMpos hspos
    have hprod_div : (∏ i ∈ s, a i) / c ^ s.card ≤ 1 := by
      calc (∏ i ∈ s, a i) / c ^ s.card
          = ∏ i ∈ s, (a i / c) := by rw [Finset.prod_div_distrib, prod_const]
        _ ≤ ∏ i ∈ s, Real.exp (a i / c - 1) := by
            refine Finset.prod_le_prod₀ (fun i hi => div_nonneg (ha i hi) hc.le) (fun i _ => ?_)
            linarith [Real.add_one_le_exp (a i / c - 1)]
        _ = Real.exp (∑ i ∈ s, (a i / c - 1)) := (Real.exp_sum s _).symm
        _ ≤ Real.exp 0 := by
            refine Real.exp_le_exp.mpr ?_
            rw [sum_sub_distrib, ← Finset.sum_div, sum_const, nsmul_eq_mul, mul_one]
            have hdiv : (∑ i ∈ s, a i) / c ≤ (s.card : ℝ) := by
              rw [div_le_iff₀ hc]
              have hcs : (s.card : ℝ) * c = M := by simp only [c]; field_simp
              linarith
            linarith
        _ = 1 := Real.exp_zero
    rwa [div_le_one (pow_pos hc _)] at hprod_div

/-- Direct globalness bound on individual even Fourier coefficients of `f(x) = 2^{|U|} Pr[x|A] - 1`:
for a nonempty global set `A ⊆ Ω^{U, m}` (`2m ≤ |U|`) and `|S| = 2r` (`r ≥ 1`),
`|f̂(S)| ≤ (24 m r / |U|²)^r`. -/
theorem abs_fourierCoeff_normCondProb_le {m r : ℕ} (hmn : 2 * m ≤ Fintype.card U)
    {A : Finset (LabeledMatching U m)} (hA : IsGlobal A) (hAne : A.Nonempty)
    {S : Finset U} (hr : 1 ≤ r) (hS : S.card = 2 * r) :
    |Cslib.BitString.fourierCoeff (fun x : U → Bool => (2 : ℝ) ^ Fintype.card U * condProb A x - 1)
      S| ≤ ((24 * (m : ℝ) * (r : ℝ)) / ((Fintype.card U : ℝ) ^ 2)) ^ r := by
  classical
  set f : (U → Bool) → ℝ := fun x => (2 : ℝ) ^ Fintype.card U * condProb A x - 1
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hSne : S ≠ ∅ := by intro h; subst h; simp at hS; omega
  -- Exact formula for `f̂(S)` (same derivation as in `global_implies_decay`)
  have hf_hat : Cslib.BitString.fourierCoeff f S =
      (A.card : ℝ)⁻¹ * ∑ y ∈ A, ∑ M ∈ perfectMatchings S, monomialEval M y := by
    rw [Cslib.BitString.fourierCoeff]
    have h1 : 𝔼 x : U → Bool, f x * Cslib.BitString.chi ℝ S x =
        (𝔼 x : U → Bool, (2 : ℝ) ^ Fintype.card U * condProb A x * Cslib.BitString.chi ℝ S x) -
          (𝔼 x : U → Bool, Cslib.BitString.chi ℝ S x) := by
      simp only [f, sub_mul, one_mul, expect_sub_distrib]
    have hchi0 : 𝔼 x : U → Bool, Cslib.BitString.chi ℝ S x = 0 := by
      have h := Cslib.BitString.fourierCoeff_chi (ι := U) S ∅
      rw [← Cslib.BitString.fourierCoeff_empty (Cslib.BitString.chi ℝ S), h]
      simp [hSne]
    have hcond : 𝔼 x : U → Bool, (2 : ℝ) ^ Fintype.card U * condProb A x *
          Cslib.BitString.chi ℝ S x =
        (A.card : ℝ)⁻¹ * ∑ y ∈ A, ∑ M ∈ perfectMatchings S, monomialEval M y := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat]
      have hcancel : (∑ x : U → Bool, (2 : ℝ) ^ Fintype.card U * condProb A x *
            Cslib.BitString.chi ℝ S x) / (2 : ℝ) ^ Fintype.card U =
          ∑ x : U → Bool, condProb A x * Cslib.BitString.chi ℝ S x := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun x _ => by rw [mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
      rw [hcancel]
      simp_rw [condProb_eq, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun y _ => ?_
      have hflt : ∑ x : U → Bool,
            ((if x ∈ affineSubspace y.toFun then (1 : ℝ) else 0) /
              (affineSubspace y.toFun).card) * Cslib.BitString.chi ℝ S x =
          ((affineSubspace y.toFun).card : ℝ)⁻¹ *
            ∑ x ∈ affineSubspace y.toFun, Cslib.BitString.chi ℝ S x := by
        rw [← Finset.sum_filter_of_ne (p := fun x => x ∈ affineSubspace y.toFun) fun x _ hne => by
          by_contra hnot; apply hne; simp [hnot]]
        have hfeq : univ.filter (fun x : U → Bool => x ∈ affineSubspace y.toFun) =
            affineSubspace y.toFun := by ext; simp
        rw [hfeq, Finset.mul_sum]
        exact sum_congr rfl fun x hx => by simp [hx, div_eq_inv_mul]
      rw [hflt, avg_chi_affineSubspace y S]
    rw [h1, hcond, hchi0, sub_zero]
  by_cases hrm : m < r
  · have hzero : Cslib.BitString.fourierCoeff f S = 0 := by
      rw [hf_hat]
      suffices ∀ y ∈ A, ∑ M ∈ perfectMatchings S, monomialEval M y = 0 by
        rw [sum_eq_zero this, mul_zero]
      intro y _
      refine sum_eq_zero fun M hM => ?_
      have hMcard : M.card = r := by
        have := card_incidentVertices (mem_perfectMatchings.mp hM).1
        rw [(mem_perfectMatchings.mp hM).2, hS] at this; omega
      have hnot : ¬(M ⊆ supp y.toFun) := fun hsub => by
        have := card_le_card hsub; rw [hMcard, y.card_supp] at this; omega
      rw [Finset.not_subset] at hnot
      obtain ⟨e, heM, hen⟩ := hnot
      have hz : y.toFun e = .zero := by by_contra h; exact hen (mem_supp.mpr h)
      rw [monomialEval_apply]; exact prod_eq_zero heM (by simp [hz])
    rw [hzero, abs_zero]; positivity
  have hrm' : r ≤ m := not_lt.mp hrm
  have h2rn : 2 * r ≤ Fintype.card U := by omega
  have hOm_pos : (0 : ℝ) < (Fintype.card (LabeledMatching U m) : ℝ) := by
    have := nonempty_labeledMatching_of_le U hmn
    exact Nat.cast_pos.mpr Fintype.card_pos
  -- Bound each `M ∈ perfectMatchings S` by `2^r * psi |U| m r` via globalness of `A`
  have hM_bd (M : Finset (Edge U)) (hM : M ∈ perfectMatchings S) :
      (A.card : ℝ)⁻¹ * ∑ y ∈ A, |monomialEval M y| ≤ (2 : ℝ) ^ r * psi (Fintype.card U) m r := by
    have hMm : IsMatching M := (mem_perfectMatchings.mp hM).1
    have hMcard : M.card = r := by
      have := card_incidentVertices hMm
      rw [(mem_perfectMatchings.mp hM).2, hS] at this; omega
    have habs_mon (y : LabeledMatching U m) :
        |monomialEval M y| = if M ⊆ supp y.toFun then (1 : ℝ) else 0 := by
      rw [monomialEval_apply, Finset.abs_prod]
      by_cases hsub : M ⊆ supp y.toFun
      · simp only [hsub, ↓reduceIte]
        refine prod_eq_one fun e he => ?_
        have hne := mem_supp.mp (hsub he)
        cases hy : y.toFun e
        · norm_num
        · exact absurd hy hne
        · norm_num
      · simp only [hsub, ↓reduceIte]
        rw [Finset.not_subset] at hsub
        obtain ⟨e, heM, hen⟩ := hsub
        have hz : y.toFun e = .zero := by by_contra h; exact hen (mem_supp.mpr h)
        exact prod_eq_zero heM (by simp [hz])
    simp_rw [habs_mon]
    rw [Finset.sum_boole]
    -- Partition `{y ∈ A | M ⊆ supp y}` by sign assignment `σ : M → Bool`
    let zOf (σ : M → Bool) : SignedGraph U :=
      fun e => if h : e ∈ M then EdgeLabel.ofBool (σ ⟨e, h⟩) else .zero
    have hsupp_zOf (σ : M → Bool) : supp (zOf σ) = M := by
      ext e; simp only [mem_supp, zOf]; split_ifs with h <;> simp [h]
    have hpart : (A.filter fun y => M ⊆ supp y.toFun).card =
        ∑ σ : M → Bool, (A ∩ restrictedSpace m (zOf σ)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext y
        simp only [mem_filter, mem_biUnion, mem_univ, true_and, mem_inter, mem_restrictedSpace]
        constructor
        · intro ⟨hyA, hsub⟩
          refine ⟨fun e => y.toFun e.1 == .neg, hyA, fun e he => ?_⟩
          have heM : e ∈ M := by by_contra h; simp [zOf, h] at he
          simp only [zOf, dite_eq_left heM]
          exact (ofBool_beq_neg_aux _ (mem_supp.mp (hsub heM))).symm
        · rintro ⟨σ, hyA, hsub⟩
          refine ⟨hyA, fun e heM => ?_⟩
          have hne : zOf σ e ≠ .zero := by simp [zOf, heM]
          exact mem_supp.mpr (by rw [hsub e hne]; exact hne)
      · intro σ₁ _ σ₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y h1 h2
        apply hne
        funext e
        have h1' := (mem_restrictedSpace.mp (mem_inter.mp h1).2) e.1 (by simp [zOf, e.2])
        have h2' := (mem_restrictedSpace.mp (mem_inter.mp h2).2) e.1 (by simp [zOf, e.2])
        simp only [zOf, dite_eq_left e.2] at h1' h2'
        have heq := h1'.symm.trans h2'
        simpa only [beq_neg_ofBool_aux] using congrArg (· == .neg) heq
    have hterm_bd (σ : M → Bool) :
        ((A ∩ restrictedSpace m (zOf σ)).card : ℝ) / (A.card : ℝ) ≤ psi (Fintype.card U) m r := by
      have hrest : IsRestriction m (zOf σ) :=
        (isRestriction_iff hmn).mpr ⟨by rwa [hsupp_zOf], by rw [hsupp_zOf, hMcard]; exact hrm'⟩
      have hglob := (isGlobalSet_iff.mp (isGlobal_iff.mp hA)).2 (zOf σ) hrest
        (subsumes_zeroConstraint _)
      rw [restrictedSpace_zeroConstraint, inter_univ, card_univ, supp_zeroConstraint, card_empty,
        Nat.sub_zero, hsupp_zOf, hMcard] at hglob
      have hsp_pos : (0 : ℝ) < ((restrictedSpace m (zOf σ)).card : ℝ) :=
        Nat.cast_pos.mpr hrest.card_pos
      have hmul := (div_le_iff₀ hsp_pos).mp hglob
      have hdiv := card_restrictedSpace_div hrest hmn
      rw [hsupp_zOf, hMcard] at hdiv
      rw [div_le_iff₀ hApos]
      calc ((A ∩ restrictedSpace m (zOf σ)).card : ℝ)
          ≤ (2 : ℝ) ^ r * ((A.card : ℝ) / (Fintype.card (LabeledMatching U m) : ℝ)) *
              ((restrictedSpace m (zOf σ)).card : ℝ) := hmul
        _ = (2 : ℝ) ^ r *
              (((restrictedSpace m (zOf σ)).card : ℝ) / (Fintype.card (LabeledMatching U m) : ℝ)) *
              (A.card : ℝ) := by ring
        _ = (2 : ℝ) ^ r * ((2 : ℝ)⁻¹ ^ r * psi (Fintype.card U) m r) * (A.card : ℝ) := by
            rw [hdiv]
        _ = psi (Fintype.card U) m r * (A.card : ℝ) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
    rw [hpart]
    push_cast
    rw [Finset.mul_sum]
    calc ∑ σ : M → Bool, (A.card : ℝ)⁻¹ * ((A ∩ restrictedSpace m (zOf σ)).card : ℝ)
        = ∑ σ : M → Bool, ((A ∩ restrictedSpace m (zOf σ)).card : ℝ) / (A.card : ℝ) :=
          sum_congr rfl fun σ _ => by rw [div_eq_inv_mul]
      _ ≤ ∑ _σ : M → Bool, psi (Fintype.card U) m r := sum_le_sum fun σ _ => hterm_bd σ
      _ = (2 : ℝ) ^ r * psi (Fintype.card U) m r := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hMcard,
            nsmul_eq_mul]
          push_cast; rfl
  have hbinom_le : (m.choose r : ℝ) / (((Fintype.card U).choose (2 * r) : ℕ) : ℝ) ≤
      ((12 * (m : ℝ) * (r : ℝ)) / ((Fintype.card U : ℝ) ^ 2)) ^ r := by
    have hnum := choose_le_three_div_pow m r hr
    have hden := pow_div_le_choose (Fintype.card U) (2 * r) (by omega) h2rn
    have hn_pos : (0 : ℝ) < (Fintype.card U : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card U by omega)
    calc (m.choose r : ℝ) / (((Fintype.card U).choose (2 * r) : ℕ) : ℝ)
        ≤ (3 * (m : ℝ) / (r : ℝ)) ^ r / (((Fintype.card U : ℝ) / ((2 * r : ℕ) : ℝ)) ^ (2 * r)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = ((12 * (m : ℝ) * (r : ℝ)) / ((Fintype.card U : ℝ) ^ 2)) ^ r := by
          rw [pow_mul, ← div_pow]; congr 1; push_cast; field_simp; ring
  rw [hf_hat, abs_mul, abs_of_nonneg (inv_nonneg.mpr hApos.le), Finset.sum_comm]
  calc (A.card : ℝ)⁻¹ * |∑ M ∈ perfectMatchings S, ∑ y ∈ A, monomialEval M y|
      ≤ (A.card : ℝ)⁻¹ * ∑ M ∈ perfectMatchings S, ∑ y ∈ A, |monomialEval M y| := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun M _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ M ∈ perfectMatchings S, (A.card : ℝ)⁻¹ * ∑ y ∈ A, |monomialEval M y| :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ _M ∈ perfectMatchings S, (2 : ℝ) ^ r * psi (Fintype.card U) m r :=
        sum_le_sum fun M hM => hM_bd M hM
    _ = (2 : ℝ) ^ r * (psi (Fintype.card U) m r * ((perfectMatchings S).card : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ = (2 : ℝ) ^ r * ((m.choose r : ℝ) / (((Fintype.card U).choose (2 * r) : ℕ) : ℝ)) := by
        rw [card_perfectMatchings_eq hS, psi_mul_card_perfectMatchings hrm' hmn]
    _ ≤ (2 : ℝ) ^ r * ((12 * (m : ℝ) * (r : ℝ)) / ((Fintype.card U : ℝ) ^ 2)) ^ r :=
        mul_le_mul_of_nonneg_left hbinom_le (by positivity)
    _ = ((24 * (m : ℝ) * (r : ℝ)) / ((Fintype.card U : ℝ) ^ 2)) ^ r := by
        rw [← mul_pow]; congr 1; ring

end DirectGlobalFourier


end Papers.arxiv_2503_23404
