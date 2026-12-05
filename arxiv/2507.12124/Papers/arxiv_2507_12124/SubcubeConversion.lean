module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Riazanov, Anastasia Sofronova, Dmitry
   Sokolov, Weiqiang Yuan, "Searching for Falsified Clause in Random (log n)-CNFs is Hard for
   Randomized Communication", arXiv:2507.12124, https://arxiv.org/abs/2507.12124. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12124.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Converting general communication protocols into subcube-like protocols

This module formalizes Section 3.3 and Appendix D of arXiv:2507.12124:

## Main results

* `general_to_subcube_total`: Algorithm 2 (`alg:subcube`) converts any binary deterministic
  communication protocol `Π` of depth `d` into a total `γ`-subcube-like protocol tree `Π'`
  computing `Π` identically, with per-step entropy-deficiency drop (`fc:deficiency`), path
  codimension bound (`claim:codim_bound`), and per-step conditional exponential tail
  (`claim:tail_bound`).
* `exists_subcube_protocol_exp_error`: refined subcube conversion (`lemma:general_to_subcube`)
  producing a `γ`-subcube-like protocol of codimension at most `7 / (1 - γ) * d` agreeing with
  `Π` on all but an `exp (-d)` fraction of inputs.
* `exists_subcube_protocol_of_eps`: constant/polynomial-error conversion (`random-cnf-cc.tex:223`,
  citing Göös–Gur–Jain–Li 2025) of codimension at most `4 / ((1 - γ) * ε) * d` and error at most
  `ε`.
-/

public section

namespace Papers.arxiv_2507_12124

open Cslib Cslib.Communication Cslib.Probability

/-! ### Single-side density-restoring split step (`fc:deficiency` & `claim:tail_bound`) -/

section SplitStep

/-- Conditioning `PMF.uniformOfFinset X hX` on a nonempty subset `A ⊆ X` yields
`PMF.uniformOfFinset A hA`. -/
private theorem filter_uniformOfFinset_eq {α : Type*}
    {X A : Finset α} (hX : X.Nonempty) (hA : A.Nonempty) (hAX : A ⊆ X)
    (hsupp : ∃ a ∈ (A : Set α), a ∈ (PMF.uniformOfFinset X hX).support) :
    (PMF.uniformOfFinset X hX).filter (A : Set α) hsupp = PMF.uniformOfFinset A hA := by
  classical
  ext a
  apply (ENNReal.toReal_eq_toReal_iff' (_root_.PMF.apply_ne_top _ _)
    (_root_.PMF.apply_ne_top _ _)).mp
  rw [PMF.filter_apply_toReal, PMF.toOuterMeasure_uniformOfFinset_toReal]
  have hfilt : X.filter (· ∈ (A : Set α)) = A := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_coe, and_iff_right_iff_imp]
    exact fun hx ↦ hAX hx
  rw [hfilt]
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  by_cases ha : a ∈ A
  · simp only [Finset.mem_coe, ha, ↓reduceIte, PMF.uniformOfFinset_apply, hAX ha,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    field_simp [hXpos.ne', hApos.ne']
  · simp [ha, PMF.uniformOfFinset_apply]

/-- A single branch child produced by splitting `X` on one bit and applying the density-restoring
partition on `(fixedCoords X)ᶜ`. -/
private structure SplitChild (n : ℕ) where
  bit : Bool
  subset : Finset (BitString n)
  cost : ℝ

/-- One-step split of a nonempty `(fixedCoords X, γ)`-structured set `X` according to a single
Boolean message `send : BitString n → Bool`, producing pairwise disjoint `γ`-structured children
partitioning `X` and satisfying both `fc:deficiency` and `claim:tail_bound`. -/
private theorem exists_drp_split_step {n : ℕ} {X : Finset (BitString n)} (hX : X.Nonempty)
    {γ : ℝ} (hγ0 : 0 < γ) (send : BitString n → Bool) :
    ∃ cs : List (SplitChild n),
      (∀ c ∈ cs, c.subset.Nonempty ∧ c.subset ⊆ X ∧
        (∀ x ∈ c.subset, send x = c.bit) ∧
        (∃ hc : c.subset.Nonempty,
          IsStructured (PMF.uniformOfFinset c.subset hc) (fixedCoords c.subset) γ) ∧
        rectDeficiency c.subset (fixedCoords c.subset) - rectDeficiency X (fixedCoords X) ≤
          -(1 - γ) * ((fixedCoords c.subset).card - (fixedCoords X).card : ℝ) + c.cost) ∧
      cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.subset c₂.subset) ∧
      (∀ x ∈ X, ∃ c ∈ cs, x ∈ c.subset) ∧
      ∀ t : ℝ, 0 ≤ t →
        ((X.filter fun x ↦ ∃ c ∈ cs, x ∈ c.subset ∧ 1 + t ≤ c.cost).card : ℝ) ≤
          (2 : ℝ) ^ (-t) * X.card := by
  classical
  -- Construct children for a single branch `b : Bool`
  have hbranch : ∀ b : Bool,
      let Xb := X.filter fun x ↦ send x = b
      ∃ csb : List (SplitChild n),
        (∀ c ∈ csb, c.bit = b ∧ c.subset.Nonempty ∧ c.subset ⊆ Xb ∧
          (∃ hc : c.subset.Nonempty,
            IsStructured (PMF.uniformOfFinset c.subset hc) (fixedCoords c.subset) γ) ∧
          rectDeficiency c.subset (fixedCoords c.subset) - rectDeficiency X (fixedCoords X) ≤
            -(1 - γ) * ((fixedCoords c.subset).card - (fixedCoords X).card : ℝ) + c.cost) ∧
        csb.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.subset c₂.subset) ∧
        (∀ x ∈ Xb, ∃ c ∈ csb, x ∈ c.subset) ∧
        ∀ t : ℝ, 0 ≤ t →
          ((Xb.filter fun x ↦ ∃ c ∈ csb, x ∈ c.subset ∧ 1 + t ≤ c.cost).card : ℝ) ≤
            (2 : ℝ) ^ (-(1 + t)) * X.card := by
    intro b
    set Xb := X.filter fun x ↦ send x = b
    by_cases hXb : Xb.Nonempty
    · obtain ⟨L, hL1, hL2, hL3, hL4⟩ :=
        exists_densityRestoringPartition_on (PMF.uniformOfFinset Xb hXb) (fixedCoords X)ᶜ hγ0
      have hXbsub : Xb ⊆ X := Finset.filter_subset _ X
      have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
      have hXbpos : (0 : ℝ) < Xb.card := Nat.cast_pos.mpr hXb.card_pos
      let qb : ℝ := (Xb.card : ℝ) / X.card
      have hqb_pos : 0 < qb := div_pos hXbpos hXpos
      let costOf : ℕ → ℝ := fun j ↦
        Real.logb 2 (1 / qb) +
          Real.logb 2 (1 / (((DRPPiece.tailUnion L j).card : ℝ) / Xb.card))
      let csb : List (SplitChild n) :=
        (List.finRange L.length).map fun j ↦ ⟨b, (L[j.1]'j.2).subset, costOf j.1⟩
      -- Helper: every piece subset is inside `Xb`
      have hsub_Xb : ∀ p ∈ L, p.subset ⊆ Xb := fun p hp x hx ↦
        (PMF.mem_support_uniformOfFinset_iff hXb x).mp ((hL1 p hp).2.2.1 x hx)
      have htail_sub : ∀ j, DRPPiece.tailUnion L j ⊆ Xb := by
        intro j x hx
        obtain ⟨p, hp, hxp⟩ := (DRPPiece.mem_tailUnion_iff L j x).mp hx
        exact hsub_Xb p (List.mem_of_mem_drop hp) hxp
      refine ⟨csb, ?_, ?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        set p := L[j.1]'j.2
        have hpmem : p ∈ L := List.getElem_mem j.2
        obtain ⟨hp_ne, hp_subF, hp_supp, hp_fix⟩ := hL1 p hpmem
        obtain ⟨hsupp, hspread, hmin⟩ := hL4 j.1 j.2
        have hp_subXb : p.subset ⊆ Xb := hsub_Xb p hpmem
        have hp_subX : p.subset ⊆ X := hp_subXb.trans hXbsub
        have hfilt_eq : (PMF.uniformOfFinset Xb hXb).filter (p.subset : Set (BitString n)) hsupp =
            PMF.uniformOfFinset p.subset hp_ne :=
          filter_uniformOfFinset_eq hXb hp_ne hp_subXb hsupp
        -- Structuredness on `fixedCoords X ∪ p.fixed`
        let I' : Finset (Fin n) := fixedCoords X ∪ p.fixed
        have hdisj : Disjoint (fixedCoords X) p.fixed :=
          Finset.disjoint_right.mpr fun k hk ↦ Finset.mem_compl.mp (hp_subF hk)
        have hstruct_I' : IsStructured (PMF.uniformOfFinset p.subset hp_ne) I' γ := by
          have ⟨x₀, hx₀⟩ := hp_ne
          rw [isStructured_iff]
          refine ⟨⟨I'.restrict x₀, ?_⟩, ?_⟩
          · have hall : ∀ x ∈ p.subset, I'.restrict x = I'.restrict x₀ := by
              intro x hx
              funext ⟨k, hk⟩
              rcases Finset.mem_union.mp hk with hkX | hkp
              · exact eq_of_mem_fixedCoords hkX (hp_subX hx) (hp_subX hx₀)
              · have h1 := congrFun (hp_fix x hx) ⟨k, hkp⟩
                have h2 := congrFun (hp_fix x₀ hx₀) ⟨k, hkp⟩
                exact h1.trans h2.symm
            rw [coordMarginal_uniformOfFinset_apply_toReal hp_ne]
            have hfilt : p.subset.filter (fun x ↦ I'.restrict x = I'.restrict x₀) = p.subset := by
              ext x
              simp only [Finset.mem_filter, and_iff_left_iff_imp]
              exact hall x
            have hp_pos : (0 : ℝ) < p.subset.card := Nat.cast_pos.mpr hp_ne.card_pos
            rw [hfilt, div_self hp_pos.ne']
          · have hcompl : I'ᶜ = (fixedCoords X)ᶜ \ p.fixed := by
              ext k; simp [I']
            rw [hcompl, ← hfilt_eq]
            exact hspread
        have hfix_eq : I' = fixedCoords p.subset :=
          eq_fixedCoords_of_isStructured hp_ne hγ0 hstruct_I'
        refine ⟨rfl, hp_ne, hp_subXb, ⟨hp_ne, hfix_eq ▸ hstruct_I'⟩, ?_⟩
        -- Prove `fc:deficiency`
        rw [hfilt_eq, PMF.minEntropy_uniformOfFinset, PMF.minEntropy_uniformOfFinset,
          PMF.toOuterMeasure_uniformOfFinset_toReal] at hmin
        have hfilt_tail : Xb.filter (· ∈ (DRPPiece.tailUnion L j.1 : Set (BitString n))) =
            DRPPiece.tailUnion L j.1 := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_coe, and_iff_right_iff_imp]
          exact fun hx ↦ htail_sub j.1 hx
        rw [hfilt_tail] at hmin
        have hcard_I' : (fixedCoords p.subset).card = (fixedCoords X).card + p.fixed.card := by
          rw [← hfix_eq, Finset.card_union_of_disjoint hdisj]
        have hlog_qb : Real.logb 2 (1 / qb) = Real.logb 2 X.card - Real.logb 2 Xb.card := by
          have h1 : 1 / qb = (X.card : ℝ) / Xb.card := by
            dsimp only [qb]; field_simp [hXpos.ne', hXbpos.ne']
          rw [h1, Real.logb_div hXpos.ne' hXbpos.ne']
        rw [rectDeficiency_sub_eq]
        simp only [costOf, hcard_I', Nat.cast_add, hlog_qb]
        linarith
      · -- Pairwise disjointness
        rw [List.pairwise_map]
        have hfin : (List.finRange L.length).Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro i k hi hk hik
          simp [hik]
        refine hfin.imp fun {i k} hik ↦ ?_
        exact (List.pairwise_iff_getElem.mp hL2) i.1 k.1 i.2 k.2 hik
      · -- Coverage of `Xb`
        intro x hx
        have hmem := (hL3 x).mp ((PMF.mem_support_uniformOfFinset_iff hXb x).mpr hx)
        obtain ⟨p, hp, hxp⟩ := (DRPPiece.mem_tailUnion_iff L 0 x).mp hmem
        rw [List.drop_zero] at hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        exact ⟨⟨b, (L[j]'hj).subset, costOf j⟩,
          List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩, hxp⟩
      · -- Tail bound for branch `b`
        intro t ht
        set S_bad := Xb.filter fun x ↦ ∃ c ∈ csb, x ∈ c.subset ∧ 1 + t ≤ c.cost
        by_cases hS : S_bad.Nonempty
        · -- Find minimum index `j₀` with `1 + t ≤ costOf j₀`
          have hex_j : ∃ j : Fin L.length, 1 + t ≤ costOf j.1 := by
            obtain ⟨x, hx⟩ := hS
            obtain ⟨c, hc, _, hcost⟩ := (Finset.mem_filter.mp hx).2
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
            exact ⟨j, hcost⟩
          let badIdx : Finset (Fin L.length) := Finset.univ.filter fun j ↦ 1 + t ≤ costOf j.1
          have hbad_ne : badIdx.Nonempty := by
            obtain ⟨j, hj⟩ := hex_j
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
          obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image badIdx (fun j ↦ j.1) hbad_ne
          have hj₀_cost : 1 + t ≤ costOf j₀.1 := (Finset.mem_filter.mp hj₀_mem).2
          have hS_sub : S_bad ⊆ DRPPiece.tailUnion L j₀.1 := by
            intro x hx
            obtain ⟨c, hc, hxc, hcost⟩ := (Finset.mem_filter.mp hx).2
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
            have hj_ge : j₀.1 ≤ j.1 :=
              hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcost⟩)
            rw [DRPPiece.mem_tailUnion_iff]
            have hmem_drop : L[j.1]'j.2 ∈ L.drop j₀.1 := by
              rw [List.mem_iff_getElem]
              refine ⟨j.1 - j₀.1, by simp; omega, ?_⟩
              simp [Nat.add_sub_of_le hj_ge]
            exact ⟨L[j.1]'j.2, hmem_drop, hxc⟩
          have htail_ne : (DRPPiece.tailUnion L j₀.1).Nonempty := hS.mono hS_sub
          have htail_pos : (0 : ℝ) < (DRPPiece.tailUnion L j₀.1).card :=
            Nat.cast_pos.mpr htail_ne.card_pos
          set pge : ℝ := ((DRPPiece.tailUnion L j₀.1).card : ℝ) / Xb.card
          have hpge_pos : 0 < pge := div_pos htail_pos hXbpos
          have hprod_pos : 0 < qb * pge := mul_pos hqb_pos hpge_pos
          have hlog_sum : costOf j₀.1 = Real.logb 2 (1 / (qb * pge)) := by
            dsimp only [costOf, pge]
            rw [← Real.logb_mul (one_div_pos.mpr hqb_pos).ne' (one_div_pos.mpr hpge_pos).ne']
            congr 1
            ring
          rw [hlog_sum, Real.le_logb_iff_rpow_le one_lt_two (one_div_pos.mpr hprod_pos),
            le_div_iff₀ hprod_pos] at hj₀_cost
          have hqp_le : qb * pge ≤ (2 : ℝ) ^ (-(1 + t)) := by
            rw [Real.rpow_neg zero_le_two, le_inv_comm₀ hprod_pos (Real.rpow_pos_of_pos two_pos _),
              ← one_div, le_div_iff₀ hprod_pos]
            exact hj₀_cost
          have hcard_eq : ((DRPPiece.tailUnion L j₀.1).card : ℝ) = qb * pge * X.card := by
            dsimp only [qb, pge]
            field_simp [hXpos.ne', hXbpos.ne']
          calc (S_bad.card : ℝ)
              ≤ (DRPPiece.tailUnion L j₀.1).card := Nat.cast_le.mpr (Finset.card_le_card hS_sub)
            _ = qb * pge * X.card := hcard_eq
            _ ≤ (2 : ℝ) ^ (-(1 + t)) * X.card :=
                mul_le_mul_of_nonneg_right hqp_le (Nat.cast_nonneg _)
        · have hSe : S_bad = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          rw [hSe, Finset.card_empty, Nat.cast_zero]
          positivity
    · have hXbe : Xb = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXb
      refine ⟨[], by simp, by simp, fun x hx ↦ by simp [hXbe] at hx, fun t _ ↦ ?_⟩
      simp only [hXbe, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      positivity
  obtain ⟨cs₀, h0_prop, h0_pw, h0_cov, h0_tail⟩ := hbranch false
  obtain ⟨cs₁, h1_prop, h1_pw, h1_cov, h1_tail⟩ := hbranch true
  refine ⟨cs₀ ++ cs₁, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc0 | hc1
    · obtain ⟨hbit, hne, hsub, hst, hdef⟩ := h0_prop c hc0
      exact ⟨hne, hsub.trans (Finset.filter_subset _ X),
        fun x hx ↦ hbit ▸ (Finset.mem_filter.mp (hsub hx)).2, hst, hdef⟩
    · obtain ⟨hbit, hne, hsub, hst, hdef⟩ := h1_prop c hc1
      exact ⟨hne, hsub.trans (Finset.filter_subset _ X),
        fun x hx ↦ hbit ▸ (Finset.mem_filter.mp (hsub hx)).2, hst, hdef⟩
  · rw [List.pairwise_append]
    refine ⟨h0_pw, h1_pw, fun c₀ hc₀ c₁ hc₁ ↦ ?_⟩
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    have hb0 := (Finset.mem_filter.mp ((h0_prop c₀ hc₀).2.2.1 hx₀)).2
    have hb1 := (Finset.mem_filter.mp ((h1_prop c₁ hc₁).2.2.1 hx₁)).2
    rw [hb0] at hb1
    exact Bool.noConfusion hb1
  · intro x hx
    cases hb : send x with
    | false =>
      obtain ⟨c, hc, hxc⟩ := h0_cov x (Finset.mem_filter.mpr ⟨hx, hb⟩)
      exact ⟨c, List.mem_append_left _ hc, hxc⟩
    | true =>
      obtain ⟨c, hc, hxc⟩ := h1_cov x (Finset.mem_filter.mpr ⟨hx, hb⟩)
      exact ⟨c, List.mem_append_right _ hc, hxc⟩
  · intro t ht
    set X₀ := X.filter fun x ↦ send x = false
    set X₁ := X.filter fun x ↦ send x = true
    have hsub : (X.filter fun x ↦ ∃ c ∈ cs₀ ++ cs₁, x ∈ c.subset ∧ 1 + t ≤ c.cost) ⊆
        (X₀.filter fun x ↦ ∃ c ∈ cs₀, x ∈ c.subset ∧ 1 + t ≤ c.cost) ∪
        (X₁.filter fun x ↦ ∃ c ∈ cs₁, x ∈ c.subset ∧ 1 + t ≤ c.cost) := by
      intro x hx
      obtain ⟨_, c, hc, hxc, hcost⟩ := Finset.mem_filter.mp hx
      rcases List.mem_append.mp hc with hc0 | hc1
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨(h0_prop c hc0).2.2.1 hxc, c, hc0, hxc, hcost⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨(h1_prop c hc1).2.2.1 hxc, c, hc1, hxc, hcost⟩)
    have hcard_le : ((X.filter fun x ↦ ∃ c ∈ cs₀ ++ cs₁, x ∈ c.subset ∧ 1 + t ≤ c.cost).card : ℝ) ≤
        ((X₀.filter fun x ↦ ∃ c ∈ cs₀, x ∈ c.subset ∧ 1 + t ≤ c.cost).card : ℝ) +
        ((X₁.filter fun x ↦ ∃ c ∈ cs₁, x ∈ c.subset ∧ 1 + t ≤ c.cost).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hpow : (2 : ℝ) ^ (-(1 + t)) * X.card + (2 : ℝ) ^ (-(1 + t)) * X.card =
        (2 : ℝ) ^ (-t) * X.card := by
      rw [← add_mul, neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]
      ring
    linarith [h0_tail t ht, h1_tail t ht, hpow]

end SplitStep

/-! ### Annotated subcube-like conversion tree (`alg:subcube`) -/

section Conversion

/-- Auxiliary annotated protocol tree carrying the per-step cost `h_k` on each incoming edge. -/
private inductive AnnotatedTree (n : ℕ) (S : Type*) where
  | leaf (X Y : Finset (BitString n)) (out : S)
  | alice (X Y : Finset (BitString n)) (children : List (ℝ × AnnotatedTree n S))
  | bob (X Y : Finset (BitString n)) (children : List (ℝ × AnnotatedTree n S))

namespace AnnotatedTree

variable {n : ℕ} {S : Type*}

private def rectX : AnnotatedTree n S → Finset (BitString n)
  | leaf X _ _ => X
  | alice X _ _ => X
  | bob X _ _ => X

private def rectY : AnnotatedTree n S → Finset (BitString n)
  | leaf _ Y _ => Y
  | alice _ Y _ => Y
  | bob _ Y _ => Y

private def toProtocolTree : AnnotatedTree n S → ProtocolTree n S
  | leaf X Y out => .leaf X Y out
  | alice X Y cs => .alice X Y (cs.map fun p ↦ p.2.toProtocolTree)
  | bob X Y cs => .bob X Y (cs.map fun p ↦ p.2.toProtocolTree)
termination_by T => sizeOf T
decreasing_by
  all_goals
    have h1 := List.sizeOf_lt_of_mem ‹_›
    cases p
    simp_all
    omega

private theorem rectX_toProtocolTree (T : AnnotatedTree n S) :
    T.toProtocolTree.rectX = T.rectX := by
  cases T <;> simp [toProtocolTree, rectX]

private theorem rectY_toProtocolTree (T : AnnotatedTree n S) :
    T.toProtocolTree.rectY = T.rectY := by
  cases T <;> simp [toProtocolTree, rectY]

/-- Step cost `h_{k+1}(x, y)` incurred at step `k` (0-indexed) along the execution path of `(x, y)`
(and `0` once a leaf has been reached). -/
private def stepCostAt : AnnotatedTree n S → ℕ → BitString n → BitString n → ℝ
  | leaf _ _ _, _, _, _ => 0
  | alice X Y cs, 0, x, y =>
      if x ∈ X ∧ y ∈ Y then
        match cs.find? fun p ↦ decide (x ∈ p.2.rectX) with
        | some p => p.1
        | none => 0
      else 0
  | alice X Y cs, k + 1, x, y =>
      if x ∈ X ∧ y ∈ Y then
        match cs.find? fun p ↦ decide (x ∈ p.2.rectX) with
        | some p => p.2.stepCostAt k x y
        | none => 0
      else 0
  | bob X Y cs, 0, x, y =>
      if x ∈ X ∧ y ∈ Y then
        match cs.find? fun p ↦ decide (y ∈ p.2.rectY) with
        | some p => p.1
        | none => 0
      else 0
  | bob X Y cs, k + 1, x, y =>
      if x ∈ X ∧ y ∈ Y then
        match cs.find? fun p ↦ decide (y ∈ p.2.rectY) with
        | some p => p.2.stepCostAt k x y
        | none => 0
      else 0

/-- Helper: in a pairwise-disjoint list of annotated children, `find?` returns the unique child
containing `a`. -/
private theorem find?_eq_some_of_pairwise {α : Type*} [DecidableEq α]
    {l : List (ℝ × AnnotatedTree n S)} (f : AnnotatedTree n S → Finset α)
    (hpw : l.Pairwise fun c₁ c₂ ↦ Disjoint (f c₁.2) (f c₂.2))
    {c : ℝ × AnnotatedTree n S} (hc : c ∈ l) {a : α} (ha : a ∈ f c.2) :
    l.find? (fun p ↦ decide (a ∈ f p.2)) = some c := by
  induction l with
  | nil => cases hc
  | cons hd tl ih =>
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hc with rfl | htl
    · simp [ha]
    · have hdisj := (List.pairwise_cons.mp hpw).1 c htl
      have hnot : a ∉ f hd.2 := Finset.disjoint_right.mp hdisj ha
      simp only [hnot, decide_false]
      exact ih (List.pairwise_cons.mp hpw).2 htl

/-- Invariant capturing all properties of Algorithm 2's tree (`alg:subcube`) on `(X, Y)` for a
binary protocol `p` of depth `d`: validity, totality, `γ`-subcube-likeness, exact simulation of
`p`, `fc:deficiency`, `claim:tail_bound`, and zero cost past depth `d`. -/
private def Good (γ : ℝ) :
    Protocol (BitString n) (BitString n) S → AnnotatedTree n S → Prop
  | .output z, T =>
      ∃ X Y, T = .leaf X Y z ∧ IsSubcubeLikeRect X Y (fixedCoords X) (fixedCoords Y) γ
  | .alice send p₀ p₁, T =>
      ∃ X Y cs, T = .alice X Y cs ∧
        IsSubcubeLikeRect X Y (fixedCoords X) (fixedCoords Y) γ ∧
        (∀ c ∈ cs, c.2.rectX ⊆ X ∧ c.2.rectY = Y ∧
          ((∀ x ∈ c.2.rectX, send x = false) ∧ Good γ p₀ c.2 ∨
           (∀ x ∈ c.2.rectX, send x = true) ∧ Good γ p₁ c.2) ∧
          rectDeficiency c.2.rectX (fixedCoords c.2.rectX) -
              rectDeficiency X (fixedCoords X) ≤
            -(1 - γ) * ((fixedCoords c.2.rectX).card - (fixedCoords X).card : ℝ) + c.1) ∧
        cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.2.rectX c₂.2.rectX) ∧
        (∀ x ∈ X, ∃ c ∈ cs, x ∈ c.2.rectX) ∧
        ∀ t : ℝ, 0 ≤ t →
          ((X.filter fun x ↦ ∃ c ∈ cs, x ∈ c.2.rectX ∧ 1 + t ≤ c.1).card : ℝ) ≤
            (2 : ℝ) ^ (-t) * X.card
  | .bob send p₀ p₁, T =>
      ∃ X Y cs, T = .bob X Y cs ∧
        IsSubcubeLikeRect X Y (fixedCoords X) (fixedCoords Y) γ ∧
        (∀ c ∈ cs, c.2.rectX = X ∧ c.2.rectY ⊆ Y ∧
          ((∀ y ∈ c.2.rectY, send y = false) ∧ Good γ p₀ c.2 ∨
           (∀ y ∈ c.2.rectY, send y = true) ∧ Good γ p₁ c.2) ∧
          rectDeficiency c.2.rectY (fixedCoords c.2.rectY) -
              rectDeficiency Y (fixedCoords Y) ≤
            -(1 - γ) * ((fixedCoords c.2.rectY).card - (fixedCoords Y).card : ℝ) + c.1) ∧
        cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.2.rectY c₂.2.rectY) ∧
        (∀ y ∈ Y, ∃ c ∈ cs, y ∈ c.2.rectY) ∧
        ∀ t : ℝ, 0 ≤ t →
          ((Y.filter fun y ↦ ∃ c ∈ cs, y ∈ c.2.rectY ∧ 1 + t ≤ c.1).card : ℝ) ≤
            (2 : ℝ) ^ (-t) * Y.card

/-- Algorithm 2 (`alg:subcube`): for every binary protocol `p` and every `γ`-subcube-like
rectangle `X × Y`, there exists an annotated subcube-like tree `T` with root rectangle `X × Y`
satisfying `Good γ p T`. -/
private theorem exists_good {γ : ℝ} (hγ0 : 0 < γ) :
    ∀ (p : Protocol (BitString n) (BitString n) S) (X Y : Finset (BitString n)),
      IsSubcubeLikeRect X Y (fixedCoords X) (fixedCoords Y) γ →
      ∃ T : AnnotatedTree n S, T.rectX = X ∧ T.rectY = Y ∧ Good γ p T := by
  classical
  intro p
  induction p with
  | output z =>
    intro X Y hrect
    exact ⟨.leaf X Y z, rfl, rfl, X, Y, rfl, hrect⟩
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro X Y hrect
    obtain ⟨hX, hY, _, hstructY⟩ := isSubcubeLikeRect_iff.mp hrect
    obtain ⟨cs, hcs_prop, hcs_pw, hcs_cov, hcs_tail⟩ := exists_drp_split_step hX hγ0 send
    -- Recursively build a child `AnnotatedTree` for each `SplitChild` in `cs`
    have hbuild : ∀ c ∈ cs,
        ∃ T : AnnotatedTree n S, T.rectX = c.subset ∧ T.rectY = Y ∧
          (if c.bit then Good γ p₁ T else Good γ p₀ T) := by
      intro c hc
      obtain ⟨_, _, _, ⟨hcne, hstX⟩, _⟩ := hcs_prop c hc
      have hsub_rect : IsSubcubeLikeRect c.subset Y (fixedCoords c.subset) (fixedCoords Y) γ :=
        isSubcubeLikeRect_iff.mpr ⟨hcne, hY, hstX, hstructY⟩
      cases c.bit with
      | false => exact ih₀ c.subset Y hsub_rect
      | true => exact ih₁ c.subset Y hsub_rect
    choose fT hfT using hbuild
    let cs' : List (ℝ × AnnotatedTree n S) :=
      cs.attach.map fun ⟨c, hc⟩ ↦ (c.cost, fT c hc)
    refine ⟨.alice X Y cs', rfl, rfl, X, Y, cs', rfl, hrect, ?_, ?_, ?_, ?_⟩
    · intro c' hc'
      obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨hXeq, hYeq, hgood⟩ := hfT c hc
      obtain ⟨_, hsub, hsend, _, hdef⟩ := hcs_prop c hc
      refine ⟨hXeq ▸ hsub, hYeq, ?_, hXeq ▸ hdef⟩
      cases hb : c.bit with
      | false =>
        rw [hb] at hsend hgood
        exact Or.inl ⟨hXeq ▸ hsend, hgood⟩
      | true =>
        rw [hb] at hsend hgood
        exact Or.inr ⟨hXeq ▸ hsend, hgood⟩
    · rw [List.pairwise_map]
      have hpw_att : cs.attach.Pairwise fun a b ↦ Disjoint a.1.subset b.1.subset := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simpa using (List.pairwise_iff_getElem.mp hcs_pw) i j (by simpa using hi)
          (by simpa using hj) hij
      refine hpw_att.imp fun {a b} hab ↦ ?_
      rw [(hfT a.1 a.2).1, (hfT b.1 b.2).1]
      exact hab
    · intro x hx
      obtain ⟨c, hc, hxc⟩ := hcs_cov x hx
      refine ⟨(c.cost, fT c hc), List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩, ?_⟩
      rwa [(hfT c hc).1]
    · intro t ht
      have hfeq : (X.filter fun x ↦ ∃ c' ∈ cs', x ∈ c'.2.rectX ∧ 1 + t ≤ c'.1) =
          (X.filter fun x ↦ ∃ c ∈ cs, x ∈ c.subset ∧ 1 + t ≤ c.cost) := by
        ext x
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro _
        constructor
        · rintro ⟨c', hc', hxc', hcost⟩
          obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hc'
          exact ⟨c, hc, (hfT c hc).1 ▸ hxc', hcost⟩
        · rintro ⟨c, hc, hxc, hcost⟩
          exact ⟨(c.cost, fT c hc), List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩,
            (hfT c hc).1.symm ▸ hxc, hcost⟩
      rw [hfeq]
      exact hcs_tail t ht
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro X Y hrect
    obtain ⟨hX, hY, hstructX, _⟩ := isSubcubeLikeRect_iff.mp hrect
    obtain ⟨cs, hcs_prop, hcs_pw, hcs_cov, hcs_tail⟩ := exists_drp_split_step hY hγ0 send
    have hbuild : ∀ c ∈ cs,
        ∃ T : AnnotatedTree n S, T.rectX = X ∧ T.rectY = c.subset ∧
          (if c.bit then Good γ p₁ T else Good γ p₀ T) := by
      intro c hc
      obtain ⟨_, _, _, ⟨hcne, hstY⟩, _⟩ := hcs_prop c hc
      have hsub_rect : IsSubcubeLikeRect X c.subset (fixedCoords X) (fixedCoords c.subset) γ :=
        isSubcubeLikeRect_iff.mpr ⟨hX, hcne, hstructX, hstY⟩
      cases c.bit with
      | false => exact ih₀ X c.subset hsub_rect
      | true => exact ih₁ X c.subset hsub_rect
    choose fT hfT using hbuild
    let cs' : List (ℝ × AnnotatedTree n S) :=
      cs.attach.map fun ⟨c, hc⟩ ↦ (c.cost, fT c hc)
    refine ⟨.bob X Y cs', rfl, rfl, X, Y, cs', rfl, hrect, ?_, ?_, ?_, ?_⟩
    · intro c' hc'
      obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨hXeq, hYeq, hgood⟩ := hfT c hc
      obtain ⟨_, hsub, hsend, _, hdef⟩ := hcs_prop c hc
      refine ⟨hXeq, hYeq ▸ hsub, ?_, hYeq ▸ hdef⟩
      cases hb : c.bit with
      | false =>
        rw [hb] at hsend hgood
        exact Or.inl ⟨hYeq ▸ hsend, hgood⟩
      | true =>
        rw [hb] at hsend hgood
        exact Or.inr ⟨hYeq ▸ hsend, hgood⟩
    · rw [List.pairwise_map]
      have hpw_att : cs.attach.Pairwise fun a b ↦ Disjoint a.1.subset b.1.subset := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simpa using (List.pairwise_iff_getElem.mp hcs_pw) i j (by simpa using hi)
          (by simpa using hj) hij
      refine hpw_att.imp fun {a b} hab ↦ ?_
      rw [(hfT a.1 a.2).2.1, (hfT b.1 b.2).2.1]
      exact hab
    · intro y hy
      obtain ⟨c, hc, hyc⟩ := hcs_cov y hy
      refine ⟨(c.cost, fT c hc), List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩, ?_⟩
      rwa [(hfT c hc).2.1]
    · intro t ht
      have hfeq : (Y.filter fun y ↦ ∃ c' ∈ cs', y ∈ c'.2.rectY ∧ 1 + t ≤ c'.1) =
          (Y.filter fun y ↦ ∃ c ∈ cs, y ∈ c.subset ∧ 1 + t ≤ c.cost) := by
        ext y
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro _
        constructor
        · rintro ⟨c', hc', hyc', hcost⟩
          obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hc'
          exact ⟨c, hc, (hfT c hc).2.1 ▸ hyc', hcost⟩
        · rintro ⟨c, hc, hyc, hcost⟩
          exact ⟨(c.cost, fT c hc), List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩,
            (hfT c hc).2.1.symm ▸ hyc, hcost⟩
      rw [hfeq]
      exact hcs_tail t ht

/-- `Good γ p T` implies validity, totality, `γ`-subcube-likeness, and exact simulation of `p` on
`T.rectX × T.rectY`. -/
private theorem Good.toProtocolTree_props {γ : ℝ} :
    ∀ {p : Protocol (BitString n) (BitString n) S} {T : AnnotatedTree n S},
      Good γ p T →
      T.toProtocolTree.Valid ∧ T.toProtocolTree.IsTotal ∧
        T.toProtocolTree.IsSubcubeLike γ ∧
        ∀ x ∈ T.rectX, ∀ y ∈ T.rectY, T.toProtocolTree.run x y = some (p.run x y) := by
  intro p
  induction p with
  | output z =>
    intro T hG
    obtain ⟨X, Y, rfl, hrect⟩ := hG
    obtain ⟨hX, hY, _, _⟩ := isSubcubeLikeRect_iff.mp hrect
    refine ⟨?_, ?_, ?_, fun x hx y hy ↦ ?_⟩
    · rw [toProtocolTree, ProtocolTree.valid_leaf_iff]; exact ⟨hX, hY⟩
    · rw [toProtocolTree]; exact ProtocolTree.isTotal_leaf X Y z
    · rw [toProtocolTree, ProtocolTree.isSubcubeLike_leaf_iff]; exact hrect
    · dsimp only [rectX, rectY] at hx hy
      rw [toProtocolTree, ProtocolTree.run_leaf]
      simp [hx, hy]
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro T hG
    obtain ⟨X, Y, cs, rfl, hrect, hcs, hpw, hcov, _⟩ := hG
    obtain ⟨hX, hY, _, _⟩ := isSubcubeLikeRect_iff.mp hrect
    have hchild : ∀ c ∈ cs, c.2.toProtocolTree.Valid ∧ c.2.toProtocolTree.IsTotal ∧
        c.2.toProtocolTree.IsSubcubeLike γ ∧
        ∀ x ∈ c.2.rectX, ∀ y ∈ c.2.rectY,
          c.2.toProtocolTree.run x y = some ((Protocol.alice send p₀ p₁).run x y) := by
      intro c hc
      obtain ⟨_, _, hbr, _⟩ := hcs c hc
      rcases hbr with ⟨hs, hg0⟩ | ⟨hs, hg1⟩
      · obtain ⟨hv, ht, hsc, hrun⟩ := ih₀ hg0
        refine ⟨hv, ht, hsc, fun x hx y hy ↦ ?_⟩
        rw [hrun x hx y hy, Protocol.run_alice, hs x hx]
        rfl
      · obtain ⟨hv, ht, hsc, hrun⟩ := ih₁ hg1
        refine ⟨hv, ht, hsc, fun x hx y hy ↦ ?_⟩
        rw [hrun x hx y hy, Protocol.run_alice, hs x hx]
        rfl
    have hpw_pt : (cs.map fun c ↦ c.2.toProtocolTree).Pairwise
        fun c₁ c₂ ↦ Disjoint c₁.rectX c₂.rectX := by
      rw [List.pairwise_map]
      exact hpw.imp fun h ↦ by simpa only [rectX_toProtocolTree] using h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [toProtocolTree, ProtocolTree.valid_alice_iff]
      refine ⟨hX, hY, ?_, hpw_pt⟩
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact ⟨(hchild c hc).1, by simpa only [rectX_toProtocolTree] using (hcs c hc).1,
        by simpa only [rectY_toProtocolTree] using (hcs c hc).2.1⟩
    · rw [toProtocolTree, ProtocolTree.isTotal_alice_iff]
      refine ⟨fun x hx ↦ ?_, fun c' hc' ↦ ?_⟩
      · obtain ⟨c, hc, hxc⟩ := hcov x hx
        exact ⟨c.2.toProtocolTree, List.mem_map.mpr ⟨c, hc, rfl⟩,
          by simpa only [rectX_toProtocolTree] using hxc⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        exact (hchild c hc).2.1
    · rw [toProtocolTree, ProtocolTree.isSubcubeLike_alice_iff]
      refine ⟨hrect, fun c' hc' ↦ ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact (hchild c hc).2.2.1
    · intro x hx y hy
      dsimp only [rectX, rectY] at hx hy
      obtain ⟨c, hc, hxc⟩ := hcov x hx
      have hfind : (cs.map fun p ↦ p.2.toProtocolTree).find? (fun t ↦ decide (x ∈ t.rectX)) =
          some c.2.toProtocolTree :=
        ProtocolTree.find?_eq_some_of_pairwise_disjoint ProtocolTree.rectX hpw_pt
          (List.mem_map.mpr ⟨c, hc, rfl⟩) (by simpa only [rectX_toProtocolTree] using hxc)
      rw [toProtocolTree, ProtocolTree.run_alice_of_find hx hy hfind]
      exact (hchild c hc).2.2.2 x hxc y ((hcs c hc).2.1.symm ▸ hy)
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro T hG
    obtain ⟨X, Y, cs, rfl, hrect, hcs, hpw, hcov, _⟩ := hG
    obtain ⟨hX, hY, _, _⟩ := isSubcubeLikeRect_iff.mp hrect
    have hchild : ∀ c ∈ cs, c.2.toProtocolTree.Valid ∧ c.2.toProtocolTree.IsTotal ∧
        c.2.toProtocolTree.IsSubcubeLike γ ∧
        ∀ x ∈ c.2.rectX, ∀ y ∈ c.2.rectY,
          c.2.toProtocolTree.run x y = some ((Protocol.bob send p₀ p₁).run x y) := by
      intro c hc
      obtain ⟨_, _, hbr, _⟩ := hcs c hc
      rcases hbr with ⟨hs, hg0⟩ | ⟨hs, hg1⟩
      · obtain ⟨hv, ht, hsc, hrun⟩ := ih₀ hg0
        refine ⟨hv, ht, hsc, fun x hx y hy ↦ ?_⟩
        rw [hrun x hx y hy, Protocol.run_bob, hs y hy]
        rfl
      · obtain ⟨hv, ht, hsc, hrun⟩ := ih₁ hg1
        refine ⟨hv, ht, hsc, fun x hx y hy ↦ ?_⟩
        rw [hrun x hx y hy, Protocol.run_bob, hs y hy]
        rfl
    have hpw_pt : (cs.map fun c ↦ c.2.toProtocolTree).Pairwise
        fun c₁ c₂ ↦ Disjoint c₁.rectY c₂.rectY := by
      rw [List.pairwise_map]
      exact hpw.imp fun h ↦ by simpa only [rectY_toProtocolTree] using h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [toProtocolTree, ProtocolTree.valid_bob_iff]
      refine ⟨hX, hY, ?_, hpw_pt⟩
      intro c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact ⟨(hchild c hc).1, by simpa only [rectX_toProtocolTree] using (hcs c hc).1,
        by simpa only [rectY_toProtocolTree] using (hcs c hc).2.1⟩
    · rw [toProtocolTree, ProtocolTree.isTotal_bob_iff]
      refine ⟨fun y hy ↦ ?_, fun c' hc' ↦ ?_⟩
      · obtain ⟨c, hc, hyc⟩ := hcov y hy
        exact ⟨c.2.toProtocolTree, List.mem_map.mpr ⟨c, hc, rfl⟩,
          by simpa only [rectY_toProtocolTree] using hyc⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        exact (hchild c hc).2.1
    · rw [toProtocolTree, ProtocolTree.isSubcubeLike_bob_iff]
      refine ⟨hrect, fun c' hc' ↦ ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact (hchild c hc).2.2.1
    · intro x hx y hy
      dsimp only [rectX, rectY] at hx hy
      obtain ⟨c, hc, hyc⟩ := hcov y hy
      have hfind : (cs.map fun p ↦ p.2.toProtocolTree).find? (fun t ↦ decide (y ∈ t.rectY)) =
          some c.2.toProtocolTree :=
        ProtocolTree.find?_eq_some_of_pairwise_disjoint ProtocolTree.rectY hpw_pt
          (List.mem_map.mpr ⟨c, hc, rfl⟩) (by simpa only [rectY_toProtocolTree] using hyc)
      rw [toProtocolTree, ProtocolTree.run_bob_of_find hx hy hfind]
      exact (hchild c hc).2.2.2 x ((hcs c hc).1.symm ▸ hx) y hyc

/-- **Path codimension bound (`claim:codim_bound`)**: along any execution path in `T` of depth at
most `d`, `(1 - γ) * (leafCodim - nodeCodim) ≤ D_∞(X) + D_∞(Y) + ∑_{k < d} stepCostAt T k x y`. -/
private theorem Good.codim_path_bound {γ : ℝ} :
    ∀ {p : Protocol (BitString n) (BitString n) S} {T : AnnotatedTree n S},
      Good γ p T → ∀ {d : ℕ}, p.depth ≤ d →
      ∀ x ∈ T.rectX, ∀ y ∈ T.rectY,
        (1 - γ) * ((T.toProtocolTree.leafCodim x y : ℝ) - T.toProtocolTree.nodeCodim) ≤
          rectDeficiency T.rectX (fixedCoords T.rectX) +
            rectDeficiency T.rectY (fixedCoords T.rectY) +
            ∑ k : Fin d, T.stepCostAt k.1 x y := by
  intro p
  induction p with
  | output z =>
    intro T hG d _ x hx y hy
    obtain ⟨X, Y, rfl, hrect⟩ := hG
    dsimp only [rectX, rectY] at hx hy ⊢
    obtain ⟨hX, hY, _, _⟩ := isSubcubeLikeRect_iff.mp hrect
    have hleaf : (leaf X Y z).toProtocolTree.leafCodim x y =
        (leaf X Y z).toProtocolTree.nodeCodim := by
      rw [toProtocolTree, ProtocolTree.leafCodim_leaf, ProtocolTree.nodeCodim_eq_add]
      simp [hx, hy]
    have hfixX : ∃ a : fixedCoords X → Bool, ∀ x' ∈ X, (fixedCoords X).restrict x' = a := by
      obtain ⟨x₀, hx₀⟩ := hX
      exact ⟨(fixedCoords X).restrict x₀, fun x' hx' ↦ funext fun ⟨j, hj⟩ ↦
        eq_of_mem_fixedCoords hj hx' hx₀⟩
    have hfixY : ∃ a : fixedCoords Y → Bool, ∀ y' ∈ Y, (fixedCoords Y).restrict y' = a := by
      obtain ⟨y₀, hy₀⟩ := hY
      exact ⟨(fixedCoords Y).restrict y₀, fun y' hy' ↦ funext fun ⟨j, hj⟩ ↦
        eq_of_mem_fixedCoords hj hy' hy₀⟩
    have hsum0 : (∑ k : Fin d, (leaf X Y z).stepCostAt k.1 x y) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [stepCostAt]
    rw [hleaf, sub_self, mul_zero, hsum0, add_zero]
    exact add_nonneg (rectDeficiency_nonneg hX hfixX) (rectDeficiency_nonneg hY hfixY)
  | alice send p₀ p₁ ih₀ ih₁ =>
    intro T hG d hd x hx y hy
    obtain ⟨X, Y, cs, rfl, hrect, hcs, hpw, hcov, _⟩ := hG
    dsimp only [rectX, rectY] at hx hy ⊢
    cases d with
    | zero => simp [Protocol.depth] at hd
    | succ d' =>
      have hd₀ : p₀.depth ≤ d' := by
        simp only [Protocol.depth_alice] at hd; omega
      have hd₁ : p₁.depth ≤ d' := by
        simp only [Protocol.depth_alice] at hd; omega
      obtain ⟨c, hc, hxc⟩ := hcov x hx
      obtain ⟨hsubX, heqY, hbr, hdef⟩ := hcs c hc
      have hfind : cs.find? (fun q ↦ decide (x ∈ q.2.rectX)) = some c :=
        find?_eq_some_of_pairwise rectX hpw hc hxc
      have hpw_pt : (cs.map fun q ↦ q.2.toProtocolTree).Pairwise
          fun c₁ c₂ ↦ Disjoint c₁.rectX c₂.rectX := by
        rw [List.pairwise_map]
        exact hpw.imp fun h ↦ by simpa only [rectX_toProtocolTree] using h
      have hfind_pt : (cs.map fun q ↦ q.2.toProtocolTree).find?
          (fun t ↦ decide (x ∈ t.rectX)) = some c.2.toProtocolTree :=
        ProtocolTree.find?_eq_some_of_pairwise_disjoint ProtocolTree.rectX hpw_pt
          (List.mem_map.mpr ⟨c, hc, rfl⟩) (by simpa only [rectX_toProtocolTree] using hxc)
      have hih : (1 - γ) * ((c.2.toProtocolTree.leafCodim x y : ℝ) -
            c.2.toProtocolTree.nodeCodim) ≤
          rectDeficiency c.2.rectX (fixedCoords c.2.rectX) +
            rectDeficiency c.2.rectY (fixedCoords c.2.rectY) +
            ∑ k : Fin d', c.2.stepCostAt k.1 x y := by
        rcases hbr with ⟨_, hg0⟩ | ⟨_, hg1⟩
        · exact ih₀ hg0 hd₀ x hxc y (heqY.symm ▸ hy)
        · exact ih₁ hg1 hd₁ x hxc y (heqY.symm ▸ hy)
      have hsum_split : (∑ k : Fin (d' + 1), (alice X Y cs).stepCostAt k.1 x y) =
          c.1 + ∑ k : Fin d', c.2.stepCostAt k.1 x y := by
        rw [Fin.sum_univ_succ]
        congr 1
        · simp [stepCostAt, hx, hy, hfind]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [stepCostAt, hx, hy, hfind]
      have hleaf_eq : (alice X Y cs).toProtocolTree.leafCodim x y =
          c.2.toProtocolTree.leafCodim x y := by
        rw [toProtocolTree, ProtocolTree.leafCodim_alice_of_find hx hy hfind_pt]
      have hnode_diff : (c.2.toProtocolTree.nodeCodim : ℝ) -
          (alice X Y cs).toProtocolTree.nodeCodim =
          (fixedCoords c.2.rectX).card - (fixedCoords X).card := by
        simp only [ProtocolTree.nodeCodim_eq_add, rectX_toProtocolTree, rectY_toProtocolTree,
          heqY, Nat.cast_add]
        dsimp only [rectX, rectY]
        ring
      rw [hleaf_eq, hsum_split]
      rw [heqY] at hih
      have hmul_diff : (1 - γ) * ((c.2.toProtocolTree.nodeCodim : ℝ) -
            (alice X Y cs).toProtocolTree.nodeCodim) =
          (1 - γ) * ((fixedCoords c.2.rectX).card - (fixedCoords X).card) := by rw [hnode_diff]
      linarith [hdef, hih, hmul_diff]
  | bob send p₀ p₁ ih₀ ih₁ =>
    intro T hG d hd x hx y hy
    obtain ⟨X, Y, cs, rfl, hrect, hcs, hpw, hcov, _⟩ := hG
    dsimp only [rectX, rectY] at hx hy ⊢
    cases d with
    | zero => simp [Protocol.depth] at hd
    | succ d' =>
      have hd₀ : p₀.depth ≤ d' := by
        simp only [Protocol.depth_bob] at hd; omega
      have hd₁ : p₁.depth ≤ d' := by
        simp only [Protocol.depth_bob] at hd; omega
      obtain ⟨c, hc, hyc⟩ := hcov y hy
      obtain ⟨heqX, hsubY, hbr, hdef⟩ := hcs c hc
      have hfind : cs.find? (fun q ↦ decide (y ∈ q.2.rectY)) = some c :=
        find?_eq_some_of_pairwise rectY hpw hc hyc
      have hpw_pt : (cs.map fun q ↦ q.2.toProtocolTree).Pairwise
          fun c₁ c₂ ↦ Disjoint c₁.rectY c₂.rectY := by
        rw [List.pairwise_map]
        exact hpw.imp fun h ↦ by simpa only [rectY_toProtocolTree] using h
      have hfind_pt : (cs.map fun q ↦ q.2.toProtocolTree).find?
          (fun t ↦ decide (y ∈ t.rectY)) = some c.2.toProtocolTree :=
        ProtocolTree.find?_eq_some_of_pairwise_disjoint ProtocolTree.rectY hpw_pt
          (List.mem_map.mpr ⟨c, hc, rfl⟩) (by simpa only [rectY_toProtocolTree] using hyc)
      have hih : (1 - γ) * ((c.2.toProtocolTree.leafCodim x y : ℝ) -
            c.2.toProtocolTree.nodeCodim) ≤
          rectDeficiency c.2.rectX (fixedCoords c.2.rectX) +
            rectDeficiency c.2.rectY (fixedCoords c.2.rectY) +
            ∑ k : Fin d', c.2.stepCostAt k.1 x y := by
        rcases hbr with ⟨_, hg0⟩ | ⟨_, hg1⟩
        · exact ih₀ hg0 hd₀ x (heqX.symm ▸ hx) y hyc
        · exact ih₁ hg1 hd₁ x (heqX.symm ▸ hx) y hyc
      have hsum_split : (∑ k : Fin (d' + 1), (bob X Y cs).stepCostAt k.1 x y) =
          c.1 + ∑ k : Fin d', c.2.stepCostAt k.1 x y := by
        rw [Fin.sum_univ_succ]
        congr 1
        · simp [stepCostAt, hx, hy, hfind]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [stepCostAt, hx, hy, hfind]
      have hleaf_eq : (bob X Y cs).toProtocolTree.leafCodim x y =
          c.2.toProtocolTree.leafCodim x y := by
        rw [toProtocolTree, ProtocolTree.leafCodim_bob_of_find hx hy hfind_pt]
      have hnode_diff : (c.2.toProtocolTree.nodeCodim : ℝ) -
          (bob X Y cs).toProtocolTree.nodeCodim =
          (fixedCoords c.2.rectY).card - (fixedCoords Y).card := by
        simp only [ProtocolTree.nodeCodim_eq_add, rectX_toProtocolTree, rectY_toProtocolTree,
          heqX, Nat.cast_add]
        dsimp only [rectX, rectY]
        ring
      rw [hleaf_eq, hsum_split]
      rw [heqX] at hih
      have hmul_diff : (1 - γ) * ((c.2.toProtocolTree.nodeCodim : ℝ) -
            (bob X Y cs).toProtocolTree.nodeCodim) =
          (1 - γ) * ((fixedCoords c.2.rectY).card - (fixedCoords Y).card) := by rw [hnode_diff]
      linarith [hdef, hih, hmul_diff]

private theorem list_mul_sum {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    c * (l.map f).sum = (l.map fun a ↦ c * f a).sum := by
  induction l with | nil => simp | cons a t ih => simp [mul_add, ih]

private theorem list_map_sum_le {α : Type*} {l : List α} {f g : α → ℝ}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

/-- **Conditional exponential tail bound (`claim:tail_bound`)**: for every step `k`, every prefix
predicate `P : (Fin k → ℝ) → Prop`, and every `t ≥ 0`, at most a `2 ^ (-t)` fraction of inputs
`(x, y) ∈ T.rectX × T.rectY` satisfying `P` on the first `k` shifted costs also have
`1 + t ≤ T.stepCostAt k x y`. -/
private theorem Good.tail_card_bound {γ : ℝ} [DecidableRel (α := ℝ) (· ≤ ·)] :
    ∀ (k : ℕ) {p : Protocol (BitString n) (BitString n) S} {T : AnnotatedTree n S},
      Good γ p T →
      ∀ (P : (Fin k → ℝ) → Prop) [DecidablePred P] {t : ℝ}, 0 ≤ t →
        (((T.rectX ×ˢ T.rectY).filter fun (xy : BitString n × BitString n) ↦
            P (fun j : Fin k ↦ T.stepCostAt j.1 xy.1 xy.2 - 1) ∧
              1 + t ≤ T.stepCostAt k xy.1 xy.2).card : ℝ) ≤
          (2 : ℝ) ^ (-t) *
            (((T.rectX ×ˢ T.rectY).filter fun (xy : BitString n × BitString n) ↦
              P (fun j : Fin k ↦ T.stepCostAt j.1 xy.1 xy.2 - 1)).card : ℝ) := by
  classical
  intro k
  induction k with
  | zero =>
    intro p T hG P _ t ht
    by_cases hP : P Fin.elim0
    · have hPe : ∀ f : Fin 0 → ℝ, P f := fun f ↦ by
        rwa [Subsingleton.elim f Fin.elim0]
      have hrhs_eq : ((T.rectX ×ˢ T.rectY).filter fun xy ↦
          P (fun j : Fin 0 ↦ T.stepCostAt j.1 xy.1 xy.2 - 1)) = T.rectX ×ˢ T.rectY := by
        ext xy; simp [hPe]
      rw [hrhs_eq, Finset.card_product, Nat.cast_mul]
      cases p with
      | output z =>
        obtain ⟨X, Y, rfl, _⟩ := hG
        dsimp only [rectX, rectY]
        have hemp : ((X ×ˢ Y).filter fun xy ↦
            P (fun j : Fin 0 ↦ (leaf X Y z).stepCostAt j.1 xy.1 xy.2 - 1) ∧
              1 + t ≤ (leaf X Y z).stepCostAt 0 xy.1 xy.2) = ∅ := by
          ext xy
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, stepCostAt]
          intro _ _ hle; linarith
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
      | alice send p₀ p₁ =>
        obtain ⟨X, Y, cs, rfl, _, _, hpw, hcov, htail⟩ := hG
        have hprod : ((X ×ˢ Y).filter fun xy ↦
            P (fun j : Fin 0 ↦ (alice X Y cs).stepCostAt j.1 xy.1 xy.2 - 1) ∧
              1 + t ≤ (alice X Y cs).stepCostAt 0 xy.1 xy.2) =
            (X.filter fun x ↦ ∃ c ∈ cs, x ∈ c.2.rectX ∧ 1 + t ≤ c.1) ×ˢ Y := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, hPe, true_and]
          constructor
          · rintro ⟨⟨hx, hy⟩, hle⟩
            obtain ⟨c, hc, hxc⟩ := hcov x hx
            have hfind := find?_eq_some_of_pairwise rectX hpw hc hxc
            simp only [stepCostAt, hx, hy, and_self, ↓reduceIte, hfind] at hle
            exact ⟨⟨hx, c, hc, hxc, hle⟩, hy⟩
          · rintro ⟨⟨hx, c, hc, hxc, hle⟩, hy⟩
            have hfind := find?_eq_some_of_pairwise rectX hpw hc hxc
            refine ⟨⟨hx, hy⟩, ?_⟩
            simpa only [stepCostAt, hx, hy, and_self, ↓reduceIte, hfind] using hle
        dsimp only [rectX, rectY]
        rw [hprod, Finset.card_product, Nat.cast_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by convert htail t ht) (Nat.cast_nonneg _)
      | bob send p₀ p₁ =>
        obtain ⟨X, Y, cs, rfl, _, _, hpw, hcov, htail⟩ := hG
        have hprod : ((X ×ˢ Y).filter fun xy ↦
            P (fun j : Fin 0 ↦ (bob X Y cs).stepCostAt j.1 xy.1 xy.2 - 1) ∧
              1 + t ≤ (bob X Y cs).stepCostAt 0 xy.1 xy.2) =
            X ×ˢ (Y.filter fun y ↦ ∃ c ∈ cs, y ∈ c.2.rectY ∧ 1 + t ≤ c.1) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_product, hPe, true_and]
          constructor
          · rintro ⟨⟨hx, hy⟩, hle⟩
            obtain ⟨c, hc, hyc⟩ := hcov y hy
            have hfind := find?_eq_some_of_pairwise rectY hpw hc hyc
            simp only [stepCostAt, hx, hy, and_self, ↓reduceIte, hfind] at hle
            exact ⟨hx, ⟨hy, c, hc, hyc, hle⟩⟩
          · rintro ⟨hx, ⟨hy, c, hc, hyc, hle⟩⟩
            have hfind := find?_eq_some_of_pairwise rectY hpw hc hyc
            refine ⟨⟨hx, hy⟩, ?_⟩
            simpa only [stepCostAt, hx, hy, and_self, ↓reduceIte, hfind] using hle
        dsimp only [rectX, rectY]
        rw [hprod, Finset.card_product, Nat.cast_mul]
        calc (X.card : ℝ) * ((Y.filter fun y ↦ ∃ c ∈ cs, y ∈ c.2.rectY ∧ 1 + t ≤ c.1).card : ℝ)
            ≤ (X.card : ℝ) * ((2 : ℝ) ^ (-t) * Y.card) :=
              mul_le_mul_of_nonneg_left (by convert htail t ht) (Nat.cast_nonneg _)
          _ = (2 : ℝ) ^ (-t) * ((X.card : ℝ) * Y.card) := by ring
    · have hemp : ((T.rectX ×ˢ T.rectY).filter fun xy ↦
          P (fun j : Fin 0 ↦ T.stepCostAt j.1 xy.1 xy.2 - 1) ∧
            1 + t ≤ T.stepCostAt 0 xy.1 xy.2) = ∅ := by
        ext xy
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ h1 _
        exact hP (Subsingleton.elim (fun j : Fin 0 ↦ T.stepCostAt j.1 xy.1 xy.2 - 1) Fin.elim0 ▸ h1)
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  | succ k ih =>
    intro p T hG P hdecP t ht
    -- Helper: cardinality of a filtered product splits across a pairwise-disjoint child cover
    have hsum_part : ∀ (U : Finset (BitString n × BitString n)) (cs : List (ℝ × AnnotatedTree n S))
        (R : BitString n × BitString n → Prop) [DecidablePred R],
        (∀ c ∈ cs, c.2.rectX ×ˢ c.2.rectY ⊆ U) →
        cs.Pairwise (fun c₁ c₂ ↦ Disjoint (c₁.2.rectX ×ˢ c₁.2.rectY) (c₂.2.rectX ×ˢ c₂.2.rectY)) →
        (∀ xy ∈ U, ∃ c ∈ cs, xy ∈ c.2.rectX ×ˢ c.2.rectY) →
        ((U.filter R).card : ℝ) =
          (cs.map fun c ↦ (((c.2.rectX ×ˢ c.2.rectY).filter R).card : ℝ)).sum := by
      intro U cs R _ hsub hpw hcov
      induction cs generalizing U with
      | nil =>
        have hUe : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun xy hxy ↦ by
          obtain ⟨c, hc, _⟩ := hcov xy hxy; cases hc
        simp [hUe]
      | cons hd tl ihL =>
        have hhd_sub : hd.2.rectX ×ˢ hd.2.rectY ⊆ U := hsub hd List.mem_cons_self
        have hpw_cons := List.pairwise_cons.mp hpw
        have htl_sub : ∀ c ∈ tl, c.2.rectX ×ˢ c.2.rectY ⊆ U \ (hd.2.rectX ×ˢ hd.2.rectY) :=
          fun c hc ↦ Finset.subset_sdiff.mpr
            ⟨hsub c (List.mem_cons_of_mem _ hc), (hpw_cons.1 c hc).symm⟩
        have htl_cov : ∀ xy ∈ U \ (hd.2.rectX ×ˢ hd.2.rectY),
            ∃ c ∈ tl, xy ∈ c.2.rectX ×ˢ c.2.rectY := by
          intro xy hxy
          obtain ⟨hUxy, hnot⟩ := Finset.mem_sdiff.mp hxy
          obtain ⟨c, hc, hxyc⟩ := hcov xy hUxy
          rcases List.mem_cons.mp hc with rfl | hctl
          · exact (hnot hxyc).elim
          · exact ⟨c, hctl, hxyc⟩
        have hihL := ihL (U \ (hd.2.rectX ×ˢ hd.2.rectY)) htl_sub hpw_cons.2 htl_cov
        have hunion : U.filter R =
            (hd.2.rectX ×ˢ hd.2.rectY).filter R ∪ (U \ (hd.2.rectX ×ˢ hd.2.rectY)).filter R := by
          ext xy
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨hUxy, hR⟩
            by_cases hhd : xy ∈ hd.2.rectX ×ˢ hd.2.rectY
            · exact Or.inl ⟨hhd, hR⟩
            · exact Or.inr ⟨⟨hUxy, hhd⟩, hR⟩
          · rintro (⟨hhd, hR⟩ | ⟨⟨hUxy, _⟩, hR⟩)
            · exact ⟨hhd_sub hhd, hR⟩
            · exact ⟨hUxy, hR⟩
        have hdisj : Disjoint ((hd.2.rectX ×ˢ hd.2.rectY).filter R)
            ((U \ (hd.2.rectX ×ˢ hd.2.rectY)).filter R) :=
          Finset.disjoint_filter_filter Finset.disjoint_sdiff
        rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add, hihL,
          List.map_cons, List.sum_cons]
    cases p with
    | output z =>
      obtain ⟨X, Y, rfl, _⟩ := hG
      dsimp only [rectX, rectY]
      have hemp : ((X ×ˢ Y).filter fun xy ↦
          P (fun j : Fin (k + 1) ↦ (leaf X Y z).stepCostAt j.1 xy.1 xy.2 - 1) ∧
            1 + t ≤ (leaf X Y z).stepCostAt (k + 1) xy.1 xy.2) = ∅ := by
        ext xy
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, stepCostAt]
        intro _ _ hle; linarith
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
    | alice send p₀ p₁ =>
      obtain ⟨X, Y, cs, rfl, _, hcs, hpw, hcov, _⟩ := hG
      have hsub_prod : ∀ c ∈ cs, c.2.rectX ×ˢ c.2.rectY ⊆ X ×ˢ Y := fun c hc ↦
        Finset.product_subset_product (hcs c hc).1 (hcs c hc).2.1.subset
      have hpw_prod : cs.Pairwise fun c₁ c₂ ↦
          Disjoint (c₁.2.rectX ×ˢ c₁.2.rectY) (c₂.2.rectX ×ˢ c₂.2.rectY) :=
        hpw.imp fun h ↦ Finset.disjoint_left.mpr fun xy h1 h2 ↦
          Finset.disjoint_left.mp h (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
      have hcov_prod : ∀ xy ∈ X ×ˢ Y, ∃ c ∈ cs, xy ∈ c.2.rectX ×ˢ c.2.rectY := by
        intro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        obtain ⟨c, hc, hxc⟩ := hcov x hx
        exact ⟨c, hc, Finset.mem_product.mpr ⟨hxc, (hcs c hc).2.1.symm ▸ hy⟩⟩
      dsimp only [rectX, rectY]
      rw [hsum_part (X ×ˢ Y) cs _ hsub_prod hpw_prod hcov_prod,
        hsum_part (X ×ˢ Y) cs _ hsub_prod hpw_prod hcov_prod, list_mul_sum]
      refine list_map_sum_le fun c hc ↦ ?_
      let Pc : (Fin k → ℝ) → Prop := fun f ↦ P (Fin.cons (c.1 - 1) f)
      let _ : DecidablePred Pc := fun f ↦ hdecP (Fin.cons (c.1 - 1) f)
      have hagree : ∀ (x y : BitString n), x ∈ c.2.rectX → y ∈ c.2.rectY →
          (fun j : Fin (k + 1) ↦ (alice X Y cs).stepCostAt j.1 x y - 1) =
            Fin.cons (c.1 - 1) (fun j : Fin k ↦ c.2.stepCostAt j.1 x y - 1) ∧
          (alice X Y cs).stepCostAt (k + 1) x y = c.2.stepCostAt k x y := by
        intro x y hxc hyc
        have hx : x ∈ X := (hcs c hc).1 hxc
        have hy : y ∈ Y := (hcs c hc).2.1 ▸ hyc
        have hfind := find?_eq_some_of_pairwise rectX hpw hc hxc
        refine ⟨funext fun j ↦ Fin.cases (by simp [stepCostAt, hx, hy, hfind])
          (fun _ ↦ by simp [stepCostAt, hx, hy, hfind]) j, by simp [stepCostAt, hx, hy, hfind]⟩
      have hagree_lhs : ((c.2.rectX ×ˢ c.2.rectY).filter fun xy ↦
          P (fun j : Fin (k + 1) ↦ (alice X Y cs).stepCostAt j.1 xy.1 xy.2 - 1) ∧
            1 + t ≤ (alice X Y cs).stepCostAt (k + 1) xy.1 xy.2) =
          ((c.2.rectX ×ˢ c.2.rectY).filter fun xy ↦
            Pc (fun j : Fin k ↦ c.2.stepCostAt j.1 xy.1 xy.2 - 1) ∧
              1 + t ≤ c.2.stepCostAt k xy.1 xy.2) := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, and_congr_right_iff]
        intro hxy; obtain ⟨hxc, hyc⟩ := Finset.mem_product.mp hxy
        rw [(hagree x y hxc hyc).1, (hagree x y hxc hyc).2]
      have hagree_rhs : ((c.2.rectX ×ˢ c.2.rectY).filter fun xy ↦
          P (fun j : Fin (k + 1) ↦ (alice X Y cs).stepCostAt j.1 xy.1 xy.2 - 1)) =
          ((c.2.rectX ×ˢ c.2.rectY).filter fun xy ↦
            Pc (fun j : Fin k ↦ c.2.stepCostAt j.1 xy.1 xy.2 - 1)) := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, and_congr_right_iff]
        intro hxy; obtain ⟨hxc, hyc⟩ := Finset.mem_product.mp hxy
        rw [(hagree x y hxc hyc).1]
      rw [hagree_lhs, hagree_rhs]
      rcases (hcs c hc).2.2.1 with ⟨_, hg0⟩ | ⟨_, hg1⟩
      · exact ih hg0 Pc ht
      · exact ih hg1 Pc ht
    | bob send p₀ p₁ =>
      obtain ⟨X, Y, cs, rfl, _, hcs, hpw, hcov, _⟩ := hG
      have hsub_prod : ∀ c ∈ cs, c.2.rectX ×ˢ c.2.rectY ⊆ X ×ˢ Y := fun c hc ↦
        Finset.product_subset_product (hcs c hc).1.subset (hcs c hc).2.1
      have hpw_prod : cs.Pairwise fun c₁ c₂ ↦
          Disjoint (c₁.2.rectX ×ˢ c₁.2.rectY) (c₂.2.rectX ×ˢ c₂.2.rectY) :=
        hpw.imp fun h ↦ Finset.disjoint_left.mpr fun xy h1 h2 ↦
          Finset.disjoint_left.mp h (Finset.mem_product.mp h1).2 (Finset.mem_product.mp h2).2
      have hcov_prod : ∀ xy ∈ X ×ˢ Y, ∃ c ∈ cs, xy ∈ c.2.rectX ×ˢ c.2.rectY := by
        intro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
        obtain ⟨c, hc, hyc⟩ := hcov y hy
        exact ⟨c, hc, Finset.mem_product.mpr ⟨(hcs c hc).1.symm ▸ hx, hyc⟩⟩
      dsimp only [rectX, rectY]
      rw [hsum_part (X ×ˢ Y) cs _ hsub_prod hpw_prod hcov_prod,
        hsum_part (X ×ˢ Y) cs _ hsub_prod hpw_prod hcov_prod, list_mul_sum]
      refine list_map_sum_le fun c hc ↦ ?_
      let Pc : (Fin k → ℝ) → Prop := fun f ↦ P (Fin.cons (c.1 - 1) f)
      let _ : DecidablePred Pc := fun f ↦ hdecP (Fin.cons (c.1 - 1) f)
      have hagree : ∀ (x y : BitString n), x ∈ c.2.rectX → y ∈ c.2.rectY →
          (fun j : Fin (k + 1) ↦ (bob X Y cs).stepCostAt j.1 x y - 1) =
            Fin.cons (c.1 - 1) (fun j : Fin k ↦ c.2.stepCostAt j.1 x y - 1) ∧
          (bob X Y cs).stepCostAt (k + 1) x y = c.2.stepCostAt k x y := by
        intro x y hxc hyc
        have hx : x ∈ X := (hcs c hc).1 ▸ hxc
        have hy : y ∈ Y := (hcs c hc).2.1 hyc
        have hfind := find?_eq_some_of_pairwise rectY hpw hc hyc
        refine ⟨funext fun j ↦ Fin.cases (by simp [stepCostAt, hx, hy, hfind])
          (fun _ ↦ by simp [stepCostAt, hx, hy, hfind]) j, by simp [stepCostAt, hx, hy, hfind]⟩
      have hagree_lhs : ((c.2.rectX ×ˢ c.2.rectY).filter fun xy ↦
          P (fun j : Fin (k + 1) ↦ (bob X Y cs).stepCostAt j.1 xy.1 xy.2 - 1) ∧
            1 + t ≤ (bob X Y cs).stepCostAt (k + 1) xy.1 xy.2) =
          ((c.2.rectX ×ˢ c.2.rectY).filter fun xy ↦
            Pc (fun j : Fin k ↦ c.2.stepCostAt j.1 xy.1 xy.2 - 1) ∧
              1 + t ≤ c.2.stepCostAt k xy.1 xy.2) := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, and_congr_right_iff]
        intro hxy; obtain ⟨hxc, hyc⟩ := Finset.mem_product.mp hxy
        rw [(hagree x y hxc hyc).1, (hagree x y hxc hyc).2]
      have hagree_rhs : ((c.2.rectX ×ˢ c.2.rectY).filter fun xy ↦
          P (fun j : Fin (k + 1) ↦ (bob X Y cs).stepCostAt j.1 xy.1 xy.2 - 1)) =
          ((c.2.rectX ×ˢ c.2.rectY).filter fun xy ↦
            Pc (fun j : Fin k ↦ c.2.stepCostAt j.1 xy.1 xy.2 - 1)) := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, and_congr_right_iff]
        intro hxy; obtain ⟨hxc, hyc⟩ := Finset.mem_product.mp hxy
        rw [(hagree x y hxc hyc).1]
      rw [hagree_lhs, hagree_rhs]
      rcases (hcs c hc).2.2.1 with ⟨_, hg0⟩ | ⟨_, hg1⟩
      · exact ih hg0 Pc ht
      · exact ih hg1 Pc ht

end AnnotatedTree

/-- **Total subcube-like conversion (Algorithm 2, `alg:subcube`, `fc:deficiency`,
`claim:codim_bound`, `claim:tail_bound`)**: every binary deterministic protocol `Π` of depth `d`
converts to a valid, total, `γ`-subcube-like protocol tree `Π'` computing `Π` identically on
`{0, 1}^n × {0, 1}^n`, together with per-step cost functions
`h : Fin d → BitString n × BitString n → ℝ` satisfying
`codim(R(x, y)) ≤ (1 / (1 - γ)) * ∑ h_k(x, y)` and the conditional exponential tail bound
`Pr[h_{k+1} ≥ 1 + t | prefix] ≤ 2 ^ (-t)`. -/
theorem general_to_subcube_total {n : ℕ} {S : Type*}
    (p : Protocol (BitString n) (BitString n) S) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ (t : ProtocolTree n S) (h : Fin p.depth → BitString n × BitString n → ℝ),
      t.rectX = Finset.univ ∧ t.rectY = Finset.univ ∧
      t.Valid ∧ t.IsTotal ∧ t.IsSubcubeLike γ ∧
      (∀ x y, t.run x y = some (p.run x y)) ∧
      (∀ x y, (t.leafCodim x y : ℝ) ≤ (1 / (1 - γ)) * ∑ k : Fin p.depth, h k (x, y)) ∧
      ∀ (k : Fin p.depth) (vals : Fin k.1 → ℝ)
        (hE : ∃ xy ∈ { xy : BitString n × BitString n |
            ∀ j : Fin k.1, h ⟨j.1, j.2.trans k.2⟩ xy - 1 = vals j },
          xy ∈ (PMF.uniformOfFintype (BitString n × BitString n)).support),
        ∀ r : ℝ, 0 ≤ r →
          (((PMF.uniformOfFintype (BitString n × BitString n)).filter
            { xy | ∀ j : Fin k.1, h ⟨j.1, j.2.trans k.2⟩ xy - 1 = vals j } hE).toOuterMeasure
            { xy | 1 + r ≤ h k xy }).toReal ≤ (2 : ℝ) ^ (-r) := by
  classical
  have hroot : IsSubcubeLikeRect (Finset.univ : Finset (BitString n)) Finset.univ
      (fixedCoords (Finset.univ : Finset (BitString n)))
      (fixedCoords (Finset.univ : Finset (BitString n))) γ := by
    rw [fixedCoords_univ]
    exact isSubcubeLikeRect_iff.mpr ⟨Finset.univ_nonempty, Finset.univ_nonempty,
      isStructured_univ hγ1.le, isStructured_univ hγ1.le⟩
  obtain ⟨T, hTX, hTY, hG⟩ := AnnotatedTree.exists_good hγ0 p Finset.univ Finset.univ hroot
  obtain ⟨hv, htot, hsc, hrun⟩ := hG.toProtocolTree_props
  refine ⟨T.toProtocolTree, fun k xy ↦ T.stepCostAt k.1 xy.1 xy.2,
    by rw [AnnotatedTree.rectX_toProtocolTree, hTX],
    by rw [AnnotatedTree.rectY_toProtocolTree, hTY],
    hv, htot, hsc, fun x y ↦ hrun x (hTX ▸ Finset.mem_univ x) y (hTY ▸ Finset.mem_univ y),
    ?_, ?_⟩
  · intro x y
    have hbd := hG.codim_path_bound le_rfl x (hTX ▸ Finset.mem_univ x) y (hTY ▸ Finset.mem_univ y)
    rw [hTX, hTY, fixedCoords_univ, rectDeficiency_univ, zero_add, zero_add] at hbd
    have hnode0 : T.toProtocolTree.nodeCodim = 0 := by
      simp [ProtocolTree.nodeCodim_eq_add, AnnotatedTree.rectX_toProtocolTree,
        AnnotatedTree.rectY_toProtocolTree, hTX, hTY]
    rw [hnode0, Nat.cast_zero, sub_zero] at hbd
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    rw [one_div_mul_eq_div, le_div_iff₀ h1γ, mul_comm]
    exact hbd
  · intro k vals hE r hr
    let μ := PMF.uniformOfFintype (BitString n × BitString n)
    set E : Set (BitString n × BitString n) :=
      { xy | ∀ j : Fin k.1, T.stepCostAt j.1 xy.1 xy.2 - 1 = vals j }
    have hEpos : 0 < (μ.toOuterMeasure E).toReal := (PMF.toOuterMeasure_toReal_pos_iff μ E).mpr hE
    have hcond_eq :
        ((μ.filter E hE).toOuterMeasure { xy | 1 + r ≤ T.stepCostAt k.1 xy.1 xy.2 }).toReal =
        (μ.toOuterMeasure { xy | xy ∈ E ∧ 1 + r ≤ T.stepCostAt k.1 xy.1 xy.2 }).toReal /
          (μ.toOuterMeasure E).toReal := by
      rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
      refine Finset.sum_congr rfl fun xy _ ↦ ?_
      rw [PMF.filter_apply_toReal]
      by_cases h1 : xy ∈ E <;> by_cases h2 : 1 + r ≤ T.stepCostAt k.1 xy.1 xy.2 <;>
        simp [h1, h2]
    rw [hcond_eq, div_le_iff₀ hEpos]
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal, PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcard_pos : (0 : ℝ) < Fintype.card (BitString n × BitString n) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hcard_pos]
    have htail := hG.tail_card_bound k.1 (fun f ↦ f = vals) hr
    rw [hTX, hTY] at htail
    have hprod_univ : (Finset.univ : Finset (BitString n)) ×ˢ
        (Finset.univ : Finset (BitString n)) = Finset.univ := Finset.univ_product_univ
    rw [hprod_univ] at htail
    have hlhs_eq : (Finset.univ.filter fun xy : BitString n × BitString n ↦
          xy ∈ { xy | xy ∈ E ∧ 1 + r ≤ T.stepCostAt k.1 xy.1 xy.2 }) =
        (Finset.univ.filter fun xy : BitString n × BitString n ↦
          (fun j : Fin k.1 ↦ T.stepCostAt j.1 xy.1 xy.2 - 1) = vals ∧
            1 + r ≤ T.stepCostAt k.1 xy.1 xy.2) := by
      ext xy; simp [E, funext_iff]
    have hrhs_eq : (Finset.univ.filter fun xy : BitString n × BitString n ↦ xy ∈ E) =
        (Finset.univ.filter fun xy : BitString n × BitString n ↦
          (fun j : Fin k.1 ↦ T.stepCostAt j.1 xy.1 xy.2 - 1) = vals) := by
      ext xy; simp [E, funext_iff]
    rw [hlhs_eq, hrhs_eq]
    convert htail

/-- **Refined general-to-subcube conversion (`lemma:general_to_subcube`, Section 3.3)**:
For any binary communication protocol `Π` of depth `d` and any `0 < γ < 1`, there exists a
valid `γ`-subcube-like protocol tree `Π̃` of codimension at most `7 / (1 - γ) * d` such that
`Pr_{(x, y)}[Π̃(x, y) ≠ some (Π(x, y))] ≤ exp (-d)`. -/
theorem exists_subcube_protocol_exp_error {n : ℕ} {S : Type*}
    (p : Protocol (BitString n) (BitString n) S) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ t : ProtocolTree n S,
      t.rectX = Finset.univ ∧ t.rectY = Finset.univ ∧
      t.Valid ∧ t.IsSubcubeLike γ ∧
      (t.codim : ℝ) ≤ (7 / (1 - γ)) * p.depth ∧
      ((PMF.uniformOfFintype (BitString n × BitString n)).toOuterMeasure
        { xy | t.run xy.1 xy.2 ≠ some (p.run xy.1 xy.2) }).toReal ≤
        Real.exp (-(p.depth : ℝ)) := by
  classical
  obtain ⟨t₀, h, hX, hY, hv, htot, hsc, hrun, hcodim, htail⟩ :=
    general_to_subcube_total p hγ0 hγ1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let B : ℕ := Nat.floor ((7 / (1 - γ)) * p.depth)
  let t : ProtocolTree n S := t₀.shave B
  have hB_le : (B : ℝ) ≤ (7 / (1 - γ)) * p.depth := Nat.floor_le (by positivity)
  have hroot0 : t₀.nodeCodim = 0 := by
    simp [ProtocolTree.nodeCodim_eq_add, hX, hY]
  refine ⟨t, by simp [t, hX], by simp [t, hY], hv.shave, hsc.shave,
    (Nat.cast_le.mpr (ProtocolTree.codim_shave_le (hroot0 ▸ Nat.zero_le B))).trans hB_le, ?_⟩
  let μ := PMF.uniformOfFintype (BitString n × BitString n)
  let a : Fin p.depth → BitString n × BitString n → ℝ := fun k xy ↦ h k xy - 1
  have hconc := adaptive_exp_tail_concentration μ a (Real.log_pos one_lt_two)
    (fun k vals hE r hr ↦ by
      have h1 := htail k vals hE r hr
      have hpow : (2 : ℝ) ^ (-r) = Real.exp (-Real.log 2 * r) := by
        rw [Real.rpow_def_of_pos two_pos]
        congr 1; ring
      have hev : { xy : BitString n × BitString n | r ≤ a k xy } =
          { xy | 1 + r ≤ h k xy } := by
        ext xy; simp only [Set.mem_ofPred_eq, a]; constructor <;> intro h' <;> linarith
      rw [hev, ← hpow]
      exact h1)
  have hsub : { xy : BitString n × BitString n | t.run xy.1 xy.2 ≠ some (p.run xy.1 xy.2) } ⊆
      { xy : BitString n × BitString n |
        (4 / Real.log 2) * p.depth ≤ ∑ k : Fin p.depth, a k xy } := by
    intro ⟨x, y⟩ hne
    have hgt : B < t₀.leafCodim x y := by
      by_contra hle
      push Not at hle
      have heq := ProtocolTree.run_shave_eq_of_leafCodim_le hv htot
        (hX ▸ Finset.mem_univ x) (hY ▸ Finset.mem_univ y) hle
      exact hne (heq.trans (hrun x y))
    have hgtR : (7 / (1 - γ)) * p.depth < t₀.leafCodim x y := by
      have hfloor := Nat.lt_of_floor_lt hgt
      exact hfloor
    have hsum_gt : 7 * (p.depth : ℝ) < ∑ k : Fin p.depth, h k (x, y) := by
      have hbd := hcodim x y
      rw [one_div_mul_eq_div] at hbd
      have h1 : (7 / (1 - γ)) * p.depth < (∑ k : Fin p.depth, h k (x, y)) / (1 - γ) :=
        lt_of_lt_of_le hgtR hbd
      rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right h1γ] at h1
      exact h1
    have hsum_a : 6 * (p.depth : ℝ) < ∑ k : Fin p.depth, a k (x, y) := by
      simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      linarith
    have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h46 : 4 / Real.log 2 ≤ 6 := by
      rw [div_le_iff₀ (Real.log_pos one_lt_two)]
      linarith
    have hmul : (4 / Real.log 2) * p.depth ≤ 6 * p.depth :=
      mul_le_mul_of_nonneg_right h46 (Nat.cast_nonneg _)
    change (4 / Real.log 2) * p.depth ≤ ∑ k : Fin p.depth, a k (x, y)
    linarith
  exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono hsub)).trans hconc

/-- **Constant/polynomial-error subcube conversion (`random-cnf-cc.tex:223-229`, Göös–Gur–Jain–Li
2025)**: for any binary communication protocol `Π` of depth `d`, `0 < γ < 1`, and `ε > 0`, there
exists a valid `γ`-subcube-like protocol tree `Π̃` of codimension at most `4 / ((1 - γ) * ε) * d`
such that `Pr_{(x, y)}[Π̃(x, y) ≠ some (Π(x, y))] ≤ ε`. -/
theorem exists_subcube_protocol_of_eps {n : ℕ} {S : Type*}
    (p : Protocol (BitString n) (BitString n) S) {γ ε : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hε : 0 < ε) :
    ∃ t : ProtocolTree n S,
      t.rectX = Finset.univ ∧ t.rectY = Finset.univ ∧
      t.Valid ∧ t.IsSubcubeLike γ ∧
      (t.codim : ℝ) ≤ (4 / ((1 - γ) * ε)) * p.depth ∧
      ((PMF.uniformOfFintype (BitString n × BitString n)).toOuterMeasure
        { xy | t.run xy.1 xy.2 ≠ some (p.run xy.1 xy.2) }).toReal ≤ ε := by
  classical
  obtain ⟨t₀, h, hX, hY, hv, htot, hsc, hrun, hcodim, htail⟩ :=
    general_to_subcube_total p hγ0 hγ1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let B : ℕ := Nat.floor ((4 / ((1 - γ) * ε)) * p.depth)
  let t : ProtocolTree n S := t₀.shave B
  have hB_le : (B : ℝ) ≤ (4 / ((1 - γ) * ε)) * p.depth := Nat.floor_le (by positivity)
  have hroot0 : t₀.nodeCodim = 0 := by simp [ProtocolTree.nodeCodim_eq_add, hX, hY]
  refine ⟨t, by simp [t, hX], by simp [t, hY], hv.shave, hsc.shave,
    (Nat.cast_le.mpr (ProtocolTree.codim_shave_le (hroot0 ▸ Nat.zero_le B))).trans hB_le, ?_⟩
  let μ := PMF.uniformOfFintype (BitString n × BitString n)
  -- Bound `𝔼[h k] ≤ 4` for each `k` via `mgf_le_of_exp_tail`
  have hexp_k : ∀ k : Fin p.depth,
      ∑ xy : BitString n × BitString n, (μ xy).toReal * h k xy ≤ 4 := by
    intro k
    -- Average the conditional tail bound over all prefixes to get the unconditional tail bound
    have huncond : ∀ r : ℝ, 0 ≤ r →
        (μ.toOuterMeasure { xy | r ≤ h k xy - 1 }).toReal ≤ Real.exp (-Real.log 2 * r) := by
      intro r hr
      let P_set : Finset (Fin k.1 → ℝ) :=
        Finset.univ.image fun xy : BitString n × BitString n ↦
          fun j : Fin k.1 ↦ h ⟨j.1, j.2.trans k.2⟩ xy - 1
      have hpart : (μ.toOuterMeasure { xy | r ≤ h k xy - 1 }).toReal =
          ∑ vals ∈ P_set,
            (μ.toOuterMeasure { xy | (∀ j : Fin k.1, h ⟨j.1, j.2.trans k.2⟩ xy - 1 = vals j) ∧
              r ≤ h k xy - 1 }).toReal := by
        simp only [PMF.toOuterMeasure_apply_toReal]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xy _ ↦ ?_
        let vxy : Fin k.1 → ℝ := fun j ↦ h ⟨j.1, j.2.trans k.2⟩ xy - 1
        have hvmem : vxy ∈ P_set := Finset.mem_image.mpr ⟨xy, Finset.mem_univ _, rfl⟩
        rw [Finset.sum_eq_single vxy]
        · simp [vxy]
        · intro vals _ hne
          have hnot : ¬∀ j : Fin k.1, h ⟨j.1, j.2.trans k.2⟩ xy - 1 = vals j :=
            fun hall ↦ hne (funext fun j ↦ (hall j).symm)
          simp [hnot]
        · intro hnm; exact (hnm hvmem).elim
      rw [hpart]
      have hterm : ∀ vals ∈ P_set,
          (μ.toOuterMeasure { xy | (∀ j : Fin k.1, h ⟨j.1, j.2.trans k.2⟩ xy - 1 = vals j) ∧
            r ≤ h k xy - 1 }).toReal ≤
          Real.exp (-Real.log 2 * r) *
            (μ.toOuterMeasure
              { xy | ∀ j : Fin k.1, h ⟨j.1, j.2.trans k.2⟩ xy - 1 = vals j }).toReal := by
        intro vals _
        set E : Set (BitString n × BitString n) :=
          { xy | ∀ j : Fin k.1, h ⟨j.1, j.2.trans k.2⟩ xy - 1 = vals j }
        by_cases hE : ∃ xy ∈ E, xy ∈ μ.support
        · have hEpos : 0 < (μ.toOuterMeasure E).toReal :=
            (PMF.toOuterMeasure_toReal_pos_iff μ E).mpr hE
          have h1 := htail k vals hE r hr
          have hpow : (2 : ℝ) ^ (-r) = Real.exp (-Real.log 2 * r) := by
            rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
          rw [hpow] at h1
          have hcond_eq : ((μ.filter E hE).toOuterMeasure { xy | 1 + r ≤ h k xy }).toReal =
              (μ.toOuterMeasure { xy | xy ∈ E ∧ r ≤ h k xy - 1 }).toReal /
                (μ.toOuterMeasure E).toReal := by
            rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
            refine Finset.sum_congr rfl fun xy _ ↦ ?_
            rw [PMF.filter_apply_toReal]
            by_cases h1' : xy ∈ E
            · have hiff : 1 + r ≤ h k xy ↔ r ≤ h k xy - 1 := by
                constructor <;> intro h' <;> linarith
              by_cases h2' : 1 + r ≤ h k xy
              · simp [h1', h2', hiff.mp h2']
              · simp [h1', h2', (hiff.not.mp h2')]
            · simp [h1']
          rw [hcond_eq, div_le_iff₀ hEpos] at h1
          exact h1
        · have hzero : (μ.toOuterMeasure { xy | xy ∈ E ∧ r ≤ h k xy - 1 }).toReal = 0 := by
            rw [PMF.toOuterMeasure_apply_toReal]
            refine Finset.sum_eq_zero fun xy _ ↦ ?_
            by_cases hxy : xy ∈ E ∧ r ≤ h k xy - 1
            · have hnot : xy ∉ μ.support := fun hs ↦ hE ⟨xy, hxy.1, hs⟩
              simp [hxy, (μ.apply_eq_zero_iff xy).mpr hnot]
            · simp [hxy]
          change (μ.toOuterMeasure { xy | xy ∈ E ∧ r ≤ h k xy - 1 }).toReal ≤ _
          rw [hzero]
          positivity
      calc (∑ vals ∈ P_set,
            (μ.toOuterMeasure { xy | (∀ j : Fin k.1, h ⟨j.1, j.2.trans k.2⟩ xy - 1 = vals j) ∧
              r ≤ h k xy - 1 }).toReal)
          ≤ ∑ vals ∈ P_set, Real.exp (-Real.log 2 * r) *
              (μ.toOuterMeasure
                { xy | ∀ j : Fin k.1, h ⟨j.1, j.2.trans k.2⟩ xy - 1 = vals j }).toReal :=
            Finset.sum_le_sum hterm
        _ = Real.exp (-Real.log 2 * r) *
              ∑ vals ∈ P_set,
                (μ.toOuterMeasure
                  { xy | ∀ j : Fin k.1, h ⟨j.1, j.2.trans k.2⟩ xy - 1 = vals j }).toReal := by
            rw [Finset.mul_sum]
        _ = Real.exp (-Real.log 2 * r) * 1 := by
            congr 1
            simp only [PMF.toOuterMeasure_apply_toReal]
            rw [Finset.sum_comm]
            trans (∑ xy : BitString n × BitString n, (μ xy).toReal)
            · refine Finset.sum_congr rfl fun xy _ ↦ ?_
              let vxy : Fin k.1 → ℝ := fun j ↦ h ⟨j.1, j.2.trans k.2⟩ xy - 1
              have hvmem : vxy ∈ P_set := Finset.mem_image.mpr ⟨xy, Finset.mem_univ _, rfl⟩
              rw [Finset.sum_eq_single vxy]
              · simp [vxy]
              · intro vals _ hne
                have hnot : ¬∀ j : Fin k.1, h ⟨j.1, j.2.trans k.2⟩ xy - 1 = vals j :=
                  fun hall ↦ hne (funext fun j ↦ (hall j).symm)
                simp [hnot]
              · intro hnm; exact (hnm hvmem).elim
            · exact PMF.sum_toReal μ
        _ = Real.exp (-Real.log 2 * r) := mul_one _
    set ζ : ℝ := Real.log 2
    set lam : ℝ := ζ / 2
    have hζ : 0 < ζ := Real.log_pos one_lt_two
    have hlam : 0 < lam := by positivity
    have hlamζ : lam < ζ := by dsimp only [lam]; linarith
    have hmgf := mgf_le_of_exp_tail μ (fun xy ↦ h k xy - 1) hlam hlamζ huncond
    have hratio : ζ / (ζ - lam) = 2 := by dsimp only [lam]; field_simp [hζ.ne']; ring
    rw [hratio] at hmgf
    have hlin : 1 + lam * ∑ xy : BitString n × BitString n, (μ xy).toReal * (h k xy - 1) ≤
        ∑ xy : BitString n × BitString n, (μ xy).toReal * Real.exp (lam * (h k xy - 1)) := by
      have hsum1 : 1 + lam * ∑ xy : BitString n × BitString n, (μ xy).toReal * (h k xy - 1) =
          ∑ xy : BitString n × BitString n, (μ xy).toReal * (1 + lam * (h k xy - 1)) := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, PMF.sum_toReal]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xy _ ↦ by ring
      rw [hsum1]
      exact Finset.sum_le_sum fun xy _ ↦
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (lam * (h k xy - 1))])
          ENNReal.toReal_nonneg
    have hmean_sub : ∑ xy : BitString n × BitString n, (μ xy).toReal * (h k xy - 1) ≤ 3 := by
      have h1 : lam * ∑ xy : BitString n × BitString n, (μ xy).toReal * (h k xy - 1) ≤ 1 := by
        linarith
      have hlog2 : (2 : ℝ) / 3 < ζ := by dsimp only [ζ]; linarith [Real.log_two_gt_d9]
      have hlam_gt : (1 : ℝ) / 3 < lam := by dsimp only [lam]; linarith
      nlinarith
    have hsplit : ∑ xy : BitString n × BitString n, (μ xy).toReal * (h k xy - 1) =
        (∑ xy : BitString n × BitString n, (μ xy).toReal * h k xy) - 1 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, PMF.sum_toReal]
    linarith
  -- Expectation of `leafCodim` is at most `(4 / (1 - γ)) * d`, then apply Markov
  have hexp_codim :
      ∑ xy : BitString n × BitString n, (μ xy).toReal * (t₀.leafCodim xy.1 xy.2 : ℝ) ≤
        (4 / (1 - γ)) * p.depth := by
    calc ∑ xy : BitString n × BitString n, (μ xy).toReal * (t₀.leafCodim xy.1 xy.2 : ℝ)
        ≤ ∑ xy : BitString n × BitString n,
            (μ xy).toReal * ((1 / (1 - γ)) * ∑ k : Fin p.depth, h k xy) :=
          Finset.sum_le_sum fun xy _ ↦
            mul_le_mul_of_nonneg_left (hcodim xy.1 xy.2) ENNReal.toReal_nonneg
      _ = (1 / (1 - γ)) * ∑ k : Fin p.depth,
            ∑ xy : BitString n × BitString n, (μ xy).toReal * h k xy := by
          rw [Finset.mul_sum]
          calc _ = ∑ xy : BitString n × BitString n, ∑ k : Fin p.depth,
                (1 / (1 - γ)) * ((μ xy).toReal * h k xy) := by
                refine Finset.sum_congr rfl fun xy _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
            _ = ∑ k : Fin p.depth, ∑ xy : BitString n × BitString n,
                (1 / (1 - γ)) * ((μ xy).toReal * h k xy) := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]
      _ ≤ (1 / (1 - γ)) * ∑ _k : Fin p.depth, (4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hexp_k k) (by positivity)
      _ = (4 / (1 - γ)) * p.depth := by simp [div_eq_mul_inv]; ring
  -- Markov's inequality on `leafCodim > B`
  have hmarkov : ((4 / ((1 - γ) * ε)) * p.depth) *
      (μ.toOuterMeasure { xy | t.run xy.1 xy.2 ≠ some (p.run xy.1 xy.2) }).toReal ≤
      ∑ xy : BitString n × BitString n, (μ xy).toReal * (t₀.leafCodim xy.1 xy.2 : ℝ) := by
    rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun xy _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs with hne
    · have hgt : B < t₀.leafCodim xy.1 xy.2 := by
        by_contra hle
        push Not at hle
        have heq := ProtocolTree.run_shave_eq_of_leafCodim_le hv htot
          (hX ▸ Finset.mem_univ xy.1) (hY ▸ Finset.mem_univ xy.2) hle
        exact hne (heq.trans (hrun xy.1 xy.2))
      have hgtR : (4 / ((1 - γ) * ε)) * p.depth < t₀.leafCodim xy.1 xy.2 :=
        Nat.lt_of_floor_lt hgt
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hgtR.le ENNReal.toReal_nonneg
    · rw [mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos p.depth with hd0 | hdpos
  · have hzero :
        { xy : BitString n × BitString n | t.run xy.1 xy.2 ≠ some (p.run xy.1 xy.2) } = ∅ := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      have hle0 : t₀.leafCodim x y ≤ B := by
        have hbd := hcodim x y
        have hsum0 : (∑ k : Fin p.depth, h k (x, y)) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ (Nat.not_lt_zero k.1 (hd0 ▸ k.2)).elim
        rw [hsum0, mul_zero] at hbd
        have h0 : t₀.leafCodim x y = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hbd)
        omega
      exact (ProtocolTree.run_shave_eq_of_leafCodim_le hv htot
        (hX ▸ Finset.mem_univ x) (hY ▸ Finset.mem_univ y) hle0).trans (hrun x y)
    rw [hzero, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    exact hε.le
  · have hcoef_pos : 0 < (4 / ((1 - γ) * ε)) * p.depth := by positivity
    have h1 := hmarkov.trans hexp_codim
    have h2 : (4 / (1 - γ)) * p.depth = ((4 / ((1 - γ) * ε)) * p.depth) * ε := by
      field_simp [h1γ.ne', hε.ne']
    rw [h2] at h1
    exact le_of_mul_le_mul_left h1 hcoef_pos

end Conversion

end Papers.arxiv_2507_12124
