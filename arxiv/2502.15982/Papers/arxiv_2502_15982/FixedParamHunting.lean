module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.TwoStepHunting

import Papers.arxiv_2502_15982.PolyHelpers
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Fixed-Parameter Polynomial-Time Bounded Hunting (`arXiv:2502.15982`, Observation 5.1)

Formalizes Observation 5.1 from Section 5 of the paper:
- `boundedHuntingNumber_fixed_const_inP`: for fixed constants `l ≥ 1` and `k`, deciding
  `h(G, l) ≤ k` on finite simple graphs is in `P`;
- `boundedHuntingNumber_two_le_const_inP`: the `l = 2` specialization for fixed constant `k`.
-/

public section

namespace Papers.arxiv_2502_15982

open Computability

section Observation51

private noncomputable def obs51Step (q : (SimpleGraph.FinGraph × List Bool) × ℕ)
    (R : List Bool) : List Bool :=
  (List.range q.1.1.1).map fun v ↦
    !q.1.2.getD ((q.2 + 1) * q.1.1.1 + v) false &&
      (List.range q.1.1.1).any fun u ↦
        R.getD u false && (SimpleGraph.encodeFinGraph q.1.1).getD (u * q.1.1.1 + v) false

private noncomputable def obs51Init (p : SimpleGraph.FinGraph × List Bool) : List Bool :=
  (List.range p.1.1).map fun v ↦ !p.2.getD v false

private noncomputable def obs51Eval (l : ℕ) (p : SimpleGraph.FinGraph × List Bool) : Bool :=
  let finalR := iterUnary (fun qR ↦ obs51Step qR.1 qR.2) obs51Init p (l - 1)
  (List.range p.1.1).all fun v ↦ !finalR.getD v false

private lemma polyTime_obs51Eval (l : ℕ) :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      encodeBool (obs51Eval l) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let encStepV := encodeProdList encStep unaryUnit
  let encStepVU := encodeProdList encStepV unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.1.1) :=
    pfst.comp polyTime_finGraph_n
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool) obs51Init :=
    hn.build_bool_list ((pgetD (pfst.comp psnd) psnd).not)
  have hnV : ComputableInPolyTime encStepV unaryUnit
      (fun q : (((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool) × ℕ ↦ q.1.1.1.1.1) :=
    ((pfst.comp pfst).comp (pfst.comp pfst)).comp polyTime_finGraph_n
  have hwV : ComputableInPolyTime encStepV (id : List Bool → List Bool)
      (fun q : (((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool) × ℕ ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hjV : ComputableInPolyTime encStepV unaryUnit
      (fun q : (((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hnotW := (pgetD hwV (padd (pmul (padd hjV (pconst 1)) hnV) psnd)).not
  have hnVU : ComputableInPolyTime encStepVU unaryUnit
      (fun r : ((((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool) × ℕ) × ℕ ↦
        r.1.1.1.1.1.1) :=
    pfst.comp hnV
  have hR_VU : ComputableInPolyTime encStepVU (id : List Bool → List Bool)
      (fun r : ((((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool) × ℕ) × ℕ ↦
        r.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hbitsVU : ComputableInPolyTime encStepVU (id : List Bool → List Bool)
      (fun r : ((((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool) × ℕ) × ℕ ↦
        SimpleGraph.encodeFinGraph r.1.1.1.1.1) :=
    (((pfst.comp pfst).comp (pfst.comp pfst)).comp pfst).comp polyTime_finGraph_bits
  have hany := hnV.exists_lt
    ((pgetD hR_VU psnd).and (pgetD hbitsVU (padd (pmul psnd hnVU) (pfst.comp psnd))))
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun qR : ((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool ↦
        obs51Step qR.1 qR.2) :=
    (((pfst.comp pfst).comp hn).build_bool_list (hnotW.and hany)).of_eq fun _ ↦ rfl
  have hiter := (pconst (l - 1)).iterate_unary hinit hstep Polynomial.X fun p j _ ↦ by
    have hlen : ∀ k, (iterUnary (fun qR ↦ obs51Step qR.1 qR.2)
        obs51Init p k).length = p.1.1 := by
      intro k; induction k with
      | zero => rw [iterUnary_zero]; simp [obs51Init]
      | succ k _ => rw [iterUnary_succ]; simp [obs51Step]
    rw [hlen j]
    have hle1 : p.1.1 ≤ (SimpleGraph.encodeFinGraph p.1).length := by
      rw [SimpleGraph.length_encodeFinGraph]; exact Nat.le_mul_self p.1.1
    have hle2 : (SimpleGraph.encodeFinGraph p.1).length ≤ (enc p).length := by
      simp [enc, length_encodeProdList]
    simpa [Polynomial.eval_X] using hle1.trans hle2
  exact (hn.forall_lt ((pgetD (pfst.comp hiter) psnd).not)).of_eq fun _ ↦ rfl

private def bitsStrategy (G : SimpleGraph.FinGraph) (Wbits : List Bool) : ℕ → Set (Fin G.1) :=
  fun t ↦ {v : Fin G.1 | Wbits.getD (t * G.1 + v.1) false = true}

private lemma obs51Eval_iff {l : ℕ} (hl : 1 ≤ l) (G : SimpleGraph.FinGraph) (Wbits : List Bool) :
    obs51Eval l (G, Wbits) = true ↔
      rabbitTerritory G.2.toDigraph Set.univ (bitsStrategy G Wbits) (l - 1) = ∅ := by
  have hinv : ∀ j, j < l →
      (iterUnary (fun qR ↦ obs51Step qR.1 qR.2) obs51Init (G, Wbits) j).length = G.1 ∧
        ∀ v : Fin G.1,
          (iterUnary (fun qR ↦ obs51Step qR.1 qR.2) obs51Init (G, Wbits) j).getD v.1
              false = true ↔
            v ∈ rabbitTerritory G.2.toDigraph Set.univ (bitsStrategy G Wbits) j := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨by rw [iterUnary_zero]; simp [obs51Init], fun v ↦ ?_⟩
      simp only [iterUnary_zero, obs51Init, getD_map_range G.1 _ false v.2, Bool.not_eq_true',
        rabbitTerritory_zero, Set.mem_sdiff, Set.mem_univ, true_and, bitsStrategy,
        Set.mem_ofPred_eq, zero_mul, zero_add]
      exact Bool.eq_false_iff
    | succ j ih =>
      obtain ⟨_, hmem⟩ := ih (by omega)
      refine ⟨by rw [iterUnary_succ]; simp [obs51Step], fun v ↦ ?_⟩
      simp only [iterUnary_succ, obs51Step, getD_map_range G.1 _ false v.2, Bool.and_eq_true,
        Bool.not_eq_true', List.any_eq_true, List.mem_range, rabbitTerritory_succ, Set.mem_sdiff,
        Digraph.mem_outImage_iff, SimpleGraph.toDigraph_adj, bitsStrategy, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hvW, u, hu, huR, hadj⟩
        rw [encodeFinGraph_getD_entry G ⟨u, hu⟩ v] at hadj
        let _ := Classical.decRel G.2.Adj
        exact ⟨⟨⟨u, hu⟩, (hmem ⟨u, hu⟩).mp huR, of_decide_eq_true hadj⟩,
          fun h ↦ Bool.noConfusion (hvW.symm.trans h)⟩
      · rintro ⟨⟨u, huR, hadj⟩, hvW⟩
        refine ⟨Bool.eq_false_iff.mpr hvW, u.1, u.2, (hmem u).mpr huR, ?_⟩
        rw [encodeFinGraph_getD_entry G u v]
        let _ := Classical.decRel G.2.Adj
        exact decide_eq_true hadj
  obtain ⟨_, hmem⟩ := hinv (l - 1) (Nat.sub_lt hl one_pos)
  simp only [obs51Eval, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · intro hall
    ext v
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hv
    have hf := hall v.1 v.2
    have ht := (hmem v).mpr hv
    exact Bool.noConfusion (hf.symm.trans ht)
  · intro hemp v hv
    by_contra hne
    have ht : (iterUnary (fun qR ↦ obs51Step qR.1 qR.2) obs51Init (G, Wbits) (l - 1)).getD
        v false = true := by
      cases h : (iterUnary (fun qR ↦ obs51Step qR.1 qR.2) obs51Init (G, Wbits) (l - 1)).getD
          v false
      · exact (hne h).elim
      · rfl
    have hmemv := (hmem ⟨v, hv⟩).mp ht
    rw [hemp] at hmemv
    exact hmemv

private noncomputable def obs51Choice (l : ℕ) : List ℕ → SimpleGraph.FinGraph × List Bool → Bool
  | [], p => obs51Eval l p
  | t :: ts, p => (List.range p.1.1).any fun v ↦
      obs51Choice l ts (p.1, p.2.set (t * p.1.1 + v) true)

private lemma polyTime_obs51Choice (l : ℕ) (ts : List ℕ) :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      encodeBool (obs51Choice l ts) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  induction ts with
  | nil => exact polyTime_obs51Eval l
  | cons t ts ih =>
    have hn : ComputableInPolyTime enc unaryUnit
        (fun p : SimpleGraph.FinGraph × List Bool ↦ p.1.1) := pfst.comp polyTime_finGraph_n
    have hidx : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
        (fun q : (SimpleGraph.FinGraph × List Bool) × ℕ ↦ t * q.1.1.1 + q.2) :=
      padd (pmul (pconst t) (pfst.comp hn)) psnd
    have hupd : ComputableInPolyTime (encodeProdList enc unaryUnit) enc
        (fun q : (SimpleGraph.FinGraph × List Bool) × ℕ ↦
          (q.1.1, q.1.2.set (t * q.1.1.1 + q.2) true)) :=
      (pfst.comp pfst).prodMk (pset (pfst.comp psnd) hidx (pconst true))
    exact hn.exists_lt (hupd.comp ih)

private lemma obs51Choice_sound {l : ℕ} (_hl : 1 ≤ l) (G : SimpleGraph.FinGraph) :
    ∀ (ts : List ℕ) (acc : List Bool), acc.length = l * G.1 →
      obs51Choice l ts (G, acc) = true →
        ∃ Wbits : List Bool, Wbits.length = l * G.1 ∧
          (∀ idx, acc.getD idx false = true → Wbits.getD idx false = true) ∧
          (∀ s < l,
            ((List.range G.1).filter fun v ↦
              Wbits.getD (s * G.1 + v) false && !acc.getD (s * G.1 + v) false).length ≤
              ts.count s) ∧
          obs51Eval l (G, Wbits) = true := by
  intro ts
  induction ts with
  | nil =>
    intro acc hlen hch
    refine ⟨acc, hlen, fun _ h ↦ h, fun s _ ↦ ?_, hch⟩
    simp
  | cons t ts ih =>
    intro acc hlen hch
    simp only [obs51Choice, List.any_eq_true, List.mem_range] at hch
    obtain ⟨v, hv, hvch⟩ := hch
    let acc1 := acc.set (t * G.1 + v) true
    have hlen1 : acc1.length = l * G.1 := by simp [acc1, hlen]
    obtain ⟨Wbits, hWlen, hWacc1, hWcnt, hWeval⟩ := ih acc1 hlen1 hvch
    refine ⟨Wbits, hWlen, fun idx hidx ↦ hWacc1 idx ?_, fun s hs ↦ ?_, hWeval⟩
    · by_cases hlt : t * G.1 + v < acc.length
      · rw [getD_set_eq _ _ _ _ hlt]; split_ifs <;> [rfl; exact hidx]
      · rw [getD_set_of_length_le _ _ _ _ (by omega)]; exact hidx
    · have hcnt := hWcnt s hs
      rw [List.count_cons]
      by_cases hts : t = s
      · subst hts
        have hk : t * G.1 + v < acc.length := by rw [hlen]; nlinarith [hs, hv]
        have hstep := filter_length_le_add_one v
          (fun u ↦ Wbits.getD (t * G.1 + u) false && !acc.getD (t * G.1 + u) false)
          (fun u ↦ Wbits.getD (t * G.1 + u) false && !acc1.getD (t * G.1 + u) false)
          (fun u huv ↦ by
            have hne : t * G.1 + u ≠ t * G.1 + v := by omega
            simp only [acc1, getD_set_eq _ _ _ _ hk, hne, ↓reduceIte])
          (List.nodup_range : (List.range G.1).Nodup)
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hflt : (List.range G.1).filter (fun u ↦
            Wbits.getD (s * G.1 + u) false && !acc.getD (s * G.1 + u) false) =
            (List.range G.1).filter (fun u ↦
              Wbits.getD (s * G.1 + u) false && !acc1.getD (s * G.1 + u) false) := by
          refine List.filter_congr fun u hu ↦ ?_
          rw [List.mem_range] at hu
          by_cases hlt : t * G.1 + v < acc.length
          · have hne : s * G.1 + u ≠ t * G.1 + v := fun h ↦ hts (mul_add_inj hu hv h).1.symm
            simp only [acc1, getD_set_eq _ _ _ _ hlt, hne, ↓reduceIte]
          · dsimp only [acc1]
            rw [getD_set_of_length_le _ _ _ _ (by omega)]
        rw [hflt]
        have hne : (t == s) = false := beq_false_of_ne hts
        simp only [hne]
        exact hcnt

private lemma obs51Choice_complete {l : ℕ} (hl : 1 ≤ l) {G : SimpleGraph.FinGraph}
    (hG : 0 < G.1) :
    ∀ (ts : List ℕ) (acc : List Bool) (S : ℕ → Set (Fin G.1)),
      acc.length = l * G.1 →
      (∀ s < l, (S s).ncard ≤ ts.count s) →
      rabbitTerritory G.2.toDigraph Set.univ (fun t ↦ bitsStrategy G acc t ∪ S t) (l - 1) = ∅ →
      obs51Choice l ts (G, acc) = true := by
  intro ts
  induction ts with
  | nil =>
    intro acc S hlen hS hR
    have hSem : ∀ s < l, S s = ∅ := fun s hs ↦ by
      have hc := hS s hs
      simp only [List.count_nil, Nat.le_zero] at hc
      exact (Set.ncard_eq_zero (Set.toFinite (S s))).mp hc
    have hRacc : rabbitTerritory G.2.toDigraph Set.univ (bitsStrategy G acc) (l - 1) = ∅ := by
      rw [← hR]
      refine rabbitTerritory_eq_of_agree G.2.toDigraph Set.univ fun s hs ↦ ?_
      have hs' : s < l := by omega
      simp [hSem s hs']
    exact (obs51Eval_iff hl G acc).mpr hRacc
  | cons t ts ih =>
    intro acc S hlen hS hR
    simp only [obs51Choice, List.any_eq_true, List.mem_range]
    by_cases hne : t < l ∧ (S t).Nonempty
    · obtain ⟨htl, v, hv⟩ := hne
      let acc1 := acc.set (t * G.1 + v.1) true
      let S' : ℕ → Set (Fin G.1) := fun s ↦ if s = t then S t \ {v} else S s
      have hlen1 : acc1.length = l * G.1 := by simp [acc1, hlen]
      have hk : t * G.1 + v.1 < acc.length := by rw [hlen]; nlinarith [htl, v.2]
      have hS' : ∀ s < l, (S' s).ncard ≤ ts.count s := by
        intro s hs
        by_cases hst : s = t
        · subst hst
          have hcard := Set.ncard_insert_of_notMem (a := v) (s := S s \ {v}) (by simp)
          rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hv] at hcard
          have hcnt := hS s hs
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, S'] at hcnt ⊢
          omega
        · have hcnt := hS s hs
          simp only [List.count_cons, show (t == s) = false by simp [Ne.symm hst], ↓reduceIte,
            S', hst] at hcnt ⊢
          exact hcnt
      have hR' : rabbitTerritory G.2.toDigraph Set.univ
          (fun s ↦ bitsStrategy G acc1 s ∪ S' s) (l - 1) = ∅ := by
        rw [← hR]
        refine rabbitTerritory_eq_of_agree G.2.toDigraph Set.univ fun s hs ↦ ?_
        have hsl : s < l := by omega
        ext u
        simp only [Set.mem_union, bitsStrategy, Set.mem_ofPred_eq, S']
        by_cases hst : s = t
        · subst hst
          by_cases huv : u = v
          · subst huv
            dsimp only [acc1]; rw [getD_set_eq _ _ _ _ hk]
            simp [hv]
          · have hne' : s * G.1 + u.1 ≠ s * G.1 + v.1 := fun h ↦ huv (Fin.ext (by omega))
            dsimp only [acc1]; rw [getD_set_eq _ _ _ _ hk]
            simp only [hne', ↓reduceIte, huv, Set.mem_sdiff, Set.mem_singleton_iff,
              not_false_eq_true, and_true]
        · have hne' : s * G.1 + u.1 ≠ t * G.1 + v.1 := fun h ↦ hst (mul_add_inj u.2 v.2 h).1
          dsimp only [acc1]; rw [getD_set_eq _ _ _ _ hk]
          simp only [hne', ↓reduceIte, hst]
      exact ⟨v.1, v.2, ih acc1 S' hlen1 hS' hR'⟩
    · let acc1 := acc.set (t * G.1 + 0) true
      have hlen1 : acc1.length = l * G.1 := by simp [acc1, hlen]
      have hS' : ∀ s < l, (S s).ncard ≤ ts.count s := by
        intro s hs
        by_cases hst : s = t
        · subst hst
          have hnot : ¬ (S s).Nonempty := fun hemp ↦ hne ⟨hs, hemp⟩
          rw [Set.not_nonempty_iff_eq_empty.mp hnot, Set.ncard_empty]
          exact Nat.zero_le _
        · have hcnt := hS s hs
          simp only [List.count_cons, show (t == s) = false by simp [Ne.symm hst]] at hcnt
          exact hcnt
      have hsub : ∀ s, bitsStrategy G acc s ∪ S s ⊆ bitsStrategy G acc1 s ∪ S s := by
        intro s u hu
        rcases hu with hu | hu
        · left
          simp only [bitsStrategy, Set.mem_ofPred_eq] at hu ⊢
          by_cases hlt : t * G.1 + 0 < acc.length
          · rw [getD_set_eq _ _ _ _ hlt]; split_ifs <;> [rfl; exact hu]
          · rw [getD_set_of_length_le _ _ _ _ (by omega)]; exact hu
        · exact Or.inr hu
      have hmono : ∀ j,
          rabbitTerritory G.2.toDigraph Set.univ (fun s ↦ bitsStrategy G acc1 s ∪ S s) j ⊆
            rabbitTerritory G.2.toDigraph Set.univ (fun s ↦ bitsStrategy G acc s ∪ S s) j := by
        intro j; induction j with
        | zero =>
          rw [rabbitTerritory_zero, rabbitTerritory_zero]
          exact Set.sdiff_subset_sdiff_right (hsub 0)
        | succ j ihj =>
          rw [rabbitTerritory_succ, rabbitTerritory_succ]
          exact Set.sdiff_subset_sdiff (G.2.toDigraph.outImage_mono ihj) (hsub (j + 1))
      have hR' := Set.subset_empty_iff.mp (hR ▸ hmono (l - 1))
      exact ⟨0, hG, ih acc1 S hlen1 hS' hR'⟩

private lemma count_range_flatMap_replicate (l k s : ℕ) (hs : s < l) :
    ((List.range l).flatMap (List.replicate k)).count s = k := by
  have haux : ∀ L : List ℕ, L.Nodup → (L.flatMap (List.replicate k)).count s =
      if s ∈ L then k else 0 := by
    intro L hnd; induction L with
    | nil => simp
    | cons a as iha =>
      simp only [List.flatMap_cons, List.count_append, List.nodup_cons] at hnd ⊢
      rw [iha hnd.2]
      by_cases has : a = s
      · subst has; simp [hnd.1]
      · have hne : s ≠ a := Ne.symm has
        simp [List.count_replicate, beq_iff_eq, hne, has]
  rw [haux _ List.nodup_range]
  simp [hs]

/-- Fixed-parameter tractability of bounded hunting: for fixed constants `l ≥ 1` and `k`,
deciding `h(G, l) ≤ k` on finite simple graphs is in `P`. -/
theorem boundedHuntingNumber_fixed_const_inP (l k : ℕ) (hl : 1 ≤ l) :
    InP SimpleGraph.encodeFinGraph
      {G : SimpleGraph.FinGraph | boundedHuntingNumber G.2.toDigraph l ≤ k} := by
  let ts : List ℕ := (List.range l).flatMap (List.replicate k)
  let d : SimpleGraph.FinGraph → Bool := fun G ↦
    decide (G.1 = 0) || obs51Choice l ts (G, List.replicate (l * G.1) false)
  have hdP : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool d :=
    (peq polyTime_finGraph_n (pconst 0)).or
      (((computableInPolyTime_id SimpleGraph.encodeFinGraph).prodMk
        (polyTime_list_replicate (pmul (pconst l) polyTime_finGraph_n) (pconst false))).comp
          (polyTime_obs51Choice l ts))
  refine inP_iff.mpr ⟨d, fun G ↦ ?_, hdP⟩
  rw [Set.mem_ofPred_eq, boundedHuntingNumber_le_iff G.2.toDigraph hl k,
    isBoundedWinningStrategy_iff_last hl]
  simp only [d, Bool.or_eq_true, decide_eq_true_eq]
  rcases Nat.eq_zero_or_pos G.1 with h0 | hpos
  · constructor
    · intro _; exact Or.inl h0
    · intro _
      refine ⟨fun _ ↦ ∅, fun _ _ ↦ ⟨Set.toFinite _, by simp⟩, ?_⟩
      ext v; exact (Nat.not_lt_zero v.1 (h0 ▸ v.2)).elim
  · have hne0 : G.1 ≠ 0 := Nat.ne_of_gt hpos
    simp only [hne0, false_or]
    constructor
    · rintro ⟨W, hW, hR⟩
      refine obs51Choice_complete hl hpos ts (List.replicate (l * G.1) false) W (by simp)
        (fun s hs ↦ ?_) ?_
      · rw [count_range_flatMap_replicate l k s hs]
        exact (hW s hs).2
      · rw [← hR]
        refine rabbitTerritory_eq_of_agree G.2.toDigraph Set.univ fun s hs ↦ ?_
        have hsl : s < l := by omega
        ext v
        simp [bitsStrategy]
    · intro hch
      obtain ⟨Wbits, _, _, hcnt, heval⟩ :=
        obs51Choice_sound hl G ts (List.replicate (l * G.1) false) (by simp) hch
      refine ⟨bitsStrategy G Wbits, fun t ht ↦ ⟨Set.toFinite _, ?_⟩,
        (obs51Eval_iff hl G Wbits).mp heval⟩
      have hcnt_t := hcnt t ht
      rw [count_range_flatMap_replicate l k t ht] at hcnt_t
      have hflt : ((List.range G.1).filter fun v ↦
          Wbits.getD (t * G.1 + v) false &&
            !(List.replicate (l * G.1) false).getD (t * G.1 + v) false) =
          (List.range G.1).filter fun v ↦ Wbits.getD (t * G.1 + v) false := by
        refine List.filter_congr fun v hv ↦ ?_
        rw [List.mem_range] at hv
        rw [getD_replicate (l * G.1) false false (by nlinarith)]; simp
      rw [hflt] at hcnt_t
      simpa [← count_range_ncard G.1 (fun v ↦ Wbits.getD (t * G.1 + v) false)
        (bitsStrategy G Wbits t) fun _ ↦ Iff.rfl] using hcnt_t

/-- For fixed constant `k`, deciding `h(G, 2) ≤ k` on finite simple graphs is in `P`. -/
theorem boundedHuntingNumber_two_le_const_inP (k : ℕ) :
    InP SimpleGraph.encodeFinGraph
      {G : SimpleGraph.FinGraph | boundedHuntingNumber G.2.toDigraph 2 ≤ k} :=
  boundedHuntingNumber_fixed_const_inP 2 k (by decide)

end Observation51

end Papers.arxiv_2502_15982
