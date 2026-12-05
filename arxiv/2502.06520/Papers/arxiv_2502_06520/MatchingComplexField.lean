module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Sajal Mukherjee, Pritam
   Chandra Pramanik, "Cancellation of a critical pair in discrete Morse theory and its effect on
   (co)boundary operators", arXiv:2502.06520, https://arxiv.org/abs/2502.06520, DOI:
   https://doi.org/10.1016/j.aam.2026.103094. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06520.MatchingComplexModel
public import PaperLib.AlgebraicTopology.DiscreteMorse.SequentialPivot

/-!
# Near-Optimal Gradient Field `V_K7` and Critical Cells on `M(K_7)`

Formalization of the near-optimal gradient vector field `V_K7` (`M^*` of Mondal--Mukherjee--Saha)
produced by colexicographic sequential pivoting on `M(K_7)`, its closed-form bitmask stage
characterization `stageOf` and partner map `partnerMask`, and its exact critical cell counts
`(1, 4, 24)` (`crit0_V_K7`, `crit1_V_K7`, `crit2_V_K7`, `isEmpty_crit_ge3_V_K7`) for
`arXiv:2502.06520`, Section 4 / Appendix A, under standard Lean axioms.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2502_06520

open TauCeti.SetLike (Face)
open AbstractSimplicialComplex
open scoped Papers.arxiv_2502_06520

/-! ### 1. Near-optimal gradient vector field `V_K7` and vertex-mask helpers -/

/-- Near-optimal gradient vector field `V_K7` (`M^*` of Mondal--Mukherjee--Saha) obtained by
colexicographic sequential pivoting on `M(K_7)`. -/
def V_K7 : Set K7MatchingComplex.FacePair :=
  K7MatchingComplex.sequentialPivot colexK7Edges

/-- Definitional equation for `V_K7`. -/
theorem V_K7_def : V_K7 = K7MatchingComplex.sequentialPivot colexK7Edges := by
  rfl

/-- `V_K7` is a Forman gradient discrete vector field on `M(K_7)`. -/
theorem isGradientVectorField_V_K7 : K7MatchingComplex.IsGradientVectorField V_K7 :=
  K7MatchingComplex.isGradientVectorField_sequentialPivot colexK7Edges

/-- 7-bit vertex occupancy mask of the edges encoded in the 21-bit face mask `m`. -/
@[expose] def vmask (m : ℕ) : ℕ :=
  (List.finRange 21).foldl (fun acc k ↦ if m.testBit k.1 then acc ||| edgeVertMask k else acc) 0

private def canToggle (m vm : ℕ) (k : Fin 21) : Bool :=
  if m.testBit k.1 then m != (1 <<< k.1) else (vm &&& edgeVertMask k) == 0

private theorem nat_eq_zero_iff_testBit (x : ℕ) : x = 0 ↔ ∀ i, x.testBit i = false :=
  ⟨fun h i ↦ h ▸ Nat.zero_testBit i, fun h ↦ Nat.eq_of_testBit_eq fun i ↦ by
    rw [h i, Nat.zero_testBit]⟩

private theorem nat_lor_and_eq_zero_iff (a b c : ℕ) :
    ((a ||| b) &&& c) = 0 ↔ a &&& c = 0 ∧ b &&& c = 0 := by
  simp only [nat_eq_zero_iff_testBit, Nat.testBit_and, Nat.testBit_or]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · have hi := h i
        cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;>
          simp [ha, hb, hc] at hi ⊢
  · rintro ⟨h1, h2⟩ i
    have hi1 := h1 i; have hi2 := h2 i
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;>
      simp [ha, hb, hc] at hi1 hi2 ⊢

/-- Vertex-mask disjointness test characterizes pairwise vertex-disjointness from `k`. -/
theorem vmask_and_eq_zero_iff (σ : Finset K7Edge) (k : Fin 21) :
    (vmask (faceMask σ) &&& edgeVertMask k == 0) = true ↔
      ∀ a : Fin 21, fin21EquivK7Edge a ∈ σ → eDisj a k = true := by
  have hfold : ∀ (l : List (Fin 21)) (acc : ℕ),
      (l.foldl (fun a i ↦ if (faceMask σ).testBit i.1 then a ||| edgeVertMask i else a) acc &&&
        edgeVertMask k == 0) = true ↔
      (acc &&& edgeVertMask k == 0) = true ∧
        ∀ i ∈ l, (faceMask σ).testBit i.1 = true → eDisj i k = true := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih]
      by_cases hbit : (faceMask σ).testBit hd.1 = true
      · simp only [hbit, ↓reduceIte, true_implies]
        have hor : ((acc ||| edgeVertMask hd) &&& edgeVertMask k == 0) = true ↔
            (acc &&& edgeVertMask k == 0) = true ∧ eDisj hd k = true := by
          simp only [eDisj_def, beq_iff_eq, nat_lor_and_eq_zero_iff]
        rw [hor, and_assoc]
      · simp [hbit]
  unfold vmask
  rw [hfold]
  simp only [Nat.zero_and, beq_self_eq_true, true_and, List.mem_finRange, true_implies,
    testBit_faceMask, decide_eq_true_eq]

/-- Inserting an absent edge `fin21EquivK7Edge k` stays in `M(K_7)` iff its vertex mask is
disjoint from `vmask (faceMask γ.1)`. -/
theorem insert_mem_k7Matching_iff {γ : Face K7MatchingComplex} {k : Fin 21}
    (hk : fin21EquivK7Edge k ∉ γ.1) :
    insert (fin21EquivK7Edge k) γ.1 ∈ K7MatchingComplex ↔
      (vmask (faceMask γ.1) &&& edgeVertMask k == 0) = true := by
  rw [vmask_and_eq_zero_iff, SimpleGraph.mem_indepComplex_iff]
  have hind := (SimpleGraph.mem_indepComplex_iff.mp γ.2).2
  constructor
  · intro ⟨_, hI⟩ a ha
    have hne : a ≠ k := fun h ↦ hk (h ▸ ha)
    have hna := hI (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _)
      (fin21EquivK7Edge.injective.ne hne)
    exact ((lineGraph_not_adj_iff a k).mp hna).resolve_left hne
  · intro hall
    refine ⟨Finset.insert_nonempty _ _, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at he₁ he₂
    rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
    · exact absurd rfl hne
    · obtain ⟨b, rfl⟩ := fin21EquivK7Edge.surjective e₂
      exact (lineGraph_not_adj_iff k b).mpr (.inr (eDisj_symm (hall b he₂)))
    · obtain ⟨a, rfl⟩ := fin21EquivK7Edge.surjective e₁
      exact (lineGraph_not_adj_iff a k).mpr (.inr (hall a he₁))
    · exact hind he₁ he₂ hne

/-- Erasing a present edge `fin21EquivK7Edge k` stays in `M(K_7)` iff `γ` is not `{k}`. -/
theorem erase_mem_k7Matching_iff {γ : Face K7MatchingComplex} {k : Fin 21}
    (hk : fin21EquivK7Edge k ∈ γ.1) :
    γ.1.erase (fin21EquivK7Edge k) ∈ K7MatchingComplex ↔
      (faceMask γ.1 != (1 <<< k.1)) = true := by
  rw [SimpleGraph.mem_indepComplex_iff]
  have hind := (SimpleGraph.mem_indepComplex_iff.mp γ.2).2
  have hind_er : K7Graph.lineGraph.IsIndepSet ((γ.1.erase (fin21EquivK7Edge k) : Finset K7Edge) :
      Set K7Edge) := hind.mono (by simp)
  simp only [hind_er, and_true, bne_iff_ne, ne_eq, Nat.shiftLeft_eq, one_mul]
  constructor
  · intro hne heq
    have hsing : γ.1 = {fin21EquivK7Edge k} :=
      faceMask_injective (heq.trans (faceMask_singleton k).symm)
    rw [hsing, Finset.erase_singleton] at hne
    exact Finset.not_nonempty_empty hne
  · intro hne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsing : γ.1 = {fin21EquivK7Edge k} := by
      rw [← Finset.insert_erase hk, hemp]
      rfl
    exact hne (by rw [hsing, faceMask_singleton])

/-! ### 2. Closed-form stage certificate and bitmask characterization of `V_K7` -/

/-- Closed-form stage `s ∈ {0..20}` at which face mask `m` is paired in `V_K7`, or `21` if
`V_K7`-critical. -/
@[expose] def stageOf (m : ℕ) : ℕ :=
  let v := vmask m
  let fv (i j : ℕ) : Bool := (v &&& ((1 <<< i) ||| (1 <<< j))) == 0
  if m == 1 then 21
  else if m.testBit 0 || fv 0 1 then 0
  else if (m.testBit 1 && v.testBit 1) || fv 0 2 then 1
  else if (m.testBit 6 && v.testBit 0) || fv 1 2 then 2
  else if (m.testBit 2 && v.testBit 1 && v.testBit 2 && !m.testBit 6) ||
      (fv 0 3 && !m.testBit 6) then 3
  else if (m.testBit 7 && v.testBit 0 && v.testBit 2 && !m.testBit 1) ||
      (fv 1 3 && !m.testBit 1) then 4
  else if (m.testBit 11 && v.testBit 0 && v.testBit 1) || fv 2 3 then 5
  else if (m.testBit 15 || fv 3 4) && (m.testBit 1 || m.testBit 6) then 9
  else if (m.testBit 16 || fv 3 5) && (m.testBit 1 || m.testBit 6) && m.testBit 19 then 13
  else if (m.testBit 18 || fv 4 5) &&
      ((m.testBit 17 && (m.testBit 1 || m.testBit 6)) ||
        ((m.testBit 2 || m.testBit 7 || m.testBit 11) &&
          (m.testBit 5 || m.testBit 10 || m.testBit 14))) then 14
  else if (m.testBit 19 || fv 4 6) && (m.testBit 2 || m.testBit 7 || m.testBit 11) &&
      (m.testBit 4 || m.testBit 9 || m.testBit 13) then 19
  else if (m.testBit 20 || fv 5 6) && (m.testBit 2 || m.testBit 7 || m.testBit 11) &&
      (m.testBit 3 || m.testBit 8 || m.testBit 12) then 20
  else 21

/-- Upper `V_K7`-partner bitmask of `m`, or `none` if `m` is critical or an upper face in
`V_K7`. -/
@[expose] def partnerMask (m : ℕ) : Option ℕ :=
  let s := stageOf m
  if hs : s < 21 then
    let k := colexIdx ⟨s, hs⟩
    if !m.testBit k.1 then some (m + 2 ^ k.1) else none
  else none

/-- Characterization of `partnerMask m = some u` without unfolding `partnerMask`. -/
theorem partnerMask_eq_some_iff {m u : ℕ} :
    partnerMask m = some u ↔
      ∃ hs : stageOf m < 21,
        m.testBit (colexIdx ⟨stageOf m, hs⟩).1 = false ∧
        u = m + 2 ^ (colexIdx ⟨stageOf m, hs⟩).1 := by
  unfold partnerMask
  dsimp only
  constructor
  · intro h
    by_cases hs : stageOf m < 21
    · rw [dite_eq_left hs] at h
      by_cases hbit : m.testBit (colexIdx ⟨stageOf m, hs⟩).1 = false
      · simp only [hbit, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
        exact ⟨hs, hbit, h.symm⟩
      · have htrue : m.testBit (colexIdx ⟨stageOf m, hs⟩).1 = true := by
          cases hb : m.testBit (colexIdx ⟨stageOf m, hs⟩).1 <;> simp_all
        simp [htrue] at h
    · rw [dite_eq_right hs] at h
      cases h
  · rintro ⟨hs, hbit, rfl⟩
    simp only [hs, ↓reduceDIte, hbit, Bool.not_false, ↓reduceIte]

private def stageCertOk : Bool :=
  allFaces231.all fun m ↦
    let s := stageOf m
    let vm := vmask m
    let ok1 := decide (s ≤ 21) && (if hs : s < 21 then
        let k := colexIdx ⟨s, hs⟩
        let m' := m ^^^ (1 <<< k.1)
        canToggle m vm k && (stageOf m' == s)
      else true)
    let ok2 := (List.finRange 21).all fun t ↦
      if t.1 < s then
        let k := colexIdx t
        let m' := m ^^^ (1 <<< k.1)
        !canToggle m vm k || decide (stageOf m' < t.1)
      else true
    ok1 && ok2

private theorem stageCertOk_eq_true : stageCertOk = true := by decide +kernel

private theorem stageOf_le_21 {m : ℕ} (hm : m ∈ allFaces231) : stageOf m ≤ 21 := by
  have h := List.all_eq_true.mp stageCertOk_eq_true m hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

private theorem stageOf_partner {m : ℕ} (hm : m ∈ allFaces231) (hs : stageOf m < 21) :
    let k := colexIdx ⟨stageOf m, hs⟩
    canToggle m (vmask m) k = true ∧ stageOf (m ^^^ (1 <<< k.1)) = stageOf m := by
  have h := List.all_eq_true.mp stageCertOk_eq_true m hm
  simp only [Bool.and_eq_true, hs, ↓reduceDIte, beq_iff_eq] at h
  exact h.1.2

private theorem stageOf_earlier {m : ℕ} (hm : m ∈ allFaces231) {t : Fin 21} (ht : t.1 < stageOf m) :
    let k := colexIdx t
    canToggle m (vmask m) k = false ∨ stageOf (m ^^^ (1 <<< k.1)) < t.1 := by
  have h := List.all_eq_true.mp stageCertOk_eq_true m hm
  simp only [Bool.and_eq_true] at h
  have h2 := List.all_eq_true.mp h.2 t (List.mem_finRange t)
  simp only [ht, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
  exact h2

/-- If `m ∈ allFaces231` has a `V_K7`-partner `some u`, then the stage edge is vertex-disjoint
from `m`. -/
theorem vmask_and_partner_eq_zero {m u : ℕ} (hm : m ∈ allFaces231)
    (hpm : partnerMask m = some u) :
    ∃ hs : stageOf m < 21,
      m.testBit (colexIdx ⟨stageOf m, hs⟩).1 = false ∧
      u = m + 2 ^ (colexIdx ⟨stageOf m, hs⟩).1 ∧
      (vmask m &&& edgeVertMask (colexIdx ⟨stageOf m, hs⟩) == 0) = true := by
  obtain ⟨hs, hbit, hu⟩ := partnerMask_eq_some_iff.mp hpm
  have hpart := stageOf_partner hm hs
  refine ⟨hs, hbit, hu, ?_⟩
  simpa [canToggle, hbit] using hpart.1

private theorem sequentialPivot_take_spec (n : ℕ) (hn : n ≤ 21) :
    (∀ γ : Face K7MatchingComplex,
      K7MatchingComplex.IsFieldCritical
        (K7MatchingComplex.sequentialPivot (colexK7Edges.take n)) γ ↔
          n ≤ stageOf (faceMask γ.1)) ∧
    (∀ p : K7MatchingComplex.FacePair,
      p ∈ K7MatchingComplex.sequentialPivot (colexK7Edges.take n) ↔
        ∃ (t : Fin 21), t.1 < n ∧ stageOf (faceMask p.1.1) = t.1 ∧
          (faceMask p.1.1).testBit (colexIdx t).1 = false ∧
          faceMask p.2.1 = faceMask p.1.1 + 2 ^ (colexIdx t).1) := by
  induction n with
  | zero =>
    constructor
    · intro γ; simp
    · intro p; simp [AbstractSimplicialComplex.sequentialPivot_nil]
  | succ s ih =>
    obtain ⟨ihCrit, ihMem⟩ := ih (Nat.le_of_succ_le hn)
    have hslt : s < 21 := by omega
    let t : Fin 21 := ⟨s, hslt⟩
    let k : Fin 21 := colexIdx t
    have hlen : s < colexK7Edges.length := by rw [colexK7Edges_length]; exact hslt
    have hget : colexK7Edges[s]'hlen = fin21EquivK7Edge k :=
      colexK7Edges_getElem hslt hlen
    have htake : K7MatchingComplex.sequentialPivot (colexK7Edges.take (s + 1)) =
        K7MatchingComplex.pivotStep (K7MatchingComplex.sequentialPivot (colexK7Edges.take s))
          (fin21EquivK7Edge k) := by
      rw [K7MatchingComplex.sequentialPivot_take_succ colexK7Edges hlen, hget]
    constructor
    · intro γ
      rw [htake, K7MatchingComplex.isCritical_pivotStep_insert_iff, ihCrit]
      have hγm : faceMask γ.1 ∈ allFaces231 := mem_k7Matching_iff.mp γ.2
      constructor
      · rintro ⟨hle, hnotins, hnoter⟩
        by_contra hlt
        have hseq : stageOf (faceMask γ.1) = s := by omega
        have hpart := stageOf_partner hγm (by omega)
        have hfin : (⟨stageOf (faceMask γ.1), by omega⟩ : Fin 21) = t := Fin.ext hseq
        have hcan : canToggle (faceMask γ.1) (vmask (faceMask γ.1)) k = true := by
          simpa [k, hfin] using hpart.1
        have hst' : stageOf (faceMask γ.1 ^^^ (1 <<< k.1)) = s := by
          have := hpart.2
          rw [hfin] at this
          exact this.trans hseq
        by_cases hmem : fin21EquivK7Edge k ∈ γ.1
        · have hbit : (faceMask γ.1).testBit k.1 = true := by
            rw [testBit_faceMask]; exact decide_eq_true hmem
          have hne : (faceMask γ.1 != (1 <<< k.1)) = true := by
            simpa [canToggle, hbit] using hcan
          have herK : γ.1.erase (fin21EquivK7Edge k) ∈ K7MatchingComplex :=
            (erase_mem_k7Matching_iff hmem).mpr hne
          have hmask : faceMask (γ.1.erase (fin21EquivK7Edge k)) =
              faceMask γ.1 ^^^ (1 <<< k.1) := by
            have h1 := faceMask_erase hmem
            have h2 := xor_two_pow_add_eq hbit
            omega
          have hcritα : K7MatchingComplex.IsFieldCritical
              (K7MatchingComplex.sequentialPivot (colexK7Edges.take s))
              ⟨γ.1.erase (fin21EquivK7Edge k), herK⟩ := by
            rw [ihCrit, hmask]; omega
          exact hnoter hmem herK hcritα
        · have hbit : (faceMask γ.1).testBit k.1 = false := by
            rw [testBit_faceMask]; exact decide_eq_false hmem
          have hand : (vmask (faceMask γ.1) &&& edgeVertMask k == 0) = true := by
            simpa [canToggle, hbit] using hcan
          have hinsK : insert (fin21EquivK7Edge k) γ.1 ∈ K7MatchingComplex :=
            (insert_mem_k7Matching_iff hmem).mpr hand
          have hmask : faceMask (insert (fin21EquivK7Edge k) γ.1) =
              faceMask γ.1 ^^^ (1 <<< k.1) := by
            rw [faceMask_insert hmem, xor_two_pow_eq_add hbit]
          have hcritβ : K7MatchingComplex.IsFieldCritical
              (K7MatchingComplex.sequentialPivot (colexK7Edges.take s))
              ⟨insert (fin21EquivK7Edge k) γ.1, hinsK⟩ := by
            rw [ihCrit, hmask]; omega
          exact hnotins hmem hinsK hcritβ
      · intro hge
        have htlt : t.1 < stageOf (faceMask γ.1) := by exact hge
        refine ⟨Nat.le_of_succ_le hge, fun hmem hinsK hcritβ ↦ ?_, fun hmem herK hcritα ↦ ?_⟩
        · have hbit : (faceMask γ.1).testBit k.1 = false := by
            rw [testBit_faceMask]; exact decide_eq_false hmem
          have hcan : canToggle (faceMask γ.1) (vmask (faceMask γ.1)) k = true := by
            simpa [canToggle, hbit] using (insert_mem_k7Matching_iff hmem).mp hinsK
          have hst' := (stageOf_earlier hγm htlt).resolve_left (by simp [k, hcan])
          have hmask : faceMask (insert (fin21EquivK7Edge k) γ.1) =
              faceMask γ.1 ^^^ (1 <<< k.1) := by
            rw [faceMask_insert hmem, xor_two_pow_eq_add hbit]
          have hleβ := (ihCrit ⟨insert (fin21EquivK7Edge k) γ.1, hinsK⟩).mp hcritβ
          rw [hmask] at hleβ; exact absurd hleβ (not_le_of_gt hst')
        · have hbit : (faceMask γ.1).testBit k.1 = true := by
            rw [testBit_faceMask]; exact decide_eq_true hmem
          have hcan : canToggle (faceMask γ.1) (vmask (faceMask γ.1)) k = true := by
            simpa [canToggle, hbit] using (erase_mem_k7Matching_iff hmem).mp herK
          have hst' := (stageOf_earlier hγm htlt).resolve_left (by simp [k, hcan])
          have hmask : faceMask (γ.1.erase (fin21EquivK7Edge k)) =
              faceMask γ.1 ^^^ (1 <<< k.1) := by
            have h1 := faceMask_erase hmem
            have h2 := xor_two_pow_add_eq hbit
            omega
          have hleα := (ihCrit ⟨γ.1.erase (fin21EquivK7Edge k), herK⟩).mp hcritα
          rw [hmask] at hleα; exact absurd hleα (not_le_of_gt hst')
    · intro p
      rw [htake, K7MatchingComplex.mem_pivotStep_iff, ihMem,
        K7MatchingComplex.mem_pivotPairs_insert_iff, ihCrit, ihCrit]
      have h1m : faceMask p.1.1 ∈ allFaces231 := mem_k7Matching_iff.mp p.1.2
      constructor
      · rintro (⟨r, hr, hst, hbit, hadd⟩ | ⟨hnotmem, hins, hle1, hle2⟩)
        · exact ⟨r, Nat.lt_succ_of_lt hr, hst, hbit, hadd⟩
        · have hbit : (faceMask p.1.1).testBit k.1 = false := by
            rw [testBit_faceMask]; exact decide_eq_false hnotmem
          have hadd : faceMask p.2.1 = faceMask p.1.1 + 2 ^ k.1 := by
            rw [hins, faceMask_insert hnotmem]
          have hst1 : stageOf (faceMask p.1.1) = s := by
            by_contra hne
            have hgt : t.1 < stageOf (faceMask p.1.1) := by change s < _; omega
            have hcan : canToggle (faceMask p.1.1) (vmask (faceMask p.1.1)) k = true := by
              have hinsK : insert (fin21EquivK7Edge k) p.1.1 ∈ K7MatchingComplex := hins ▸ p.2.2
              simpa [canToggle, hbit] using (insert_mem_k7Matching_iff hnotmem).mp hinsK
            have hst2 := (stageOf_earlier h1m hgt).resolve_left (by simp [k, hcan])
            have hxor : faceMask p.1.1 ^^^ (1 <<< k.1) = faceMask p.2.1 := by
              rw [xor_two_pow_eq_add hbit, hadd]
            rw [hxor] at hst2; exact absurd hle2 (not_le_of_gt hst2)
          exact ⟨t, Nat.lt_succ_self s, hst1, hbit, hadd⟩
      · rintro ⟨r, hr, hst, hbit, hadd⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · exact Or.inl ⟨r, hlt, hst, hbit, hadd⟩
        · right
          have hrt : r = t := Fin.ext heq
          subst hrt
          have hnotmem : fin21EquivK7Edge k ∉ p.1.1 := by
            intro hm
            have htrue : (faceMask p.1.1).testBit k.1 = true := by
              rw [testBit_faceMask]; exact decide_eq_true hm
            exact Bool.false_ne_true (hbit.symm.trans htrue)
          have hins : p.2.1 = insert (fin21EquivK7Edge k) p.1.1 := by
            apply faceMask_injective; rw [faceMask_insert hnotmem, hadd]
          have hpart := stageOf_partner h1m (by omega)
          have hfin : (⟨stageOf (faceMask p.1.1), by omega⟩ : Fin 21) = t := Fin.ext hst
          have hxor : faceMask p.1.1 ^^^ (1 <<< k.1) = faceMask p.2.1 := by
            rw [xor_two_pow_eq_add hbit, hadd]
          have hst2 : stageOf (faceMask p.2.1) = s := by
            have := hpart.2
            rw [hfin] at this
            rw [← hxor]
            exact this.trans hst
          exact ⟨hnotmem, hins, le_of_eq hst.symm, le_of_eq hst2.symm⟩

/-- Exact bitmask characterization of `V_K7`-critical faces. -/
theorem isCritical_V_K7_iff {γ : Face K7MatchingComplex} :
    K7MatchingComplex.IsFieldCritical V_K7 γ ↔ stageOf (faceMask γ.1) = 21 := by
  have htake : colexK7Edges.take 21 = colexK7Edges :=
    List.take_of_length_le colexK7Edges_length.le
  have hspec := (sequentialPivot_take_spec 21 (le_refl 21)).1 γ
  rw [htake, ← V_K7_def] at hspec
  have hle := stageOf_le_21 (mem_k7Matching_iff.mp γ.2)
  rw [hspec]
  omega

/-- Exact bitmask characterization of membership in `V_K7`. -/
theorem mem_V_K7_iff {p : K7MatchingComplex.FacePair} :
    p ∈ V_K7 ↔ partnerMask (faceMask p.1.1) = some (faceMask p.2.1) := by
  have htake : colexK7Edges.take 21 = colexK7Edges :=
    List.take_of_length_le colexK7Edges_length.le
  have hspec := (sequentialPivot_take_spec 21 (le_refl 21)).2 p
  rw [htake, ← V_K7_def] at hspec
  rw [hspec, partnerMask_eq_some_iff]
  constructor
  · rintro ⟨t, _, hst, hbit, hadd⟩
    have hlt : stageOf (faceMask p.1.1) < 21 := hst ▸ t.2
    have hfin : (⟨stageOf (faceMask p.1.1), hlt⟩ : Fin 21) = t := Fin.ext hst
    exact ⟨hlt, by rwa [hfin], by rwa [hfin]⟩
  · rintro ⟨hlt, hbit, hadd⟩
    exact ⟨⟨stageOf (faceMask p.1.1), hlt⟩, hlt, rfl, hbit, hadd⟩

/-! ### 3. Critical cells of `V_K7`: `(1, 4, 24)` in dimensions `0, 1, 2` -/

private def maskCard (m : ℕ) : ℕ :=
  ((List.finRange 21).filter fun k ↦ m.testBit k.1).length

private theorem card_eq_maskCard (σ : Finset K7Edge) : σ.card = maskCard (faceMask σ) := by
  have hcard : σ.card = (Finset.univ.filter fun k : Fin 21 ↦ (faceMask σ).testBit k.1).card := by
    conv_lhs => rw [← maskToFinset_faceMask σ]
    exact card_maskToFinset (faceMask σ)
  rw [hcard, maskCard, ← List.toFinset_card_of_nodup ((List.nodup_finRange 21).filter _)]
  congr 1; ext k; simp

/-- Bitmask of the unique `V_K7`-critical `0`-cell `{(0, 1)}`. -/
@[expose] def crit0Mask : Fin 1 → ℕ := ![1]

/-- Bitmasks of the four `V_K7`-critical `1`-cells `σ_1, σ_2, σ_3, σ_4` in Table 1 order. -/
@[expose] def crit1Mask : Fin 4 → ℕ :=
  ![2 ^ 1 + 2 ^ 16, 2 ^ 1 + 2 ^ 18, 2 ^ 6 + 2 ^ 16, 2 ^ 6 + 2 ^ 18]

/-- Bitmasks of the twenty-four `V_K7`-critical `2`-cells `η_1, ..., η_{24}` in Table 1 order. -/
@[expose] def crit2Mask : Fin 24 → ℕ :=
  ![2 ^ 3 + 2 ^ 14 + 2 ^ 16,  2 ^ 3 + 2 ^ 10 + 2 ^ 16,
    2 ^ 5 + 2 ^ 8  + 2 ^ 16,  2 ^ 4 + 2 ^ 8  + 2 ^ 17,
    2 ^ 3 + 2 ^ 13 + 2 ^ 17,  2 ^ 3 + 2 ^ 9  + 2 ^ 17,
    2 ^ 8 + 2 ^ 14 + 2 ^ 16,  2 ^ 4 + 2 ^ 10 + 2 ^ 15,
    2 ^ 4 + 2 ^ 14 + 2 ^ 15,  2 ^ 3 + 2 ^ 10 + 2 ^ 13,
    2 ^ 5 + 2 ^ 8  + 2 ^ 13,  2 ^ 4 + 2 ^ 8  + 2 ^ 14,
    2 ^ 3 + 2 ^ 9  + 2 ^ 14,  2 ^ 5 + 2 ^ 12 + 2 ^ 16,
    2 ^ 5 + 2 ^ 9  + 2 ^ 12,  2 ^ 4 + 2 ^ 10 + 2 ^ 12,
    2 ^ 5 + 2 ^ 13 + 2 ^ 15,  2 ^ 5 + 2 ^ 9  + 2 ^ 15,
    2 ^ 10 + 2 ^ 12 + 2 ^ 16, 2 ^ 9 + 2 ^ 12 + 2 ^ 17,
    2 ^ 4 + 2 ^ 12 + 2 ^ 17,  2 ^ 8 + 2 ^ 13 + 2 ^ 17,
    2 ^ 10 + 2 ^ 13 + 2 ^ 15, 2 ^ 9 + 2 ^ 14 + 2 ^ 15]

private theorem crit0Mask_spec :
    (∀ i : Fin 1, crit0Mask i ∈ allFaces231 ∧ stageOf (crit0Mask i) = 21 ∧
      maskCard (crit0Mask i) = 1) ∧
    (∀ m ∈ allFaces231, stageOf m = 21 → maskCard m = 1 → ∃ i : Fin 1, crit0Mask i = m) ∧
    Function.Injective crit0Mask := by decide +kernel

private theorem crit1Mask_spec :
    (∀ i : Fin 4, crit1Mask i ∈ allFaces231 ∧ stageOf (crit1Mask i) = 21 ∧
      maskCard (crit1Mask i) = 2) ∧
    (∀ m ∈ allFaces231, stageOf m = 21 → maskCard m = 2 → ∃ i : Fin 4, crit1Mask i = m) ∧
    Function.Injective crit1Mask := by decide +kernel

private theorem crit2Mask_spec :
    (∀ i : Fin 24, crit2Mask i ∈ allFaces231 ∧ stageOf (crit2Mask i) = 21 ∧
      maskCard (crit2Mask i) = 3) ∧
    (∀ m ∈ allFaces231, stageOf m = 21 → maskCard m = 3 → ∃ i : Fin 24, crit2Mask i = m) ∧
    Function.Injective crit2Mask := by decide +kernel

private noncomputable def mkCritEquiv {N q : ℕ} (f : Fin N → ℕ)
    (hmem : ∀ i, f i ∈ allFaces231 ∧ stageOf (f i) = 21 ∧ maskCard (f i) = q + 1)
    (hsurj : ∀ m ∈ allFaces231, stageOf m = 21 → maskCard m = q + 1 → ∃ i, f i = m)
    (hinj : Function.Injective f) :
    Fin N ≃ K7MatchingComplex.FieldCriticalCell V_K7 q := by
  let toCell : Fin N → K7MatchingComplex.FieldCriticalCell V_K7 q := fun i ↦
    have hlt : f i < 2 ^ 21 := allFaces231_lt (f i) (hmem i).1
    have hfm : faceMask (maskToFinset (f i)) = f i := faceMask_maskToFinset hlt
    have hK : maskToFinset (f i) ∈ K7MatchingComplex :=
      mem_k7Matching_iff.mpr (hfm.symm ▸ (hmem i).1)
    ⟨⟨⟨maskToFinset (f i), hK⟩, by rw [card_eq_maskCard, hfm]; exact (hmem i).2.2⟩,
      isCritical_V_K7_iff.mpr (hfm.symm ▸ (hmem i).2.1)⟩
  refine Equiv.ofBijective toCell ⟨fun i j h ↦ ?_, fun c ↦ ?_⟩
  · have hm : faceMask (toCell i).1.1.1 = faceMask (toCell j).1.1.1 :=
      congrArg (fun x ↦ faceMask x.1.1.1) h
    have hi := faceMask_maskToFinset (allFaces231_lt (f i) (hmem i).1)
    have hj := faceMask_maskToFinset (allFaces231_lt (f j) (hmem j).1)
    exact hinj (hi.symm.trans (hm.trans hj))
  · have hmc : faceMask c.1.1.1 ∈ allFaces231 := mem_k7Matching_iff.mp c.1.1.2
    have hst : stageOf (faceMask c.1.1.1) = 21 := isCritical_V_K7_iff.mp c.2
    have hcd : maskCard (faceMask c.1.1.1) = q + 1 := (card_eq_maskCard c.1.1.1).symm.trans c.1.2
    obtain ⟨i, hi⟩ := hsurj _ hmc hst hcd
    refine ⟨i, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
    apply faceMask_injective
    exact (faceMask_maskToFinset (allFaces231_lt (f i) (hmem i).1)).trans hi

/-- The unique `V_K7`-critical `0`-cell `{(0, 1)}`. -/
noncomputable def crit0_V_K7 : Fin 1 ≃ K7MatchingComplex.FieldCriticalCell V_K7 0 :=
  mkCritEquiv crit0Mask crit0Mask_spec.1 crit0Mask_spec.2.1 crit0Mask_spec.2.2

/-- The four `V_K7`-critical `1`-cells `σ_1, σ_2, σ_3, σ_4` in Table 1 order. -/
noncomputable def crit1_V_K7 : Fin 4 ≃ K7MatchingComplex.FieldCriticalCell V_K7 1 :=
  mkCritEquiv crit1Mask crit1Mask_spec.1 crit1Mask_spec.2.1 crit1Mask_spec.2.2

/-- The twenty-four `V_K7`-critical `2`-cells `η_1, ..., η_{24}` in Table 1 order. -/
noncomputable def crit2_V_K7 : Fin 24 ≃ K7MatchingComplex.FieldCriticalCell V_K7 2 :=
  mkCritEquiv crit2Mask crit2Mask_spec.1 crit2Mask_spec.2.1 crit2Mask_spec.2.2

/-- Bitmask of the `i`-th `V_K7`-critical `0`-cell. -/
theorem faceMask_crit0 (i : Fin 1) : faceMask (crit0_V_K7 i).1.1.1 = crit0Mask i :=
  faceMask_maskToFinset (allFaces231_lt _ (crit0Mask_spec.1 i).1)

/-- Bitmask of the `i`-th `V_K7`-critical `1`-cell. -/
theorem faceMask_crit1 (i : Fin 4) : faceMask (crit1_V_K7 i).1.1.1 = crit1Mask i :=
  faceMask_maskToFinset (allFaces231_lt _ (crit1Mask_spec.1 i).1)

/-- Bitmask of the `i`-th `V_K7`-critical `2`-cell. -/
theorem faceMask_crit2 (i : Fin 24) : faceMask (crit2_V_K7 i).1.1.1 = crit2Mask i :=
  faceMask_maskToFinset (allFaces231_lt _ (crit2Mask_spec.1 i).1)

/-- There are no `V_K7`-critical cells in dimension `q ≥ 3`. -/
theorem isEmpty_crit_ge3_V_K7 (q : ℕ) (hq : q ≥ 3) :
    IsEmpty (K7MatchingComplex.FieldCriticalCell V_K7 q) :=
  ⟨fun c ↦ by
    have hle := (card_le_three_of_mem_k7Matching c.1.1.2).2
    have hcard := c.1.2
    omega⟩

end Papers.arxiv_2502_06520
