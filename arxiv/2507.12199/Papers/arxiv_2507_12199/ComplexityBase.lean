module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.SubgraphIsomorphism
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2507_12199.Defs

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Papers.arxiv_2507_12199.UpperBounds

/-!
# Token Meeting Decision Languages and Quadratic Certificate Bounds

Defines `TMPDecisionInstance`, `encodeTMPDecision`, the four Token Meeting Problem (TMP) decision
languages (`ptmpLanguage`, `stmpLanguage`, `connectedPTMPLanguage`, `connectedSTMPLanguage`),
the zero-budget subgraph isomorphism characterization `zeroBudget_mem_iff_subgraphIso`, and
the unconditional `|V| ^ 2` certificate-size bounds `exists_solution_numSwaps_numSteps_le_sq`,
`minSteps_le_iff_exists_le_min`, and `minSwaps_le_iff_exists_le_min` from `arXiv:2507.12199v1`
under standard Lean axioms.

## Source correspondence

- PTMP/STMP decision problems and quadratic bounds (`content.tex` lines 609–619, 1279):
  `TMPDecisionInstance`, `ptmpLanguage`, `stmpLanguage`, `connectedPTMPLanguage`,
  `connectedSTMPLanguage`, `exists_solution_numSwaps_numSteps_le_sq`,
  `minSteps_le_iff_exists_le_min`, `minSwaps_le_iff_exists_le_min`.
- `lem:subgraph_isomorphism` (`content.tex` lines 1266–1276): `zeroBudget_mem_iff_subgraphIso`.
-/

public section

namespace Papers.arxiv_2507_12199

open Function SimpleGraph

/-! ### Section 1: Decision Carrier, Binary Budget Encoding, and Problem Languages -/

/-- Canonical carrier for PTMP and STMP decision instances `((H, A), k)`. -/
abbrev TMPDecisionInstance : Type := Computability.SubgraphIsoInstance × ℕ

/-- Finite-alphabet encoding of `((H, A), k) : TMPDecisionInstance` pairing
`Computability.encodeSubgraphIso (H, A)` with `Computability.encodeBinaryNat k`. -/
noncomputable def encodeTMPDecision : TMPDecisionInstance → List ((Bool ⊕ Bool) ⊕ Bool) :=
  Computability.encodeProdList Computability.encodeSubgraphIso Computability.encodeBinaryNat

theorem encodeTMPDecision_def (I : TMPDecisionInstance) :
    encodeTMPDecision I =
      Computability.encodeProdList
        Computability.encodeSubgraphIso Computability.encodeBinaryNat I := by rfl

@[simp, grind =]
theorem encodeTMPDecision_apply (J : Computability.SubgraphIsoInstance) (k : ℕ) :
    encodeTMPDecision (J, k) =
      (Computability.encodeSubgraphIso J).map Sum.inl ++
        (Computability.encodeBinaryNat k).map Sum.inr :=
  Computability.encodeProdList_apply _ _ J k

@[simp, grind =]
theorem length_encodeTMPDecision (I : TMPDecisionInstance) :
    (encodeTMPDecision I).length =
      I.1.1.1 * I.1.1.1 + I.1.2.1 * I.1.2.1 + (Computability.encodeBinaryNat I.2).length := by
  rcases I with ⟨J, k⟩; simp [encodeTMPDecision_apply]

/-- `encodeTMPDecision` is injective on `TMPDecisionInstance`. -/
theorem encodeTMPDecision_injective : Function.Injective encodeTMPDecision := by
  rintro ⟨J₁, k₁⟩ ⟨J₂, k₂⟩ h
  have hJ : Computability.encodeSubgraphIso J₁ = Computability.encodeSubgraphIso J₂ := by
    simpa [encodeTMPDecision_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getLeft?) h
  have hk : Computability.encodeBinaryNat k₁ = Computability.encodeBinaryNat k₂ := by
    simpa [encodeTMPDecision_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getRight?) h
  exact Prod.ext (Computability.encodeSubgraphIso_injective hJ)
    (Computability.encodeBinaryNat_injective hk)

/-- The Parallel Token Meeting Problem (PTMP) decision language. -/
def ptmpLanguage : Set TMPDecisionInstance :=
  {I | I.1.1.1 = I.1.2.1 ∧ minSteps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞)}

theorem ptmpLanguage_def :
    ptmpLanguage =
      {I : TMPDecisionInstance | I.1.1.1 = I.1.2.1 ∧ minSteps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞)} := by
  rfl

@[simp, grind =]
theorem mem_ptmpLanguage_iff {I : TMPDecisionInstance} :
    I ∈ ptmpLanguage ↔ I.1.1.1 = I.1.2.1 ∧ minSteps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞) := by rfl

/-- `I ∈ ptmpLanguage` holds if and only if `minSteps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞)`. -/
theorem mem_ptmpLanguage_iff_minSteps_le (I : TMPDecisionInstance) :
    I ∈ ptmpLanguage ↔ minSteps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞) := by
  refine ⟨fun h ↦ h.2, fun hle ↦ ⟨?_, hle⟩⟩
  obtain ⟨S⟩ := minSteps_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top I.2) hle)
  simpa using (Fintype.card_congr S.init).symm

/-- Existential solution characterization of `ptmpLanguage`. -/
theorem mem_ptmpLanguage_iff_exists_solution (I : TMPDecisionInstance) :
    I ∈ ptmpLanguage ↔ ∃ S : Solution I.1.1.2 I.1.2.2, S.numSteps ≤ I.2 := by
  rw [mem_ptmpLanguage_iff_minSteps_le]
  refine ⟨fun hle ↦ ?_, fun ⟨S, hS⟩ ↦ S.minSteps_le.trans (Nat.cast_le.mpr hS)⟩
  obtain ⟨S, hS⟩ := exists_solution_numSteps_eq_minSteps
    (minSteps_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top I.2) hle))
  exact ⟨S, Nat.cast_le.mp (hS ▸ hle)⟩

/-- The Sequential Token Meeting Problem (STMP) decision language. -/
def stmpLanguage : Set TMPDecisionInstance :=
  {I | I.1.1.1 = I.1.2.1 ∧ minSwaps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞)}

theorem stmpLanguage_def :
    stmpLanguage =
      {I : TMPDecisionInstance | I.1.1.1 = I.1.2.1 ∧ minSwaps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞)} := by
  rfl

@[simp, grind =]
theorem mem_stmpLanguage_iff {I : TMPDecisionInstance} :
    I ∈ stmpLanguage ↔ I.1.1.1 = I.1.2.1 ∧ minSwaps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞) := by rfl

/-- `I ∈ stmpLanguage` holds if and only if `minSwaps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞)`. -/
theorem mem_stmpLanguage_iff_minSwaps_le (I : TMPDecisionInstance) :
    I ∈ stmpLanguage ↔ minSwaps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞) := by
  refine ⟨fun h ↦ h.2, fun hle ↦ ⟨?_, hle⟩⟩
  obtain ⟨S⟩ := minSwaps_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top I.2) hle)
  simpa using (Fintype.card_congr S.init).symm

/-- Existential solution characterization of `stmpLanguage`. -/
theorem mem_stmpLanguage_iff_exists_solution (I : TMPDecisionInstance) :
    I ∈ stmpLanguage ↔ ∃ S : Solution I.1.1.2 I.1.2.2, S.numSwaps ≤ I.2 := by
  rw [mem_stmpLanguage_iff_minSwaps_le]
  refine ⟨fun hle ↦ ?_, fun ⟨S, hS⟩ ↦ S.minSwaps_le.trans (Nat.cast_le.mpr hS)⟩
  obtain ⟨S, hS⟩ := exists_solution_numSwaps_eq_minSwaps
    (minSwaps_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top I.2) hle))
  exact ⟨S, Nat.cast_le.mp (hS ▸ hle)⟩

/-- Connected-hardware PTMP decision language requiring equal order and connected `H`. -/
def connectedPTMPLanguage : Set TMPDecisionInstance :=
  {I | I.1.1.1 = I.1.2.1 ∧ I.1.1.2.Connected ∧ minSteps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞)}

theorem connectedPTMPLanguage_def :
    connectedPTMPLanguage =
      {I : TMPDecisionInstance |
        I.1.1.1 = I.1.2.1 ∧ I.1.1.2.Connected ∧ minSteps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞)} := by
  rfl

@[simp, grind =]
theorem mem_connectedPTMPLanguage_iff {I : TMPDecisionInstance} :
    I ∈ connectedPTMPLanguage ↔
      I.1.1.1 = I.1.2.1 ∧ I.1.1.2.Connected ∧ minSteps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞) := by rfl

/-- Connected-hardware STMP decision language requiring equal order and connected `H`. -/
def connectedSTMPLanguage : Set TMPDecisionInstance :=
  {I | I.1.1.1 = I.1.2.1 ∧ I.1.1.2.Connected ∧ minSwaps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞)}

theorem connectedSTMPLanguage_def :
    connectedSTMPLanguage =
      {I : TMPDecisionInstance |
        I.1.1.1 = I.1.2.1 ∧ I.1.1.2.Connected ∧ minSwaps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞)} := by
  rfl

@[simp, grind =]
theorem mem_connectedSTMPLanguage_iff {I : TMPDecisionInstance} :
    I ∈ connectedSTMPLanguage ↔
      I.1.1.1 = I.1.2.1 ∧ I.1.1.2.Connected ∧ minSwaps I.1.1.2 I.1.2.2 ≤ (I.2 : ℕ∞) := by rfl

/-- Zero-budget equivalence connecting `ptmpLanguage` and `stmpLanguage` to
`Computability.subgraphIsoLanguage` on equal-order instances. -/
theorem zeroBudget_mem_iff_subgraphIso (H A : SimpleGraph.FinGraph) (hcard : H.1 = A.1) :
    (((H, A), 0) ∈ ptmpLanguage ↔ (H, A) ∈ Computability.subgraphIsoLanguage) ∧
      (((H, A), 0) ∈ stmpLanguage ↔ (H, A) ∈ Computability.subgraphIsoLanguage) := by
  have hc : Fintype.card (Fin A.1) = Fintype.card (Fin H.1) := by simp [hcard]
  simp only [mem_ptmpLanguage_iff_minSteps_le, mem_stmpLanguage_iff_minSwaps_le, Nat.cast_zero,
    nonpos_iff_eq_zero, Computability.mem_subgraphIsoLanguage_iff]
  exact ⟨minSteps_eq_zero_iff_isContained H.2 A.2 hc, minSwaps_eq_zero_iff_isContained H.2 A.2 hc⟩

/-! ### Section 2: Polynomial Certificate Size Bound via Connected-Component Decomposition -/

section PolynomialCertificateBound

private theorem connectedComponentMk_matchingPerm {V : Type*} {H : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsMatchingSet H M) (v : V) :
    H.connectedComponentMk (matchingPerm M v) = H.connectedComponentMk v := by
  by_cases hv : ∃ w, s(v, w) ∈ M
  · obtain ⟨w, hvw⟩ := hv; rw [matchingPerm_apply_of_mem hM hvw]
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj (hM.adj_of_mem hvw)).symm
  · push Not at hv; rw [matchingPerm_apply_of_not_mem hM hv]

private theorem connectedComponentMk_stepBijection {V Q : Type*} {H : SimpleGraph V}
    (f₁ : Q ≃ V) {L : List (Finset (Sym2 V))} (hL : ∀ M ∈ L, IsMatchingSet H M) (t : ℕ) (q : Q) :
    H.connectedComponentMk (stepBijection f₁ L t q) = H.connectedComponentMk (f₁ q) := by
  induction L generalizing f₁ t with
  | nil => simp
  | cons M L' ih =>
    cases t with
    | zero => simp
    | succ t' =>
      rw [stepBijection_cons_succ,
        ih (f₁.trans (matchingPerm M)) (fun N hN ↦ hL N (List.mem_cons_of_mem _ hN)) t']
      exact connectedComponentMk_matchingPerm (hL M List.mem_cons_self) (f₁ q)

private theorem reachable_induce_of_walk {V : Type*} {H : SimpleGraph V} {P : V → Prop}
    (hclosed : ∀ ⦃x y : V⦄, H.Adj x y → P x → P y) {u w : V} (W : H.Walk u w)
    (hu : P u) (hw : P w) : (H.induce {x : V | P x}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  induction W with
  | nil => exact Reachable.rfl
  | cons hadj _ ih =>
    exact (Adj.reachable (G := H.induce {x : V | P x}) (u := ⟨_, hu⟩)
      (v := ⟨_, hclosed hadj hu⟩) hadj).trans (ih (hclosed hadj hu) hw)

private theorem connected_induce_component {V : Type*} (H : SimpleGraph V)
    (c : H.ConnectedComponent) :
    (H.induce {v : V | H.connectedComponentMk v = c}).Connected := by
  obtain ⟨v₀, hv₀⟩ := Quot.exists_rep c
  have _ : Nonempty {v : V | H.connectedComponentMk v = c} := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨fun u w ↦ ?_⟩
  obtain ⟨W⟩ := ConnectedComponent.eq.mp (u.2.trans w.2.symm)
  exact reachable_induce_of_walk
    (fun _ _ hadj hx ↦ (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hx)
    W u.2 w.2

private theorem isMatchingSet_liftSubtype {V : Type*} {H : SimpleGraph V} {P : V → Prop}
    {M' : Finset (Sym2 {x : V // P x})} (hM' : IsMatchingSet (H.induce {x : V | P x}) M') :
    IsMatchingSet H (M'.map (Embedding.subtype P).sym2Map) := by
  rw [isMatchingSet_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ ?_⟩
  · rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with | _ a b => exact H.mem_edgeSet.mpr (hM'.adj_of_mem he')
  · rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
    simp only [Embedding.sym2Map_apply, Sym2.mem_map, Embedding.coe_subtype] at hv₁ hv₂
    obtain ⟨u₁, hu₁, rfl⟩ := hv₁; obtain ⟨u₂, hu₂, hu_eq⟩ := hv₂
    exact hM'.disjoint_of_ne ha₁ ha₂ (fun h ↦ hne (congrArg _ h)) hu₁ (Subtype.ext hu_eq ▸ hu₂)

private theorem matchingPerm_liftSubtype_of_mem {V : Type*} {H : SimpleGraph V} {P : V → Prop}
    {M' : Finset (Sym2 {x : V // P x})} (hM' : IsMatchingSet (H.induce {x : V | P x}) M')
    (x : {x : V // P x}) :
    matchingPerm (M'.map (Embedding.subtype P).sym2Map) x.1 = (matchingPerm M' x).1 := by
  have hM := isMatchingSet_liftSubtype hM'
  by_cases hex : ∃ y : {x : V // P x}, s(x, y) ∈ M'
  · obtain ⟨y, hxy⟩ := hex
    have hmap : s(x.1, y.1) ∈ M'.map (Embedding.subtype P).sym2Map :=
      (by simp [Embedding.sym2Map] : (Embedding.subtype P).sym2Map s(x, y) = s(x.1, y.1)) ▸
        Finset.mem_map_of_mem _ hxy
    rw [matchingPerm_apply_of_mem hM hmap, matchingPerm_apply_of_mem hM' hxy]
  · push Not at hex
    refine (matchingPerm_apply_of_not_mem hM fun w hmem ↦ ?_).trans
      (congrArg Subtype.val (matchingPerm_apply_of_not_mem hM' hex).symm)
    rcases Finset.mem_map.mp hmem with ⟨e', he', heq⟩
    induction e' using Sym2.ind with | _ a b =>
      have hp : (Embedding.subtype P).sym2Map s(a, b) = s(a.1, b.1) := by simp [Embedding.sym2Map]
      rcases Sym2.eq_iff.mp (hp ▸ heq) with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact hex b (Subtype.ext ha.symm ▸ he')
      · exact hex a (Subtype.ext hb.symm ▸ Sym2.eq_swap ▸ he')

private theorem stepBijection_liftSubtype_eq {V Q : Type*} {H : SimpleGraph V}
    {P : V → Prop} {R : Q → Prop} (f : Q ≃ V) (g : {q : Q // R q} ≃ {v : V // P v})
    (hfg : ∀ q : {q : Q // R q}, f q.1 = (g q).1) (L' : List (Finset (Sym2 {v : V // P v})))
    (hL' : ∀ M' ∈ L', IsMatchingSet (H.induce {v : V | P v}) M') (t : ℕ) (q : {q : Q // R q}) :
    stepBijection f (L'.map (Finset.map (Embedding.subtype P).sym2Map)) t q.1 =
      (stepBijection g L' t q).1 := by
  induction L' generalizing f g t with
  | nil => simp [hfg q]
  | cons M' S' ih =>
    cases t with
    | zero => simp [hfg q]
    | succ t' =>
      have hM' := hL' M' List.mem_cons_self
      simp only [List.map_cons, stepBijection_cons_succ]
      refine ih (f.trans (matchingPerm (M'.map (Embedding.subtype P).sym2Map)))
        (g.trans (matchingPerm M')) (fun r ↦ ?_) (fun N hN ↦ hL' N (List.mem_cons_of_mem _ hN)) t'
      simp only [Equiv.trans_apply]; rw [hfg r, matchingPerm_liftSubtype_of_mem hM' (g r)]

private theorem stepBijection_liftSubtype_other {V Q : Type*} {H : SimpleGraph V}
    {P : V → Prop} (f : Q ≃ V) (L' : List (Finset (Sym2 {v : V // P v})))
    (hL' : ∀ M' ∈ L', IsMatchingSet (H.induce {v : V | P v}) M') (t : ℕ) {q : Q}
    (hq : ¬ P (f q)) :
    stepBijection f (L'.map (Finset.map (Embedding.subtype P).sym2Map)) t q = f q := by
  induction L' generalizing f t with
  | nil => simp
  | cons M' S' ih =>
    cases t with
    | zero => simp
    | succ t' =>
      have hM' := hL' M' List.mem_cons_self
      have hf₂ : matchingPerm (M'.map (Embedding.subtype P).sym2Map) (f q) = f q := by
        refine matchingPerm_apply_of_not_mem (isMatchingSet_liftSubtype hM') fun w hmem ↦ ?_
        rcases Finset.mem_map.mp hmem with ⟨e', _, heq⟩
        have hmem' : f q ∈ (Embedding.subtype P).sym2Map e' := heq ▸ Sym2.mem_mk_left (f q) w
        simp only [Embedding.sym2Map_apply, Sym2.mem_map, Embedding.coe_subtype] at hmem'
        obtain ⟨u, _, hu_eq⟩ := hmem'; exact hq (hu_eq ▸ u.2)
      simp only [List.map_cons, stepBijection_cons_succ]
      rw [ih (f.trans (matchingPerm (M'.map (Embedding.subtype P).sym2Map)))
        (fun N hN ↦ hL' N (List.mem_cons_of_mem _ hN)) t' (by simpa [hf₂] using hq)]
      simpa using hf₂

/-- Every feasible finite TMP instance `(H, A)` (even when `H` is disconnected) admits a solution
using at most `|V| ^ 2` swaps and at most `|V| ^ 2` steps. -/
theorem exists_solution_numSwaps_numSteps_le_sq {V Q : Type*} [Fintype V]
    (H : SimpleGraph V) (A : SimpleGraph Q) (h : Nonempty (Solution H A)) :
    ∃ S : Solution H A,
      S.numSwaps ≤ Fintype.card V * Fintype.card V ∧
        S.numSteps ≤ Fintype.card V * Fintype.card V := by
  classical
  obtain ⟨S₀⟩ := h
  let _ : Fintype Q := Fintype.ofEquiv V S₀.init.symm
  let PComp (c : H.ConnectedComponent) : V → Prop := fun v ↦ H.connectedComponentMk v = c
  let RComp (c : H.ConnectedComponent) : Q → Prop :=
    fun q ↦ H.connectedComponentMk (S₀.init q) = c
  have hcard : ∀ c, Fintype.card {q : Q | RComp c q} = Fintype.card {v : V | PComp c v} :=
    fun c ↦ Fintype.card_congr
      { toFun := fun q ↦ ⟨S₀.init q.1, q.2⟩
        invFun := fun v ↦
          ⟨S₀.init.symm v.1, by simpa [RComp] using (S₀.init.apply_symm_apply v.1).symm ▸ v.2⟩
        left_inv := fun q ↦ Subtype.ext (S₀.init.symm_apply_apply q.1)
        right_inv := fun v ↦ Subtype.ext (S₀.init.apply_symm_apply v.1) }
  have hex : ∀ c, ∃ Sc : Solution (H.induce {v | PComp c v}) (A.induce {q | RComp c q}),
      Sc.numSwaps ≤ Fintype.card {v : V | PComp c v} * Fintype.card {v : V | PComp c v} ∧
        Sc.numSteps ≤ Fintype.card {v : V | PComp c v} * Fintype.card {v : V | PComp c v} :=
    fun c ↦ by
      obtain ⟨Sc, hsw, hst⟩ := exists_solution_quad_upper_bound
        (H.induce {v : V | PComp c v}) (A.induce {q : Q | RComp c q})
        (connected_induce_component H c) (hcard c)
      have hb : Fintype.card {v : V | PComp c v} - 2 ≤ Fintype.card {v : V | PComp c v} :=
        Nat.sub_le _ _
      have hle : (Fintype.card {v : V | PComp c v} - 2) ^ 2 ≤
          Fintype.card {v : V | PComp c v} * Fintype.card {v : V | PComp c v} := by
        simpa [sq] using Nat.mul_le_mul hb hb
      exact ⟨Sc, hsw.trans hle, hst.trans hle⟩
  choose Sc hSc using hex
  have hcast_a : ∀ {c₁ c₂} (_ : c₁ = c₂) (q : Q) (h₁ : RComp c₁ q) (h₂ : RComp c₂ q),
      ((Sc c₁).init ⟨q, h₁⟩).1 = ((Sc c₂).init ⟨q, h₂⟩).1 := fun hc _ _ _ ↦ by subst hc; rfl
  have hcast_s : ∀ {c₁ c₂} (_ : c₁ = c₂) (v : V) (h₁ : PComp c₁ v) (h₂ : PComp c₂ v),
      ((Sc c₁).init.symm ⟨v, h₁⟩).1 = ((Sc c₂).init.symm ⟨v, h₂⟩).1 := fun hc _ _ _ ↦ by
    subst hc; rfl
  let initAll : Q ≃ V :=
    { toFun := fun q ↦ ((Sc (H.connectedComponentMk (S₀.init q))).init ⟨q, rfl⟩).1
      invFun := fun v ↦ ((Sc (H.connectedComponentMk v)).init.symm ⟨v, rfl⟩).1
      left_inv := fun q ↦ by
        dsimp only; let x := (Sc (H.connectedComponentMk (S₀.init q))).init ⟨q, rfl⟩
        rw [hcast_s x.2 x.1 rfl x.2]; exact congrArg Subtype.val ((Sc _).init.symm_apply_apply _)
      right_inv := fun v ↦ by
        dsimp only; let y := (Sc (H.connectedComponentMk v)).init.symm ⟨v, rfl⟩
        rw [hcast_a y.2 y.1 rfl y.2]
        exact congrArg Subtype.val ((Sc _).init.apply_symm_apply _) }
  let liftC (c : H.ConnectedComponent) : List (Finset (Sym2 V)) :=
    (Sc c).matchings.map (Finset.map (Embedding.subtype (PComp c)).sym2Map)
  have hbuild : ∀ (s : Finset H.ConnectedComponent) (f : Q ≃ V),
      (∀ c ∈ s, ∀ q : {q : Q | RComp c q}, f q.1 = ((Sc c).init q).1) →
      ∃ L : List (Finset (Sym2 V)), (∀ M ∈ L, IsMatchingSet H M) ∧
        (L.map Finset.card).sum = ∑ c ∈ s, (Sc c).numSwaps ∧
        L.length = ∑ c ∈ s, (Sc c).numSteps ∧
        ∀ c ∈ s, ∀ ⦃p q : Q⦄, A.Adj p q → RComp c p →
          ∃ t ≤ L.length, H.Adj (stepBijection f L t p) (stepBijection f L t q) := by
    intro s; induction s using Finset.cons_induction with
    | empty =>
      exact fun _ _ ↦ ⟨[], by simp, by simp, by simp, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | cons c s' hc ih =>
      intro f hf
      let f' := stepBijection f (liftC c) (liftC c).length
      have hf' : ∀ c' ∈ s', ∀ q : {q : Q | RComp c' q}, f' q.1 = ((Sc c').init q).1 := by
        intro c' hc' q
        have hnot : ¬ PComp c (f q.1) := fun h0 ↦ hc
          ((((hf c' (Finset.mem_cons_of_mem hc') q ▸ ((Sc c').init q).2 : PComp c' (f q.1)).symm
            ).trans h0) ▸ hc')
        dsimp only [f', liftC]
        rw [stepBijection_liftSubtype_other (P := PComp c) f (Sc c).matchings (Sc c).isMatching _
          hnot]
        exact hf c' (Finset.mem_cons_of_mem hc') q
      obtain ⟨L', hL'_m, hL'_sw, hL'_st, hL'_adj⟩ := ih f' hf'
      refine ⟨liftC c ++ L', ?_, ?_, ?_, ?_⟩
      · intro M hM; rcases List.mem_append.mp hM with hMc | hM'
        · rcases List.mem_map.mp hMc with ⟨M₀, hM₀, rfl⟩
          exact isMatchingSet_liftSubtype ((Sc c).isMatching M₀ hM₀)
        · exact hL'_m M hM'
      · rw [List.map_append, List.sum_append, hL'_sw, Finset.sum_cons]; congr 1
        simp only [liftC, Solution.numSwaps_def, List.map_map, Function.comp_def, Finset.card_map]
        rfl
      · rw [List.length_append, hL'_st, Finset.sum_cons]; simp [liftC, Solution.numSteps_def]
      · intro c₁ hc₁ p q hpq hp_c
        rcases Finset.mem_cons.mp hc₁ with rfl | hc₁'
        · obtain ⟨t₀, _, hadj₀⟩ := S₀.adj_cond hpq
          have hq_c : RComp c₁ q := ((connectedComponentMk_stepBijection S₀.init S₀.isMatching t₀
            q).symm.trans (ConnectedComponent.connectedComponentMk_eq_of_adj hadj₀).symm).trans
            ((connectedComponentMk_stepBijection S₀.init S₀.isMatching t₀ p).trans hp_c)
          obtain ⟨t, ht, hadj⟩ := (Sc c₁).adj_cond (p := ⟨p, hp_c⟩) (q := ⟨q, hq_c⟩) hpq
          have ht_l : t ≤ (liftC c₁).length := by simpa [liftC] using ht
          refine ⟨t, by rw [List.length_append]; omega, ?_⟩
          rw [stepBijection_append_of_le f (liftC c₁) L' ht_l,
            stepBijection_liftSubtype_eq (P := PComp c₁) (R := RComp c₁) f (Sc c₁).init
              (hf c₁ (Finset.mem_cons_self _ _)) (Sc c₁).matchings (Sc c₁).isMatching t ⟨p, hp_c⟩,
            stepBijection_liftSubtype_eq (P := PComp c₁) (R := RComp c₁) f (Sc c₁).init
              (hf c₁ (Finset.mem_cons_self _ _)) (Sc c₁).matchings (Sc c₁).isMatching t ⟨q, hq_c⟩]
          exact hadj
        · obtain ⟨t', ht', hadj'⟩ := hL'_adj c₁ hc₁' hpq hp_c
          exact ⟨(liftC c).length + t',
            by rw [List.length_append]; exact Nat.add_le_add_left ht' _,
            by rwa [stepBijection_append_add f (liftC c) L' t']⟩
  obtain ⟨L, hL_m, hL_sw, hL_st, hL_adj⟩ :=
    hbuild Finset.univ initAll fun c _ q ↦ hcast_a q.2 q.1 rfl q.2
  have hsum : ∑ c : H.ConnectedComponent, Fintype.card {v : V | PComp c v} = Fintype.card V :=
    (Fintype.card_sigma.symm).trans (Fintype.card_congr (Equiv.sigmaFiberEquiv _))
  have hsq : ∑ c : H.ConnectedComponent,
      Fintype.card {v : V | PComp c v} * Fintype.card {v : V | PComp c v} ≤
      Fintype.card V * Fintype.card V := by
    rw [← hsum]
    refine Finset.induction_on Finset.univ (by simp) fun x s' hx ih ↦ ?_
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hexp : (Fintype.card {v : V | PComp x v} + ∑ i ∈ s', Fintype.card {v : V | PComp i v}) *
        (Fintype.card {v : V | PComp x v} + ∑ i ∈ s', Fintype.card {v : V | PComp i v}) =
        Fintype.card {v : V | PComp x v} * Fintype.card {v : V | PComp x v} +
        2 * Fintype.card {v : V | PComp x v} * (∑ i ∈ s', Fintype.card {v : V | PComp i v}) +
        (∑ i ∈ s', Fintype.card {v : V | PComp i v}) *
          (∑ i ∈ s', Fintype.card {v : V | PComp i v}) := by ring
    omega
  exact ⟨⟨initAll, L, hL_m, fun _ _ hpq ↦ hL_adj _ (Finset.mem_univ _) hpq rfl⟩,
    by rw [Solution.numSwaps_mk, hL_sw]; exact (Finset.sum_le_sum fun c _ ↦ (hSc c).1).trans hsq,
    by rw [Solution.numSteps_mk, hL_st]; exact (Finset.sum_le_sum fun c _ ↦ (hSc c).2).trans hsq⟩

/-- Truncated-budget characterization of `minSteps`. -/
theorem minSteps_le_iff_exists_le_min {V Q : Type*} [Fintype V]
    (H : SimpleGraph V) (A : SimpleGraph Q) (k : ℕ) :
    minSteps H A ≤ (k : ℕ∞) ↔
      ∃ S : Solution H A, S.numSteps ≤ min k (Fintype.card V * Fintype.card V) := by
  refine ⟨fun hle ↦ ?_,
    fun ⟨S, hS⟩ ↦ S.minSteps_le.trans (Nat.cast_le.mpr (hS.trans (min_le_left _ _)))⟩
  have hne := minSteps_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle)
  by_cases hk : k ≤ Fintype.card V * Fintype.card V
  · obtain ⟨S, hS⟩ := exists_solution_numSteps_eq_minSteps hne
    exact ⟨S, le_min (Nat.cast_le.mp (hS ▸ hle)) ((Nat.cast_le.mp (hS ▸ hle)).trans hk)⟩
  · obtain ⟨S, _, hst⟩ := exists_solution_numSwaps_numSteps_le_sq H A hne
    exact ⟨S, le_min (hst.trans (Nat.le_of_not_ge hk)) hst⟩

/-- Truncated-budget characterization of `minSwaps`. -/
theorem minSwaps_le_iff_exists_le_min {V Q : Type*} [Fintype V]
    (H : SimpleGraph V) (A : SimpleGraph Q) (k : ℕ) :
    minSwaps H A ≤ (k : ℕ∞) ↔
      ∃ S : Solution H A, S.numSwaps ≤ min k (Fintype.card V * Fintype.card V) := by
  refine ⟨fun hle ↦ ?_,
    fun ⟨S, hS⟩ ↦ S.minSwaps_le.trans (Nat.cast_le.mpr (hS.trans (min_le_left _ _)))⟩
  have hne := minSwaps_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle)
  by_cases hk : k ≤ Fintype.card V * Fintype.card V
  · obtain ⟨S, hS⟩ := exists_solution_numSwaps_eq_minSwaps hne
    exact ⟨S, le_min (Nat.cast_le.mp (hS ▸ hle)) ((Nat.cast_le.mp (hS ▸ hle)).trans hk)⟩
  · obtain ⟨S, hsw, _⟩ := exists_solution_numSwaps_numSteps_le_sq H A hne
    exact ⟨S, le_min (hsw.trans (Nat.le_of_not_ge hk)) hsw⟩

/-- Exact-step truncated-budget characterization of `minSteps`. -/
theorem minSteps_le_iff_exists_eq_min {n : ℕ} (H A : SimpleGraph (Fin n)) (k : ℕ) :
    minSteps H A ≤ (k : ℕ∞) ↔ ∃ S : Solution H A, S.numSteps = min k (n * n) := by
  rw [minSteps_le_iff_exists_le_min, Fintype.card_fin]
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S.padSteps (min k (n * n) - S.numSteps), ?_⟩, fun ⟨S, hS⟩ ↦ ⟨S, hS.le⟩⟩
  rw [Solution.numSteps_padSteps]; omega

/-- Exact-step truncated-budget characterization of `minSwaps`. -/
theorem minSwaps_le_iff_exists_eq_min {n : ℕ} (H A : SimpleGraph (Fin n)) (k : ℕ) :
    minSwaps H A ≤ (k : ℕ∞) ↔
      ∃ S : Solution H A, S.numSteps = min k (n * n) ∧ S.numSwaps ≤ min k (n * n) := by
  refine ⟨fun hle ↦ ?_,
    fun ⟨S, _, hsw⟩ ↦ S.minSwaps_le.trans (Nat.cast_le.mpr (hsw.trans (min_le_left _ _)))⟩
  have hne := minSwaps_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle)
  by_cases hk : k ≤ n * n
  · obtain ⟨S₀, hS₀⟩ := exists_solution_numSwaps_eq_minSwaps hne
    have hsw₀ : S₀.numSwaps ≤ k := Nat.cast_le.mp (hS₀ ▸ hle)
    let S₁ := S₀.dropEmpty
    have hst₁ : S₁.numSteps ≤ min k (n * n) := (min_eq_left hk).symm ▸
      S₀.numSteps_dropEmpty_le_numSwaps.trans (S₀.numSwaps_dropEmpty.symm ▸ hsw₀)
    exact ⟨S₁.padSteps (min k (n * n) - S₁.numSteps),
      by rw [Solution.numSteps_padSteps]; omega,
      by rw [Solution.numSwaps_padSteps, S₀.numSwaps_dropEmpty, min_eq_left hk]; exact hsw₀⟩
  · obtain ⟨S₀, hsw₀, hst₀⟩ := exists_solution_numSwaps_numSteps_le_sq H A hne
    rw [Fintype.card_fin] at hsw₀ hst₀
    exact ⟨S₀.padSteps (min k (n * n) - S₀.numSteps),
      by rw [Solution.numSteps_padSteps, min_eq_right (Nat.le_of_not_ge hk)]; omega,
      by rw [Solution.numSwaps_padSteps, min_eq_right (Nat.le_of_not_ge hk)]; exact hsw₀⟩

end PolynomialCertificateBound

private theorem getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

/-- Entry lookup formula for `SimpleGraph.encodeFinGraph`. -/
theorem encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]


end Papers.arxiv_2507_12199
