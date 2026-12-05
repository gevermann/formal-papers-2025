module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20802.Families
import Mathlib.Data.Finset.Interval

/-!
# Forward Colour-Refinement Cascade Engine and Cone Extension

This module builds the reusable forward Colour Refinement induction engine used to certify all
infinite families of long-refinement graphs in `arXiv:2510.20802` under standard Lean axioms:

* `CRStepState`: inductive single-split invariant tracking `colorPartition G r` and its newly split
  pieces `(A, B)`, with single-pivot transition lemma `CRStepState.next` (checking `degInto`
  against a single newly created piece `A` rather than the entire partition!).
* `LRTemplate.isLongRefinement_of_step_at_p`: once `colorPartition T.toGraph p` reaches the pair
  and singleton partition with split pair `(P_a, P_b)`, the remaining `n_P` rounds automatically
  split `P_0, ..., P_{n_P - 1}` one by one, proving `IsLongRefinement T.toGraph`.
* `coneGraph_isLongRefinement_of_degreeSet_two_three`: general degree-`2` cone theorem underlying
  **Observation 3.3** (`main.tex:515-521`).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

/-! ### `CRStepState` single-pivot forward step engine -/

section StepEngine

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Characterization of `IsLongRefinement` via `(colorPartition G i).card = i + 1`. -/
theorem isLongRefinement_iff_card_colorPartition :
    IsLongRefinement G ↔
      Nonempty V ∧ ∀ i < Fintype.card V, (colorPartition G i).card = i + 1 := by
  change PaperLib.SimpleGraph.IsLongRefinement G ↔ _
  rw [PaperLib.SimpleGraph.isLongRefinement_iff_blocks_ker]
  simp only [card_colorPartition_eq_blocks, crColor_eq_refinementColoring]

/-- Inductive forward Colour Refinement state at round `r ≥ 1`: every round `≤ r` has `i + 1` color
classes, and `π^r` was obtained from `π^{r-1}` by splitting `A ∪ B ∈ π^{r-1}` into disjoint
classes `A, B`. -/
structure CRStepState (G : SimpleGraph V) [G.LocallyFinite] (r : ℕ) (A B : Finset V) : Prop where
  hr_pos : 1 ≤ r
  card_le : ∀ i ≤ r, (colorPartition G i).card = i + 1
  mem_prev : A ∪ B ∈ colorPartition G (r - 1)
  disj : Disjoint A B
  partition_eq : colorPartition G r =
    insert A (insert B ((colorPartition G (r - 1)).erase (A ∪ B)))

/-- Swap the two newly created classes `(A, B)` of a `CRStepState`. -/
theorem CRStepState.symm {r : ℕ} {A B : Finset V} (h : CRStepState G r A B) :
    CRStepState G r B A where
  hr_pos := h.hr_pos
  card_le := h.card_le
  mem_prev := union_comm B A ▸ h.mem_prev
  disj := h.disj.symm
  partition_eq := by
    rw [union_comm B A, Finset.insert_comm]
    exact h.partition_eq

/-- If `CRStepState G (|V| - 1) A B` holds (`|V| ≥ 2`), then `IsLongRefinement G`. -/
theorem CRStepState.isLongRefinement {A B : Finset V} (hcard : 2 ≤ Fintype.card V)
    (h : CRStepState G (Fintype.card V - 1) A B) : IsLongRefinement G := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  exact isLongRefinement_iff_card_colorPartition.2 ⟨hne, fun i hi ↦ h.card_le i (by omega)⟩

/-- Round-`1` initialization of `CRStepState` from `degreeSet G = {d₁, d₂}` (`d₁ ≠ d₂`). -/
theorem CRStepState.of_degreeSet {d₁ d₂ : ℕ} (hdeg : degreeSet G = {d₁, d₂}) (hne : d₁ ≠ d₂) :
    let U₁ := univ.filter (fun v : V ↦ G.degree v = d₁)
    let U₂ := univ.filter (fun v : V ↦ G.degree v = d₂)
    CRStepState G 1 U₁ U₂ ∧ colorPartition G 1 = {U₁, U₂} := by
  intro U₁ U₂
  obtain ⟨v₁, hv₁⟩ := mem_degreeSet.1 (hdeg ▸ mem_insert_self d₁ {d₂})
  obtain ⟨v₂, hv₂⟩ := mem_degreeSet.1 (hdeg ▸ mem_insert_of_mem (mem_singleton_self d₂))
  have : Nonempty V := ⟨v₁⟩
  have hmem12 : ∀ v : V, G.degree v = d₁ ∨ G.degree v = d₂ := fun v ↦ by
    have hm : G.degree v ∈ ({d₁, d₂} : Finset ℕ) := hdeg ▸ mem_degreeSet.2 ⟨v, rfl⟩
    simpa using hm
  have hunion : U₁ ∪ U₂ = univ := by
    ext v; simp only [U₁, U₂, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact hmem12 v
  have hdisj : Disjoint U₁ U₂ := disjoint_left.2 fun v h1 h2 ↦
    hne (((mem_filter.1 h1).2).symm.trans (mem_filter.1 h2).2)
  have hcc1 : colorClass G 1 v₁ = U₁ := by
    rw [colorClass_one_eq_filter_degree, hv₁]
  have hcc2 : colorClass G 1 v₂ = U₂ := by
    rw [colorClass_one_eq_filter_degree, hv₂]
  have hπ1 : colorPartition G 1 = {U₁, U₂} := by
    ext C; simp only [mem_colorPartition_iff, mem_insert, mem_singleton]
    refine ⟨fun ⟨v, hv⟩ ↦ ?_, ?_⟩
    · rcases hmem12 v with h1 | h2
      · left; rw [← hv, colorClass_one_eq_filter_degree, h1]
      · right; rw [← hv, colorClass_one_eq_filter_degree, h2]
    · rintro (rfl | rfl)
      · exact ⟨v₁, hcc1⟩
      · exact ⟨v₂, hcc2⟩
  have hU_ne : U₁ ≠ U₂ := fun heq ↦ by
    have hv1U : v₁ ∈ U₂ := heq ▸ mem_filter.2 ⟨mem_univ v₁, hv₁⟩
    exact hne (hv₁.symm.trans (mem_filter.1 hv1U).2)
  have hπ0 : colorPartition G 0 = {univ} := colorPartition_zero
  refine ⟨⟨le_rfl, fun i hi ↦ ?_, by simp [hunion, hπ0], hdisj, ?_⟩, hπ1⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp [hπ0]
    · simp [hπ1, card_pair hU_ne]
  · simp [hunion, hπ0, hπ1]

/-- Single-pivot transition: to advance `CRStepState G r A₀ B₀` to `r + 1` splitting `C = A₁ ∪ B₁`,
it suffices to check `degInto G A₀` on `A₁`, `B₁`, and every `X ∈ π^r \ {C}`! -/
theorem CRStepState.next {r : ℕ} {A₀ B₀ C A₁ B₁ : Finset V} {dA dB : ℕ}
    (hs : CRStepState G r A₀ B₀) (hC : C ∈ colorPartition G r) (hCAB : C = A₁ ∪ B₁)
    (hd₁ : Disjoint A₁ B₁) (hA₁ : classDeg G A₁ A₀ = some dA)
    (hB₁ : classDeg G B₁ A₀ = some dB) (hd_ne : dA ≠ dB)
    (hbal : ∀ X ∈ colorPartition G r, X ≠ C → IsBalancedWrt G X A₀) :
    CRStepState G (r + 1) A₁ B₁ ∧
      colorPartition G (r + 1) = insert A₁ (insert B₁ ((colorPartition G r).erase C)) := by
  have hpiv : ∀ u v : V, crColor G r u = crColor G r v →
      (crColor G (r + 1) u = crColor G (r + 1) v ↔ degInto G A₀ u = degInto G A₀ v) := by
    intro u v huv
    rw [crColor_succ_eq_iff]
    have hA₀_mem : A₀ ∈ colorPartition G r := by rw [hs.partition_eq]; simp
    refine ⟨fun h ↦ h.2 A₀ hA₀_mem, fun hdegA ↦ ⟨huv, fun D hD ↦ ?_⟩⟩
    have hr_sub : (r - 1) + 1 = r := Nat.sub_add_cancel hs.hr_pos
    have hprev_all : ∀ E ∈ colorPartition G (r - 1), degInto G E u = degInto G E v :=
      ((crColor_succ_eq_iff (r - 1) u v).1 (hr_sub.symm ▸ huv)).2
    have hsum := hprev_all (A₀ ∪ B₀) hs.mem_prev
    rw [degInto_union hs.disj, degInto_union hs.disj] at hsum
    have hdegB : degInto G B₀ u = degInto G B₀ v := by omega
    rw [hs.partition_eq] at hD
    simp only [mem_insert, mem_erase] at hD
    rcases hD with rfl | rfl | ⟨_, hDm⟩
    · exact hdegA
    · exact hdegB
    · exact hprev_all D hDm
  obtain ⟨⟨uA, huA⟩, fA⟩ := classDeg_eq_some_iff.1 hA₁
  obtain ⟨⟨uB, huB⟩, fB⟩ := classDeg_eq_some_iff.1 hB₁
  have hccA : colorClass G (r + 1) uA = A₁ := by
    ext x; simp only [mem_colorClass]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hrx : crColor G r x = crColor G r uA :=
        SimpleGraph.refinementColoring_eq_of_le (Nat.le_succ r) hx
      have hxC : x ∈ A₁ ∪ B₁ := hCAB ▸ eq_colorClass_of_mem hC (hCAB ▸ mem_union_left _ huA) ▸
        mem_colorClass.2 hrx
      have hdx : degInto G A₀ x = dA := ((hpiv x uA hrx).1 hx).trans (fA uA huA)
      rcases mem_union.1 hxC with h1 | h2
      · exact h1
      · exact absurd ((fB x h2).symm.trans hdx) hd_ne.symm
    · have hrx : crColor G r x = crColor G r uA :=
        mem_colorClass.1 (eq_colorClass_of_mem hC (hCAB ▸ mem_union_left _ huA) ▸
          hCAB ▸ mem_union_left _ hx)
      exact (hpiv x uA hrx).2 ((fA x hx).trans (fA uA huA).symm)
  have hccB : colorClass G (r + 1) uB = B₁ := by
    ext x; simp only [mem_colorClass]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hrx : crColor G r x = crColor G r uB :=
        SimpleGraph.refinementColoring_eq_of_le (Nat.le_succ r) hx
      have hxC : x ∈ A₁ ∪ B₁ := hCAB ▸ eq_colorClass_of_mem hC (hCAB ▸ mem_union_right _ huB) ▸
        mem_colorClass.2 hrx
      have hdx : degInto G A₀ x = dB := ((hpiv x uB hrx).1 hx).trans (fB uB huB)
      rcases mem_union.1 hxC with h1 | h2
      · exact absurd ((fA x h1).symm.trans hdx) hd_ne
      · exact h2
    · have hrx : crColor G r x = crColor G r uB :=
        mem_colorClass.1 (eq_colorClass_of_mem hC (hCAB ▸ mem_union_right _ huB) ▸
          hCAB ▸ mem_union_right _ hx)
      exact (hpiv x uB hrx).2 ((fB x hx).trans (fB uB huB).symm)
  have hccX : ∀ X ∈ colorPartition G r, X ≠ C → ∀ x ∈ X, colorClass G (r + 1) x = X := by
    intro X hXm hXne x hx
    obtain ⟨_, dX, fdX⟩ := isBalancedWrt_iff.1 (hbal X hXm hXne)
    ext y; simp only [mem_colorClass]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hry : crColor G r y = crColor G r x :=
        SimpleGraph.refinementColoring_eq_of_le (Nat.le_succ r) hy
      exact eq_colorClass_of_mem hXm hx ▸ mem_colorClass.2 hry
    · have hry : crColor G r y = crColor G r x :=
        mem_colorClass.1 (eq_colorClass_of_mem hXm hx ▸ hy)
      exact (hpiv y x hry).2 ((fdX y hy).trans (fdX x hx).symm)
  have hπ_next : colorPartition G (r + 1) =
      insert A₁ (insert B₁ ((colorPartition G r).erase C)) := by
    ext D
    rw [mem_colorPartition_iff, mem_insert, mem_insert, mem_erase]
    constructor
    · rintro ⟨v, rfl⟩
      have hvC : colorClass G r v ∈ colorPartition G r := colorClass_mem_colorPartition r v
      by_cases heqC : colorClass G r v = C
      · have hvAB : v ∈ A₁ ∪ B₁ := hCAB ▸ heqC ▸ self_mem_colorClass r v
        rcases mem_union.1 hvAB with hvA | hvB
        · left
          rw [← hccA, colorClass_eq_iff]
          exact mem_colorClass.1 (hccA ▸ hvA)
        · right; left
          rw [← hccB, colorClass_eq_iff]
          exact mem_colorClass.1 (hccB ▸ hvB)
      · right; right
        have h1 := hccX (colorClass G r v) hvC heqC v (self_mem_colorClass r v)
        exact ⟨h1 ▸ heqC, h1 ▸ hvC⟩
    · rintro (rfl | rfl | ⟨hDC, hDm⟩)
      · exact ⟨uA, hccA⟩
      · exact ⟨uB, hccB⟩
      · obtain ⟨x, hx⟩ := nonempty_of_mem_colorPartition hDm
        exact ⟨x, hccX D hDm hDC x hx⟩
  have hAB_ne : A₁ ≠ B₁ := fun heq ↦ hd_ne ((fA uA huA).symm.trans (fB uA (heq ▸ huA)))
  have hA_not : A₁ ∉ (colorPartition G r).erase C := fun hm ↦ by
    obtain ⟨hne, hAm⟩ := mem_erase.1 hm
    exact disjoint_left.1 (disjoint_of_mem_colorPartition hAm hC hne) huA
      (hCAB ▸ mem_union_left _ huA)
  have hB_not : B₁ ∉ (colorPartition G r).erase C := fun hm ↦ by
    obtain ⟨hne, hBm⟩ := mem_erase.1 hm
    exact disjoint_left.1 (disjoint_of_mem_colorPartition hBm hC hne) huB
      (hCAB ▸ mem_union_right _ huB)
  have hcard_next : (colorPartition G (r + 1)).card = (r + 1) + 1 := by
    rw [hπ_next, card_insert_of_notMem (by simp [hAB_ne, hA_not]),
      card_insert_of_notMem hB_not, card_erase_of_mem hC, hs.card_le r le_rfl]
    have hcr := hs.card_le r le_rfl
    omega
  refine ⟨⟨by omega, fun i hi ↦ ?_, by simpa [Nat.add_sub_cancel, ← hCAB] using hC, hd₁, ?_⟩,
    hπ_next⟩
  · by_cases hir : i ≤ r
    · exact hs.card_le i hir
    · have : i = r + 1 := by omega
      exact this ▸ hcard_next
  · simpa [Nat.add_sub_cancel, ← hCAB] using hπ_next

end StepEngine

/-! ### Universal `LRTemplate` tail split theorem (`p → 2 * nP + nS - 1`) -/

section TemplateTail

/-- Singleton pair-vertex sets `{{(j, false)}, {(j, true)}}` produced when `P_j` splits. -/
@[expose] def LRTemplate.splitPairSets (T : LRTemplate) (j : ℕ) :
    Finset (Finset (LRVertex T)) :=
  if hj : j < T.nP then {{.inl (⟨j, hj⟩, false)}, {.inl (⟨j, hj⟩, true)}} else ∅

/-- Intermediate partition at round `p + m` (`0 ≤ m ≤ nP`) during the pair-splitting tail. -/
@[expose] def LRTemplate.tailPart (T : LRTemplate) (m : ℕ) :
    Finset (Finset (LRVertex T)) :=
  univ.image T.singSet ∪ (range m).biUnion T.splitPairSets ∪ (Ico m T.nP).image T.pSet

/-- Once `colorPartition T.toGraph p` (`p = nP + nS - 1`) equals the pair-and-singleton partition
with split pair `(P_a, P_b)`, the remaining `nP` rounds split `P_0, ..., P_{nP - 1}` into
singletons one by one, proving `IsLongRefinement T.toGraph`! -/
theorem LRTemplate.isLongRefinement_of_step_at_p (T : LRTemplate)
    (ha : 2 ≤ T.a) (hab : T.a < T.b) (hb : T.b < T.nP)
    (hp_step : CRStepState T.toGraph (T.nP + T.nS - 1) (T.pSet T.a) (T.pSet T.b))
    (hp_part : colorPartition T.toGraph (T.nP + T.nS - 1) =
      univ.image T.singSet ∪ (range T.nP).image T.pSet) :
    IsLongRefinement T.toGraph := by
  let p := T.nP + T.nS - 1
  have hnP4 : 4 ≤ T.nP := by omega
  have hp3 : 3 ≤ p := by dsimp [p]; omega
  have hbal_pa : ∀ j, 1 ≤ j → (hj : j < T.nP) →
      IsBalancedWrt T.toGraph (T.pSet j) (T.pSet T.a) := by
    intro j hj1 hj
    have ha_lt : T.a < T.nP := by omega
    refine isBalancedWrt_iff.2 ⟨T.pSet_nonempty hj,
      degInto T.toGraph (T.pSet T.a) (.inl (⟨j, hj⟩, false)), fun x hx ↦ ?_⟩
    obtain ⟨β, rfl⟩ := (T.mem_pSet_iff hj).1 hx
    simp only [LRTemplate.pSet_eq_dite, ha_lt, ↓reduceDIte]
    rw [T.degInto_pair_pair ha hab, T.degInto_pair_pair ha hab]
    have hj0 : (⟨j, hj⟩ : Fin T.nP).1 ≠ 0 := by simp; omega
    simp [hj0]
  have hbal_half : ∀ (m : ℕ) (hm : m < T.nP) (j : ℕ), m + 2 ≤ j → (hj : j < T.nP) →
      IsBalancedWrt T.toGraph (T.pSet j) {.inl (⟨m, hm⟩, false)} := by
    intro m hm j hmj hj
    refine isBalancedWrt_iff.2 ⟨T.pSet_nonempty hj,
      degInto T.toGraph {.inl (⟨m, hm⟩, false)} (.inl (⟨j, hj⟩, false)), fun x hx ↦ ?_⟩
    obtain ⟨β, rfl⟩ := (T.mem_pSet_iff hj).1 hx
    rw [degInto_singleton, degInto_singleton]
    simp only [T.toGraph_adj_iff ha hab, LRTemplate.adjBool_eq_match]
    have h1 : (⟨j, hj⟩ : Fin T.nP).1 ≠ m := by simp; omega
    have h2 : ¬ ((⟨j, hj⟩ : Fin T.nP).1 + 1 = m ∨ m + 1 = (⟨j, hj⟩ : Fin T.nP).1) := by
      simp; omega
    have h3 : (⟨j, hj⟩ : Fin T.nP).1 ≠ 0 := by simp; omega
    simp [h1, h2, h3]
  have hpSet_split : ∀ (m : ℕ) (hm : m < T.nP),
      T.pSet m = ({.inl (⟨m, hm⟩, false)} : Finset (LRVertex T)) ∪ {.inl (⟨m, hm⟩, true)} ∧
      Disjoint ({.inl (⟨m, hm⟩, false)} : Finset (LRVertex T)) {.inl (⟨m, hm⟩, true)} := by
    intro m hm
    refine ⟨?_, disjoint_singleton.2 fun h ↦
      Bool.false_ne_true (congrArg Prod.snd (Sum.inl.inj h))⟩
    simp only [LRTemplate.pSet_eq_dite, hm, ↓reduceDIte, LRTemplate.pairSet_eq_pair]
    rw [insert_eq]
  have htail_step : ∀ (m : ℕ) (hm : m < T.nP),
      insert ({.inl (⟨m, hm⟩, false)} : Finset (LRVertex T))
        (insert {.inl (⟨m, hm⟩, true)} ((T.tailPart m).erase (T.pSet m))) =
      T.tailPart (m + 1) := by
    intro m hm
    ext X
    simp only [LRTemplate.tailPart, mem_insert, mem_erase, mem_union, mem_image, mem_univ,
      true_and, mem_biUnion, mem_range, mem_Ico, LRTemplate.splitPairSets]
    constructor
    · rintro (rfl | rfl | ⟨hXne, (⟨s, rfl⟩ | ⟨k, hk, hXk⟩) | ⟨j, ⟨hmj, hj⟩, rfl⟩⟩)
      · exact Or.inl (Or.inr ⟨m, Nat.lt_succ_self m, by simp [hm]⟩)
      · exact Or.inl (Or.inr ⟨m, Nat.lt_succ_self m, by simp [hm]⟩)
      · exact Or.inl (Or.inl ⟨s, rfl⟩)
      · exact Or.inl (Or.inr ⟨k, Nat.lt_succ_of_lt hk, hXk⟩)
      · have hjm : j ≠ m := fun e ↦ hXne (e ▸ rfl)
        exact Or.inr ⟨j, ⟨by omega, hj⟩, rfl⟩
    · rintro ((⟨s, rfl⟩ | ⟨k, hk, hXk⟩) | ⟨j, ⟨hm1j, hj⟩, rfl⟩)
      · right; right; refine ⟨fun e ↦ ?_, Or.inl (Or.inl ⟨s, rfl⟩)⟩
        have hc := congrArg Finset.card e; rw [T.card_singSet, T.card_pSet hm] at hc; omega
      · by_cases hkm : k = m
        · subst hkm; simp only [hm, ↓reduceDIte, mem_insert, mem_singleton] at hXk
          rcases hXk with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · right; right; refine ⟨fun e ↦ ?_, Or.inl (Or.inr ⟨k, by omega, hXk⟩)⟩
          have hk_lt : k < T.nP := by omega
          simp only [hk_lt, ↓reduceDIte, mem_insert, mem_singleton] at hXk
          rcases hXk with rfl | rfl <;>
            (have hc := congrArg Finset.card e; rw [card_singleton, T.card_pSet hm] at hc; omega)
      · right; right; refine ⟨fun e ↦ ?_, Or.inr ⟨j, ⟨by omega, hj⟩, rfl⟩⟩
        have := T.pSet_inj hj hm e; omega
  have h0lt : 0 < T.nP := by omega
  have ha_lt : T.a < T.nP := by omega
  have hp0_eq : colorPartition T.toGraph p = T.tailPart 0 := by
    rw [hp_part]; simp [LRTemplate.tailPart]
  have hd0_f : classDeg T.toGraph {.inl (⟨0, h0lt⟩, false)} (T.pSet T.a) = some 2 := by
    rw [classDeg_singleton_left]; simp only [LRTemplate.pSet_eq_dite, ha_lt, ↓reduceDIte]
    rw [T.degInto_pair_pair ha hab]; simp [show 0 ≠ T.a by omega, show ¬ (1 = T.a) by omega]
  have hd0_t : classDeg T.toGraph {.inl (⟨0, h0lt⟩, true)} (T.pSet T.a) = some 0 := by
    rw [classDeg_singleton_left]; simp only [LRTemplate.pSet_eq_dite, ha_lt, ↓reduceDIte]
    rw [T.degInto_pair_pair ha hab]; simp [show 0 ≠ T.a by omega, show ¬ (1 = T.a) by omega]
  have hP0_mem : T.pSet 0 ∈ colorPartition T.toGraph p := by
    rw [hp_part]; exact mem_union_right _ (mem_image.2 ⟨0, mem_range.2 h0lt, rfl⟩)
  obtain ⟨hs1, hπ1⟩ := hp_step.next hP0_mem (hpSet_split 0 h0lt).1 (hpSet_split 0 h0lt).2
    hd0_f hd0_t (by decide) (fun X hX hXne ↦ by
      rw [hp_part] at hX
      simp only [mem_union, mem_image, mem_univ, true_and, mem_range] at hX
      rcases hX with ⟨s, rfl⟩ | ⟨j, hj, rfl⟩
      · exact isBalancedWrt_iff.2 ⟨singleton_nonempty _, _,
          fun u hu ↦ by rw [mem_singleton.1 hu]⟩
      · have hj1 : 1 ≤ j := by
          by_contra h0; have hje : j = 0 := by omega
          exact hXne (hje ▸ rfl)
        exact hbal_pa j hj1 hj)
  rw [hp0_eq, htail_step 0 h0lt] at hπ1
  have hind : ∀ (m : ℕ) (hm : m < T.nP),
      CRStepState T.toGraph (p + 1 + m)
        {.inl (⟨m, hm⟩, false)} {.inl (⟨m, hm⟩, true)} ∧
      colorPartition T.toGraph (p + 1 + m) = T.tailPart (m + 1) := by
    intro m; induction m with
    | zero => intro _; exact ⟨hs1, hπ1⟩
    | succ m' ih =>
      intro hm
      have hm' : m' < T.nP := by omega
      obtain ⟨hsm, hπm⟩ := ih hm'
      have hPm_mem : T.pSet (m' + 1) ∈ colorPartition T.toGraph (p + 1 + m') := by
        rw [hπm]; exact mem_union_right _ (mem_image.2 ⟨m' + 1, mem_Ico.2 ⟨le_rfl, hm⟩, rfl⟩)
      have hdf : classDeg T.toGraph {.inl (⟨m' + 1, hm⟩, false)} {.inl (⟨m', hm'⟩, false)} =
          some 1 := by
        rw [classDeg_singleton_left, degInto_singleton]
        simp [T.toGraph_adj_iff ha hab, LRTemplate.adjBool_eq_match]
      have hdt : classDeg T.toGraph {.inl (⟨m' + 1, hm⟩, true)} {.inl (⟨m', hm'⟩, false)} =
          some 0 := by
        rw [classDeg_singleton_left, degInto_singleton]
        simp [T.toGraph_adj_iff ha hab, LRTemplate.adjBool_eq_match]
      obtain ⟨hsn, hπn⟩ := hsm.next hPm_mem (hpSet_split (m' + 1) hm).1
        (hpSet_split (m' + 1) hm).2 hdf hdt (by decide) (fun X hX hXne ↦ by
          rw [hπm] at hX
          simp only [LRTemplate.tailPart, mem_union, mem_image, mem_univ, true_and, mem_biUnion,
            mem_range, mem_Ico, LRTemplate.splitPairSets] at hX
          rcases hX with (⟨s, rfl⟩ | ⟨k, hk, hXk⟩) | ⟨j, ⟨hm1j, hj⟩, rfl⟩
          · exact isBalancedWrt_iff.2 ⟨singleton_nonempty _, _,
              fun u hu ↦ by rw [mem_singleton.1 hu]⟩
          · have hk_lt : k < T.nP := by omega
            simp only [hk_lt, ↓reduceDIte, mem_insert, mem_singleton] at hXk
            rcases hXk with rfl | rfl <;>
              exact isBalancedWrt_iff.2 ⟨singleton_nonempty _, _,
                fun u hu ↦ by rw [mem_singleton.1 hu]⟩
          · have hmj : m' + 2 ≤ j := by
              have hne : j ≠ m' + 1 := fun e ↦ hXne (e ▸ rfl)
              omega
            exact hbal_half m' hm' j hmj hj)
      rw [hπm, htail_step (m' + 1) hm] at hπn
      exact ⟨by simpa only [Nat.add_assoc] using hsn,
        by simpa only [Nat.add_assoc] using hπn⟩
  have hend := (hind (T.nP - 1) (by omega)).1
  have hidx : p + 1 + (T.nP - 1) = Fintype.card (LRVertex T) - 1 := by
    rw [T.card_vertex]; dsimp [p]; omega
  exact (hidx ▸ hend).isLongRefinement (by rw [T.card_vertex]; omega)

end TemplateTail

/-! ### Observation 3.3: Degree-`2` cone extension preserves `IsLongRefinement` -/

section ConeExtension

/-- General degree-`2` cone theorem (proof of **Observation 3.3**, `main.tex:515-521`): if `G` is a
finite long-refinement graph with `degreeSet G = {2, 3}` and `s := |{v | G.degree v = 2}| ≠ 3`,
then attaching a fresh vertex `none` to all degree-`2` vertices of `G` yields a long-refinement
graph with `degreeSet = {3, s}`. -/
theorem coneGraph_isLongRefinement_of_degreeSet_two_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite]
    [∀ p : V → Bool, (coneGraph G p).LocallyFinite]
    (hLR : IsLongRefinement G) (hdeg : degreeSet G = {2, 3})
    (hs3 : (univ.filter (fun v : V ↦ G.degree v = 2)).card ≠ 3) :
    let G' := coneGraph G (fun v ↦ decide (G.degree v = 2))
    IsLongRefinement G' ∧
      degreeSet G' = {3, (univ.filter (fun v : V ↦ G.degree v = 2)).card} := by
  classical
  intro G'
  let s := (univ.filter (fun v : V ↦ G.degree v = 2)).card
  obtain ⟨v₂, hv₂⟩ := mem_degreeSet.1 (hdeg ▸ mem_insert_self 2 {3})
  obtain ⟨v₃, hv₃⟩ := mem_degreeSet.1 (hdeg ▸ mem_insert_of_mem (mem_singleton_self 3))
  have hmem23 : ∀ v : V, G.degree v = 2 ∨ G.degree v = 3 := fun v ↦ by
    have hm : G.degree v ∈ ({2, 3} : Finset ℕ) := hdeg ▸ mem_degreeSet.2 ⟨v, rfl⟩
    simpa using hm
  have hdeg_none : G'.degree none = s := by
    rw [← G'.card_neighborFinset_eq_degree]
    have hbij : G'.neighborFinset none =
        (univ.filter (fun v : V ↦ G.degree v = 2)).map Function.Embedding.some := by
      ext (_ | v)
      · rw [G'.mem_neighborFinset]; simp [G']
      · rw [G'.mem_neighborFinset]
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.some_apply]
        change decide (G.degree v = 2) = true ↔ _
        rw [decide_eq_true_eq]
        exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨_, h, he⟩ ↦ Option.some.inj he ▸ h⟩
    rw [hbij, card_map]
  have hdeg_some : ∀ v : V, G'.degree (some v) = 3 := fun v ↦ by
    rw [← G'.card_neighborFinset_eq_degree]
    rcases hmem23 v with h2 | h3
    · have hbij : G'.neighborFinset (some v) =
          insert none ((G.neighborFinset v).map Function.Embedding.some) := by
        ext (_ | w)
        · rw [G'.mem_neighborFinset, mem_insert]
          change decide (G.degree v = 2) = true ↔ _
          simp [h2]
        · rw [G'.mem_neighborFinset, mem_insert, mem_map]
          change G.Adj v w ↔ _
          simp [G.mem_neighborFinset]
      rw [hbij, card_insert_of_notMem (by simp), card_map, G.card_neighborFinset_eq_degree, h2]
    · have hbij : G'.neighborFinset (some v) =
          (G.neighborFinset v).map Function.Embedding.some := by
        ext (_ | w)
        · rw [G'.mem_neighborFinset]
          change decide (G.degree v = 2) = true ↔ _
          simp [h3]
        · rw [G'.mem_neighborFinset, mem_map]
          change G.Adj v w ↔ _
          simp [G.mem_neighborFinset]
      rw [hbij, card_map, G.card_neighborFinset_eq_degree, h3]
  have hdegG' : degreeSet G' = {3, s} := by
    ext d; simp only [mem_degreeSet, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | v, rfl⟩
      · exact Or.inr hdeg_none
      · exact Or.inl (hdeg_some v)
    · rintro (rfl | rfl)
      · exact ⟨some v₂, hdeg_some v₂⟩
      · exact ⟨none, hdeg_none⟩
  have hsep1 : ∀ v : V, crColor G' 1 none ≠ crColor G' 1 (some v) := fun v h ↦ by
    have hm : none ∈ colorClass G' 1 (some v) := mem_colorClass.2 h
    rw [colorClass_one_eq_filter_degree] at hm
    exact hs3 ((hdeg_none.symm.trans (mem_filter.1 hm).2).trans (hdeg_some v))
  have hsep : ∀ r : ℕ, 1 ≤ r → ∀ v : V, crColor G' r none ≠ crColor G' r (some v) :=
    fun r hr v h ↦ hsep1 v (SimpleGraph.refinementColoring_eq_of_le hr h)
  have hcc_none : ∀ r : ℕ, 1 ≤ r → colorClass G' r none = {none} := fun r hr ↦ by
    ext (_ | v)
    · simp
    · simp only [mem_colorClass, mem_singleton, reduceCtorEq, iff_false]
      exact fun h ↦ hsep r hr v h.symm
  have hlift : ∀ r : ℕ, 1 ≤ r → ∀ u v : V,
      crColor G' (r + 1) (some u) = crColor G' (r + 1) (some v) ↔
        crColor G r u = crColor G r v := by
    intro r hr; induction r, hr using Nat.le_induction with
    | base =>
      intro u v
      have h1eq : crColor G' 1 (some u) = crColor G' 1 (some v) := by
        have hm : some u ∈ colorClass G' 1 (some v) := by
          rw [colorClass_one_eq_filter_degree, mem_filter]
          exact ⟨mem_univ _, (hdeg_some u).trans (hdeg_some v).symm⟩
        exact mem_colorClass.1 hm
      have hcc_some1 : ∀ w : V,
          colorClass G' 1 (some w) = univ.map Function.Embedding.some := fun w ↦ by
        ext (_ | z)
        · simp [mem_colorClass, hsep 1 le_rfl w]
        · rw [colorClass_one_eq_filter_degree, mem_filter]
          simp [(hdeg_some z).trans (hdeg_some w).symm]
      have hπ1 : colorPartition G' 1 = {{none}, univ.map Function.Embedding.some} := by
        ext C; simp only [mem_colorPartition_iff, mem_insert, mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨_ | w, rfl⟩
          · exact Or.inl (hcc_none 1 le_rfl)
          · exact Or.inr (hcc_some1 w)
        · rintro (rfl | rfl)
          · exact ⟨none, hcc_none 1 le_rfl⟩
          · exact ⟨some v₂, hcc_some1 v₂⟩
      have hd_none : ∀ x : V,
          degInto G' {none} (some x) = if G.degree x = 2 then 1 else 0 := fun x ↦ by
        rw [degInto_singleton]; simp [G', coneGraph_adj_some_none]
      have hd_some : ∀ x : V,
          degInto G' (univ.map Function.Embedding.some) (some x) = G.degree x := fun x ↦ by
        have hbij : G'.neighborFinset (some x) ∩ univ.map Function.Embedding.some =
            (G.neighborFinset x).map Function.Embedding.some := by
          ext (_ | z)
          · simp
          · rw [mem_inter, G'.mem_neighborFinset, mem_map, mem_map]
            change G.Adj x z ∧ _ ↔ _
            simp [G.mem_neighborFinset]
        simp only [degInto_eq_card_inter]; rw [hbij, card_map, G.card_neighborFinset_eq_degree]
      have hG1 : crColor G 1 u = crColor G 1 v ↔ G.degree u = G.degree v := by
        rw [← mem_colorClass, colorClass_one_eq_filter_degree, mem_filter]
        simp
      rw [crColor_succ_eq_iff (G := G') 1, hG1]
      simp only [h1eq, true_and, hπ1, mem_insert, mem_singleton]
      refine ⟨fun hall ↦ ?_, fun hde D hD ↦ ?_⟩
      · simpa only [hd_some] using hall _ (Or.inr rfl)
      · rcases hD with rfl | rfl
        · simp [hd_none, hde]
        · simp [hd_some, hde]
    | succ r' hr' ih =>
      intro u v
      have hcc_some : ∀ w : V,
          colorClass G' (r' + 1) (some w) =
            (colorClass G r' w).map Function.Embedding.some := fun w ↦ by
        ext (_ | z)
        · simp [mem_colorClass, hsep (r' + 1) (by omega) w]
        · simp [mem_colorClass, ih z w]
      have hπ_lift : colorPartition G' (r' + 1) =
          insert {none} ((colorPartition G r').image (·.map Function.Embedding.some)) := by
        ext D; simp only [mem_colorPartition_iff, mem_insert, mem_image]
        constructor
        · rintro ⟨_ | w, rfl⟩
          · exact Or.inl (hcc_none (r' + 1) (by omega))
          · exact Or.inr ⟨colorClass G r' w, ⟨w, rfl⟩, (hcc_some w).symm⟩
        · rintro (rfl | ⟨C, ⟨w, rfl⟩, rfl⟩)
          · exact ⟨none, hcc_none (r' + 1) (by omega)⟩
          · exact ⟨some w, hcc_some w⟩
      have hd_map : ∀ (C : Finset V) (x : V),
          degInto G' (C.map Function.Embedding.some) (some x) = degInto G C x := fun C x ↦ by
        have hbij : G'.neighborFinset (some x) ∩ C.map Function.Embedding.some =
            (G.neighborFinset x ∩ C).map Function.Embedding.some := by
          ext (_ | z)
          · simp
          · rw [mem_inter, G'.mem_neighborFinset, mem_map, mem_map]
            change G.Adj x z ∧ _ ↔ _
            simp [mem_inter, G.mem_neighborFinset]
        simp only [degInto_eq_card_inter]; rw [hbij, card_map]
      rw [crColor_succ_eq_iff (G := G') (r' + 1), crColor_succ_eq_iff (G := G) r', ih u v,
        hπ_lift]
      refine and_congr_right fun huv_r ↦ ?_
      have hdeg_uv : G.degree u = G.degree v :=
        degree_eq_of_mem_colorPartition hr' (colorClass_mem_colorPartition r' v)
          (mem_colorClass.2 huv_r) (self_mem_colorClass r' v)
      constructor
      · intro hall C hC
        simpa only [hd_map] using
          hall (C.map Function.Embedding.some) (mem_insert_of_mem (mem_image_of_mem _ hC))
      · intro hall D hD
        simp only [mem_insert, mem_image] at hD
        rcases hD with rfl | ⟨C, hC, rfl⟩
        · rw [degInto_singleton, degInto_singleton]; simp [G', coneGraph_adj_some_none, hdeg_uv]
        · simpa only [hd_map] using hall C hC
  obtain ⟨_, hcardG⟩ := isLongRefinement_iff_card_colorPartition.1 hLR
  refine ⟨isLongRefinement_iff_card_colorPartition.2 ⟨⟨none⟩, fun k hk ↦ ?_⟩, hdegG'⟩
  rw [Fintype.card_option] at hk
  rcases k with _ | _ | r0
  · simp [colorPartition_zero]
  · obtain ⟨hs1, _⟩ := CRStepState.of_degreeSet (G := G') hdegG' hs3.symm
    exact hs1.card_le 1 le_rfl
  · let r := r0 + 1
    have hr1 : 1 ≤ r := Nat.succ_pos r0
    have hr_lt : r < Fintype.card V := by omega
    have hcc_some : ∀ w : V,
        colorClass G' (r + 1) (some w) =
          (colorClass G r w).map Function.Embedding.some := fun w ↦ by
      ext (_ | z)
      · simp [mem_colorClass, hsep (r + 1) (by omega) w]
      · simp [mem_colorClass, hlift r hr1 z w]
    have hπ_lift : colorPartition G' (r + 1) =
        insert {none} ((colorPartition G r).image (·.map Function.Embedding.some)) := by
      ext D; simp only [mem_colorPartition_iff, mem_insert, mem_image]
      constructor
      · rintro ⟨_ | w, rfl⟩
        · exact Or.inl (hcc_none (r + 1) (by omega))
        · exact Or.inr ⟨colorClass G r w, ⟨w, rfl⟩, (hcc_some w).symm⟩
      · rintro (rfl | ⟨C, ⟨w, rfl⟩, rfl⟩)
        · exact ⟨none, hcc_none (r + 1) (by omega)⟩
        · exact ⟨some w, hcc_some w⟩
    have hnot : ({none} : Finset (Option V)) ∉
        (colorPartition G r).image (·.map Function.Embedding.some) := by
      simp only [mem_image, not_exists, not_and]
      intro C _ heq
      have hm : none ∈ C.map Function.Embedding.some := heq ▸ mem_singleton_self none
      simp at hm
    rw [show r0 + 2 = r + 1 from rfl, hπ_lift, card_insert_of_notMem hnot,
      card_image_of_injective _ (Finset.map_injective Function.Embedding.some),
      hcardG r hr_lt]

end ConeExtension

end Papers.arxiv_2510_20802
