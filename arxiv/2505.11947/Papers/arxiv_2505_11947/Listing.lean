module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takatora Suzuki and Momoko Hayamizu, "Which Phylogenetic Networks are Level-k Networks with
Additional Arcs? Structure and Algorithms", arXiv:2505.11947 (v1),
https://arxiv.org/abs/2505.11947v1. Original paper copyright (c) 2025 Takatora Suzuki and Momoko
Hayamizu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2505_11947/README.md.
-/


public import Papers.arxiv_2505_11947.TrailAlgorithms
public import Papers.arxiv_2505_11947.TrailGenerators

/-!
# Linear-Delay Listing of Support Networks (`𝒜_N`, `ℬ_N`, `𝒞_N`)

Constructive duplicate-free enumeration algorithms with linear-delay (`O(|E(N)|)` per emitted
network, `O(|𝒳_N| · |E(N)|)` total) step bounds for all three families of support networks of a
rooted binary phylogenetic network `N`: all support networks `𝒜_N`, minimal support networks `ℬ_N`,
and minimum support networks `𝒞_N`.

## Main declarations

- `SupportFamily`, `supportFamilyFinset`
- `filterByBits`, `genTrailChoices`, `enumProductAux`
- `enumSupportArcLists`, `enumSupportArcLists_spec`
- `enumSupportNetworks`, `enumMinimalSupportNetworks`, `enumMinimumSupportNetworks`

## Source correspondence

- `takatora-counting.tex`:
  - Section 4.1–4.3 (linear-delay listing of `𝒜_N`, `ℬ_N`, and `𝒞_N`)
  - Section 7 (Conclusion)
-/

public section

namespace Papers.arxiv_2505_11947

open Digraph Finset Function

/-- Selector for the three support-network families `𝒜_N`, `ℬ_N`, `𝒞_N`. -/
inductive SupportFamily : Type where
  /-- All support networks `𝒜_N`. -/
  | all : SupportFamily
  /-- Minimal support networks `ℬ_N`. -/
  | minimal : SupportFamily
  /-- Minimum support networks `𝒞_N`. -/
  | minimum : SupportFamily
  deriving DecidableEq, Repr

/-! ### 2. Linear-Delay Cartesian Product Enumeration of `𝒜_N`, `ℬ_N`, and `𝒞_N` -/

section FamilyEnumeration
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Filter an arc list `arcs` according to a bit-list `bits`. -/
def filterByBits {α : Type*} : List α → List Bool → List α
  | a :: as, b :: bs => if b then a :: filterByBits as bs else filterByBits as bs
  | _, _ => []

private lemma filterByBits_length_le {α : Type*} :
    ∀ (as : List α) (bs : List Bool), (filterByBits as bs).length ≤ as.length
  | [], _ => by simp [filterByBits]
  | _ :: _, [] => by simp [filterByBits]
  | a :: as, b :: bs => by
    dsimp [filterByBits]; split_ifs
    · have := filterByBits_length_le as bs; simp; omega
    · have := filterByBits_length_le as bs; simp; omega

private lemma filterByBits_sublist {α : Type*} :
    ∀ (as : List α) (bs : List Bool), (filterByBits as bs).Sublist as
  | [], _ => .slnil
  | _ :: _, [] => List.nil_sublist _
  | a :: as, b :: bs => by
    dsimp [filterByBits]; split_ifs
    · exact (filterByBits_sublist as bs).cons_cons a
    · exact (filterByBits_sublist as bs).cons a

private lemma mem_filterByBits_iff {α : Type*} {as : List α} (hnd : as.Nodup) {bs : List Bool}
    (hlen : bs.length = as.length) (x : α) :
    x ∈ filterByBits as bs ↔ ∃ (i : ℕ) (hi : i < as.length),
      as[i] = x ∧ bs[i]'(hlen.symm ▸ hi) = true := by
  induction as generalizing bs with
  | nil => simp [filterByBits]
  | cons a t ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      have hlen' : bs'.length = t.length := by simpa using hlen
      have hndt := (List.nodup_cons.mp hnd).2
      dsimp [filterByBits]; split_ifs with hb
      · rw [List.mem_cons, ih hndt hlen']
        refine ⟨?_, ?_⟩
        · rintro (rfl | ⟨i, hi, heq, hbi⟩)
          · exact ⟨0, by simp, rfl, hb⟩
          · exact ⟨i + 1, by simp at hi ⊢; omega, heq, hbi⟩
        · rintro ⟨i, hi, heq, hbi⟩; cases i with
          | zero => exact .inl heq.symm
          | succ i => exact .inr ⟨i, by simp at hi ⊢; omega, heq, hbi⟩
      · rw [ih hndt hlen']
        refine ⟨fun ⟨i, hi, heq, hbi⟩ ↦ ⟨i + 1, by simp at hi ⊢; omega, heq, hbi⟩,
          fun ⟨i, hi, heq, hbi⟩ ↦ ?_⟩
        cases i with
        | zero => simp [hb] at hbi
        | succ i => exact ⟨i, by simp at hi ⊢; omega, heq, hbi⟩

/-- Generate all admissible arc-sublists for a single maximal zig-zag trail `t` under family `fam`,
returning `(choices, steps)`. -/
def genTrailChoices (fam : SupportFamily) (t : CompZigZagTrail V) :
    List (List (V × V)) × ℕ :=
  let (bitsList, s0) := match fam, t.kind with
    | .all, .crown => genCrownAWithSteps t.edgeList.length
    | .all, _ => genFenceAWithSteps t.edgeList.length
    | .minimal, .crown => genCrownBWithSteps t.edgeList.length
    | .minimal, _ => genFenceBWithSteps t.edgeList.length
    | .minimum, .crown => genCrownCWithSteps t.edgeList.length
    | .minimum, _ => genFenceCWithSteps t.edgeList.length
  (bitsList.map (filterByBits t.edgeList), s0 + bitsList.length * t.edgeList.length)

private def IsFamAdmissibleOn (fam : SupportFamily) (N : Digraph V) (Z : Subdigraph N)
    (S : Set (V × V)) : Prop :=
  match fam with
  | .all => IsAAdmissibleOn N Z S
  | .minimal => IsBAdmissibleOn N Z S
  | .minimum => IsCAdmissibleOn N Z S

private def IsFamAdmissible (fam : SupportFamily) (N : Digraph V) (S : Set (V × V)) : Prop :=
  match fam with
  | .all => IsAAdmissible N S
  | .minimal => IsBAdmissible N S
  | .minimum => IsCAdmissible N S

/-- Family finset selector corresponding to `SupportFamily`: `𝒜_N`, `ℬ_N`, or `𝒞_N`. -/
noncomputable def supportFamilyFinset (fam : SupportFamily) (N : Digraph V) : Finset (Digraph V) :=
  match fam with
  | .all => supportNetworks N
  | .minimal => minimalSupportNetworks N
  | .minimum => minimumSupportNetworks N

omit [DecidableEq V] in
theorem supportFamilyFinset_all (N : Digraph V) :
    supportFamilyFinset .all N = supportNetworks N := by
  unfold supportFamilyFinset; rfl

omit [DecidableEq V] in
theorem supportFamilyFinset_minimal (N : Digraph V) :
    supportFamilyFinset .minimal N = minimalSupportNetworks N := by
  unfold supportFamilyFinset; rfl

omit [DecidableEq V] in
theorem supportFamilyFinset_minimum (N : Digraph V) :
    supportFamilyFinset .minimum N = minimumSupportNetworks N := by
  unfold supportFamilyFinset; rfl

private lemma genTrailChoices_spec {N : Digraph V} (hN : IsRootedBinaryPhylogeneticNetwork N)
    (fam : SupportFamily) {t : CompZigZagTrail V}
    (ht_mem : t.toSubdigraph N ∈ zigZagDecomp N)
    (hlen : (t.toSubdigraph N).edgeCount = t.edgeList.length)
    (hkind : (t.kind = .crown ↔ IsCrown N (t.toSubdigraph N)) ∧
      (t.kind = .mFence ↔ IsMFence N (t.toSubdigraph N)) ∧
      (t.kind = .nFence ↔ IsNFence N (t.toSubdigraph N)) ∧
      (t.kind = .wFence ↔ IsWFence N (t.toSubdigraph N)))
    (hadj : (∀ k : ℕ, (hk : k + 1 < t.edgeList.length) →
        AreZigZagAdj t.edgeList[k] t.edgeList[k + 1]) ∧
      (t.kind = .crown →
        AreZigZagAdj (t.edgeList[t.edgeList.length - 1]'(by have := t.nonempty; omega))
          (t.edgeList[0]'t.nonempty))) :
    let (cs, s) := genTrailChoices fam t
    let Zt := t.toSubdigraph N
    (cs.map List.toFinset).Nodup ∧
    1 ≤ cs.length ∧
    (∀ c ∈ cs, c.Nodup ∧ c.length ≤ t.edgeList.length ∧ ∀ e ∈ c, e ∈ t.edgeList) ∧
    (∀ S : Finset (V × V), IsFamAdmissibleOn fam N Zt (S : Set (V × V)) ↔
      ∃ c ∈ cs, c.toFinset = S) ∧
    s ≤ 5 * cs.length * t.edgeList.length := by
  classical
  set Zt := t.toSubdigraph N
  let eZ : Fin Zt.edgeCount ≃ Zt.edgeSet := t.edgeEquiv hlen
  have hsub_t : ∀ e ∈ t.edgeList, e ∈ N.arcSet := fun _ he ↦ t.mem_arcSet_of_mem_edgeList hlen he
  have hchain_lin : ∀ i : ℕ, (hi : i + 1 < Zt.edgeCount) →
      AreZigZagAdj (eZ ⟨i, Nat.lt_of_succ_lt hi⟩).1 (eZ ⟨i + 1, hi⟩).1 := fun i hi ↦ by
    dsimp only [eZ]
    rw [CompZigZagTrail.edgeEquiv_apply, CompZigZagTrail.edgeEquiv_apply]
    exact hadj.1 i (hlen ▸ hi)
  have hfilter_eq : ∀ (bs : List Bool) (hbs : bs.length = t.edgeList.length),
      (filterByBits t.edgeList bs).toFinset =
        (bitSeqEquivEdgeSubset eZ (listToBitSeq bs (hbs.trans hlen.symm))).1 := fun bs hbs ↦ by
    ext e; rw [List.mem_toFinset, mem_filterByBits_iff t.nodup hbs e]
    constructor
    · rintro ⟨i, hi, rfl, hbi⟩
      have hi' : i < Zt.edgeCount := hlen.symm ▸ hi
      have hbi' : listToBitSeq bs (hbs.trans hlen.symm) ⟨i, hi'⟩ = true := by
        rw [listToBitSeq_def]; exact hbi
      have hmem : (eZ ⟨i, hi'⟩).1 ∈
          ((bitSeqEquivEdgeSubset eZ (listToBitSeq bs (hbs.trans hlen.symm))).1 : Set (V × V)) :=
        (mem_coe_bitSeqEquivEdgeSubset_iff eZ (listToBitSeq bs (hbs.trans hlen.symm))
          ⟨i, hi'⟩).mpr hbi'
      have heZ_eq : (eZ ⟨i, hi'⟩).1 = t.edgeList[i] :=
        CompZigZagTrail.edgeEquiv_apply t hlen ⟨i, hi'⟩
      simpa only [Finset.mem_coe, heZ_eq] using hmem
    · intro he
      have heZ : e ∈ Zt.edgeSet := (bitSeqEquivEdgeSubset eZ _).2 he
      obtain ⟨i, hi⟩ := eZ.surjective ⟨e, heZ⟩
      have hei : e = (eZ i).1 := (congrArg Subtype.val hi).symm
      have heZ_eq : (eZ i).1 = t.edgeList[i.1]'(hlen ▸ i.2) :=
        CompZigZagTrail.edgeEquiv_apply t hlen i
      have hbi : listToBitSeq bs (hbs.trans hlen.symm) i = true := by
        rw [← mem_coe_bitSeqEquivEdgeSubset_iff eZ, ← hei]; exact he
      rw [listToBitSeq_def] at hbi
      exact ⟨i.1, hlen ▸ i.2, (hei.trans heZ_eq).symm, hbi⟩
  have hAA_crown : t.kind = .crown →
      ∀ b', IsAAdmissibleOn N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔
        CrownASeq Zt.edgeCount b' := fun hk b' ↦ by
    have hC := hkind.1.mp hk
    have hchain_c : ∀ i : Fin Zt.edgeCount,
        AreZigZagAdj (eZ i).1
          (eZ ⟨(i.1 + 1) % Zt.edgeCount, Nat.mod_lt _ (Fin.pos i)⟩).1 := fun i ↦ by
      by_cases hil : i.1 + 1 < Zt.edgeCount
      · simpa [Nat.mod_eq_of_lt hil] using hchain_lin i.1 hil
      · have heq : i.1 = Zt.edgeCount - 1 := by omega
        have hmod : (i.1 + 1) % Zt.edgeCount = 0 := by
          rw [show i.1 + 1 = Zt.edgeCount by omega, Nat.mod_self]
        dsimp only [eZ]
        rw [CompZigZagTrail.edgeEquiv_apply, CompZigZagTrail.edgeEquiv_apply]
        have h1 : t.edgeList[i.1]'(hlen ▸ i.2) =
            t.edgeList[t.edgeList.length - 1]'(by have := t.nonempty; omega) := by
          congr 1; rw [heq, hlen]
        have h2 : t.edgeList[(i.1 + 1) % Zt.edgeCount]'(hlen ▸ Nat.mod_lt _ (Fin.pos i)) =
            t.edgeList[0]'t.nonempty := by congr 1
        rw [h1, h2]; exact hadj.2 hk
    rw [hN.isAAdmissibleOn_crown_iff_bitSeq hC eZ hchain_c b', crownASeq_def]
  have hAA_fence : t.kind ≠ .crown →
      ∀ b', IsAAdmissibleOn N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔
        FenceASeq Zt.edgeCount b' := fun hnc b' ↦ by
    have hF : IsFence N Zt :=
      isFence_iff.mpr ⟨mem_zigZagDecomp_iff.mp ht_mem, fun hC ↦ hnc (hkind.1.mpr hC)⟩
    rw [hN.isAAdmissibleOn_fence_iff_bitSeq hF eZ hchain_lin b', fenceASeq_def]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ ↦ ⟨h1, h2⟩, h3⟩,
      fun ⟨h12, h3⟩ ↦ ⟨(h12 hF.one_le_edgeCount).1, (h12 hF.one_le_edgeCount).2, h3⟩⟩
  have hbridge : ∀ (P : (Fin Zt.edgeCount → Bool) → Prop) (bitsList : List (List Bool)) (s0 : ℕ),
      bitsList.Nodup → (∀ bs ∈ bitsList, bs.length = t.edgeList.length) →
      1 ≤ bitsList.length →
      (∀ b : Fin Zt.edgeCount → Bool, P b ↔
        ∃ bs ∈ bitsList, ∃ hbs : bs.length = Zt.edgeCount, listToBitSeq bs hbs = b) →
      (∀ b : Fin Zt.edgeCount → Bool,
        IsFamAdmissibleOn fam N Zt ((bitSeqEquivEdgeSubset eZ b).1 : Set (V × V)) ↔ P b) →
      s0 ≤ 4 * bitsList.length * t.edgeList.length →
      let cs := bitsList.map (filterByBits t.edgeList)
      (cs.map List.toFinset).Nodup ∧ 1 ≤ cs.length ∧
      (∀ c ∈ cs, c.Nodup ∧ c.length ≤ t.edgeList.length ∧ ∀ e ∈ c, e ∈ t.edgeList) ∧
      (∀ S : Finset (V × V), IsFamAdmissibleOn fam N Zt (S : Set (V × V)) ↔
        ∃ c ∈ cs, c.toFinset = S) ∧
      s0 + bitsList.length * t.edgeList.length ≤ 5 * cs.length * t.edgeList.length := by
    intro P bitsList s0 hnd_b hlen_b hpos_b hP_enum hP_adm hs0
    refine ⟨?_, by simp [hpos_b], ?_, ?_, ?_⟩
    · rw [List.map_map]
      refine (List.nodup_map_iff_inj_on hnd_b).mpr fun bs₁ hbs₁ bs₂ hbs₂ heq ↦ ?_
      dsimp only [Function.comp_apply] at heq
      rw [hfilter_eq bs₁ (hlen_b bs₁ hbs₁), hfilter_eq bs₂ (hlen_b bs₂ hbs₂)] at heq
      have hbeq := (bitSeqEquivEdgeSubset eZ).injective (Subtype.ext heq)
      exact listToBitSeq_injective ((hlen_b bs₁ hbs₁).trans hlen.symm)
        ((hlen_b bs₂ hbs₂).trans hlen.symm) hbeq
    · intro c hc; obtain ⟨bs, _, rfl⟩ := List.mem_map.mp hc
      exact ⟨t.nodup.sublist (filterByBits_sublist t.edgeList bs),
        filterByBits_length_le t.edgeList bs,
        fun e he ↦ (filterByBits_sublist t.edgeList bs).subset he⟩
    · intro S; constructor
      · intro hS
        have hSsub : (S : Set (V × V)) ⊆ Zt.edgeSet := by
          cases fam
          · exact hS.subset_edgeSet
          · exact hS.isAAdmissibleOn.subset_edgeSet
          · exact hS.isAAdmissibleOn.subset_edgeSet
        let b := (bitSeqEquivEdgeSubset eZ).symm ⟨S, hSsub⟩
        have hbS : (bitSeqEquivEdgeSubset eZ b).1 = S :=
          congrArg Subtype.val ((bitSeqEquivEdgeSubset eZ).apply_symm_apply ⟨S, hSsub⟩)
        have hPb : P b := (hP_adm b).mp (hbS.symm ▸ hS)
        obtain ⟨bs, hbs, _, hbeq⟩ := (hP_enum b).mp hPb
        refine ⟨filterByBits t.edgeList bs, List.mem_map.mpr ⟨bs, hbs, rfl⟩, ?_⟩
        rw [hfilter_eq bs (hlen_b bs hbs)]
        have : listToBitSeq bs ((hlen_b bs hbs).trans hlen.symm) = b := hbeq
        rw [this, hbS]
      · rintro ⟨c, hc, rfl⟩
        obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hc
        rw [hfilter_eq bs (hlen_b bs hbs)]
        exact (hP_adm _).mpr ((hP_enum _).mpr ⟨bs, hbs, (hlen_b bs hbs).trans hlen.symm, rfl⟩)
    · rw [List.length_map]
      have h5 : 4 * bitsList.length * t.edgeList.length + bitsList.length * t.edgeList.length =
          5 * bitsList.length * t.edgeList.length := by ring
      omega
  have hcomplete_of : ∀ {Q : ∀ n : ℕ, (Fin n → Bool) → Prop}
      {bitsList : List (List Bool)}
      (hnd_b : bitsList.Nodup) (hl_b : ∀ l ∈ bitsList, l.length = t.edgeList.length)
      (hsound_b : ∀ l ∈ bitsList, ∀ hl : l.length = t.edgeList.length,
        Q t.edgeList.length (listToBitSeq l hl))
      [instQ : Fintype {b : Fin Zt.edgeCount → Bool // Q Zt.edgeCount b}]
      (hcard_b : bitsList.length =
        @Fintype.card {b : Fin Zt.edgeCount → Bool // Q Zt.edgeCount b} instQ),
      ∀ b : Fin Zt.edgeCount → Bool, Q Zt.edgeCount b ↔
        ∃ bs ∈ bitsList, ∃ hbs : bs.length = Zt.edgeCount, listToBitSeq bs hbs = b := by
    intro Q bitsList hnd_b hl_b hsound_b instQ hcard_b
    let : Fintype {b : Fin Zt.edgeCount → Bool // Q Zt.edgeCount b} := instQ
    refine enum_complete_of_nodup_card hnd_b (fun l hl ↦ (hl_b l hl).trans hlen.symm)
      (fun l hl ↦ ?_) hcard_b
    have hp := hsound_b l hl (hl_b l hl)
    have hfun : ∀ (n m : ℕ) (heq : n = m) (l : List Bool) (hl : l.length = n)
        (hl' : l.length = m) (hQ : Q n (listToBitSeq l hl)),
        Q m (listToBitSeq l hl') := by
      rintro n _ rfl l hl hl' hQ; exact hQ
    exact hfun t.edgeList.length Zt.edgeCount hlen.symm l (hl_b l hl)
      ((hl_b l hl).trans hlen.symm) hp
  cases fam
  · cases hk : t.kind
    · have hC := hkind.1.mp hk
      have hm4 : 4 ≤ t.edgeList.length := hlen ▸ hC.2.2.1
      obtain ⟨hnd_b, hlen_b, hl_b, hsound_b, hs_b⟩ := genCrownA_spec hm4
      have hcard_b : (genCrownAWithSteps t.edgeList.length).1.length =
          @Fintype.card {b : Fin Zt.edgeCount → Bool // CrownASeq Zt.edgeCount b}
            (Subtype.fintype (CrownASeq Zt.edgeCount)) := by
        rw [hlen_b, ← hlen, card_crownASeq (by omega)]
      have hpos_b : 1 ≤ (genCrownAWithSteps t.edgeList.length).1.length := by
        rw [hlen_b]; exact Nat.lucas_pos t.edgeList.length
      have hP_enum := hcomplete_of (Q := CrownASeq)
        hnd_b hl_b hsound_b (instQ := Subtype.fintype (CrownASeq Zt.edgeCount)) hcard_b
      have h4_le : (genCrownAWithSteps t.edgeList.length).2 ≤
          4 * (genCrownAWithSteps t.edgeList.length).1.length * t.edgeList.length := hs_b
      have hres := hbridge (CrownASeq Zt.edgeCount) (genCrownAWithSteps t.edgeList.length).1
          (genCrownAWithSteps t.edgeList.length).2 hnd_b hl_b hpos_b hP_enum
          (hAA_crown hk) h4_le
      simpa only [genTrailChoices, hk, IsFamAdmissibleOn] using hres
    all_goals
      have hnc : t.kind ≠ .crown := by simp [hk]
      obtain ⟨hnd_b, hlen_b, hl_b, hsound_b, hs_b⟩ := genFenceA_spec t.edgeList.length
      have hcard_b : (genFenceAWithSteps t.edgeList.length).1.length =
          @Fintype.card {b : Fin Zt.edgeCount → Bool // FenceASeq Zt.edgeCount b}
            (Subtype.fintype (FenceASeq Zt.edgeCount)) := by
        rw [hlen_b, ← hlen, card_fenceASeq (hlen ▸ t.nonempty)]
      have hpos_b : 1 ≤ (genFenceAWithSteps t.edgeList.length).1.length := by
        rw [hlen_b]; exact Nat.fib_pos.mpr (by have := t.nonempty; omega)
      have hP_enum := hcomplete_of (Q := FenceASeq)
        hnd_b hl_b hsound_b (instQ := Subtype.fintype (FenceASeq Zt.edgeCount)) hcard_b
      have hs_b4 : (genFenceAWithSteps t.edgeList.length).2 ≤
          4 * (genFenceAWithSteps t.edgeList.length).1.length * t.edgeList.length := by
        have h3 := hs_b t.nonempty
        nlinarith
      have hres := hbridge (FenceASeq Zt.edgeCount) (genFenceAWithSteps t.edgeList.length).1
          (genFenceAWithSteps t.edgeList.length).2 hnd_b hl_b hpos_b hP_enum
          (hAA_fence hnc) hs_b4
      simpa only [genTrailChoices, hk, IsFamAdmissibleOn] using hres
  · cases hk : t.kind
    · have hC := hkind.1.mp hk
      have hm4 : 4 ≤ t.edgeList.length := hlen ▸ hC.2.2.1
      obtain ⟨hnd_b, hlen_b, hl_b, hsound_b, hs_b⟩ := genCrownB_spec hm4
      have hcard_b : (genCrownBWithSteps t.edgeList.length).1.length =
          @Fintype.card {b : Fin Zt.edgeCount → Bool // CrownBSeq Zt.edgeCount b}
            (Subtype.fintype (CrownBSeq Zt.edgeCount)) := by
        rw [hlen_b, ← hlen, card_crownBSeq (by omega)]
      have hpos_b : 1 ≤ (genCrownBWithSteps t.edgeList.length).1.length := by
        rw [hlen_b]; exact Nat.perrin_pos (by omega)
      have hB_adm : ∀ b',
        IsFamAdmissibleOn .minimal N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔
          CrownBSeq Zt.edgeCount b' := fun b' ↦ by
        change IsBAdmissibleOn N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔ _
        rw [IsRootedBinaryPhylogeneticNetwork.isBAdmissibleOn_iff_bitSeq eZ b', crownBSeq_def]
        simp_rw [hAA_crown hk]
      have hP_enum := hcomplete_of (Q := CrownBSeq)
        hnd_b hl_b hsound_b (instQ := Subtype.fintype (CrownBSeq Zt.edgeCount)) hcard_b
      have hres := hbridge (CrownBSeq Zt.edgeCount) (genCrownBWithSteps t.edgeList.length).1
          (genCrownBWithSteps t.edgeList.length).2 hnd_b hl_b hpos_b hP_enum hB_adm hs_b
      simpa only [genTrailChoices, hk] using hres
    all_goals
      have hnc : t.kind ≠ .crown := by simp [hk]
      obtain ⟨hnd_b, hlen_b, hl_b, hsound_b, hs_b⟩ := genFenceB_spec t.edgeList.length
      have hcard_b : (genFenceBWithSteps t.edgeList.length).1.length =
          @Fintype.card {b : Fin Zt.edgeCount → Bool // FenceBSeq Zt.edgeCount b}
            (Subtype.fintype (FenceBSeq Zt.edgeCount)) := by
        rw [hlen_b, ← hlen, card_fenceBSeq (hlen ▸ t.nonempty)]
      have hpos_b : 1 ≤ (genFenceBWithSteps t.edgeList.length).1.length := by
        rw [hlen_b]; exact one_le_padovanSeq t.nonempty
      have hB_adm : ∀ b',
        IsFamAdmissibleOn .minimal N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔
          FenceBSeq Zt.edgeCount b' := fun b' ↦ by
        change IsBAdmissibleOn N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔ _
        rw [IsRootedBinaryPhylogeneticNetwork.isBAdmissibleOn_iff_bitSeq eZ b', fenceBSeq_def]
        simp_rw [hAA_fence hnc]
      have hP_enum := hcomplete_of (Q := FenceBSeq)
        hnd_b hl_b hsound_b (instQ := Subtype.fintype (FenceBSeq Zt.edgeCount)) hcard_b
      have hs_b4 : (genFenceBWithSteps t.edgeList.length).2 ≤
          4 * (genFenceBWithSteps t.edgeList.length).1.length * t.edgeList.length := by
        have h3 := hs_b t.nonempty
        nlinarith
      have hres := hbridge (FenceBSeq Zt.edgeCount) (genFenceBWithSteps t.edgeList.length).1
          (genFenceBWithSteps t.edgeList.length).2 hnd_b hl_b hpos_b hP_enum hB_adm hs_b4
      simpa only [genTrailChoices, hk] using hres
  · cases hk : t.kind
    · have hC := hkind.1.mp hk
      have hme : Even t.edgeList.length := hlen ▸ hC.2.1
      have hm4 : 4 ≤ t.edgeList.length := hlen ▸ hC.2.2.1
      obtain ⟨hnd_b, hl_b, hsound_b, hcard_b, hs_b⟩ := genCrownC_spec hme hm4
      have hC_adm : ∀ b',
        IsFamAdmissibleOn .minimum N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔
          CrownCSeq Zt.edgeCount b' := fun b' ↦ by
        change IsCAdmissibleOn N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔ _
        rw [IsRootedBinaryPhylogeneticNetwork.isCAdmissibleOn_iff_bitSeq eZ b', crownCSeq_def]
        simp_rw [hAA_crown hk, ← bitWeight_def]
      have hcard_b' : (genCrownCWithSteps t.edgeList.length).1.length =
          @Fintype.card {b : Fin Zt.edgeCount → Bool // CrownCSeq Zt.edgeCount b}
            (Subtype.fintype (CrownCSeq Zt.edgeCount)) := by
        rw [hcard_b, card_crownCSeq_of_even hme hm4,
          card_crownCSeq_of_even (hlen ▸ hme) (hlen ▸ hm4)]
      have hP_enum := hcomplete_of (Q := CrownCSeq)
        hnd_b hl_b hsound_b (instQ := Subtype.fintype (CrownCSeq Zt.edgeCount)) hcard_b'
      have hpos_b : 1 ≤ (genCrownCWithSteps t.edgeList.length).1.length := by
        rw [genCrownCWithSteps_def]; simp
      have hres := hbridge (CrownCSeq Zt.edgeCount) (genCrownCWithSteps t.edgeList.length).1
          (genCrownCWithSteps t.edgeList.length).2 hnd_b hl_b hpos_b hP_enum hC_adm hs_b
      simpa only [genTrailChoices, hk] using hres
    all_goals
      have hnc : t.kind ≠ .crown := by simp [hk]
      obtain ⟨hnd_b, hl_b, hsound_b, hcard_b, hs_b⟩ := genFenceC_spec t.nonempty
      have hpos_b : 1 ≤ (genFenceCWithSteps t.edgeList.length).1.length := by
        rw [genFenceCWithSteps_def]; split_ifs with hodd
        · simp
        · have hev : Even t.edgeList.length := Nat.even_iff.mpr (by omega)
          have h2 : 2 ≤ t.edgeList.length := by obtain ⟨r, hr⟩ := hev; have := t.nonempty; omega
          simp; omega
      have hC_adm : ∀ b',
        IsFamAdmissibleOn .minimum N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔
          FenceCSeq Zt.edgeCount b' := fun b' ↦ by
        change IsCAdmissibleOn N Zt ((bitSeqEquivEdgeSubset eZ b').1 : Set (V × V)) ↔ _
        rw [IsRootedBinaryPhylogeneticNetwork.isCAdmissibleOn_iff_bitSeq eZ b', fenceCSeq_def]
        simp_rw [hAA_fence hnc, ← bitWeight_def]
      have hcard_b' : (genFenceCWithSteps t.edgeList.length).1.length =
          @Fintype.card {b : Fin Zt.edgeCount → Bool // FenceCSeq Zt.edgeCount b}
            (Subtype.fintype (FenceCSeq Zt.edgeCount)) := by
        rcases Nat.even_or_odd t.edgeList.length with hev | hodd
        · have hm2 : 2 ≤ t.edgeList.length := by obtain ⟨r, hr⟩ := hev; have := t.nonempty; omega
          rw [hcard_b, card_fenceCSeq_of_even hev hm2,
            card_fenceCSeq_of_even (hlen ▸ hev) (hlen ▸ hm2), hlen]
        · rw [hcard_b, card_fenceCSeq_of_odd hodd, card_fenceCSeq_of_odd (hlen ▸ hodd)]
      have hP_enum := hcomplete_of (Q := FenceCSeq)
        hnd_b hl_b hsound_b (instQ := Subtype.fintype (FenceCSeq Zt.edgeCount)) hcard_b'
      have hres := hbridge (FenceCSeq Zt.edgeCount) (genFenceCWithSteps t.edgeList.length).1
          (genFenceCWithSteps t.edgeList.length).2 hnd_b hl_b hpos_b hP_enum hC_adm hs_b
      simpa only [genTrailChoices, hk] using hres

/-- Accumulator-based Cartesian product enumerator over a list of per-trail choice lists,
returning `(arcLists, steps)`. -/
def enumProductAux {α : Type*} :
    List (List (List α)) → List α → List (List α) → ℕ → List (List α) × ℕ
  | [], cur, out, s => (cur :: out, s + 1)
  | cs :: rest, cur, out, s =>
    cs.foldl (fun p c ↦ enumProductAux rest (c ++ cur) p.1 (p.2 + c.length)) (out, s)

private lemma prod_list_pos_of_pos {β : Type*} :
    ∀ (L : List (List β)), (∀ x ∈ L, 1 ≤ x.length) → 1 ≤ (L.map List.length).prod
  | [], _ => by simp
  | x :: xs, h => by
    have h1 := h x List.mem_cons_self
    have h2 := prod_list_pos_of_pos xs (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.prod_cons]; nlinarith

private lemma enumProductAux_spec {α : Type*} (L : List (List (List α))) (w : List ℕ)
    (hw_len : L.length = w.length)
    (hnonempty : ∀ cs ∈ L, 1 ≤ cs.length)
    (hbound : ∀ (i : ℕ) (hi : i < L.length), ∀ c ∈ L[i], c.length ≤ w[i]'(hw_len ▸ hi)) :
    ∀ (cur : List α) (out : List (List α)) (s : ℕ),
      let (out', s') := enumProductAux L cur out s
      out'.length = out.length + (L.map List.length).prod ∧
      (∀ x, x ∈ out' ↔ x ∈ out ∨
        ∃ f : ∀ (i : Fin L.length), {c // c ∈ L[i.1]},
          x = (List.finRange L.length).foldl (fun acc i ↦ (f i).1 ++ acc) cur) ∧
      s' ≤ s + (L.map List.length).prod * (1 + w.sum) := by
  induction L generalizing w with
  | nil =>
    cases w with
    | nil =>
      intro cur out s; dsimp only [enumProductAux]
      refine ⟨by simp, fun x ↦ ?_, by simp⟩
      simp only [List.mem_cons]
      exact ⟨by rintro (rfl | hx); exacts [.inr ⟨fun i ↦ Fin.elim0 i, rfl⟩, .inl hx],
        by rintro (hx | ⟨_, rfl⟩); exacts [.inr hx, .inl rfl]⟩
    | cons _ _ => simp at hw_len
  | cons cs rest ih =>
    cases w with
    | nil => simp at hw_len
    | cons w0 ws =>
      have hw_len' : rest.length = ws.length := by simpa using hw_len
      have hne' : ∀ cs' ∈ rest, 1 ≤ cs'.length :=
        fun cs' h ↦ hnonempty cs' (List.mem_cons_of_mem _ h)
      have hb' : ∀ (i : ℕ) (hi : i < rest.length), ∀ c ∈ rest[i], c.length ≤ ws[i]'(hw_len' ▸ hi) :=
        fun i hi c hc ↦ hbound (i + 1) (by simp at hi ⊢; omega) c hc
      have ih_spec := ih ws hw_len' hne' hb'
      have hP_pos : 1 ≤ (rest.map List.length).prod := prod_list_pos_of_pos rest hne'
      intro cur out s
      have hfold : ∀ (prefixCs : List (List α)) (hsub : ∀ c ∈ prefixCs, c ∈ cs)
          (o0 : List (List α)) (s0 : ℕ),
          let res := prefixCs.foldl (fun p c ↦ enumProductAux rest (c ++ cur) p.1 (p.2 + c.length))
            (o0, s0)
          res.1.length = o0.length + prefixCs.length * (rest.map List.length).prod ∧
          (∀ x, x ∈ res.1 ↔ x ∈ o0 ∨ ∃ c ∈ prefixCs,
            ∃ f : ∀ (i : Fin rest.length), {c' // c' ∈ rest[i.1]},
              x = (List.finRange rest.length).foldl (fun acc i ↦ (f i).1 ++ acc) (c ++ cur)) ∧
          res.2 ≤ s0 + prefixCs.length * (rest.map List.length).prod * (1 + w0 + ws.sum) := by
        intro prefixCs; induction prefixCs with
        | nil => intro _ o0 s0; simp
        | cons c0 cs' ihc =>
          intro hsub o0 s0
          have hc0_le : c0.length ≤ w0 := hbound 0 (by simp) c0 (hsub c0 List.mem_cons_self)
          obtain ⟨hl1, hm1, hs1⟩ := ih_spec (c0 ++ cur) o0 (s0 + c0.length)
          obtain ⟨hl2, hm2, hs2⟩ := ihc (fun c hc ↦ hsub c (List.mem_cons_of_mem _ hc))
            (enumProductAux rest (c0 ++ cur) o0 (s0 + c0.length)).1
            (enumProductAux rest (c0 ++ cur) o0 (s0 + c0.length)).2
          simp only [List.foldl_cons, List.length_cons]
          refine ⟨by rw [hl2, hl1]; ring, fun x ↦ ?_, ?_⟩
          · rw [hm2 x, hm1 x]
            constructor
            · rintro ((hx | ⟨f, rfl⟩) | ⟨c, hc, f, rfl⟩)
              · exact .inl hx
              · exact .inr ⟨c0, List.mem_cons_self, f, rfl⟩
              · exact .inr ⟨c, List.mem_cons_of_mem _ hc, f, rfl⟩
            · rintro (hx | ⟨c, hc, f, rfl⟩)
              · exact .inl (.inl hx)
              · rcases List.mem_cons.mp hc with rfl | hc'
                · exact .inl (.inr ⟨f, rfl⟩)
                · exact .inr ⟨c, hc', f, rfl⟩
          · have hstep1 : s0 + c0.length + (rest.map List.length).prod * (1 + ws.sum) ≤
                s0 + (rest.map List.length).prod * (1 + w0 + ws.sum) := by nlinarith
            have hstep2 := hs1.trans hstep1
            have hmul : (cs'.length + 1) * (rest.map List.length).prod * (1 + w0 + ws.sum) =
                (rest.map List.length).prod * (1 + w0 + ws.sum) +
                cs'.length * (rest.map List.length).prod * (1 + w0 + ws.sum) := by ring
            have hs_fin : (enumProductAux rest (c0 ++ cur) o0 (s0 + c0.length)).2 +
                cs'.length * (rest.map List.length).prod * (1 + w0 + ws.sum) ≤
                s0 + (cs'.length + 1) * (rest.map List.length).prod * (1 + w0 + ws.sum) := by
              rw [hmul]; omega
            exact hs2.trans hs_fin
      obtain ⟨hl, hm, hs⟩ := hfold cs (fun _ h ↦ h) out s
      dsimp only [enumProductAux]
      refine ⟨by simpa [List.map_cons, List.prod_cons] using hl, fun x ↦ ?_,
        by simpa [List.map_cons, List.prod_cons, List.sum_cons, add_assoc] using hs⟩
      rw [hm x]
      have hfold_step : ∀ (h : ∀ i : Fin (cs :: rest).length, {c' // c' ∈ (cs :: rest)[i.1]}),
          (List.finRange (cs :: rest).length).foldl (fun acc i ↦ (h i).1 ++ acc) cur =
            (List.finRange rest.length).foldl (fun acc j ↦ (h j.succ).1 ++ acc)
              ((h 0).1 ++ cur) := fun h ↦ by
        have hfr : List.finRange (cs :: rest).length =
            ((0 : Fin (rest.length + 1)) :: (List.finRange rest.length).map Fin.succ :
              List (Fin (cs :: rest).length)) :=
          List.finRange_succ
        rw [hfr, List.foldl_cons, List.foldl_map]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨c, hc, f, rfl⟩
        let g : ∀ i : Fin (cs :: rest).length, {c' // c' ∈ (cs :: rest)[i.1]} :=
          Fin.cases ⟨c, hc⟩ f
        refine ⟨g, ?_⟩
        rw [hfold_step g]
        simp only [g, Fin.cases_zero, Fin.cases_succ]
      · rintro ⟨f, rfl⟩
        refine ⟨(f 0).1, (f 0).2, fun j ↦ f j.succ, ?_⟩
        exact hfold_step f

private lemma foldl_append_nodup_mem {α : Type*} :
    ∀ (L : List (List α)) (cur : List α),
      cur.Nodup → (∀ c ∈ L, c.Nodup) →
      (∀ c ∈ L, List.Disjoint c cur) →
      L.Pairwise List.Disjoint →
      (L.foldl (fun acc c ↦ c ++ acc) cur).Nodup ∧
      ∀ a, a ∈ L.foldl (fun acc c ↦ c ++ acc) cur ↔ a ∈ cur ∨ ∃ c ∈ L, a ∈ c
  | [], cur, hcur, _, _, _ => by simp [hcur]
  | c :: cs, cur, hcur, hnd, hdisj, hpw => by
    obtain ⟨hc_disj_cs, hpw_cs⟩ := List.pairwise_cons.mp hpw
    have hc_nd : c.Nodup := hnd c List.mem_cons_self
    have hccur_nd : (c ++ cur).Nodup :=
      List.nodup_append.mpr ⟨hc_nd, hcur, fun a ha b hb h ↦ hdisj c List.mem_cons_self ha (h ▸ hb)⟩
    have ih := foldl_append_nodup_mem cs (c ++ cur) hccur_nd
      (fun x hx ↦ hnd x (List.mem_cons_of_mem _ hx))
      (fun x hx a hax hacc ↦ by
        rcases List.mem_append.mp hacc with hac | hacur
        · exact hc_disj_cs x hx hac hax
        · exact hdisj x (List.mem_cons_of_mem _ hx) hax hacur)
      hpw_cs
    refine ⟨ih.1, fun a ↦ ?_⟩
    simp only [List.foldl_cons] at ih ⊢
    rw [ih.2 a, List.mem_append, List.exists_mem_cons_iff]; tauto

private def buildTrailChoiceTable (fam : SupportFamily) :
    List (CompZigZagTrail V) → List (List (List (V × V))) × ℕ
  | [] => ([], 0)
  | t :: ts =>
    let (cs, s1) := genTrailChoices fam t
    let (rest, s2) := buildTrailChoiceTable fam ts
    (cs :: rest, s1 + s2)

omit [Fintype V] [DecidableEq V] in
private lemma buildTrailChoiceTable_spec (fam : SupportFamily) (L : List (CompZigZagTrail V)) :
    let (tbl, s) := buildTrailChoiceTable fam L
    tbl = L.map (fun t ↦ (genTrailChoices fam t).1) ∧
    s = (L.map (fun t ↦ (genTrailChoices fam t).2)).sum := by
  induction L with
  | nil => simp [buildTrailChoiceTable]
  | cons t ts ih =>
    obtain ⟨h1, h2⟩ := ih
    simp [buildTrailChoiceTable, h1, h2]

/-- Constructive linear-delay enumeration of all `fam`-admissible arc-lists of `N` (`𝒜_N`, `ℬ_N`,
or `𝒞_N`), returning `(arcLists, steps)`. Each arc-list in `arcLists` is duplicate-free and
defines a unique support network `ofArcSet (arcs.toFinset : Set (V × V))` in the chosen family. -/
def enumSupportArcLists {N : Digraph V} (fam : SupportFamily) (S : SparseDigraphAdj N) :
    List (List (V × V)) × ℕ :=
  let (trails, sDecomp) := compZigZagDecomp S
  let (tbl, sTbl) := buildTrailChoiceTable fam trails
  enumProductAux tbl [] [] (sDecomp + sTbl)

private lemma prod_ge_elem : ∀ {L : List ℕ}, (∀ x ∈ L, 1 ≤ x) → ∀ x ∈ L, x ≤ L.prod
  | [], _, _, hx => by cases hx
  | a :: t, hpos, x, hx => by
    have hpos_t : ∀ y ∈ t, 1 ≤ y := fun y hy ↦ hpos y (List.mem_cons_of_mem _ hy)
    have hpt : 1 ≤ t.prod := by
      clear hx hpos
      induction t with
      | nil => simp
      | cons b bs ihb =>
        have h1 := hpos_t b List.mem_cons_self
        have h2 := ihb (fun y hy ↦ hpos_t y (List.mem_cons_of_mem _ hy))
        simp only [List.prod_cons]; nlinarith
    rcases List.mem_cons.mp hx with rfl | hxt
    · simp only [List.prod_cons]; nlinarith
    · have h1 := hpos a List.mem_cons_self
      have h2 := prod_ge_elem hpos_t x hxt
      simp only [List.prod_cons]; nlinarith

/-- Full specification of `enumSupportArcLists`: duplicate-free exact enumeration of
`supportFamilyFinset fam N` (`𝒜_N`, `ℬ_N`, or `𝒞_N`) with every emitted arc-list duplicate-free
and total step bound `≤ 19 * |𝒳_N| * |E(N)|` (`O(|E(N)|)` linear delay per output). -/
theorem enumSupportArcLists_spec {N : Digraph V} (fam : SupportFamily) (S : SparseDigraphAdj N)
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let (arcLists, steps) := enumSupportArcLists fam S
    let famFin := supportFamilyFinset fam N
    (∀ L ∈ arcLists, L.Nodup ∧ (L.toFinset : Set (V × V)) ⊆ N.arcSet ∧
      ofArcSet (L.toFinset : Set (V × V)) ∈ famFin) ∧
    (arcLists.map (fun L ↦ ofArcSet (L.toFinset : Set (V × V)))).Nodup ∧
    (∀ G : Digraph V, G ∈ famFin ↔
      ∃ L ∈ arcLists, ofArcSet (L.toFinset : Set (V × V)) = G) ∧
    arcLists.length = famFin.card ∧
    1 ≤ famFin.card ∧
    steps ≤ 19 * famFin.card * N.arcCount := by
  classical
  obtain ⟨ht_mem, hnd, hcov, hlen, hkind, hadj, hs_lo, hs_hi⟩ := compZigZagDecomp_spec S hN
  set dec := compZigZagDecomp S
  set tbl := (buildTrailChoiceTable fam dec.1).1
  set sTbl := (buildTrailChoiceTable fam dec.1).2
  obtain ⟨htbl_eq, hsTbl_eq⟩ := buildTrailChoiceTable_spec fam dec.1
  have htbl_eq' : tbl = dec.1.map (fun t ↦ (genTrailChoices fam t).1) := htbl_eq
  have hsTbl_eq' : sTbl = (dec.1.map (fun t ↦ (genTrailChoices fam t).2)).sum := hsTbl_eq
  have htbl_len : tbl.length = dec.1.length := by rw [htbl_eq', List.length_map]
  have hsub_all : ∀ t ∈ dec.1, ∀ e ∈ t.edgeList, e ∈ N.arcSet := fun t ht _ he ↦
    t.mem_arcSet_of_mem_edgeList (hlen t ht) he
  have htr_spec : ∀ t ∈ dec.1,
      let (cs, s) := genTrailChoices fam t
      (cs.map List.toFinset).Nodup ∧ 1 ≤ cs.length ∧
      (∀ c ∈ cs, c.Nodup ∧ c.length ≤ t.edgeList.length ∧ ∀ e ∈ c, e ∈ t.edgeList) ∧
      (∀ S' : Finset (V × V), IsFamAdmissibleOn fam N (t.toSubdigraph N) (S' : Set (V × V)) ↔
        ∃ c ∈ cs, c.toFinset = S') ∧
      s ≤ 5 * cs.length * t.edgeList.length := fun t ht ↦
    genTrailChoices_spec hN fam (ht_mem t ht) (hlen t ht) (hkind t ht) (hadj t ht)
  have hw_len : tbl.length = (dec.1.map fun t ↦ t.edgeList.length).length := by
    rw [htbl_len, List.length_map]
  have htbl_ne : ∀ cs ∈ tbl, 1 ≤ cs.length := fun cs hcs ↦ by
    rw [htbl_eq', List.mem_map] at hcs
    obtain ⟨t, ht, rfl⟩ := hcs; exact (htr_spec t ht).2.1
  have htbl_bnd : ∀ (i : ℕ) (hi : i < tbl.length), ∀ c ∈ tbl[i],
      c.length ≤ (dec.1.map fun t ↦ t.edgeList.length)[i]'(hw_len ▸ hi) := fun i hi c hc ↦ by
    have hi' : i < dec.1.length := htbl_len ▸ hi
    have hti : tbl[i] = (genTrailChoices fam dec.1[i]).1 := by simp [htbl_eq']
    rw [hti] at hc
    simpa using ((htr_spec dec.1[i] (List.getElem_mem hi')).2.2.1 c hc).2.1
  obtain ⟨hprod_len, hprod_mem, hprod_steps⟩ := enumProductAux_spec tbl
    (dec.1.map fun t ↦ t.edgeList.length) hw_len htbl_ne htbl_bnd [] [] (dec.2 + sTbl)
  set arcLists := (enumProductAux tbl [] [] (dec.2 + sTbl)).1
  set steps := (enumProductAux tbl [] [] (dec.2 + sTbl)).2
  have hsum_edges : (dec.1.map fun t ↦ t.edgeList.length).sum = N.arcCount := by
    have hfin : (dec.1.map (CompZigZagTrail.toSubdigraph N)).toFinset = zigZagDecomp N := by
      ext Z; rw [List.mem_toFinset, List.mem_map, hcov Z]
    have hmap : dec.1.map (fun t ↦ (t.toSubdigraph N).edgeCount) =
        (dec.1.map (CompZigZagTrail.toSubdigraph N)).map Subdigraph.edgeCount := by
      rw [List.map_map]; rfl
    have hcongr : (dec.1.map fun t ↦ (t.toSubdigraph N).edgeCount).sum =
        (dec.1.map fun t ↦ t.edgeList.length).sum := by
      congr 1; exact List.map_congr_left fun t ht ↦ hlen t ht
    rw [← hcongr, hmap, ← List.sum_toFinset _ hnd, hfin]
    exact hN.sum_edgeCount_zigZagDecomp
  have htr_disj : dec.1.Pairwise fun t₁ t₂ ↦ List.Disjoint t₁.edgeList t₂.edgeList := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij e he₁ he₂
    have hZ₁ := ht_mem dec.1[i] (List.getElem_mem hi)
    have hZ₂ := ht_mem dec.1[j] (List.getElem_mem hj)
    have heZ₁ : e ∈ (dec.1[i].toSubdigraph N).edgeSet :=
      (CompZigZagTrail.mem_edgeSet_toSubdigraph (hsub_all _ (List.getElem_mem hi))).mpr he₁
    have heZ₂ : e ∈ (dec.1[j].toSubdigraph N).edgeSet :=
      (CompZigZagTrail.mem_edgeSet_toSubdigraph (hsub_all _ (List.getElem_mem hj))).mpr he₂
    have hZeq : dec.1[i].toSubdigraph N = dec.1[j].toSubdigraph N :=
      (hN.isDecomposition_zigZagDecomp.existsUnique_mem_edgeSet
        (hsub_all _ (List.getElem_mem hi) e he₁)).unique ⟨hZ₁, heZ₁⟩ ⟨hZ₂, heZ₂⟩
    have hnd_i : (dec.1.map (CompZigZagTrail.toSubdigraph N))[i]'(by simpa using hi) =
        (dec.1.map (CompZigZagTrail.toSubdigraph N))[j]'(by simpa using hj) := by
      simpa using hZeq
    have heq_idx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) hnd_i)
    change i = j at heq_idx
    omega
  have hfam_iff : ∀ S' : Set (V × V), S' ⊆ N.arcSet →
      (ofArcSet S' ∈ supportFamilyFinset fam N ↔ IsFamAdmissible fam N S') := fun S' hS' ↦ by
    cases fam
    · have h := hN.isSupportNetwork_edgeInduce_iff hS'
      rw [spanningCoe_edgeInduce_of_subset hS'] at h
      rw [supportFamilyFinset_all]
      exact ⟨fun hm ↦ h.mp ⟨by
        have hsup := mem_supportNetworks_iff.mp hm
        have := hsup.isSpanning_edgeInduce
        rwa [arcSet_ofArcSet] at this, hm⟩, fun ha ↦ (h.mpr ha).2⟩
    · have h := hN.isMinimalSupportNetwork_edgeInduce_iff hS'
      rw [spanningCoe_edgeInduce_of_subset hS'] at h
      rw [supportFamilyFinset_minimal]
      exact ⟨fun hm ↦ h.mp ⟨by
        have hsup := (mem_minimalSupportNetworks_iff.mp hm).prop
        have := hsup.isSpanning_edgeInduce
        rwa [arcSet_ofArcSet] at this, hm⟩, fun ha ↦ (h.mpr ha).2⟩
    · have h := hN.isMinimumSupportNetwork_edgeInduce_iff hS'
      rw [spanningCoe_edgeInduce_of_subset hS'] at h
      rw [supportFamilyFinset_minimum]
      exact ⟨fun hm ↦ h.mp ⟨by
        have hsup := (mem_minimumSupportNetworks_iff.mp hm).1
        have := hsup.isSpanning_edgeInduce
        rwa [arcSet_ofArcSet] at this, hm⟩, fun ha ↦ (h.mpr ha).2⟩
  have hfam_prod : ∀ S' : Set (V × V), S' ⊆ N.arcSet →
      (IsFamAdmissible fam N S' ↔
        ∀ Z ∈ zigZagDecomp N, IsFamAdmissibleOn fam N Z (S' ∩ Z.edgeSet)) := fun S' hS' ↦ by
    cases fam
    · exact hN.isAAdmissible_iff_forall_zigZagDecomp hS'
    · exact hN.isBAdmissible_iff_forall_zigZagDecomp hS'
    · exact hN.isCAdmissible_iff_forall_zigZagDecomp hS'
  have hsound : ∀ L ∈ arcLists, L.Nodup ∧ (L.toFinset : Set (V × V)) ⊆ N.arcSet ∧
      ofArcSet (L.toFinset : Set (V × V)) ∈ supportFamilyFinset fam N := by
    intro L hL
    obtain ⟨f, rfl⟩ := ((hprod_mem L).mp hL).resolve_left (by simp)
    let csList : List (List (V × V)) := (List.finRange tbl.length).map (fun i ↦ (f i).1)
    have hfold_eq : (List.finRange tbl.length).foldl (fun acc i ↦ (f i).1 ++ acc) [] =
        csList.foldl (fun acc c ↦ c ++ acc) [] := by simp [csList, List.foldl_map]
    have hget_f : ∀ i : Fin tbl.length,
        let ti := dec.1[i.1]'(htbl_len ▸ i.2)
        (f i).1 ∈ (genTrailChoices fam ti).1 := fun i ↦ by
      have hm := (f i).2; simp only [htbl_eq', List.getElem_map] at hm; exact hm
    have hcs_nd : ∀ c ∈ csList, c.Nodup := fun c hc ↦ by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      have hi' : i.1 < dec.1.length := htbl_len ▸ i.2
      exact ((htr_spec dec.1[i.1] (List.getElem_mem hi')).2.2.1 _ (hget_f i)).1
    have hcs_pw : csList.Pairwise List.Disjoint := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab e hea heb
      have ha' : a < tbl.length := by simpa [csList] using ha
      have hb' : b < tbl.length := by simpa [csList] using hb
      have ha_d : a < dec.1.length := htbl_len ▸ ha'
      have hb_d : b < dec.1.length := htbl_len ▸ hb'
      have hfr_get : ∀ (k : ℕ) (hk : k < tbl.length) (hk' : k < (List.finRange tbl.length).length),
          (List.finRange tbl.length)[k]'hk' = ⟨k, hk⟩ := fun k _ _ ↦
        Fin.ext (by simp [List.getElem_finRange])
      simp only [csList, List.getElem_map] at hea heb
      rw [hfr_get a ha'] at hea
      rw [hfr_get b hb'] at heb
      have he_ta : e ∈ dec.1[a].edgeList :=
        ((htr_spec _ (List.getElem_mem ha_d)).2.2.1 _ (hget_f ⟨a, ha'⟩)).2.2 e hea
      have he_tb : e ∈ dec.1[b].edgeList :=
        ((htr_spec _ (List.getElem_mem hb_d)).2.2.1 _ (hget_f ⟨b, hb'⟩)).2.2 e heb
      exact List.pairwise_iff_getElem.mp htr_disj a b ha_d hb_d hab he_ta he_tb
    obtain ⟨hL_nd, hL_mem⟩ := foldl_append_nodup_mem csList [] List.nodup_nil hcs_nd
      (fun _ _ _ _ h ↦ by cases h) hcs_pw
    rw [hfold_eq]
    have hL_sub : ((csList.foldl (fun acc c ↦ c ++ acc) []).toFinset : Set (V × V)) ⊆ N.arcSet := by
      intro e he
      rw [Finset.mem_coe, List.mem_toFinset, hL_mem e] at he
      obtain ⟨c, hc, hec⟩ := he.resolve_left (by simp)
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      have hi' : i.1 < dec.1.length := htbl_len ▸ i.2
      exact hsub_all _ (List.getElem_mem hi') e
        (((htr_spec _ (List.getElem_mem hi')).2.2.1 _ (hget_f i)).2.2 e hec)
    refine ⟨hL_nd, hL_sub, (hfam_iff _ hL_sub).mpr ((hfam_prod _ hL_sub).mpr fun Z hZ ↦ ?_)⟩
    obtain ⟨t, ht, rfl⟩ := (hcov Z).mp hZ
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ht
    have hidx_t : idx < tbl.length := htbl_len.symm ▸ hidx
    have hinter : ((csList.foldl (fun acc c ↦ c ++ acc) []).toFinset : Set (V × V)) ∩
        (dec.1[idx].toSubdigraph N).edgeSet = ((f ⟨idx, hidx_t⟩).1.toFinset : Set (V × V)) := by
      ext e
      simp only [Set.mem_inter_iff, Finset.mem_coe, List.mem_toFinset, hL_mem e,
        CompZigZagTrail.mem_edgeSet_toSubdigraph (hsub_all _ (List.getElem_mem hidx))]
      constructor
      · rintro ⟨heL, he_t⟩
        obtain ⟨c, hc, hec⟩ := heL.resolve_left (by simp)
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
        have hj' : j.1 < dec.1.length := htbl_len ▸ j.2
        have he_tj : e ∈ dec.1[j.1].edgeList :=
          ((htr_spec _ (List.getElem_mem hj')).2.2.1 _ (hget_f j)).2.2 e hec
        have hjeq : j.1 = idx := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact List.pairwise_iff_getElem.mp htr_disj j.1 idx hj' hidx hlt he_tj he_t
          · exact List.pairwise_iff_getElem.mp htr_disj idx j.1 hidx hj' hlt he_t he_tj
        have hjfin : j = ⟨idx, hidx_t⟩ := Fin.ext hjeq
        exact hjfin ▸ hec
      · intro hef
        exact ⟨.inr ⟨(f ⟨idx, hidx_t⟩).1, List.mem_map.mpr ⟨⟨idx, hidx_t⟩, List.mem_finRange _,
          rfl⟩,
          hef⟩, ((htr_spec _ (List.getElem_mem hidx)).2.2.1 _ (hget_f ⟨idx, hidx_t⟩)).2.2 e hef⟩
    rw [hinter]
    exact ((htr_spec _ (List.getElem_mem hidx)).2.2.2.1 _).mpr ⟨(f ⟨idx, hidx_t⟩).1, hget_f ⟨idx,
      hidx_t⟩, rfl⟩
  have hsurj : ∀ G : Digraph V, G ∈ supportFamilyFinset fam N →
      ∃ L ∈ arcLists, ofArcSet (L.toFinset : Set (V × V)) = G := by
    intro G hG
    have hG_sup : IsSupportNetwork N G := by
      cases fam
      · rw [supportFamilyFinset_all] at hG; exact mem_supportNetworks_iff.mp hG
      · rw [supportFamilyFinset_minimal] at hG; exact (mem_minimalSupportNetworks_iff.mp hG).prop
      · rw [supportFamilyFinset_minimum] at hG; exact (mem_minimumSupportNetworks_iff.mp hG).1
    have hG_sub : G.arcSet ⊆ N.arcSet := fun _ he ↦ hG_sup.le he
    have hG_adm : IsFamAdmissible fam N G.arcSet :=
      (hfam_iff G.arcSet hG_sub).mp (by rwa [ofArcSet_arcSet])
    have hG_loc := (hfam_prod G.arcSet hG_sub).mp hG_adm
    have hchoice : ∀ i : Fin tbl.length,
        ∃ c : {c' // c' ∈ tbl[i.1]},
          (c.1.toFinset : Set (V × V)) =
            G.arcSet ∩ ((dec.1[i.1]'(htbl_len ▸ i.2)).toSubdigraph N).edgeSet := fun i ↦ by
      have hi' : i.1 < dec.1.length := htbl_len ▸ i.2
      set ti := dec.1[i.1]
      have hloc := hG_loc (ti.toSubdigraph N) (ht_mem ti (List.getElem_mem hi'))
      let Sloc : Finset (V × V) := arcFinset G ∩ (ti.toSubdigraph N).edgeFinset
      have hSloc_coe : (Sloc : Set (V × V)) = G.arcSet ∩ (ti.toSubdigraph N).edgeSet := by
        ext e; simp [Sloc]
      obtain ⟨c, hc, hceq⟩ :=
        ((htr_spec ti (List.getElem_mem hi')).2.2.2.1 Sloc).mp (hSloc_coe.symm ▸ hloc)
      have hc_tbl : c ∈ tbl[i.1] := by
        simp only [htbl_eq', List.getElem_map]; exact hc
      exact ⟨⟨c, hc_tbl⟩, by rw [hceq, hSloc_coe]⟩
    choose f hf using hchoice
    let L := (List.finRange tbl.length).foldl (fun acc i ↦ (f i).1 ++ acc) []
    have hL_in : L ∈ arcLists := (hprod_mem L).mpr (.inr ⟨f, rfl⟩)
    refine ⟨L, hL_in, ?_⟩
    have hL_set : (L.toFinset : Set (V × V)) = G.arcSet := by
      let csList : List (List (V × V)) := (List.finRange tbl.length).map (fun i ↦ (f i).1)
      have hfold_eq : L = csList.foldl (fun acc c ↦ c ++ acc) [] := by
        simp [L, csList, List.foldl_map]
      have hmem_L : ∀ e, e ∈ L ↔ ∃ i : Fin tbl.length, e ∈ (f i).1 := fun e ↦ by
        have hmem_fold : ∀ (M : List (List (V × V))) (cur : List (V × V)),
            e ∈ M.foldl (fun acc c ↦ c ++ acc) cur ↔ e ∈ cur ∨ ∃ c ∈ M, e ∈ c := by
          intro M; induction M with
          | nil => intro cur; simp
          | cons c cs ih =>
            intro cur; simp only [List.foldl_cons, ih (c ++ cur), List.mem_append,
              List.exists_mem_cons_iff]; tauto
        rw [hfold_eq, hmem_fold]
        simp only [List.not_mem_nil, false_or, csList, List.mem_map, List.mem_finRange, true_and]
        exact ⟨fun ⟨_, ⟨i, rfl⟩, h⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨_, ⟨i, rfl⟩, h⟩⟩
      ext e; simp only [Finset.mem_coe, List.mem_toFinset, hmem_L]
      constructor
      · rintro ⟨i, hi⟩
        have hmem : e ∈ ((f i).1.toFinset : Set (V × V)) := by simp [hi]
        rw [hf i] at hmem; exact hmem.1
      · intro heG
        obtain ⟨Z, ⟨hZ, heZ⟩, _⟩ :=
          hN.isDecomposition_zigZagDecomp.existsUnique_mem_edgeSet (hG_sub heG)
        obtain ⟨t, ht, rfl⟩ := (hcov Z).mp hZ
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ht
        have hidx_t : idx < tbl.length := htbl_len.symm ▸ hidx
        have hmem : e ∈ ((f ⟨idx, hidx_t⟩).1.toFinset : Set (V × V)) := by
          rw [hf ⟨idx, hidx_t⟩]; exact ⟨heG, heZ⟩
        exact ⟨⟨idx, hidx_t⟩, by simpa using hmem⟩
    rw [hL_set, ofArcSet_arcSet]
  have hcard_prod : (tbl.map List.length).prod = (supportFamilyFinset fam N).card := by
    have hcard_tr : ∀ t ∈ dec.1, (genTrailChoices fam t).1.length =
        Fintype.card {S' : Finset (V × V) //
          IsFamAdmissibleOn fam N (t.toSubdigraph N) (S' : Set (V × V))} := fun t ht ↦ by
      obtain ⟨hnd_c, -, -, hcov_c, -⟩ := htr_spec t ht
      have hfin_eq : ((genTrailChoices fam t).1.map List.toFinset).toFinset =
          Finset.univ.filter (fun S' : Finset (V × V) ↦
            IsFamAdmissibleOn fam N (t.toSubdigraph N) (S' : Set (V × V))) := by
        ext S'; simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact (hcov_c S').symm
      have hnd_c' : ((genTrailChoices fam t).1.map List.toFinset).Nodup := hnd_c
      rw [Fintype.card_subtype, ← hfin_eq, List.toFinset_card_of_nodup hnd_c', List.length_map]
    have hmap_len : tbl.map List.length =
        dec.1.map (fun t ↦ (genTrailChoices fam t).1.length) := by
      rw [htbl_eq', List.map_map]; rfl
    rw [hmap_len]
    have hfin_z : (dec.1.map (CompZigZagTrail.toSubdigraph N)).toFinset = zigZagDecomp N := by
      ext Z; rw [List.mem_toFinset, List.mem_map, hcov Z]
    have hprod_eq : (dec.1.map fun t ↦ (genTrailChoices fam t).1.length).prod =
        ∏ Z ∈ zigZagDecomp N,
          Fintype.card {S' : Finset (V × V) // IsFamAdmissibleOn fam N Z (S' : Set (V × V))} := by
      rw [← hfin_z, List.prod_toFinset _ hnd, List.map_map]
      congr 1; exact List.map_congr_left fun t ht ↦ hcard_tr t ht
    rw [hprod_eq]
    have hcard_fam : (supportFamilyFinset fam N).card =
        Fintype.card {S' : Finset (V × V) // IsFamAdmissible fam N (S' : Set (V × V))} := by
      rw [← Fintype.card_coe]
      cases fam
      · rw [supportFamilyFinset_all]
        exact (Fintype.card_congr hN.aAdmissibleEquivSupportNetworks).symm
      · rw [supportFamilyFinset_minimal]
        exact (Fintype.card_congr hN.bAdmissibleEquivMinimalSupportNetworks).symm
      · rw [supportFamilyFinset_minimum]
        exact (Fintype.card_congr hN.cAdmissibleEquivMinimumSupportNetworks).symm
    rw [hcard_fam]
    -- Use direct product bijection for each family
    let fProd : {S' : Finset (V × V) // IsFamAdmissible fam N (S' : Set (V × V))} →
        ∀ Z : zigZagDecomp N,
          {S' : Finset (V × V) // IsFamAdmissibleOn fam N Z.1 (S' : Set (V × V))} :=
      fun S' Z ↦ ⟨S'.1 ∩ Z.1.edgeFinset, by
        have hsub : (S'.1 : Set (V × V)) ⊆ N.arcSet := by
          cases fam
          · exact S'.2.subset_arcSet
          · exact S'.2.isAAdmissible.subset_arcSet
          · exact S'.2.isAAdmissible.subset_arcSet
        have hcoe : ((S'.1 ∩ Z.1.edgeFinset : Finset (V × V)) : Set (V × V)) =
            (S'.1 : Set (V × V)) ∩ Z.1.edgeSet := by
          ext e; simp
        rw [hcoe]; exact (hfam_prod _ hsub).mp S'.2 Z.1 Z.2⟩
    have hf_bij : Function.Bijective fProd := by
      constructor
      · intro S₁ S₂ h12; apply Subtype.ext; ext e
        have hsub₁ : (S₁.1 : Set (V × V)) ⊆ N.arcSet := by
          cases fam
          · exact S₁.2.subset_arcSet
          · exact S₁.2.isAAdmissible.subset_arcSet
          · exact S₁.2.isAAdmissible.subset_arcSet
        have hsub₂ : (S₂.1 : Set (V × V)) ⊆ N.arcSet := by
          cases fam
          · exact S₂.2.subset_arcSet
          · exact S₂.2.isAAdmissible.subset_arcSet
          · exact S₂.2.isAAdmissible.subset_arcSet
        constructor <;> intro he
        · obtain ⟨Z, ⟨hZ, heZ⟩, _⟩ := hN.isDecomposition_zigZagDecomp.existsUnique_mem_edgeSet
            (hsub₁ he)
          have h := congrArg (fun x ↦ e ∈ x.1) (congrFun h12 ⟨Z, hZ⟩)
          have heZ' : e ∈ Z.edgeFinset := Z.mem_edgeFinset_iff.mpr (Z.mem_edgeSet_iff.mp heZ)
          exact (Finset.mem_inter.mp (h.mp (Finset.mem_inter.mpr ⟨he, heZ'⟩))).1
        · obtain ⟨Z, ⟨hZ, heZ⟩, _⟩ := hN.isDecomposition_zigZagDecomp.existsUnique_mem_edgeSet
            (hsub₂ he)
          have h := congrArg (fun x ↦ e ∈ x.1) (congrFun h12 ⟨Z, hZ⟩)
          have heZ' : e ∈ Z.edgeFinset := Z.mem_edgeFinset_iff.mpr (Z.mem_edgeSet_iff.mp heZ)
          exact (Finset.mem_inter.mp (h.mpr (Finset.mem_inter.mpr ⟨he, heZ'⟩))).1
      · intro g
        let Sunion : Finset (V × V) := (zigZagDecomp N).attach.biUnion (fun Z ↦ (g Z).1)
        have hsub : (Sunion : Set (V × V)) ⊆ N.arcSet := fun e he ↦ by
          rw [Finset.mem_coe, Finset.mem_biUnion] at he
          obtain ⟨Z, _, heZ⟩ := he
          have hloc_sub : ((g Z).1 : Set (V × V)) ⊆ Z.1.edgeSet := by
            cases fam
            · exact (g Z).2.subset_edgeSet
            · exact (g Z).2.isAAdmissibleOn.subset_edgeSet
            · exact (g Z).2.isAAdmissibleOn.subset_edgeSet
          exact Z.1.edgeSet_subset_arcSet (hloc_sub heZ)
        have hinter_Z : ∀ Z : zigZagDecomp N, Sunion ∩ Z.1.edgeFinset = (g Z).1 := fun Z ↦ by
          ext e; simp only [Sunion, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_attach,
            true_and]
          constructor
          · rintro ⟨⟨Z', heZ'⟩, heZ⟩
            have hloc_sub : ((g Z').1 : Set (V × V)) ⊆ Z'.1.edgeSet := by
              cases fam
              · exact (g Z').2.subset_edgeSet
              · exact (g Z').2.isAAdmissibleOn.subset_edgeSet
              · exact (g Z').2.isAAdmissibleOn.subset_edgeSet
            have he_e' : e ∈ Z'.1.edgeSet := hloc_sub heZ'
            have he_e : e ∈ Z.1.edgeSet := Z.1.mem_edgeSet_iff.mpr (Z.1.mem_edgeFinset_iff.mp heZ)
            have hZeq : Z' = Z := Subtype.ext
              ((hN.isDecomposition_zigZagDecomp.existsUnique_mem_edgeSet
                (Z.1.edgeSet_subset_arcSet he_e)).unique ⟨Z'.2, he_e'⟩ ⟨Z.2, he_e⟩)
            exact hZeq ▸ heZ'
          · intro he
            have hloc_sub : ((g Z).1 : Set (V × V)) ⊆ Z.1.edgeSet := by
              cases fam
              · exact (g Z).2.subset_edgeSet
              · exact (g Z).2.isAAdmissibleOn.subset_edgeSet
              · exact (g Z).2.isAAdmissibleOn.subset_edgeSet
            exact ⟨⟨Z, he⟩, Z.1.mem_edgeFinset_iff.mpr (Z.1.mem_edgeSet_iff.mp (hloc_sub he))⟩
        refine ⟨⟨Sunion, (hfam_prod _ hsub).mpr fun Z hZ ↦ ?_⟩, ?_⟩
        · have hcoe : (Sunion : Set (V × V)) ∩ Z.edgeSet = ((g ⟨Z, hZ⟩).1 : Set (V × V)) := by
            rw [← hinter_Z ⟨Z, hZ⟩]; ext e; simp
          rw [hcoe]; exact (g ⟨Z, hZ⟩).2
        · funext Z; exact Subtype.ext (hinter_Z Z)
    rw [Fintype.card_of_bijective hf_bij, Fintype.card_pi, ← Finset.prod_coe_sort]
  have hlen_eq : arcLists.length = (supportFamilyFinset fam N).card := by
    rw [hprod_len, List.length_nil, zero_add, hcard_prod]
  have hmap_nodup : (arcLists.map (fun L ↦ ofArcSet (L.toFinset : Set (V × V)))).Nodup := by
    let M := arcLists.map (fun L ↦ ofArcSet (L.toFinset : Set (V × V)))
    have htoFin : M.toFinset = supportFamilyFinset fam N := by
      ext G; simp only [M, List.mem_toFinset, List.mem_map]
      exact ⟨by rintro ⟨L, hL, rfl⟩; exact (hsound L hL).2.2, hsurj G⟩
    have hcard_le : M.length ≤ M.toFinset.card := by
      rw [htoFin, List.length_map, hlen_eq]
    by_contra hnd_M
    have hsub := List.dedup_sublist M
    have heq : M.dedup.toFinset = M.toFinset := List.toFinset_dedup
    have hcard_d : M.dedup.length = M.toFinset.card := by
      rw [← heq, List.toFinset_card_of_nodup (List.nodup_dedup M)]
    have hlen_d : M.dedup.length = M.length :=
      le_antisymm hsub.length_le (hcard_d ▸ hcard_le)
    exact hnd_M (List.dedup_eq_self.mp (hsub.eq_of_length hlen_d))
  have hcard_pos : 1 ≤ (supportFamilyFinset fam N).card := by
    rw [← hcard_prod]
    have hprod_pos : ∀ L : List (List (List (V × V))), (∀ cs ∈ L, 1 ≤ cs.length) →
        1 ≤ (L.map List.length).prod := by
      intro L; induction L with
      | nil => intro _; simp
      | cons cs rest ih =>
        intro hne
        have h1 := hne cs List.mem_cons_self
        have h2 := ih (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.prod_cons]; nlinarith
    exact hprod_pos tbl htbl_ne
  have hsTbl_le : sTbl ≤ 5 * (supportFamilyFinset fam N).card * N.arcCount := by
    rw [hsTbl_eq']
    have hle_sum : (dec.1.map (fun t ↦ (genTrailChoices fam t).2)).sum ≤
        (dec.1.map (fun t ↦ 5 * (supportFamilyFinset fam N).card * t.edgeList.length)).sum := by
      have hpos_lens : ∀ x ∈ tbl.map List.length, 1 ≤ x := fun x hx ↦ by
        obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hx; exact htbl_ne cs hcs
      have hle_t : ∀ t ∈ dec.1, (genTrailChoices fam t).2 ≤
          5 * (supportFamilyFinset fam N).card * t.edgeList.length := fun t ht ↦ by
        have h1 := (htr_spec t ht).2.2.2.2
        have hmem_l : (genTrailChoices fam t).1.length ∈ tbl.map List.length :=
          List.mem_map.mpr ⟨(genTrailChoices fam t).1,
            by rw [htbl_eq']; exact List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩
        have h2 : (genTrailChoices fam t).1.length ≤ (supportFamilyFinset fam N).card :=
          hcard_prod ▸ prod_ge_elem hpos_lens _ hmem_l
        have hmul : 5 * (genTrailChoices fam t).1.length * t.edgeList.length ≤
            5 * (supportFamilyFinset fam N).card * t.edgeList.length := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
        exact h1.trans hmul
      have hsum_mono : ∀ (L : List (CompZigZagTrail V)),
          (∀ t ∈ L, (genTrailChoices fam t).2 ≤
            5 * (supportFamilyFinset fam N).card * t.edgeList.length) →
          (L.map (fun t ↦ (genTrailChoices fam t).2)).sum ≤
            (L.map (fun t ↦ 5 * (supportFamilyFinset fam N).card * t.edgeList.length)).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons t ts ih =>
          intro hL
          have h1 := hL t List.mem_cons_self
          have h2 := ih (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons]; omega
      exact hsum_mono dec.1 hle_t
    have hsum_mul : ∀ (c : ℕ) (L : List ℕ), (L.map (c * ·)).sum = c * L.sum := fun c L ↦ by
      induction L with | nil => simp | cons a t ih => simp [ih, Nat.mul_add]
    have hfactor :
        (dec.1.map (fun t ↦ 5 * (supportFamilyFinset fam N).card * t.edgeList.length)).sum =
          5 * (supportFamilyFinset fam N).card * N.arcCount := by
      rw [← hsum_edges, ← hsum_mul, List.map_map]; rfl
    omega
  have hsteps_le : steps ≤ 19 * (supportFamilyFinset fam N).card * N.arcCount := by
    have h1 := hN.one_le_arcCount
    rw [hsum_edges, hcard_prod] at hprod_steps
    nlinarith
  refine ⟨hsound, hmap_nodup, fun G ↦ ⟨hsurj G, by rintro ⟨L, hL, rfl⟩; exact (hsound L hL).2.2⟩,
    hlen_eq, hcard_pos, hsteps_le⟩

/-- Linear-delay enumeration of all support networks `𝒜_N`, returning `(networks, steps)`. -/
def enumSupportNetworks {N : Digraph V} (S : SparseDigraphAdj N) : List (Digraph V) × ℕ :=
  let (ls, steps) := enumSupportArcLists .all S
  (ls.map (fun L ↦ ofArcSet (L.toFinset : Set (V × V))), steps)

/-- Linear-delay enumeration of all minimal support networks `ℬ_N`,
returning `(networks, steps)`. -/
def enumMinimalSupportNetworks {N : Digraph V} (S : SparseDigraphAdj N) :
    List (Digraph V) × ℕ :=
  let (ls, steps) := enumSupportArcLists .minimal S
  (ls.map (fun L ↦ ofArcSet (L.toFinset : Set (V × V))), steps)

/-- Linear-delay enumeration of all minimum support networks `𝒞_N`,
returning `(networks, steps)`. -/
def enumMinimumSupportNetworks {N : Digraph V} (S : SparseDigraphAdj N) :
    List (Digraph V) × ℕ :=
  let (ls, steps) := enumSupportArcLists .minimum S
  (ls.map (fun L ↦ ofArcSet (L.toFinset : Set (V × V))), steps)

/-- Duplicate-free exact enumeration specification for `𝒜_N` with amortized linear delay in
`O(|𝒜_N| · |E(N)|)` total steps (`≤ 19 * |𝒜_N| * |E(N)|`). -/
theorem enumSupportNetworks_spec {N : Digraph V} (S : SparseDigraphAdj N)
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let (out, steps) := enumSupportNetworks S
    out.Nodup ∧ (∀ G : Digraph V, G ∈ out ↔ G ∈ supportNetworks N) ∧
    out.length = (supportNetworks N).card ∧
    steps ≤ 19 * (supportNetworks N).card * N.arcCount := by
  obtain ⟨-, hnd, hmem, hlen, -, hst⟩ := enumSupportArcLists_spec .all S hN
  rw [supportFamilyFinset_all] at hmem hlen hst
  refine ⟨hnd, fun G ↦ ?_, ?_, hst⟩
  · simpa [enumSupportNetworks] using (hmem G).symm
  · simpa [enumSupportNetworks] using hlen

/-- Duplicate-free exact enumeration specification for `ℬ_N` with amortized linear delay in
`O(|ℬ_N| · |E(N)|)` total steps (`≤ 19 * |ℬ_N| * |E(N)|`). -/
theorem enumMinimalSupportNetworks_spec {N : Digraph V} (S : SparseDigraphAdj N)
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let (out, steps) := enumMinimalSupportNetworks S
    out.Nodup ∧ (∀ G : Digraph V, G ∈ out ↔ G ∈ minimalSupportNetworks N) ∧
    out.length = (minimalSupportNetworks N).card ∧
    steps ≤ 19 * (minimalSupportNetworks N).card * N.arcCount := by
  obtain ⟨-, hnd, hmem, hlen, -, hst⟩ := enumSupportArcLists_spec .minimal S hN
  rw [supportFamilyFinset_minimal] at hmem hlen hst
  refine ⟨hnd, fun G ↦ ?_, ?_, hst⟩
  · simpa [enumMinimalSupportNetworks] using (hmem G).symm
  · simpa [enumMinimalSupportNetworks] using hlen

/-- Duplicate-free exact enumeration specification for `𝒞_N` with amortized linear delay in
`O(|𝒞_N| · |E(N)|)` total steps (`≤ 19 * |𝒞_N| * |E(N)|`). -/
theorem enumMinimumSupportNetworks_spec {N : Digraph V} (S : SparseDigraphAdj N)
    (hN : IsRootedBinaryPhylogeneticNetwork N) :
    let (out, steps) := enumMinimumSupportNetworks S
    out.Nodup ∧ (∀ G : Digraph V, G ∈ out ↔ G ∈ minimumSupportNetworks N) ∧
    out.length = (minimumSupportNetworks N).card ∧
    steps ≤ 19 * (minimumSupportNetworks N).card * N.arcCount := by
  obtain ⟨-, hnd, hmem, hlen, -, hst⟩ := enumSupportArcLists_spec .minimum S hN
  rw [supportFamilyFinset_minimum] at hmem hlen hst
  refine ⟨hnd, fun G ↦ ?_, ?_, hst⟩
  · simpa [enumMinimumSupportNetworks] using (hmem G).symm
  · simpa [enumMinimumSupportNetworks] using hlen

end FamilyEnumeration

end Papers.arxiv_2505_11947
