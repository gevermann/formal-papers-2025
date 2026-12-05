module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Bridoux, Christophe Crespelle, Thi
   Ha Duong Phan, Adrien Richard, "Dividing sums of cycles in the semiring of functional
   digraphs", arXiv:2504.11943, https://arxiv.org/abs/2504.11943, DOI:
   https://doi.org/10.1007/s11047-026-10065-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_11943.ReductionAlgorithm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Decomposition Algorithms and Main Solution-Counting Algorithm

Section 4.3 and Theorem 1 of arXiv:2504.11943: `decompStepCost` ($O(|B|^2)$),
`computeBasicDecompCost` and `lemma2AlgoCost` ($O(|B|^3)$), and `countSolutionsAlgoCost`
($O(|B|^3 (|B| / |A|)^{\mathrm{div}(\mathrm{lcm}\, L(A))})$).
-/

@[expose] public section

namespace Papers.arxiv_2504_11943
namespace CycleSum

/-- Convert a list of computable `CycleList` triples `(Aᵢ, Bᵢ, pᵢ)` into `CycleSum` triples. -/
noncomputable def toSumTriples (L : List (CycleList × CycleList × ℕ)) :
    List (CycleSum × CycleSum × ℕ) :=
  L.map fun t ↦ (toCycleSum t.1, toCycleSum t.2.1, t.2.2)

/-- Predicate asserting that every triple in `L` has canonical `CycleList` entries. -/
def IsCanonTripleList (L : List (CycleList × CycleList × ℕ)) : Prop :=
  ∀ t ∈ L, IsCanonCycleList t.1 ∧ IsCanonCycleList t.2.1

@[simp] private lemma toSumTriples_nil : toSumTriples [] = [] := rfl
@[simp] private lemma toSumTriples_cons (t : CycleList × CycleList × ℕ)
    (L : List (CycleList × CycleList × ℕ)) :
    toSumTriples (t :: L) = (toCycleSum t.1, toCycleSum t.2.1, t.2.2) :: toSumTriples L := rfl
@[simp] private lemma toSumTriples_append (L₁ L₂ : List (CycleList × CycleList × ℕ)) :
    toSumTriples (L₁ ++ L₂) = toSumTriples L₁ ++ toSumTriples L₂ := List.map_append
@[simp] private lemma length_toSumTriples (L : List (CycleList × CycleList × ℕ)) :
    (toSumTriples L).length = L.length := List.length_map _

private lemma cycleSizeCost_snd_le {L : CycleList} (hL : IsCanonCycleList L) :
    (cycleSizeCost L).2 ≤ (toCycleSum L).size + 1 := by
  rw [cycleSizeCost_snd]; have := length_mul_succ_le_two_mul_size hL; nlinarith
private lemma pos_of_isConsistent_left {A B : CycleSum} (hc : IsConsistent A B) : 0 < A.size :=
  Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp (isInstance_iff.mp (isConsistent_iff.mp hc).1).1)
private lemma pos_of_isConsistent_right {A B : CycleSum} (hc : IsConsistent A B) : 0 < B.size :=
  Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp (isInstance_iff.mp (isConsistent_iff.mp hc).1).2)
private lemma size_le_of_isConsistent {A B : CycleSum} (hc : IsConsistent A B) :
    A.size ≤ B.size := by
  obtain ⟨x, hx⟩ := nonempty_instanceSupport_of_isConsistent hc
  simpa using (Nat.le_div_iff_mul_le (pos_of_isConsistent_left hc)).mp
    ((pos_of_mem_instanceSupport hx).trans_le (mem_instanceSupport.mp hx).2.1)

private lemma isConsistentListCost_snd_le_of_size_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) {M : ℕ} (_hAM : (toCycleSum A).size ≤ M)
    (hBM : (toCycleSum B).size ≤ M) (hM : 1 ≤ M) :
    (isConsistentListCost A B).2 ≤ 414 * M ^ 2 :=
  (isConsistentListCost_snd_le hA hB).trans
    ((Nat.mul_le_mul_left 48 (Nat.pow_le_pow_left (by omega : _ ≤ 2 * M) 2)).trans
      (by nlinarith))

private lemma scaleFinset_mul (p q : ℕ) (I : Finset ℕ) :
    scaleFinset p (scaleFinset q I) = scaleFinset (p * q) I := by
  ext m; simp only [mem_scaleFinset]; exact ⟨fun ⟨_, ⟨i, hi, rfl⟩, h⟩ ↦ ⟨i, hi, h ▸ by ring⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨q * i, ⟨i, hi, rfl⟩, h ▸ by ring⟩⟩
private lemma scaleFinset_mono {k : ℕ} {I J : Finset ℕ} (h : I ⊆ J) :
    scaleFinset k I ⊆ scaleFinset k J := fun _ hm ↦ by
  obtain ⟨i, hi, rfl⟩ := mem_scaleFinset.mp hm; exact mem_scaleFinset.mpr ⟨i, h hi, rfl⟩
private lemma disjoint_scaleFinset {k : ℕ} (hk : 0 < k) {I J : Finset ℕ} (h : Disjoint I J) :
    Disjoint (scaleFinset k I) (scaleFinset k J) := Finset.disjoint_left.mpr fun _ hmI hmJ ↦ by
  obtain ⟨i, hi, rfl⟩ := mem_scaleFinset.mp hmI; obtain ⟨j, hj, heq⟩ := mem_scaleFinset.mp hmJ
  exact Finset.disjoint_left.mp h hi (Nat.mul_left_cancel hk heq ▸ hj)

private lemma scaleCycleFinset_one (S : Finset CycleSum) : scaleCycleFinset S 1 = S := by
  ext X; simp only [mem_scaleCycleFinset, cycleScale_one, exists_eq_right]
private lemma scaleCycleFinset_scaleCycleFinset (S : Finset CycleSum) (p q : ℕ) :
    scaleCycleFinset (scaleCycleFinset S q) p = scaleCycleFinset S (p * q) := by
  ext X; simp only [mem_scaleCycleFinset]; exact
    ⟨fun ⟨_, ⟨Y, hY, rfl⟩, h⟩ ↦ ⟨Y, hY, h ▸ by rw [cycleScale_mul, mul_comm q p]⟩,
      fun ⟨Y, hY, h⟩ ↦ ⟨cycleScale Y q, ⟨Y, hY, rfl⟩, h ▸ by rw [cycleScale_mul, mul_comm q p]⟩⟩
private lemma scaleCycleFinset_addCycleFinset (S₁ S₂ : Finset CycleSum) (p : ℕ) :
    scaleCycleFinset (addCycleFinset S₁ S₂) p =
      addCycleFinset (scaleCycleFinset S₁ p) (scaleCycleFinset S₂ p) := by
  ext X; simp only [mem_scaleCycleFinset, mem_addCycleFinset]; exact
    ⟨fun ⟨_, ⟨A, hA, B, hB, rfl⟩, h⟩ ↦
      ⟨cycleScale A p, ⟨A, hA, rfl⟩, cycleScale B p, ⟨B, hB, rfl⟩, h ▸ (cycleScale_add A B p).symm⟩,
      fun ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, h⟩ ↦
        ⟨A + B, ⟨A, hA, B, hB, rfl⟩, h ▸ cycleScale_add A B p⟩⟩
private lemma addCycleFinset_assoc (S₁ S₂ S₃ : Finset CycleSum) :
    addCycleFinset (addCycleFinset S₁ S₂) S₃ = addCycleFinset S₁ (addCycleFinset S₂ S₃) := by
  ext X; simp only [mem_addCycleFinset]; exact
    ⟨fun ⟨_, ⟨A, hA, B, hB, rfl⟩, C, hC, h⟩ ↦
      ⟨A, hA, B + C, ⟨B, hB, C, hC, rfl⟩, h ▸ (add_assoc A B C).symm⟩,
      fun ⟨A, hA, _, ⟨B, hB, C, hC, rfl⟩, h⟩ ↦
        ⟨A + B, ⟨A, hA, B, hB, rfl⟩, C, hC, h ▸ add_assoc A B C⟩⟩
private lemma addCycleFinset_empty_iff {S₁ S₂ : Finset CycleSum} :
    addCycleFinset S₁ S₂ = ∅ ↔ S₁ = ∅ ∨ S₂ = ∅ := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_addCycleFinset, not_exists, not_and]
  refine ⟨fun h ↦ ?_, fun h _ A hA B hB _ ↦ h.elim (fun h1 ↦ h1 A hA) (fun h2 ↦ h2 B hB)⟩
  by_cases h1 : ∃ A, A ∈ S₁
  · obtain ⟨A, hA⟩ := h1; exact Or.inr fun B hB ↦ h (A + B) A hA B hB rfl
  · push Not at h1; exact Or.inl h1
private lemma scaleCycleFinset_empty_iff {S : Finset CycleSum} {p : ℕ} :
    scaleCycleFinset S p = ∅ ↔ S = ∅ := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_scaleCycleFinset, not_exists, not_and]
  exact ⟨fun h A hA ↦ h (cycleScale A p) A hA rfl, fun h _ A hA _ ↦ h A hA⟩

private lemma pairwise_replace_two {α : Type*} {R : α → α → Prop} {L₁ L₂ : List α} {t t₁ t₂ : α}
    (hpw : (L₁ ++ t :: L₂).Pairwise R) (h12 : R t₁ t₂)
    (hleft : ∀ x, R t x → R t₁ x ∧ R t₂ x) (hright : ∀ x, R x t → R x t₁ ∧ R x t₂) :
    (L₁ ++ t₁ :: t₂ :: L₂).Pairwise R := by
  rw [List.pairwise_append] at hpw ⊢; obtain ⟨hL1, htL2, hcross⟩ := hpw
  rw [List.pairwise_cons] at htL2; obtain ⟨ht_L2, hL2⟩ := htL2
  refine ⟨hL1, List.pairwise_cons.mpr ⟨fun b hb ↦ (List.mem_cons.mp hb).elim (· ▸ h12)
      fun hb2 ↦ (hleft b (ht_L2 b hb2)).1, List.pairwise_cons.mpr
      ⟨fun b hb ↦ (hleft b (ht_L2 b hb)).2, hL2⟩⟩, fun a ha b hb ↦ ?_⟩
  have ha_t := hcross a ha t List.mem_cons_self
  exact (List.mem_cons.mp hb).elim (· ▸ (hright a ha_t).1) fun hb' ↦
    (List.mem_cons.mp hb').elim (· ▸ (hright a ha_t).2)
      fun hb2 ↦ hcross a ha b (List.mem_cons_of_mem t hb2)

private lemma length_le_sum_of_pos : ∀ {M : List (CycleSum × CycleSum × ℕ)},
    (∀ t ∈ M, 0 < t.2.1.size) → M.length ≤ (M.map (fun t ↦ t.2.1.size)).sum
  | [], _ => by simp
  | t :: M, h => by
    have := h t List.mem_cons_self
    have := length_le_sum_of_pos fun s hs ↦ h s (List.mem_cons_of_mem t hs)
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
private lemma length_le_size_of_isDecomposition {A B : CycleSum}
    {L : List (CycleSum × CycleSum × ℕ)} (hd : IsDecomposition A B L) : L.length ≤ B.size := by
  obtain ⟨_, htriples, _, hBsum, _⟩ := isDecomposition_iff.mp hd
  exact (length_le_sum_of_pos fun t ht ↦ pos_of_isConsistent_right (htriples t ht).2.1).trans hBsum

private lemma length_lt_size_of_not_isBasicDecomposition {A B : CycleSum}
    {L : List (CycleSum × CycleSum × ℕ)} (hd : IsDecomposition A B L)
    (hnb : ¬ IsBasicDecomposition A B L) : L.length < B.size := by
  obtain ⟨_, htriples, _, hBsum, _⟩ := isDecomposition_iff.mp hd
  rw [isBasicDecomposition_iff] at hnb; push Not at hnb; obtain ⟨t₀, ht₀, ht₀_nb⟩ := hnb hd
  obtain ⟨hcomp₀, hc₀, _⟩ := htriples t₀ ht₀
  obtain ⟨_, _, _, _, _, hs, _, _, _, _, _⟩ :=
    exists_perfect_split_of_not_isBasic_of_isCompact hc₀ ht₀_nb hcomp₀
  obtain ⟨hi1, hi2, hBeq⟩ := isSplit_iff.mp hs
  have h1 := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp (isInstance_iff.mp hi1).2)
  have h2 := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp (isInstance_iff.mp hi2).2)
  have ht₀_ge : 2 ≤ t₀.2.1.size := by have := congrArg size hBeq; rw [size.map_add] at this; omega
  obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem ht₀
  have hs1 := length_le_sum_of_pos (M := M₁) fun t ht ↦
    pos_of_isConsistent_right (htriples t (List.mem_append_left _ ht)).2.1
  have hs2 := length_le_sum_of_pos (M := M₂) fun t ht ↦ pos_of_isConsistent_right
    (htriples t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))).2.1
  simp only [List.length_append, List.length_cons, List.map_append, List.map_cons,
    List.sum_append, List.sum_cons] at hBsum ⊢; omega

private lemma list_sum_sq_le_sq_sum : ∀ l : List ℕ, (l.map (· ^ 2)).sum ≤ l.sum ^ 2
  | [] => by simp
  | x :: xs => by
    have := list_sum_sq_le_sq_sum xs; simp only [List.map_cons, List.sum_cons]
    rw [show (x + xs.sum) ^ 2 = x ^ 2 + xs.sum ^ 2 + 2 * x * xs.sum by ring]; omega

/-! ### Computable Single Decomposition Step (`decompStepCost`) -/

/-- Outcome of one step of the decomposition algorithm on a triple list `L`. -/
inductive DecompStepResult where
  | basic : DecompStepResult
  | step (L' : List (CycleList × CycleList × ℕ)) : DecompStepResult
  | inconsistent : DecompStepResult

/-- Cost-instrumented single decomposition step running in $O(|B|^2)$ steps. -/
def decompStepCost : List (CycleList × CycleList × ℕ) → DecompStepResult × ℕ
  | [] => (.basic, 1)
  | (Aᵢ, Bᵢ, pᵢ) :: rest =>
    let rw := findNonBasicWitnessCost Aᵢ Bᵢ
    match rw.1 with
    | none =>
      let rs := decompStepCost rest
      match rs.1 with
      | .basic => (.basic, rw.2 + rs.2 + 1)
      | .inconsistent => (.inconsistent, rw.2 + rs.2 + 1)
      | .step rest' => (.step ((Aᵢ, Bᵢ, pᵢ) :: rest'), rw.2 + rs.2 + 1)
    | some (b, p) =>
      let rv := padicValCost p b; let rf := filterByPadicValListCost Bᵢ p rv.1
      let B₁ := rf.1.1; let B₂ := rf.1.2
      let rc1 := isConsistentListCost Aᵢ B₁; let rc2 := isConsistentListCost Aᵢ B₂
      if !rc1.1 || !rc2.1 then (.inconsistent, rw.2 + rv.2 + rf.2 + rc1.2 + rc2.2 + 1)
      else
        let rr1 := reduceInstanceListCost Aᵢ B₁; let rr2 := reduceInstanceListCost Aᵢ B₂
        (.step ((rr1.1.1, rr1.1.2.1, pᵢ * rr1.1.2.2) ::
          (rr2.1.1, rr2.1.2.1, pᵢ * rr2.1.2.2) :: rest),
          rw.2 + rv.2 + rf.2 + rc1.2 + rc2.2 + rr1.2 + rr2.2 + 1)

/-- Correctness specification of `decompStepCost` on canonical disjoint decompositions. -/
theorem decompStepCost_spec {A B : CycleSum} {L : List (CycleList × CycleList × ℕ)}
    (hcanon : IsCanonTripleList L) (hd : IsDisjointDecomposition A B (toSumTriples L)) :
    let res := (decompStepCost L).1
    (res = .basic → IsBasicDecomposition A B (toSumTriples L)) ∧
      (res = .inconsistent → solutions A B = ∅) ∧ (∀ L', res = .step L' →
        IsCanonTripleList L' ∧ IsDisjointDecomposition A B (toSumTriples L') ∧
          L'.length = L.length + 1) := by
  obtain ⟨hdec, hpw⟩ := isDisjointDecomposition_iff.mp hd
  obtain ⟨_, htriples, hAprops, hBsum, hsol⟩ := isDecomposition_iff.mp hdec
  suffices haux : ∀ L₁ L₂ : List (CycleList × CycleList × ℕ), L = L₁ ++ L₂ →
      (∀ t ∈ L₁, (findNonBasicWitnessCost t.1 t.2.1).1 = none) → let res := (decompStepCost L₂).1
      (res = .basic → IsBasicDecomposition A B (toSumTriples L)) ∧
        (res = .inconsistent → solutions A B = ∅) ∧ (∀ R', res = .step R' →
          IsCanonTripleList (L₁ ++ R') ∧ IsDisjointDecomposition A B (toSumTriples (L₁ ++ R')) ∧
            (L₁ ++ R').length = L.length + 1) by
    simpa using haux [] L rfl (fun _ h ↦ False.elim (List.not_mem_nil h))
  intro L₁ L₂; induction L₂ generalizing L₁ with
  | nil =>
    intro hL hnone; subst hL; rw [decompStepCost]; refine ⟨fun _ ↦ isBasicDecomposition_iff.mpr
      ⟨hdec, fun s hs ↦ ?_⟩, fun h ↦ DecompStepResult.noConfusion h,
      fun _ h ↦ DecompStepResult.noConfusion h⟩
    rw [List.append_nil] at hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact findNonBasicWitnessCost_none (hcanon t (by simpa using ht)).1
      (hcanon t (by simpa using ht)).2
      (isConsistent_iff.mp (htriples _ (by simpa using hs)).2.1).1 (hnone t ht)
  | cons t rest ih =>
    rcases t with ⟨Aᵢ, Bᵢ, pᵢ⟩; intro hL hnone
    have htL : (Aᵢ, Bᵢ, pᵢ) ∈ L := hL ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨hAᵢ, hBᵢ⟩ := hcanon _ htL
    have hts : (toCycleSum Aᵢ, toCycleSum Bᵢ, pᵢ) ∈ toSumTriples L := List.mem_map_of_mem htL
    obtain ⟨hcompᵢ, hcᵢ, hpᵢ⟩ := htriples _ hts; obtain ⟨hAszᵢ, hlcmᵢ⟩ := hAprops _ hts
    change IsCanonCycleList Aᵢ at hAᵢ; change IsCanonCycleList Bᵢ at hBᵢ; change 0 < pᵢ at hpᵢ
    rw [decompStepCost]; dsimp only
    cases hw : (findNonBasicWitnessCost Aᵢ Bᵢ).1 with
    | none =>
      have hih := ih (L₁ ++ [(Aᵢ, Bᵢ, pᵢ)]) (by rw [List.append_assoc]; exact hL) fun x hx ↦
        (List.mem_append.mp hx).elim (hnone x) fun hx' ↦ (List.mem_singleton.mp hx') ▸ hw
      cases hs : (decompStepCost rest).1 with
      | basic => exact ⟨fun _ ↦ hih.1 hs, fun h ↦ DecompStepResult.noConfusion h,
          fun _ h ↦ DecompStepResult.noConfusion h⟩
      | inconsistent => exact ⟨fun h ↦ DecompStepResult.noConfusion h, fun _ ↦ hih.2.1 hs,
          fun _ h ↦ DecompStepResult.noConfusion h⟩
      | step rest' =>
        refine ⟨fun h ↦ DecompStepResult.noConfusion h, fun h ↦ DecompStepResult.noConfusion h,
          fun R' hR' ↦ ?_⟩
        injection hR' with hR'eq; subst hR'eq; simpa [List.append_assoc] using hih.2.2 rest' hs
    | some bp =>
      rcases bp with ⟨b, p⟩; dsimp only; rw [padicValCost_fst]; subst hL
      obtain ⟨hb_mem, hp_prime, hval_lt⟩ := findNonBasicWitnessCost_some hAᵢ hBᵢ hw
      obtain ⟨hsp, hperf, _, hdisjL, hunion_sub, _⟩ :=
        splitByPadicVal_spec hcᵢ hcompᵢ hb_mem hp_prime hval_lt
      obtain ⟨hB₁c, hB₂c, hB₁eq, hB₂eq⟩ := filterByPadicValListCost_spec hBᵢ p (padicValNat p b)
      set B₁ := (filterByPadicValListCost Bᵢ p (padicValNat p b)).1.1
      set B₂ := (filterByPadicValListCost Bᵢ p (padicValNat p b)).1.2
      rw [← hB₂eq, ← hB₁eq] at hsp hperf hdisjL hunion_sub
      by_cases hbad : (!(isConsistentListCost Aᵢ B₁).1 || !(isConsistentListCost Aᵢ B₂).1) = true
      · rw [ite_eq_left hbad]; refine ⟨fun h ↦ DecompStepResult.noConfusion h, fun _ ↦ ?_,
          fun _ h ↦ DecompStepResult.noConfusion h⟩
        have hsp' := isSplit_iff.mp hsp
        have ht_empty : solutions (toCycleSum Aᵢ) (toCycleSum Bᵢ) = ∅ := by
          rw [(isPerfectSplit_iff.mp hperf).2]; change addCycleFinset _ _ = ∅
          rw [addCycleFinset_empty_iff]; simp only [Bool.or_eq_true, Bool.not_eq_true'] at hbad
          rcases hbad with hnc1 | hnc2
          · exact Or.inl (solutions_eq_empty_of_not_isConsistent hsp'.1 fun hc1 ↦ by
              rw [(isConsistentListCost_fst_eq_true_iff hAᵢ hB₁c).mpr hc1] at hnc1; cases hnc1)
          · exact Or.inr (solutions_eq_empty_of_not_isConsistent hsp'.2.1 fun hc2 ↦ by
              rw [(isConsistentListCost_fst_eq_true_iff hAᵢ hB₂c).mpr hc2] at hnc2; cases hnc2)
        rw [hsol, toSumTriples_append, toSumTriples_cons, sumScaleSolutions_append,
          sumScaleSolutions_cons, ht_empty, scaleCycleFinset_empty_iff.mpr rfl,
          addCycleFinset_empty_iff.mpr (Or.inl rfl), addCycleFinset_empty_iff.mpr (Or.inr rfl)]
      · rw [ite_eq_right hbad]; dsimp only
        have hc1 := (isConsistentListCost_fst_eq_true_iff hAᵢ hB₁c).mp
          (by cases h : (isConsistentListCost Aᵢ B₁).1 <;> simp_all)
        have hc2 := (isConsistentListCost_fst_eq_true_iff hAᵢ hB₂c).mp
          (by cases h : (isConsistentListCost Aᵢ B₂).1 <;> simp_all)
        obtain ⟨hA₁c, hB₁'c, hq₁pos, hq₁eq, hA₁eq, hB₁'eq⟩ :=
          reduceInstanceListCost_spec hAᵢ hB₁c hc1
        obtain ⟨hA₂c, hB₂'c, hq₂pos, hq₂eq, hA₂eq, hB₂'eq⟩ :=
          reduceInstanceListCost_spec hAᵢ hB₂c hc2
        obtain ⟨_, hc1', hcomp1', hsup1', hsol1', _, hAsz1', hlcm1', hBsz1'⟩ :=
          reduceInstance_spec hc1
        obtain ⟨_, hc2', hcomp2', hsup2', hsol2', _, hAsz2', hlcm2', hBsz2'⟩ :=
          reduceInstance_spec hc2
        set t₁ : CycleList × CycleList × ℕ := ((reduceInstanceListCost Aᵢ B₁).1.1,
          (reduceInstanceListCost Aᵢ B₁).1.2.1, pᵢ * (reduceInstanceListCost Aᵢ B₁).1.2.2)
        set t₂ : CycleList × CycleList × ℕ := ((reduceInstanceListCost Aᵢ B₂).1.1,
          (reduceInstanceListCost Aᵢ B₂).1.2.1, pᵢ * (reduceInstanceListCost Aᵢ B₂).1.2.2)
        refine ⟨fun h ↦ DecompStepResult.noConfusion h, fun h ↦ DecompStepResult.noConfusion h,
          fun R' hR' ↦ ?_⟩
        injection hR' with hR'eq; subst hR'eq
        have hcanon' : IsCanonTripleList (L₁ ++ t₁ :: t₂ :: rest) := fun s hs' ↦ by
          rw [List.mem_append, List.mem_cons, List.mem_cons] at hs'
          rcases hs' with hs1 | rfl | rfl | hs2
          exacts [hcanon s (List.mem_append_left _ hs1), ⟨hA₁c, hB₁'c⟩, ⟨hA₂c, hB₂'c⟩,
            hcanon s (List.mem_append_right _ (List.mem_cons_of_mem _ hs2))]
        have hS1 : scaleFinset t₁.2.2 (instanceSupport (toCycleSum t₁.1) (toCycleSum t₁.2.1)) =
            scaleFinset pᵢ (instanceSupport (toCycleSum Aᵢ) (toCycleSum B₁)) := by
          change scaleFinset (pᵢ * _) (instanceSupport (toCycleSum _) (toCycleSum _)) = _
          rw [hA₁eq, hB₁'eq, hq₁eq, ← scaleFinset_mul, hsup1',
            scaleFinset_divFinset (dvdAll_iff_dvd_finsetGcd.mpr dvd_rfl)]
        have hS2 : scaleFinset t₂.2.2 (instanceSupport (toCycleSum t₂.1) (toCycleSum t₂.2.1)) =
            scaleFinset pᵢ (instanceSupport (toCycleSum Aᵢ) (toCycleSum B₂)) := by
          change scaleFinset (pᵢ * _) (instanceSupport (toCycleSum _) (toCycleSum _)) = _
          rw [hA₂eq, hB₂'eq, hq₂eq, ← scaleFinset_mul, hsup2',
            scaleFinset_divFinset (dvdAll_iff_dvd_finsetGcd.mpr dvd_rfl)]
        have hBeq : (toCycleSum B₁).size + (toCycleSum B₂).size = (toCycleSum Bᵢ).size := by
          rw [← size.map_add, ← (isSplit_iff.mp hsp).2.2]
        have hsol_t : scaleCycleFinset (solutions (toCycleSum Aᵢ) (toCycleSum Bᵢ)) pᵢ =
            addCycleFinset
              (scaleCycleFinset (solutions (toCycleSum t₁.1) (toCycleSum t₁.2.1)) t₁.2.2)
              (scaleCycleFinset (solutions (toCycleSum t₂.1) (toCycleSum t₂.2.1)) t₂.2.2) := by
          change _ = addCycleFinset
            (scaleCycleFinset (solutions (toCycleSum _) (toCycleSum _)) (pᵢ * _))
            (scaleCycleFinset (solutions (toCycleSum _) (toCycleSum _)) (pᵢ * _))
          rw [hA₁eq, hB₁'eq, hq₁eq, hA₂eq, hB₂'eq, hq₂eq, (isPerfectSplit_iff.mp hperf).2]
          change scaleCycleFinset (addCycleFinset _ _) pᵢ = _
          rw [scaleCycleFinset_addCycleFinset, hsol1', hsol2',
            scaleCycleFinset_scaleCycleFinset, scaleCycleFinset_scaleCycleFinset]
        have hdec' : IsDecomposition A B (toSumTriples (L₁ ++ t₁ :: t₂ :: rest)) := by
          rw [isDecomposition_iff]; refine ⟨by simp, fun s hs' ↦ ?_, fun s hs' ↦ ?_, ?_, ?_⟩
          · rw [toSumTriples_append, toSumTriples_cons, toSumTriples_cons, List.mem_append,
              List.mem_cons, List.mem_cons] at hs'; rcases hs' with hs1 | rfl | rfl | hs2
            · exact htriples s (by rw [toSumTriples_append]; exact List.mem_append_left _ hs1)
            · change IsCompact (toCycleSum _) (toCycleSum _) ∧ _; rw [hA₁eq, hB₁'eq]
              exact ⟨hcomp1', hc1', Nat.mul_pos hpᵢ hq₁pos⟩
            · change IsCompact (toCycleSum _) (toCycleSum _) ∧ _; rw [hA₂eq, hB₂'eq]
              exact ⟨hcomp2', hc2', Nat.mul_pos hpᵢ hq₂pos⟩
            · exact htriples s (by rw [toSumTriples_append, toSumTriples_cons]; exact
                List.mem_append_right _ (List.mem_cons_of_mem _ hs2))
          · rw [toSumTriples_append, toSumTriples_cons, toSumTriples_cons, List.mem_append,
              List.mem_cons, List.mem_cons] at hs'; rcases hs' with hs1 | rfl | rfl | hs2
            · exact hAprops s (by rw [toSumTriples_append]; exact List.mem_append_left _ hs1)
            · change (toCycleSum _).size = _ ∧ _; rw [hA₁eq]
              exact ⟨hAsz1'.trans hAszᵢ, dvd_trans hlcm1' hlcmᵢ⟩
            · change (toCycleSum _).size = _ ∧ _; rw [hA₂eq]
              exact ⟨hAsz2'.trans hAszᵢ, dvd_trans hlcm2' hlcmᵢ⟩
            · exact hAprops s (by rw [toSumTriples_append, toSumTriples_cons]; exact
                List.mem_append_right _ (List.mem_cons_of_mem _ hs2))
          · refine le_trans ?_ hBsum
            simp only [toSumTriples_append, toSumTriples_cons, List.map_append, List.map_cons,
              List.sum_append, List.sum_cons]
            have hb1 : (toCycleSum t₁.2.1).size ≤ (toCycleSum B₁).size := hB₁'eq.symm ▸ hBsz1'
            have hb2 : (toCycleSum t₂.2.1).size ≤ (toCycleSum B₂).size := hB₂'eq.symm ▸ hBsz2'
            change _ + ((toCycleSum t₁.2.1).size + ((toCycleSum t₂.2.1).size + _)) ≤
              _ + ((toCycleSum Bᵢ).size + _); omega
          · simp only [hsol, toSumTriples_append, toSumTriples_cons, sumScaleSolutions_append,
              sumScaleSolutions_cons, hsol_t, addCycleFinset_assoc]
        have hS1_sub : scaleFinset t₁.2.2 (instanceSupport (toCycleSum t₁.1) (toCycleSum t₁.2.1)) ⊆
            scaleFinset pᵢ (instanceSupport (toCycleSum Aᵢ) (toCycleSum Bᵢ)) := by
          rw [hS1]; exact scaleFinset_mono (Finset.subset_union_left.trans hunion_sub)
        have hS2_sub : scaleFinset t₂.2.2 (instanceSupport (toCycleSum t₂.1) (toCycleSum t₂.2.1)) ⊆
            scaleFinset pᵢ (instanceSupport (toCycleSum Aᵢ) (toCycleSum Bᵢ)) := by
          rw [hS2]; exact scaleFinset_mono (Finset.subset_union_right.trans hunion_sub)
        rw [toSumTriples_append, toSumTriples_cons] at hpw
        refine ⟨hcanon', isDisjointDecomposition_iff.mpr ⟨hdec', ?_⟩, ?_⟩
        · rw [toSumTriples_append, toSumTriples_cons, toSumTriples_cons]
          exact pairwise_replace_two hpw (by rw [hS1, hS2]; exact disjoint_scaleFinset hpᵢ hdisjL)
            (fun x hx ↦ ⟨Disjoint.mono_left hS1_sub hx, Disjoint.mono_left hS2_sub hx⟩)
            (fun x hx ↦ ⟨Disjoint.mono_right hS1_sub hx, Disjoint.mono_right hS2_sub hx⟩)
        · simp only [List.length_append, List.length_cons]; omega

/-- Under $A \mid B$, `decompStepCost` on any non-basic disjoint decomposition produces `.step L'`
with `L'.length = L.length + 1`. -/
theorem decompStepCost_of_dvd {A B : CycleSum} (hc : IsConsistent A B) (hdvd : A ∣ B)
    {L : List (CycleList × CycleList × ℕ)} (hcanon : IsCanonTripleList L)
    (hd : IsDisjointDecomposition A B (toSumTriples L))
    (hnb : ¬ IsBasicDecomposition A B (toSumTriples L)) :
    ∃ L', (decompStepCost L).1 = .step L' ∧ IsCanonTripleList L' ∧
      IsDisjointDecomposition A B (toSumTriples L') ∧ L'.length = L.length + 1 := by
  obtain ⟨hbas, hinc, hstep⟩ := decompStepCost_spec hcanon hd
  cases hs : (decompStepCost L).1 with
  | basic => exact absurd (hbas hs) hnb
  | inconsistent => exact absurd (hinc hs ▸ (dvd_iff_solutions_nonempty
      (isInstance_iff.mp (isConsistent_iff.mp hc).1).1).mp hdvd) Finset.not_nonempty_empty
  | step L' => exact ⟨L', rfl, hstep L' hs⟩

private lemma decompStepCost_snd_le_aux :
    ∀ L : List (CycleList × CycleList × ℕ), IsCanonTripleList L →
      (∀ t ∈ L, 1 ≤ (toCycleSum t.2.1).size ∧ (toCycleSum t.1).size ≤ (toCycleSum t.2.1).size) →
      (decompStepCost L).2 ≤ 25 * ((L.map fun t ↦ (toCycleSum t.2.1).size ^ 2).sum) +
        970 * ((L.map fun t ↦ (toCycleSum t.2.1).size).sum) ^ 2 + L.length + 1
  | [], _, _ => by simp [decompStepCost]
  | (Aᵢ, Bᵢ, pᵢ) :: rest, hcanon, hsz => by
    obtain ⟨hAᵢ, hBᵢ⟩ := hcanon (Aᵢ, Bᵢ, pᵢ) List.mem_cons_self
    obtain ⟨hBᵢ_pos, hABᵢ⟩ := hsz (Aᵢ, Bᵢ, pᵢ) List.mem_cons_self
    change IsCanonCycleList Aᵢ at hAᵢ; change IsCanonCycleList Bᵢ at hBᵢ
    change 1 ≤ (toCycleSum Bᵢ).size at hBᵢ_pos
    change (toCycleSum Aᵢ).size ≤ (toCycleSum Bᵢ).size at hABᵢ
    have hcw := findNonBasicWitnessCost_snd_le_of_size_le hAᵢ hBᵢ hABᵢ hBᵢ_pos
    rw [decompStepCost]; dsimp only
    cases hw : (findNonBasicWitnessCost Aᵢ Bᵢ).1 with
    | none =>
      have ih := decompStepCost_snd_le_aux rest (fun t ht ↦ hcanon t (List.mem_cons_of_mem _ ht))
        (fun t ht ↦ hsz t (List.mem_cons_of_mem _ ht))
      have hsq := Nat.pow_le_pow_left (Nat.le_add_left
        ((rest.map fun t ↦ (toCycleSum t.2.1).size).sum) (toCycleSum Bᵢ).size) 2
      cases (decompStepCost rest).1 <;>
        simp only [List.map_cons, List.sum_cons, List.length_cons] <;> omega
    | some bp =>
      rcases bp with ⟨b, p⟩; dsimp only
      have hb_le := le_size_of_mem_support (findNonBasicWitnessCost_some hAᵢ hBᵢ hw).1
      have hlog_b : Nat.log 2 b ≤ b := by
        rcases eq_or_ne b 0 with rfl | hb0; · simp
        exact (Nat.lt_pow_self (by decide : 1 < 2)).le.trans (Nat.pow_log_le_self 2 hb0)
      have hcv : (padicValCost p b).2 ≤ (toCycleSum Bᵢ).size + 2 :=
        (padicValCost_snd_le p b).trans (by omega)
      set v := (padicValCost p b).1; have hcf := filterByPadicValListCost_snd_le hBᵢ p v
      obtain ⟨hB₁c, hB₂c, hB₁eq, hB₂eq⟩ := filterByPadicValListCost_spec hBᵢ p v
      set B₁ := (filterByPadicValListCost Bᵢ p v).1.1
      set B₂ := (filterByPadicValListCost Bᵢ p v).1.2
      have hB12_sum : (toCycleSum B₁).size + (toCycleSum B₂).size = (toCycleSum Bᵢ).size := by
        rw [← size.map_add, hB₁eq, hB₂eq, add_tsub_cancel_of_le (filterByPadicVal_le _ p v)]
      have hc1 := isConsistentListCost_snd_le_of_size_le hAᵢ hB₁c hABᵢ (by omega) hBᵢ_pos
      have hc2 := isConsistentListCost_snd_le_of_size_le hAᵢ hB₂c hABᵢ (by omega) hBᵢ_pos
      have hSᵢ_le := Nat.pow_le_pow_left (Nat.le_add_right (toCycleSum Bᵢ).size
        ((rest.map fun t ↦ (toCycleSum t.2.1).size).sum)) 2
      have hSᵢ_pos := Nat.one_le_pow 2 _ hBᵢ_pos
      have hSᵢ_1 := Nat.le_self_pow (by decide : 2 ≠ 0) (toCycleSum Bᵢ).size
      by_cases hbad : (!(isConsistentListCost Aᵢ B₁).1 || !(isConsistentListCost Aᵢ B₂).1) = true
      · rw [ite_eq_left hbad]; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      · rw [ite_eq_right hbad]; dsimp only
        have hcons1 := (isConsistentListCost_fst_eq_true_iff hAᵢ hB₁c).mp
          (by cases h : (isConsistentListCost Aᵢ B₁).1 <;> simp_all)
        have hcons2 := (isConsistentListCost_fst_eq_true_iff hAᵢ hB₂c).mp
          (by cases h : (isConsistentListCost Aᵢ B₂).1 <;> simp_all)
        have hr1 := (reduceInstanceListCost_snd_le_of_size_le hAᵢ hB₁c
          (size_le_of_isConsistent hcons1) (pos_of_isConsistent_right hcons1)).trans
          (Nat.mul_le_mul_left 65
            (Nat.pow_le_pow_left (by omega : (toCycleSum B₁).size ≤ (toCycleSum Bᵢ).size) 2))
        have hr2 := (reduceInstanceListCost_snd_le_of_size_le hAᵢ hB₂c
          (size_le_of_isConsistent hcons2) (pos_of_isConsistent_right hcons2)).trans
          (Nat.mul_le_mul_left 65
            (Nat.pow_le_pow_left (by omega : (toCycleSum B₂).size ≤ (toCycleSum Bᵢ).size) 2))
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- Quadratic $O(|B|^2)$ step bound for `decompStepCost`. -/
theorem decompStepCost_snd_le {A B : CycleSum} {L : List (CycleList × CycleList × ℕ)}
    (hcanon : IsCanonTripleList L) (hd : IsDisjointDecomposition A B (toSumTriples L)) :
    (decompStepCost L).2 ≤ 1000 * B.size ^ 2 := by
  obtain ⟨hdec, _⟩ := isDisjointDecomposition_iff.mp hd
  obtain ⟨hne, htriples, _, hBsum, _⟩ := isDecomposition_iff.mp hdec
  have hlen : L.length ≤ B.size := length_toSumTriples L ▸ length_le_size_of_isDecomposition hdec
  have hBpos : 1 ≤ B.size := by
    cases L with | nil => simp at hne | cons _ _ => simp only [List.length_cons] at hlen; omega
  have hmap_sum : (L.map fun t ↦ (toCycleSum t.2.1).size).sum ≤ B.size := by
    simpa [toSumTriples, List.map_map, Function.comp_def] using hBsum
  have hsq_sum : (L.map fun t ↦ (toCycleSum t.2.1).size ^ 2).sum ≤ B.size ^ 2 := by
    have h1 := list_sum_sq_le_sq_sum (L.map fun t ↦ (toCycleSum t.2.1).size)
    rw [List.map_map, Function.comp_def] at h1; exact h1.trans (Nat.pow_le_pow_left hmap_sum 2)
  have hmain := decompStepCost_snd_le_aux L hcanon fun t ht ↦ by
    have hct := (htriples (toCycleSum t.1, toCycleSum t.2.1, t.2.2) (List.mem_map_of_mem ht)).2.1
    exact ⟨pos_of_isConsistent_right hct, size_le_of_isConsistent hct⟩
  have := Nat.pow_le_pow_left hmap_sum 2; have := Nat.le_self_pow (by decide : 2 ≠ 0) B.size
  have := Nat.one_le_pow 2 _ hBpos; omega

/-! ### Computable Basic Decomposition (`computeBasicDecompCost`, `lemma2AlgoCost`) -/

/-- Fuel-bounded iteration of `decompStepCost` up to a basic decomposition or inconsistency. -/
def decompLoopFuel : ℕ → List (CycleList × CycleList × ℕ) →
    Option (List (CycleList × CycleList × ℕ)) × ℕ
  | 0, L => (some L, 1)
  | f + 1, L =>
    let rs := decompStepCost L
    match rs.1 with
    | .basic => (some L, rs.2 + 1)
    | .inconsistent => (none, rs.2 + 1)
    | .step L' => let rl := decompLoopFuel f L'; (rl.1, rs.2 + rl.2 + 1)

/-- Cost-instrumented computation of a basic disjoint decomposition in $O(|B|^3)$ steps. -/
def computeBasicDecompCost (A B : CycleList) : Option (List (CycleList × CycleList × ℕ)) × ℕ :=
  let rB := cycleSizeCost B; let r0 := reduceInstanceListCost A B
  let rl := decompLoopFuel rB.1 [(r0.1.1, r0.1.2.1, r0.1.2.2)]
  (rl.1, rB.2 + r0.2 + rl.2 + 1)

private lemma decompLoopFuel_spec {A B : CycleSum} :
    ∀ (f : ℕ) (L : List (CycleList × CycleList × ℕ)), B.size - L.length ≤ f →
      IsCanonTripleList L → IsDisjointDecomposition A B (toSumTriples L) →
      ((decompLoopFuel f L).1 = none → solutions A B = ∅) ∧
        (∀ L', (decompLoopFuel f L).1 = some L' → IsCanonTripleList L' ∧
          IsDisjointDecomposition A B (toSumTriples L') ∧
          IsBasicDecomposition A B (toSumTriples L')) ∧
        (decompLoopFuel f L).2 ≤ f * (1000 * B.size ^ 2 + 1) + 1
  | 0, L, hf, hcanon, hd => by
    rw [decompLoopFuel]; dsimp only; refine ⟨by rintro ⟨⟩, fun L' hL' ↦ ?_, by omega⟩
    injection hL' with h; subst h; refine ⟨hcanon, hd, ?_⟩; by_contra hnb
    have := length_lt_size_of_not_isBasicDecomposition hd.1 hnb
    rw [length_toSumTriples] at this; omega
  | f + 1, L, hf, hcanon, hd => by
    obtain ⟨hbas, hinc, hstep⟩ := decompStepCost_spec hcanon hd
    have hc_step := decompStepCost_snd_le hcanon hd; rw [decompLoopFuel]; dsimp only
    cases hs : (decompStepCost L).1 with
    | basic =>
      dsimp only; rw [Nat.add_one_mul]; refine ⟨by rintro ⟨⟩, fun L' hL' ↦ ?_, by omega⟩
      injection hL' with h; subst h; exact ⟨hcanon, hd, hbas hs⟩
    | inconsistent =>
      dsimp only; rw [Nat.add_one_mul]; exact ⟨fun _ ↦ hinc hs, by rintro _ ⟨⟩, by omega⟩
    | step L' =>
      dsimp only; rw [Nat.add_one_mul]; obtain ⟨hc', hd', hlen'⟩ := hstep L' hs
      have h1 := length_le_size_of_isDecomposition hd'.1; rw [length_toSumTriples, hlen'] at h1
      obtain ⟨ih_none, ih_some, ih_cost⟩ := decompLoopFuel_spec f L' (by omega) hc' hd'
      exact ⟨ih_none, ih_some, by omega⟩

private lemma initial_disjointDecomp {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hc : IsConsistent (toCycleSum A) (toCycleSum B)) :
    let r0 := reduceInstanceListCost A B; let L₀ := [(r0.1.1, r0.1.2.1, r0.1.2.2)]
    IsCanonTripleList L₀ ∧
      IsDisjointDecomposition (toCycleSum A) (toCycleSum B) (toSumTriples L₀) := by
  obtain ⟨hA0c, hB0c, hd_pos, hd_eq, hA0eq, hB0eq⟩ := reduceInstanceListCost_spec hA hB hc
  obtain ⟨_, hc', hcomp', _, hsol', _, hAsz', hlcm', hBsz'⟩ := reduceInstance_spec hc
  refine ⟨fun t ht ↦ (List.mem_singleton.mp ht) ▸ ⟨hA0c, hB0c⟩, isDisjointDecomposition_iff.mpr
    ⟨isDecomposition_iff.mpr ⟨by simp, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩,
      List.pairwise_singleton _ _⟩⟩
  · rw [toSumTriples_cons, toSumTriples_nil, List.mem_singleton] at ht; subst ht
    rw [hA0eq, hB0eq]; exact ⟨hcomp', hc', hd_pos⟩
  · rw [toSumTriples_cons, toSumTriples_nil, List.mem_singleton] at ht; subst ht
    rw [hA0eq]; exact ⟨hAsz', hlcm'⟩
  · simp only [toSumTriples_cons, toSumTriples_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, hB0eq]; exact hBsz'
  · simp only [toSumTriples_cons, toSumTriples_nil, sumScaleSolutions_singleton, hA0eq, hB0eq,
      hd_eq]; exact hsol'

/-- Correctness specification of `computeBasicDecompCost`. -/
theorem computeBasicDecompCost_spec {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hc : IsConsistent (toCycleSum A) (toCycleSum B)) :
    ((computeBasicDecompCost A B).1 = none → solutions (toCycleSum A) (toCycleSum B) = ∅) ∧
      (∀ L, (computeBasicDecompCost A B).1 = some L → IsCanonTripleList L ∧
        IsDisjointDecomposition (toCycleSum A) (toCycleSum B) (toSumTriples L) ∧
        IsBasicDecomposition (toCycleSum A) (toCycleSum B) (toSumTriples L) ∧
        L.length ≤ (toCycleSum B).size ∧ solCount (toCycleSum A) (toCycleSum B) =
          ((toSumTriples L).map fun t ↦ solCount t.1 t.2.1).prod) := by
  obtain ⟨hc0, hd0⟩ := initial_disjointDecomp hA hB hc
  rw [computeBasicDecompCost]; dsimp only; rw [cycleSizeCost_fst]
  obtain ⟨hnone, hsome, _⟩ := decompLoopFuel_spec (toCycleSum B).size _ (Nat.sub_le _ _) hc0 hd0
  refine ⟨hnone, fun L hL ↦ ?_⟩; obtain ⟨hcL, hdL, hbL⟩ := hsome L hL
  exact ⟨hcL, hdL, hbL, length_toSumTriples L ▸ length_le_size_of_isDecomposition hdL.1,
     solCount_eq_prod_of_isDisjointDecomposition hdL⟩

/-- Under `toCycleSum A ∣ toCycleSum B`, `computeBasicDecompCost A B` returns `some L`. -/
theorem computeBasicDecompCost_of_dvd {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hc : IsConsistent (toCycleSum A) (toCycleSum B))
    (hdvd : toCycleSum A ∣ toCycleSum B) :
    ∃ L, (computeBasicDecompCost A B).1 = some L ∧ IsCanonTripleList L ∧
      IsDisjointDecomposition (toCycleSum A) (toCycleSum B) (toSumTriples L) ∧
      IsBasicDecomposition (toCycleSum A) (toCycleSum B) (toSumTriples L) ∧
      L.length ≤ (toCycleSum B).size ∧ solCount (toCycleSum A) (toCycleSum B) =
        ((toSumTriples L).map fun t ↦ solCount t.1 t.2.1).prod := by
  obtain ⟨hnone, hsome⟩ := computeBasicDecompCost_spec hA hB hc
  cases hs : (computeBasicDecompCost A B).1 with
  | none => exact absurd (hnone hs ▸ (dvd_iff_solutions_nonempty
      (isInstance_iff.mp (isConsistent_iff.mp hc).1).1).mp hdvd) Finset.not_nonempty_empty
  | some L => exact ⟨L, rfl, hsome L hs⟩

/-- Cubic $O(|B|^3)$ step bound for `computeBasicDecompCost`. -/
theorem computeBasicDecompCost_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hc : IsConsistent (toCycleSum A) (toCycleSum B)) :
    (computeBasicDecompCost A B).2 ≤ 1070 * (toCycleSum B).size ^ 3 := by
  have hBpos : 1 ≤ (toCycleSum B).size := pos_of_isConsistent_right hc
  obtain ⟨hc0, hd0⟩ := initial_disjointDecomp hA hB hc; have hcB := cycleSizeCost_snd_le hB
  have hc0_cost := reduceInstanceListCost_snd_le_of_size_le hA hB (size_le_of_isConsistent hc) hBpos
  obtain ⟨_, _, hloop⟩ := decompLoopFuel_spec (toCycleSum B).size _ (Nat.sub_le _ _) hc0 hd0
  rw [show (toCycleSum B).size * (1000 * (toCycleSum B).size ^ 2 + 1) + 1 =
    1000 * (toCycleSum B).size ^ 3 + (toCycleSum B).size + 1 by ring] at hloop
  rw [computeBasicDecompCost]; dsimp only; rw [cycleSizeCost_fst]
  have := Nat.le_self_pow (by decide : 3 ≠ 0) (toCycleSum B).size
  have := Nat.pow_le_pow_right hBpos (by decide : 2 ≤ 3)
  have := Nat.one_le_pow 3 _ hBpos; omega

/-- Computable $O(|B|^3)$ algorithm decomposing any consistent instance into basic sub-instances
with pairwise disjoint scaled supports. -/
def lemma2AlgoCost (A B : CycleList) : List (CycleList × CycleList × ℕ) × ℕ :=
  let rd := computeBasicDecompCost A B
  match rd.1 with | some L => (L, rd.2 + 1) | none => ([(A, [(1, 1)], 1)], rd.2 + 1)

/-- Full correctness specification of `lemma2AlgoCost` on consistent canonical instances. -/
theorem lemma2AlgoCost_spec {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hc : IsConsistent (toCycleSum A) (toCycleSum B)) :
    let L := (lemma2AlgoCost A B).1; let Ls := toSumTriples L
    IsCanonTripleList L ∧ L ≠ [] ∧ L.length ≤ (toCycleSum B).size ∧
      (∀ t ∈ Ls, IsBasic t.1 t.2.1 ∧ 0 < t.2.2) ∧
      (∀ t ∈ Ls, t.1.size = (toCycleSum A).size ∧
        finsetLcm t.1.support ∣ finsetLcm (toCycleSum A).support) ∧
      (Ls.map (fun t ↦ t.2.1.size)).sum ≤ (toCycleSum B).size ∧
      solutions (toCycleSum A) (toCycleSum B) = sumScaleSolutions Ls ∧
      Ls.Pairwise (fun t₁ t₂ ↦ Disjoint (scaleFinset t₁.2.2 (instanceSupport t₁.1 t₁.2.1))
        (scaleFinset t₂.2.2 (instanceSupport t₂.1 t₂.2.1))) ∧
      solCount (toCycleSum A) (toCycleSum B) = (Ls.map (fun t ↦ solCount t.1 t.2.1)).prod := by
  obtain ⟨hnone, hsome⟩ := computeBasicDecompCost_spec hA hB hc
  rw [lemma2AlgoCost]; dsimp only
  cases hs : (computeBasicDecompCost A B).1 with
  | some L =>
    dsimp only; obtain ⟨hcL, hdL, hbL, hlenL, hcntL⟩ := hsome L hs
    obtain ⟨hdec, hpw⟩ := isDisjointDecomposition_iff.mp hdL
    obtain ⟨hne, htriples, hAprops, hBsum, hsol⟩ := isDecomposition_iff.mp hdec
    exact ⟨hcL, fun h ↦ hne (by simp [h]), hlenL,
      fun t ht ↦ ⟨(isBasicDecomposition_iff.mp hbL).2 t ht, (htriples t ht).2.2⟩,
      hAprops, hBsum, hsol, hpw, hcntL⟩
  | none =>
    dsimp only; have hempty := hnone hs
    have hA_ne0 : toCycleSum A ≠ 0 := (isInstance_iff.mp (isConsistent_iff.mp hc).1).1
    have hBpos : 1 ≤ (toCycleSum B).size := pos_of_isConsistent_right hc
    have hC1_canon : IsCanonCycleList [(1, 1)] := isCanonCycleList_cons.mpr
      ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, isCanonCycleList_nil,
        fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    have hC1_eq : toCycleSum [(1, 1)] = cycle 1 := by simp [toCycleSum_cons]
    have hA_ne1 : toCycleSum A ≠ 1 := fun h1 ↦ (dvd_iff_solutions_nonempty hA_ne0).not.mpr
      (hempty ▸ Finset.not_nonempty_empty) ⟨toCycleSum B, by rw [h1, one_mul]⟩
    have hsol1 : solutions (toCycleSum A) (cycle 1) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun X hX ↦ by
        have := (size_eq_div_of_mem_solutions hA_ne0 hX).2; rw [size_cycle] at this
        exact hA_ne1 (size_eq_one_iff.mp (Nat.dvd_one.mp this))
    have hbasic1 : IsBasic (toCycleSum A) (cycle 1) := isBasic_iff.mpr
      ⟨isInstance_iff.mpr ⟨hA_ne0, cycle_ne_zero (by decide)⟩, fun b hb ↦ by
        rw [support_cycle_pos (by decide), Finset.mem_singleton] at hb; subst hb; exact one_dvd _⟩
    refine ⟨fun t ht ↦ (List.mem_singleton.mp ht) ▸ ⟨hA, hC1_canon⟩, by simp, by simp [hBpos],
      fun t ht ↦ ?_, fun t ht ↦ ?_, by simp [hC1_eq, size_cycle, hBpos],
      by rw [toSumTriples_cons, toSumTriples_nil, sumScaleSolutions_singleton,
        scaleCycleFinset_one, hC1_eq, hsol1, hempty],
      List.pairwise_singleton _ _, by simp [hC1_eq, solCount_def, hempty, hsol1]⟩
    · rw [toSumTriples_cons, toSumTriples_nil, List.mem_singleton] at ht; subst ht
      rw [hC1_eq]; exact ⟨hbasic1, Nat.zero_lt_one⟩
    · rw [toSumTriples_cons, toSumTriples_nil, List.mem_singleton] at ht; subst ht
      exact ⟨rfl, dvd_rfl⟩

/-- Cubic $O(|B|^3)$ step bound for `lemma2AlgoCost`. -/
theorem lemma2AlgoCost_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hc : IsConsistent (toCycleSum A) (toCycleSum B)) :
    (lemma2AlgoCost A B).2 ≤ 1071 * (toCycleSum B).size ^ 3 := by
  have := computeBasicDecompCost_snd_le hA hB hc
  have := Nat.one_le_pow 3 _ (pos_of_isConsistent_right hc)
  rw [lemma2AlgoCost]; cases (computeBasicDecompCost A B).1 <;> dsimp only <;> omega

/-! ### Main Solution-Counting Algorithm (`countSolutionsAlgoCost`) -/

/-- Multiply the solution counts across a list of basic instances using `bruteSupportSolveCost`. -/
def countBasicListCost : List (CycleList × CycleList × ℕ) → ℕ × ℕ
  | [] => (1, 1)
  | (Aᵢ, Bᵢ, _) :: rest =>
    let rs := bruteSupportSolveCost Aᵢ Bᵢ; let rr := countBasicListCost rest
    (rs.1.length * rr.1, rs.2 + rr.2 + 1)

/-- Computable solution-counting algorithm returning `(sol(A, B), cost)` by basic decomposition and
support-restricted enumeration. -/
def countSolutionsAlgoCost (A B : CycleList) : ℕ × ℕ :=
  if A.isEmpty then (0, 1)
  else if B.isEmpty then (1, 1)
  else
    let rc := isConsistentListCost A B
    if !rc.1 then (0, rc.2 + 1)
    else
      let rd := computeBasicDecompCost A B
      match rd.1 with
      | none => (0, rc.2 + rd.2 + 1)
      | some L => let rp := countBasicListCost L; (rp.1, rc.2 + rd.2 + rp.2 + 1)

private lemma isEmpty_eq_true_iff_size_eq_zero {L : CycleList} (hL : IsCanonCycleList L) :
    L.isEmpty = true ↔ (toCycleSum L).size = 0 := by
  cases L with
  | nil => simp
  | cons p rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, false_iff]
    have hp := (hL.pos_of_mem List.mem_cons_self).1
    have hle := le_size_of_mem_support (hL.mem_support_toCycleSum_iff.mpr ⟨p.2, List.mem_cons_self⟩)
    omega

private lemma countBasicListCost_fst :
    ∀ L : List (CycleList × CycleList × ℕ), IsCanonTripleList L →
      (countBasicListCost L).1 = ((toSumTriples L).map fun t ↦ solCount t.1 t.2.1).prod
  | [], _ => rfl
  | (Aᵢ, Bᵢ, pᵢ) :: rest, hcanon => by
    have hhead := hcanon (Aᵢ, Bᵢ, pᵢ) List.mem_cons_self
    rw [countBasicListCost, toSumTriples_cons, List.map_cons, List.prod_cons,
      bruteSupportSolveCost_length hhead.1 hhead.2,
      countBasicListCost_fst rest fun t ht ↦ hcanon t (List.mem_cons_of_mem _ ht)]

/-- Exact solution-count correctness of `countSolutionsAlgoCost` on canonical cycle lists. -/
theorem countSolutionsAlgoCost_fst {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) :
    (countSolutionsAlgoCost A B).1 = solCount (toCycleSum A) (toCycleSum B) := by
  rw [countSolutionsAlgoCost]
  by_cases hAsz : (toCycleSum A).size = 0
  · rw [ite_eq_left ((isEmpty_eq_true_iff_size_eq_zero hA).mpr hAsz),
      size_eq_zero_iff.mp hAsz, solCount_def]
    change 0 = (if (0 : CycleSum) = 0 then (∅ : Finset CycleSum) else _).card; simp
  · rw [ite_eq_right (mt (isEmpty_eq_true_iff_size_eq_zero hA).mp hAsz)]
    have hA0 := mt size_eq_zero_iff.mpr hAsz
    by_cases hBsz : (toCycleSum B).size = 0
    · rw [ite_eq_left ((isEmpty_eq_true_iff_size_eq_zero hB).mpr hBsz),
        size_eq_zero_iff.mp hBsz, solCount_def]
      have hsol0 : solutions (toCycleSum A) 0 = {0} := by
        ext X; rw [Finset.mem_singleton, mem_solutions_iff hA0]
        exact ⟨fun h ↦ (eq_zero_or_eq_zero_of_mul_eq_zero h).resolve_left hA0,
          fun h ↦ by rw [h, mul_zero]⟩
      rw [hsol0]; rfl
    · rw [ite_eq_right (mt (isEmpty_eq_true_iff_size_eq_zero hB).mp hBsz)]
      have hinst := isInstance_iff.mpr ⟨hA0, mt size_eq_zero_iff.mpr hBsz⟩
      by_cases hnc : (!(isConsistentListCost A B).1) = true
      · rw [ite_eq_left hnc]; dsimp only
        have hnot_cons : ¬ IsConsistent (toCycleSum A) (toCycleSum B) := fun hc ↦ by
          rw [(isConsistentListCost_fst_eq_true_iff hA hB).mpr hc] at hnc; cases hnc
        rw [solCount_def, solutions_eq_empty_of_not_isConsistent hinst hnot_cons, Finset.card_empty]
      · rw [ite_eq_right hnc]; dsimp only
        have hc := (isConsistentListCost_fst_eq_true_iff hA hB).mp
          (by cases h : (isConsistentListCost A B).1 <;> simp_all)
        obtain ⟨hnone, hsome⟩ := computeBasicDecompCost_spec hA hB hc
        cases hs : (computeBasicDecompCost A B).1 with
        | none => dsimp only; rw [solCount_def, hnone hs, Finset.card_empty]
        | some L =>
          dsimp only; obtain ⟨hcL, _, _, _, hcnt⟩ := hsome L hs
          rw [countBasicListCost_fst L hcL, hcnt]

private lemma countBasicListCost_snd_le {A B : CycleSum} (hApos : 1 ≤ A.size)
    (hAB : A.size ≤ B.size) :
    ∀ L : List (CycleList × CycleList × ℕ), IsCanonTripleList L →
      (∀ t ∈ toSumTriples L, IsBasic t.1 t.2.1 ∧ IsConsistent t.1 t.2.1 ∧
        t.1.size = A.size ∧ finsetLcm t.1.support ∣ finsetLcm A.support ∧ t.2.1.size ≤ B.size) →
      (countBasicListCost L).2 ≤ L.length * (210 * B.size ^ 2 *
        (B.size / A.size) ^ divisorsCard (finsetLcm A.support) + 1) + 1
  | [], _, _ => by simp [countBasicListCost]
  | (Aᵢ, Bᵢ, pᵢ) :: rest, hcanon, hprops => by
    obtain ⟨hAᵢc, hBᵢc⟩ := hcanon (Aᵢ, Bᵢ, pᵢ) List.mem_cons_self
    obtain ⟨hbᵢ, hcᵢ, hAszᵢ, hlcmᵢ, hBszᵢ⟩ :=
      hprops (toCycleSum Aᵢ, toCycleSum Bᵢ, pᵢ) List.mem_cons_self
    change IsCanonCycleList Aᵢ at hAᵢc; change IsCanonCycleList Bᵢ at hBᵢc
    change IsBasic (toCycleSum Aᵢ) (toCycleSum Bᵢ) at hbᵢ
    change IsConsistent (toCycleSum Aᵢ) (toCycleSum Bᵢ) at hcᵢ
    change (toCycleSum Aᵢ).size = A.size at hAszᵢ
    change finsetLcm (toCycleSum Aᵢ).support ∣ finsetLcm A.support at hlcmᵢ
    change (toCycleSum Bᵢ).size ≤ B.size at hBszᵢ
    have hcs := (bruteSupportSolveCost_snd_le_of_pos hAᵢc hBᵢc (hAszᵢ ▸ hApos)
      (pos_of_isConsistent_right hcᵢ)).trans_eq (by
        rw [max_eq_right ((Nat.le_div_iff_mul_le (hAszᵢ ▸ hApos)).mpr
          (by simpa using size_le_of_isConsistent hcᵢ))])
    have hdiv_pos : 1 ≤ B.size / A.size := (Nat.le_div_iff_mul_le hApos).mpr (by simpa using hAB)
    have hlcm_pos : 0 < finsetLcm A.support := finsetLcm_pos fun a ha ↦ pos_of_mem_support ha
    have hcard_le : ((toCycleSum Aᵢ).instanceSupport (toCycleSum Bᵢ)).card ≤
        divisorsCard (finsetLcm A.support) :=
      (card_instanceSupport_le_divisorsCard_of_isBasic hbᵢ).trans
        (divisorsCard_def _ ▸ Finset.card_le_card
          (Nat.divisors_subset_of_dvd hlcm_pos.ne' hlcmᵢ))
    have hdiv_le : (toCycleSum Bᵢ).size / (toCycleSum Aᵢ).size ≤ B.size / A.size := by
      rw [hAszᵢ]; exact Nat.div_le_div_right hBszᵢ
    have hpow_le := (Nat.pow_le_pow_left hdiv_le _).trans
      (Nat.pow_le_pow_right hdiv_pos hcard_le)
    have hcs' := hcs.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left 210 (Nat.pow_le_pow_left hBszᵢ 2)) hpow_le)
    have ih := countBasicListCost_snd_le hApos hAB rest
      (fun t ht ↦ hcanon t (List.mem_cons_of_mem _ ht))
      (fun t ht ↦ hprops t (List.mem_cons_of_mem _ ht))
    rw [countBasicListCost]; dsimp only; rw [List.length_cons, Nat.add_one_mul]; omega

/-- Direct running-time bound $O(|B|^3 (|B| / |A|)^{\mathrm{div}(\mathrm{lcm}\, L(A))})$ for
`countSolutionsAlgoCost` when `1 ≤ |A| ≤ |B|`. -/
theorem countSolutionsAlgoCost_snd_le_of_size_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hApos : 1 ≤ (toCycleSum A).size)
    (hAB : (toCycleSum A).size ≤ (toCycleSum B).size) :
    (countSolutionsAlgoCost A B).2 ≤ 1710 * (toCycleSum B).size ^ 3 *
      ((toCycleSum B).size / (toCycleSum A).size) ^
        divisorsCard (finsetLcm (toCycleSum A).support) := by
  have hBpos : 1 ≤ (toCycleSum B).size := hApos.trans hAB
  have hPpos : 1 ≤ ((toCycleSum B).size / (toCycleSum A).size) ^
      divisorsCard (finsetLcm (toCycleSum A).support) :=
    Nat.one_le_pow _ _ ((Nat.le_div_iff_mul_le hApos).mpr (by simpa using hAB))
  have hcCons := isConsistentListCost_snd_le_of_pos hA hB hBpos
  have := Nat.le_self_pow (by decide : 3 ≠ 0) (toCycleSum B).size
  have := Nat.pow_le_pow_right hBpos (by decide : 2 ≤ 3)
  have := Nat.one_le_pow 3 _ hBpos; have := Nat.le_mul_of_pos_right ((toCycleSum B).size ^ 3) hPpos
  rw [Nat.mul_assoc 1710, countSolutionsAlgoCost,
    ite_eq_right (mt (isEmpty_eq_true_iff_size_eq_zero hA).mp (by omega)),
    ite_eq_right (mt (isEmpty_eq_true_iff_size_eq_zero hB).mp (by omega))]
  by_cases hnc : (!(isConsistentListCost A B).1) = true
  · rw [ite_eq_left hnc]; dsimp only; omega
  · rw [ite_eq_right hnc]; dsimp only
    have hc := (isConsistentListCost_fst_eq_true_iff hA hB).mp
      (by cases h : (isConsistentListCost A B).1 <;> simp_all)
    have hcDec := computeBasicDecompCost_snd_le hA hB hc
    obtain ⟨_, hsome⟩ := computeBasicDecompCost_spec hA hB hc
    cases hs : (computeBasicDecompCost A B).1 with
    | none => dsimp only; omega
    | some L =>
      dsimp only; obtain ⟨hcL, hdL, hbL, hlenL, _⟩ := hsome L hs
      obtain ⟨_, htriples, hAprops, hBsum, _⟩ := isDecomposition_iff.mp hdL.1
      have hcProd := (countBasicListCost_snd_le hApos hAB L hcL fun t ht ↦
        ⟨(isBasicDecomposition_iff.mp hbL).2 t ht, (htriples t ht).2.1, (hAprops t ht).1,
          (hAprops t ht).2, (List.le_sum_of_mem (List.mem_map_of_mem ht)).trans hBsum⟩).trans
        ((Nat.add_le_add_right (Nat.mul_le_mul_right _ hlenL) 1).trans_eq (show
          (toCycleSum B).size * (210 * (toCycleSum B).size ^ 2 *
            ((toCycleSum B).size / (toCycleSum A).size) ^
              divisorsCard (finsetLcm (toCycleSum A).support) + 1) + 1 =
          210 * ((toCycleSum B).size ^ 3 * ((toCycleSum B).size / (toCycleSum A).size) ^
            divisorsCard (finsetLcm (toCycleSum A).support)) + (toCycleSum B).size + 1 by ring))
      change (isConsistentListCost A B).2 + (computeBasicDecompCost A B).2 +
        (countBasicListCost L).2 + 1 ≤ _; omega

/-- Running-time bound $O(|B|^3 \max(1, |B| / |A|)^{\mathrm{div}(\mathrm{lcm}\, L(A))})$ for
`countSolutionsAlgoCost` on arbitrary non-empty canonical sums of cycles `A, B` (`1 ≤ |A|`,
`1 ≤ |B|`). -/
theorem countSolutionsAlgoCost_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hApos : 1 ≤ (toCycleSum A).size)
    (hBpos : 1 ≤ (toCycleSum B).size) :
    (countSolutionsAlgoCost A B).2 ≤
      1710 * (toCycleSum B).size ^ 3 *
        (max 1 ((toCycleSum B).size / (toCycleSum A).size)) ^
          divisorsCard (finsetLcm (toCycleSum A).support) := by
  by_cases hAB : (toCycleSum A).size ≤ (toCycleSum B).size
  · rw [max_eq_right ((Nat.le_div_iff_mul_le hApos).mpr (by simpa using hAB))]
    exact countSolutionsAlgoCost_snd_le_of_size_le hA hB hApos hAB
  · have hPpos : 1 ≤ (max 1 ((toCycleSum B).size / (toCycleSum A).size)) ^
        divisorsCard (finsetLcm (toCycleSum A).support) := Nat.one_le_pow _ _ (le_max_left 1 _)
    have hcCons := isConsistentListCost_snd_le_of_pos hA hB hBpos
    have hnc : (!(isConsistentListCost A B).1) = true := by
      cases h : (isConsistentListCost A B).1; · rfl
      · exact absurd ((isConsistentListCost_fst_eq_true_iff hA hB).mp h)
          fun hc ↦ hAB (size_le_of_isConsistent hc)
    rw [Nat.mul_assoc 1710, countSolutionsAlgoCost,
      ite_eq_right (mt (isEmpty_eq_true_iff_size_eq_zero hA).mp (by omega)),
      ite_eq_right (mt (isEmpty_eq_true_iff_size_eq_zero hB).mp (by omega)), ite_eq_left hnc]
    have := Nat.pow_le_pow_right hBpos (by decide : 2 ≤ 3)
    have := Nat.one_le_pow 3 _ hBpos
    have := Nat.le_mul_of_pos_right ((toCycleSum B).size ^ 3) hPpos
    dsimp only; omega

/-- Unconditional running-time bound
$O((|B| + 1)^3 \max(1, |B| / |A|)^{\mathrm{div}(\mathrm{lcm}\, L(A))})$ for
`countSolutionsAlgoCost` on arbitrary canonical cycle lists, including empty sums of cycles. -/
theorem countSolutionsAlgoCost_snd_le_all {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) :
    (countSolutionsAlgoCost A B).2 ≤
      1710 * ((toCycleSum B).size + 1) ^ 3 *
        (max 1 ((toCycleSum B).size / (toCycleSum A).size)) ^
          divisorsCard (finsetLcm (toCycleSum A).support) := by
  have hPpos : 1 ≤ (max 1 ((toCycleSum B).size / (toCycleSum A).size)) ^
      divisorsCard (finsetLcm (toCycleSum A).support) := Nat.one_le_pow _ _ (le_max_left 1 _)
  by_cases hpos : 1 ≤ (toCycleSum A).size ∧ 1 ≤ (toCycleSum B).size
  · exact (countSolutionsAlgoCost_snd_le hA hB hpos.1 hpos.2).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1710 (Nat.pow_le_pow_left (by omega) 3)))
  · have h1_le : 1 ≤ ((toCycleSum B).size + 1) ^ 3 *
        (max 1 ((toCycleSum B).size / (toCycleSum A).size)) ^
          divisorsCard (finsetLcm (toCycleSum A).support) :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) hPpos
    rw [Nat.mul_assoc 1710, countSolutionsAlgoCost]
    by_cases hAe : A.isEmpty = true
    · rw [ite_eq_left hAe]; dsimp only; omega
    · have hApos : 1 ≤ (toCycleSum A).size := by
        have := mt (isEmpty_eq_true_iff_size_eq_zero hA).mpr hAe; omega
      have hBe : B.isEmpty = true :=
        (isEmpty_eq_true_iff_size_eq_zero hB).mpr (by omega)
      rw [ite_eq_right hAe, ite_eq_left hBe]; dsimp only; omega

end CycleSum
end Papers.arxiv_2504_11943
