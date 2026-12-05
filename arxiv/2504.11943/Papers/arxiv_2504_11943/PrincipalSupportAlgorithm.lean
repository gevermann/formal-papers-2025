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

public import Papers.arxiv_2504_11943.BruteForceAlgorithm
public import Papers.arxiv_2504_11943.DecompositionTheory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Principal-Support Solver and Greedy Extension
Section 5 (`2026-01-07_div_R1.tex`,
`lines 1048-1115`): $L'(A, B) = L(A, B) \setminus L(B)$ in $O(|B|^2)$, greedy $O(|B|^3)$ extension,
solver in $O(|B|^3 (|B| / |A|)^{|L'(A, B)|})$, and $O(|B|^4)$ / $O(|B|^3)$ polynomial cases.
-/

@[expose] public section
namespace Papers.arxiv_2504_11943
namespace CycleSum
private lemma length_le_size_of_isCanon {L : CycleList} (hL : IsCanonCycleList L) :
    L.length ≤ (toCycleSum L).size := by have := length_mul_succ_le_two_mul_size hL; nlinarith
private lemma key_le_size_of_isCanon {L : CycleList} (hL : IsCanonCycleList L) {p : ℕ × ℕ}
    (hp : p ∈ L) : p.1 ≤ (toCycleSum L).size :=
  le_size_of_mem_support (hL.mem_support_toCycleSum_iff.mpr ⟨p.2, hp⟩)
private lemma tsub_le_self_cycleSum (U V : CycleSum) : V - U ≤ V :=
  le_iff_coeff.mpr fun l ↦ by rw [coeff_tsub]; exact Nat.sub_le _ _
private lemma cycleSum_size_le_of_le {U V : CycleSum} (h : U ≤ V) : U.size ≤ V.size := by
  have hs := congrArg size (add_tsub_cancel_of_le h); rw [size.map_add] at hs; omega
private lemma mul_log_le_of_sq_le {k n m : ℕ} (hk : k ^ 2 ≤ 2 * n) (hnm : n ≤ m)
    (hm1 : 1 ≤ m) : k * Nat.log 2 (2 * m + 1) ≤ 4 * m := by
  have hpow : ∀ j : ℕ, j ^ 2 ≤ 2 * 2 ^ j := fun j ↦ by
    induction j using Nat.strong_induction_on with | ind j ih =>
      rcases j with _ | _ | _ | _ | j <;> try decide
      calc (j + 4) ^ 2 ≤ 2 * (j + 3) ^ 2 := by ring_nf; omega
        _ ≤ 2 * (2 * 2 ^ (j + 3)) := Nat.mul_le_mul_left 2 (ih (j + 3) (by omega))
        _ = 2 * 2 ^ (j + 4) := by rw [Nat.pow_succ']; ring
  have hlog := (hpow (Nat.log 2 (2 * m + 1))).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega)))
  refine (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ?_; rw [mul_pow]
  exact (Nat.mul_le_mul (hk.trans (Nat.mul_le_mul_left 2 hnm)) hlog).trans (by nlinarith)
private noncomputable def filterSupport (X : CycleSum) (S : Finset ℕ) : CycleSum :=
  ⟨X.toFinsupp.filter fun q : ℕ+ ↦ (q : ℕ) ∈ S⟩
private lemma coeff_filterSupport (X : CycleSum) (S : Finset ℕ) (l : ℕ) :
    (filterSupport X S).coeff l = if l ∈ S then X.coeff l else 0 := by
  by_cases hl : 0 < l
  · rw [coeff_def, filterSupport]; simp only [hl, ↓reduceDIte, Finsupp.filter_apply]
    change (if l ∈ S then X.toFinsupp (Nat.toPNat l hl) else 0) = _; rw [← coeff_pnat]; rfl
  · simp [Nat.eq_zero_of_not_pos hl]

/-- Filter out elements belonging to `(toCycleSum B).support` from a sorted support list. -/
def filterNotMemSupportCost (B : CycleList) : List ℕ → List ℕ × ℕ
  | [] => ([], 1)
  | x :: rest =>
    let (mem, c₁) := cycleListMemSupportCost x B; let (tail, c₂) := filterNotMemSupportCost B rest
    ((if mem then tail else x :: tail), c₁ + c₂ + 1)
private lemma filterNotMemSupportCost_props {B : CycleList} (hB : IsCanonCycleList B) (L : List ℕ) :
    (∀ x, x ∈ (filterNotMemSupportCost B L).1 ↔ x ∈ L ∧ x ∉ (toCycleSum B).support) ∧
      (filterNotMemSupportCost B L).2 ≤ L.length * (B.length + 2) + 1 := by
  induction L with | nil => simp [filterNotMemSupportCost] | cons y rest ih =>
    rw [filterNotMemSupportCost]; dsimp only; refine ⟨fun x ↦ ?_, ?_⟩
    · rw [List.mem_cons]; by_cases hy : (cycleListMemSupportCost y B).1 = true
      · have hyB := (cycleListMemSupportCost_fst_eq_true_iff hB).mp hy; rw [ite_eq_left hy, ih.1]
        exact ⟨fun h ↦ ⟨Or.inr h.1, h.2⟩, fun ⟨h, n⟩ ↦ ⟨h.resolve_left fun e ↦ n (e ▸ hyB), n⟩⟩
      · have hyN := mt (cycleListMemSupportCost_fst_eq_true_iff hB).mpr hy
        rw [ite_eq_right hy, List.mem_cons, ih.1]
        exact ⟨by rintro (rfl | h); exacts [⟨Or.inl rfl, hyN⟩, ⟨Or.inr h.1, h.2⟩],
          by rintro ⟨rfl | h, n⟩; exacts [Or.inl rfl, Or.inr ⟨h, n⟩]⟩
    · have := cycleListMemSupportCost_snd_le y B; have := ih.2
      rw [List.length_cons, Nat.add_one_mul]; omega

/-- Cost-instrumented algorithm computing sorted $L'(A, B) = L(A, B) \setminus L(B)$. -/
def principalSupportListCost (A B : CycleList) : List ℕ × ℕ :=
  let (L, c₁) := instanceSupportListCost A B; let (L', c₂) := filterNotMemSupportCost B L
  (L', c₁ + c₂ + 1)

/-- Every list returned by `principalSupportListCost` is strictly increasing. -/
theorem isChain_lt_principalSupportListCost (A B : CycleList) :
    (principalSupportListCost A B).1.IsChain (· < ·) := by
  suffices ∀ L : List ℕ, L.IsChain (· < ·) → (filterNotMemSupportCost B L).1.IsChain (· < ·) ∧
      ∀ x ∈ (filterNotMemSupportCost B L).1, x ∈ L from
    (this _ (isChain_lt_instanceSupportListCost A B)).1
  intro L hL; induction L with | nil => simp [filterNotMemSupportCost] | cons y rest ih =>
    obtain ⟨hc, hsub⟩ := ih hL.tail; have hgt := (List.pairwise_cons.mp hL.pairwise).1
    rw [filterNotMemSupportCost]; dsimp only; split_ifs
    · exact ⟨hc, fun x hx ↦ List.mem_cons_of_mem _ (hsub x hx)⟩
    · exact ⟨List.isChain_cons.mpr ⟨fun z hz ↦ hgt z (hsub z (List.mem_of_mem_head? hz)), hc⟩,
        fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ List.mem_cons_self)
          fun h ↦ List.mem_cons_of_mem _ (hsub x h)⟩

/-- Membership characterization for `principalSupportListCost`. -/
theorem mem_principalSupportListCost_iff {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (x : ℕ) :
    x ∈ (principalSupportListCost A B).1 ↔ x ∈ principalSupport (toCycleSum A) (toCycleSum B) := by
  rw [principalSupportListCost]; dsimp only; rw [(filterNotMemSupportCost_props hB _).1 x,
    mem_instanceSupportListCost_iff hA hB x, mem_principalSupport]

/-- `toFinset`, `Nodup`, and length characterization for `principalSupportListCost`. -/
theorem toFinset_principalSupportListCost {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) :
    (principalSupportListCost A B).1.toFinset = principalSupport (toCycleSum A) (toCycleSum B) ∧
      (principalSupportListCost A B).1.Nodup ∧ (principalSupportListCost A B).1.length =
        (principalSupport (toCycleSum A) (toCycleSum B)).card := by
  have hnd := (isChain_lt_principalSupportListCost A B).pairwise.nodup
  have hset : (principalSupportListCost A B).1.toFinset =
      principalSupport (toCycleSum A) (toCycleSum B) :=
    Finset.ext fun x ↦ by rw [List.mem_toFinset, mem_principalSupportListCost_iff hA hB x]
  exact ⟨hset, hnd, by rw [← List.toFinset_card_of_nodup hnd, hset]⟩
private lemma principalSupportListCost_snd_tail_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) : (principalSupportListCost A B).2 ≤
      (instanceSupportListCost A B).2 + (toCycleSum B).size * ((toCycleSum B).size + 2) + 2 := by
  have hLlen : (instanceSupportListCost A B).1.length ≤ (toCycleSum B).size := by
    rw [(toFinset_instanceSupportListCost hA hB).2.2]; exact (Finset.card_le_card
      (Finset.filter_subset _ _)).trans (by simpa [Nat.card_Icc] using Nat.div_le_self _ _)
  have := (filterNotMemSupportCost_props hB (instanceSupportListCost A B).1).2
  have := length_le_size_of_isCanon hB
  have := Nat.mul_le_mul hLlen (by omega : B.length + 2 ≤ (toCycleSum B).size + 2)
  have hdef : (principalSupportListCost A B).2 = (instanceSupportListCost A B).2 +
      (filterNotMemSupportCost B (instanceSupportListCost A B).1).2 + 1 := rfl; omega

/-- Sharp $O(|B|^2)$ step bound for `principalSupportListCost` on canonical lists with `1 ≤ |B|`,
independent of `|A|`. -/
theorem principalSupportListCost_snd_le_of_pos {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hBpos : 1 ≤ (toCycleSum B).size) :
    (principalSupportListCost A B).2 ≤ 30 * (toCycleSum B).size ^ 2 := by
  have := instanceSupportListCost_snd_le_of_pos hA hB hBpos
  have := principalSupportListCost_snd_tail_le hA hB; nlinarith

/-- Unconditional quadratic $O((|B| + 1)^2)$ step bound for `principalSupportListCost`,
independent of `|A|`. -/
theorem principalSupportListCost_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) : (principalSupportListCost A B).2 ≤
      30 * ((toCycleSum B).size + 1) ^ 2 := by
  have := instanceSupportListCost_snd_le hA hB; have := principalSupportListCost_snd_tail_le hA hB
  have : (toCycleSum B).size * ((toCycleSum B).size + 2) + 2 ≤
      8 * ((toCycleSum B).size + 1) ^ 2 := by nlinarith
  omega

/-- Greedy extension loop subtracting `A * cycle b` for the minimum remaining cycle length `b`. -/
def extendLoopCost (A : CycleList) : ℕ → CycleList → CycleList → Option CycleList × ℕ
  | _, [], Ycur => (some Ycur, 1)
  | 0, _ :: _, _ => (none, 1)
  | rem + 1, (b, cb) :: Btl, Ycur =>
    let (Ab, c₁) := cycleListMulCost A [(b, 1)]; let (ok, c₂) := cycleListLeCost Ab ((b, cb) :: Btl)
    if !ok then (none, c₁ + c₂ + 1) else
      let (Bnext, c₃) := cycleListSubCost Ab ((b, cb) :: Btl)
      let (Ynext, c₄) := cycleListInsertCost b 1 Ycur
      let (res, c₅) := extendLoopCost A rem Bnext Ynext; (res, c₁ + c₂ + c₃ + c₄ + c₅ + 1)

/-- Decides whether `X` extends by `Y` (`L(Y) ⊆ L(B)`) to `A(X + Y) = B`. -/
def extendFromPrincipalSupportCost (A B X : CycleList) : Option CycleList × ℕ :=
  if A.isEmpty then (none, 1)
  else
    let (Bsz, cB) := cycleSizeCost B
    if Bsz = 0 then (if X = [] then some [] else none, cB + 1)
    else
      match cycleSizeBoundedCost A Bsz with
      | (none, cA) => (none, cB + cA + 1)
      | (some Asz, cA) =>
        match cycleSizeBoundedCost X (Bsz / Asz) with
        | (none, cX) => (none, cB + cA + cX + 1)
        | (some _, cX) =>
          let (AX, c₁) := cycleListMulCost A X; let (leOk, c₂) := cycleListLeCost AX B
          if !leOk then (none, cB + cA + cX + c₁ + c₂ + 1)
          else let (B₀, c₃) := cycleListSubCost AX B; let (res, c₄) := extendLoopCost A Bsz B₀ []
            (res, cB + cA + cX + c₁ + c₂ + c₃ + c₄ + 1)
private lemma extendLoopCost_sound {A B : CycleList} : ∀ (rem : ℕ) (Bcur Ycur Y : CycleList),
    IsCanonCycleList Bcur → IsCanonCycleList Ycur → toCycleSum Bcur ≤ toCycleSum B →
    (toCycleSum Ycur).support ⊆ (toCycleSum B).support →
    (extendLoopCost A rem Bcur Ycur).1 = some Y → IsCanonCycleList Y ∧
      (toCycleSum Y).support ⊆ (toCycleSum B).support ∧
      toCycleSum A * toCycleSum Y = toCycleSum A * toCycleSum Ycur + toCycleSum Bcur := by
  intro rem; induction rem with
  | zero => rintro (_ | ⟨_, _⟩) Ycur Y _ hYcur _ hYsupp hres <;> rw [extendLoopCost] at hres
            · injection hres with h; subst h; simp [hYcur, hYsupp]
            · simp at hres
  | succ rem ih =>
    rintro (_ | ⟨⟨b, cb⟩, Btail⟩) Ycur Y hBcur hYcur hBle hYsupp hres
    · rw [extendLoopCost] at hres; injection hres with h; subst h; simp [hYcur, hYsupp]
    · have hb_pos := (hBcur.pos_of_mem List.mem_cons_self).1
      rw [extendLoopCost] at hres; dsimp only at hres; set Ab := (cycleListMulCost A [(b, 1)]).1
      cases hok : (cycleListLeCost Ab ((b, cb) :: Btail)).1 <;> rw [hok] at hres; · simp at hres
      rw [Bool.not_true, ite_eq_right Bool.false_ne_true] at hres; dsimp only at hres
      have hAb_can := isCanonCycleList_cycleListMulCost A [(b, 1)]
      have hAb_eq : toCycleSum Ab = toCycleSum A * cycle b := by
        simp [Ab, toCycleSum_cycleListMulCost]
      have hBnext_eq := toCycleSum_cycleListSubCost hAb_can hBcur
      have hYnext_eq : toCycleSum (cycleListInsertCost b 1 Ycur).1 =
          toCycleSum Ycur + cycle b := by simp [toCycleSum_cycleListInsertCost]
      have hb_supp : b ∈ (toCycleSum B).support := mem_support_iff.mpr (lt_of_lt_of_le
        (mem_support_iff.mp (hBcur.mem_support_toCycleSum_iff.mpr ⟨cb, List.mem_cons_self⟩))
        (le_iff_coeff.mp hBle b))
      have hYs : (toCycleSum (cycleListInsertCost b 1 Ycur).1).support ⊆ (toCycleSum B).support :=
        by rw [hYnext_eq, support_add, support_cycle_pos hb_pos]
           exact Finset.union_subset hYsupp (Finset.singleton_subset_iff.mpr hb_supp)
      obtain ⟨hYc, hYs', hmul⟩ := ih _ _ Y (isCanonCycleList_cycleListSubCost Ab hBcur)
        (isCanonCycleList_cycleListInsertCost b 1 hYcur)
        (le_trans (hBnext_eq ▸ tsub_le_self_cycleSum _ _) hBle) hYs hres
      exact ⟨hYc, hYs', by rw [hmul, hYnext_eq, left_distrib, add_assoc, ← hAb_eq, hBnext_eq,
        add_tsub_cancel_of_le ((cycleListLeCost_fst_eq_true_iff hAb_can hBcur).mp hok)]⟩
private lemma extendLoopCost_complete {A B : CycleList} (hA0 : toCycleSum A ≠ 0)
    {Y₀ : CycleSum} (hY₀ : Y₀.support ⊆ (toCycleSum B).support)
    (hdvd : toCycleSum A ∣ toCycleSum B) : ∀ (rem : ℕ) (Bcur Ycur : CycleList),
      IsCanonCycleList Bcur → IsCanonCycleList Ycur → toCycleSum Ycur ≤ Y₀ →
      toCycleSum A * (Y₀ - toCycleSum Ycur) = toCycleSum Bcur → (toCycleSum Bcur).size ≤ rem →
      ∃ Y : CycleList, (extendLoopCost A rem Bcur Ycur).1 = some Y ∧ toCycleSum Y = Y₀ := by
  have hnil : ∀ Yc, Yc ≤ Y₀ → toCycleSum A * (Y₀ - Yc) = 0 → Yc = Y₀ := fun Yc hle hm ↦
    le_antisymm hle (le_iff_coeff.mpr fun l ↦ by
      have hc := congrArg (fun Z : CycleSum ↦ Z.coeff l)
        ((eq_zero_or_eq_zero_of_mul_eq_zero hm).resolve_left hA0)
      rw [coeff_tsub, coeff_zero_left] at hc; omega)
  intro rem; induction rem with
  | zero => rintro (_ | ⟨p, _⟩) Ycur hBcur _ hYle hmul hrem
            · exact ⟨Ycur, by simp [extendLoopCost], hnil _ hYle (by rwa [toCycleSum_nil] at hmul)⟩
            · have := key_le_size_of_isCanon hBcur List.mem_cons_self
              have := (hBcur.pos_of_mem List.mem_cons_self).1; omega
  | succ rem ih =>
    rintro (_ | ⟨⟨b, cb⟩, Btail⟩) Ycur hBcur hYcur hYle hmul hrem
    · exact ⟨Ycur, by simp [extendLoopCost], hnil _ hYle (by rwa [toCycleSum_nil] at hmul)⟩
    · have hb_pos := (hBcur.pos_of_mem List.mem_cons_self).1
      have hBne : toCycleSum ((b, cb) :: Btail) ≠ 0 := fun h0 ↦ Finset.notMem_empty b
        (support_zero ▸ h0 ▸ hBcur.mem_support_toCycleSum_iff.mpr ⟨cb, List.mem_cons_self⟩)
      have hmin := exists_min_cycle_le_of_mul_eq hBne hY₀ hdvd hmul; dsimp only at hmin
      have hb_min : ∀ hne, (toCycleSum ((b, cb) :: Btail)).support.min' hne = b := fun hne ↦
        (Finset.min'_eq_iff _ hne b).mpr
          ⟨hBcur.mem_support_toCycleSum_iff.mpr ⟨cb, List.mem_cons_self⟩, fun x hx ↦ by
            obtain ⟨c, hc⟩ := hBcur.mem_support_toCycleSum_iff.mp hx
            exact (List.mem_cons.mp hc).elim (fun h ↦ by cases h; exact le_rfl)
              fun h ↦ ((isCanonCycleList_cons.mp hBcur).2.2 (x, c) h).le⟩
      rw [hb_min] at hmin; have hAb_can := isCanonCycleList_cycleListMulCost A [(b, 1)]
      have hAb_eq : toCycleSum (cycleListMulCost A [(b, 1)]).1 = toCycleSum A * cycle b := by
        simp [toCycleSum_cycleListMulCost]
      have hok := (cycleListLeCost_fst_eq_true_iff hAb_can hBcur).mpr (hAb_eq ▸ hmin.2)
      have hcb_le : cycle b ≤ Y₀ - toCycleSum Ycur := by
        rw [← one_smul ℕ (cycle b)]; exact nsmul_cycle_le_of_le_coeff (mem_support_iff.mp hmin.1)
      have hYnext_eq : toCycleSum (cycleListInsertCost b 1 Ycur).1 =
          toCycleSum Ycur + cycle b := by simp [toCycleSum_cycleListInsertCost]
      have hBnext_eq : toCycleSum (cycleListSubCost (cycleListMulCost A [(b, 1)]).1
          ((b, cb) :: Btail)).1 = toCycleSum ((b, cb) :: Btail) - toCycleSum A * cycle b := by
        rw [toCycleSum_cycleListSubCost hAb_can hBcur, hAb_eq]
      have hmul_next : toCycleSum A * (Y₀ - toCycleSum (cycleListInsertCost b 1 Ycur).1) =
          toCycleSum (cycleListSubCost (cycleListMulCost A [(b, 1)]).1 ((b, cb) :: Btail)).1 :=
        ext_coeff_all fun l ↦ by
          rw [hYnext_eq, hBnext_eq]
          have hsub : Y₀ - (toCycleSum Ycur + cycle b) = Y₀ - toCycleSum Ycur - cycle b :=
            ext_coeff_all fun m ↦ by simp only [coeff_tsub, coeff_add, Nat.sub_sub]
          have hc : (toCycleSum A * cycle b).coeff l +
              (toCycleSum A * (Y₀ - toCycleSum Ycur - cycle b)).coeff l =
              (toCycleSum ((b, cb) :: Btail)).coeff l := by
            rw [← coeff_add, ← left_distrib, add_tsub_cancel_of_le hcb_le, hmul]
          rw [hsub, coeff_tsub]; omega
      have hYle_next : toCycleSum (cycleListInsertCost b 1 Ycur).1 ≤ Y₀ := by
        rw [hYnext_eq, le_iff_coeff]; intro l
        have := le_iff_coeff.mp hYle l; have := le_iff_coeff.mp hcb_le l
        rw [coeff_add]; rw [coeff_tsub] at this; omega
      have hAb_sz_pos : 1 ≤ (toCycleSum A * cycle b).size := by
        rw [size.map_mul, size_cycle]
        exact mul_pos (Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hA0)) hb_pos
      obtain ⟨Y, hYeq, hYval⟩ := ih _ _ (isCanonCycleList_cycleListSubCost _ hBcur)
        (isCanonCycleList_cycleListInsertCost b 1 hYcur) hYle_next hmul_next
        (by rw [hBnext_eq, size_tsub hmin.2]; omega)
      refine ⟨Y, ?_, hYval⟩; rw [extendLoopCost]; dsimp only
      rw [hok, Bool.not_true, ite_eq_right Bool.false_ne_true]; exact hYeq

/-- Soundness, uniqueness, and completeness of `extendFromPrincipalSupportCost`. -/
theorem extendFromPrincipalSupportCost_spec {A B X : CycleList}
    (hA : IsCanonCycleList A) (hB : IsCanonCycleList B) (hA0 : toCycleSum A ≠ 0) :
    (∀ Y : CycleList, (extendFromPrincipalSupportCost A B X).1 = some Y →
      IsCanonCycleList Y ∧ (toCycleSum Y).support ⊆ (toCycleSum B).support ∧
        toCycleSum A * (toCycleSum X + toCycleSum Y) = toCycleSum B) ∧
    (IsCanonCycleList X → ∀ Y₀ : CycleSum, Y₀.support ⊆ (toCycleSum B).support →
      toCycleSum A * (toCycleSum X + Y₀) = toCycleSum B →
      ∃ Y : CycleList, (extendFromPrincipalSupportCost A B X).1 = some Y ∧ toCycleSum Y = Y₀) := by
  have hAsz0 : (toCycleSum A).size ≠ 0 := mt size_eq_zero_iff.mp hA0
  have hAemp : A.isEmpty = false := by
    cases A with
    | nil => exact absurd toCycleSum_nil hA0
    | cons _ _ => rfl
  constructor
  · intro Y hY; rw [extendFromPrincipalSupportCost, ite_eq_right (by simp [hAemp])] at hY
    dsimp only at hY; rw [cycleSizeCost_fst] at hY
    by_cases hB0 : (toCycleSum B).size = 0
    · rw [ite_eq_left hB0] at hY; dsimp only at hY; have hBz := size_eq_zero_iff.mp hB0
      rcases eq_or_ne X [] with rfl | hX; swap; · rw [ite_eq_right hX] at hY; simp at hY
      rw [ite_eq_left rfl] at hY; injection hY with h; subst h
      exact ⟨isCanonCycleList_nil, by simp [hBz], by simp [hBz]⟩
    · rw [ite_eq_right hB0, ← Prod.mk.eta (p := cycleSizeBoundedCost A (toCycleSum B).size)] at hY
      by_cases hlt : (toCycleSum B).size < (toCycleSum A).size
      · rw [cycleSizeBoundedCost_fst_eq,
          ite_eq_right (fun h ↦ absurd h.2 (not_le_of_gt hlt))] at hY; simp at hY
      · rw [cycleSizeBoundedCost_fst_eq, ite_eq_left ⟨hA, not_lt.mp hlt⟩] at hY; dsimp only at hY
        rcases hokX : cycleSizeBoundedCost X ((toCycleSum B).size / (toCycleSum A).size) with
          ⟨_ | s, cX⟩ <;> rw [hokX] at hY <;> dsimp only at hY; · simp at hY
        cases hle : (cycleListLeCost (cycleListMulCost A X).1 B).1 <;> rw [hle] at hY; · simp at hY
        rw [Bool.not_true, ite_eq_right Bool.false_ne_true] at hY; dsimp only at hY
        have hAXc := isCanonCycleList_cycleListMulCost A X
        have hAXe := toCycleSum_cycleListMulCost A X
        have hAXl := hAXe ▸ (cycleListLeCost_fst_eq_true_iff hAXc hB).mp hle
        have hB0e := (toCycleSum_cycleListSubCost hAXc hB).trans (by rw [hAXe])
        obtain ⟨hYc, hYs, hmul⟩ := extendLoopCost_sound (toCycleSum B).size _ [] Y
          (isCanonCycleList_cycleListSubCost _ hB) isCanonCycleList_nil
          (hB0e ▸ tsub_le_self_cycleSum _ _) (by simp) hY
        exact ⟨hYc, hYs, by rw [left_distrib, hmul, toCycleSum_nil, mul_zero, zero_add, hB0e,
          add_tsub_cancel_of_le hAXl]⟩
  · intro hX Y₀ hY₀ hmul; rw [extendFromPrincipalSupportCost, ite_eq_right (by simp [hAemp])]
    dsimp only; rw [cycleSizeCost_fst]
    by_cases hB0 : (toCycleSum B).size = 0
    · rw [size_eq_zero_iff.mp hB0] at hmul
      have hXY0 := (eq_zero_or_eq_zero_of_mul_eq_zero hmul).resolve_left hA0
      have hX0 : toCycleSum X = 0 := size_eq_zero_iff.mp (by
        have := congrArg size hXY0; rw [size.map_add, size.map_zero] at this; omega)
      rw [ite_eq_left hB0,
        ite_eq_left (toCycleSum_injective_on_isCanonCycleList hX isCanonCycleList_nil hX0)]
      exact ⟨[], rfl, by rwa [hX0, zero_add, eq_comm] at hXY0⟩
    · have hsz : (toCycleSum A).size * ((toCycleSum X).size + Y₀.size) = (toCycleSum B).size := by
        rw [← size.map_add, ← size.map_mul, hmul]
      have hXYp : 1 ≤ (toCycleSum X).size + Y₀.size := by
        by_contra h0; rw [show (toCycleSum X).size + Y₀.size = 0 by omega, mul_zero] at hsz; omega
      have hAB : (toCycleSum A).size ≤ (toCycleSum B).size := hsz ▸ Nat.le_mul_of_pos_right _ hXYp
      have hXle : (toCycleSum X).size ≤ (toCycleSum B).size / (toCycleSum A).size :=
        (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hAsz0)).mpr (by rw [mul_comm]; nlinarith)
      have hokX := (cycleSizeBoundedCost_fst_eq_some_iff X
        ((toCycleSum B).size / (toCycleSum A).size)).mpr ⟨hX, hXle⟩
      have hAXc := isCanonCycleList_cycleListMulCost A X
      have hAXe := toCycleSum_cycleListMulCost A X
      have hAXl : toCycleSum A * toCycleSum X ≤ toCycleSum B := by
        rw [← hmul, left_distrib, le_iff_coeff]; intro l; rw [coeff_add]; exact Nat.le_add_right _ _
      have hle := (cycleListLeCost_fst_eq_true_iff hAXc hB).mpr (hAXe ▸ hAXl)
      have hB0e := (toCycleSum_cycleListSubCost hAXc hB).trans (by rw [hAXe])
      have hmul₀ : toCycleSum A * (Y₀ - toCycleSum ([] : CycleList)) =
          toCycleSum (cycleListSubCost (cycleListMulCost A X).1 B).1 :=
        add_left_cancel (a := toCycleSum A * toCycleSum X) (by
          rw [toCycleSum_nil, tsub_zero, hB0e, ← left_distrib, hmul, add_tsub_cancel_of_le hAXl])
      obtain ⟨Y, hYeq, hYval⟩ := extendLoopCost_complete hA0 hY₀ ⟨toCycleSum X + Y₀, hmul.symm⟩
        (toCycleSum B).size _ [] (isCanonCycleList_cycleListSubCost _ hB) isCanonCycleList_nil
        (by rw [toCycleSum_nil, le_iff_coeff]; intro l; simp) hmul₀
        (cycleSum_size_le_of_le (hB0e ▸ tsub_le_self_cycleSum _ _))
      rw [ite_eq_right hB0, ← Prod.mk.eta (p := cycleSizeBoundedCost A (toCycleSum B).size),
        cycleSizeBoundedCost_fst_eq, ite_eq_left ⟨hA, hAB⟩]; dsimp only
      rw [← Prod.mk.eta (p := cycleSizeBoundedCost X ((toCycleSum B).size / (toCycleSum A).size)),
        hokX]; dsimp only
      rw [hle, Bool.not_true, ite_eq_right Bool.false_ne_true]; exact ⟨Y, hYeq, hYval⟩
private lemma extendLoopCost_snd_le {A : CycleList} (hA : IsCanonCycleList A) {Bsz : ℕ}
    (hAB : (toCycleSum A).size ≤ Bsz) (hBpos : 1 ≤ Bsz) : ∀ (rem : ℕ) (Bcur Ycur : CycleList),
      IsCanonCycleList Bcur → (toCycleSum Bcur).size ≤ Bsz → Ycur.length + rem ≤ Bsz →
      (extendLoopCost A rem Bcur Ycur).2 ≤ rem * (42 * Bsz) + 1 := by
  intro rem; induction rem with
  | zero => intro B _ _ _ _; cases B <;> simp [extendLoopCost]
  | succ rem ih =>
    rintro (_ | ⟨⟨b, cb⟩, Btail⟩) Ycur hBcur hBcur_sz hYlen; · simp [extendLoopCost]
    have hb_le := (key_le_size_of_isCanon hBcur List.mem_cons_self).trans hBcur_sz
    have hc1_raw := cycleListMulCost_snd_le_of_key_le (A := A) (X := [(b, 1)]) (mA := Bsz)
      (mX := Bsz) (fun _ hp ↦ (key_le_size_of_isCanon hA hp).trans hAB)
      (fun q hq ↦ (List.mem_singleton.mp hq) ▸ hb_le)
    have := mul_log_le_of_sq_le (length_sq_le_two_mul_size hA) hAB hBpos
    have := (length_sq_le_two_mul_size hA).trans (Nat.mul_le_mul_left 2 hAB)
    have := (length_le_size_of_isCanon hA).trans hAB
    rw [List.length_singleton, show Bsz + Bsz + 1 = 2 * Bsz + 1 by ring,
      show A.length * 1 * (4 * Nat.log 2 (2 * Bsz + 1) + A.length * 1 + 10) + 2 * A.length + 1 =
        4 * (A.length * Nat.log 2 (2 * Bsz + 1)) + A.length ^ 2 + 12 * A.length + 1 by ring]
      at hc1_raw; have hc1 : (cycleListMulCost A [(b, 1)]).2 ≤ 30 * Bsz + 1 := by omega
    set Ab := (cycleListMulCost A [(b, 1)]).1
    have hAb_can := isCanonCycleList_cycleListMulCost A [(b, 1)]
    have hAb_sz : (toCycleSum Ab).size ≤ Bsz ^ 2 := by
      dsimp only [Ab]; rw [toCycleSum_cycleListMulCost, toCycleSum_cons, toCycleSum_nil,
        one_smul, add_zero, size.map_mul, size_cycle, sq]; exact Nat.mul_le_mul hAB hb_le
    have hAb_len : Ab.length ≤ 2 * Bsz := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp <|
      (length_sq_le_two_mul_size hAb_can).trans
        ((Nat.mul_le_mul_left 2 hAb_sz).trans (by nlinarith))
    have := (length_le_size_of_isCanon hBcur).trans hBcur_sz
    have hc2 := (cycleListLeCost_snd_le Ab ((b, cb) :: Btail)).trans (by omega :
      Ab.length + ((b, cb) :: Btail).length + 1 ≤ 3 * Bsz + 1)
    have hc3 := (cycleListSubCost_snd_le Ab ((b, cb) :: Btail)).trans (by omega :
      Ab.length + ((b, cb) :: Btail).length + 1 ≤ 3 * Bsz + 1)
    have hc4 := (cycleListInsertCost_snd_le b 1 Ycur).trans (by omega : Ycur.length + 1 ≤ Bsz + 1)
    set Bnext := (cycleListSubCost Ab ((b, cb) :: Btail)).1
    set Ynext := (cycleListInsertCost b 1 Ycur).1
    have hBnext_sz : (toCycleSum Bnext).size ≤ Bsz := by
      dsimp only [Bnext]; rw [toCycleSum_cycleListSubCost hAb_can hBcur]
      exact (cycleSum_size_le_of_le (tsub_le_self_cycleSum _ _)).trans hBcur_sz
    have hYnext_len : Ynext.length + rem ≤ Bsz := by
      dsimp only [Ynext]; have := cycleListInsertCost_length_le b 1 Ycur; omega
    have hih := ih Bnext Ynext (isCanonCycleList_cycleListSubCost Ab hBcur) hBnext_sz hYnext_len
    dsimp only [Ab, Bnext, Ynext] at hc1 hc2 hc3 hc4 hih
    rw [extendLoopCost]; dsimp only; rw [Nat.add_one_mul]; split_ifs <;> dsimp only <;> omega
private lemma extend_snd_le_tight {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hBpos : 1 ≤ (toCycleSum B).size) (X : CycleList) :
    (extendFromPrincipalSupportCost A B X).2 ≤ 75 * (toCycleSum B).size ^ 3 := by
  have hcB := (cycleSizeCost_snd B).trans_le (Nat.add_le_add_right (length_le_size_of_isCanon hB) 1)
  have hB3 : (toCycleSum B).size ≤ (toCycleSum B).size ^ 3 := Nat.le_self_pow (by decide) _
  have h1_le : 1 ≤ (toCycleSum B).size ^ 3 := Nat.one_le_pow 3 _ hBpos
  rw [extendFromPrincipalSupportCost]
  by_cases hAe : A.isEmpty = true
  · rw [ite_eq_left hAe]; dsimp only; omega
  · rw [ite_eq_right hAe]; dsimp only
    rw [cycleSizeCost_fst, ite_eq_right (by omega : (toCycleSum B).size ≠ 0),
      ← Prod.mk.eta (p := cycleSizeBoundedCost A (toCycleSum B).size)]
    by_cases hlt : (toCycleSum B).size < (toCycleSum A).size
    · have hcA := cycleSizeBoundedCost_snd_le_add_two A (toCycleSum B).size
      rw [cycleSizeBoundedCost_fst_eq,
        ite_eq_right (fun h ↦ absurd h.2 (not_le_of_gt hlt))]; dsimp only; omega
    · have hAB : (toCycleSum A).size ≤ (toCycleSum B).size := not_lt.mp hlt
      have hcA : (cycleSizeBoundedCost A (toCycleSum B).size).2 ≤ (toCycleSum B).size + 1 := by
        have hlen := (length_le_size_of_isCanon hA).trans hAB
        exact (cycleSizeBoundedCost_snd_le A (toCycleSum B).size).trans (by omega)
      rw [cycleSizeBoundedCost_fst_eq, ite_eq_left ⟨hA, hAB⟩]; dsimp only
      have hcX : (cycleSizeBoundedCost X ((toCycleSum B).size / (toCycleSum A).size)).2 ≤
          (toCycleSum B).size + 2 :=
        (cycleSizeBoundedCost_snd_le_add_two X _).trans
          (Nat.add_le_add_right (Nat.div_le_self _ _) 2)
      rw [← Prod.mk.eta (p := cycleSizeBoundedCost X ((toCycleSum B).size / (toCycleSum A).size))]
      rcases hokX : (cycleSizeBoundedCost X ((toCycleSum B).size / (toCycleSum A).size)).1 with
        _ | s <;> dsimp only; · omega
      have hX_ok : IsCanonCycleList X ∧
          (toCycleSum X).size ≤ (toCycleSum B).size / (toCycleSum A).size := by
        rw [cycleSizeBoundedCost_fst_eq] at hokX; split_ifs at hokX with h; exact h
      have hmul_le := (Nat.mul_le_mul_left _ hX_ok.2).trans (Nat.mul_div_le _ _)
      have hAX_can := isCanonCycleList_cycleListMulCost A X
      have hAX_len : (cycleListMulCost A X).1.length ≤ (toCycleSum B).size := by
        have h := length_le_size_of_isCanon hAX_can
        rw [toCycleSum_cycleListMulCost, size.map_mul] at h; exact h.trans hmul_le
      have := length_le_size_of_isCanon hB
      have hc1 := cycleListMulCost_snd_le_of_mul_size_le hA hX_ok.1 hmul_le hBpos
      have hc2 := (cycleListLeCost_snd_le (cycleListMulCost A X).1 B).trans (by omega :
        (cycleListMulCost A X).1.length + B.length + 1 ≤ 2 * (toCycleSum B).size + 1)
      have hc3 := (cycleListSubCost_snd_le (cycleListMulCost A X).1 B).trans (by omega :
        (cycleListMulCost A X).1.length + B.length + 1 ≤ 2 * (toCycleSum B).size + 1)
      have hB₀_sz : (toCycleSum (cycleListSubCost (cycleListMulCost A X).1 B).1).size ≤
          (toCycleSum B).size := by rw [toCycleSum_cycleListSubCost hAX_can hB]
                                    exact cycleSum_size_le_of_le (tsub_le_self_cycleSum _ _)
      have hc4 : (extendLoopCost A (toCycleSum B).size
            (cycleListSubCost (cycleListMulCost A X).1 B).1 []).2 ≤
          42 * (toCycleSum B).size ^ 2 + 1 :=
        (extendLoopCost_snd_le hA hAB hBpos (toCycleSum B).size _ []
          (isCanonCycleList_cycleListSubCost _ hB) hB₀_sz (by simp)).trans_eq (by ring)
      have htot : (cycleSizeCost B).2 + (cycleSizeBoundedCost A (toCycleSum B).size).2 +
          (cycleSizeBoundedCost X ((toCycleSum B).size / (toCycleSum A).size)).2 +
          (cycleListMulCost A X).2 + (cycleListLeCost (cycleListMulCost A X).1 B).2 +
          (cycleListSubCost (cycleListMulCost A X).1 B).2 + (extendLoopCost A (toCycleSum B).size
            (cycleListSubCost (cycleListMulCost A X).1 B).1 []).2 + 1 ≤
          75 * (toCycleSum B).size ^ 3 :=
        (eq_or_lt_of_le hBpos).elim
          (fun h1 ↦ by
            have hXsz1 : (toCycleSum X).size ≤ 1 :=
              hX_ok.2.trans ((Nat.div_le_self _ _).trans (by omega))
            have hA1 : A.length ≤ 1 := by have := length_le_size_of_isCanon hA; omega
            have hX1 : X.length ≤ 1 := (length_le_size_of_isCanon hX_ok.1).trans hXsz1
            have hmul1 := cycleListMulCost_snd_le_of_key_le (A := A) (X := X) (mA := 1) (mX := 1)
              (fun _ hp ↦ (key_le_size_of_isCanon hA hp).trans (by omega))
              (fun _ hp ↦ (key_le_size_of_isCanon hX_ok.1 hp).trans hXsz1)
            rw [show Nat.log 2 (1 + 1 + 1) = 1 from by decide] at hmul1
            have hlen1 : A.length * X.length ≤ 1 := by simpa using Nat.mul_le_mul hA1 hX1
            have := Nat.mul_le_mul hlen1 (by omega : 4 * 1 + A.length * X.length + 10 ≤ 15)
            rw [← h1] at hcA hcB hcX hc2 hc3 hc4 ⊢; omega)
          fun hB2 ↦ by
            have : 80 * (toCycleSum B).size + 42 * (toCycleSum B).size ^ 2 + 8 ≤
                75 * (toCycleSum B).size ^ 3 := by nlinarith
            omega
      split_ifs <;> dsimp only <;> omega

/-- Cubic $O(|B|^3)$ step bound for `extendFromPrincipalSupportCost` on canonical lists with
`1 ≤ |B|`, independent of `|A|`. -/
theorem extendFromPrincipalSupportCost_snd_le_of_pos {A B : CycleList}
    (hA : IsCanonCycleList A) (hB : IsCanonCycleList B) (hBpos : 1 ≤ (toCycleSum B).size)
    (X : CycleList) : (extendFromPrincipalSupportCost A B X).2 ≤ 120 * (toCycleSum B).size ^ 3 :=
  (extend_snd_le_tight hA hB hBpos X).trans (by omega)

/-- Unconditional cubic $O((|B| + 1)^3)$ step bound for `extendFromPrincipalSupportCost` on
arbitrary canonical cycle lists, independent of `|A|`. -/
theorem extendFromPrincipalSupportCost_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (X : CycleList) : (extendFromPrincipalSupportCost A B X).2 ≤
      120 * ((toCycleSum B).size + 1) ^ 3 := by
  by_cases hBpos : 1 ≤ (toCycleSum B).size
  · exact (extendFromPrincipalSupportCost_snd_le_of_pos hA hB hBpos X).trans
      (Nat.mul_le_mul_left 120 (Nat.pow_le_pow_left (by omega) 3))
  · have hB0 : (toCycleSum B).size = 0 := by omega
    have hcB := (cycleSizeCost_snd B).trans_le
      (Nat.add_le_add_right (length_le_size_of_isCanon hB) 1)
    rw [hB0] at hcB ⊢
    rw [extendFromPrincipalSupportCost]
    by_cases hAe : A.isEmpty = true
    · rw [ite_eq_left hAe]; dsimp only; omega
    · rw [ite_eq_right hAe]; dsimp only
      rw [cycleSizeCost_fst, ite_eq_left hB0]; dsimp only; omega

/-- Map `extendFromPrincipalSupportCost A B` over candidate lists, summing valid `(X, Y)` pairs. -/
def extendMapCost (A B : CycleList) : List CycleList → List CycleList × ℕ
  | [] => ([], 1)
  | X :: rest =>
    let (optY, c₁) := extendFromPrincipalSupportCost A B X; let (tl, c₃) := extendMapCost A B rest
    match optY with
    | none => (tl, c₁ + c₃ + 1)
    | some Y => let (XY, c₂) := cycleListAddCost X Y; (XY :: tl, c₁ + c₂ + c₃ + 1)

private lemma extendMapCost_spec {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hA0 : toCycleSum A ≠ 0) : ∀ (cands : List CycleList),
      (∀ X ∈ cands, IsCanonCycleList X ∧
        (toCycleSum X).support ⊆ principalSupport (toCycleSum A) (toCycleSum B)) →
      (∀ Z ∈ (extendMapCost A B cands).1, ∃ X ∈ cands, ∃ Y : CycleList,
        (extendFromPrincipalSupportCost A B X).1 = some Y ∧ IsCanonCycleList Z ∧
        toCycleSum Z = toCycleSum X + toCycleSum Y ∧
        (toCycleSum Y).support ⊆ (toCycleSum B).support ∧
        toCycleSum A * toCycleSum Z = toCycleSum B) ∧
      (cands.Nodup → ((extendMapCost A B cands).1.map toCycleSum).Nodup) ∧
      (∀ X ∈ cands, ∀ Y₀ : CycleSum, Y₀.support ⊆ (toCycleSum B).support →
        toCycleSum A * (toCycleSum X + Y₀) = toCycleSum B →
        ∃ Z ∈ (extendMapCost A B cands).1, toCycleSum Z = toCycleSum X + Y₀) := by
  intro cands; induction cands with | nil => simp [extendMapCost] | cons X rest ih =>
    intro hcands; obtain ⟨hX_can, hX_supp⟩ := hcands X List.mem_cons_self
    obtain ⟨ih_mem, ih_nd, ih_cov⟩ := ih fun X' hX' ↦ hcands X' (List.mem_cons_of_mem _ hX')
    obtain ⟨hExt_sound, hExt_comp⟩ := extendFromPrincipalSupportCost_spec (X := X) hA hB hA0
    rw [extendMapCost]; dsimp only
    rcases hopt : (extendFromPrincipalSupportCost A B X).1 with _ | Y <;> dsimp only
    · refine ⟨fun Z hZ ↦ ?_, fun hnd ↦ ih_nd (List.nodup_cons.mp hnd).2, ?_⟩
      · obtain ⟨X', hX', Y', hY', hZc, hZe, hYs, hmul⟩ := ih_mem Z hZ
        exact ⟨X', List.mem_cons_of_mem _ hX', Y', hY', hZc, hZe, hYs, hmul⟩
      · rintro X' hX' Y₀ hY₀ hmul; rcases List.mem_cons.mp hX' with rfl | hX'r
        · obtain ⟨Y, hY, _⟩ := hExt_comp hX_can Y₀ hY₀ hmul; rw [hopt] at hY; simp at hY
        · exact ih_cov X' hX'r Y₀ hY₀ hmul
    · obtain ⟨hY_can, hY_supp, hmul⟩ := hExt_sound Y hopt; set XY := (cycleListAddCost X Y).1
      have hXY_can := isCanonCycleList_cycleListAddCost hX_can hY_can
      have hXY_eq := toCycleSum_cycleListAddCost X Y
      refine ⟨fun Z hZ ↦ ?_, fun hnd ↦ ?_, fun X' hX' Y₀ hY₀ hmul' ↦ ?_⟩
      · rcases List.mem_cons.mp hZ with rfl | hZr
        · exact ⟨X, List.mem_cons_self, Y, hopt, hXY_can, hXY_eq, hY_supp, hXY_eq ▸ hmul⟩
        · obtain ⟨X', hX', Y', hY', hZc, hZe, hYs, hmul'⟩ := ih_mem Z hZr
          exact ⟨X', List.mem_cons_of_mem _ hX', Y', hY', hZc, hZe, hYs, hmul'⟩
      · obtain ⟨hXnot, hrest_nd⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.nodup_cons]; refine ⟨fun hmem ↦ ?_, ih_nd hrest_nd⟩
        obtain ⟨Z, hZ, hZeq⟩ := List.mem_map.mp hmem
        obtain ⟨X', hX', Y', _, _, hZe, hY's, _⟩ := ih_mem Z hZ
        have hXX' : toCycleSum X' = toCycleSum X := ext_coeff_all fun l ↦ by
          have hc : (toCycleSum X').coeff l + (toCycleSum Y').coeff l =
              (toCycleSum X).coeff l + (toCycleSum Y).coeff l := by
            rw [← coeff_add, ← coeff_add, ← hZe, hZeq, hXY_eq]
          by_cases hl : l ∈ principalSupport (toCycleSum A) (toCycleSum B)
          · have hlB := (mem_principalSupport.mp hl).2
            have := coeff_eq_zero_of_notMem_support fun h ↦ hlB (hY's h)
            have := coeff_eq_zero_of_notMem_support fun h ↦ hlB (hY_supp h); omega
          · have := coeff_eq_zero_of_notMem_support
              fun h ↦ hl ((hcands X' (List.mem_cons_of_mem _ hX')).2 h)
            have := coeff_eq_zero_of_notMem_support fun h ↦ hl (hX_supp h); omega
        exact hXnot ((toCycleSum_injective_on_isCanonCycleList
          (hcands X' (List.mem_cons_of_mem _ hX')).1 hX_can hXX') ▸ hX')
      · rcases List.mem_cons.mp hX' with rfl | hX'r
        · obtain ⟨Y', hY', hY'eq⟩ := hExt_comp hX_can Y₀ hY₀ hmul'
          rw [hopt] at hY'; injection hY' with hYY'
          exact ⟨XY, List.mem_cons_self, by rw [hXY_eq, hYY', hY'eq]⟩
        · obtain ⟨Z, hZ, hZeq⟩ := ih_cov X' hX'r Y₀ hY₀ hmul'
          exact ⟨Z, List.mem_cons_of_mem _ hZ, hZeq⟩
private lemma extendMapCost_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hA0 : toCycleSum A ≠ 0) (hBpos : 1 ≤ (toCycleSum B).size) :
    ∀ cands : List CycleList,
      (∀ X ∈ cands, IsCanonCycleList X ∧ (toCycleSum X).size ≤ (toCycleSum B).size) →
      (extendMapCost A B cands).2 ≤ cands.length * (79 * (toCycleSum B).size ^ 3) + 1 := by
  have hB3 : (toCycleSum B).size ≤ (toCycleSum B).size ^ 3 := Nat.le_self_pow (by decide) _
  have h1_le : 1 ≤ (toCycleSum B).size ^ 3 := Nat.one_le_pow 3 _ hBpos
  intro cands; induction cands with | nil => simp [extendMapCost] | cons X rest ih =>
    intro hcands; obtain ⟨hX_can, hX_sz⟩ := hcands X List.mem_cons_self
    have hc_rest := ih fun X' hX' ↦ hcands X' (List.mem_cons_of_mem _ hX')
    have hc1 := extend_snd_le_tight hA hB hBpos X; rw [extendMapCost]; dsimp only
    rcases hopt : (extendFromPrincipalSupportCost A B X).1 with _ | Y <;>
      dsimp only <;> rw [List.length_cons, Nat.add_one_mul]; · omega
    obtain ⟨hY_can, _, hmul⟩ := (extendFromPrincipalSupportCost_spec hA hB hA0).1 Y hopt
    have hY_sz : (toCycleSum Y).size ≤ (toCycleSum B).size := by
      have := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp hA0)
      have hsz := congrArg size hmul; rw [size.map_mul, size.map_add] at hsz; nlinarith
    have := (length_le_size_of_isCanon hX_can).trans hX_sz
    have := (length_le_size_of_isCanon hY_can).trans hY_sz
    have := (cycleListAddCost_snd_le X Y).trans
      (by omega : X.length + Y.length + 1 ≤ 2 * (toCycleSum B).size + 1); omega

/-- Computable brute-force solver on the principal support $L'(A, B) = L(A, B) \setminus L(B)$. -/
def principalSupportSolveCost (A B : CycleList) : List CycleList × ℕ :=
  let (Bsz, cB) := cycleSizeCost B; match cycleSizeBoundedCost A Bsz with
  | (none, cA) => (if Bsz = 0 then [[]] else [], cB + cA + 1)
  | (some Asz, cA) =>
    if Asz = 0 then ([], cB + cA + 1) else if Bsz = 0 then ([[]], cB + cA + 1)
    else if Bsz < Asz ∨ Bsz % Asz ≠ 0 then ([], cB + cA + 1) else
      let (L', cL') := principalSupportListCost A B
      let (cands, cEnum) := enumRestrictedCyclesAuxCost false L' (Bsz / Asz)
      let (sols, cExt) := extendMapCost A B cands; (sols, cB + cA + cL' + cEnum + cExt + 1)
private lemma spec_early_exit {A B : CycleList} (hA0 : toCycleSum A ≠ 0) :
    (toCycleSum B = 0 → (∀ Z ∈ ([[]] : List CycleList), IsCanonCycleList Z) ∧
      (([[]] : List CycleList).map toCycleSum).Nodup ∧
      (([[]] : List CycleList).map toCycleSum).toFinset = solutions (toCycleSum A) (toCycleSum B)) ∧
    (0 < (toCycleSum B).size → ((toCycleSum B).size < (toCycleSum A).size ∨
      (toCycleSum B).size % (toCycleSum A).size ≠ 0) →
      (∀ Z ∈ ([] : List CycleList), IsCanonCycleList Z) ∧
      (([] : List CycleList).map toCycleSum).Nodup ∧
      (([] : List CycleList).map toCycleSum).toFinset = solutions (toCycleSum A) (toCycleSum B)) :=
  ⟨fun hB0 ↦ ⟨fun Z hZ ↦ (List.mem_singleton.mp hZ) ▸ isCanonCycleList_nil, by simp, by
      ext S; simp only [List.map_cons, List.map_nil, toCycleSum_nil, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.mem_singleton, mem_solutions_iff hA0, hB0]
      exact ⟨fun h ↦ by simp [h], fun h ↦ (eq_zero_or_eq_zero_of_mul_eq_zero h).resolve_left hA0⟩⟩,
    fun hBpos hbad ↦ ⟨fun _ h ↦ False.elim (List.not_mem_nil h), List.nodup_nil, by
      symm; rw [List.map_nil, List.toFinset_nil, Finset.eq_empty_iff_forall_notMem]
      intro X hX; have hdvd := (size_eq_div_of_mem_solutions hA0 hX).2
      exact hbad.elim (fun _ ↦ absurd (Nat.le_of_dvd hBpos hdvd) (by omega))
        fun hmod ↦ hmod (Nat.mod_eq_zero_of_dvd hdvd)⟩⟩

/-- Correctness specification for `principalSupportSolveCost`. -/
theorem principalSupportSolveCost_spec {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) : (∀ Z ∈ (principalSupportSolveCost A B).1, IsCanonCycleList Z) ∧
      ((principalSupportSolveCost A B).1.map toCycleSum).Nodup ∧
      ((principalSupportSolveCost A B).1.map toCycleSum).toFinset =
        solutions (toCycleSum A) (toCycleSum B) := by
  rw [principalSupportSolveCost]; dsimp only; rw [cycleSizeCost_fst,
    ← Prod.mk.eta (p := cycleSizeBoundedCost A (toCycleSum B).size)]
  by_cases hlt : (toCycleSum B).size < (toCycleSum A).size
  · rw [cycleSizeBoundedCost_fst_eq,
      ite_eq_right (fun h ↦ absurd h.2 (not_le_of_gt hlt))]; dsimp only
    have hA0 : toCycleSum A ≠ 0 := fun h ↦ by simp [h] at hlt
    by_cases hB0 : (toCycleSum B).size = 0
    · rw [ite_eq_left hB0]; exact (spec_early_exit hA0).1 (size_eq_zero_iff.mp hB0)
    · rw [ite_eq_right hB0]; exact (spec_early_exit hA0).2 (Nat.pos_of_ne_zero hB0) (Or.inl hlt)
  · rw [cycleSizeBoundedCost_fst_eq, ite_eq_left ⟨hA, not_lt.mp hlt⟩]; dsimp only
    by_cases hA0_sz : (toCycleSum A).size = 0
    · rw [ite_eq_left hA0_sz]
      refine ⟨fun _ h ↦ False.elim (List.not_mem_nil h), List.nodup_nil, ?_⟩
      rw [List.map_nil, List.toFinset_nil, size_eq_zero_iff.mp hA0_sz]
      exact (ite_eq_left (c := (0 : CycleSum) = 0) rfl).symm
    · have hA0 : toCycleSum A ≠ 0 := mt size_eq_zero_iff.mpr hA0_sz
      rw [ite_eq_right hA0_sz, ite_eq_right (by omega : (toCycleSum B).size ≠ 0)]
      by_cases hmod : (toCycleSum B).size % (toCycleSum A).size ≠ 0
      · rw [ite_eq_left (Or.inr hmod)]; exact (spec_early_exit hA0).2 (by omega) (Or.inr hmod)
      · rw [ite_eq_right (not_or.mpr ⟨hlt, hmod⟩)]; dsimp only
        set L' := (principalSupportListCost A B).1
        have hL'pos : ∀ y ∈ L', 0 < y := fun y hy ↦ pos_of_mem_instanceSupport
          (mem_principalSupport.mp ((mem_principalSupportListCost_iff hA hB y).mp hy)).1
        have hL'set := (toFinset_principalSupportListCost hA hB).1
        obtain ⟨hE_L, hE_nd, hE_cov⟩ := enumRestrictedCyclesAuxCost_spec false L'
          (isChain_lt_principalSupportListCost A B) hL'pos
          ((toCycleSum B).size / (toCycleSum A).size)
        have hcands_ok : ∀ X ∈
            (enumRestrictedCyclesAuxCost false L' ((toCycleSum B).size / (toCycleSum A).size)).1,
            IsCanonCycleList X ∧
              (toCycleSum X).support ⊆ principalSupport (toCycleSum A) (toCycleSum B) :=
          fun X hX ↦ ⟨(hE_L X hX).1, fun l hl ↦ by
            obtain ⟨c, hc⟩ := (hE_L X hX).1.mem_support_toCycleSum_iff.mp hl
            exact hL'set ▸ List.mem_toFinset.mpr ((hE_L X hX).2.1 (l, c) hc)⟩
        obtain ⟨hM_mem, hM_nd, hM_cov⟩ := extendMapCost_spec hA hB hA0 _ hcands_ok
        refine ⟨fun Z hZ ↦ ?_, hM_nd hE_nd, ?_⟩
        · obtain ⟨_, _, _, _, hZc, _, _, _⟩ := hM_mem Z hZ; exact hZc
        ext S; rw [List.mem_toFinset, List.mem_map, mem_solutions_iff hA0]; constructor
        · rintro ⟨Z, hZ, rfl⟩; obtain ⟨_, _, _, _, _, _, _, hmul⟩ := hM_mem Z hZ; exact hmul
        · intro hmul; have hSmem := (mem_solutions_iff hA0).mpr hmul
          let X₀ := filterSupport S (principalSupport (toCycleSum A) (toCycleSum B))
          let Y₀ := filterSupport S (toCycleSum B).support; have hX₀Y₀ : X₀ + Y₀ = S :=
            ext_coeff_all fun l ↦ by
              rw [coeff_add, coeff_filterSupport, coeff_filterSupport, principalSupport_def]
              by_cases hlJ : l ∈ (toCycleSum B).support; · simp [Finset.mem_sdiff, hlJ]
              by_cases hlI : l ∈ instanceSupport (toCycleSum A) (toCycleSum B)
              · simp [Finset.mem_sdiff, hlI, hlJ]
              · simp [Finset.mem_sdiff, hlI, hlJ, coeff_eq_zero_of_notMem_support fun h ↦
                  hlI (support_subset_instanceSupport_of_mem_solutions hA0 hSmem h)]
          have hsupp : ∀ (T : Finset ℕ), (filterSupport S T).support ⊆ T := fun T l hl ↦ by
            rw [mem_support_iff, coeff_filterSupport] at hl; by_contra hn; simp [hn] at hl
          have hX₀sz : X₀.size ≤ (toCycleSum B).size / (toCycleSum A).size := by
            have := congrArg size hX₀Y₀; rw [size.map_add] at this
            have := (size_eq_div_of_mem_solutions hA0 hSmem).1; omega
          obtain ⟨X, hX, hXeq⟩ := hE_cov X₀ (hL'set ▸ hsupp _) hX₀sz
          obtain ⟨Z, hZ, hZeq⟩ := hM_cov X hX Y₀ (hsupp _) (by rw [hXeq, hX₀Y₀, hmul])
          exact ⟨Z, hZ, by rw [hZeq, hXeq, hX₀Y₀]⟩

/-- Exact solution-count equality for `principalSupportSolveCost`. -/
theorem principalSupportSolveCost_length {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) :
    (principalSupportSolveCost A B).1.length = solCount (toCycleSum A) (toCycleSum B) := by
  obtain ⟨_, hnd, hset⟩ := principalSupportSolveCost_spec hA hB
  rw [solCount_def, ← hset, List.toFinset_card_of_nodup hnd, List.length_map]
private lemma principalSupportSolveCost_early_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B)
    (he : (toCycleSum B).size < (toCycleSum A).size ∨ (toCycleSum A).size = 0) :
    (principalSupportSolveCost A B).2 ≤ 2 * (toCycleSum B).size + 4 := by
  have hcB := (cycleSizeCost_snd B).trans_le (Nat.add_le_add_right (length_le_size_of_isCanon hB) 1)
  have hcA := cycleSizeBoundedCost_snd_le_add_two A (toCycleSum B).size
  rw [principalSupportSolveCost]; dsimp only; rw [cycleSizeCost_fst,
    ← Prod.mk.eta (p := cycleSizeBoundedCost A (toCycleSum B).size)]; rcases he with hlt | hA0
  · rw [cycleSizeBoundedCost_fst_eq,
      ite_eq_right (fun h ↦ absurd h.2 (not_le_of_gt hlt))]; dsimp only; omega
  · rw [cycleSizeBoundedCost_fst_eq, ite_eq_left ⟨hA, by omega⟩]; dsimp only
    rw [ite_eq_left hA0]; dsimp only; omega

/-- Direct running-time bound $O(|B|^3 (|B| / |A|)^{|L'(A, B)|})$ for `principalSupportSolveCost`
when `1 ≤ |A| ≤ |B|`. -/
theorem principalSupportSolveCost_snd_le_of_size_le {A B : CycleList}
    (hA : IsCanonCycleList A) (hB : IsCanonCycleList B) (hApos : 1 ≤ (toCycleSum A).size)
    (hAB : (toCycleSum A).size ≤ (toCycleSum B).size) : (principalSupportSolveCost A B).2 ≤
      300 * (toCycleSum B).size ^ 3 * ((toCycleSum B).size / (toCycleSum A).size) ^
        (principalSupport (toCycleSum A) (toCycleSum B)).card := by
  have hA0 : toCycleSum A ≠ 0 := mt size_eq_zero_iff.mpr (by omega)
  have hBpos : 1 ≤ (toCycleSum B).size := hApos.trans hAB
  have hdiv_pos : 1 ≤ (toCycleSum B).size / (toCycleSum A).size :=
    (Nat.le_div_iff_mul_le hApos).mpr (by simpa using hAB)
  have hpow_pos := Nat.one_le_pow (principalSupport (toCycleSum A) (toCycleSum B)).card _ hdiv_pos
  have hcB := (cycleSizeCost_snd B).trans_le (Nat.add_le_add_right (length_le_size_of_isCanon hB) 1)
  have hcA := cycleSizeBoundedCost_snd_le_add_two A (toCycleSum B).size
  have hB3 := Nat.le_self_pow (by decide : 3 ≠ 0) (toCycleSum B).size
  rw [principalSupportSolveCost]; dsimp only; rw [cycleSizeCost_fst,
    ← Prod.mk.eta (p := cycleSizeBoundedCost A (toCycleSum B).size), cycleSizeBoundedCost_fst_eq,
    ite_eq_left ⟨hA, hAB⟩]; dsimp only
  rw [ite_eq_right (by omega : (toCycleSum A).size ≠ 0),
    ite_eq_right (by omega : (toCycleSum B).size ≠ 0)]
  by_cases hmod : (toCycleSum B).size % (toCycleSum A).size ≠ 0
  · rw [ite_eq_left (Or.inr hmod)]; dsimp only
    exact (by omega : _ ≤ 300 * (toCycleSum B).size ^ 3).trans (Nat.le_mul_of_pos_right _ hpow_pos)
  · rw [ite_eq_right (not_or.mpr ⟨not_lt.mpr hAB, hmod⟩)]; dsimp only
    set L' := (principalSupportListCost A B).1
    have hL'chain := isChain_lt_principalSupportListCost A B
    have hL'pos : ∀ y ∈ L', 0 < y := fun y hy ↦ pos_of_mem_instanceSupport
      (mem_principalSupport.mp ((mem_principalSupportListCost_iff hA hB y).mp hy)).1
    have hL'len_eq := (toFinset_principalSupportListCost hA hB).2.2
    have hL'len_le : L'.length ≤ (toCycleSum B).size := hL'len_eq ▸ (Finset.card_le_card
      (Finset.sdiff_subset.trans (Finset.filter_subset _ _))).trans
      (by simpa [Nat.card_Icc] using Nat.div_le_self (toCycleSum B).size (toCycleSum A).size)
    have hcL' := principalSupportListCost_snd_le_of_pos hA hB hBpos
    have hcEnum := enumRestrictedCyclesAuxCost_snd_le false L' hL'chain hL'pos le_rfl hdiv_pos
    have hclen := enumRestrictedCyclesAuxCost_length_le false L' hL'chain hL'pos le_rfl hdiv_pos
    have hE_L := (enumRestrictedCyclesAuxCost_spec false L' hL'chain hL'pos
      ((toCycleSum B).size / (toCycleSum A).size)).1
    have hcExt := extendMapCost_snd_le hA hB hA0 hBpos _ fun X hX ↦ by
      obtain ⟨hXc, _, hXsz⟩ := hE_L X hX; simp only [Bool.false_eq_true, ↓reduceIte] at hXsz
      exact ⟨hXc, hXsz.trans (Nat.div_le_self _ _)⟩
    set P := ((toCycleSum B).size / (toCycleSum A).size) ^
      (principalSupport (toCycleSum A) (toCycleSum B)).card
    have hcEnum' : (enumRestrictedCyclesAuxCost false L'
        ((toCycleSum B).size / (toCycleSum A).size)).2 ≤ 20 * (toCycleSum B).size * P :=
      hcEnum.trans (by dsimp only [P]; rw [← hL'len_eq]; exact Nat.mul_le_mul_right _ (by omega))
    have hclen' : (enumRestrictedCyclesAuxCost false L'
        ((toCycleSum B).size / (toCycleSum A).size)).1.length ≤ 2 * P := by
      dsimp only [P]; rw [← hL'len_eq]; exact hclen
    have hB2_le : (toCycleSum B).size ^ 2 ≤ (toCycleSum B).size ^ 3 := by nlinarith
    have hcExt' := hcExt.trans ((Nat.add_le_add_right (Nat.mul_le_mul_right _ hclen') 1).trans_eq
      (by ring : 2 * P * (79 * (toCycleSum B).size ^ 3) + 1 = 158 * ((toCycleSum B).size ^ 3 * P) +
        1))
    have hL'' := hcL'.trans ((Nat.mul_le_mul_left 30 hB2_le).trans
      ((Nat.le_mul_of_pos_right _ hpow_pos).trans_eq (by ring :
        30 * (toCycleSum B).size ^ 3 * P = 30 * ((toCycleSum B).size ^ 3 * P))))
    have hEnum'' := hcEnum'.trans ((Nat.mul_le_mul_right P (Nat.mul_le_mul_left 20 hB3)).trans_eq
      (by ring : 20 * (toCycleSum B).size ^ 3 * P = 20 * ((toCycleSum B).size ^ 3 * P)))
    have hP_le := Nat.mul_pos (pow_pos hBpos 3) hpow_pos
    have hB_le_BP := hB3.trans (Nat.le_mul_of_pos_right _ hpow_pos)
    change (cycleSizeCost B).2 + (cycleSizeBoundedCost A (toCycleSum B).size).2 +
        (principalSupportListCost A B).2 + (enumRestrictedCyclesAuxCost false L' _).2 +
        (extendMapCost A B (enumRestrictedCyclesAuxCost false L' _).1).2 + 1 ≤
      300 * (toCycleSum B).size ^ 3 * P; rw [mul_assoc]; omega

/-- Step bound $O(|B|^3 \max(1, |B| / |A|)^{|L'(A, B)|})$ for `principalSupportSolveCost` on all
non-empty canonical cycle lists `A, B` (`1 ≤ |A|`, `1 ≤ |B|`). -/
theorem principalSupportSolveCost_snd_le_of_pos {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) (hApos : 1 ≤ (toCycleSum A).size)
    (hBpos : 1 ≤ (toCycleSum B).size) : (principalSupportSolveCost A B).2 ≤
      300 * (toCycleSum B).size ^ 3 * (max 1 ((toCycleSum B).size / (toCycleSum A).size)) ^
        (principalSupport (toCycleSum A) (toCycleSum B)).card := by
  have hpow := Nat.one_le_pow (principalSupport (toCycleSum A) (toCycleSum B)).card _
    (le_max_left 1 ((toCycleSum B).size / (toCycleSum A).size))
  by_cases hAB : (toCycleSum A).size ≤ (toCycleSum B).size
  · rw [max_eq_right ((Nat.le_div_iff_mul_le hApos).mpr (by simpa using hAB))]
    exact principalSupportSolveCost_snd_le_of_size_le hA hB hApos hAB
  · have he := principalSupportSolveCost_early_snd_le hA hB (Or.inl (not_le.mp hAB))
    have := Nat.le_self_pow (by decide : 3 ≠ 0) (toCycleSum B).size
    have := Nat.one_le_pow 3 _ hBpos
    exact (he.trans (by omega : _ ≤ 300 * (toCycleSum B).size ^ 3)).trans
      (Nat.le_mul_of_pos_right _ hpow)

/-- Unconditional $O((|B| + 1)^3 \cdot \max(1, |B| / |A|)^{|L'(A, B)|})$ step bound. -/
theorem principalSupportSolveCost_snd_le {A B : CycleList} (hA : IsCanonCycleList A)
    (hB : IsCanonCycleList B) : (principalSupportSolveCost A B).2 ≤
      300 * ((toCycleSum B).size + 1) ^ 3 * (max 1 ((toCycleSum B).size / (toCycleSum A).size)) ^
        (principalSupport (toCycleSum A) (toCycleSum B)).card := by
  have hpow := Nat.one_le_pow (principalSupport (toCycleSum A) (toCycleSum B)).card _
    (le_max_left 1 ((toCycleSum B).size / (toCycleSum A).size))
  by_cases hOK : 1 ≤ (toCycleSum A).size ∧ (toCycleSum A).size ≤ (toCycleSum B).size
  · rw [max_eq_right ((Nat.le_div_iff_mul_le hOK.1).mpr (by simpa using hOK.2))]
    exact (principalSupportSolveCost_snd_le_of_size_le hA hB hOK.1 hOK.2).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 300 (Nat.pow_le_pow_left (by omega) 3)))
  · have he := principalSupportSolveCost_early_snd_le hA hB (by omega)
    have := Nat.le_self_pow (by decide : 3 ≠ 0) ((toCycleSum B).size + 1)
    exact (he.trans (by omega : _ ≤ 300 * ((toCycleSum B).size + 1) ^ 3)).trans
      (Nat.le_mul_of_pos_right _ hpow)

/-- Quartic $O(|B|^4)$ step bound for `principalSupportSolveCost` on basic instances whose
non-trivial cycle lengths in `A` are all prime. -/
theorem principalSupportSolveCost_snd_le_of_isBasic_prime_support {A B : CycleList}
    (hA : IsCanonCycleList A) (hB : IsCanonCycleList B) (hb : IsBasic (toCycleSum A) (toCycleSum B))
    (hp : ∀ a ∈ (toCycleSum A).support, a = 1 ∨ a.Prime) :
    (principalSupportSolveCost A B).2 ≤ 300 * (toCycleSum B).size ^ 4 := by
  obtain ⟨hinst, _⟩ := isBasic_iff.mp hb
  have hApos := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp (isInstance_iff.mp hinst).1)
  have hBpos := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp (isInstance_iff.mp hinst).2)
  by_cases hAB : (toCycleSum A).size ≤ (toCycleSum B).size
  · have hcard := (Finset.card_le_card
      (principalSupport_subset_one_of_isBasic_prime_support hb hp).1).trans_eq
        (Finset.card_singleton 1)
    have hpow := (Nat.pow_le_pow_right ((Nat.le_div_iff_mul_le hApos).mpr (by simpa using hAB))
      hcard).trans (by simp [Nat.div_le_self] : (_ / _) ^ 1 ≤ (toCycleSum B).size)
    exact ((principalSupportSolveCost_snd_le_of_size_le hA hB hApos hAB).trans
      (Nat.mul_le_mul_left _ hpow)).trans_eq (by ring)
  · have := principalSupportSolveCost_early_snd_le hA hB (Or.inl (not_le.mp hAB))
    have := Nat.le_self_pow (by decide : 4 ≠ 0) (toCycleSum B).size; omega

/-- Cubic $O(|B|^3)$ step bound for `principalSupportSolveCost` on consistent instances satisfying
`1 ∈ L(B)`. -/
theorem principalSupportSolveCost_snd_le_of_isConsistent_of_one_mem {A B : CycleList}
    (hA : IsCanonCycleList A) (hB : IsCanonCycleList B)
    (hc : IsConsistent (toCycleSum A) (toCycleSum B)) (h1 : 1 ∈ (toCycleSum B).support) :
    (principalSupportSolveCost A B).2 ≤ 300 * (toCycleSum B).size ^ 3 := by
  have hApos := Nat.pos_of_ne_zero (mt size_eq_zero_iff.mp (isInstance_iff.mp hc.1).1)
  simpa [principalSupport_eq_empty_of_isConsistent_of_one_mem hc h1] using
    principalSupportSolveCost_snd_le_of_size_le hA hB hApos (size_le_size_of_isConsistent hc)
end CycleSum
end Papers.arxiv_2504_11943
