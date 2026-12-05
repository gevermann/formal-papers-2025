module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Keppeler, Malin Sjodahl, Bernanda
   Telalovic, "An $N$-independent tensor decomposition for SU($N$)", arXiv:2507.22981 (v1),
   https://arxiv.org/abs/2507.22981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22981.FixedPair
public import Papers.arxiv_2507_22981.ColStepChain
public import Papers.arxiv_2507_22981.AppendixC
public import Papers.arxiv_2507_22981.LinkingSequence
public import Papers.arxiv_2507_22981.PairOrdMultiplication
public import Papers.arxiv_2507_22981.BarredMultiplication

/-!
# Appendix D Fixed-$N$ Word Bridges and Transition Linking Equivalence

This module proves the fixed-$N$ column-reading-word bridges linking general two-step transitions
`(P_prev, P_mid, P_after1)` to `linkingSeq`, width-shift
invariance for ordinary steps, and step-by-step barred-to-fixed-$N$ filtering equivalences used in
Section 6 of *An $N$-independent tensor decomposition for
$\mathrm{SU}(N)$* (`arXiv:2507.22981v1`) by Stefan Keppeler, Malin Sjodahl, and Bernanda Telalovic
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_22981.isAdmissibleSeq_iff_succ_dominates`,
  `isAdmissibleSeq_rev_iff_dominates`: reduction of lattice-word admissibility to adjacent-label
  dominance.
* `Papers.arxiv_2507_22981.colStepWord_filter_two`, `mem_colStepWord_of_card_lt`:
  two-letter filtering and alphabet-presence lemmas for `colStepWord`.
* `Papers.arxiv_2507_22981.colStepWord_fixedPairDiagram_of_le_eq_pairOrdColWord`:
  width-shift invariance for ordinary column steps inside a fixed-$N$ left block.
* `Papers.arxiv_2507_22981.twoStepReducedColWord_fixed_eq_linkingSeq`,
  `dominates_twoStepColWord_fixed_iff_linkingSeq`: exact Appendix D identification of the
  fixed-$N$ two-step reduced column word across the barred-to-ordinary boundary with `linkingSeq`.
* `Papers.arxiv_2507_22981.isVerticalStrip_fixedPairDiagram_barSteps`,
  `dominates_twoStepColWord_fixedPair_iff_pairBarColWord`: barred-prefix step strip and
  row-complementation equivalence.

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`):
  - Appendix D, Figure 1: general linking-sequence
    admissibility equivalence.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22981

open Finset TauCeti

/-! ### Auxiliary order-word, filtering, and width-shift lemmas -/

private theorem dominates_of_not_mem {L : Type*} [DecidableEq L] {x y : L} {w : List L}
    (hy : y ∉ w) : Dominates x y w := dominates_iff.mpr fun p hp ↦ by
  rw [List.count_eq_zero_of_not_mem (fun h ↦ hy (hp.subset h))]; exact Nat.zero_le _

/-- On any list whose entries lie in `1..K` and satisfy downward presence (`m + 1 ∈ w → m ∈ w`),
admissibility is equivalent to adjacent-pair dominance `Dominates (m + 1) (m + 2) w`. -/
theorem isAdmissibleSeq_iff_succ_dominates {w : List ℕ} {K : ℕ}
    (hbounds : ∀ a ∈ w, 1 ≤ a ∧ a ≤ K)
    (hdown : ∀ m : ℕ, 1 ≤ m → m + 1 ∈ w → m ∈ w) :
    IsAdmissibleSeq w ↔ ∀ m : ℕ, m + 1 < K → Dominates (m + 1) (m + 2) w := by
  rw [isAdmissibleSeq_iff]
  constructor
  · intro hw m hm
    by_cases hm2 : m + 2 ∈ w
    · have hm1 : m + 1 ∈ w := hdown (m + 1) (Nat.le_add_left 1 m) hm2
      exact dominates_iff.mpr fun p hp ↦ hw (m + 1) (m + 2) (by omega) hm1 hm2 p hp
    · exact dominates_of_not_mem hm2
  · intro h j k hjk hj hk p hp
    have hj1 : 1 ≤ j := (hbounds j hj).1
    have hkK : k ≤ K := (hbounds k hk).2
    have hdom : ∀ d : ℕ, j + d ≤ K → Dominates j (j + d) w := by
      intro d hd
      induction d with
      | zero => simp [dominates_iff]
      | succ d ih =>
        have hstep := h (j + d - 1) (by omega)
        rw [show j + d - 1 + 1 = j + d by omega, show j + d - 1 + 2 = j + (d + 1) by omega]
          at hstep
        exact dominates_trans (ih (by omega)) hstep
    simpa [Nat.add_sub_of_le hjk.le] using dominates_iff.mp (hdom (k - j) (by omega)) p hp

/-- Reversed-index variant of `isAdmissibleSeq_iff_succ_dominates`. -/
theorem isAdmissibleSeq_rev_iff_dominates {w : List ℕ} {K : ℕ}
    (hbounds : ∀ a ∈ w, 1 ≤ a ∧ a ≤ K)
    (hdown : ∀ m : ℕ, 1 ≤ m → m + 1 ∈ w → m ∈ w) :
    IsAdmissibleSeq w ↔ ∀ m : ℕ, m + 1 < K → Dominates (K - (m + 1)) (K - m) w := by
  rw [isAdmissibleSeq_iff_succ_dominates hbounds hdown]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · have hlt : K - (m + 2) + 1 < K := by omega
    simpa [show K - (m + 2) + 1 = K - (m + 1) by omega,
      show K - (m + 2) + 2 = K - m by omega] using h (K - (m + 2)) hlt
  · have hlt : K - (m + 2) + 1 < K := by omega
    simpa [show K - (K - (m + 2) + 1) = m + 1 by omega,
      show K - (K - (m + 2)) = m + 2 by omega] using h (K - (m + 2)) hlt

private theorem inc_twoStep_finRange {K : ℕ} {L : Type*} (lbl : Fin K → L)
    (d : Fin (K + 1) → YoungDiagram) (_hmono : Monotone d) {m : ℕ} (hm : m + 1 < K)
    (i c : ℕ) :
    let j0 : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩
    let j1 : Fin K := ⟨m + 1, hm⟩
    ((List.finRange K).flatMap fun n ↦
      if (d n.castSucc).rowLen i ≤ c ∧ c < (d n.succ).rowLen i then
        if n = j0 ∨ n = j1 then [lbl n] else []
      else []) =
    if (d j0.castSucc).rowLen i ≤ c ∧ c < (d j0.succ).rowLen i then [lbl j0]
    else if (d j1.castSucc).rowLen i ≤ c ∧ c < (d j1.succ).rowLen i then [lbl j1]
    else [] := by
  intro j0 j1
  have hj01 : j0 < j1 := Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)
  have hmid : (d j1.castSucc).rowLen i = (d j0.succ).rowLen i := rfl
  have haux : ∀ l : List (Fin K), l.Nodup →
      (l.flatMap fun n ↦
        if (d n.castSucc).rowLen i ≤ c ∧ c < (d n.succ).rowLen i then
          if n = j0 ∨ n = j1 then [lbl n] else []
        else []) =
      if j0 ∈ l ∧ (d j0.castSucc).rowLen i ≤ c ∧ c < (d j0.succ).rowLen i then [lbl j0]
      else if j1 ∈ l ∧ (d j1.castSucc).rowLen i ≤ c ∧ c < (d j1.succ).rowLen i then [lbl j1]
      else [] := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a as ih =>
      obtain ⟨hna, hlas⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons, ih hlas]
      by_cases ha0 : a = j0
      · subst ha0
        by_cases hc0 : (d j0.castSucc).rowLen i ≤ c ∧ c < (d j0.succ).rowLen i
        · have hc1 : ¬ ((d j1.castSucc).rowLen i ≤ c ∧ c < (d j1.succ).rowLen i) := by omega
          simp [hc0, hc1, hna]
        · simp [hc0, hna, hj01.ne']
      · by_cases ha1 : a = j1
        · subst ha1
          by_cases hc1 : (d j1.castSucc).rowLen i ≤ c ∧ c < (d j1.succ).rowLen i
          · have hc0 : ¬ ((d j0.castSucc).rowLen i ≤ c ∧ c < (d j0.succ).rowLen i) := by omega
            simp [hc1, hc0, hna]
          · simp [hc1, hna, hj01.ne]
        · simp [ha0, ha1, Ne.symm ha0, Ne.symm ha1]
  simpa [List.mem_finRange] using haux (List.finRange K) (List.nodup_finRange K)

/-- Filtering `colStepWord (fun n ↦ base + n + 1) d` to `{base + m + 1, base + m + 2}` recovers
`twoStepColWord (base + m + 1) (base + m + 2)` at steps `m`, `m + 1`. -/
theorem colStepWord_filter_two {K : ℕ} (d : Fin (K + 1) → YoungDiagram)
    (hmono : Monotone d) {H W : ℕ} (hH : ∀ s, (d s).colLen 0 ≤ H) (hW : ∀ s, (d s).rowLen 0 ≤ W)
    {base m : ℕ} (hm : m + 1 < K) :
    let j0 : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩
    let j1 : Fin K := ⟨m + 1, hm⟩
    ((colStepWord (fun n : Fin K ↦ base + (n : ℕ) + 1) d).filter fun z ↦
      decide (z = base + m + 1 ∨ z = base + m + 2)) =
    twoStepColWord (base + m + 1) (base + m + 2)
      (d j0.castSucc) (d j0.succ) (d j1.succ) := by
  intro j0 j1
  have hmid : j1.castSucc = j0.succ := Fin.ext rfl
  rw [colStepWord_eq_pad _ d hmono (hW _) (hH _), List.filter_flatMap,
    twoStepColWord_eq_pad (base + m + 1) (base + m + 2) _ _ _ (hW _) (hH _)
      (hmono j0.castSucc_le_succ) (hmid ▸ hmono j1.castSucc_le_succ)]
  refine List.flatMap_congr fun c _ ↦ ?_
  rw [List.filter_flatMap]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [List.filter_flatMap]
  have hflt : ((List.finRange K).flatMap fun n : Fin K ↦
      (if (d n.castSucc).rowLen i ≤ c ∧ c < (d n.succ).rowLen i
        then [base + (n : ℕ) + 1] else []).filter fun z ↦
          decide (z = base + m + 1 ∨ z = base + m + 2)) =
      (List.finRange K).flatMap fun n : Fin K ↦
        if (d n.castSucc).rowLen i ≤ c ∧ c < (d n.succ).rowLen i then
          if n = j0 ∨ n = j1 then [base + (n : ℕ) + 1] else []
        else [] := by
    refine List.flatMap_congr fun n _ ↦ ?_
    by_cases hc : (d n.castSucc).rowLen i ≤ c ∧ c < (d n.succ).rowLen i
    · by_cases hn : n = j0 ∨ n = j1
      · simp only [hc, hn, ↓reduceIte]
        rcases hn with rfl | rfl <;> simp [j0, j1, add_assoc]
      · have hne1 : (n : ℕ) ≠ m := fun h ↦ hn (Or.inl (Fin.ext (by simp [j0, h])))
        have hne2 : base + (n : ℕ) ≠ base + m + 1 :=
          fun h ↦ hn (Or.inr (Fin.ext (by simp [j1]; omega)))
        simp [hc, hn, hne1, hne2]
    · simp [hc]
  rw [hflt, inc_twoStep_finRange (fun n : Fin K ↦ base + (n : ℕ) + 1) d hmono hm i c]
  simp [j0, j1, hmid, add_assoc]

/-- Relabeling `twoStepColWord` along any map `f : L₁ → L₂` commutes with `List.map f`. -/
theorem twoStepColWord_map_of_le {L₁ L₂ : Type*} (f : L₁ → L₂) (x y : L₁)
    {α β γ : YoungDiagram} (hαβ : α ≤ β) (hβγ : β ≤ γ) :
    twoStepColWord (f x) (f y) α β γ = (twoStepColWord x y α β γ).map f := by
  rw [twoStepColWord_eq_pad (f x) (f y) α β γ le_rfl le_rfl hαβ hβγ,
    twoStepColWord_eq_pad x y α β γ le_rfl le_rfl hαβ hβγ, List.map_flatMap]
  refine List.flatMap_congr fun c _ ↦ ?_
  rw [List.map_flatMap]
  refine List.flatMap_congr fun i _ ↦ ?_
  split_ifs <;> simp

/-- Dominance of a two-letter word is invariant under mapping `{x, y}` injectively. -/
theorem dominates_map_pair_iff {L₁ L₂ : Type*} [DecidableEq L₁] [DecidableEq L₂]
    {f : L₁ → L₂} {x y : L₁} (hx : f x ≠ f y)
    {w : List L₁} (hmem : ∀ z ∈ w, z = x ∨ z = y) :
    Dominates (f x) (f y) (w.map f) ↔ Dominates x y w := by
  have hne : x ≠ y := fun h ↦ hx (congrArg f h)
  have hcount : ∀ p : List L₁, (∀ z ∈ p, z = x ∨ z = y) →
      (p.map f).count (f x) = p.count x ∧ (p.map f).count (f y) = p.count y := fun p hp ↦ by
    induction p with
    | nil => simp
    | cons a as ih =>
      obtain ⟨ihx, ihy⟩ := ih (fun z hz ↦ hp z (List.mem_cons_of_mem a hz))
      rcases hp a List.mem_cons_self with rfl | rfl
      · simp [hne, hx, ihx, ihy]
      · simp [hne.symm, hx.symm, ihx, ihy]
  rw [dominates_iff, dominates_iff]
  constructor
  · intro h p hp
    have hpm : ∀ z ∈ p, z = x ∨ z = y := by
      obtain ⟨s, hs⟩ := hp; exact fun z hz ↦ hmem z (hs ▸ List.mem_append_left s hz)
    have hc := h (p.map f) (hp.map f)
    obtain ⟨hcx, hcy⟩ := hcount p hpm
    rwa [hcx, hcy] at hc
  · intro h p' hp'
    have hpre : p' = (w.take p'.length).map f :=
      (List.prefix_iff_eq_take.mp hp').trans List.map_take.symm
    set q := w.take p'.length
    have hq : q <+: w := List.take_prefix _ _
    have hqm : ∀ z ∈ q, z = x ∨ z = y := by
      obtain ⟨s, hs⟩ := hq; exact fun z hz ↦ hmem z (hs ▸ List.mem_append_left s hz)
    obtain ⟨hcx, hcy⟩ := hcount q hqm
    rw [hpre, hcx, hcy]
    exact h q hq

/-- Every element of `twoStepColWord x y α β γ` is `x` or `y`. -/
theorem mem_twoStepColWord_iff {L : Type*} {x y : L} {α β γ : YoungDiagram}
    (hαβ : α ≤ β) (hβγ : β ≤ γ) {z : L} (hz : z ∈ twoStepColWord x y α β γ) :
    z = x ∨ z = y := by
  rw [twoStepColWord_eq_pad x y α β γ le_rfl le_rfl hαβ hβγ] at hz
  simp only [List.mem_flatMap] at hz
  obtain ⟨c, _, i, _, hci⟩ := hz
  split_ifs at hci <;> simp at hci <;> simp [hci]

/-- If `(d n.castSucc).card < (d n.succ).card` along a monotone chain `d`, then `lbl n` appears
in `colStepWord lbl d`. -/
theorem mem_colStepWord_of_card_lt {K : ℕ} {L : Type*} (lbl : Fin K → L)
    (d : Fin (K + 1) → YoungDiagram) (hmono : Monotone d) (n : Fin K)
    (hlt : (d n.castSucc).card < (d n.succ).card) :
    lbl n ∈ colStepWord lbl d := by
  have hne : ∃ i, (d n.castSucc).rowLen i < (d n.succ).rowLen i := by
    by_contra hall
    push Not at hall
    exact (not_le_of_gt hlt) (Finset.card_le_card (YoungDiagram.le_of_forall_rowLen_le hall))
  obtain ⟨i, hi⟩ := hne
  have hi_col : i < (d (Fin.last K)).colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr
      (lt_of_lt_of_le (Nat.zero_le _ |>.trans_lt hi)
        (YoungDiagram.rowLen_le_of_le (hmono (Fin.le_last n.succ)) i)))
  have hc_row : (d n.castSucc).rowLen i < (d (Fin.last K)).rowLen 0 :=
    lt_of_lt_of_le hi ((YoungDiagram.rowLen_le_of_le (hmono (Fin.le_last n.succ)) i).trans
      ((d (Fin.last K)).rowLen_anti 0 i (Nat.zero_le i)))
  rw [colStepWord_eq_pad lbl d hmono le_rfl le_rfl]
  simp only [List.mem_flatMap, List.mem_range, List.mem_reverse, List.mem_finRange]
  refine ⟨(d n.castSucc).rowLen i, hc_row, i, hi_col, n, ?_⟩
  simp [hi]

/-- Width-shift invariance for `colStepWord` on `PairOrdTableau` steps: any left-block width
`W ≥ (steps 0).barred.rowLen 0` yields the same reading word `pairOrdColWord lbl steps`. -/
theorem colStepWord_fixedPairDiagram_of_le_eq_pairOrdColWord {K : ℕ} {L : Type*}
    (lbl : Fin K → L) (steps : Fin (K + 1) → YoungDiagramPair) {N W : ℕ}
    (hbar : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₂).barred ≤ (steps s₁).barred)
    (hord : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₁).ordinary ≤ (steps s₂).ordinary)
    (h0 : (steps 0).minRank ≤ N)
    (hN : ∀ m : Fin K,
      (steps m.castSucc).barred.colLen 0 + (steps m.succ).ordinary.colLen 0 ≤ N)
    (hW : (steps 0).barred.rowLen 0 ≤ W) :
    colStepWord lbl (fun s ↦ fixedPairDiagram N W (steps s)) = pairOrdColWord lbl steps := by
  set W₀ := (steps 0).barred.rowLen 0
  set Δ := W - W₀
  rw [← colStepWord_fixedPairDiagram_eq_pairOrdColWord lbl steps hbar hord h0 hN]
  set dW : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N W (steps s)
  set d0 : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N W₀ (steps s)
  have hmonoW : Monotone dW := fun s₁ s₂ hs ↦ YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
    by_cases hi : i < N
    · simp only [dW, rowLen_fixedPairDiagram_of_lt _ hi]
      have := YoungDiagram.rowLen_le_of_le (hbar hs) (N - 1 - i)
      have := YoungDiagram.rowLen_le_of_le (hord hs) i; omega
    · simp [dW, not_lt.mp hi]
  have hmono0 : Monotone d0 := fun s₁ s₂ hs ↦ YoungDiagram.le_of_forall_rowLen_le fun i ↦ by
    by_cases hi : i < N
    · simp only [d0, rowLen_fixedPairDiagram_of_lt _ hi]
      have := YoungDiagram.rowLen_le_of_le (hbar hs) (N - 1 - i)
      have := YoungDiagram.rowLen_le_of_le (hord hs) i; omega
    · simp [d0, not_lt.mp hi]
  have hrow_eq : ∀ (s : Fin (K + 1)) (i : ℕ), i < N →
      (dW s).rowLen i = Δ + (d0 s).rowLen i := fun s i hi ↦ by
    simp only [dW, d0, rowLen_fixedPairDiagram_of_lt _ hi]
    have hb := (steps s).barred.rowLen_anti 0 (N - 1 - i) (Nat.zero_le _)
    have hble := YoungDiagram.rowLen_le_of_le (hbar (Fin.zero_le s)) 0
    have : (steps s).barred.rowLen (N - 1 - i) ≤ W₀ := hb.trans hble
    omega
  set M := (d0 (Fin.last K)).rowLen 0
  have hWM : (dW (Fin.last K)).rowLen 0 ≤ Δ + M := by
    by_cases hN0 : 0 < N
    · rw [hrow_eq (Fin.last K) 0 hN0]
    · simp [dW, Nat.le_zero.mp (not_lt.mp hN0)]
  rw [colStepWord_eq_pad lbl dW hmonoW hWM (colLen_zero_fixedPairDiagram_le N W _),
    colStepWord_eq_pad lbl d0 hmono0 le_rfl (colLen_zero_fixedPairDiagram_le N W₀ _),
    List.range_add, List.flatMap_append]
  have hprefix : ((List.range Δ).flatMap fun c ↦
      (List.range N).reverse.flatMap fun i ↦
        (List.finRange K).flatMap fun m ↦
          if (dW m.castSucc).rowLen i ≤ c ∧ c < (dW m.succ).rowLen i then [lbl m] else []) =
      [] := by
    rw [List.flatMap_eq_nil_iff]; intro c hc
    have hcΔ : c < Δ := List.mem_range.mp hc
    rw [List.flatMap_eq_nil_iff]; intro i hi
    have hiN : i < N := List.mem_range.mp (List.mem_reverse.mp hi)
    rw [List.flatMap_eq_nil_iff]; intro m _
    rw [hrow_eq m.castSucc i hiN]
    exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hprefix, List.nil_append, List.flatMap_map]
  refine List.flatMap_congr fun c _ ↦ List.flatMap_congr fun i hi ↦
    List.flatMap_congr fun m _ ↦ ?_
  have hiN : i < N := List.mem_range.mp (List.mem_reverse.mp hi)
  rw [hrow_eq m.castSucc i hiN, hrow_eq m.succ i hiN]
  exact if_congr (by omega) rfl rfl

/-! ### General Appendix D linking-sequence theorem -/

private theorem range_reverse_split_three (a b c : ℕ) :
    (List.range (a + b + c)).reverse =
      ((List.range c).map (fun r ↦ a + b + c - 1 - r)) ++
      ((List.range b).map (fun j ↦ a + (b - 1 - j))) ++
      (List.range a).reverse := by
  have hc : (List.range c).map (fun r ↦ a + b + c - 1 - r) =
      ((List.range c).map (fun k ↦ a + b + k)).reverse := by
    rw [← List.map_reverse]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
    omega
  have hb : (List.range b).map (fun j ↦ a + (b - 1 - j)) =
      ((List.range b).map (fun k ↦ a + k)).reverse := by
    rw [← List.map_reverse]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
  rw [List.range_add, List.reverse_append, List.range_add, List.reverse_append, List.append_assoc,
    hc, hb]

/-- **General Appendix D Linking-Sequence Identity**: for any transition `(P_prev, P_mid, P_after1)`
with `transMinRank P_prev P_mid P_after1 ≤ N` and `P_prev.barred.rowLen 0 ≤ W_prev`, the fixed-`N`
two-step reduced column word across `(P_prev, P_mid, P_after1)` equals
`linkingSeq P_prev P_mid P_after1 N` identically as lists. -/
theorem twoStepReducedColWord_fixed_eq_linkingSeq
    {P_prev P_mid P_after1 : YoungDiagramPair} {N W_prev : ℕ}
    (hb1 : P_mid.barred.IsVerticalStrip P_prev.barred)
    (ho1 : P_prev.ordinary.IsVerticalStrip P_mid.ordinary)
    (hb2 : P_mid.barred.IsVerticalStrip P_after1.barred)
    (ho2 : P_after1.ordinary.IsVerticalStrip P_mid.ordinary)
    (hN : transMinRank P_prev P_mid P_after1 ≤ N)
    (hWp : P_prev.barred.rowLen 0 ≤ W_prev) :
    twoStepReducedColWord (0 : ℕ) 1
      (fixedPairDiagram N W_prev P_prev)
      (fixedPairDiagram N (W_prev + 1) P_mid)
      (fixedPairDiagram N (W_prev + 1) P_after1) =
      linkingSeq P_prev P_mid P_after1 N := by
  set α := fixedPairDiagram N W_prev P_prev
  set β := fixedPairDiagram N (W_prev + 1) P_mid
  set γ := fixedPairDiagram N (W_prev + 1) P_after1
  have hαβ := isVerticalStrip_fixedPairDiagram_left hb1 ho1 hN hWp
  have hβγ := isVerticalStrip_fixedPairDiagram_right hb1 hb2 ho2 hN hWp
  let emit : ℕ → List ℕ := fun i ↦
    if α.rowLen i < β.rowLen i ∧ β.rowLen i < γ.rowLen i then []
    else if α.rowLen i < β.rowLen i then [0]
    else if β.rowLen i < γ.rowLen i then [1]
    else []
  rw [twoStepReducedColWord_eq_pad (0 : ℕ) 1 α β γ le_rfl
    (colLen_zero_fixedPairDiagram_le _ _ _) hαβ.le hβγ.le]
  have hcell : ∀ c i : ℕ,
      (if α.rowLen i < β.rowLen i ∧ β.rowLen i < γ.rowLen i then []
       else if α.rowLen i ≤ c ∧ c < β.rowLen i then [0]
       else if β.rowLen i ≤ c ∧ c < γ.rowLen i then [1] else []) =
      (if c = α.rowLen i then emit i else []) := fun c i ↦ by
    have h1 : α.rowLen i ≤ β.rowLen i := hαβ.rowLen_le i
    have h1s : β.rowLen i ≤ α.rowLen i + 1 := hαβ.rowLen_le_succ i
    have h2 : β.rowLen i ≤ γ.rowLen i := hβγ.rowLen_le i
    have h2s : γ.rowLen i ≤ β.rowLen i + 1 := hβγ.rowLen_le_succ i
    dsimp only [emit]
    by_cases htwo : α.rowLen i < β.rowLen i ∧ β.rowLen i < γ.rowLen i
    · simp [htwo]
    · by_cases h0 : α.rowLen i < β.rowLen i
      · have hβ : β.rowLen i = α.rowLen i + 1 := by omega
        have hγ : γ.rowLen i = α.rowLen i + 1 := by omega
        by_cases hc : c = α.rowLen i
        · subst hc; simp [hβ, hγ]
        · rw [hβ, hγ]; split_ifs <;> first | rfl | (exfalso; omega)
      · have hβ : β.rowLen i = α.rowLen i := by omega
        by_cases h1lt : β.rowLen i < γ.rowLen i
        · have hγ : γ.rowLen i = α.rowLen i + 1 := by omega
          by_cases hc : c = α.rowLen i
          · subst hc; simp [hβ, hγ]
          · rw [hβ, hγ]; split_ifs <;> first | rfl | (exfalso; omega)
        · have hγ : γ.rowLen i = α.rowLen i := by omega
          rw [hβ, hγ]; split_ifs <;> first | rfl | (exfalso; omega)
  have hpad_eq : ((List.range (γ.rowLen 0)).flatMap fun c ↦
      (List.range N).reverse.flatMap fun i ↦
        if α.rowLen i < β.rowLen i ∧ β.rowLen i < γ.rowLen i then []
        else if α.rowLen i ≤ c ∧ c < β.rowLen i then [0]
        else if β.rowLen i ≤ c ∧ c < γ.rowLen i then [1] else []) =
      (List.range N).reverse.flatMap emit := by
    calc ((List.range (γ.rowLen 0)).flatMap fun c ↦
          (List.range N).reverse.flatMap fun i ↦
            if α.rowLen i < β.rowLen i ∧ β.rowLen i < γ.rowLen i then []
            else if α.rowLen i ≤ c ∧ c < β.rowLen i then [0]
            else if β.rowLen i ≤ c ∧ c < γ.rowLen i then [1] else [])
        = (List.range (γ.rowLen 0)).flatMap fun c ↦
            (List.range N).reverse.flatMap fun i ↦
              if c = α.rowLen i then emit i else [] :=
          List.flatMap_congr fun c _ ↦ List.flatMap_congr fun i _ ↦ hcell c i
      _ = (List.range N).reverse.flatMap emit :=
          flatMap_col_reverse_row_eq_of_antitone N (γ.rowLen 0) (fun i ↦ α.rowLen i) emit
            (fun i j hij _ ↦ α.rowLen_anti i j hij)
            (fun i _ hne ↦ by
              have h1 : α.rowLen i ≤ β.rowLen i := hαβ.rowLen_le i
              have h2 : β.rowLen i ≤ γ.rowLen i := hβγ.rowLen_le i
              have hlt : α.rowLen i < γ.rowLen i := by
                dsimp only [emit] at hne
                split_ifs at hne with htwo h0 h1lt
                · exact absurd rfl hne
                · omega
                · omega
                · exact absurd rfl hne
              exact hlt.trans_le (γ.rowLen_anti 0 i (Nat.zero_le i)))
  rw [hpad_eq]
  set Hb := transBarHeight P_mid
  set Ho := transOrdHeight P_prev P_after1
  have hN_eq : N = Ho + (N - (Hb + Ho)) + Hb := by
    rw [transMinRank_def] at hN; change Hb + Ho ≤ N at hN; omega
  have hbar_split : ((List.range Hb).map (fun r ↦ Ho + (N - (Hb + Ho)) + Hb - 1 - r)).flatMap
      emit = linkingLeft P_prev P_mid P_after1 := by
    rw [linkingLeft_def, List.flatMap_map]
    refine List.flatMap_congr fun r hr ↦ ?_
    have hrHb : r < Hb := List.mem_range.mp hr
    set i := Ho + (N - (Hb + Ho)) + Hb - 1 - r
    have hi_eq : i = N - 1 - r := by dsimp [i]; omega
    have hiN : i < N := by rw [hi_eq]; rw [transMinRank_def] at hN; change Hb + Ho ≤ N at hN; omega
    have hNr : N - 1 - i = r := by rw [hi_eq]; omega
    have hord_i : Ho ≤ i := by
      rw [hi_eq]; rw [transMinRank_def] at hN; change Hb + Ho ≤ N at hN; omega
    change transOrdHeight P_prev P_after1 ≤ i at hord_i
    rw [transOrdHeight_def] at hord_i
    have ho_p0 : P_prev.ordinary.rowLen i = 0 :=
      P_prev.ordinary.rowLen_eq_zero_of_colLen_le ((le_max_left _ _).trans hord_i)
    have ho_a0 : P_after1.ordinary.rowLen i = 0 :=
      P_after1.ordinary.rowLen_eq_zero_of_colLen_le ((le_max_right _ _).trans hord_i)
    have ho_m0 : P_mid.ordinary.rowLen i = 0 := by have := ho1.rowLen_le i; omega
    have hb1r := hb1.rowLen_le r; have hb1rs := hb1.rowLen_le_succ r
    have hb2r := hb2.rowLen_le r; have hb2rs := hb2.rowLen_le_succ r
    have hbp : P_prev.barred.rowLen r ≤ W_prev :=
      (P_prev.barred.rowLen_anti 0 r (Nat.zero_le r)).trans hWp
    have hbm : P_mid.barred.rowLen r ≤ W_prev + 1 :=
      (P_mid.barred.rowLen_anti 0 r (Nat.zero_le r)).trans
        ((hb1.rowLen_le_succ 0).trans (by omega))
    have hba : P_after1.barred.rowLen r ≤ W_prev + 1 := hb2r.trans hbm
    have hαi : α.rowLen i = W_prev - P_prev.barred.rowLen r := by simp [α, hiN, hNr, ho_p0]
    have hβi : β.rowLen i = W_prev + 1 - P_mid.barred.rowLen r := by simp [β, hiN, hNr, ho_m0]
    have hγi : γ.rowLen i = W_prev + 1 - P_after1.barred.rowLen r := by simp [γ, hiN, hNr, ho_a0]
    dsimp only [emit]; rw [linkBarRow_def, hαi, hβi, hγi]
    dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
  have hmid_split : ((List.range (N - (Hb + Ho))).map
      (fun j ↦ Ho + (N - (Hb + Ho) - 1 - j))).flatMap
      emit = List.replicate (N - transMinRank P_prev P_mid P_after1) 0 := by
    rw [transMinRank_def]; change _ = List.replicate (N - (Hb + Ho)) 0
    have hconst : ∀ j ∈ List.range (N - (Hb + Ho)),
        emit (Ho + (N - (Hb + Ho) - 1 - j)) = [0] := fun j hj ↦ by
      have hjlt := List.mem_range.mp hj
      set i := Ho + (N - (Hb + Ho) - 1 - j)
      have hiN : i < N := by omega
      have ho_lt : transOrdHeight P_prev P_after1 ≤ i := by change Ho ≤ i; omega
      rw [transOrdHeight_def] at ho_lt
      have ho_p0 : P_prev.ordinary.rowLen i = 0 :=
        P_prev.ordinary.rowLen_eq_zero_of_colLen_le ((le_max_left _ _).trans ho_lt)
      have ho_a0 : P_after1.ordinary.rowLen i = 0 :=
        P_after1.ordinary.rowLen_eq_zero_of_colLen_le ((le_max_right _ _).trans ho_lt)
      have ho_m0 : P_mid.ordinary.rowLen i = 0 := by have := ho1.rowLen_le i; omega
      have hb_lt : transBarHeight P_mid ≤ N - 1 - i := by change Hb ≤ N - 1 - i; omega
      rw [transBarHeight_def] at hb_lt
      have hb_m0 : P_mid.barred.rowLen (N - 1 - i) = 0 :=
        P_mid.barred.rowLen_eq_zero_of_colLen_le hb_lt
      have hb_p0 : P_prev.barred.rowLen (N - 1 - i) = 0 := by
        have := hb1.rowLen_le (N - 1 - i); omega
      have hb_a0 : P_after1.barred.rowLen (N - 1 - i) = 0 := by
        have := hb2.rowLen_le (N - 1 - i); omega
      have hαi : α.rowLen i = W_prev := by simp [α, hiN, hb_p0, ho_p0]
      have hβi : β.rowLen i = W_prev + 1 := by simp [β, hiN, hb_m0, ho_m0]
      have hγi : γ.rowLen i = W_prev + 1 := by simp [γ, hiN, hb_a0, ho_a0]
      dsimp only [emit]; simp [hαi, hβi, hγi]
    have hflat_const : ∀ (l : List ℕ) (f : ℕ → List ℕ),
        (∀ j ∈ l, f j = [0]) → l.flatMap f = List.replicate l.length 0 := fun l f hf ↦ by
      induction l with
      | nil => simp
      | cons j js ih =>
        rw [List.flatMap_cons, hf j List.mem_cons_self,
          ih (fun k hk ↦ hf k (List.mem_cons_of_mem j hk))]
        rfl
    rw [List.flatMap_map, hflat_const _ _ fun j hj ↦ hconst j hj, List.length_range]
  have hord_split : (List.range Ho).reverse.flatMap emit =
      linkingRight P_prev P_mid P_after1 := by
    rw [linkingRight_def]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hiHo : i < Ho := List.mem_range.mp (List.mem_reverse.mp hi)
    have hiN : i < N := by rw [transMinRank_def] at hN; change Hb + Ho ≤ N at hN; omega
    have hb_lt : transBarHeight P_mid ≤ N - 1 - i := by
      rw [transMinRank_def] at hN; change Hb ≤ N - 1 - i; change Hb + Ho ≤ N at hN; omega
    rw [transBarHeight_def] at hb_lt
    have hb_m0 : P_mid.barred.rowLen (N - 1 - i) = 0 :=
      P_mid.barred.rowLen_eq_zero_of_colLen_le hb_lt
    have hb_p0 : P_prev.barred.rowLen (N - 1 - i) = 0 := by
      have := hb1.rowLen_le (N - 1 - i); omega
    have hb_a0 : P_after1.barred.rowLen (N - 1 - i) = 0 := by
      have := hb2.rowLen_le (N - 1 - i); omega
    have ho1i := ho1.rowLen_le i; have ho1is := ho1.rowLen_le_succ i
    have ho2i := ho2.rowLen_le i; have ho2is := ho2.rowLen_le_succ i
    have hαi : α.rowLen i = W_prev + P_prev.ordinary.rowLen i := by simp [α, hiN, hb_p0]
    have hβi : β.rowLen i = W_prev + 1 + P_mid.ordinary.rowLen i := by simp [β, hiN, hb_m0]
    have hγi : γ.rowLen i = W_prev + 1 + P_after1.ordinary.rowLen i := by simp [γ, hiN, hb_a0]
    dsimp only [emit]; rw [linkOrdRow_def, hαi, hβi, hγi]
    dsimp only; split_ifs <;> first | rfl | (exfalso; omega)
  conv_lhs => rw [hN_eq, range_reverse_split_three Ho (N - (Hb + Ho)) Hb,
    List.flatMap_append, List.flatMap_append, hbar_split, hmid_split, hord_split]
  rw [linkingSeq_def]

/-- Exact Appendix D equivalence between dominance in the fixed-`N` two-step column reading word
and dominance in the linking sequence `(L | R)` at rank `N`. -/
theorem dominates_twoStepColWord_fixed_iff_linkingSeq
    {P_prev P_mid P_after1 : YoungDiagramPair} {N W_prev : ℕ}
    (hb1 : P_mid.barred.IsVerticalStrip P_prev.barred)
    (ho1 : P_prev.ordinary.IsVerticalStrip P_mid.ordinary)
    (hb2 : P_mid.barred.IsVerticalStrip P_after1.barred)
    (ho2 : P_after1.ordinary.IsVerticalStrip P_mid.ordinary)
    (hN : transMinRank P_prev P_mid P_after1 ≤ N)
    (hWp : P_prev.barred.rowLen 0 ≤ W_prev) :
    Dominates (0 : ℕ) 1 (twoStepColWord (0 : ℕ) 1
      (fixedPairDiagram N W_prev P_prev)
      (fixedPairDiagram N (W_prev + 1) P_mid)
      (fixedPairDiagram N (W_prev + 1) P_after1)) ↔
      Dominates (0 : ℕ) 1 (linkingSeq P_prev P_mid P_after1 N) := by
  have hαβ := isVerticalStrip_fixedPairDiagram_left hb1 ho1 hN hWp
  have hβγ := isVerticalStrip_fixedPairDiagram_right hb1 hb2 ho2 hN hWp
  rw [dominates_twoStepColWord_iff_reduced (by omega) hαβ hβγ,
    twoStepReducedColWord_fixed_eq_linkingSeq hb1 ho1 hb2 ho2 hN hWp]

/-! ### Barred-step vertical strips and row-complementation word equivalence -/

private theorem step_u_and_d_properties {K N W₀ : ℕ} (steps : Fin (K + 1) → YoungDiagramPair)
    (hbar_strip : ∀ m : Fin K, (steps m.succ).barred.IsVerticalStrip (steps m.castSucc).barred)
    (hord_strip : ∀ m : Fin K, (steps m.castSucc).ordinary.IsVerticalStrip (steps m.succ).ordinary)
    (hN : ∀ m : Fin K,
      (steps m.succ).barred.colLen 0 + (steps m.castSucc).ordinary.colLen 0 ≤ N)
    (hW : ∀ s : Fin (K + 1), (steps s).barred.rowLen 0 ≤ W₀ + (s : ℕ)) :
    let M := W₀ + K
    let u : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N M (steps s)
    let d : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N (W₀ + (s : ℕ)) (steps s)
    (∀ m : Fin K, (u m.castSucc).IsVerticalStrip (u m.succ)) ∧
    (∀ m : Fin K, (d m.succ).IsVerticalStrip (d m.castSucc)) := by
  intro M u d
  constructor <;> intro m <;> refine YoungDiagram.isVerticalStrip_iff.mpr fun i ↦ ?_ <;>
  by_cases hi : i < N
  · simp only [u, rowLen_fixedPairDiagram_of_lt _ hi]
    have hb0 := (hbar_strip m).rowLen_le (N - 1 - i)
    have hb1 := (hbar_strip m).rowLen_le_succ (N - 1 - i)
    have ho0 := (hord_strip m).rowLen_le i
    have ho1 := (hord_strip m).rowLen_le_succ i
    have hm1 : (steps m.succ).barred.rowLen (N - 1 - i) ≤ M :=
      ((steps m.succ).barred.rowLen_anti 0 _ (Nat.zero_le _)).trans
        ((hW m.succ).trans (by dsimp [M]; omega))
    have hm0 : (steps m.castSucc).barred.rowLen (N - 1 - i) ≤ M := hb0.trans hm1
    by_cases hbi : (steps m.succ).barred.rowLen (N - 1 - i) = 0; · omega
    · have hr_lt := YoungDiagram.lt_colLen_zero_of_mem
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hbi))
      have ho_le : (steps m.castSucc).ordinary.colLen 0 ≤ i := by have := hN m; omega
      have hoz := (steps m.castSucc).ordinary.rowLen_eq_zero_of_colLen_le ho_le
      omega
  · simp [u, not_lt.mp hi]
  · simp only [d, rowLen_fixedPairDiagram_of_lt _ hi]
    have hb0 := (hbar_strip m).rowLen_le (N - 1 - i)
    have hb1 := (hbar_strip m).rowLen_le_succ (N - 1 - i)
    have ho0 := (hord_strip m).rowLen_le i
    have ho1 := (hord_strip m).rowLen_le_succ i
    have hm1 : (steps m.succ).barred.rowLen (N - 1 - i) ≤ W₀ + (m.succ : ℕ) :=
      ((steps m.succ).barred.rowLen_anti 0 _ (Nat.zero_le _)).trans (hW m.succ)
    have hm0 : (steps m.castSucc).barred.rowLen (N - 1 - i) ≤ W₀ + (m.castSucc : ℕ) :=
      ((steps m.castSucc).barred.rowLen_anti 0 _ (Nat.zero_le _)).trans (hW m.castSucc)
    simp only [Fin.val_castSucc, Fin.val_succ] at hm0 hm1 ⊢
    by_cases hbi : (steps m.succ).barred.rowLen (N - 1 - i) = 0; · omega
    · have hr_lt := YoungDiagram.lt_colLen_zero_of_mem
        (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hbi))
      have ho_le : (steps m.castSucc).ordinary.colLen 0 ≤ i := by have := hN m; omega
      have hoz := (steps m.castSucc).ordinary.rowLen_eq_zero_of_colLen_le ho_le
      omega
  · simp [d, not_lt.mp hi]

/-- Each step in a barred chain produces a fixed-`N` vertical strip under width growth `W₀ + s`. -/
theorem isVerticalStrip_fixedPairDiagram_barSteps
    {K N W₀ : ℕ} (steps : Fin (K + 1) → YoungDiagramPair)
    (hbar_strip : ∀ m : Fin K, (steps m.succ).barred.IsVerticalStrip (steps m.castSucc).barred)
    (hord_strip : ∀ m : Fin K, (steps m.castSucc).ordinary.IsVerticalStrip (steps m.succ).ordinary)
    (hN : ∀ m : Fin K,
      (steps m.succ).barred.colLen 0 + (steps m.castSucc).ordinary.colLen 0 ≤ N)
    (hW : ∀ s : Fin (K + 1), (steps s).barred.rowLen 0 ≤ W₀ + (s : ℕ)) :
    ∀ m : Fin K,
      (fixedPairDiagram N (W₀ + (m.succ : ℕ)) (steps m.succ)).IsVerticalStrip
        (fixedPairDiagram N (W₀ + (m.castSucc : ℕ)) (steps m.castSucc)) :=
  (step_u_and_d_properties steps hbar_strip hord_strip hN hW).2

private theorem dec_twoStep_finRange {K : ℕ} {L : Type*} (lbl : Fin K → L)
    (u : Fin (K + 1) → YoungDiagram) (_hanti : Antitone u) {m : ℕ} (hm : m + 1 < K)
    (i c : ℕ) :
    let j0 : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩
    let j1 : Fin K := ⟨m + 1, hm⟩
    ((List.finRange K).flatMap fun n ↦
      if (u n.succ).rowLen i ≤ c ∧ c < (u n.castSucc).rowLen i then
        if n = j1 ∨ n = j0 then [lbl n] else []
      else []) =
    if (u j1.succ).rowLen i ≤ c ∧ c < (u j1.castSucc).rowLen i then [lbl j1]
    else if (u j0.succ).rowLen i ≤ c ∧ c < (u j0.castSucc).rowLen i then [lbl j0]
    else [] := by
  intro j0 j1
  have hj01 : j0 < j1 := Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)
  have hmid : (u j1.castSucc).rowLen i = (u j0.succ).rowLen i := rfl
  have haux : ∀ l : List (Fin K), l.Nodup →
      (l.flatMap fun n ↦
        if (u n.succ).rowLen i ≤ c ∧ c < (u n.castSucc).rowLen i then
          if n = j1 ∨ n = j0 then [lbl n] else []
        else []) =
      if j1 ∈ l ∧ (u j1.succ).rowLen i ≤ c ∧ c < (u j1.castSucc).rowLen i then [lbl j1]
      else if j0 ∈ l ∧ (u j0.succ).rowLen i ≤ c ∧ c < (u j0.castSucc).rowLen i then [lbl j0]
      else [] := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons a as ih =>
      obtain ⟨hna, hlas⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons, ih hlas]
      by_cases ha1 : a = j1
      · subst ha1
        by_cases hc1 : (u j1.succ).rowLen i ≤ c ∧ c < (u j1.castSucc).rowLen i
        · have hc0 : ¬ ((u j0.succ).rowLen i ≤ c ∧ c < (u j0.castSucc).rowLen i) := by omega
          simp [hc1, hc0, hna]
        · simp [hc1, hna, hj01.ne]
      · by_cases ha0 : a = j0
        · subst ha0
          by_cases hc0 : (u j0.succ).rowLen i ≤ c ∧ c < (u j0.castSucc).rowLen i
          · have hc1 : ¬ ((u j1.succ).rowLen i ≤ c ∧ c < (u j1.castSucc).rowLen i) := by omega
            simp [hc0, hc1, hna]
          · simp [hc0, hna, hj01.ne']
        · simp [ha1, ha0, Ne.symm ha1, Ne.symm ha0]
  simpa [List.mem_finRange] using haux (List.finRange K) (List.nodup_finRange K)

private theorem pairBarColWord_eq_decColWord {K : ℕ} {L : Type*} (lbl : Fin K → L)
    (steps : Fin (K + 1) → YoungDiagramPair) {N M : ℕ}
    (hbar : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₁).barred ≤ (steps s₂).barred)
    (hord : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₂).ordinary ≤ (steps s₁).ordinary)
    (h0 : (steps 0).minRank ≤ N)
    (hN : ∀ m : Fin K,
      (steps m.succ).barred.colLen 0 + (steps m.castSucc).ordinary.colLen 0 ≤ N)
    (hM : (steps (Fin.last K)).barred.rowLen 0 ≤ M) :
    let u : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N M (steps s)
    pairBarColWord lbl steps =
      (List.range (M + (steps 0).ordinary.rowLen 0)).flatMap fun c' ↦
        (List.range N).reverse.flatMap fun i ↦
          (List.finRange K).flatMap fun m ↦
            if (u m.succ).rowLen i ≤ c' ∧ c' < (u m.castSucc).rowLen i then [lbl m] else [] := by
  intro u
  set Wb := (steps (Fin.last K)).barred.rowLen 0
  set Hb := (steps (Fin.last K)).barred.colLen 0
  set Wo := (steps 0).ordinary.rowLen 0
  set Ho := (steps 0).ordinary.colLen 0
  have hHb_le : Hb ≤ N := by
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · have : (Fin.last 0 : Fin 1) = 0 := rfl
      dsimp only [Hb]; rw [this]; rw [YoungDiagramPair.minRank_def] at h0; omega
    · have := hN ⟨K - 1, Nat.sub_lt hKpos Nat.one_pos⟩
      have hs : (⟨K - 1, Nat.sub_lt hKpos Nat.one_pos⟩ : Fin K).succ = Fin.last K := by
        ext; simp; omega
      dsimp only [Hb]; rw [hs] at this; omega
  have hHo_le : Ho ≤ N := by rw [YoungDiagramPair.minRank_def] at h0; dsimp only [Ho]; omega
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hHb0 : (steps (Fin.last K)).barred.colLen 0 = 0 := Nat.eq_zero_of_le_zero hHb_le
    have hHo0 : (steps 0).ordinary.colLen 0 = 0 := Nat.eq_zero_of_le_zero hHo_le
    have hflat : ∀ l : List ℕ, (l.flatMap fun _ ↦ ([] : List L)) = [] :=
      fun l ↦ List.flatMap_eq_nil_iff.mpr fun _ _ ↦ rfl
    simp [pairBarColWord_def, hHb0, hHo0, hflat]
  rw [pairBarColWord_def, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  · have hbar_pad : (List.range Wb).reverse.flatMap (fun c ↦
        (List.range Hb).flatMap fun r ↦ (List.finRange K).flatMap fun m ↦
          if (steps m.castSucc).barred.rowLen r ≤ c ∧
              c < (steps m.succ).barred.rowLen r then [lbl m] else []) =
        (List.range M).reverse.flatMap fun c ↦
          (List.range N).flatMap fun r ↦ (List.finRange K).flatMap fun m ↦
            if (steps m.castSucc).barred.rowLen r ≤ c ∧
                c < (steps m.succ).barred.rowLen r then [lbl m] else [] := by
      rw [← flatMap_reverse_range_eq_of_le _ hM fun c hc _ ↦
        List.flatMap_eq_nil_iff.mpr fun r _ ↦ List.flatMap_eq_nil_iff.mpr fun m _ ↦
          ite_eq_right_iff.mpr fun ⟨_, hlt⟩ ↦ by
            have := YoungDiagram.rowLen_le_of_le (hbar (Fin.le_last m.succ)) r
            have := (steps (Fin.last K)).barred.rowLen_anti 0 r (Nat.zero_le r); omega]
      refine List.flatMap_congr fun c _ ↦
        (flatMap_range_eq_of_le _ hHb_le fun r hr _ ↦
          List.flatMap_eq_nil_iff.mpr fun m _ ↦ ite_eq_right_iff.mpr fun ⟨_, hlt⟩ ↦ by
            have := (steps (Fin.last K)).barred.rowLen_eq_zero_of_colLen_le hr
            have := YoungDiagram.rowLen_le_of_le (hbar (Fin.le_last m.succ)) r; omega).symm
    dsimp only [Wb, Hb] at hbar_pad; rw [hbar_pad]
    rcases Nat.eq_zero_or_pos M with rfl | _
    · simp
    · have hrevM : (List.range M).reverse = (List.range M).map fun c' ↦ M - 1 - c' :=
        List.ext_getElem (by simp) fun j _ _ ↦ by simp
      have hrevN : (List.range N).reverse = (List.range N).map fun r ↦ N - 1 - r :=
        List.ext_getElem (by simp) fun j _ _ ↦ by simp
      rw [hrevM, List.flatMap_map]
      refine List.flatMap_congr fun c' hc' ↦ ?_
      have hc'M : c' < M := List.mem_range.mp hc'
      rw [hrevN, List.flatMap_map]
      refine List.flatMap_congr fun r hr ↦ List.flatMap_congr fun m _ ↦ ?_
      have hrN : r < N := List.mem_range.mp hr
      have hiN : N - 1 - r < N := by omega
      have hsub_r : N - 1 - (N - 1 - r) = r := by omega
      have hm_le : (steps m.succ).barred.rowLen r ≤ M :=
        ((steps m.succ).barred.rowLen_anti 0 r (Nat.zero_le _)).trans
          ((YoungDiagram.rowLen_le_of_le (hbar (Fin.le_last m.succ)) 0).trans hM)
      have hm_cast : (steps m.castSucc).barred.rowLen r ≤ M :=
        (YoungDiagram.rowLen_le_of_le (hbar m.castSucc_le_succ) r).trans hm_le
      refine if_congr ?_ rfl rfl
      rw [rowLen_fixedPairDiagram_of_lt _ hiN, rowLen_fixedPairDiagram_of_lt _ hiN, hsub_r]
      constructor
      · intro ⟨h1, h2⟩
        have hr_lt := YoungDiagram.lt_colLen_zero_of_mem
          (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 0 < (steps m.succ).barred.rowLen r))
        have ho_le : (steps m.castSucc).ordinary.colLen 0 ≤ N - 1 - r := by have := hN m; omega
        have ho0 := (steps m.castSucc).ordinary.rowLen_eq_zero_of_colLen_le ho_le
        have ho1 := YoungDiagram.rowLen_le_of_le (hord m.castSucc_le_succ) (N - 1 - r)
        omega
      · intro ⟨h1, h2⟩
        have hb_pos : 0 < (steps m.succ).barred.rowLen r := by
          have := YoungDiagram.rowLen_le_of_le (hord m.castSucc_le_succ) (N - 1 - r)
          omega
        have hr_lt := YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr hb_pos)
        have ho_le : (steps m.castSucc).ordinary.colLen 0 ≤ N - 1 - r := by have := hN m; omega
        have ho0 := (steps m.castSucc).ordinary.rowLen_eq_zero_of_colLen_le ho_le
        have ho1 := YoungDiagram.rowLen_le_of_le (hord m.castSucc_le_succ) (N - 1 - r)
        omega
  · dsimp only [Ho] at hHo_le
    refine List.flatMap_congr fun c₀ _ ↦
      (flatMap_reverse_range_eq_of_le _ hHo_le fun i hi _ ↦
        List.flatMap_eq_nil_iff.mpr fun m _ ↦ ite_eq_right_iff.mpr fun ⟨_, hlt⟩ ↦ by
          have := (steps 0).ordinary.rowLen_eq_zero_of_colLen_le hi
          have := YoungDiagram.rowLen_le_of_le (hord (Fin.zero_le m.castSucc)) i; omega).symm.trans
        (List.flatMap_congr fun i hi ↦ List.flatMap_congr fun m _ ↦ ?_)
    have hiN : i < N := List.mem_range.mp (List.mem_reverse.mp hi)
    refine if_congr ?_ rfl rfl
    rw [rowLen_fixedPairDiagram_of_lt _ hiN, rowLen_fixedPairDiagram_of_lt _ hiN]
    have hm_le : (steps m.succ).barred.rowLen (N - 1 - i) ≤ M :=
      ((steps m.succ).barred.rowLen_anti 0 _ (Nat.zero_le _)).trans
        ((YoungDiagram.rowLen_le_of_le (hbar (Fin.le_last m.succ)) 0).trans hM)
    have hm_cast : (steps m.castSucc).barred.rowLen (N - 1 - i) ≤ M :=
      (YoungDiagram.rowLen_le_of_le (hbar m.castSucc_le_succ) _).trans hm_le
    constructor
    · intro ⟨h1, h2⟩
      have hi_lt := YoungDiagram.lt_colLen_zero_of_mem
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega : 0 < (steps m.castSucc).ordinary.rowLen i))
      have hb_le : (steps m.succ).barred.colLen 0 ≤ N - 1 - i := by have := hN m; omega
      have hb1 := (steps m.succ).barred.rowLen_eq_zero_of_colLen_le hb_le
      have hb0 := YoungDiagram.rowLen_le_of_le (hbar m.castSucc_le_succ) (N - 1 - i)
      omega
    · intro ⟨h1, h2⟩
      have ho_pos : 0 < (steps m.castSucc).ordinary.rowLen i := by
        have := YoungDiagram.rowLen_le_of_le (hbar m.castSucc_le_succ) (N - 1 - i)
        omega
      have hi_lt := YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr ho_pos)
      have hb_le : (steps m.succ).barred.colLen 0 ≤ N - 1 - i := by have := hN m; omega
      have hb1 := (steps m.succ).barred.rowLen_eq_zero_of_colLen_le hb_le
      have hb0 := YoungDiagram.rowLen_le_of_le (hbar m.castSucc_le_succ) (N - 1 - i)
      omega

private theorem pairBarColWord_filter_two {K : ℕ}
    (steps : Fin (K + 1) → YoungDiagramPair) {N M : ℕ}
    (hbar : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₁).barred ≤ (steps s₂).barred)
    (hord : ∀ {s₁ s₂}, s₁ ≤ s₂ → (steps s₂).ordinary ≤ (steps s₁).ordinary)
    (h0 : (steps 0).minRank ≤ N)
    (hN : ∀ m : Fin K,
      (steps m.succ).barred.colLen 0 + (steps m.castSucc).ordinary.colLen 0 ≤ N)
    (hM : (steps (Fin.last K)).barred.rowLen 0 ≤ M)
    (u_strip : ∀ m : Fin K,
      (fixedPairDiagram N M (steps m.castSucc)).IsVerticalStrip
        (fixedPairDiagram N M (steps m.succ)))
    {m : ℕ} (hm : m + 1 < K) :
    let u : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N M (steps s)
    let j0 : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩
    let j1 : Fin K := ⟨m + 1, hm⟩
    ((pairBarColWord (fun n : Fin K ↦ K - (n : ℕ)) steps).filter fun z ↦
      decide (z = K - (m + 1) ∨ z = K - m)) =
    twoStepColWord (K - (m + 1)) (K - m) (u j1.succ) (u j0.succ) (u j0.castSucc) := by
  intro u j0 j1
  have hanti : Antitone u := Fin.antitone_iff_succ_le.mpr fun n ↦ (u_strip n).le
  rw [pairBarColWord_eq_decColWord _ steps hbar hord h0 hN hM, List.filter_flatMap]
  have hW_u : (u j0.castSucc).rowLen 0 ≤ M + (steps 0).ordinary.rowLen 0 := by
    by_cases hN0 : 0 < N
    · rw [rowLen_fixedPairDiagram_of_lt _ hN0]
      have := YoungDiagram.rowLen_le_of_le (hord (Fin.zero_le j0.castSucc)) 0
      omega
    · rw [rowLen_fixedPairDiagram_of_le _ (not_lt.mp hN0)]; omega
  have hpad2 : twoStepColWord (K - (m + 1)) (K - m) (u j1.succ) (u j0.succ) (u j0.castSucc) =
      (List.range (M + (steps 0).ordinary.rowLen 0)).flatMap fun c' ↦
        (List.range N).reverse.flatMap fun i ↦
          if (u j1.succ).rowLen i ≤ c' ∧ c' < (u j0.succ).rowLen i then [K - (m + 1)]
          else if (u j0.succ).rowLen i ≤ c' ∧ c' < (u j0.castSucc).rowLen i then [K - m]
          else [] :=
    twoStepColWord_eq_pad (K - (m + 1)) (K - m) (u j1.succ) (u j0.succ) (u j0.castSucc)
      hW_u (colLen_zero_fixedPairDiagram_le N M _)
      (hanti j1.castSucc_le_succ) (hanti j0.castSucc_le_succ)
  rw [hpad2]
  refine List.flatMap_congr fun c' _ ↦ ?_
  rw [List.filter_flatMap]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [List.filter_flatMap]
  have hflt : ((List.finRange K).flatMap fun n : Fin K ↦
      (if (u n.succ).rowLen i ≤ c' ∧ c' < (u n.castSucc).rowLen i
        then [K - (n : ℕ)] else []).filter fun z ↦
          decide (z = K - (m + 1) ∨ z = K - m)) =
      (List.finRange K).flatMap fun n : Fin K ↦
        if (u n.succ).rowLen i ≤ c' ∧ c' < (u n.castSucc).rowLen i then
          if n = j1 ∨ n = j0 then [K - (n : ℕ)] else []
        else [] := by
    refine List.flatMap_congr fun n _ ↦ ?_
    by_cases hc : (u n.succ).rowLen i ≤ c' ∧ c' < (u n.castSucc).rowLen i
    · by_cases hn : n = j1 ∨ n = j0
      · simp only [hc, hn, ↓reduceIte]
        rcases hn with rfl | rfl <;> simp [j0, j1]
      · have hne1 : K - (n : ℕ) ≠ K - (m + 1) :=
          fun h ↦ hn (Or.inl (Fin.ext (by simp [j1]; omega)))
        have hne0 : K - (n : ℕ) ≠ K - m :=
          fun h ↦ hn (Or.inr (Fin.ext (by simp [j0]; omega)))
        simp [hc, hn, hne1, hne0]
    · simp [hc]
  rw [hflt, dec_twoStep_finRange (fun n : Fin K ↦ K - (n : ℕ)) u hanti hm i c']
  simp [j0, j1]

private theorem barSteps_barred_mono {K : ℕ} (steps : Fin (K + 1) → YoungDiagramPair)
    (hbar_strip : ∀ m : Fin K, (steps m.succ).barred.IsVerticalStrip (steps m.castSucc).barred)
    {s₁ s₂ : Fin (K + 1)} (hs : s₁ ≤ s₂) : (steps s₁).barred ≤ (steps s₂).barred :=
  (Fin.monotone_iff_le_succ (f := fun s : Fin (K + 1) ↦ (steps s).barred)).mpr
    (fun m ↦ (hbar_strip m).le) hs

private theorem barSteps_ordinary_anti {K : ℕ} (steps : Fin (K + 1) → YoungDiagramPair)
    (hord_strip : ∀ m : Fin K, (steps m.castSucc).ordinary.IsVerticalStrip (steps m.succ).ordinary)
    {s₁ s₂ : Fin (K + 1)} (hs : s₁ ≤ s₂) : (steps s₂).ordinary ≤ (steps s₁).ordinary :=
  (Fin.antitone_iff_succ_le (f := fun s : Fin (K + 1) ↦ (steps s).ordinary)).mpr
    (fun m ↦ (hord_strip m).le) hs

/-- Every entry of `pairBarColWord (fun n ↦ K - n) steps` lies in `1..K`. -/
theorem mem_pairBarColWord_bounds {K N W₀ : ℕ} (steps : Fin (K + 1) → YoungDiagramPair)
    (hbar_strip : ∀ m : Fin K, (steps m.succ).barred.IsVerticalStrip (steps m.castSucc).barred)
    (hord_strip : ∀ m : Fin K, (steps m.castSucc).ordinary.IsVerticalStrip (steps m.succ).ordinary)
    (h0 : (steps 0).minRank ≤ N)
    (hN : ∀ m : Fin K,
      (steps m.succ).barred.colLen 0 + (steps m.castSucc).ordinary.colLen 0 ≤ N)
    (hW : ∀ s : Fin (K + 1), (steps s).barred.rowLen 0 ≤ W₀ + (s : ℕ)) :
    ∀ a ∈ pairBarColWord (fun m : Fin K ↦ K - (m : ℕ)) steps, 1 ≤ a ∧ a ≤ K := by
  have hM_last : (steps (Fin.last K)).barred.rowLen 0 ≤ W₀ + K := by
    simpa using hW (Fin.last K)
  intro a ha
  rw [pairBarColWord_eq_decColWord _ steps (barSteps_barred_mono steps hbar_strip)
    (barSteps_ordinary_anti steps hord_strip) h0 hN hM_last] at ha
  simp only [List.mem_flatMap, List.mem_finRange] at ha
  obtain ⟨_, _, _, _, m, _, hm⟩ := ha
  split_ifs at hm <;> simp at hm
  omega

/-- If every step moves strictly more boxes than stayed, every label `K - n` occurs in
`pairBarColWord`. -/
theorem mem_pairBarColWord_of_card_lt {K N W₀ : ℕ} (steps : Fin (K + 1) → YoungDiagramPair)
    (hbar_strip : ∀ m : Fin K, (steps m.succ).barred.IsVerticalStrip (steps m.castSucc).barred)
    (hord_strip : ∀ m : Fin K, (steps m.castSucc).ordinary.IsVerticalStrip (steps m.succ).ordinary)
    (h0 : (steps 0).minRank ≤ N)
    (hN : ∀ m : Fin K,
      (steps m.succ).barred.colLen 0 + (steps m.castSucc).ordinary.colLen 0 ≤ N)
    (hW : ∀ s : Fin (K + 1), (steps s).barred.rowLen 0 ≤ W₀ + (s : ℕ))
    (hbar_occur : ∀ m : Fin K, (steps m.castSucc).barred.card + (steps m.succ).ordinary.card <
      (steps m.succ).barred.card + (steps m.castSucc).ordinary.card)
    (n : Fin K) :
    K - (n : ℕ) ∈ pairBarColWord (fun m : Fin K ↦ K - (m : ℕ)) steps := by
  set M := W₀ + K
  set u : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N M (steps s)
  have hu_strip := (step_u_and_d_properties steps hbar_strip hord_strip hN hW).1
  have hM_last : (steps (Fin.last K)).barred.rowLen 0 ≤ M := by
    simpa [M] using hW (Fin.last K)
  have hlt_card : (u n.succ).card < (u n.castSucc).card := by
    have h1 := card_fixedPairDiagram (N := N) (width := M) (P := steps n.succ)
      (Fin.cases h0 (fun k ↦ by
        rw [YoungDiagramPair.minRank_def]
        exact (Nat.add_le_add_left (YoungDiagram.colLen_le_of_le (hord_strip k).le 0) _).trans
          (hN k)) n.succ)
      ((hW n.succ).trans (by change W₀ + (n.succ : ℕ) ≤ M; dsimp [M]; omega))
    have h0' := card_fixedPairDiagram (N := N) (width := M) (P := steps n.castSucc)
      (Fin.cases h0 (fun k ↦ by
        rw [YoungDiagramPair.minRank_def]
        exact (Nat.add_le_add_left (YoungDiagram.colLen_le_of_le (hord_strip k).le 0) _).trans
          (hN k)) n.castSucc)
      ((hW n.castSucc).trans (by change W₀ + (n.castSucc : ℕ) ≤ M; dsimp [M]; omega))
    have := hbar_occur n
    dsimp only [u]
    omega
  have hne : ∃ i, (u n.succ).rowLen i < (u n.castSucc).rowLen i := by
    by_contra hall
    push Not at hall
    exact (not_le_of_gt hlt_card) (Finset.card_le_card (YoungDiagram.le_of_forall_rowLen_le hall))
  obtain ⟨i, hi⟩ := hne
  have hiN : i < N := by
    by_contra hiN
    simp only [u, rowLen_fixedPairDiagram_of_le _ (not_lt.mp hiN)] at hi
    omega
  have hc_row : (u n.succ).rowLen i < M + (steps 0).ordinary.rowLen 0 := by
    have h0u : (u n.castSucc).rowLen i ≤ (u 0).rowLen i :=
      YoungDiagram.rowLen_le_of_le (Fin.antitone_iff_succ_le.mpr (fun k ↦ (hu_strip k).le)
        (Fin.zero_le n.castSucc)) i
    have h0r : (u 0).rowLen i ≤ M + (steps 0).ordinary.rowLen 0 := by
      rw [rowLen_fixedPairDiagram_of_lt _ hiN]
      have := (steps 0).ordinary.rowLen_anti 0 i (Nat.zero_le i)
      omega
    omega
  rw [pairBarColWord_eq_decColWord _ steps (barSteps_barred_mono steps hbar_strip)
    (barSteps_ordinary_anti steps hord_strip) h0 hN hM_last]
  simp only [List.mem_flatMap, List.mem_range, List.mem_reverse, List.mem_finRange]
  refine ⟨(u n.succ).rowLen i, hc_row, i, hiN, n, ?_⟩
  simp [u, hi]

/-- Step-by-step row-complementation equivalence between fixed-`N` two-step barred words and
filtered `pairBarColWord` dominance. -/
theorem dominates_twoStepColWord_fixedPair_iff_pairBarColWord
    {K N W₀ : ℕ} (steps : Fin (K + 1) → YoungDiagramPair)
    (hbar_strip : ∀ m : Fin K, (steps m.succ).barred.IsVerticalStrip (steps m.castSucc).barred)
    (hord_strip : ∀ m : Fin K, (steps m.castSucc).ordinary.IsVerticalStrip (steps m.succ).ordinary)
    (h0 : (steps 0).minRank ≤ N)
    (hN : ∀ m : Fin K,
      (steps m.succ).barred.colLen 0 + (steps m.castSucc).ordinary.colLen 0 ≤ N)
    (hW : ∀ s : Fin (K + 1), (steps s).barred.rowLen 0 ≤ W₀ + (s : ℕ))
    {m : ℕ} (hm : m + 1 < K) :
    let d : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N (W₀ + (s : ℕ)) (steps s)
    let j0 : Fin K := ⟨m, Nat.lt_of_succ_lt hm⟩
    let j1 : Fin K := ⟨m + 1, hm⟩
    Dominates (m + 1) (m + 2)
      (twoStepColWord (m + 1) (m + 2) (d j0.castSucc) (d j0.succ) (d j1.succ)) ↔
      Dominates (K - (m + 1)) (K - m)
        (pairBarColWord (fun k : Fin K ↦ K - (k : ℕ)) steps) := by
  intro d j0 j1
  set M := W₀ + K
  set u : Fin (K + 1) → YoungDiagram := fun s ↦ fixedPairDiagram N M (steps s)
  obtain ⟨hu_strip, hd_strip⟩ := step_u_and_d_properties steps hbar_strip hord_strip hN hW
  have hM_last : (steps (Fin.last K)).barred.rowLen 0 ≤ M := by
    simpa [M] using hW (Fin.last K)
  rw [← dominates_filter_two_iff (x := K - (m + 1)) (y := K - m),
    pairBarColWord_filter_two steps (barSteps_barred_mono steps hbar_strip)
      (barSteps_ordinary_anti steps hord_strip) h0 hN hM_last hu_strip hm]
  have hmid : j1.castSucc = j0.succ := Fin.ext rfl
  have hbm_le : ∀ (s : Fin (K + 1)) (i : ℕ),
      (steps s).barred.rowLen (N - 1 - i) ≤ W₀ + (s : ℕ) := fun s i ↦
    ((steps s).barred.rowLen_anti 0 _ (Nat.zero_le _)).trans (hW s)
  have hbm_M : ∀ (s : Fin (K + 1)) (i : ℕ),
      (steps s).barred.rowLen (N - 1 - i) ≤ M := fun s i ↦
    (hbm_le s i).trans (by dsimp [M]; have := Nat.le_of_lt_succ s.isLt; omega)
  symm
  refine dominates_twoStepColWord_iff_rowComplement (N := N) (D₁ := 0) (D₂ := K - m - 1)
    (by omega) (by omega) (hu_strip j1) (hu_strip j0) (hd_strip j0) (hd_strip j1)
    (colLen_zero_fixedPairDiagram_le N _ _) (colLen_zero_fixedPairDiagram_le N _ _)
    (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hsu1 := (hu_strip j1).rowLen_le i; have hsd1 := (hd_strip j1).rowLen_le i
    have hb1 := hbm_le j0.succ i; have hb2 := hbm_le j1.succ i
    have hb1M := hbm_M j0.succ i; have hb2M := hbm_M j1.succ i
    dsimp only [u, d, M] at hsu1 hsd1 hb1M hb2M ⊢
    simp only [hmid, rowLen_fixedPairDiagram_of_lt _ hi, Fin.val_succ] at hsu1 hsd1 hb1 hb2 ⊢
    dsimp only [j0, j1] at hsu1 hsd1 hb1 hb2 hb1M hb2M ⊢; omega
  · have hsu0 := (hu_strip j0).rowLen_le i; have hsd0 := (hd_strip j0).rowLen_le i
    have hb0 := hbm_le j0.castSucc i; have hb1 := hbm_le j0.succ i
    have hb0M := hbm_M j0.castSucc i; have hb1M := hbm_M j0.succ i
    dsimp only [u, d, M] at hsu0 hsd0 hb0M hb1M ⊢
    simp only [rowLen_fixedPairDiagram_of_lt _ hi, Fin.val_succ, Fin.val_castSucc]
      at hsu0 hsd0 hb0 hb1 ⊢
    dsimp only [j0] at hsu0 hsd0 hb0 hb1 hb0M hb1M ⊢; omega
  · have hb2 := hbm_le j1.succ i; have hb2M := hbm_M j1.succ i
    dsimp only [u, d, M] at hb2M ⊢
    simp only [rowLen_fixedPairDiagram_of_lt _ hi, Fin.val_succ] at hb2 ⊢
    dsimp only [j1] at hb2 hb2M ⊢; omega

end Papers.arxiv_2507_22981
