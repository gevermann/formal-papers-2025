module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Sanaullah, Degui Zhi, Shaojie Zhang,
   "An Efficient Data Structure and Algorithm for Long-Match Query in Run-Length Compressed
   BWT", arXiv:2505.15698, https://arxiv.org/abs/2505.15698. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15698.Basic
public import Papers.arxiv_2505_15698.MoveDS
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# PLCP Move Data Structures (Lemmas 1–7) and `I_{LF}`

Formalization of Section 3.1 of `arXiv:2505.15698` (`main.tex:174-245`):

* **Lemma 1** (`\label{lcp_blocks_lemma}`, `main.tex:178`): `lcp_isa_eq_sub_of_mem_pPlus_interval`.
* **Lemma 2** (`main.tex:186`): `plcp_eq_sub_of_mem_pPlus_interval`.
* **Lemma 3** (`\label{philemma}`, `main.tex:195`): `phi_properties` (and components
  `phi_eq_add_of_mem_pPlus_interval`, `pPlus_zero_eq_zero`).
* **Lemma 4** (`\label{phifunclemma}`, `main.tex:211`): `phiIntervalSeq` and
  `phiIntervalSeq_represents`.
* **Lemma 5** (`\label{plcpabovelemmadatastructure}`, `main.tex:221`): `phiMoveDS`,
  `phiPlcpMoveDS`, and their `O(1)`-step / `O(r)`-word guarantees.
* **Lemma 6** (`\label{PLCPBelowLemma}`, `main.tex:230`):
  `plcp_phiInv_eq_sub_of_refinement` and `plcp_phiInv_sub_eq_of_refinement`.
* **Lemma 7** (`\label{plcpbelowmovedatastructure}`, `main.tex:239`): `phiInvPlcpMoveDS` and
  its `O(1)`-step / `O(r)`-word guarantees.
* **Run-length `LF` interval sequence**: `lfIntervalSeq` and `lfIntervalSeq_represents`
  (used by `OptBWTRL`).

All positions are `0`-based in `[0, n)` (corresponding to `[1, n]` in the paper).
-/

public section

namespace Papers.arxiv_2505_15698

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler
open Finset

/-! ## General construction of a `DisjointIntervalSeq` from a piecewise-`+1` bijection -/

section PiecewiseBijection

/-- Helper endpoint `p_{x+1}` for a raw strictly increasing start sequence `p : Fin k → ℕ`. -/
private def rawEnd {k : ℕ} (p : Fin k → ℕ) (n : ℕ) (x : Fin k) : ℕ :=
  if h : x.1 + 1 < k then p ⟨x.1 + 1, h⟩ else n

/-- Helper length `p_{x+1} - p_x`. -/
private def rawLen {k : ℕ} (p : Fin k → ℕ) (n : ℕ) (x : Fin k) : ℕ :=
  rawEnd p n x - p x

private theorem raw_lt_end {k n : ℕ} {p : Fin k → ℕ}
    (hmono : StrictMono p) (hlt : ∀ x, p x < n) (x : Fin k) : p x < rawEnd p n x := by
  rw [rawEnd]
  split_ifs with h
  · exact hmono (show x < ⟨x.1 + 1, h⟩ from Nat.lt_succ_self x.1)
  · exact hlt x

private theorem raw_end_le {k n : ℕ} {p : Fin k → ℕ} (hlt : ∀ x, p x < n) (x : Fin k) :
    rawEnd p n x ≤ n := by
  rw [rawEnd]
  split_ifs with h
  · exact le_of_lt (hlt ⟨x.1 + 1, h⟩)
  · exact le_rfl

private theorem raw_sum_len_range {k n : ℕ} (hk : 0 < k) {p : Fin k → ℕ}
    (hp0 : p ⟨0, hk⟩ = 0) (hmono : StrictMono p) (hlt : ∀ x, p x < n) :
    ∀ m, m ≤ k →
      ∑ t ∈ Finset.range m, (if ht : t < k then rawLen p n ⟨t, ht⟩ else 0) =
        if hm : m < k then p ⟨m, hm⟩ else n := by
  intro m
  induction m with
  | zero => intro _; simp [hk, hp0]
  | succ m ih =>
    intro hm
    rw [Finset.sum_range_succ, ih (by omega)]
    have hm' : m < k := by omega
    simp only [hm', ↓reduceDIte]
    have hlt' := raw_lt_end hmono hlt ⟨m, hm'⟩
    dsimp only [rawLen, rawEnd] at hlt' ⊢
    split_ifs at hlt' ⊢ <;> omega

private theorem raw_sum_len {k n : ℕ} (hk : 0 < k) {p : Fin k → ℕ}
    (hp0 : p ⟨0, hk⟩ = 0) (hmono : StrictMono p) (hlt : ∀ x, p x < n) :
    ∑ x : Fin k, rawLen p n x = n := by
  have h1 := raw_sum_len_range hk hp0 hmono hlt k le_rfl
  simp only [lt_irrefl, ↓reduceDIte] at h1
  calc
    ∑ x : Fin k, rawLen p n x
        = ∑ x : Fin k, (if hx : x.1 < k then rawLen p n ⟨x.1, hx⟩ else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [x.2, ↓reduceDIte, Fin.eta]
    _ = ∑ t ∈ Finset.range k, (if ht : t < k then rawLen p n ⟨t, ht⟩ else 0) :=
          Fin.sum_univ_eq_sum_range (fun t => if ht : t < k then rawLen p n ⟨t, ht⟩ else 0) k
    _ = n := h1

/-- Sorting permutation `δ` of `Fin k` ordering distinct values `q : Fin k → ℕ` in strictly
increasing order `q (δ 0) < q (δ 1) < … < q (δ (k - 1))`. -/
private noncomputable def sortPermAux {k : ℕ} (q : Fin k → ℕ) (hq : Function.Injective q) :
    { δ : Equiv.Perm (Fin k) // StrictMono (fun t : Fin k => q (δ t)) } := by
  classical
  let S : Finset ℕ := Finset.univ.image q
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hq, Finset.card_fin]
  let L : List ℕ := S.sort (· ≤ ·)
  have hLlen : L.length = k := by rw [Finset.length_sort, hScard]
  have hLmem : ∀ u, u ∈ L ↔ u ∈ S := fun u => Finset.mem_sort (· ≤ ·)
  have hLpw : L.Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp
      fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hto : ∀ t : Fin k, ∃ x : Fin k, q x = L[t.1]'(by omega) := by
    intro t
    have hmem : L[t.1]'(by omega) ∈ S := (hLmem _).mp (List.getElem_mem (by omega))
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
    exact ⟨x, hx⟩
  let toF : Fin k → Fin k := fun t => (hto t).choose
  have hto_spec : ∀ t : Fin k, q (toF t) = L[t.1]'(by omega) := fun t => (hto t).choose_spec
  have hto_inj : Function.Injective toF := by
    intro a b hab
    have hqeq : q (toF a) = q (toF b) := congrArg q hab
    rw [hto_spec a, hto_spec b] at hqeq
    have hnd := S.sort_nodup (· ≤ ·)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hqeq)
  refine ⟨Equiv.ofBijective toF ((Finite.injective_iff_bijective).mp hto_inj), fun a b hab => ?_⟩
  change q (toF a) < q (toF b)
  rw [hto_spec a, hto_spec b]
  exact List.pairwise_iff_getElem.mp hLpw a.1 b.1 (by omega) (by omega) hab

/-- General construction: any bijection `f` on `[0, n)` that increases by `+1` within each
input interval `[p x, rawEnd p n x)` induces a `DisjointIntervalSeq n` representing `f`,
whose permutation `perm` strictly orders `x ↦ f (p x)`. -/
private noncomputable def disjointIntervalSeqOfPiecewiseAdd {n k : ℕ} (hk : 0 < k)
    (p : Fin k → ℕ) (hp0 : p ⟨0, hk⟩ = 0) (hmono : StrictMono p) (hlt : ∀ x, p x < n)
    (f : ℕ → ℕ) (hf_lt : ∀ i < n, f i < n)
    (hf_inj : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (hf_add : ∀ (x : Fin k) (i : ℕ), p x ≤ i → i < rawEnd p n x →
      f i = f (p x) + (i - p x)) :
    DisjointIntervalSeq n := by
  let q : Fin k → ℕ := fun x => f (p x)
  have hq_inj : Function.Injective q := fun a b hab =>
    hmono.injective (hf_inj (p a) (hlt a) (p b) (hlt b) hab)
  let δ : Equiv.Perm (Fin k) := (sortPermAux q hq_inj).1
  have hδ_mono : StrictMono (fun t : Fin k => q (δ t)) := (sortPermAux q hq_inj).2
  -- Each output interval `[q x, q x + rawLen p n x)` lies inside `[0, n)`.
  have hq_add_le : ∀ x : Fin k, q x + rawLen p n x ≤ n := by
    intro x
    have hpos : 0 < rawLen p n x := by
      have := raw_lt_end hmono hlt x; rw [rawLen]; omega
    have hlast_lt : p x + (rawLen p n x - 1) < rawEnd p n x := by
      have := raw_lt_end hmono hlt x; rw [rawLen]; omega
    have hlast_n : p x + (rawLen p n x - 1) < n :=
      lt_of_lt_of_le hlast_lt (raw_end_le hlt x)
    have hfeq := hf_add x (p x + (rawLen p n x - 1)) (by omega) hlast_lt
    have hfl := hf_lt _ hlast_n
    change f (p x) + rawLen p n x ≤ n
    omega
  -- Output intervals for distinct indices are disjoint.
  have hdisj_int : ∀ x y : Fin k, x ≠ y →
      ∀ u, ¬ (q x ≤ u ∧ u < q x + rawLen p n x ∧ q y ≤ u ∧ u < q y + rawLen p n y) := by
    intro x y hxy u ⟨hx1, hx2, hy1, hy2⟩
    have hix_lt : p x + (u - q x) < rawEnd p n x := by
      have := raw_lt_end hmono hlt x; rw [rawLen] at hx2; omega
    have hiy_lt : p y + (u - q y) < rawEnd p n y := by
      have := raw_lt_end hmono hlt y; rw [rawLen] at hy2; omega
    have hfx := hf_add x (p x + (u - q x)) (by omega) hix_lt
    have hfy := hf_add y (p y + (u - q y)) (by omega) hiy_lt
    have hqx : f (p x) = q x := rfl
    have hqy : f (p y) = q y := rfl
    have heq_i := hf_inj _ (lt_of_lt_of_le hix_lt (raw_end_le hlt x))
      _ (lt_of_lt_of_le hiy_lt (raw_end_le hlt y)) (by omega)
    rcases lt_or_gt_of_ne hxy with hlt' | hgt'
    · have hstep : x.1 + 1 < k := by omega
      have hle : rawEnd p n x ≤ p y := by
        simp only [rawEnd, hstep, ↓reduceDIte]
        exact hmono.monotone (show ⟨x.1 + 1, hstep⟩ ≤ y from Nat.succ_le_of_lt hlt')
      omega
    · have hstep : y.1 + 1 < k := by omega
      have hle : rawEnd p n y ≤ p x := by
        simp only [rawEnd, hstep, ↓reduceDIte]
        exact hmono.monotone (show ⟨y.1 + 1, hstep⟩ ≤ x from Nat.succ_le_of_lt hgt')
      omega
  -- Adjacent output intervals in `δ`-order satisfy `q (δ t) + rawLen p n (δ t) ≤ q (δ (t + 1))`.
  have hgap_le : ∀ t (ht : t + 1 < k),
      q (δ ⟨t, by omega⟩) + rawLen p n (δ ⟨t, by omega⟩) ≤ q (δ ⟨t + 1, ht⟩) := by
    intro t ht
    by_contra hgt
    push Not at hgt
    have hlt_q : q (δ ⟨t, by omega⟩) < q (δ ⟨t + 1, ht⟩) :=
      hδ_mono (show (⟨t, by omega⟩ : Fin k) < ⟨t + 1, ht⟩ from Nat.lt_succ_self t)
    have hpos : 0 < rawLen p n (δ ⟨t + 1, ht⟩) := by
      have := raw_lt_end hmono hlt (δ ⟨t + 1, ht⟩); rw [rawLen]; omega
    have hne : δ ⟨t, by omega⟩ ≠ δ ⟨t + 1, ht⟩ := by
      intro h; have := congrArg Fin.val (δ.injective h); dsimp only at this; omega
    exact hdisj_int _ _ hne (q (δ ⟨t + 1, ht⟩)) ⟨le_of_lt hlt_q, hgt, le_rfl, by omega⟩
  -- Telescoping lower bound on `q (δ t)` shows there can be zero gaps anywhere!
  have hq_ge_sum : ∀ t (ht : t < k),
      q (δ ⟨0, hk⟩) +
        ∑ s ∈ Finset.range t, (if hs : s < k then rawLen p n (δ ⟨s, hs⟩) else 0) ≤
        q (δ ⟨t, ht⟩) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      rw [Finset.sum_range_succ]
      have ht' : t < k := by omega
      simp only [ht', ↓reduceDIte]
      have h1 := ih ht'
      have h2 := hgap_le t ht
      omega
  have hsum_all : ∑ s ∈ Finset.range k,
      (if hs : s < k then rawLen p n (δ ⟨s, hs⟩) else 0) = n := by
    calc
      ∑ s ∈ Finset.range k, (if hs : s < k then rawLen p n (δ ⟨s, hs⟩) else 0)
          = ∑ s : Fin k, (if hs : s.1 < k then rawLen p n (δ ⟨s.1, hs⟩) else 0) :=
            (Fin.sum_univ_eq_sum_range _ k).symm
      _ = ∑ s : Fin k, rawLen p n (δ s) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [s.2, ↓reduceDIte, Fin.eta]
      _ = ∑ x : Fin k, rawLen p n x := Equiv.sum_comp δ (rawLen p n)
      _ = n := raw_sum_len hk hp0 hmono hlt
  have hlast_sum : ∑ s ∈ Finset.range (k - 1),
      (if hs : s < k then rawLen p n (δ ⟨s, hs⟩) else 0) +
        rawLen p n (δ ⟨k - 1, by omega⟩) = n := by
    have h1 : k = (k - 1) + 1 := by omega
    have hlt' : k - 1 < k := by omega
    calc
      (∑ s ∈ Finset.range (k - 1), if hs : s < k then rawLen p n (δ ⟨s, hs⟩) else 0) +
          rawLen p n (δ ⟨k - 1, hlt'⟩)
          = ∑ s ∈ Finset.range ((k - 1) + 1),
              if hs : s < k then rawLen p n (δ ⟨s, hs⟩) else 0 := by
            rw [Finset.sum_range_succ]; simp only [hlt', ↓reduceDIte]
      _ = n := by rw [← h1]; exact hsum_all
  have hq0 : q (δ ⟨0, hk⟩) = 0 := by
    have h1 := hq_ge_sum (k - 1) (by omega)
    have h2 := hq_add_le (δ ⟨k - 1, by omega⟩)
    omega
  have hgap_eq : ∀ t (ht : t + 1 < k),
      q (δ ⟨t + 1, ht⟩) = q (δ ⟨t, by omega⟩) + rawLen p n (δ ⟨t, by omega⟩) := by
    -- If any step had a strict gap `> 0`, then `q (δ (k - 1)) + rawLen (δ (k - 1)) > n`.
    have hstrict : ∀ t (ht : t + 1 < k),
        q (δ ⟨t, by omega⟩) + rawLen p n (δ ⟨t, by omega⟩) < q (δ ⟨t + 1, ht⟩) → False := by
      intro t0 ht0 hlt0
      have hge_after : ∀ m, t0 + 1 ≤ m → ∀ (hm : m < k),
          1 + ∑ s ∈ Finset.range m, (if hs : s < k then rawLen p n (δ ⟨s, hs⟩) else 0) ≤
            q (δ ⟨m, hm⟩) := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ih =>
          intro hm1 hm
          rcases eq_or_lt_of_le hm1 with heq | hgt
          · have hm_eq : m = t0 := by omega
            subst hm_eq
            rw [Finset.sum_range_succ]
            have hm' : m < k := by omega
            simp only [hm', ↓reduceDIte]
            have h1 := hq_ge_sum m hm'
            rw [hq0, Nat.zero_add] at h1
            omega
          · rw [Finset.sum_range_succ]
            have hm' : m < k := by omega
            simp only [hm', ↓reduceDIte]
            have h1 := ih (by omega) hm'
            have h2 := hgap_le m hm
            omega
      have h1 := hge_after (k - 1) (by omega) (by omega)
      have h2 := hq_add_le (δ ⟨k - 1, by omega⟩)
      omega
    intro t ht
    have hle := hgap_le t ht
    rcases eq_or_lt_of_le hle with heq | hlt'
    · exact heq.symm
    · exact (hstrict t ht hlt').elim
  exact
    { k := k
      hk := hk
      p := p
      q := q
      perm := δ
      p_zero := hp0
      p_strictMono := hmono
      p_lt := hlt
      q_perm_zero := hq0
      q_perm_succ := hgap_eq }

private theorem disjointIntervalSeqOfPiecewiseAdd_pEnd {n k : ℕ} (hk : 0 < k)
    (p : Fin k → ℕ) (hp0 : p ⟨0, hk⟩ = 0) (hmono : StrictMono p) (hlt : ∀ x, p x < n)
    (f : ℕ → ℕ) (hf_lt : ∀ i < n, f i < n)
    (hf_inj : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (hf_add : ∀ (x : Fin k) (i : ℕ), p x ≤ i → i < rawEnd p n x →
      f i = f (p x) + (i - p x))
    (x : Fin (disjointIntervalSeqOfPiecewiseAdd hk p hp0 hmono hlt f hf_lt hf_inj hf_add).k) :
    (disjointIntervalSeqOfPiecewiseAdd hk p hp0 hmono hlt f hf_lt hf_inj hf_add).pEnd x =
      rawEnd p n ⟨x.1, x.2⟩ := by
  let I := disjointIntervalSeqOfPiecewiseAdd hk p hp0 hmono hlt f hf_lt hf_inj hf_add
  change I.pEnd x = rawEnd p n ⟨x.1, x.2⟩
  by_cases h : x.1 + 1 < I.k
  · rw [I.pEnd_of_lt h, rawEnd]
    have h' : x.1 + 1 < k := h
    simp only [h', ↓reduceDIte]
    rfl
  · rw [I.pEnd_of_last h, rawEnd]
    have h' : ¬ x.1 + 1 < k := h
    simp only [h', ↓reduceDIte]

private theorem disjointIntervalSeqOfPiecewiseAdd_represents {n k : ℕ} (hk : 0 < k)
    (p : Fin k → ℕ) (hp0 : p ⟨0, hk⟩ = 0) (hmono : StrictMono p) (hlt : ∀ x, p x < n)
    (f : ℕ → ℕ) (hf_lt : ∀ i < n, f i < n)
    (hf_inj : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (hf_add : ∀ (x : Fin k) (i : ℕ), p x ≤ i → i < rawEnd p n x →
      f i = f (p x) + (i - p x)) :
    (disjointIntervalSeqOfPiecewiseAdd hk p hp0 hmono hlt f hf_lt hf_inj hf_add).Represents f := by
  rw [DisjointIntervalSeq.represents_iff]
  let I := disjointIntervalSeqOfPiecewiseAdd hk p hp0 hmono hlt f hf_lt hf_inj hf_add
  intro i hi
  obtain ⟨h1, h2⟩ := I.inputIdx_spec hi
  rw [I.eval_eq_of_mem h1 h2]
  have hpEnd := disjointIntervalSeqOfPiecewiseAdd_pEnd hk p hp0 hmono hlt f hf_lt hf_inj hf_add
    (I.inputIdx i)
  have h2' : i < rawEnd p n ⟨(I.inputIdx i).1, (I.inputIdx i).2⟩ := hpEnd ▸ h2
  exact (hf_add ⟨(I.inputIdx i).1, (I.inputIdx i).2⟩ i h1 h2').symm

end PiecewiseBijection

/-! ## Section 3.1: `p⁺`, Lemmas 1–5 (`main.tex:174-226`) -/

section PLCPAbove

variable {α : Type*} [LinearOrder α]

/-- The strictly increasing list of suffixes occurring at the top of BWT runs (`main.tex:175`). -/
def pPlusList (T : List α) : List ℕ :=
  ((runHeads (bwtLast T)).map (saVal T)).toFinset.sort (· ≤ ·)

theorem pPlusList_mem_iff {T : List α} {j : ℕ} :
    j ∈ pPlusList T ↔ j < T.length ∧ isaVal T j ∈ runHeads (bwtLast T) := by
  rw [pPlusList, Finset.mem_sort, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr_lt : r < T.length := by
      have := ((mem_runHeads_iff (bwtLast T)).mp hr).1
      rwa [length_bwtLast] at this
    exact ⟨saVal_lt T hr_lt, by rwa [isaVal_saVal T hr_lt]⟩
  · rintro ⟨hj, hisa⟩
    exact ⟨isaVal T j, hisa, saVal_isaVal T hj⟩

theorem pPlusList_pairwise_lt (T : List α) : (pPlusList T).Pairwise (· < ·) := by
  rw [pPlusList]
  exact ((((runHeads (bwtLast T)).map (saVal T)).toFinset.pairwise_sort (· ≤ ·)).and
    (((runHeads (bwtLast T)).map (saVal T)).toFinset.sort_nodup (· ≤ ·))).imp
    fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

theorem length_pPlusList (T : List α) : (pPlusList T).length = numRuns T := by
  rw [pPlusList, Finset.length_sort]
  have hnd : ((runHeads (bwtLast T)).map (saVal T)).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) (nodup_runHeads (bwtLast T))
    have ha' : a < T.length := by
      simpa only [length_bwtLast] using ((mem_runHeads_iff _).mp ha).1
    have hb' : b < T.length := by
      simpa only [length_bwtLast] using ((mem_runHeads_iff _).mp hb).1
    exact saVal_inj T ha' hb' hab
  rw [List.toFinset_card_of_nodup hnd, List.length_map, numRuns_eq_length_runHeads]

/-- The `x`-th smallest suffix at the top of a BWT run (`p⁺_x`, `0`-based, `main.tex:175`). -/
def pPlus (T : List α) (x : Fin (numRuns T)) : ℕ :=
  (pPlusList T)[x.1]'(by rw [length_pPlusList T]; exact x.2)

/-- Right endpoint `p⁺_{x+1}` of the `x`-th `p⁺`-block (with `p⁺_r = n`). -/
def pPlusEnd (T : List α) (x : Fin (numRuns T)) : ℕ :=
  if h : x.1 + 1 < numRuns T then pPlus T ⟨x.1 + 1, h⟩ else T.length

theorem pPlus_strictMono (T : List α) : StrictMono (pPlus T) := by
  intro a b hab
  exact List.pairwise_iff_getElem.mp (pPlusList_pairwise_lt T) a.1 b.1
    (by rw [length_pPlusList T]; exact a.2) (by rw [length_pPlusList T]; exact b.2) hab

theorem pPlus_lt (T : List α) (x : Fin (numRuns T)) : pPlus T x < T.length := by
  have hmem : pPlus T x ∈ pPlusList T := List.getElem_mem _
  exact (pPlusList_mem_iff.mp hmem).1

/-- **Lemma 3(iii)** (`\label{philemma}`, `main.tex:196`): `p⁺_0 = 0` (`1`-based: `p⁺_1 = 1`). -/
theorem pPlus_zero_eq_zero {T : List α} (hT : IsSentinelTerminated T) :
    pPlus T ⟨0, numRuns_pos hT⟩ = 0 := by
  have hmem : 0 ∈ pPlusList T := pPlusList_mem_iff.mpr
    ⟨hT.pos_length, isaVal_zero_mem_runHeads hT⟩
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  have hidx' : idx < numRuns T := by rwa [length_pPlusList T] at hidx
  have hle : pPlus T ⟨0, numRuns_pos hT⟩ ≤ pPlus T ⟨idx, hidx'⟩ :=
    (pPlus_strictMono T).monotone (Nat.zero_le idx)
  change pPlus T ⟨0, numRuns_pos hT⟩ ≤ (pPlusList T)[idx]'hidx at hle
  omega

/-- Key one-step lemma behind Lemmas 1 and 3(i): if `j < n` is not at the top of a BWT run, then
`j > 0`, `φ(j) = φ(j - 1) + 1`, and `LCP[ISA[j - 1]] = LCP[ISA[j]] + 1`. -/
private theorem step_non_runHead {T : List α} (hT : IsSentinelTerminated T)
    {j : ℕ} (hj : j < T.length) (hnot : isaVal T j ∉ runHeads (bwtLast T)) :
    0 < j ∧ phi T j = phi T (j - 1) + 1 ∧
      lcpVal T (isaVal T (j - 1)) = lcpVal T (isaVal T j) + 1 := by
  set s := isaVal T j
  have hs : s < T.length := isaVal_lt T hj
  have hs_sa : saVal T s = j := saVal_isaVal T hj
  obtain ⟨hs_pos, hL_eq⟩ := bwtLast_pred_eq_of_not_mem_runHeads hs hnot
  have hs1_lt : s - 1 + 1 < T.length := by omega
  have hL_eq' : (bwtLast T)[s - 1]'(by rw [length_bwtLast]; omega) =
      (bwtLast T)[s - 1 + 1]'(by rw [length_bwtLast]; exact hs1_lt) := by
    simpa only [Nat.sub_add_cancel hs_pos] using hL_eq
  obtain ⟨hsa_pred_ne, hsa_cur_ne⟩ := saVal_ne_zero_of_bwtLast_adj_eq hT hs1_lt hL_eq'
  have hj_pos : 0 < j := by
    have : saVal T (s - 1 + 1) = j := by rw [Nat.sub_add_cancel hs_pos]; exact hs_sa
    omega
  have hlf_succ : lfMap (bwtLast T) s = lfMap (bwtLast T) (s - 1) + 1 := by
    have := lfMap_succ_of_same_char (bwtLast T) (r := s - 1) (by rw [length_bwtLast]; exact hs1_lt)
      hL_eq'
    simpa only [Nat.sub_add_cancel hs_pos] using this
  have hlf_s_lt : lfMap (bwtLast T) s < T.length := lfMap_bwtLast_lt' hT hs
  have hlf_p_lt : lfMap (bwtLast T) (s - 1) < T.length := lfMap_bwtLast_lt' hT (by omega)
  have hsa_lf_s : saVal T (lfMap (bwtLast T) s) = j - 1 := by
    rw [saVal_lfMap_eq hT hs, hs_sa]
    have hne : j ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
  have hisa_jm1 : isaVal T (j - 1) = lfMap (bwtLast T) s := by
    rw [← hsa_lf_s, isaVal_saVal T hlf_s_lt]
  have hsa_lf_p : saVal T (lfMap (bwtLast T) (s - 1)) = saVal T (s - 1) - 1 := by
    rw [saVal_lfMap_eq hT (by omega)]
    simp only [hsa_pred_ne, ↓reduceIte]
  have hphi_j : phi T j = saVal T (s - 1) := by
    rw [← hs_sa, phi_saVal T hs]
    have hne : s ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
  have hphi_jm1 : phi T (j - 1) = saVal T (s - 1) - 1 := by
    rw [← hsa_lf_s, phi_saVal T hlf_s_lt]
    have hne : lfMap (bwtLast T) s ≠ 0 := by omega
    simp only [hne, ↓reduceIte, show lfMap (bwtLast T) s - 1 = lfMap (bwtLast T) (s - 1) by omega,
      hsa_lf_p]
  have hphi_step : phi T j = phi T (j - 1) + 1 := by omega
  have hlcp_step : lcpVal T (isaVal T (j - 1)) = lcpVal T s + 1 := by
    rw [hisa_jm1, lcpVal_of_pos T (by omega) hlf_s_lt,
      show lfMap (bwtLast T) s - 1 = lfMap (bwtLast T) (s - 1) by omega,
      hsa_lf_p, hsa_lf_s, lcpVal_of_pos T hs_pos hs, hs_sa]
    have h1_lt : saVal T (s - 1) - 1 < T.length := by
      have := saVal_lt T (by omega : s - 1 < T.length); omega
    have h2_lt : j - 1 < T.length := by omega
    have hchar_eq : T[saVal T (s - 1) - 1]'h1_lt = T[j - 1]'h2_lt := by
      have hLp := getElem_bwtLast_eq hT (r := s - 1) (by omega)
      have hLs := getElem_bwtLast_eq hT (r := s) hs
      simp only [hsa_pred_ne, ↓reduceIte] at hLp
      have hjne : j ≠ 0 := by omega
      simp only [hs_sa, hjne, ↓reduceIte] at hLs
      rw [← hLp, ← hLs, hL_eq]
    rw [List.drop_eq_getElem_cons h1_lt, List.drop_eq_getElem_cons h2_lt,
      hchar_eq, List.lcpLen_cons_cons_self,
      Nat.sub_add_cancel (by omega : 1 ≤ saVal T (s - 1)),
      Nat.sub_add_cancel hj_pos]
  exact ⟨hj_pos, hphi_step, hlcp_step⟩

/-- Every element strictly inside `[p⁺_x, p⁺_{x+1})` is not at the top of any BWT run. -/
private theorem not_mem_runHeads_of_mem_pPlus_interior {T : List α}
    {x : Fin (numRuns T)} {j : ℕ} (h1 : pPlus T x < j) (h2 : j < pPlusEnd T x) :
    isaVal T j ∉ runHeads (bwtLast T) := by
  intro hmem
  have hj_lt : j < T.length := by
    have hend : pPlusEnd T x ≤ T.length := by
      rw [pPlusEnd]; split_ifs with h
      · exact le_of_lt (pPlus_lt T ⟨x.1 + 1, h⟩)
      · exact le_rfl
    omega
  have hj_in : j ∈ pPlusList T := pPlusList_mem_iff.mpr ⟨hj_lt, hmem⟩
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj_in
  have hidx' : idx < numRuns T := by rwa [length_pPlusList T] at hidx
  have hp_idx : pPlus T ⟨idx, hidx'⟩ = j := hget
  have hlt_x : x < ⟨idx, hidx'⟩ := by
    by_contra hle
    have := (pPlus_strictMono T).monotone (not_lt.mp hle)
    rw [hp_idx] at this; omega
  change x.1 < idx at hlt_x
  have hx1 : x.1 + 1 < numRuns T := by omega
  have hle_next : pPlusEnd T x ≤ j := by
    simp only [pPlusEnd, hx1, ↓reduceDIte]
    rw [← hp_idx]
    exact (pPlus_strictMono T).monotone (show (⟨x.1 + 1, hx1⟩ : Fin (numRuns T)) ≤ ⟨idx, hidx'⟩ by
      change x.1 + 1 ≤ idx; omega)
  omega

/-- Combined induction proving both Lemma 1 and Lemma 3(i) across `[p⁺_x, p⁺_{x+1})`. -/
private theorem block_induction_pPlus {T : List α} (hT : IsSentinelTerminated T)
    {x : Fin (numRuns T)} :
    ∀ t, pPlus T x + t < pPlusEnd T x →
      phi T (pPlus T x + t) = phi T (pPlus T x) + t ∧
        lcpVal T (isaVal T (pPlus T x)) = lcpVal T (isaVal T (pPlus T x + t)) + t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    obtain ⟨hphi_prev, hlcp_prev⟩ := ih (by omega)
    have hend : pPlusEnd T x ≤ T.length := by
      rw [pPlusEnd]; split_ifs with h
      · exact le_of_lt (pPlus_lt T ⟨x.1 + 1, h⟩)
      · exact le_rfl
    have hnot := not_mem_runHeads_of_mem_pPlus_interior (x := x)
      (j := pPlus T x + (t + 1)) (by omega) ht
    obtain ⟨_, hphi_step, hlcp_step⟩ := step_non_runHead hT (by omega) hnot
    simp only [show pPlus T x + (t + 1) - 1 = pPlus T x + t by omega] at hphi_step hlcp_step
    exact ⟨by omega, by omega⟩

/-- **Lemma 1** (`\label{lcp_blocks_lemma}`, `main.tex:178-180`):
if `p⁺_x ≤ i < p⁺_{x+1}`, then `LCP[ISA[i]] = LCP[ISA[p⁺_x]] - (i - p⁺_x)` (exact with
`i - p⁺_x ≤ LCP[ISA[p⁺_x]]`). -/
theorem lcp_isa_eq_sub_of_mem_pPlus_interval {T : List α} (hT : IsSentinelTerminated T)
    {x : Fin (numRuns T)} {i : ℕ} (h1 : pPlus T x ≤ i) (h2 : i < pPlusEnd T x) :
    lcpVal T (isaVal T i) = lcpVal T (isaVal T (pPlus T x)) - (i - pPlus T x) ∧
      i - pPlus T x ≤ lcpVal T (isaVal T (pPlus T x)) := by
  have h := (block_induction_pPlus hT (x := x) (i - pPlus T x) (by omega)).2
  rw [Nat.add_sub_cancel' h1] at h
  omega

/-- **Lemma 2** (`main.tex:186-188`):
if `p⁺_x ≤ i < p⁺_{x+1}`, then `PLCP[i] = PLCP[p⁺_x] - (i - p⁺_x)`. -/
theorem plcp_eq_sub_of_mem_pPlus_interval {T : List α} (hT : IsSentinelTerminated T)
    {x : Fin (numRuns T)} {i : ℕ} (h1 : pPlus T x ≤ i) (h2 : i < pPlusEnd T x) :
    plcpVal T i = plcpVal T (pPlus T x) - (i - pPlus T x) ∧
      i - pPlus T x ≤ plcpVal T (pPlus T x) := by
  simp only [plcpVal_eq_lcpVal_isaVal]
  exact lcp_isa_eq_sub_of_mem_pPlus_interval hT h1 h2

/-- **Lemma 3(i)** (`\label{philemma}`, `main.tex:196`):
if `p⁺_x ≤ i < p⁺_{x+1}`, then `φ(i) = φ(p⁺_x) + (i - p⁺_x)`. -/
theorem phi_eq_add_of_mem_pPlus_interval {T : List α} (hT : IsSentinelTerminated T)
    {x : Fin (numRuns T)} {i : ℕ} (h1 : pPlus T x ≤ i) (h2 : i < pPlusEnd T x) :
    phi T i = phi T (pPlus T x) + (i - pPlus T x) := by
  have h := (block_induction_pPlus hT (x := x) (i - pPlus T x) (by omega)).1
  rwa [Nat.add_sub_cancel' h1] at h

/-- **Lemma 4(i)** (`\label{phifunclemma}`, `main.tex:211-213`):
`I_φ` is a disjoint interval sequence of size `r = numRuns T` with input starts `p⁺_x` and output
starts `φ(p⁺_x)`. -/
noncomputable def phiIntervalSeq (T : List α) (hT : IsSentinelTerminated T) :
    DisjointIntervalSeq T.length :=
  disjointIntervalSeqOfPiecewiseAdd (numRuns_pos hT) (pPlus T) (pPlus_zero_eq_zero hT)
    (pPlus_strictMono T) (pPlus_lt T) (phi T) (fun _ hi => phi_lt T hi)
    (fun _ hi _ hj h => phi_inj T hi hj h)
    (fun _ _ h1 h2 => phi_eq_add_of_mem_pPlus_interval hT h1 h2)

theorem phiIntervalSeq_k {T : List α} (hT : IsSentinelTerminated T) :
    (phiIntervalSeq T hT).k = numRuns T := by rfl

theorem phiIntervalSeq_p {T : List α} (hT : IsSentinelTerminated T)
    (x : Fin (phiIntervalSeq T hT).k) :
    (phiIntervalSeq T hT).p x = pPlus T ⟨x.1, by rw [← phiIntervalSeq_k hT]; exact x.2⟩ := by rfl

theorem phiIntervalSeq_q {T : List α} (hT : IsSentinelTerminated T)
    (x : Fin (phiIntervalSeq T hT).k) :
    (phiIntervalSeq T hT).q x =
      phi T (pPlus T ⟨x.1, by rw [← phiIntervalSeq_k hT]; exact x.2⟩) := by rfl

theorem phiIntervalSeq_pEnd {T : List α} (hT : IsSentinelTerminated T)
    (x : Fin (phiIntervalSeq T hT).k) :
    (phiIntervalSeq T hT).pEnd x = pPlusEnd T ⟨x.1, by rw [← phiIntervalSeq_k hT]; exact x.2⟩ :=
  disjointIntervalSeqOfPiecewiseAdd_pEnd (numRuns_pos hT) (pPlus T) (pPlus_zero_eq_zero hT)
    (pPlus_strictMono T) (pPlus_lt T) (phi T) (fun _ hi => phi_lt T hi)
    (fun _ hi _ hj h => phi_inj T hi hj h)
    (fun _ _ h1 h2 => phi_eq_add_of_mem_pPlus_interval hT h1 h2) x

/-- Every suffix at the head of a BWT run appears as an input start of `I_φ`. -/
theorem exists_phiIntervalSeq_p_eq {T : List α} (hT : IsSentinelTerminated T) {r : ℕ}
    (hr : r ∈ runHeads (bwtLast T)) :
    ∃ x : Fin (phiIntervalSeq T hT).k, (phiIntervalSeq T hT).p x = saVal T r := by
  have hr_lt : r < T.length := by
    simpa only [length_bwtLast] using ((mem_runHeads_iff (bwtLast T)).mp hr).1
  have hmem : saVal T r ∈ pPlusList T :=
    pPlusList_mem_iff.mpr ⟨saVal_lt T hr_lt, by rwa [isaVal_saVal T hr_lt]⟩
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  have hidx' : idx < (phiIntervalSeq T hT).k := by
    rw [phiIntervalSeq_k hT]; rwa [length_pPlusList T] at hidx
  refine ⟨⟨idx, hidx'⟩, ?_⟩
  rw [phiIntervalSeq_p hT ⟨idx, hidx'⟩]
  exact hget

/-- **Lemma 3** (`\label{philemma}`, `main.tex:195-197`), full statement (i)–(iii):
(i) `φ(i) = φ(p⁺_x) + (i - p⁺_x)` for `p⁺_x ≤ i < p⁺_{x+1}`,
(ii) there is a permutation `δ⁺` of `Fin (numRuns T)` strictly ordering `φ(p⁺_{δ⁺[t]})` with
`φ(p⁺_{δ⁺[0]}) = 0` and `φ(p⁺_{δ⁺[t+1]}) = φ(p⁺_{δ⁺[t]}) + (p⁺_{δ⁺[t]+1} - p⁺_{δ⁺[t]})`,
(iii) `p⁺_0 = 0`. -/
theorem phi_properties {T : List α} (hT : IsSentinelTerminated T) :
    (∀ (x : Fin (numRuns T)) (i : ℕ), pPlus T x ≤ i → i < pPlusEnd T x →
        phi T i = phi T (pPlus T x) + (i - pPlus T x)) ∧
      (∃ δ : Equiv.Perm (Fin (numRuns T)),
        StrictMono (fun t => phi T (pPlus T (δ t))) ∧
        phi T (pPlus T (δ ⟨0, numRuns_pos hT⟩)) = 0 ∧
        ∀ t (ht : t + 1 < numRuns T),
          phi T (pPlus T (δ ⟨t + 1, ht⟩)) =
            phi T (pPlus T (δ ⟨t, by omega⟩)) +
              (pPlusEnd T (δ ⟨t, by omega⟩) - pPlus T (δ ⟨t, by omega⟩))) ∧
      pPlus T ⟨0, numRuns_pos hT⟩ = 0 := by
  let I := phiIntervalSeq T hT
  refine ⟨fun _ _ h1 h2 => phi_eq_add_of_mem_pPlus_interval hT h1 h2,
    ⟨I.perm, I.q_perm_strictMono, I.q_perm_zero, fun t ht => I.q_perm_succ t ht⟩,
    pPlus_zero_eq_zero hT⟩

/-- **Lemma 4(ii)** (`\label{phifunclemma}`, `main.tex:211-213`):
`φ` equals the bijective function represented by `I_φ`. -/
theorem phiIntervalSeq_represents {T : List α} (hT : IsSentinelTerminated T) :
    (phiIntervalSeq T hT).Represents (phi T) :=
  disjointIntervalSeqOfPiecewiseAdd_represents (numRuns_pos hT) (pPlus T)
    (pPlus_zero_eq_zero hT) (pPlus_strictMono T) (pPlus_lt T) (phi T)
    (fun _ hi => phi_lt T hi) (fun _ hi _ hj h => phi_inj T hi hj h)
    (fun _ _ h1 h2 => phi_eq_add_of_mem_pPlus_interval hT h1 h2)

/-- PLCP linearity transfers automatically to any refinement of `I_φ` (including `B(I_φ)`). -/
theorem plcp_eq_sub_of_refinement {T : List α} (hT : IsSentinelTerminated T)
    {B : DisjointIntervalSeq T.length} (href : B.IsRefinementOf (phiIntervalSeq T hT))
    {x : Fin B.k} {i : ℕ} (h1 : B.p x ≤ i) (h2 : i < B.pEnd x) :
    plcpVal T i = plcpVal T (B.p x) - (i - B.p x) ∧ i - B.p x ≤ plcpVal T (B.p x) := by
  obtain ⟨hsub1, hsub2⟩ := DisjointIntervalSeq.refinement_interval_subset href x
  set a := (phiIntervalSeq T hT).inputIdx (B.p x)
  rw [phiIntervalSeq_p hT a] at hsub1
  rw [phiIntervalSeq_pEnd hT a] at hsub2
  let a' : Fin (numRuns T) := ⟨a.1, by rw [← phiIntervalSeq_k hT]; exact a.2⟩
  have hlt_px : B.p x < pPlusEnd T a' := lt_of_lt_of_le (B.p_lt_pEnd x) hsub2
  have hlt_i : i < pPlusEnd T a' := lt_of_lt_of_le h2 hsub2
  obtain ⟨hpx, hpx_le⟩ := plcp_eq_sub_of_mem_pPlus_interval hT hsub1 hlt_px
  obtain ⟨hi, hi_le⟩ := plcp_eq_sub_of_mem_pPlus_interval hT (le_trans hsub1 h1) hlt_i
  omega

/-- **Lemma 5(i)** (`\label{plcpabovelemmadatastructure}`, `main.tex:221-223`):
the balanced move data structure `F(I_φ)` over `B(I_φ)` (`d = 2`). -/
noncomputable def phiMoveDS (T : List α) (hT : IsSentinelTerminated T) : MoveDS T.length 2 :=
  MoveDS.ofDisjointIntervalSeq 2 le_rfl (phiIntervalSeq T hT)

/-- **Lemma 5(ii)** (`\label{plcpabovelemmadatastructure}`, `main.tex:221-226`):
the PLCP-augmented move data structure `F(I_{φ, PLCP})` storing `LCP⁺[x] = PLCP[p⁺_x]`. -/
noncomputable def phiPlcpMoveDS (T : List α) (hT : IsSentinelTerminated T) :
    AugmentedMoveDS T.length 2 where
  base := phiMoveDS T hT
  extra x := plcpVal T ((phiMoveDS T hT).seq.p x)

theorem phiPlcpMoveDS_represents {T : List α} (hT : IsSentinelTerminated T) :
    (phiPlcpMoveDS T hT).base.seq.Represents (phi T) := by
  have hseq : (phiPlcpMoveDS T hT).base.seq = (phiIntervalSeq T hT).balance 2 le_rfl :=
    MoveDS.seq_ofDisjointIntervalSeq 2 le_rfl (phiIntervalSeq T hT)
  rw [hseq]
  exact ((phiIntervalSeq T hT).balance_spec 2 le_rfl).1.trans (phiIntervalSeq_represents hT)

theorem phiPlcpMoveDS_extra {T : List α} (hT : IsSentinelTerminated T)
    (x : Fin (phiPlcpMoveDS T hT).base.seq.k) :
    (phiPlcpMoveDS T hT).extra x = plcpVal T ((phiPlcpMoveDS T hT).base.seq.p x) := by rfl

/-- **Lemma 5 correctness & complexity** (`\label{plcpabovelemmadatastructure}`,
`main.tex:221-226`): `F(I_{φ, PLCP})` uses at most `2 * r` intervals (`≤ 8 * r` words) and
computes `(φ(i), x', PLCP[i])` in at most `3` scan steps (`< 4`). -/
theorem phiPlcpMoveDS_spec {T : List α} (hT : IsSentinelTerminated T) :
    (phiPlcpMoveDS T hT).base.seq.k ≤ 2 * numRuns T ∧
      (phiPlcpMoveDS T hT).wordSpace ≤ 8 * numRuns T ∧
      (phiPlcpMoveDS T hT).base.seq.IsRefinementOf (phiIntervalSeq T hT) ∧
      ∀ (x : Fin (phiPlcpMoveDS T hT).base.seq.k) (i : ℕ),
        (phiPlcpMoveDS T hT).base.seq.p x ≤ i → i < (phiPlcpMoveDS T hT).base.seq.pEnd x →
        let res := (phiPlcpMoveDS T hT).queryWithSteps i x
        res.1 = phi T i ∧
          (phiPlcpMoveDS T hT).base.seq.p res.2.1 ≤ res.1 ∧
          res.1 < (phiPlcpMoveDS T hT).base.seq.pEnd res.2.1 ∧
          res.2.2.1 = plcpVal T i ∧
          res.2.2.2 < 4 := by
  have hbal := (phiIntervalSeq T hT).balance_spec 2 le_rfl
  have hseq : (phiPlcpMoveDS T hT).base.seq = (phiIntervalSeq T hT).balance 2 le_rfl :=
    MoveDS.seq_ofDisjointIntervalSeq 2 le_rfl (phiIntervalSeq T hT)
  have hk_le : (phiPlcpMoveDS T hT).base.seq.k ≤ 2 * numRuns T := by
    rw [hseq]
    simpa only [phiIntervalSeq_k] using (phiIntervalSeq T hT).balance_two_k_le
  have href : (phiPlcpMoveDS T hT).base.seq.IsRefinementOf (phiIntervalSeq T hT) := by
    rw [hseq]; exact hbal.2.1
  have hrep_all : (phiPlcpMoveDS T hT).base.seq.Represents (phi T) := by
    rw [hseq]; exact hbal.1.trans (phiIntervalSeq_represents hT)
  refine ⟨hk_le, by rw [AugmentedMoveDS.wordSpace_eq]; omega, href, fun x i h1 h2 => ?_⟩
  have hi_n : i < T.length := lt_of_lt_of_le h2 ((phiPlcpMoveDS T hT).base.seq.pEnd_le x)
  have hmq := (phiPlcpMoveDS T hT).base.moveQuery_correct h1 h2
  have hsteps := (phiPlcpMoveDS T hT).queryWithSteps_steps_lt h1 h2
  have hplcp := (plcp_eq_sub_of_refinement hT href h1 h2).1
  refine ⟨by rw [AugmentedMoveDS.queryWithSteps_fst]; exact hmq.1.trans (hrep_all.eval_eq hi_n),
    by
      rw [AugmentedMoveDS.queryWithSteps_fst, AugmentedMoveDS.queryWithSteps_snd_fst]
      exact hmq.2.1,
    by
      rw [AugmentedMoveDS.queryWithSteps_fst, AugmentedMoveDS.queryWithSteps_snd_fst]
      exact hmq.2.2,
    by
      rw [AugmentedMoveDS.queryWithSteps_extra, AugmentedMoveDS.evalExtra_eq]
      exact hplcp.symm,
    hsteps⟩

end PLCPAbove

/-! ## Section 3.1: `p⁻`, Lemmas 6–7 (`main.tex:228-244`) -/

section PLCPBelow

variable {α : Type*} [LinearOrder α]

/-- The strictly increasing list of suffixes occurring at the bottom of BWT runs (`main.tex:228`).
-/
def pMinusList (T : List α) : List ℕ :=
  ((runTails (bwtLast T)).map (saVal T)).toFinset.sort (· ≤ ·)

theorem pMinusList_mem_iff {T : List α} {j : ℕ} :
    j ∈ pMinusList T ↔ j < T.length ∧ isaVal T j ∈ runTails (bwtLast T) := by
  rw [pMinusList, Finset.mem_sort, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr_lt : r < T.length := by
      have := ((mem_runTails_iff (bwtLast T)).mp hr).1
      rwa [length_bwtLast] at this
    exact ⟨saVal_lt T hr_lt, by rwa [isaVal_saVal T hr_lt]⟩
  · rintro ⟨hj, hisa⟩
    exact ⟨isaVal T j, hisa, saVal_isaVal T hj⟩

theorem pMinusList_pairwise_lt (T : List α) : (pMinusList T).Pairwise (· < ·) := by
  rw [pMinusList]
  exact ((((runTails (bwtLast T)).map (saVal T)).toFinset.pairwise_sort (· ≤ ·)).and
    (((runTails (bwtLast T)).map (saVal T)).toFinset.sort_nodup (· ≤ ·))).imp
    fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

theorem length_pMinusList (T : List α) : (pMinusList T).length = numRuns T := by
  rw [pMinusList, Finset.length_sort]
  have hnd : ((runTails (bwtLast T)).map (saVal T)).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) (nodup_runTails (bwtLast T))
    have ha' : a < T.length := by
      simpa only [length_bwtLast] using ((mem_runTails_iff _).mp ha).1
    have hb' : b < T.length := by
      simpa only [length_bwtLast] using ((mem_runTails_iff _).mp hb).1
    exact saVal_inj T ha' hb' hab
  rw [List.toFinset_card_of_nodup hnd, List.length_map, length_runTails_eq_length_runHeads,
    numRuns_eq_length_runHeads]

/-- The `x`-th smallest suffix at the bottom of a BWT run (`0`-based, `main.tex:228`). -/
def pMinusBase (T : List α) (x : Fin (numRuns T)) : ℕ :=
  (pMinusList T)[x.1]'(by rw [length_pMinusList T]; exact x.2)

/-- Right endpoint of the `x`-th base `p⁻`-block. -/
def pMinusBaseEnd (T : List α) (x : Fin (numRuns T)) : ℕ :=
  if h : x.1 + 1 < numRuns T then pMinusBase T ⟨x.1 + 1, h⟩ else T.length

theorem pMinusBase_strictMono (T : List α) : StrictMono (pMinusBase T) := by
  intro a b hab
  exact List.pairwise_iff_getElem.mp (pMinusList_pairwise_lt T) a.1 b.1
    (by rw [length_pMinusList T]; exact a.2) (by rw [length_pMinusList T]; exact b.2) hab

theorem pMinusBase_lt (T : List α) (x : Fin (numRuns T)) : pMinusBase T x < T.length := by
  have hmem : pMinusBase T x ∈ pMinusList T := List.getElem_mem _
  exact (pMinusList_mem_iff.mp hmem).1

theorem pMinusBase_zero_eq_zero {T : List α} (hT : IsSentinelTerminated T) :
    pMinusBase T ⟨0, numRuns_pos hT⟩ = 0 := by
  have hmem : 0 ∈ pMinusList T := pMinusList_mem_iff.mpr
    ⟨hT.pos_length, isaVal_zero_mem_runTails hT⟩
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  have hidx' : idx < numRuns T := by rwa [length_pMinusList T] at hidx
  have hle : pMinusBase T ⟨0, numRuns_pos hT⟩ ≤ pMinusBase T ⟨idx, hidx'⟩ :=
    (pMinusBase_strictMono T).monotone (Nat.zero_le idx)
  change pMinusBase T ⟨0, numRuns_pos hT⟩ ≤ (pMinusList T)[idx]'hidx at hle
  omega

/-- Key one-step lemma behind Nishimoto–Tabei Lemma 4 and Lemma 6: if `j < n` is not at the
bottom of a BWT run, then `j > 0`, `φ⁻¹(j) = φ⁻¹(j - 1) + 1`, and
`PLCP[φ⁻¹(j - 1)] = PLCP[φ⁻¹(j)] + 1`. -/
private theorem step_non_runTail {T : List α} (hT : IsSentinelTerminated T)
    {j : ℕ} (hj : j < T.length) (hnot : isaVal T j ∉ runTails (bwtLast T)) :
    0 < j ∧ phiInv T j = phiInv T (j - 1) + 1 ∧
      plcpVal T (phiInv T (j - 1)) = plcpVal T (phiInv T j) + 1 := by
  set s := isaVal T j
  have hs : s < T.length := isaVal_lt T hj
  have hs_sa : saVal T s = j := saVal_isaVal T hj
  obtain ⟨hs1_lt, hL_eq⟩ := bwtLast_succ_eq_of_not_mem_runTails hs hnot
  obtain ⟨hsa_cur_ne, hsa_succ_ne⟩ := saVal_ne_zero_of_bwtLast_adj_eq hT hs1_lt hL_eq
  have hj_pos : 0 < j := by omega
  have hlf_succ : lfMap (bwtLast T) (s + 1) = lfMap (bwtLast T) s + 1 :=
    lfMap_succ_of_same_char (bwtLast T) (by rw [length_bwtLast]; exact hs1_lt) hL_eq
  have hlf_s_lt : lfMap (bwtLast T) s < T.length := lfMap_bwtLast_lt' hT hs
  have hlf_n_lt : lfMap (bwtLast T) (s + 1) < T.length := lfMap_bwtLast_lt' hT hs1_lt
  have hsa_lf_s : saVal T (lfMap (bwtLast T) s) = j - 1 := by
    rw [saVal_lfMap_eq hT hs, hs_sa]
    have hne : j ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
  have hsa_lf_n : saVal T (lfMap (bwtLast T) (s + 1)) = saVal T (s + 1) - 1 := by
    rw [saVal_lfMap_eq hT hs1_lt]
    simp only [hsa_succ_ne, ↓reduceIte]
  have hphiInv_j : phiInv T j = saVal T (s + 1) := by
    rw [← hs_sa, phiInv_saVal T hs]
    have hne : s + 1 ≠ T.length := by omega
    simp only [hne, ↓reduceIte]
  have hphiInv_jm1 : phiInv T (j - 1) = saVal T (s + 1) - 1 := by
    rw [← hsa_lf_s, phiInv_saVal T hlf_s_lt]
    have hne : lfMap (bwtLast T) s + 1 ≠ T.length := by omega
    simp only [hne, ↓reduceIte]
    rw [← hlf_succ, hsa_lf_n]
  have hphiInv_step : phiInv T j = phiInv T (j - 1) + 1 := by omega
  have hplcp_step : plcpVal T (phiInv T (j - 1)) = plcpVal T (phiInv T j) + 1 := by
    rw [hphiInv_jm1, ← hsa_lf_n, plcpVal_saVal T hlf_n_lt,
      lcpVal_of_pos T (by omega) hlf_n_lt,
      show lfMap (bwtLast T) (s + 1) - 1 = lfMap (bwtLast T) s by omega,
      hsa_lf_s, hsa_lf_n, hphiInv_j, plcpVal_saVal T hs1_lt,
      lcpVal_of_pos T (by omega : 0 < s + 1) hs1_lt, Nat.add_sub_cancel, hs_sa]
    have h1_lt : j - 1 < T.length := by omega
    have h2_lt : saVal T (s + 1) - 1 < T.length := by have := saVal_lt T hs1_lt; omega
    have hchar_eq : T[j - 1]'h1_lt = T[saVal T (s + 1) - 1]'h2_lt := by
      have hLs := getElem_bwtLast_eq hT hs
      have hLn := getElem_bwtLast_eq hT hs1_lt
      have hjne : j ≠ 0 := by omega
      simp only [hs_sa, hjne, ↓reduceIte] at hLs
      simp only [hsa_succ_ne, ↓reduceIte] at hLn
      rw [← hLs, ← hLn, hL_eq]
    rw [List.drop_eq_getElem_cons h1_lt, List.drop_eq_getElem_cons h2_lt,
      hchar_eq, List.lcpLen_cons_cons_self,
      Nat.sub_add_cancel hj_pos,
      Nat.sub_add_cancel (by omega : 1 ≤ saVal T (s + 1))]
  exact ⟨hj_pos, hphiInv_step, hplcp_step⟩

private theorem not_mem_runTails_of_mem_pMinus_interior {T : List α}
    {x : Fin (numRuns T)} {j : ℕ} (h1 : pMinusBase T x < j) (h2 : j < pMinusBaseEnd T x) :
    isaVal T j ∉ runTails (bwtLast T) := by
  intro hmem
  have hj_lt : j < T.length := by
    have hend : pMinusBaseEnd T x ≤ T.length := by
      rw [pMinusBaseEnd]; split_ifs with h
      · exact le_of_lt (pMinusBase_lt T ⟨x.1 + 1, h⟩)
      · exact le_rfl
    omega
  have hj_in : j ∈ pMinusList T := pMinusList_mem_iff.mpr ⟨hj_lt, hmem⟩
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj_in
  have hidx' : idx < numRuns T := by rwa [length_pMinusList T] at hidx
  have hp_idx : pMinusBase T ⟨idx, hidx'⟩ = j := hget
  have hlt_x : x < ⟨idx, hidx'⟩ := by
    by_contra hle
    have := (pMinusBase_strictMono T).monotone (not_lt.mp hle)
    rw [hp_idx] at this; omega
  change x.1 < idx at hlt_x
  have hx1 : x.1 + 1 < numRuns T := by omega
  have hle_next : pMinusBaseEnd T x ≤ j := by
    simp only [pMinusBaseEnd, hx1, ↓reduceDIte]
    rw [← hp_idx]
    exact (pMinusBase_strictMono T).monotone
      (show (⟨x.1 + 1, hx1⟩ : Fin (numRuns T)) ≤ ⟨idx, hidx'⟩ by change x.1 + 1 ≤ idx; omega)
  omega

private theorem block_induction_pMinus {T : List α} (hT : IsSentinelTerminated T)
    {x : Fin (numRuns T)} :
    ∀ t, pMinusBase T x + t < pMinusBaseEnd T x →
      phiInv T (pMinusBase T x + t) = phiInv T (pMinusBase T x) + t ∧
        plcpVal T (phiInv T (pMinusBase T x)) =
          plcpVal T (phiInv T (pMinusBase T x + t)) + t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    obtain ⟨hphi_prev, hplcp_prev⟩ := ih (by omega)
    have hend : pMinusBaseEnd T x ≤ T.length := by
      rw [pMinusBaseEnd]; split_ifs with h
      · exact le_of_lt (pMinusBase_lt T ⟨x.1 + 1, h⟩)
      · exact le_rfl
    have hnot := not_mem_runTails_of_mem_pMinus_interior (x := x)
      (j := pMinusBase T x + (t + 1)) (by omega) ht
    obtain ⟨_, hphi_step, hplcp_step⟩ := step_non_runTail hT (by omega) hnot
    have hsub : pMinusBase T x + (t + 1) - 1 = pMinusBase T x + t := by omega
    simp only [hsub] at hphi_step hplcp_step
    exact ⟨by omega, by omega⟩

theorem phiInv_eq_add_of_mem_pMinusBase {T : List α} (hT : IsSentinelTerminated T)
    {x : Fin (numRuns T)} {i : ℕ} (h1 : pMinusBase T x ≤ i) (h2 : i < pMinusBaseEnd T x) :
    phiInv T i = phiInv T (pMinusBase T x) + (i - pMinusBase T x) := by
  have h := (block_induction_pMinus hT (x := x) (i - pMinusBase T x) (by omega)).1
  rwa [Nat.add_sub_cancel' h1] at h

/-- The disjoint interval sequence `I_{SA}` of size `r = numRuns T` representing `φ⁻¹`
(Nishimoto–Tabei 2021 Lemma 4, `main.tex:228`). -/
noncomputable def phiInvIntervalSeq (T : List α) (hT : IsSentinelTerminated T) :
    DisjointIntervalSeq T.length :=
  disjointIntervalSeqOfPiecewiseAdd (numRuns_pos hT) (pMinusBase T)
    (pMinusBase_zero_eq_zero hT) (pMinusBase_strictMono T) (pMinusBase_lt T)
    (phiInv T) (fun _ hi => phiInv_lt T hi) (fun _ hi _ hj h => phiInv_inj T hi hj h)
    (fun _ _ h1 h2 => phiInv_eq_add_of_mem_pMinusBase hT h1 h2)

theorem phiInvIntervalSeq_k {T : List α} (hT : IsSentinelTerminated T) :
    (phiInvIntervalSeq T hT).k = numRuns T := by rfl

theorem phiInvIntervalSeq_p {T : List α} (hT : IsSentinelTerminated T)
    (x : Fin (phiInvIntervalSeq T hT).k) :
    (phiInvIntervalSeq T hT).p x =
      pMinusBase T ⟨x.1, by rw [← phiInvIntervalSeq_k hT]; exact x.2⟩ := by rfl

theorem phiInvIntervalSeq_pEnd {T : List α} (hT : IsSentinelTerminated T)
    (x : Fin (phiInvIntervalSeq T hT).k) :
    (phiInvIntervalSeq T hT).pEnd x =
      pMinusBaseEnd T ⟨x.1, by rw [← phiInvIntervalSeq_k hT]; exact x.2⟩ :=
  disjointIntervalSeqOfPiecewiseAdd_pEnd (numRuns_pos hT) (pMinusBase T)
    (pMinusBase_zero_eq_zero hT) (pMinusBase_strictMono T) (pMinusBase_lt T)
    (phiInv T) (fun _ hi => phiInv_lt T hi) (fun _ hi _ hj h => phiInv_inj T hi hj h)
    (fun _ _ h1 h2 => phiInv_eq_add_of_mem_pMinusBase hT h1 h2) x

/-- Every suffix at the tail of a BWT run appears as an input start of `I_{SA}`. -/
theorem exists_phiInvIntervalSeq_p_eq {T : List α} (hT : IsSentinelTerminated T) {r : ℕ}
    (hr : r ∈ runTails (bwtLast T)) :
    ∃ x : Fin (phiInvIntervalSeq T hT).k, (phiInvIntervalSeq T hT).p x = saVal T r := by
  have hr_lt : r < T.length := by
    simpa only [length_bwtLast] using ((mem_runTails_iff (bwtLast T)).mp hr).1
  have hmem : saVal T r ∈ pMinusList T :=
    pMinusList_mem_iff.mpr ⟨saVal_lt T hr_lt, by rwa [isaVal_saVal T hr_lt]⟩
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  have hidx' : idx < (phiInvIntervalSeq T hT).k := by
    rw [phiInvIntervalSeq_k hT]; rwa [length_pMinusList T] at hidx
  refine ⟨⟨idx, hidx'⟩, ?_⟩
  rw [phiInvIntervalSeq_p hT ⟨idx, hidx'⟩]
  exact hget

theorem phiInvIntervalSeq_represents {T : List α} (hT : IsSentinelTerminated T) :
    (phiInvIntervalSeq T hT).Represents (phiInv T) :=
  disjointIntervalSeqOfPiecewiseAdd_represents (numRuns_pos hT) (pMinusBase T)
    (pMinusBase_zero_eq_zero hT) (pMinusBase_strictMono T) (pMinusBase_lt T)
    (phiInv T) (fun _ hi => phiInv_lt T hi) (fun _ hi _ hj h => phiInv_inj T hi hj h)
    (fun _ _ h1 h2 => phiInv_eq_add_of_mem_pMinusBase hT h1 h2)

/-- **Lemma 6(i)** (`\label{PLCPBelowLemma}`, `main.tex:230-232`):
for any refinement `B` of `I_{SA}` (in particular `B(I_{SA})`) and any `i ∈ [p⁻_x, p⁻_{x+1})`,
`PLCP[φ⁻¹(i)] = PLCP[φ⁻¹(p⁻_x)] - (i - p⁻_x)` (exact, with `i - p⁻_x ≤ PLCP[φ⁻¹(p⁻_x)]`). -/
theorem plcp_phiInv_eq_sub_of_refinement {T : List α} (hT : IsSentinelTerminated T)
    {B : DisjointIntervalSeq T.length} (href : B.IsRefinementOf (phiInvIntervalSeq T hT))
    {x : Fin B.k} {i : ℕ} (h1 : B.p x ≤ i) (h2 : i < B.pEnd x) :
    plcpVal T (phiInv T i) = plcpVal T (phiInv T (B.p x)) - (i - B.p x) ∧
      i - B.p x ≤ plcpVal T (phiInv T (B.p x)) := by
  obtain ⟨hsub1, hsub2⟩ := DisjointIntervalSeq.refinement_interval_subset href x
  set a := (phiInvIntervalSeq T hT).inputIdx (B.p x)
  rw [phiInvIntervalSeq_p hT a] at hsub1
  rw [phiInvIntervalSeq_pEnd hT a] at hsub2
  let a' : Fin (numRuns T) := ⟨a.1, by rw [← phiInvIntervalSeq_k hT]; exact a.2⟩
  change pMinusBase T a' ≤ B.p x at hsub1
  change B.pEnd x ≤ pMinusBaseEnd T a' at hsub2
  have hlt_px : B.p x < pMinusBaseEnd T a' := lt_of_lt_of_le (B.p_lt_pEnd x) hsub2
  have hlt_i : i < pMinusBaseEnd T a' := lt_of_lt_of_le h2 hsub2
  have hpx := (block_induction_pMinus hT (x := a') (B.p x - pMinusBase T a') (by omega)).2
  rw [Nat.add_sub_cancel' hsub1] at hpx
  have hi := (block_induction_pMinus hT (x := a') (i - pMinusBase T a') (by omega)).2
  rw [Nat.add_sub_cancel' (le_trans hsub1 h1)] at hi
  omega

/-- **Lemma 6(ii)** (`\label{PLCPBelowLemma}`, `main.tex:231-232`):
for any `i, j ∈ [p⁻_x, p⁻_{x+1})` in `B(I_{SA})`,
`PLCP[φ⁻¹(i)] - PLCP[φ⁻¹(j)] = j - i` (in `ℤ`). -/
theorem plcp_phiInv_sub_eq_of_refinement {T : List α} (hT : IsSentinelTerminated T)
    {B : DisjointIntervalSeq T.length} (href : B.IsRefinementOf (phiInvIntervalSeq T hT))
    {x : Fin B.k} {i j : ℕ} (hi1 : B.p x ≤ i) (hi2 : i < B.pEnd x)
    (hj1 : B.p x ≤ j) (hj2 : j < B.pEnd x) :
    (plcpVal T (phiInv T i) : ℤ) - (plcpVal T (phiInv T j) : ℤ) = (j : ℤ) - (i : ℤ) := by
  obtain ⟨hi_eq, hi_le⟩ := plcp_phiInv_eq_sub_of_refinement hT href hi1 hi2
  obtain ⟨hj_eq, hj_le⟩ := plcp_phiInv_eq_sub_of_refinement hT href hj1 hj2
  omega

/-- **Lemma 7** (`\label{plcpbelowmovedatastructure}`, `main.tex:239-244`):
the modified move data structure `F(I_{φ⁻¹, PLCP})` storing `LCP⁻[x] = PLCP[φ⁻¹(p⁻_x)]`. -/
noncomputable def phiInvPlcpMoveDS (T : List α) (hT : IsSentinelTerminated T) :
    AugmentedMoveDS T.length 2 where
  base := MoveDS.ofDisjointIntervalSeq 2 le_rfl (phiInvIntervalSeq T hT)
  extra x := plcpVal T (phiInv T ((MoveDS.ofDisjointIntervalSeq 2 le_rfl
    (phiInvIntervalSeq T hT)).seq.p x))

theorem phiInvPlcpMoveDS_represents {T : List α} (hT : IsSentinelTerminated T) :
    (phiInvPlcpMoveDS T hT).base.seq.Represents (phiInv T) := by
  have hseq : (phiInvPlcpMoveDS T hT).base.seq = (phiInvIntervalSeq T hT).balance 2 le_rfl :=
    MoveDS.seq_ofDisjointIntervalSeq 2 le_rfl (phiInvIntervalSeq T hT)
  rw [hseq]
  exact ((phiInvIntervalSeq T hT).balance_spec 2 le_rfl).1.trans (phiInvIntervalSeq_represents hT)

theorem phiInvPlcpMoveDS_extra {T : List α} (hT : IsSentinelTerminated T)
    (x : Fin (phiInvPlcpMoveDS T hT).base.seq.k) :
    (phiInvPlcpMoveDS T hT).extra x =
      plcpVal T (phiInv T ((phiInvPlcpMoveDS T hT).base.seq.p x)) := by rfl

/-- **Lemma 7 correctness & complexity** (`\label{plcpbelowmovedatastructure}`, `main.tex:239-244`):
`F(I_{φ⁻¹, PLCP})` uses at most `2 * r` intervals (`≤ 8 * r` words) and computes
`(φ⁻¹(i), x', PLCP[φ⁻¹(i)])` in at most `3` scan steps (`< 4`). -/
theorem phiInvPlcpMoveDS_spec {T : List α} (hT : IsSentinelTerminated T) :
    (phiInvPlcpMoveDS T hT).base.seq.k ≤ 2 * numRuns T ∧
      (phiInvPlcpMoveDS T hT).wordSpace ≤ 8 * numRuns T ∧
      (phiInvPlcpMoveDS T hT).base.seq.IsRefinementOf (phiInvIntervalSeq T hT) ∧
      ∀ (x : Fin (phiInvPlcpMoveDS T hT).base.seq.k) (i : ℕ),
        (phiInvPlcpMoveDS T hT).base.seq.p x ≤ i → i < (phiInvPlcpMoveDS T hT).base.seq.pEnd x →
        let res := (phiInvPlcpMoveDS T hT).queryWithSteps i x
        res.1 = phiInv T i ∧
          (phiInvPlcpMoveDS T hT).base.seq.p res.2.1 ≤ res.1 ∧
          res.1 < (phiInvPlcpMoveDS T hT).base.seq.pEnd res.2.1 ∧
          res.2.2.1 = plcpVal T (phiInv T i) ∧
          res.2.2.2 < 4 := by
  have hbal := (phiInvIntervalSeq T hT).balance_spec 2 le_rfl
  have hseq : (phiInvPlcpMoveDS T hT).base.seq = (phiInvIntervalSeq T hT).balance 2 le_rfl :=
    MoveDS.seq_ofDisjointIntervalSeq 2 le_rfl (phiInvIntervalSeq T hT)
  have hk_le : (phiInvPlcpMoveDS T hT).base.seq.k ≤ 2 * numRuns T := by
    rw [hseq]
    simpa only [phiInvIntervalSeq_k] using (phiInvIntervalSeq T hT).balance_two_k_le
  have href : (phiInvPlcpMoveDS T hT).base.seq.IsRefinementOf (phiInvIntervalSeq T hT) := by
    rw [hseq]; exact hbal.2.1
  have hrep_all : (phiInvPlcpMoveDS T hT).base.seq.Represents (phiInv T) := by
    rw [hseq]; exact hbal.1.trans (phiInvIntervalSeq_represents hT)
  refine ⟨hk_le, by rw [AugmentedMoveDS.wordSpace_eq]; omega, href, fun x i h1 h2 => ?_⟩
  have hi_n : i < T.length := lt_of_lt_of_le h2 ((phiInvPlcpMoveDS T hT).base.seq.pEnd_le x)
  have hmq := (phiInvPlcpMoveDS T hT).base.moveQuery_correct h1 h2
  have hsteps := (phiInvPlcpMoveDS T hT).queryWithSteps_steps_lt h1 h2
  have hplcp := (plcp_phiInv_eq_sub_of_refinement hT href h1 h2).1
  refine ⟨by rw [AugmentedMoveDS.queryWithSteps_fst]; exact hmq.1.trans (hrep_all.eval_eq hi_n),
    by
      rw [AugmentedMoveDS.queryWithSteps_fst, AugmentedMoveDS.queryWithSteps_snd_fst]
      exact hmq.2.1,
    by
      rw [AugmentedMoveDS.queryWithSteps_fst, AugmentedMoveDS.queryWithSteps_snd_fst]
      exact hmq.2.2,
    by
      rw [AugmentedMoveDS.queryWithSteps_extra, AugmentedMoveDS.evalExtra_eq]
      exact hplcp.symm,
    hsteps⟩

end PLCPBelow

/-! ## Section 3.1.2: `LF` Move Data Structure and `OptBWTRL` (`main.tex:246-256`) -/

section OptBWTRLSection

variable {α : Type*} [LinearOrder α]

/-- Starting position `l_x` of the `x`-th run in `bwtLast T`. -/
def runHeadVal (T : List α) (x : Fin (numRuns T)) : ℕ :=
  (runHeads (bwtLast T))[x.1]'(by rw [← numRuns_eq_length_runHeads]; exact x.2)

/-- Exclusive end `l_{x+1}` of the `x`-th run in `bwtLast T` (with `l_r = n`). -/
def runHeadEnd (T : List α) (x : Fin (numRuns T)) : ℕ :=
  if h : x.1 + 1 < numRuns T then runHeadVal T ⟨x.1 + 1, h⟩ else T.length

theorem runHeadVal_strictMono (T : List α) : StrictMono (runHeadVal T) :=
  fun a b hab => List.pairwise_iff_getElem.mp (pairwise_runHeads (bwtLast T)) a.1 b.1
    (by rw [← numRuns_eq_length_runHeads]; exact a.2)
    (by rw [← numRuns_eq_length_runHeads]; exact b.2) hab

theorem runHeadVal_lt (T : List α) (x : Fin (numRuns T)) : runHeadVal T x < T.length := by
  have hmem : runHeadVal T x ∈ runHeads (bwtLast T) := List.getElem_mem _
  simpa only [length_bwtLast] using ((mem_runHeads_iff (bwtLast T)).mp hmem).1

theorem runHeadVal_zero {T : List α} (hT : IsSentinelTerminated T) :
    runHeadVal T ⟨0, numRuns_pos hT⟩ = 0 := by
  have hmem : 0 ∈ runHeads (bwtLast T) :=
    (mem_runHeads_iff _).mpr ⟨by rw [length_bwtLast]; exact hT.pos_length, Or.inl rfl⟩
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  have hidx' : idx < numRuns T := by rwa [numRuns_eq_length_runHeads]
  have hle : runHeadVal T ⟨0, numRuns_pos hT⟩ ≤ runHeadVal T ⟨idx, hidx'⟩ :=
    (runHeadVal_strictMono T).monotone (Nat.zero_le idx)
  change runHeadVal T ⟨0, numRuns_pos hT⟩ ≤ (runHeads (bwtLast T))[idx]'hidx at hle
  omega

/-- Every position in a BWT run `[l_x, l_{x+1})` carries the same character as `l_x`. -/
theorem bwtLast_eq_on_run {T : List α} {x : Fin (numRuns T)} {r : ℕ}
    (h1 : runHeadVal T x ≤ r) (h2 : r < runHeadEnd T x) :
    (bwtLast T)[r]'(by
      rw [length_bwtLast]
      have : runHeadEnd T x ≤ T.length := by
        rw [runHeadEnd]; split_ifs with h
        · exact le_of_lt (runHeadVal_lt T ⟨x.1 + 1, h⟩)
        · exact le_rfl
      omega) =
      (bwtLast T)[runHeadVal T x]'(by rw [length_bwtLast]; exact runHeadVal_lt T x) := by
  have hend : runHeadEnd T x ≤ T.length := by
    rw [runHeadEnd]; split_ifs with h
    · exact le_of_lt (runHeadVal_lt T ⟨x.1 + 1, h⟩)
    · exact le_rfl
  have hstep : ∀ t (ht : runHeadVal T x + t < runHeadEnd T x),
      (bwtLast T)[runHeadVal T x + t]'(by rw [length_bwtLast]; omega) =
        (bwtLast T)[runHeadVal T x]'(by rw [length_bwtLast]; exact runHeadVal_lt T x) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hnot : runHeadVal T x + (t + 1) ∉ runHeads (bwtLast T) := by
        intro hmem
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
        have hidx' : idx < numRuns T := by rwa [numRuns_eq_length_runHeads]
        have hlt_x : x < ⟨idx, hidx'⟩ := by
          by_contra hle
          have := (runHeadVal_strictMono T).monotone (not_lt.mp hle)
          change (runHeads (bwtLast T))[idx]'hidx ≤ runHeadVal T x at this
          omega
        change x.1 < idx at hlt_x
        have hx1 : x.1 + 1 < numRuns T := by omega
        have hle_next : runHeadEnd T x ≤ runHeadVal T x + (t + 1) := by
          simp only [runHeadEnd, hx1, ↓reduceDIte]
          rw [← hget]
          exact (runHeadVal_strictMono T).monotone
            (show (⟨x.1 + 1, hx1⟩ : Fin (numRuns T)) ≤ ⟨idx, hidx'⟩ by change x.1 + 1 ≤ idx; omega)
        omega
      obtain ⟨_, heq⟩ := bwtLast_pred_eq_of_not_mem_runHeads (by omega) hnot
      have hprev := ih (by omega)
      have hsub : runHeadVal T x + (t + 1) - 1 = runHeadVal T x + t := by omega
      simp only [hsub] at heq
      exact heq.symm.trans hprev
  have h := hstep (r - runHeadVal T x) (by omega)
  simpa only [Nat.add_sub_cancel' h1] using h

/-- On each BWT run `[l_x, l_{x+1})`, `LF` increases by `+1`. -/
theorem lfMap_eq_add_on_run {T : List α} {x : Fin (numRuns T)} {r : ℕ}
    (h1 : runHeadVal T x ≤ r) (h2 : r < runHeadEnd T x) :
    lfMap (bwtLast T) r = lfMap (bwtLast T) (runHeadVal T x) + (r - runHeadVal T x) := by
  have hend : runHeadEnd T x ≤ T.length := by
    rw [runHeadEnd]; split_ifs with h
    · exact le_of_lt (runHeadVal_lt T ⟨x.1 + 1, h⟩)
    · exact le_rfl
  have hstep : ∀ t, runHeadVal T x + t < runHeadEnd T x →
      lfMap (bwtLast T) (runHeadVal T x + t) = lfMap (bwtLast T) (runHeadVal T x) + t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have heq1 := bwtLast_eq_on_run (x := x) (r := runHeadVal T x + t) (by omega) (by omega)
      have heq2 := bwtLast_eq_on_run (x := x) (r := runHeadVal T x + (t + 1)) (by omega) ht
      have hsucc := lfMap_succ_of_same_char (bwtLast T) (r := runHeadVal T x + t)
        (by rw [length_bwtLast]; omega) (heq1.trans heq2.symm)
      rw [show runHeadVal T x + (t + 1) = (runHeadVal T x + t) + 1 by omega, hsucc, ih (by omega)]
      omega
  have h := hstep (r - runHeadVal T x) (by omega)
  rwa [Nat.add_sub_cancel' h1] at h

/-- Disjoint interval sequence `I_{LF}` of size `r = numRuns T` representing `LF`. -/
noncomputable def lfIntervalSeq (T : List α) (hT : IsSentinelTerminated T) :
    DisjointIntervalSeq T.length :=
  disjointIntervalSeqOfPiecewiseAdd (numRuns_pos hT) (runHeadVal T) (runHeadVal_zero hT)
    (runHeadVal_strictMono T) (runHeadVal_lt T) (lfMap (bwtLast T))
    (fun _ hi => lfMap_bwtLast_lt' hT hi)
    (fun _ hi _ hj h => by
      have hne : T ≠ [] := List.ne_nil_of_length_pos hT.pos_length
      exact lfMap_bwtLast_injOn T (by rwa [length_bwtMatrix hne]) (by rwa [length_bwtMatrix hne]) h)
    (fun _ _ h1 h2 => lfMap_eq_add_on_run h1 h2)

theorem lfIntervalSeq_k {T : List α} (hT : IsSentinelTerminated T) :
    (lfIntervalSeq T hT).k = numRuns T := by rfl

theorem lfIntervalSeq_p {T : List α} (hT : IsSentinelTerminated T)
    (x : Fin (lfIntervalSeq T hT).k) :
    (lfIntervalSeq T hT).p x =
      runHeadVal T ⟨x.1, by rw [← lfIntervalSeq_k hT]; exact x.2⟩ := by rfl

theorem lfIntervalSeq_pEnd {T : List α} (hT : IsSentinelTerminated T)
    (x : Fin (lfIntervalSeq T hT).k) :
    (lfIntervalSeq T hT).pEnd x =
      runHeadEnd T ⟨x.1, by rw [← lfIntervalSeq_k hT]; exact x.2⟩ :=
  disjointIntervalSeqOfPiecewiseAdd_pEnd (numRuns_pos hT) (runHeadVal T) (runHeadVal_zero hT)
    (runHeadVal_strictMono T) (runHeadVal_lt T) (lfMap (bwtLast T))
    (fun _ hi => lfMap_bwtLast_lt' hT hi)
    (fun _ hi _ hj h => by
      have hne : T ≠ [] := List.ne_nil_of_length_pos hT.pos_length
      exact lfMap_bwtLast_injOn T (by rwa [length_bwtMatrix hne]) (by rwa [length_bwtMatrix hne]) h)
    (fun _ _ h1 h2 => lfMap_eq_add_on_run h1 h2) x

theorem lfIntervalSeq_represents {T : List α} (hT : IsSentinelTerminated T) :
    (lfIntervalSeq T hT).Represents (lfMap (bwtLast T)) :=
  disjointIntervalSeqOfPiecewiseAdd_represents (numRuns_pos hT) (runHeadVal T) (runHeadVal_zero hT)
    (runHeadVal_strictMono T) (runHeadVal_lt T) (lfMap (bwtLast T))
    (fun _ hi => lfMap_bwtLast_lt' hT hi)
    (fun _ hi _ hj h => by
      have hne : T ≠ [] := List.ne_nil_of_length_pos hT.pos_length
      exact lfMap_bwtLast_injOn T (by rwa [length_bwtMatrix hne]) (by rwa [length_bwtMatrix hne]) h)
    (fun _ _ h1 h2 => lfMap_eq_add_on_run h1 h2)

end OptBWTRLSection

end Papers.arxiv_2505_15698
