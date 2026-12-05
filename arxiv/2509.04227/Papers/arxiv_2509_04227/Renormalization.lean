module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.CountableHoleShift

/-!
# Symbolic Renormalization for Binary Open-Hole Subshifts

This module establishes the recursive cut-points, approximating substitutions, and symbolic
dichotomy in the non-overlapping shift regime of Lu, Steiner, and Zou
(`arXiv:2509.04227`).

## Main declarations

* `flipSubst`: bit-complement dual of an order-preserving binary substitution.
* `renormIdx`, `renormSplit`, `renormSubst`, `nontogether_renorm_dichotomy`: recursive cut-points,
  approximating substitutions, and symbolic dichotomy for .

## Source correspondence

* `uniquehd.tex` (`arXiv:2509.04227`):
  - , ,  (lines 747--814): `renormIdx`,
    `renormSplit`, `renormSubst`, `nontogether_renorm_dichotomy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function PiNat Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2509_04227

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem fin2_zero_le (i : Fin 2) : 0 ≤ i := by
  fin_cases i <;> decide

private theorem fin2_lt_iff {i j : Fin 2} : i < j ↔ i = 0 ∧ j = 1 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem toLex_lt_toLex_iff {x y : ℕ → Fin 2} :
    toLex x < toLex y ↔ ∃ k : ℕ, (∀ j < k, x j = y j) ∧ x k < y k :=
  Iff.rfl

/-! ### 2. Recursive cut-points and approximating substitutions (`p:nontogether`) -/

/-- Dual binary order-preserving substitution $\overline{\varphi}$ defined by
$\overline{\varphi}(0) = \overline{\varphi(1)}$ and
$\overline{\varphi}(1) = \overline{\varphi(0)}$. -/
def flipSubst (φ : BinSubst) : BinSubst where
  w0 := φ.w1.map flipBit
  w1 := φ.w0.map flipBit
  hw0 := by obtain ⟨t, ht⟩ := φ.hw1; exact ⟨t.map flipBit, by simp [ht]⟩
  hw1 := by obtain ⟨t, ht⟩ := φ.hw0; exact ⟨t.map flipBit, by simp [ht]⟩

theorem flipSubst_def (φ : BinSubst) :
    flipSubst φ = ⟨φ.w1.map flipBit, φ.w0.map flipBit,
      by obtain ⟨t, ht⟩ := φ.hw1; exact ⟨t.map flipBit, by simp [ht]⟩,
      by obtain ⟨t, ht⟩ := φ.hw0; exact ⟨t.map flipBit, by simp [ht]⟩⟩ := rfl

@[simp, grind =]
theorem flipSubst_w0 (φ : BinSubst) : (flipSubst φ).w0 = φ.w1.map flipBit := rfl

@[simp, grind =]
theorem flipSubst_w1 (φ : BinSubst) : (flipSubst φ).w1 = φ.w0.map flipBit := rfl

@[simp]
theorem flipSubst_word (φ : BinSubst) (i : Fin 2) :
    (flipSubst φ).word i = (φ.word (flipBit i)).map flipBit := by
  fin_cases i <;> rfl

@[simp]
theorem flipSubst_evalWord (φ : BinSubst) (u : List (Fin 2)) :
    (flipSubst φ).evalWord u = (φ.evalWord (u.map flipBit)).map flipBit := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]

@[simp]
theorem evalSeq_flipSubst (φ : BinSubst) (x : ℕ → Fin 2) :
    (flipSubst φ).evalSeq x = flipSeq (φ.evalSeq (flipSeq x)) := by
  ext1 n
  have hn1 : n < ((flipSubst φ).evalWord (prefixList x (n + 1))).length :=
    (flipSubst φ).lt_length_evalWord_prefixList_succ x n
  have hn2 : n < (φ.evalWord (prefixList (flipSeq x) (n + 1))).length :=
    φ.lt_length_evalWord_prefixList_succ (flipSeq x) n
  rw [(flipSubst φ).evalSeq_eq_getElem_evalWord x hn1, flipSeq_apply,
    φ.evalSeq_eq_getElem_evalWord (flipSeq x) hn2]
  simp [prefixList_map_flipBit]

/-- Recursive renormalization cut-point sequence $(n_k)_{k \ge 0}$ with $n_0 = 1$ and $n_{k+1}$
minimal above $n_k$ satisfying `b (n_{k+1} - n_k) < a n_{k+1}` (defaulting to `n_k + 1` when no
such index exists). -/
def renormIdx (a b : ℕ → Fin 2) (k : ℕ) : ℕ :=
  Nat.rec 1 (fun _ n ↦ by
    classical
    exact if h : ∃ r, n < r ∧ b (r - n) < a r then Nat.find h else n + 1) k

theorem renormIdx_def (a b : ℕ → Fin 2) (k : ℕ) :
    renormIdx a b k =
      Nat.rec 1 (fun _ n ↦ by
        classical
        exact if h : ∃ r, n < r ∧ b (r - n) < a r then Nat.find h else n + 1) k := rfl

@[simp, grind =]
theorem renormIdx_zero (a b : ℕ → Fin 2) : renormIdx a b 0 = 1 := rfl

theorem renormIdx_succ (a b : ℕ → Fin 2) (k : ℕ) :
    renormIdx a b (k + 1) =
      by
        classical
        let n := renormIdx a b k
        exact if h : ∃ r, n < r ∧ b (r - n) < a r then Nat.find h else n + 1 := rfl

private theorem renormIdx_step {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k : ℕ} (hn1 : 1 ≤ renormIdx a b k)
    (han : a (renormIdx a b k) = 1) :
    renormIdx a b k < renormIdx a b (k + 1) ∧
      a (renormIdx a b (k + 1)) = 1 ∧
      b (renormIdx a b (k + 1) - renormIdx a b k) = 0 ∧
      ∀ r, renormIdx a b k ≤ r → r < renormIdx a b (k + 1) → a r = b (r - renormIdx a b k) := by
  set n := renormIdx a b k
  rw [mem_admissiblePairs_iff] at hW
  rcases hW with ⟨ha0, hb0, ha_mem, _⟩
  have hb_le : toLex b ≤ toLex (shift n a) :=
    ((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).2 n han
  have hb_lt : toLex b < toLex (shift n a) :=
    lt_of_le_of_ne hb_le (hsh_a n hn1).symm
  rw [toLex_lt_toLex_iff] at hb_lt
  rcases hb_lt with ⟨d, hd_pre, hd_lt⟩
  have hd_pos : 1 ≤ d := by
    rcases eq_or_ne d 0 with rfl | hd0
    · rw [hb0, shift_apply, add_zero, han] at hd_lt
      exact (lt_irrefl _ hd_lt).elim
    · omega
  have hex : ∃ r, n < r ∧ b (r - n) < a r :=
    ⟨n + d, by omega, by simpa [Nat.add_sub_cancel_left] using hd_lt⟩
  classical
  have hdef : renormIdx a b (k + 1) = Nat.find hex := by
    rw [renormIdx_succ]
    dsimp only
    split_ifs with h
    · rfl
    · exact (h hex).elim
  have hspec := Nat.find_spec hex
  have hle_nd : Nat.find hex ≤ n + d := Nat.find_min' hex ⟨by omega, by
    simpa [Nat.add_sub_cancel_left] using hd_lt⟩
  have heq_nd : Nat.find hex = n + d := by
    refine le_antisymm hle_nd ?_
    by_contra! hlt
    have hpre_eq := hd_pre (Nat.find hex - n) (by omega)
    rw [shift_apply, Nat.add_sub_of_le hspec.1.le] at hpre_eq
    exact (hpre_eq ▸ hspec.2).false
  rw [hdef, heq_nd]
  have hbd_lt : b d < a (n + d) := by simpa using hd_lt
  obtain ⟨hbd0, hand1⟩ := fin2_lt_iff.mp hbd_lt
  refine ⟨by omega, hand1, by simpa [Nat.add_sub_cancel_left] using hbd0, fun r hr1 hr2 ↦ ?_⟩
  have h1 := hd_pre (r - n) (by omega)
  rw [shift_apply, Nat.add_sub_of_le hr1] at h1
  exact h1.symm

/-- Basic step properties of `renormIdx`: strict growth, digit `1` at every cut-point, digit `0` at
`b (n_{k+1} - n_k)`, and prefix matching with `b` between consecutive cut-points. -/
theorem renormIdx_lt_succ {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ m ≥ 1, shift m a ≠ b) (k : ℕ) :
    renormIdx a b k < renormIdx a b (k + 1) ∧
      a (renormIdx a b k) = 1 ∧
      b (renormIdx a b (k + 1) - renormIdx a b k) = 0 ∧
      ∀ r, renormIdx a b k ≤ r → r < renormIdx a b (k + 1) → a r = b (r - renormIdx a b k) := by
  have hbase : ∀ m : ℕ, 1 ≤ renormIdx a b m ∧ a (renormIdx a b m) = 1 := by
    intro m
    induction m with
    | zero => exact ⟨le_rfl, ha1⟩
    | succ m ih =>
      have hp := renormIdx_step hW hsh_a ih.1 ih.2
      exact ⟨by omega, hp.2.1⟩
  have hm := hbase k
  have hp := renormIdx_step hW hsh_a hm.1 hm.2
  exact ⟨hp.1, hm.2, hp.2.2.1, hp.2.2.2⟩

theorem renormIdx_strictMono {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ m ≥ 1, shift m a ≠ b) : StrictMono (renormIdx a b) :=
  strictMono_nat_of_lt_succ fun k ↦ (renormIdx_lt_succ hW ha1 hsh_a k).1

theorem add_one_le_renormIdx {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ m ≥ 1, shift m a ≠ b) (k : ℕ) : k + 1 ≤ renormIdx a b k := by
  induction k with
  | zero => simp
  | succ k ih => have := (renormIdx_lt_succ hW ha1 hsh_a k).1; omega

theorem apply_renormIdx_eq_one {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ m ≥ 1, shift m a ≠ b) (k : ℕ) : a (renormIdx a b k) = 1 :=
  (renormIdx_lt_succ hW ha1 hsh_a k).2.1

private theorem exists_lt_le_renormIdx_sub {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {j i : ℕ}
    (hji : renormIdx a b j ≤ i) (hilt : i < renormIdx a b (j + 1)) (hai : a i = 1) :
    ∃ t ≤ renormIdx a b (j + 1) - i, (∀ s < t, b s = a (i + s)) ∧ b t < a (i + t) := by
  have hstep := renormIdx_lt_succ hW ha1 hsh_a j
  obtain ⟨ha0, hb0, _, hb_mem⟩ := mem_admissiblePairs_iff.mp hW
  let d := renormIdx a b (j + 1) - i
  have hbi1 : b (i - renormIdx a b j) = 1 := (hstep.2.2.2 i hji hilt).symm.trans hai
  have hb_le_sh : toLex b ≤ toLex (shift (i - renormIdx a b j) b) :=
    ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb_mem).2 _ hbi1
  have hsh_lt_z : toLex (shift (i - renormIdx a b j) b) <
      toLex (prependWord (prefixList (shift i a) (d + 1)) zeroSeq) := by
    refine toLex_lt_of_prefix_eq (k := d) (fun s hs ↦ ?_) ?_
    · rw [prependWord_apply_of_lt (by simp; omega), getElem_prefixList, shift_apply, shift_apply,
        show i - renormIdx a b j + s = i + s - renormIdx a b j by omega,
        hstep.2.2.2 (i + s) (by omega) (by omega)]
    · rw [prependWord_apply_of_lt (by simp), getElem_prefixList, shift_apply, shift_apply,
        show i - renormIdx a b j + d = renormIdx a b (j + 1) - renormIdx a b j by omega,
        hstep.2.2.1, show i + d = renormIdx a b (j + 1) by omega,
        apply_renormIdx_eq_one hW ha1 hsh_a (j + 1)]; decide
  obtain ⟨t, ht_pre, ht_lt⟩ := toLex_lt_toLex_iff.mp (hb_le_sh.trans_lt hsh_lt_z)
  have ht_le : t ≤ d := by
    by_contra! hgt
    rw [prependWord_apply_of_le (by simp; omega), zeroSeq_apply] at ht_lt
    exact (not_lt_of_ge (fin2_zero_le _) ht_lt).elim
  exact ⟨t, ht_le, fun s hs ↦ by
    simpa [prependWord_apply_of_lt (show s < (prefixList (shift i a) (d + 1)).length by
      simp; omega)] using ht_pre s hs, by
    simpa [prependWord_apply_of_lt (show t < (prefixList (shift i a) (d + 1)).length by
      simp; omega)] using ht_lt⟩

private theorem shift_length_periodicWord_append (u v : List (Fin 2)) :
    shift u.length (periodicWord (u ++ v)) = periodicWord (v ++ u) := by
  rcases eq_or_ne (v ++ u) [] with hvu | hvu
  · simp [(List.append_eq_nil_iff.mp hvu).2, (List.append_eq_nil_iff.mp hvu).1]
  · symm
    rw [periodicWord_eq_iff_prependWord_eq hvu]
    have hp : prefixList (periodicWord (u ++ v)) u.length = u :=
      List.ext_getElem (by simp) fun i _ hi2 ↦ by
        rw [getElem_prefixList, periodicWord_apply_of_lt (by simp; omega),
          List.getElem_append_left hi2]
    have htail : prependWord u (shift u.length (periodicWord (u ++ v))) =
        periodicWord (u ++ v) := by
      have hps := prependWord_prefixList_shift (periodicWord (u ++ v)) u.length
      rwa [hp] at hps
    have h1 : prependWord u (prependWord (v ++ u) (shift u.length (periodicWord (u ++ v)))) =
        prependWord u (shift u.length (periodicWord (u ++ v))) := by
      rw [← prependWord_append, ← List.append_assoc, prependWord_append, htail,
        prependWord_periodicWord]
    simpa only [shift_length_prependWord] using congrArg (shift u.length) h1

private theorem shift_periodicWord_prefixList (a : ℕ → Fin 2) {n i : ℕ} (hi : i ≤ n) :
    shift i (periodicWord (prefixList a n)) =
      periodicWord (prefixList (shift i a) (n - i) ++ prefixList a i) := by
  rw [show prefixList a n = prefixList a i ++ prefixList (shift i a) (n - i) by
    simpa [Nat.add_sub_of_le hi] using prefixList_add a i (n - i)]
  conv_lhs => arg 1; rw [← length_prefixList a i]
  exact shift_length_periodicWord_append _ _

theorem prefixList_exists_cons {x : ℕ → Fin 2} {n : ℕ} (hn : 1 ≤ n) :
    ∃ t, prefixList x n = x 0 :: t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨prefixList (shift 1 x) d, ?_⟩
  have h1 := prefixList_add x 1 d
  rwa [show prefixList x 1 = [x 0] by simp [prefixList_succ], List.singleton_append] at h1

/-- Optimal split index $m_k \in \{1, \dots, n_k - 1\}$ minimizing the rotated periodic sequence
`(a_{i+1} \cdots a_{n_k} a_1 \cdots a_i)^\infty` among indices with `a i = 1` (defaulting to `1`
if the candidate set is empty). -/
def renormSplit (a b : ℕ → Fin 2) (k : ℕ) : ℕ := by
  classical
  let S := (Finset.Ico 1 (renormIdx a b k)).filter fun i ↦ a i = 1
  exact if h : ∃ m ∈ S, ∀ i ∈ S,
      toLex (periodicWord (prefixList (shift m a) (renormIdx a b k - m) ++ prefixList a m)) ≤
        toLex (periodicWord (prefixList (shift i a) (renormIdx a b k - i) ++ prefixList a i))
    then Nat.find h else 1

theorem renormSplit_def (a b : ℕ → Fin 2) (k : ℕ) :
    renormSplit a b k = by
      classical
      let S := (Finset.Ico 1 (renormIdx a b k)).filter fun i ↦ a i = 1
      exact if h : ∃ m ∈ S, ∀ i ∈ S,
          toLex (periodicWord (prefixList (shift m a) (renormIdx a b k - m) ++ prefixList a m)) ≤
            toLex (periodicWord (prefixList (shift i a) (renormIdx a b k - i) ++ prefixList a i))
        then Nat.find h else 1 := rfl

private theorem renormSplit_spec {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ renormSplit a b k ∧ renormSplit a b k < renormIdx a b k ∧ a (renormSplit a b k) = 1 ∧
      ∀ i, 1 ≤ i → i < renormIdx a b k → a i = 1 →
        toLex (periodicWord (prefixList (shift (renormSplit a b k) a)
            (renormIdx a b k - renormSplit a b k) ++ prefixList a (renormSplit a b k))) ≤
          toLex (periodicWord
            (prefixList (shift i a) (renormIdx a b k - i) ++ prefixList a i)) := by
  classical
  have hnk2 : 2 ≤ renormIdx a b k := by have := add_one_le_renormIdx hW ha1 hsh_a k; omega
  let S := (Finset.Ico 1 (renormIdx a b k)).filter fun i ↦ a i = 1
  have hex : ∃ m ∈ S, ∀ i ∈ S,
      toLex (periodicWord (prefixList (shift m a) (renormIdx a b k - m) ++ prefixList a m)) ≤
        toLex (periodicWord (prefixList (shift i a) (renormIdx a b k - i) ++ prefixList a i)) :=
    S.exists_min_image
      (fun i ↦ toLex (periodicWord
        (prefixList (shift i a) (renormIdx a b k - i) ++ prefixList a i)))
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hnk2⟩, ha1⟩⟩
  have hdef : renormSplit a b k = Nat.find hex := by
    rw [renormSplit_def]; dsimp only; split_ifs with h
    · rfl
    · exact (h hex).elim
  obtain ⟨hmS, hm_min⟩ := Nat.find_spec hex
  rw [Finset.mem_filter, Finset.mem_Ico] at hmS
  rw [hdef]
  exact ⟨hmS.1.1, hmS.1.2, hmS.2, fun i hi1 hi2 hai ↦
    hm_min i (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, hi2⟩, hai⟩)⟩

/-- Approximating binary substitution $\varphi_k$ for $k \ge 1$ with
$\varphi_k(0) = a_0 \cdots a_{m_k - 1}$ and $\varphi_k(1) = a_{m_k} \cdots a_{n_k - 1}$
(defaulting to `BinSubst.id` when the endpoint/split guards do not hold). -/
def renormSubst (a b : ℕ → Fin 2) (k : ℕ) : BinSubst := by
  classical
  exact if h : a 0 = 0 ∧ 1 ≤ renormSplit a b k ∧ renormSplit a b k < renormIdx a b k ∧
      a (renormSplit a b k) = 1 then
    { w0 := prefixList a (renormSplit a b k)
      w1 := prefixList (shift (renormSplit a b k) a) (renormIdx a b k - renormSplit a b k)
      hw0 := h.1 ▸ prefixList_exists_cons h.2.1
      hw1 := (show shift (renormSplit a b k) a 0 = 1 by simp [h.2.2.2]) ▸
        prefixList_exists_cons (by omega) }
  else BinSubst.id

theorem renormSubst_def (a b : ℕ → Fin 2) (k : ℕ) :
    renormSubst a b k = by
      classical
      exact if h : a 0 = 0 ∧ 1 ≤ renormSplit a b k ∧ renormSplit a b k < renormIdx a b k ∧
          a (renormSplit a b k) = 1 then
        ⟨prefixList a (renormSplit a b k),
          prefixList (shift (renormSplit a b k) a) (renormIdx a b k - renormSplit a b k),
          h.1 ▸ prefixList_exists_cons h.2.1,
          (show shift (renormSplit a b k) a 0 = 1 by simp [h.2.2.2]) ▸
            prefixList_exists_cons (by omega)⟩
      else BinSubst.id := rfl

theorem renormSubst_w0 {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    (renormSubst a b k).w0 = prefixList a (renormSplit a b k) := by
  classical
  have hs := renormSplit_spec hW ha1 hsh_a hk
  have ha0 : a 0 = 0 := (mem_admissiblePairs_iff.mp hW).1
  rw [renormSubst_def]; split_ifs
  · rfl
  · exfalso; tauto

theorem renormSubst_w1 {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    (renormSubst a b k).w1 =
      prefixList (shift (renormSplit a b k) a) (renormIdx a b k - renormSplit a b k) := by
  classical
  have hs := renormSplit_spec hW ha1 hsh_a hk
  have ha0 : a 0 = 0 := (mem_admissiblePairs_iff.mp hW).1
  rw [renormSubst_def]; split_ifs
  · rfl
  · exfalso; tauto

theorem renormSubst_evalWord_01 {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    (renormSubst a b k).evalWord [0, 1] = prefixList a (renormIdx a b k) := by
  have hs := renormSplit_spec hW ha1 hsh_a hk
  simp only [BinSubst.evalWord_cons, BinSubst.evalWord_nil, List.append_nil, BinSubst.word_zero,
    BinSubst.word_one, renormSubst_w0 hW ha1 hsh_a hk, renormSubst_w1 hW ha1 hsh_a hk]
  simpa [Nat.add_sub_of_le hs.2.1.le] using
    (prefixList_add a (renormSplit a b k) (renormIdx a b k - renormSplit a b k)).symm

theorem renormSubst_evalWord_10 {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    (renormSubst a b k).evalWord [1, 0] =
      prefixList (shift (renormSplit a b k) a) (renormIdx a b k - renormSplit a b k) ++
        prefixList a (renormSplit a b k) := by
  simp [BinSubst.evalWord_cons, BinSubst.evalWord_nil, renormSubst_w0 hW ha1 hsh_a hk,
    renormSubst_w1 hW ha1 hsh_a hk]

private theorem rot_length {a : ℕ → Fin 2} {n i : ℕ} (hi : i ≤ n) :
    (prefixList (shift i a) (n - i) ++ prefixList a i).length = n := by simp; omega

private theorem rot_get_left {a : ℕ → Fin 2} {n i s : ℕ} (hi : i ≤ n) (hs : s < n - i) :
    (prefixList (shift i a) (n - i) ++ prefixList a i)[s]'(by rw [rot_length hi]; omega) =
      a (i + s) := by
  rw [List.getElem_append_left (by simpa using hs), getElem_prefixList, shift_apply]

private theorem rot_get_right {a : ℕ → Fin 2} {n i s : ℕ} (hi : i ≤ n) (hs1 : n - i ≤ s)
    (hs2 : s < n) :
    (prefixList (shift i a) (n - i) ++ prefixList a i)[s]'(by rw [rot_length hi]; exact hs2) =
      a (s - (n - i)) := by
  rw [List.getElem_append_right (by simpa using hs1)]; simp

/-- For every $k \ge 1$, the periodic pair
$(\varphi_k((01)^\infty), \varphi_k((10)^\infty))$ belongs to `admissiblePairs`. -/
theorem renormSubst_mem_admissiblePairs {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    ((renormSubst a b k).evalSeq (periodicWord [0, 1]),
      (renormSubst a b k).evalSeq (periodicWord [1, 0])) ∈ admissiblePairs := by
  have hs := renormSplit_spec hW ha1 hsh_a hk
  have hank1 : a (renormIdx a b k) = 1 := apply_renormIdx_eq_one hW ha1 hsh_a k
  obtain ⟨ha0, hb0, ha_mem, _⟩ := mem_admissiblePairs_iff.mp hW
  set nk := renormIdx a b k
  set mk := renormSplit a b k
  have hA : (renormSubst a b k).evalSeq (periodicWord [0, 1]) = periodicWord (prefixList a nk) := by
    rw [(renormSubst a b k).evalSeq_periodicWord (by simp), renormSubst_evalWord_01 hW ha1 hsh_a hk]
  have hB : (renormSubst a b k).evalSeq (periodicWord [1, 0]) =
      periodicWord (prefixList (shift mk a) (nk - mk) ++ prefixList a mk) := by
    rw [(renormSubst a b k).evalSeq_periodicWord (by simp), renormSubst_evalWord_10 hW ha1 hsh_a hk]
  have hA0 : (renormSubst a b k).evalSeq (periodicWord [0, 1]) 0 = 0 := by
    rw [(renormSubst a b k).evalSeq_zero, periodicWord_apply_of_lt (by simp)]; rfl
  have hB0 : (renormSubst a b k).evalSeq (periodicWord [1, 0]) 0 = 1 := by
    rw [(renormSubst a b k).evalSeq_zero, periodicWord_apply_of_lt (by simp)]; rfl
  have hA_mem : (renormSubst a b k).evalSeq (periodicWord [0, 1]) ∈
      holeShift ((renormSubst a b k).evalSeq (periodicWord [0, 1]))
        ((renormSubst a b k).evalSeq (periodicWord [1, 0])) := by
    rw [mem_holeShift_iff_le_or_le, hA, hB]
    intro r
    set i := r % nk
    have hi_lt : i < nk := Nat.mod_lt r (by omega)
    have hsh_eq : shift r (periodicWord (prefixList a nk)) =
        periodicWord (prefixList (shift i a) (nk - i) ++ prefixList a i) := by
      have hmul : shift (r / nk * nk) (periodicWord (prefixList a nk)) =
          periodicWord (prefixList a nk) := by
        simpa [length_prefixList a nk] using
          shift_mul_length_periodicWord (prefixList a nk) (r / nk)
      conv_lhs => rw [← Nat.div_add_mod' r nk, shift_add, hmul]
      exact shift_periodicWord_prefixList a hi_lt.le
    rw [hsh_eq]
    rcases eq_or_ne i 0 with hi0 | hi0
    · left; rw [hi0, Nat.sub_zero, shift_zero, prefixList_zero, List.append_nil]
    · rcases fin2_eq_zero_or_one (a i) with hai0 | hai1
      · left
        have hsha_le : toLex (shift i a) ≤ toLex a :=
          ((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).1 i hai0
        suffices toLex (periodicWord (prefixList (shift i a) (nk - i) ++ prefixList a i)) <
            toLex (periodicWord (prefixList a nk)) from this.le
        by_cases hpre_eq : ∀ s ≤ nk - i, shift i a s = a s
        · refine toLex_lt_of_prefix_eq (k := nk - i) (fun s hs_lt ↦ ?_) ?_
          · rw [periodicWord_apply_of_lt (by rw [rot_length hi_lt.le]; omega),
              periodicWord_apply_of_lt (by simp; omega), getElem_prefixList,
              rot_get_left hi_lt.le hs_lt]
            exact hpre_eq s hs_lt.le
          · rw [periodicWord_apply_of_lt (by rw [rot_length hi_lt.le]; omega),
              periodicWord_apply_of_lt (by simp; omega), getElem_prefixList,
              rot_get_right hi_lt.le le_rfl (by omega), Nat.sub_self, ha0]
            have h1 := hpre_eq (nk - i) le_rfl
            rw [shift_apply, Nat.add_sub_of_le hi_lt.le, hank1] at h1
            rw [← h1]; decide
        · push Not at hpre_eq
          classical
          let s₀ := Nat.find hpre_eq
          have hs₀_spec := Nat.find_spec hpre_eq
          have hs₀_le : s₀ ≤ nk - i := hs₀_spec.1
          have hs₀_pre : ∀ s < s₀, shift i a s = a s := fun s hs_lt ↦ by
            by_contra hne; exact Nat.find_min hpre_eq hs_lt ⟨hs_lt.le.trans hs₀_le, hne⟩
          have hs₀_lt : shift i a s₀ < a s₀ :=
            lt_of_le_of_ne (Pi.apply_le_of_toLex hsha_le hs₀_pre) hs₀_spec.2
          refine toLex_lt_of_prefix_eq (k := s₀) (fun s hs_lt ↦ ?_) ?_
          · rw [periodicWord_apply_of_lt (by rw [rot_length hi_lt.le]; omega),
              periodicWord_apply_of_lt (by simp; omega), getElem_prefixList,
              rot_get_left hi_lt.le (by omega)]
            exact hs₀_pre s hs_lt
          · rw [periodicWord_apply_of_lt (by rw [rot_length hi_lt.le]; omega),
              periodicWord_apply_of_lt (by simp; omega), getElem_prefixList]
            rcases lt_or_eq_of_le hs₀_le with hs₀_lt' | _
            · rw [rot_get_left hi_lt.le hs₀_lt']; simpa [shift_apply] using hs₀_lt
            · rw [rot_get_right hi_lt.le (by omega) (by omega), show s₀ - (nk - i) = 0 by omega,
                ha0, (fin2_lt_iff.mp hs₀_lt).2]; decide
      · exact .inr (hs.2.2.2 i (by omega) hi_lt hai1)
  have hB_mem : (renormSubst a b k).evalSeq (periodicWord [1, 0]) ∈
      holeShift ((renormSubst a b k).evalSeq (periodicWord [0, 1]))
        ((renormSubst a b k).evalSeq (periodicWord [1, 0])) := by
    have hsh : shift mk ((renormSubst a b k).evalSeq (periodicWord [0, 1])) =
        (renormSubst a b k).evalSeq (periodicWord [1, 0]) := by
      rw [hA, hB]; exact shift_periodicWord_prefixList a hs.2.1.le
    have hm := mapsTo_shift_holeShift ((renormSubst a b k).evalSeq (periodicWord [0, 1]))
      ((renormSubst a b k).evalSeq (periodicWord [1, 0])) mk hA_mem
    rwa [hsh] at hm
  exact mem_admissiblePairs_iff.mpr ⟨hA0, hB0, hA_mem, hB_mem⟩

/-- Every optimal split index $m_k$ ($k \ge 1$) equals a prior cut-point $n_j$ with $j < k$. -/
theorem exists_lt_renormSplit_eq_renormIdx {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    ∃ j < k, renormSplit a b k = renormIdx a b j := by
  have hs := renormSplit_spec hW ha1 hsh_a hk
  set mk := renormSplit a b k
  set nk := renormIdx a b k
  have hex_j : ∃ j < k, renormIdx a b j ≤ mk ∧ mk < renormIdx a b (j + 1) := by
    classical
    let J := (Finset.range k).filter fun j ↦ renormIdx a b j ≤ mk
    have hJ : J.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs.1⟩⟩
    let j := J.max' hJ
    have hj_mem := Finset.max'_mem J hJ
    rw [Finset.mem_filter, Finset.mem_range] at hj_mem
    refine ⟨j, hj_mem.1, hj_mem.2, ?_⟩
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj_mem.1) with hjk | hjk
    · by_contra! hle
      have := Finset.le_max' J (j + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hle⟩)
      omega
    · rw [show j + 1 = k from hjk]; exact hs.2.1
  rcases hex_j with ⟨j, hjk, hnj_le, hmk_lt_succ⟩
  refine ⟨j, hjk, ?_⟩
  rcases eq_or_lt_of_le hnj_le with h_eq | hnj_lt
  · exact h_eq.symm
  · exfalso
    set nj := renormIdx a b j
    have hnj1 : 1 ≤ nj := by have := add_one_le_renormIdx hW ha1 hsh_a j; omega
    have hnj_lt_nk : nj < nk := hnj_lt.trans hs.2.1
    have hmin_le := hs.2.2.2 nj hnj1 hnj_lt_nk (apply_renormIdx_eq_one hW ha1 hsh_a j)
    obtain ⟨t, ht_le, ht_pre, ht_lt⟩ :=
      exists_lt_le_renormIdx_sub hW ha1 hsh_a hnj_le hmk_lt_succ hs.2.2.1
    have hstep_j := renormIdx_lt_succ hW ha1 hsh_a j
    have hanj_eq_b : ∀ s ≤ renormIdx a b (j + 1) - mk, a (nj + s) = b s := fun s _ ↦ by
      have h1 := hstep_j.2.2.2 (nj + s) (by omega) (by omega)
      rwa [show nj + s - renormIdx a b j = s from Nat.add_sub_cancel_left nj s] at h1
    have hsucc_le_nk : renormIdx a b (j + 1) ≤ nk :=
      (renormIdx_strictMono hW ha1 hsh_a).monotone (Nat.succ_le_of_lt hjk)
    suffices toLex (periodicWord (prefixList (shift nj a) (nk - nj) ++ prefixList a nj)) <
        toLex (periodicWord (prefixList (shift mk a) (nk - mk) ++ prefixList a mk)) from
      this.not_ge hmin_le
    rcases lt_or_eq_of_le (ht_le.trans (Nat.sub_le_sub_right hsucc_le_nk mk)) with ht_lt_nk | ht_eq
    · refine toLex_lt_of_prefix_eq (k := t) (fun s hs_lt ↦ ?_) ?_
      · rw [periodicWord_apply_of_lt (by rw [rot_length hnj_lt_nk.le]; omega),
          periodicWord_apply_of_lt (by rw [rot_length hs.2.1.le]; omega),
          rot_get_left hnj_lt_nk.le (by omega), rot_get_left hs.2.1.le (by omega),
          hanj_eq_b s (hs_lt.le.trans ht_le), ht_pre s hs_lt]
      · rw [periodicWord_apply_of_lt (by rw [rot_length hnj_lt_nk.le]; omega),
          periodicWord_apply_of_lt (by rw [rot_length hs.2.1.le]; omega),
          rot_get_left hnj_lt_nk.le (by omega), rot_get_left hs.2.1.le ht_lt_nk, hanj_eq_b t ht_le]
        exact ht_lt
    · obtain ⟨ha0, hb0, ha_mem, _⟩ := mem_admissiblePairs_iff.mp hW
      have ha_mid_zero : a (nj + (nk - mk)) = 0 := by
        have h1 : b (nk - mk) < a nk := by
          have h2 := ht_lt; rwa [ht_eq, Nat.add_sub_of_le hs.2.1.le] at h2
        rw [hanj_eq_b (nk - mk) (by omega), (fin2_lt_iff.mp h1).1]
      have hsh_mid_le : toLex (shift (nj + (nk - mk)) a) ≤ toLex a :=
        ((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).1 _ ha_mid_zero
      let L := mk - nj
      by_cases hpre_L : ∀ r ≤ L, shift (nj + (nk - mk)) a r = a r
      · refine toLex_lt_of_prefix_eq (k := nk - nj) (fun s hs_lt ↦ ?_) ?_
        · rw [periodicWord_apply_of_lt (by rw [rot_length hnj_lt_nk.le]; omega),
            periodicWord_apply_of_lt (by rw [rot_length hs.2.1.le]; omega)]
          rcases lt_or_ge s (nk - mk) with hs1 | hs1
          · rw [rot_get_left hnj_lt_nk.le (by omega), rot_get_left hs.2.1.le hs1,
              hanj_eq_b s (by omega), ht_pre s (by omega)]
          · rw [rot_get_left hnj_lt_nk.le hs_lt, rot_get_right hs.2.1.le hs1 (by omega)]
            have h1 := hpre_L (s - (nk - mk)) (by omega)
            rwa [shift_apply, show nj + (nk - mk) + (s - (nk - mk)) = nj + s by omega] at h1
        · rw [periodicWord_apply_of_lt (by rw [rot_length hnj_lt_nk.le]; omega),
            periodicWord_apply_of_lt (by rw [rot_length hs.2.1.le]; omega),
            rot_get_right hnj_lt_nk.le le_rfl (by omega), Nat.sub_self, ha0,
            rot_get_right hs.2.1.le (by omega) (by omega), show nk - nj - (nk - mk) = L by omega]
          have h1 := hpre_L L le_rfl
          rw [shift_apply, show nj + (nk - mk) + L = nk by omega,
            apply_renormIdx_eq_one hW ha1 hsh_a k] at h1
          rw [← h1]; decide
      · push Not at hpre_L
        classical
        let r₀ := Nat.find hpre_L
        have hr₀_spec := Nat.find_spec hpre_L
        have hr₀_le : r₀ ≤ L := hr₀_spec.1
        have hr₀_pre : ∀ r < r₀, shift (nj + (nk - mk)) a r = a r := fun r hr ↦ by
          by_contra hne; exact Nat.find_min hpre_L hr ⟨hr.le.trans hr₀_le, hne⟩
        have hr₀_lt : shift (nj + (nk - mk)) a r₀ < a r₀ :=
          lt_of_le_of_ne (Pi.apply_le_of_toLex hsh_mid_le hr₀_pre) hr₀_spec.2
        refine toLex_lt_of_prefix_eq (k := nk - mk + r₀) (fun s hs_lt ↦ ?_) ?_
        · rw [periodicWord_apply_of_lt (by rw [rot_length hnj_lt_nk.le]; omega),
            periodicWord_apply_of_lt (by rw [rot_length hs.2.1.le]; omega)]
          rcases lt_or_ge s (nk - mk) with hs1 | hs1
          · rw [rot_get_left hnj_lt_nk.le (by omega), rot_get_left hs.2.1.le hs1,
              hanj_eq_b s (by omega), ht_pre s (by omega)]
          · rw [rot_get_left hnj_lt_nk.le (by omega), rot_get_right hs.2.1.le hs1 (by omega)]
            have h1 := hr₀_pre (s - (nk - mk)) (by omega)
            rwa [shift_apply, show nj + (nk - mk) + (s - (nk - mk)) = nj + s by omega] at h1
        · rw [periodicWord_apply_of_lt (by rw [rot_length hnj_lt_nk.le]; omega),
            periodicWord_apply_of_lt (by rw [rot_length hs.2.1.le]; omega),
            rot_get_right hs.2.1.le (by omega) (by omega), Nat.add_sub_cancel_left]
          rcases lt_or_eq_of_le hr₀_le with _ | _
          · rw [rot_get_left hnj_lt_nk.le (by omega)]
            simpa [shift_apply, Nat.add_assoc] using hr₀_lt
          · rw [rot_get_right hnj_lt_nk.le (by omega) (by omega),
              show nk - mk + r₀ - (nk - nj) = 0 by omega, ha0, (fin2_lt_iff.mp hr₀_lt).2]; decide

/-- For every $k \ge 1$, $\varphi_k((01)^\infty) \prec \mathbf{a}$. -/
theorem toLex_renormSubst_periodicWord_01_lt {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    toLex ((renormSubst a b k).evalSeq (periodicWord [0, 1])) < toLex a := by
  rw [(renormSubst a b k).evalSeq_periodicWord (by simp), renormSubst_evalWord_01 hW ha1 hsh_a hk]
  have hnk1 : 1 ≤ renormIdx a b k := by have := add_one_le_renormIdx hW ha1 hsh_a k; omega
  rw [toLex_periodicWord_lt_iff (List.ne_nil_of_length_pos (by simp; omega))]
  conv_rhs => rw [← prependWord_prefixList_shift a (renormIdx a b k)]
  rw [toLex_prependWord_lt_iff]
  refine toLex_lt_of_zero_one (mem_admissiblePairs_iff.mp hW).1 ?_
  simpa [shift_apply] using apply_renormIdx_eq_one hW ha1 hsh_a k

/-- As $k \to \infty$, $\varphi_k((01)^\infty) \to \mathbf{a}$ in the product topology. -/
theorem tendsto_renormSubst_periodicWord_01 {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b) :
    Tendsto (fun k ↦ (renormSubst a b k).evalSeq (periodicWord [0, 1])) atTop (𝓝 a) := by
  rw [tendsto_pi_nhds]; intro r
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (r + 1)] with k hk
  have hr_lt : r < renormIdx a b k := by have := add_one_le_renormIdx hW ha1 hsh_a k; omega
  rw [(renormSubst a b k).evalSeq_periodicWord (by simp),
    renormSubst_evalWord_01 hW ha1 hsh_a (by omega),
    periodicWord_apply_of_lt (by simpa using hr_lt), getElem_prefixList]

private theorem toLex_lt_renormSubst_oneSeq {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k : ℕ} (hk : 1 ≤ k) :
    toLex b < toLex ((renormSubst a b k).evalSeq oneSeq) := by
  obtain ⟨j, hjk, hmk_eq⟩ := exists_lt_renormSplit_eq_renormIdx hW ha1 hsh_a hk
  have hstep_j := renormIdx_lt_succ hW ha1 hsh_a j
  have hsucc_le : renormIdx a b (j + 1) ≤ renormIdx a b k :=
    (renormIdx_strictMono hW ha1 hsh_a).monotone (Nat.succ_le_of_lt hjk)
  set d := renormIdx a b (j + 1) - renormIdx a b j
  have hw1_len : ((renormSubst a b k).w1).length = renormIdx a b k - renormIdx a b j := by
    rw [renormSubst_w1 hW ha1 hsh_a hk, hmk_eq, length_prefixList]
  have hw1_ne : (renormSubst a b k).w1 ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [(renormSubst a b k).evalSeq_oneSeq]
  refine toLex_lt_of_prefix_eq (k := d) (fun s hs_lt ↦ ?_) ?_
  · rw [periodicWord_apply_of_lt (by omega)]
    simp only [renormSubst_w1 hW ha1 hsh_a hk, hmk_eq, getElem_prefixList, shift_apply]
    simpa [Nat.add_sub_cancel_left] using
      (hstep_j.2.2.2 (renormIdx a b j + s) (by omega) (by omega)).symm
  · rcases lt_or_eq_of_le hsucc_le with hlt | heq
    · rw [periodicWord_apply_of_lt (by omega)]
      simp only [renormSubst_w1 hW ha1 hsh_a hk, hmk_eq, getElem_prefixList, shift_apply]
      rw [show renormIdx a b j + d = renormIdx a b (j + 1) by omega, hstep_j.2.2.1,
        apply_renormIdx_eq_one hW ha1 hsh_a (j + 1)]; decide
    · rw [periodicWord_apply_of_ne_nil hw1_ne]
      have hmod : d % ((renormSubst a b k).w1).length = 0 := by
        rw [show ((renormSubst a b k).w1).length = d by omega, Nat.mod_self]
      obtain ⟨t, ht⟩ := (renormSubst a b k).hw1
      have hw1_0 : ((renormSubst a b k).w1)[0]'(List.length_pos_of_ne_nil hw1_ne) = 1 := by
        simp [ht]
      have hget : ((renormSubst a b k).w1)[d % ((renormSubst a b k).w1).length]'(
          Nat.mod_lt d (List.length_pos_of_ne_nil hw1_ne)) = 1 := by simpa [hmod] using hw1_0
      rw [hget, hstep_j.2.2.1]; decide

private theorem renormSplit_eq_renormIdx_pred_of_le {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k : ℕ}
    (hk : 1 ≤ k)
    (hle_b : toLex ((renormSubst a b k).evalSeq (periodicWord [1, 0])) ≤ toLex b) :
    renormSplit a b k = renormIdx a b (k - 1) := by
  obtain ⟨j, hjk, hmk_eq⟩ := exists_lt_renormSplit_eq_renormIdx hW ha1 hsh_a hk
  rcases lt_or_eq_of_le (by omega : j ≤ k - 1) with hj_lt | rfl
  · exfalso
    have hstep_j := renormIdx_lt_succ hW ha1 hsh_a j
    have hsucc_lt : renormIdx a b (j + 1) < renormIdx a b k :=
      (renormIdx_strictMono hW ha1 hsh_a) (by omega)
    set d := renormIdx a b (j + 1) - renormIdx a b j
    have hd_lt : d < renormIdx a b k - renormSplit a b k := by omega
    have hb_lt : toLex b < toLex ((renormSubst a b k).evalSeq (periodicWord [1, 0])) := by
      rw [(renormSubst a b k).evalSeq_periodicWord (by simp),
        renormSubst_evalWord_10 hW ha1 hsh_a hk]
      have hm_le : renormSplit a b k ≤ renormIdx a b k := by omega
      refine toLex_lt_of_prefix_eq (k := d) (fun s hs_lt ↦ ?_) ?_
      · rw [periodicWord_apply_of_lt (by rw [rot_length hm_le]; omega),
          rot_get_left hm_le (hs_lt.trans hd_lt), hmk_eq]
        have h1 := hstep_j.2.2.2 (renormIdx a b j + s) (by omega) (by omega)
        simpa [Nat.add_sub_cancel_left] using h1.symm
      · rw [periodicWord_apply_of_lt (by rw [rot_length hm_le]; omega),
          rot_get_left hm_le hd_lt, hmk_eq,
          show renormIdx a b j + d = renormIdx a b (j + 1) by omega,
          hstep_j.2.2.1, apply_renormIdx_eq_one hW ha1 hsh_a (j + 1)]
        decide
    exact hb_lt.not_ge hle_b
  · exact hmk_eq

private theorem toLex_lt_renormSubst_prependWord_0_oneSeq_of_length_lt {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k : ℕ}
    (hk : 1 ≤ k) (hsplit : renormSplit a b (k + 1) = renormIdx a b k)
    (hlen : ((renormSubst a b k).w1).length < ((renormSubst a b (k + 1)).w1).length) :
    toLex a < toLex ((renormSubst a b k).evalSeq (prependWord [0] oneSeq)) := by
  set nk := renormIdx a b k
  set mk := renormSplit a b k
  set d := nk - mk
  have hs := renormSplit_spec hW ha1 hsh_a hk
  have hd_pos : 1 ≤ d := by omega
  have hd_lt : d < renormIdx a b (k + 1) - nk := by
    rw [renormSubst_w1 hW ha1 hsh_a hk, renormSubst_w1 hW ha1 hsh_a (by omega), hsplit,
      length_prefixList, length_prefixList] at hlen
    exact hlen
  have hstep_k := renormIdx_lt_succ hW ha1 hsh_a k
  obtain ⟨j, hjk, hmk_eq⟩ := exists_lt_renormSplit_eq_renormIdx hW ha1 hsh_a hk
  have hstep_j := renormIdx_lt_succ hW ha1 hsh_a j
  have hsucc_j_le : renormIdx a b (j + 1) ≤ nk :=
    (renormIdx_strictMono hW ha1 hsh_a).monotone (Nat.succ_le_of_lt hjk)
  set dj := renormIdx a b (j + 1) - renormIdx a b j
  have hdj_le_d : dj ≤ d := by omega
  have hw01 : prefixList a nk = (renormSubst a b k).w0 ++ (renormSubst a b k).w1 := by
    have := renormSubst_evalWord_01 hW ha1 hsh_a hk
    simpa [BinSubst.evalWord_cons, BinSubst.evalWord_nil] using this.symm
  have hrhs' : (renormSubst a b k).evalSeq (prependWord [0] oneSeq) =
      prependWord (prefixList a nk) (periodicWord ((renormSubst a b k).w1)) := by
    rw [(renormSubst a b k).evalSeq_prependWord, BinSubst.evalWord_singleton,
      BinSubst.word_zero, (renormSubst a b k).evalSeq_oneSeq, hw01, prependWord_append,
      prependWord_periodicWord]
  conv_lhs => rw [← prependWord_prefixList_shift a nk]
  rw [hrhs', toLex_prependWord_lt_iff]
  have hw1_len : ((renormSubst a b k).w1).length = d := by
    rw [renormSubst_w1 hW ha1 hsh_a hk, length_prefixList]
  have hw1_ne : (renormSubst a b k).w1 ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine toLex_lt_of_prefix_eq (k := dj) (fun s hs_lt ↦ ?_) ?_
  · rw [shift_apply, periodicWord_apply_of_lt (by omega)]
    simp only [renormSubst_w1 hW ha1 hsh_a hk, hmk_eq, getElem_prefixList, shift_apply]
    have h1 := hstep_k.2.2.2 (nk + s) (by omega) (by omega)
    have h2 := hstep_j.2.2.2 (renormIdx a b j + s) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at h1 h2
    exact h1.trans h2.symm
  · have h_lhs0 : shift nk a dj = 0 := by
      rw [shift_apply]
      have h1 := hstep_k.2.2.2 (nk + dj) (by omega) (by omega)
      rw [Nat.add_sub_cancel_left, hstep_j.2.2.1] at h1
      exact h1
    rw [h_lhs0]
    rcases lt_or_eq_of_le hdj_le_d with hlt | heq
    · rw [periodicWord_apply_of_lt (by omega)]
      simp only [renormSubst_w1 hW ha1 hsh_a hk, hmk_eq, getElem_prefixList, shift_apply]
      rw [show renormIdx a b j + dj = renormIdx a b (j + 1) by omega,
        apply_renormIdx_eq_one hW ha1 hsh_a (j + 1)]
      decide
    · rw [periodicWord_apply_of_ne_nil hw1_ne]
      have hmod : dj % ((renormSubst a b k).w1).length = 0 := by rw [hw1_len, heq, Nat.mod_self]
      obtain ⟨t, ht⟩ := (renormSubst a b k).hw1
      have hw1_0 : ((renormSubst a b k).w1)[0]'(List.length_pos_of_ne_nil hw1_ne) = 1 := by
        simp [ht]
      have hget : ((renormSubst a b k).w1)[dj % ((renormSubst a b k).w1).length]'(
          Nat.mod_lt dj (List.length_pos_of_ne_nil hw1_ne)) = 1 := by simpa [hmod] using hw1_0
      rw [hget]; decide

private theorem not_eventually_renormSubst_le_of_eq_prependWord_0_oneSeq {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b)
    (hsh_b : ∀ m ≥ 1, shift m b ≠ a) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (ha_eq : a = (renormSubst a b k₀).evalSeq (prependWord [0] oneSeq))
    (hev : ∀ k ≥ k₀, toLex ((renormSubst a b k).evalSeq (periodicWord [1, 0])) ≤ toLex b) :
    False := by
  set φ₀ := renormSubst a b k₀
  set d := φ₀.w1.length
  have hd_pos : 1 ≤ d := φ₀.one_le_length_word 1
  have hmk₀_eq : renormSplit a b k₀ = renormIdx a b (k₀ - 1) :=
    renormSplit_eq_renormIdx_pred_of_le hW ha1 hsh_a hk₀ (hev k₀ le_rfl)
  have hstep_pred : renormIdx a b (k₀ - 1) < renormIdx a b k₀ ∧
      a (renormIdx a b (k₀ - 1)) = 1 ∧
      b (renormIdx a b k₀ - renormIdx a b (k₀ - 1)) = 0 ∧
      ∀ r, renormIdx a b (k₀ - 1) ≤ r → r < renormIdx a b k₀ →
        a r = b (r - renormIdx a b (k₀ - 1)) := by
    simpa [Nat.sub_add_cancel hk₀] using renormIdx_lt_succ hW ha1 hsh_a (k₀ - 1)
  have hd_eq : d = renormIdx a b k₀ - renormIdx a b (k₀ - 1) := by
    rw [show d = ((renormSubst a b k₀).w1).length from rfl,
      renormSubst_w1 hW ha1 hsh_a hk₀, hmk₀_eq, length_prefixList]
  have hw1_b : ∀ t (ht : t < d), φ₀.w1[t]'ht = b t := fun t ht ↦ by
    simp only [φ₀, renormSubst_w1 hW ha1 hsh_a hk₀, hmk₀_eq, getElem_prefixList, shift_apply]
    have h1 := hstep_pred.2.2.2 (renormIdx a b (k₀ - 1) + t) (by omega) (by omega)
    simpa [Nat.add_sub_cancel_left] using h1
  have hbd_zero : b d = 0 := hd_eq ▸ hstep_pred.2.2.1
  have ha_form : a = prependWord φ₀.w0 (periodicWord φ₀.w1) := by
    simpa [φ₀, BinSubst.evalSeq_prependWord] using ha_eq
  have hw0_len : φ₀.w0.length = renormIdx a b (k₀ - 1) := by
    rw [show φ₀.w0 = (renormSubst a b k₀).w0 from rfl, renormSubst_w0 hW ha1 hsh_a hk₀,
      hmk₀_eq, length_prefixList]
  have hiter : ∀ s : ℕ,
      renormIdx a b (k₀ + s) = φ₀.w0.length + (s + 1) * d ∧
      (renormSubst a b (k₀ + s)).w0 = φ₀.w0 ++ (List.replicate s φ₀.w1).flatten ∧
      (renormSubst a b (k₀ + s)).w1 = φ₀.w1 := by
    intro s
    induction s with
    | zero =>
      simp only [Nat.add_zero, zero_add, one_mul, List.replicate_zero, List.flatten_nil,
        List.append_nil]
      exact ⟨by omega, rfl, rfl⟩
    | succ s ih =>
      have hk_ge : 1 ≤ k₀ + s := by omega
      have hidx_succ : k₀ + (s + 1) = k₀ + s + 1 := by omega
      have hsplit : renormSplit a b (k₀ + s + 1) = renormIdx a b (k₀ + s) :=
        renormSplit_eq_renormIdx_pred_of_le hW ha1 hsh_a (by omega) (hev (k₀ + s + 1) (by omega))
      have hsh_ns : shift (renormIdx a b (k₀ + s)) a = periodicWord φ₀.w1 := by
        rw [ih.1, ha_form, shift_prependWord_of_le (by omega),
          Nat.add_sub_cancel_left, shift_mul_length_periodicWord]
      have hstep_s := renormIdx_lt_succ hW ha1 hsh_a (k₀ + s)
      have hdiff_ge : d ≤ renormIdx a b (k₀ + s + 1) - renormIdx a b (k₀ + s) := by
        by_contra! hlt
        let r := renormIdx a b (k₀ + s + 1) - renormIdx a b (k₀ + s)
        have hbr0 : b r = 0 := hstep_s.2.2.1
        have har1 : a (renormIdx a b (k₀ + s) + r) = 1 := by
          rw [show renormIdx a b (k₀ + s) + r = renormIdx a b (k₀ + s + 1) by omega]
          exact apply_renormIdx_eq_one hW ha1 hsh_a (k₀ + s + 1)
        have hper_r : periodicWord φ₀.w1 r = b r := by
          rw [periodicWord_apply_of_lt (by omega), hw1_b r hlt]
        have hsh_r : shift (renormIdx a b (k₀ + s)) a r = 1 := by simpa [shift_apply] using har1
        rw [hsh_ns, hper_r, hbr0] at hsh_r
        exact zero_ne_one hsh_r
      have hdiff_le : renormIdx a b (k₀ + s + 1) - renormIdx a b (k₀ + s) ≤ d := by
        by_contra! hgt
        have h1 := hstep_s.2.2.2 (renormIdx a b (k₀ + s) + d) (by omega) (by omega)
        rw [Nat.add_sub_cancel_left, hbd_zero] at h1
        have h2 := congrFun hsh_ns d
        rw [shift_apply, h1] at h2
        have hw1_ne : φ₀.w1 ≠ [] := φ₀.word_ne_nil 1
        rw [periodicWord_apply_of_ne_nil hw1_ne] at h2
        have hmod : d % φ₀.w1.length = 0 := Nat.mod_self d
        have hw1_0 : φ₀.w1[0]'(List.length_pos_of_ne_nil hw1_ne) = 1 := by
          simpa using φ₀.getElem_word_zero 1
        have hget : φ₀.w1[d % φ₀.w1.length]'(Nat.mod_lt d (List.length_pos_of_ne_nil hw1_ne)) =
            1 := by simpa [hmod] using hw1_0
        rw [hget] at h2
        exact zero_ne_one h2
      have hdiff_eq : renormIdx a b (k₀ + s + 1) = renormIdx a b (k₀ + s) + d := by omega
      have hn_succ : renormIdx a b (k₀ + (s + 1)) = φ₀.w0.length + (s + 1 + 1) * d := by
        rw [hidx_succ, hdiff_eq, ih.1]; ring
      have hw1_succ : (renormSubst a b (k₀ + (s + 1))).w1 = φ₀.w1 := by
        rw [hidx_succ, renormSubst_w1 hW ha1 hsh_a (by omega), hsplit,
          show renormIdx a b (k₀ + s + 1) - renormIdx a b (k₀ + s) = d by omega, hsh_ns]
        exact prefixList_periodicWord_length
      have hw0_succ : (renormSubst a b (k₀ + (s + 1))).w0 =
          φ₀.w0 ++ (List.replicate (s + 1) φ₀.w1).flatten := by
        have hadd := renormSubst_evalWord_01 hW ha1 hsh_a hk_ge
        simp only [BinSubst.evalWord_cons, BinSubst.evalWord_nil, List.append_nil,
          BinSubst.word_zero, BinSubst.word_one, ih.2.1, ih.2.2] at hadd
        rw [hidx_succ, renormSubst_w0 hW ha1 hsh_a (by omega), hsplit, ← hadd,
          List.replicate_succ', List.flatten_append, List.flatten_singleton, List.append_assoc]
      exact ⟨hn_succ, hw0_succ, hw1_succ⟩
  have hw1a_le_b : toLex (prependWord φ₀.w1 a) ≤ toLex b := by
    by_contra! hlt
    obtain ⟨M, hM_pre, hM_lt⟩ : ∃ M, (∀ j < M, b j = prependWord φ₀.w1 a j) ∧
        b M < prependWord φ₀.w1 a M := hlt
    let s := M + 1
    obtain ⟨_, hw0_s, hw1_s⟩ := hiter s
    let W := φ₀.w1 ++ (φ₀.w0 ++ (List.replicate s φ₀.w1).flatten)
    have hW_len : d + φ₀.w0.length + s * d = W.length := by
      simp [W, List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate, d]
      ring
    have hM_sd : M < s * d := (Nat.lt_succ_self M).trans_le
      (by simpa [s] using Nat.mul_le_mul_left s hd_pos)
    have hM_lt_W : M < W.length := by omega
    have heq_coord : ∀ t ≤ M,
        (renormSubst a b (k₀ + s)).evalSeq (periodicWord [1, 0]) t = (prependWord φ₀.w1 a) t := by
      intro t ht
      rw [(renormSubst a b (k₀ + s)).evalSeq_periodicWord (by simp),
        BinSubst.evalWord_cons, BinSubst.evalWord_cons, BinSubst.evalWord_nil, List.append_nil,
        BinSubst.word_one, BinSubst.word_zero, hw1_s, hw0_s,
        periodicWord_apply_of_lt (by omega : t < W.length)]
      rcases lt_or_ge t d with htd | htd
      · rw [List.getElem_append_left htd, prependWord_apply_of_lt htd]
      · rw [List.getElem_append_right htd, prependWord_apply_of_le htd,
          show a (t - φ₀.w1.length) = prependWord φ₀.w0 (periodicWord φ₀.w1) (t - φ₀.w1.length)
            from congrFun ha_form _]
        rcases lt_or_ge (t - d) φ₀.w0.length with htw0 | htw0
        · rw [List.getElem_append_left htw0, prependWord_apply_of_lt htw0]
        · rw [List.getElem_append_right htw0, prependWord_apply_of_le htw0,
            ← periodicWord_replicate_flatten (k := s) (u := φ₀.w1) (by omega : 1 ≤ s),
            periodicWord_apply_of_lt (by
              simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
              exact (Nat.sub_le _ _).trans_lt ((Nat.sub_le _ _).trans_lt (ht.trans_lt hM_sd)))]
    exact (toLex_lt_of_prefix_eq (k := M)
      (fun t ht ↦ (hM_pre t ht).trans (heq_coord t ht.le).symm)
      (by rw [heq_coord M le_rfl]; exact hM_lt)).not_ge (hev (k₀ + s) (by omega))
  have hb_pref : prefixList b d = φ₀.w1 :=
    List.ext_getElem (by simp [d]) fun t _ ht2 ↦ by rw [getElem_prefixList, hw1_b t ht2]
  have ha_le_shb : toLex a ≤ toLex (shift d b) := by
    conv_rhs at hw1a_le_b => rw [← prependWord_prefixList_shift b d, hb_pref]
    exact (toLex_prependWord_le_iff φ₀.w1).mp hw1a_le_b
  obtain ⟨ha0, hb0, _, hb_mem⟩ := mem_admissiblePairs_iff.mp hW
  exact hsh_b d hd_pos (toLex_inj.mp (le_antisymm
    (((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb_mem).1 d hbd_zero) ha_le_shb))

private theorem cross_admissiblePairs_of_le {a₁ b₁ a₂ b₂ : ℕ → Fin 2}
    (hW1 : (a₁, b₁) ∈ admissiblePairs) (hW2 : (a₂, b₂) ∈ admissiblePairs)
    (ha : toLex a₁ ≤ toLex a₂) (hb : toLex b₁ ≤ toLex b₂) :
    (a₂, b₁) ∈ admissiblePairs := by
  obtain ⟨_, hb1_0, _, hb1_mem⟩ := mem_admissiblePairs_iff.mp hW1
  obtain ⟨ha2_0, _, ha2_mem, _⟩ := mem_admissiblePairs_iff.mp hW2
  exact mem_admissiblePairs_iff.mpr ⟨ha2_0, hb1_0,
    holeShift_mono le_rfl hb ha2_mem, holeShift_mono ha le_rfl hb1_mem⟩

private theorem nontogether_case_eventually_le {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b)
    (hsh_b : ∀ m ≥ 1, shift m b ≠ a) {K : ℕ}
    (hev : ∀ k ≥ K, toLex ((renormSubst a b k).evalSeq (periodicWord [1, 0])) ≤ toLex b) :
    ∀ N : ℕ, ∃ φ : BinSubst, N ≤ (φ.evalWord [0, 1]).length ∧
      toLex (φ.evalSeq zeroSeq) < toLex a ∧
      toLex a < toLex (φ.evalSeq (prependWord [0] oneSeq)) ∧
      toLex (φ.evalSeq (prependWord [1] zeroSeq)) < toLex b ∧
      toLex b < toLex (φ.evalSeq oneSeq) := by
  intro N
  set K₁ := max (max K N) 1
  have hK₁_ge_1 : 1 ≤ K₁ := le_max_right _ _
  have hK_le_K₁ : K ≤ K₁ := (le_max_left K N).trans (le_max_left _ _)
  have hN_le_K₁ : N ≤ K₁ := (le_max_right K N).trans (le_max_left _ _)
  have hne_all : ∀ k ≥ K₁, a ≠ (renormSubst a b k).evalSeq (prependWord [0] oneSeq) :=
    fun k hk ha_eq ↦
      not_eventually_renormSubst_le_of_eq_prependWord_0_oneSeq hW ha1 hsh_a hsh_b
        (hK₁_ge_1.trans hk) ha_eq fun m hm ↦ hev m (hK_le_K₁.trans (hk.trans hm))
  have hex_inc : ∃ k ≥ K₁,
      ((renormSubst a b k).w1).length < ((renormSubst a b (k + 1)).w1).length := by
    by_contra! hmono
    let L : ℕ → ℕ := fun m ↦ ((renormSubst a b (K₁ + m)).w1).length
    have hanti : Antitone L := antitone_nat_of_succ_le fun m ↦ hmono (K₁ + m) (by omega)
    have hex_val : ∃ v : ℕ, ∃ m : ℕ, L m = v := ⟨L 0, 0, rfl⟩
    classical
    set v₀ := Nat.find hex_val
    obtain ⟨m₀, hm₀⟩ := Nat.find_spec hex_val
    have hm₀_v₀ : L m₀ = v₀ := hm₀
    have hconst : ∀ m ≥ m₀, L m = v₀ := fun m hm ↦
      le_antisymm ((hanti hm).trans_eq hm₀_v₀)
        (by by_contra! hlt; exact Nat.find_min hex_val hlt ⟨m, rfl⟩)
    set k₀ := K₁ + m₀
    have hk₀_1 : 1 ≤ k₀ := by omega
    have hk₀_K₁ : K₁ ≤ k₀ := by omega
    set w1 := (renormSubst a b k₀).w1
    set w0 := (renormSubst a b k₀).w0
    have hw1_len : w1.length = v₀ := hm₀_v₀
    have hv₀_pos : 1 ≤ v₀ := hw1_len ▸ (renormSubst a b k₀).one_le_length_word 1
    have hblock_eq : ∀ s : ℕ,
        renormIdx a b (k₀ + s) = w0.length + (s + 1) * v₀ ∧
        prefixList a (renormIdx a b (k₀ + s)) =
          w0 ++ (List.replicate (s + 1) w1).flatten := by
      have hmk₀ : renormSplit a b k₀ = renormIdx a b (k₀ - 1) :=
        renormSplit_eq_renormIdx_pred_of_le hW ha1 hsh_a hk₀_1 (hev k₀ (hK_le_K₁.trans hk₀_K₁))
      have hw1_eq_b : w1 = prefixList b v₀ := by
        have hstep_p : renormIdx a b (k₀ - 1) < renormIdx a b k₀ ∧
            a (renormIdx a b (k₀ - 1)) = 1 ∧
            b (renormIdx a b k₀ - renormIdx a b (k₀ - 1)) = 0 ∧
            ∀ r, renormIdx a b (k₀ - 1) ≤ r → r < renormIdx a b k₀ →
              a r = b (r - renormIdx a b (k₀ - 1)) := by
          simpa [Nat.sub_add_cancel hk₀_1] using renormIdx_lt_succ hW ha1 hsh_a (k₀ - 1)
        have hlen_k₀ : renormIdx a b k₀ - renormIdx a b (k₀ - 1) = v₀ := by
          rw [← hw1_len, show w1 = (renormSubst a b k₀).w1 from rfl,
            renormSubst_w1 hW ha1 hsh_a hk₀_1, hmk₀, length_prefixList]
        rw [show w1 = (renormSubst a b k₀).w1 from rfl, renormSubst_w1 hW ha1 hsh_a hk₀_1,
          hmk₀, hlen_k₀]
        refine List.ext_getElem (by simp) fun t ht1 _ ↦ ?_
        have ht_lt : t < v₀ := by simpa using ht1
        simpa [Nat.add_sub_cancel_left] using
          hstep_p.2.2.2 (renormIdx a b (k₀ - 1) + t) (by omega) (by omega)
      intro s
      induction s with
      | zero =>
        simp only [Nat.add_zero, zero_add, one_mul, List.replicate_one, List.flatten_singleton]
        have hev01 := renormSubst_evalWord_01 hW ha1 hsh_a hk₀_1
        simp only [BinSubst.evalWord_cons, BinSubst.evalWord_nil, List.append_nil,
          BinSubst.word_zero, BinSubst.word_one] at hev01
        have hlen_eq : renormIdx a b k₀ = w0.length + v₀ := by
          have h1 := congrArg List.length hev01.symm
          rw [length_prefixList, List.length_append] at h1
          exact h1.trans (by rw [hw1_len])
        exact ⟨hlen_eq, hev01.symm⟩
      | succ s ih =>
        have hk_s1_ge_K : K ≤ k₀ + s + 1 := by omega
        have hsplit : renormSplit a b (k₀ + s + 1) = renormIdx a b (k₀ + s) :=
          renormSplit_eq_renormIdx_pred_of_le hW ha1 hsh_a (by omega) (hev (k₀ + s + 1) hk_s1_ge_K)
        have hL_succ : L (m₀ + s + 1) = v₀ := hconst (m₀ + s + 1) (by omega)
        have hstep_s := renormIdx_lt_succ hW ha1 hsh_a (k₀ + s)
        have hdiff_v₀ : renormIdx a b (k₀ + s + 1) - renormIdx a b (k₀ + s) = v₀ := by
          have hw1_s1 := renormSubst_w1 hW ha1 hsh_a (by omega : 1 ≤ k₀ + s + 1)
          have hlen_s1 := congrArg List.length hw1_s1
          rw [length_prefixList, hsplit] at hlen_s1
          have hL_eq : ((renormSubst a b (k₀ + s + 1)).w1).length = L (m₀ + s + 1) := by
            dsimp [L]; congr 3; omega
          exact hlen_s1.symm.trans (hL_eq.trans hL_succ)
        have hn_step : renormIdx a b (k₀ + s + 1) = renormIdx a b (k₀ + s) + v₀ := by
          have := hstep_s.1; omega
        have hn_succ : renormIdx a b (k₀ + (s + 1)) = w0.length + (s + 1 + 1) * v₀ := by
          rw [show k₀ + (s + 1) = k₀ + s + 1 by omega, hn_step, ih.1]; ring
        have htail_eq : prefixList (shift (renormIdx a b (k₀ + s)) a) v₀ = w1 := by
          rw [hw1_eq_b]
          refine List.ext_getElem (by simp) fun t ht1 _ ↦ ?_
          have ht_lt : t < v₀ := by simpa using ht1
          rw [getElem_prefixList, getElem_prefixList, shift_apply]
          have h1 := hstep_s.2.2.2 (renormIdx a b (k₀ + s) + t) (by omega) (by omega)
          simpa [Nat.add_sub_cancel_left] using h1
        have hp_succ : prefixList a (renormIdx a b (k₀ + (s + 1))) =
            w0 ++ (List.replicate (s + 1 + 1) w1).flatten := by
          rw [show k₀ + (s + 1) = k₀ + s + 1 by omega, hn_step, prefixList_add, ih.2, htail_eq,
            List.replicate_succ' (n := s + 1), List.flatten_append, List.flatten_singleton,
            List.append_assoc]
        exact ⟨hn_succ, hp_succ⟩
    have ha_eq_k₀ : a = (renormSubst a b k₀).evalSeq (prependWord [0] oneSeq) := by
      rw [(renormSubst a b k₀).evalSeq_prependWord, BinSubst.evalWord_singleton,
        BinSubst.word_zero, (renormSubst a b k₀).evalSeq_oneSeq]
      ext1 r
      rcases lt_or_ge r w0.length with hr0 | hr0
      · obtain ⟨hn0, hp0⟩ := hblock_eq 0
        simp only [Nat.add_zero, zero_add, one_mul, List.replicate_one,
          List.flatten_singleton] at hn0 hp0
        have hr_lt : r < (prefixList a (renormIdx a b k₀)).length := by
          rw [length_prefixList]; omega
        rw [← getElem_prefixList a (renormIdx a b k₀) r hr_lt, prependWord_apply_of_lt hr0]
        simp only [hp0, List.getElem_append_left hr0]
      · let s := r - w0.length + 1
        obtain ⟨hns, hps⟩ := hblock_eq s
        have hr_lt_fl : r - w0.length < (s + 1) * v₀ := calc
          r - w0.length < s * 1 := by simp [s]
          _ ≤ (s + 1) * v₀ := Nat.mul_le_mul (by omega) hv₀_pos
        have hr_lt_fl' : r - w0.length < (List.replicate (s + 1) w1).flatten.length := by
          simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
            hw1_len]
          exact hr_lt_fl
        have hr_lt : r < (prefixList a (renormIdx a b (k₀ + s))).length := by
          rw [length_prefixList]; omega
        rw [← getElem_prefixList a (renormIdx a b (k₀ + s)) r hr_lt,
          prependWord_apply_of_le hr0]
        have hget : (prefixList a (renormIdx a b (k₀ + s)))[r]'hr_lt =
            ((List.replicate (s + 1) w1).flatten)[r - w0.length]'hr_lt_fl' := by
          simp only [hps, List.getElem_append_right hr0]
        have hper_fl : periodicWord (List.replicate (s + 1) w1).flatten = periodicWord w1 :=
          periodicWord_replicate_flatten (by omega : 1 ≤ s + 1)
        rw [hget, ← hper_fl, periodicWord_apply_of_lt hr_lt_fl']
    exact hne_all k₀ hk₀_K₁ ha_eq_k₀
  rcases hex_inc with ⟨k, hk_K₁, hlen_lt⟩
  have hk_1 : 1 ≤ k := hK₁_ge_1.trans hk_K₁
  have hk_K : K ≤ k := hK_le_K₁.trans hk_K₁
  have hk_N : N ≤ k := hN_le_K₁.trans hk_K₁
  refine ⟨renormSubst a b k, ?_, ?_, ?_, ?_, ?_⟩
  · rw [renormSubst_evalWord_01 hW ha1 hsh_a hk_1, length_prefixList]
    have := add_one_le_renormIdx hW ha1 hsh_a k
    omega
  · calc
      toLex ((renormSubst a b k).evalSeq zeroSeq)
        < toLex ((renormSubst a b k).evalSeq (periodicWord [0, 1])) := by
          rw [(renormSubst a b k).toLex_evalSeq_lt_iff]
          refine toLex_lt_of_prefix_eq (k := 1) (fun j hj ↦ ?_) ?_
          · obtain rfl : j = 0 := by omega
            rw [zeroSeq_apply, periodicWord_apply_of_lt (by simp)]; rfl
          · rw [zeroSeq_apply, periodicWord_apply_of_lt (by simp)]; decide
      _ < toLex a := toLex_renormSubst_periodicWord_01_lt hW ha1 hsh_a hk_1
  · have hsplit := renormSplit_eq_renormIdx_pred_of_le hW ha1 hsh_a (by omega : 1 ≤ k + 1)
      (hev (k + 1) (by omega))
    exact toLex_lt_renormSubst_prependWord_0_oneSeq_of_length_lt hW ha1 hsh_a hk_1 hsplit hlen_lt
  · calc
      toLex ((renormSubst a b k).evalSeq (prependWord [1] zeroSeq))
        < toLex ((renormSubst a b k).evalSeq (periodicWord [1, 0])) := by
          rw [(renormSubst a b k).toLex_evalSeq_lt_iff]
          refine toLex_lt_of_prefix_eq (k := 2) (fun j hj ↦ ?_) ?_
          · rcases j with _ | _ | j
            · rw [prependWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; rfl
            · rw [prependWord_apply_of_le (by simp), zeroSeq_apply,
                periodicWord_apply_of_lt (by simp)]; rfl
            · omega
          · rw [prependWord_apply_of_le (by simp), zeroSeq_apply,
              periodicWord_apply_of_ne_nil (by simp)]
            decide
      _ ≤ toLex b := hev k hk_K
  · exact toLex_lt_renormSubst_oneSeq hW ha1 hsh_a hk_1

private theorem exists_prefix_gap_of_mem_nhds {x : ℕ → Fin 2} {V : Set (ℕ → Fin 2)} (hV : V ∈ 𝓝 x) :
    ∃ N : ℕ, (∀ y : ℕ → Fin 2, toLex y < toLex x → y ∉ V →
        ∀ z : ℕ → Fin 2, (∀ t < N, z t = x t) → toLex y < toLex z) ∧
      (∀ y : ℕ → Fin 2, toLex x < toLex y → y ∉ V →
        ∀ z : ℕ → Fin 2, (∀ t < N, z t = x t) → toLex z < toLex y) := by
  obtain ⟨_, ⟨u, N, rfl⟩, hxu, hcyl⟩ :=
    (PiNat.isTopologicalBasis_cylinders (E := fun _ : ℕ ↦ Fin 2)).mem_nhds_iff.mp hV
  have hmem : ∀ y : ℕ → Fin 2, (∀ t < N, y t = x t) → y ∈ V := fun y hy ↦
    hcyl (PiNat.mem_cylinder_iff.mpr fun t ht ↦
      (hy t ht).trans (PiNat.mem_cylinder_iff.mp hxu t ht))
  refine ⟨N, fun y hyx hyV z hzx ↦ ?_, fun y hxy hyV z hzx ↦ ?_⟩
  · have hnot : ¬ ∀ t < N, y t = x t := fun hall ↦ hyV (hmem y hall)
    push Not at hnot
    classical
    let t₀ := Nat.find hnot
    obtain ⟨ht₀_lt, ht₀_ne⟩ := Nat.find_spec hnot
    have ht₀_pre : ∀ s < t₀, y s = x s := fun s hs ↦ by
      by_contra hne; exact Nat.find_min hnot hs ⟨hs.trans ht₀_lt, hne⟩
    have ht₀_lt_x : y t₀ < x t₀ := lt_of_le_of_ne (Pi.apply_le_of_toLex hyx.le ht₀_pre) ht₀_ne
    exact toLex_lt_of_prefix_eq (k := t₀)
      (fun s hs ↦ (ht₀_pre s hs).trans (hzx s (hs.trans ht₀_lt)).symm)
      (by rwa [hzx t₀ ht₀_lt])
  · have hnot : ¬ ∀ t < N, y t = x t := fun hall ↦ hyV (hmem y hall)
    push Not at hnot
    classical
    let t₀ := Nat.find hnot
    obtain ⟨ht₀_lt, ht₀_ne⟩ := Nat.find_spec hnot
    have ht₀_pre : ∀ s < t₀, x s = y s := fun s hs ↦ by
      by_contra hne; exact Nat.find_min hnot hs ⟨hs.trans ht₀_lt, Ne.symm hne⟩
    have ht₀_gt_x : x t₀ < y t₀ :=
      lt_of_le_of_ne (Pi.apply_le_of_toLex hxy.le ht₀_pre) (Ne.symm ht₀_ne)
    exact toLex_lt_of_prefix_eq (k := t₀)
      (fun s hs ↦ (hzx s (hs.trans ht₀_lt)).trans (ht₀_pre s hs))
      (by rwa [hzx t₀ ht₀_lt])

private theorem eventually_prefix_eq_of_tendsto {F : ℕ → ℕ → Fin 2} {x : ℕ → Fin 2}
    (hF : Tendsto F atTop (𝓝 x)) (N : ℕ) : ∀ᶠ k in atTop, ∀ t < N, F k t = x t := by
  have hmem : wordCylinder (prefixList x N) ∈ 𝓝 x :=
    (isOpen_wordCylinder _).mem_nhds
      ((mem_wordCylinder_iff (y := x) (w := prefixList x N)).mpr fun i _ ↦
        (getElem_prefixList ..).symm)
  filter_upwards [hF.eventually hmem] with k hk t ht
  exact ((mem_wordCylinder_iff.mp hk) t (by simpa using ht)).trans (getElem_prefixList x N t _)

/-- **Symbolic renormalization dichotomy (`p:nontogether`)**: for any admissible pair
$(\mathbf{a}, \mathbf{b}) \in W$ such that no positive shift of $\mathbf{a}$ equals $\mathbf{b}$
and no positive shift of $\mathbf{b}$ equals $\mathbf{a}$, at least one of the following holds:
1. $a_1 = 0$ (degenerate left endpoint);
2. $b_1 = 1$ (degenerate right endpoint);
3. every neighborhood of $(\mathbf{a}, \mathbf{b})$ contains $(\mathbf{a}', \mathbf{b}') \in W$
   with $\mathbf{a}' \prec \mathbf{a}$ and $\mathbf{b} \prec \mathbf{b}'$;
4. there exist arbitrarily long binary order-preserving substitutions $\varphi$ strictly
   bracketing $\mathbf{a} \in {]\varphi(0^\infty), \varphi(01^\infty)[}$ and
   $\mathbf{b} \in {]\varphi(10^\infty), \varphi(1^\infty)[}$. -/
theorem nontogether_renorm_dichotomy {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hsh_a : ∀ m ≥ 1, shift m a ≠ b) (hsh_b : ∀ m ≥ 1, shift m b ≠ a) :
    a 1 = 0 ∨ b 1 = 1 ∨
      (∀ U ∈ 𝓝 (a, b), ∃ p ∈ U ∩ admissiblePairs, toLex p.1 < toLex a ∧ toLex b < toLex p.2) ∨
      (∀ N : ℕ, ∃ φ : BinSubst, N ≤ (φ.evalWord [0, 1]).length ∧
        toLex (φ.evalSeq zeroSeq) < toLex a ∧
        toLex a < toLex (φ.evalSeq (prependWord [0] oneSeq)) ∧
        toLex (φ.evalSeq (prependWord [1] zeroSeq)) < toLex b ∧
        toLex b < toLex (φ.evalSeq oneSeq)) := by
  rcases fin2_eq_zero_or_one (a 1) with ha1 | ha1
  · exact .inl ha1
  · rcases fin2_eq_zero_or_one (b 1) with hb1 | hb1
    · right; right
      have hW' : (flipSeq b, flipSeq a) ∈ admissiblePairs :=
        flipSeq_mem_admissiblePairs_iff.mpr hW
      have hfb1 : flipSeq b 1 = 1 := by simp [hb1]
      have hsh_fb : ∀ m ≥ 1, shift m (flipSeq b) ≠ flipSeq a := fun m hm h ↦
        hsh_b m hm (flipSeq_injective (by simpa using h))
      have hsh_fa : ∀ m ≥ 1, shift m (flipSeq a) ≠ flipSeq b := fun m hm h ↦
        hsh_a m hm (flipSeq_injective (by simpa using h))
      by_cases hev_a : ∃ K, ∀ k ≥ K,
          toLex ((renormSubst a b k).evalSeq (periodicWord [1, 0])) ≤ toLex b
      · rcases hev_a with ⟨K, hK⟩
        exact .inr (nontogether_case_eventually_le hW ha1 hsh_a hsh_b hK)
      · by_cases hev_b : ∃ K, ∀ k ≥ K,
            toLex ((renormSubst (flipSeq b) (flipSeq a) k).evalSeq (periodicWord [1, 0])) ≤
              toLex (flipSeq a)
        · rcases hev_b with ⟨K, hK⟩
          right; intro N
          obtain ⟨ψ, hlen, h1, h2, h3, h4⟩ :=
            nontogether_case_eventually_le hW' hfb1 hsh_fb hsh_fa hK N
          refine ⟨flipSubst ψ, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [flipSubst_evalWord, List.length_map]
            have hmap : ([0, 1] : List (Fin 2)).map flipBit = [1, 0] := rfl
            have hlen_comm : (ψ.evalWord [1, 0]).length = (ψ.evalWord [0, 1]).length := by
              simp [BinSubst.evalWord_cons, BinSubst.evalWord_nil, Nat.add_comm]
            rw [hmap, hlen_comm]; exact hlen
          · rw [evalSeq_flipSubst, flipSeq_zeroSeq, ← toLex_flipSeq_lt_iff, flipSeq_flipSeq]
            exact h4
          · rw [evalSeq_flipSubst, flipSeq_prependWord, flipSeq_oneSeq, ← toLex_flipSeq_lt_iff,
              flipSeq_flipSeq]; simpa using h3
          · rw [evalSeq_flipSubst, flipSeq_prependWord, flipSeq_zeroSeq, ← toLex_flipSeq_lt_iff,
              flipSeq_flipSeq]; simpa using h2
          · rw [evalSeq_flipSubst, flipSeq_oneSeq, ← toLex_flipSeq_lt_iff, flipSeq_flipSeq]
            exact h1
        · left
          push Not at hev_a hev_b
          let A : ℕ → ℕ → Fin 2 := fun k ↦ (renormSubst a b k).evalSeq (periodicWord [0, 1])
          let B : ℕ → ℕ → Fin 2 := fun k ↦ (renormSubst a b k).evalSeq (periodicWord [1, 0])
          let A' : ℕ → ℕ → Fin 2 :=
            fun j ↦ flipSeq ((renormSubst (flipSeq b) (flipSeq a) j).evalSeq (periodicWord [1, 0]))
          let B' : ℕ → ℕ → Fin 2 :=
            fun j ↦ flipSeq ((renormSubst (flipSeq b) (flipSeq a) j).evalSeq (periodicWord [0, 1]))
          have htend_A : Tendsto A atTop (𝓝 a) := tendsto_renormSubst_periodicWord_01 hW ha1 hsh_a
          have htend_B' : Tendsto B' atTop (𝓝 b) := by
            simpa [B', Function.comp_def] using continuous_flipSeq.continuousAt.tendsto.comp
              (tendsto_renormSubst_periodicWord_01 hW' hfb1 hsh_fb)
          have hW'_pair : ∀ j ≥ 1, (A' j, B' j) ∈ admissiblePairs ∧ toLex b < toLex (B' j) :=
            fun j hj ↦ ⟨by rw [← flipSeq_mem_admissiblePairs_iff]; simpa [A', B'] using
              renormSubst_mem_admissiblePairs hW' hfb1 hsh_fb hj, by
                have := toLex_renormSubst_periodicWord_01_lt hW' hfb1 hsh_fb hj
                rwa [← toLex_flipSeq_lt_iff, flipSeq_flipSeq] at this⟩
          by_cases hclose_B : ∀ V ∈ 𝓝 b, ∃ᶠ k in atTop, B k ∈ V ∧ toLex b < toLex (B k)
          · intro U hU
            rcases mem_nhds_prod_iff.mp hU with ⟨Ua, hUa, Ub, hUb, hsub⟩
            obtain ⟨k, hk_B, hk_A, hk_1⟩ := ((hclose_B Ub hUb).and_eventually
              ((htend_A.eventually hUa).and (Filter.eventually_ge_atTop 1))).exists
            exact ⟨(A k, B k), ⟨hsub ⟨hk_A, hk_B.1⟩,
              renormSubst_mem_admissiblePairs hW ha1 hsh_a hk_1⟩,
              toLex_renormSubst_periodicWord_01_lt hW ha1 hsh_a hk_1, hk_B.2⟩
          · by_cases hclose_A' : ∀ V ∈ 𝓝 a, ∃ᶠ j in atTop, A' j ∈ V ∧ toLex (A' j) < toLex a
            · intro U hU
              rcases mem_nhds_prod_iff.mp hU with ⟨Ua, hUa, Ub, hUb, hsub⟩
              obtain ⟨j, hj_A', hj_B', hj_1⟩ := ((hclose_A' Ua hUa).and_eventually
                ((htend_B'.eventually hUb).and (Filter.eventually_ge_atTop 1))).exists
              exact ⟨(A' j, B' j), ⟨hsub ⟨hj_A'.1, hj_B'⟩, (hW'_pair j hj_1).1⟩,
                hj_A'.2, (hW'_pair j hj_1).2⟩
            · push Not at hclose_B hclose_A'
              rcases hclose_B with ⟨Vb, hVb, hnot_freq_B⟩
              rcases hclose_A' with ⟨Va, hVa, hnot_freq_A'⟩
              obtain ⟨Na, hgap_a, _⟩ := exists_prefix_gap_of_mem_nhds hVa
              obtain ⟨Nb, _, hgap_b⟩ := exists_prefix_gap_of_mem_nhds hVb
              intro U hU
              rcases mem_nhds_prod_iff.mp hU with ⟨Ua, hUa, Ub, hUb, hsub⟩
              have hev_k : ∀ᶠ k in atTop, (B k ∈ Vb → ¬ toLex b < toLex (B k)) ∧ A k ∈ Ua ∧
                  (∀ t < Na, A k t = a t) ∧ 1 ≤ k := by
                filter_upwards [hnot_freq_B, htend_A.eventually hUa,
                  eventually_prefix_eq_of_tendsto htend_A Na,
                  Filter.eventually_ge_atTop 1] with k h1 h2 h3 h4
                exact ⟨h1, h2, h3, h4⟩
              obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev_k
              obtain ⟨k, hk_ge, hk_gt⟩ := hev_a K₀
              obtain ⟨hk_notB, hk_Ua, hk_pre, hk_1⟩ := hK₀ k hk_ge
              have hev_j : ∀ᶠ j in atTop, (A' j ∈ Va → ¬ toLex (A' j) < toLex a) ∧ B' j ∈ Ub ∧
                  (∀ t < Nb, B' j t = b t) ∧ 1 ≤ j := by
                filter_upwards [hnot_freq_A', htend_B'.eventually hUb,
                  eventually_prefix_eq_of_tendsto htend_B' Nb,
                  Filter.eventually_ge_atTop 1] with j h1 h2 h3 h4
                exact ⟨h1, h2, h3, h4⟩
              obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp hev_j
              obtain ⟨j, hj_ge, hj_gt'⟩ := hev_b J₀
              obtain ⟨hj_notA', hj_Ub, hj_pre, hj_1⟩ := hJ₀ j hj_ge
              have hj_lt_a : toLex (A' j) < toLex a := by
                simpa [A'] using toLex_flipSeq_lt_iff.mpr hj_gt'
              have hA'_lt_A := hgap_a (A' j) hj_lt_a (fun h ↦ hj_notA' h hj_lt_a) (A k) hk_pre
              have hB'_lt_B := hgap_b (B k) hk_gt (fun h ↦ hk_notB h hk_gt) (B' j) hj_pre
              exact ⟨(A k, B' j), ⟨hsub ⟨hk_Ua, hj_Ub⟩,
                cross_admissiblePairs_of_le (hW'_pair j hj_1).1
                  (renormSubst_mem_admissiblePairs hW ha1 hsh_a hk_1) hA'_lt_A.le hB'_lt_B.le⟩,
                toLex_renormSubst_periodicWord_01_lt hW ha1 hsh_a hk_1, (hW'_pair j hj_1).2⟩
    · exact .inr (.inl hb1)

end Papers.arxiv_2509_04227

