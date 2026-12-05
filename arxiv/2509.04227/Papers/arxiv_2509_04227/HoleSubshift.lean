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

public import PaperLib.Dynamics.SymbolicDynamics.Entropy
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompleteLattice.PiLex
public import TauCeti.Topology.Instances.CantorSpace

/-!
# Binary Open-Hole Subshifts, Lexicographic Extrema, and Binary Substitutions

This module establishes the core symbolic-dynamical foundations for binary shifts avoiding an open
lexicographic hole ${]\mathbf{a}, \mathbf{b}[}$, corresponding to the subshift, extrema,
admissible-pair, and substitution API in Lu, Steiner, and Zou,
*Hausdorff dimension of double base expansions and binary shifts with a hole*.

## Main declarations

* `zeroSeq`, `oneSeq`, `flipBit`,
  `flipSeq`, `prefixList`,
  `periodicWord`: canonical binary sequences, bit/sequence complementation,
  finite prefixes, periodic word extensions, and closed-set lexicographic extrema attainment.
* `BinSubst`, `BinSubst.word`,
  `BinSubst.evalWord`, `BinSubst.evalSeq`: binary
  order-preserving substitutions $\varphi(0) \in 0\{0,1\}^*$, $\varphi(1) \in 1\{0,1\}^*$ and their
  continuous strictly lexicographically monotone action on $\{0,1\}^{\mathbb{N}}$.
* `holeShift`, `holeSubshift`,
  `holeCyl`, `holeLang`,
  `holeDecompSet`, `leftExt`,
  `rightExt`, `admissiblePairs`: open-hole subshifts
  $\Omega_{\mathbf{a},\mathbf{b}}$, cylinders, prefix languages, decomposition sets
  $Q_{\mathbf{a},\mathbf{b},n}$, extremal sequences $\ell(\mathbf{a},\mathbf{b})$ and
  $r(\mathbf{a},\mathbf{b})$, and the admissible pair set $W$.

## Source correspondence

* `uniquehd.tex`:
  - : equivalence of prefix blocks of $\Omega_{\mathbf{a},\mathbf{b}}$ with
    nonempty cylinder words (`mem_holeLang_iff_holeCyl_nonempty`).
  - : invariance $\Omega_{\ell(\mathbf{a},\mathbf{b}), r(\mathbf{a},\mathbf{b})} =
    \Omega_{\mathbf{a},\mathbf{b}}$ and admissibility (`holeShift_leftExt_rightExt`,
    `leftExt_rightExt_mem_admissiblePairs`).
* Companion file `Papers/arxiv_2509_04227/HoleSubshiftDecomp.lean` contains the unique prefix-suffix
  decomposition together with periodic
  reductions, open-neighborhood stability, substitution/one-sided decompositions, and periodic
  four-fold inclusion chains.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function PiNat Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2509_04227

/-! ### 1. Basic sequences, words, and lexicographic order API -/

/-- The constant all-zero binary sequence $0^\infty$. -/
def zeroSeq : ℕ → Fin 2 := fun _ ↦ 0

theorem zeroSeq_def : zeroSeq = fun _ ↦ (0 : Fin 2) := rfl

@[simp, grind =]
theorem zeroSeq_apply (n : ℕ) : zeroSeq n = 0 := rfl

/-- The constant all-one binary sequence $1^\infty$. -/
def oneSeq : ℕ → Fin 2 := fun _ ↦ 1

theorem oneSeq_def : oneSeq = fun _ ↦ (1 : Fin 2) := rfl

@[simp, grind =]
theorem oneSeq_apply (n : ℕ) : oneSeq n = 1 := rfl

@[simp]
theorem shift_zeroSeq (k : ℕ) : shift k zeroSeq = zeroSeq := rfl

@[simp]
theorem shift_oneSeq (k : ℕ) : shift k oneSeq = oneSeq := rfl

/-- Bit complement $i \mapsto 1 - i$ on `Fin 2`. -/
def flipBit (i : Fin 2) : Fin 2 := 1 - i

theorem flipBit_def (i : Fin 2) : flipBit i = 1 - i := rfl

@[simp, grind =]
theorem flipBit_zero : flipBit 0 = 1 := rfl

@[simp, grind =]
theorem flipBit_one : flipBit 1 = 0 := rfl

@[simp, grind =]
theorem flipBit_flipBit (i : Fin 2) : flipBit (flipBit i) = i := by
  fin_cases i <;> rfl

theorem flipBit_involutive : Involutive flipBit := flipBit_flipBit

theorem flipBit_injective : Injective flipBit := flipBit_involutive.injective

@[simp]
theorem flipBit_inj {i j : Fin 2} : flipBit i = flipBit j ↔ i = j :=
  flipBit_injective.eq_iff

@[simp]
theorem flipBit_eq_zero_iff {i : Fin 2} : flipBit i = 0 ↔ i = 1 := by
  fin_cases i <;> decide

@[simp]
theorem flipBit_eq_one_iff {i : Fin 2} : flipBit i = 1 ↔ i = 0 := by
  fin_cases i <;> decide

@[simp]
theorem flipBit_lt_flipBit_iff {i j : Fin 2} : flipBit i < flipBit j ↔ j < i := by
  fin_cases i <;> fin_cases j <;> decide

@[simp]
theorem flipBit_le_flipBit_iff {i j : Fin 2} : flipBit i ≤ flipBit j ↔ j ≤ i := by
  fin_cases i <;> fin_cases j <;> decide

/-- Coordinatewise bit complementation $x \mapsto (1 - x_n)_{n \in \mathbb{N}}$ on binary
sequences. -/
def flipSeq (x : ℕ → Fin 2) : ℕ → Fin 2 := fun n ↦ 1 - x n

theorem flipSeq_def (x : ℕ → Fin 2) : flipSeq x = fun n ↦ 1 - x n := rfl

@[simp, grind =]
theorem flipSeq_apply (x : ℕ → Fin 2) (n : ℕ) : flipSeq x n = flipBit (x n) := rfl

@[simp, grind =]
theorem flipSeq_flipSeq (x : ℕ → Fin 2) : flipSeq (flipSeq x) = x := by
  ext n; simp

theorem flipSeq_involutive : Involutive flipSeq := flipSeq_flipSeq

theorem flipSeq_injective : Injective flipSeq := flipSeq_involutive.injective

theorem flipSeq_surjective : Surjective flipSeq := flipSeq_involutive.surjective

@[simp]
theorem flipSeq_inj {x y : ℕ → Fin 2} : flipSeq x = flipSeq y ↔ x = y :=
  flipSeq_injective.eq_iff

@[simp]
theorem flipSeq_zeroSeq : flipSeq zeroSeq = oneSeq := by
  ext n; rfl

@[simp]
theorem flipSeq_oneSeq : flipSeq oneSeq = zeroSeq := by
  ext n; rfl

@[simp]
theorem shift_flipSeq (k : ℕ) (x : ℕ → Fin 2) : shift k (flipSeq x) = flipSeq (shift k x) := rfl

@[simp]
theorem flipSeq_prependWord (w : List (Fin 2)) (x : ℕ → Fin 2) :
    flipSeq (prependWord w x) = prependWord (w.map flipBit) (flipSeq x) := by
  ext n
  rcases lt_or_ge n w.length with hn | hn
  · have hmap : n < (w.map flipBit).length := by simpa using hn
    rw [flipSeq_apply, prependWord_apply_of_lt hn, prependWord_apply_of_lt hmap, List.getElem_map]
  · have hmap : (w.map flipBit).length ≤ n := by simpa using hn
    rw [flipSeq_apply, prependWord_apply_of_le hn, prependWord_apply_of_le hmap, List.length_map,
      flipSeq_apply]

@[fun_prop]
theorem continuous_flipSeq : Continuous flipSeq :=
  continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n)

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private theorem fin2_le_one (i : Fin 2) : i ≤ 1 := by
  fin_cases i <;> decide

private theorem fin2_zero_le (i : Fin 2) : 0 ≤ i := by
  fin_cases i <;> decide

private theorem toLex_lt_toLex_iff {x y : ℕ → Fin 2} :
    toLex x < toLex y ↔ ∃ k : ℕ, (∀ j < k, x j = y j) ∧ x k < y k :=
  Iff.rfl

private theorem not_toLex_lt_iff {x y : ℕ → Fin 2} : ¬ toLex x < toLex y ↔ toLex y ≤ toLex x :=
  not_lt

@[simp]
theorem toLex_zeroSeq_le (x : ℕ → Fin 2) : toLex zeroSeq ≤ toLex x :=
  Pi.toLex_monotone fun n ↦ fin2_zero_le (x n)

@[simp]
theorem le_toLex_oneSeq (x : ℕ → Fin 2) : toLex x ≤ toLex oneSeq :=
  Pi.toLex_monotone fun n ↦ fin2_le_one (x n)

@[simp]
theorem toLex_flipSeq_lt_iff {x y : ℕ → Fin 2} :
    toLex (flipSeq x) < toLex (flipSeq y) ↔ toLex y < toLex x := by
  simp only [toLex_lt_toLex_iff]
  constructor
  · rintro ⟨k, hpre, hlt⟩
    refine ⟨k, fun j hj ↦ ?_, ?_⟩
    · exact flipBit_injective (by simpa using (hpre j hj).symm)
    · simpa using hlt
  · rintro ⟨k, hpre, hlt⟩
    refine ⟨k, fun j hj ↦ ?_, ?_⟩
    · simp [hpre j hj]
    · simpa using hlt

@[simp]
theorem toLex_flipSeq_le_iff {x y : ℕ → Fin 2} :
    toLex (flipSeq x) ≤ toLex (flipSeq y) ↔ toLex y ≤ toLex x :=
  le_iff_le_iff_lt_iff_lt.mpr toLex_flipSeq_lt_iff

theorem toLex_lt_of_prefix_eq {x y : ℕ → Fin 2} {k : ℕ} (hpre : ∀ j < k, x j = y j)
    (hlt : x k < y k) : toLex x < toLex y :=
  toLex_lt_toLex_iff.mpr ⟨k, hpre, hlt⟩

theorem prefix_eq_of_toLex_le_of_prefix_eq {x y z : ℕ → Fin 2} {n : ℕ}
    (hxy : toLex x ≤ toLex y) (hyz : toLex y ≤ toLex z) (hxz : ∀ j < n, x j = z j) :
    ∀ j < n, y j = x j := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hpre_xy : ∀ i < j, x i = y i := fun i hi ↦ (ih i hi (hi.trans hj)).symm
    have hpre_yz : ∀ i < j, y i = z i := fun i hi ↦
      (ih i hi (hi.trans hj)).trans (hxz i (hi.trans hj))
    have h1 : x j ≤ y j := Pi.apply_le_of_toLex hxy hpre_xy
    have h2 : y j ≤ x j := hxz j hj ▸ Pi.apply_le_of_toLex hyz hpre_yz
    exact le_antisymm h2 h1

@[simp]
theorem shift_length_prependWord (w : List (Fin 2)) (x : ℕ → Fin 2) :
    shift w.length (prependWord w x) = x := by
  ext n
  simp

theorem shift_prependWord_of_le {w : List (Fin 2)} {k : ℕ} (hk : w.length ≤ k) (x : ℕ → Fin 2) :
    shift k (prependWord w x) = shift (k - w.length) x := by
  ext n
  have hle : w.length ≤ k + n := hk.trans (Nat.le_add_right k n)
  rw [shift_apply, prependWord_apply_of_le hle, shift_apply, Nat.sub_add_comm hk]

theorem shift_prependWord_of_lt {w : List (Fin 2)} {k : ℕ} (hk : k < w.length) (x : ℕ → Fin 2) :
    shift k (prependWord w x) = prependWord (w.drop k) x := by
  ext n
  rcases lt_or_ge n (w.drop k).length with hn | hn
  · have hkn : k + n < w.length := by rw [List.length_drop] at hn; omega
    rw [shift_apply, prependWord_apply_of_lt hkn, prependWord_apply_of_lt hn, List.getElem_drop]
  · have hkn : w.length ≤ k + n := by rw [List.length_drop] at hn; omega
    rw [shift_apply, prependWord_apply_of_le hkn, prependWord_apply_of_le hn]
    have hidx : k + n - w.length = n - (w.drop k).length := by rw [List.length_drop]; omega
    rw [hidx]

@[simp]
theorem toLex_prependWord_lt_iff (w : List (Fin 2)) {x y : ℕ → Fin 2} :
    toLex (prependWord w x) < toLex (prependWord w y) ↔ toLex x < toLex y := by
  simp only [toLex_lt_toLex_iff]
  constructor
  · rintro ⟨k, hpre, hlt⟩
    rcases lt_or_ge k w.length with hk | hk
    · simp [prependWord_apply_of_lt hk] at hlt
    · refine ⟨k - w.length, fun j hj ↦ ?_, ?_⟩
      · simpa using hpre (w.length + j) (by omega)
      · simpa [prependWord_apply_of_le hk] using hlt
  · rintro ⟨k, hpre, hlt⟩
    refine ⟨w.length + k, fun j hj ↦ ?_, ?_⟩
    · rcases lt_or_ge j w.length with hjw | hjw
      · simp [prependWord_apply_of_lt hjw]
      · rw [prependWord_apply_of_le hjw, prependWord_apply_of_le hjw]
        exact hpre (j - w.length) (by omega)
    · simpa using hlt

@[simp]
theorem toLex_prependWord_le_iff (w : List (Fin 2)) {x y : ℕ → Fin 2} :
    toLex (prependWord w x) ≤ toLex (prependWord w y) ↔ toLex x ≤ toLex y :=
  le_iff_le_iff_lt_iff_lt.mpr (toLex_prependWord_lt_iff w)

/-- The length-`n` initial prefix of a binary sequence `x`, as a `List (Fin 2)`. -/
def prefixList (x : ℕ → Fin 2) (n : ℕ) : List (Fin 2) :=
  List.ofFn fun i : Fin n ↦ x i.1

theorem prefixList_def (x : ℕ → Fin 2) (n : ℕ) :
    prefixList x n = List.ofFn fun i : Fin n ↦ x i.1 := rfl

@[simp, grind =]
theorem length_prefixList (x : ℕ → Fin 2) (n : ℕ) : (prefixList x n).length = n := by
  simp [prefixList]

@[simp, grind =]
theorem getElem_prefixList (x : ℕ → Fin 2) (n i : ℕ) (hi : i < (prefixList x n).length) :
    (prefixList x n)[i] = x i := by
  simp [prefixList]

@[simp]
theorem prefixList_zero (x : ℕ → Fin 2) : prefixList x 0 = [] := rfl

theorem prefixList_add (x : ℕ → Fin 2) (m n : ℕ) :
    prefixList x (m + n) = prefixList x m ++ prefixList (shift m x) n := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  rw [getElem_prefixList]
  rcases lt_or_ge i m with him | him
  · rw [List.getElem_append_left (by simpa using him), getElem_prefixList]
  · rw [List.getElem_append_right (by simpa using him), getElem_prefixList]
    simp [Nat.add_sub_cancel' him]

theorem prefixList_succ (x : ℕ → Fin 2) (n : ℕ) :
    prefixList x (n + 1) = prefixList x n ++ [x n] := by
  simpa [prefixList] using prefixList_add x n 1

theorem prefixList_isPrefix_of_le (x : ℕ → Fin 2) {m n : ℕ} (hmn : m ≤ n) :
    prefixList x m <+: prefixList x n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [prefixList_add]
  exact List.prefix_append _ _

@[simp]
theorem prependWord_prefixList_shift (x : ℕ → Fin 2) (n : ℕ) :
    prependWord (prefixList x n) (shift n x) = x := by
  have h := prependWord_eq_self (w := prefixList x n) (y := x) fun i hi ↦
    (getElem_prefixList x n i hi).symm
  have hsh : (fun m ↦ x ((prefixList x n).length + m)) = shift n x := by
    ext m; simp
  rwa [hsh] at h

@[simp]
theorem prefixList_prependWord_length (w : List (Fin 2)) (x : ℕ → Fin 2) :
    prefixList (prependWord w x) w.length = w := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  rw [getElem_prefixList, prependWord_apply_of_lt hi2]

theorem prefixList_map_flipBit (x : ℕ → Fin 2) (n : ℕ) :
    (prefixList x n).map flipBit = prefixList (flipSeq x) n := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp

/-- The infinite periodic sequence $u^\infty$ generated by repeating a word `u : List (Fin 2)`
(defaulting to `zeroSeq` when `u = []`). -/
def periodicWord (u : List (Fin 2)) : ℕ → Fin 2 := fun n ↦
  if h : u.length = 0 then 0 else u[n % u.length]'(Nat.mod_lt n (Nat.pos_of_ne_zero h))

theorem periodicWord_def (u : List (Fin 2)) :
    periodicWord u = fun n ↦
      if h : u.length = 0 then 0 else u[n % u.length]'(Nat.mod_lt n (Nat.pos_of_ne_zero h)) := rfl

@[simp]
theorem periodicWord_nil : periodicWord [] = zeroSeq := rfl

@[simp, grind =]
theorem periodicWord_apply_of_ne_nil {u : List (Fin 2)} (hu : u ≠ []) (n : ℕ) :
    periodicWord u n = u[n % u.length]'(Nat.mod_lt n (List.length_pos_of_ne_nil hu)) := by
  have hlen : u.length ≠ 0 := (List.length_pos_of_ne_nil hu).ne'
  simp [periodicWord, hlen]

theorem periodicWord_apply_of_lt {u : List (Fin 2)} {n : ℕ} (hn : n < u.length) :
    periodicWord u n = u[n] := by
  have hu : u ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hn)
  rw [periodicWord_apply_of_ne_nil hu]
  simp [Nat.mod_eq_of_lt hn]

@[simp]
theorem periodicWord_singleton_zero : periodicWord [0] = zeroSeq := by
  ext n; simp [periodicWord]

@[simp]
theorem periodicWord_singleton_one : periodicWord [1] = oneSeq := by
  ext n; simp [periodicWord]

@[simp]
theorem prefixList_periodicWord_length {u : List (Fin 2)} :
    prefixList (periodicWord u) u.length = u := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  rw [getElem_prefixList, periodicWord_apply_of_lt hi2]

@[simp]
theorem shift_length_periodicWord (u : List (Fin 2)) :
    shift u.length (periodicWord u) = periodicWord u := by
  rcases eq_or_ne u [] with rfl | hu
  · simp
  · ext n
    simp [hu, Nat.add_comm u.length n]

theorem shift_mul_length_periodicWord (u : List (Fin 2)) (k : ℕ) :
    shift (k * u.length) (periodicWord u) = periodicWord u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, shift_add, ih, shift_length_periodicWord]

@[simp]
theorem prependWord_periodicWord (u : List (Fin 2)) :
    prependWord u (periodicWord u) = periodicWord u := by
  conv_rhs => rw [← prependWord_prefixList_shift (periodicWord u) u.length]
  rw [prefixList_periodicWord_length, shift_length_periodicWord]

theorem flipSeq_periodicWord {u : List (Fin 2)} (hu : u ≠ []) :
    flipSeq (periodicWord u) = periodicWord (u.map flipBit) := by
  have hmap_ne : u.map flipBit ≠ [] := by simpa using hu
  ext n
  simp [hu, hmap_ne]

/-- For a nonempty word `u`, `periodicWord u < x` lexicographically if and only if
`prependWord u x < x` lexicographically. -/
theorem toLex_periodicWord_lt_iff {u : List (Fin 2)} (hu : u ≠ []) {x : ℕ → Fin 2} :
    toLex (periodicWord u) < toLex x ↔ toLex (prependWord u x) < toLex x := by
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
  have hshift_per : ∀ m, u.length ≤ m → periodicWord u m = periodicWord u (m - u.length) := by
    intro m hm
    have h1 := congrFun (shift_length_periodicWord u) (m - u.length)
    rw [shift_apply, Nat.add_sub_of_le hm] at h1
    exact h1
  simp only [toLex_lt_toLex_iff]
  constructor
  · rintro ⟨k, hpre, hlt⟩
    refine ⟨k, fun j hj ↦ ?_, ?_⟩
    · rcases lt_or_ge j u.length with hju | hju
      · rw [prependWord_apply_of_lt hju, ← periodicWord_apply_of_lt hju, hpre j hj]
      · rw [prependWord_apply_of_le hju, ← hpre (j - u.length) (by omega), ← hshift_per j hju,
          hpre j hj]
    · rcases lt_or_ge k u.length with hku | hku
      · rwa [prependWord_apply_of_lt hku, ← periodicWord_apply_of_lt hku]
      · rwa [prependWord_apply_of_le hku, ← hpre (k - u.length) (by omega), ← hshift_per k hku]
  · rintro ⟨k, hpre, hlt⟩
    have hpre_per : ∀ j < k, periodicWord u j = x j := by
      intro j hj
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        rcases lt_or_ge j u.length with hju | hju
        · rw [periodicWord_apply_of_lt hju, ← prependWord_apply_of_lt hju (x := x), hpre j hj]
        · rw [hshift_per j hju, ih (j - u.length) (by omega) (by omega),
            ← prependWord_apply_of_le hju (x := x), hpre j hj]
    refine ⟨k, hpre_per, ?_⟩
    rcases lt_or_ge k u.length with hku | hku
    · rwa [periodicWord_apply_of_lt hku, ← prependWord_apply_of_lt hku (x := x)]
    · rwa [hshift_per k hku, hpre_per (k - u.length) (by omega),
        ← prependWord_apply_of_le hku (x := x)]

/-- For a nonempty word `u`, `x < periodicWord u` lexicographically if and only if
`x < prependWord u x` lexicographically. -/
theorem toLex_lt_periodicWord_iff {u : List (Fin 2)} (hu : u ≠ []) {x : ℕ → Fin 2} :
    toLex x < toLex (periodicWord u) ↔ toLex x < toLex (prependWord u x) := by
  have hmap : u.map flipBit ≠ [] := by simpa using hu
  rw [← toLex_flipSeq_lt_iff, flipSeq_periodicWord hu, toLex_periodicWord_lt_iff hmap,
    ← flipSeq_prependWord, toLex_flipSeq_lt_iff]

theorem toLex_periodicWord_le_iff {u : List (Fin 2)} (hu : u ≠ []) {x : ℕ → Fin 2} :
    toLex (periodicWord u) ≤ toLex x ↔ toLex (prependWord u x) ≤ toLex x := by
  rw [← not_lt, ← not_lt]
  exact not_congr (toLex_lt_periodicWord_iff hu)

theorem toLex_le_periodicWord_iff {u : List (Fin 2)} (hu : u ≠ []) {x : ℕ → Fin 2} :
    toLex x ≤ toLex (periodicWord u) ↔ toLex x ≤ toLex (prependWord u x) := by
  rw [← not_lt, ← not_lt]
  exact not_congr (toLex_periodicWord_lt_iff hu)

/-- A binary sequence `x` equals `periodicWord u` (for `u ≠ []`) if and only if
`prependWord u x = x`. -/
theorem periodicWord_eq_iff_prependWord_eq {u : List (Fin 2)} (hu : u ≠ []) {x : ℕ → Fin 2} :
    periodicWord u = x ↔ prependWord u x = x := by
  rw [← toLex_inj, le_antisymm_iff, toLex_periodicWord_le_iff hu, toLex_le_periodicWord_iff hu,
    ← le_antisymm_iff, toLex_inj]

theorem periodicWord_replicate_flatten {u : List (Fin 2)} {k : ℕ} (hk : 1 ≤ k) :
    periodicWord (List.replicate k u).flatten = periodicWord u := by
  rcases eq_or_ne u [] with rfl | hu
  · simp
  · have hfne : (List.replicate k u).flatten ≠ [] :=
      List.ne_nil_of_length_pos (by
        simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
        exact Nat.mul_pos (by omega) (List.length_pos_of_ne_nil hu))
    rw [periodicWord_eq_iff_prependWord_eq hfne]
    clear hfne hk
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]

/-! ### 1b. Topology of open lexicographic intervals and closed-set extrema -/

/-- Strict lexicographic upper rays `{u | toLex a < toLex u}` are open in `ℕ → Fin 2`. -/
theorem isOpen_Ioi_toLex (a : ℕ → Fin 2) : IsOpen {u : ℕ → Fin 2 | toLex a < toLex u} := by
  rw [isOpen_iff_forall_mem_open]
  intro u hu
  rw [mem_ofPred_eq, toLex_lt_toLex_iff] at hu
  rcases hu with ⟨k, hpre, hlt⟩
  refine ⟨SymbolicDynamics.FullShift.cylinder (Finset.range (k + 1)) u, ?_,
    SymbolicDynamics.FullShift.isOpen_cylinder (Finset.range (k + 1)) u, fun _ _ ↦ rfl⟩
  intro v hv
  rw [mem_ofPred_eq, toLex_lt_toLex_iff]
  refine ⟨k, fun j hj ↦ ?_, ?_⟩
  · exact (hpre j hj).trans (hv j (Finset.mem_range.mpr (by omega))).symm
  · rwa [hv k (Finset.mem_range.mpr (by omega))]

/-- Strict lexicographic lower rays `{u | toLex u < toLex b}` are open in `ℕ → Fin 2`. -/
theorem isOpen_Iio_toLex (b : ℕ → Fin 2) : IsOpen {u : ℕ → Fin 2 | toLex u < toLex b} := by
  rw [isOpen_iff_forall_mem_open]
  intro u hu
  rw [mem_ofPred_eq, toLex_lt_toLex_iff] at hu
  rcases hu with ⟨k, hpre, hlt⟩
  refine ⟨SymbolicDynamics.FullShift.cylinder (Finset.range (k + 1)) u, ?_,
    SymbolicDynamics.FullShift.isOpen_cylinder (Finset.range (k + 1)) u, fun _ _ ↦ rfl⟩
  intro v hv
  rw [mem_ofPred_eq, toLex_lt_toLex_iff]
  refine ⟨k, fun j hj ↦ ?_, ?_⟩
  · exact (hv j (Finset.mem_range.mpr (by omega))).trans (hpre j hj)
  · rwa [hv k (Finset.mem_range.mpr (by omega))]

/-- Open lexicographic intervals `{u | toLex a < toLex u ∧ toLex u < toLex b}` are open in the
product topology on `ℕ → Fin 2`. -/
theorem isOpen_lexOpenInterval (a b : ℕ → Fin 2) :
    IsOpen {u : ℕ → Fin 2 | toLex a < toLex u ∧ toLex u < toLex b} :=
  (isOpen_Ioi_toLex a).inter (isOpen_Iio_toLex b)

private theorem exists_mem_prefix_eq_sSup {S : Set (ℕ → Fin 2)} (hne : S.Nonempty) (n : ℕ) :
    ∃ x ∈ S, ∀ j < n, x j = sSup (toLex '' S) j := by
  induction n with
  | zero =>
    rcases hne with ⟨x, hx⟩
    exact ⟨x, hx, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨x₀, hx₀, hpre₀⟩ := ih
    by_cases h1 : ∃ x ∈ S, (∀ j < n, x j = sSup (toLex '' S) j) ∧ x n = 1
    · obtain ⟨x₁, hx₁, hpre₁, hxn₁⟩ := h1
      have hsup1 : sSup (toLex '' S) n = 1 :=
        le_antisymm (fin2_le_one _)
          (hxn₁ ▸ Pi.Lex.le_sSup_apply (s := toLex '' S) ⟨x₁, hx₁, rfl⟩ hpre₁)
      refine ⟨x₁, hx₁, fun j hj ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjn | rfl
      · exact hpre₁ j hjn
      · exact hxn₁.trans hsup1.symm
    · push Not at h1
      have hsup0 : sSup (toLex '' S) n = 0 := by
        refine le_antisymm ?_ (fin2_zero_le _)
        refine Pi.Lex.sSup_apply_le (e := toLex zeroSeq) fun f hf hfpre ↦ ?_
        rcases hf with ⟨y, hyS, rfl⟩
        rcases fin2_eq_zero_or_one (y n) with hy0 | hy1
        · simp [hy0]
        · exact (h1 y hyS hfpre hy1).elim
      have hx₀0 : x₀ n = 0 := by
        rcases fin2_eq_zero_or_one (x₀ n) with h0 | h1'
        · exact h0
        · exact (h1 x₀ hx₀ hpre₀ h1').elim
      refine ⟨x₀, hx₀, fun j hj ↦ ?_⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjn | rfl
      · exact hpre₀ j hjn
      · exact hx₀0.trans hsup0.symm

/-- Every nonempty closed subset `S ⊆ ℕ → Fin 2` contains its lexicographic supremum
`ofLex (sSup (toLex '' S))`. -/
theorem ofLex_sSup_mem_of_isClosed {S : Set (ℕ → Fin 2)} (hS : IsClosed S) (hne : S.Nonempty) :
    ofLex (sSup (toLex '' S)) ∈ S := by
  by_contra hnot
  obtain ⟨U, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem hS hnot
  let N : ℕ := U.sup id + 1
  obtain ⟨x, hxS, hxpre⟩ := exists_mem_prefix_eq_sSup hne N
  have hxcyl : x ∈ SymbolicDynamics.FullShift.cylinder U (ofLex (sSup (toLex '' S))) :=
    fun i hi ↦ hxpre i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  exact hdisj.le_bot ⟨hxcyl, hxS⟩

/-- Every nonempty closed subset `S ⊆ ℕ → Fin 2` attains a lexicographic maximum at
`sSup (toLex '' S)`. -/
theorem isGreatest_sSup_of_isClosed {S : Set (ℕ → Fin 2)} (hS : IsClosed S) (hne : S.Nonempty) :
    IsGreatest (toLex '' S) (sSup (toLex '' S)) :=
  ⟨⟨ofLex (sSup (toLex '' S)), ofLex_sSup_mem_of_isClosed hS hne, rfl⟩,
    fun _ hx ↦ le_sSup hx⟩

/-- Every nonempty closed subset `S ⊆ ℕ → Fin 2` contains its lexicographic infimum
`ofLex (sInf (toLex '' S))`. -/
theorem ofLex_sInf_mem_of_isClosed {S : Set (ℕ → Fin 2)} (hS : IsClosed S) (hne : S.Nonempty) :
    ofLex (sInf (toLex '' S)) ∈ S := by
  have hS' : IsClosed (flipSeq '' S) := by
    have heq : flipSeq '' S = flipSeq ⁻¹' S := by
      ext y; simp [flipSeq_involutive.eq_iff]
    rw [heq]
    exact hS.preimage continuous_flipSeq
  have hmem := ofLex_sSup_mem_of_isClosed hS' (hne.image flipSeq)
  have hEq : flipSeq (ofLex (sSup (toLex '' (flipSeq '' S)))) = ofLex (sInf (toLex '' S)) := by
    rw [← toLex_inj]
    apply le_antisymm
    · refine le_sInf fun e he ↦ ?_
      rcases he with ⟨y, hyS, rfl⟩
      rw [← toLex_flipSeq_le_iff, flipSeq_flipSeq]
      exact le_sSup ⟨flipSeq y, mem_image_of_mem _ hyS, rfl⟩
    · rw [← toLex_flipSeq_le_iff, flipSeq_flipSeq]
      refine sSup_le ?_
      rintro _ ⟨_, ⟨y, hyS, rfl⟩, rfl⟩
      rw [toLex_flipSeq_le_iff]
      exact sInf_le ⟨y, hyS, rfl⟩
  rcases hmem with ⟨z, hzS, hz_eq⟩
  rw [← hEq, ← hz_eq, flipSeq_flipSeq]
  exact hzS

/-- Every nonempty closed subset `S ⊆ ℕ → Fin 2` attains a lexicographic minimum at
`sInf (toLex '' S)`. -/
theorem isLeast_sInf_of_isClosed {S : Set (ℕ → Fin 2)} (hS : IsClosed S) (hne : S.Nonempty) :
    IsLeast (toLex '' S) (sInf (toLex '' S)) :=
  ⟨⟨ofLex (sInf (toLex '' S)), ofLex_sInf_mem_of_isClosed hS hne, rfl⟩,
    fun _ hx ↦ sInf_le hx⟩

/-! ### 2. Binary order-preserving substitutions (`BinSubst`) -/

/-- A binary order-preserving substitution $\varphi$ sending $0$ to a nonempty word starting with
$0$ ($\varphi(0) \in 0\{0,1\}^*$) and $1$ to a nonempty word starting with $1$
($\varphi(1) \in 1\{0,1\}^*$). -/
@[ext]
structure BinSubst where
  /-- Image $\varphi(0)$ of the digit $0$. -/
  w0 : List (Fin 2)
  /-- Image $\varphi(1)$ of the digit $1$. -/
  w1 : List (Fin 2)
  /-- The word $\varphi(0)$ starts with $0$. -/
  hw0 : ∃ t, w0 = 0 :: t
  /-- The word $\varphi(1)$ starts with $1$. -/
  hw1 : ∃ t, w1 = 1 :: t

namespace BinSubst

/-- The identity binary substitution $0 \mapsto 0$, $1 \mapsto 1$. -/
def id : BinSubst where
  w0 := [0]
  w1 := [1]
  hw0 := ⟨[], rfl⟩
  hw1 := ⟨[], rfl⟩

theorem id_def : BinSubst.id = ⟨[0], [1], ⟨[], rfl⟩, ⟨[], rfl⟩⟩ := rfl

instance : Inhabited BinSubst := ⟨BinSubst.id⟩

/-- Image $\varphi(i) \in \{0,1\}^+$ of a single digit `i : Fin 2`. -/
def word (φ : BinSubst) (i : Fin 2) : List (Fin 2) :=
  if i = 0 then φ.w0 else φ.w1

theorem word_def (φ : BinSubst) (i : Fin 2) :
    φ.word i = if i = 0 then φ.w0 else φ.w1 := rfl

@[simp, grind =]
theorem word_zero (φ : BinSubst) : φ.word 0 = φ.w0 := rfl

@[simp, grind =]
theorem word_one (φ : BinSubst) : φ.word 1 = φ.w1 := rfl

theorem one_le_length_word (φ : BinSubst) (i : Fin 2) : 1 ≤ (φ.word i).length := by
  fin_cases i
  · obtain ⟨t, ht⟩ := φ.hw0; simp [ht]
  · obtain ⟨t, ht⟩ := φ.hw1; simp [ht]

theorem length_word_pos (φ : BinSubst) (i : Fin 2) : 0 < (φ.word i).length :=
  φ.one_le_length_word i

theorem word_ne_nil (φ : BinSubst) (i : Fin 2) : φ.word i ≠ [] :=
  List.ne_nil_of_length_pos (φ.length_word_pos i)

@[simp]
theorem getElem_word_zero (φ : BinSubst) (i : Fin 2) :
    (φ.word i)[0]'(φ.length_word_pos i) = i := by
  fin_cases i
  · obtain ⟨t, ht⟩ := φ.hw0; simp [ht]
  · obtain ⟨t, ht⟩ := φ.hw1; simp [ht]

/-- Action of a binary substitution $\varphi$ on finite words by concatenation. -/
def evalWord (φ : BinSubst) (u : List (Fin 2)) : List (Fin 2) :=
  u.flatMap φ.word

theorem evalWord_def (φ : BinSubst) (u : List (Fin 2)) :
    φ.evalWord u = u.flatMap φ.word := rfl

@[simp, grind =]
theorem evalWord_nil (φ : BinSubst) : φ.evalWord [] = [] := rfl

@[simp, grind =]
theorem evalWord_cons (φ : BinSubst) (a : Fin 2) (u : List (Fin 2)) :
    φ.evalWord (a :: u) = φ.word a ++ φ.evalWord u := rfl

theorem evalWord_singleton (φ : BinSubst) (a : Fin 2) :
    φ.evalWord [a] = φ.word a := by
  simp [evalWord]

@[simp]
theorem evalWord_append (φ : BinSubst) (u v : List (Fin 2)) :
    φ.evalWord (u ++ v) = φ.evalWord u ++ φ.evalWord v := by
  simp [evalWord]

theorem length_le_length_evalWord (φ : BinSubst) (u : List (Fin 2)) :
    u.length ≤ (φ.evalWord u).length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [evalWord_cons, List.length_append, List.length_cons]
    have := φ.one_le_length_word a
    omega

theorem evalWord_ne_nil {φ : BinSubst} {u : List (Fin 2)} (hu : u ≠ []) :
    φ.evalWord u ≠ [] :=
  List.ne_nil_of_length_pos <|
    (List.length_pos_of_ne_nil hu).trans_le (φ.length_le_length_evalWord u)

theorem evalWord_isPrefix_of_isPrefix (φ : BinSubst) {u v : List (Fin 2)} (h : u <+: v) :
    φ.evalWord u <+: φ.evalWord v := by
  obtain ⟨w, rfl⟩ := h
  rw [evalWord_append]
  exact List.prefix_append _ _

theorem lt_length_evalWord_prefixList_succ (φ : BinSubst) (x : ℕ → Fin 2) (n : ℕ) :
    n < (φ.evalWord (prefixList x (n + 1))).length := by
  have := φ.length_le_length_evalWord (prefixList x (n + 1))
  simp at this
  omega

/-- Infinite-sequence action $\varphi : \{0,1\}^{\mathbb{N}} \to \{0,1\}^{\mathbb{N}}$ of a binary
substitution, concatenating $\varphi(x_0)\varphi(x_1)\cdots$. -/
def evalSeq (φ : BinSubst) (x : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  (φ.evalWord (prefixList x (n + 1)))[n]'(φ.lt_length_evalWord_prefixList_succ x n)

theorem evalSeq_def (φ : BinSubst) (x : ℕ → Fin 2) (n : ℕ) :
    φ.evalSeq x n =
      (φ.evalWord (prefixList x (n + 1)))[n]'(φ.lt_length_evalWord_prefixList_succ x n) :=
  rfl

theorem evalSeq_eq_getElem_evalWord (φ : BinSubst) (x : ℕ → Fin 2) {m n : ℕ}
    (hn : n < (φ.evalWord (prefixList x m)).length) :
    φ.evalSeq x n = (φ.evalWord (prefixList x m))[n] := by
  rcases le_or_gt m (n + 1) with hle | hgt
  · have hpref := φ.evalWord_isPrefix_of_isPrefix (prefixList_isPrefix_of_le x hle)
    exact (hpref.getElem hn).symm
  · have hpref := φ.evalWord_isPrefix_of_isPrefix (prefixList_isPrefix_of_le x hgt.le)
    exact hpref.getElem (φ.lt_length_evalWord_prefixList_succ x n)

@[simp]
theorem evalSeq_zero (φ : BinSubst) (x : ℕ → Fin 2) : φ.evalSeq x 0 = x 0 := by
  have h1 : prefixList x 1 = [x 0] := by simp [prefixList_succ]
  simp [evalSeq_def, h1]

@[simp, grind =]
theorem evalSeq_prependWord (φ : BinSubst) (w : List (Fin 2)) (x : ℕ → Fin 2) :
    φ.evalSeq (prependWord w x) = prependWord (φ.evalWord w) (φ.evalSeq x) := by
  ext n
  have hsplit : ∀ k, prefixList (prependWord w x) (w.length + k) = w ++ prefixList x k := by
    intro k
    rw [prefixList_add, prefixList_prependWord_length, shift_length_prependWord]
  rcases lt_or_ge n (φ.evalWord w).length with hn | hn
  · have hn' : n < (φ.evalWord (prefixList (prependWord w x) w.length)).length := by
      simpa using hn
    rw [φ.evalSeq_eq_getElem_evalWord _ hn', prependWord_apply_of_lt hn]
    simp
  · let k := n - (φ.evalWord w).length + 1
    have hkx : n - (φ.evalWord w).length < (φ.evalWord (prefixList x k)).length := by
      have := φ.length_le_length_evalWord (prefixList x k)
      simp at this
      omega
    have hn_tot : n < (φ.evalWord (prefixList (prependWord w x) (w.length + k))).length := by
      rw [hsplit k, evalWord_append, List.length_append]
      omega
    rw [φ.evalSeq_eq_getElem_evalWord _ hn_tot, prependWord_apply_of_le hn,
      φ.evalSeq_eq_getElem_evalWord x hkx]
    simp only [hsplit k, evalWord_append]
    rw [List.getElem_append_right hn]

@[simp]
theorem prefixList_evalSeq_length_evalWord (φ : BinSubst) (x : ℕ → Fin 2) (m : ℕ) :
    prefixList (φ.evalSeq x) (φ.evalWord (prefixList x m)).length =
      φ.evalWord (prefixList x m) := by
  have h := prefixList_prependWord_length (φ.evalWord (prefixList x m)) (φ.evalSeq (shift m x))
  rwa [← evalSeq_prependWord, prependWord_prefixList_shift] at h

theorem evalSeq_periodicWord (φ : BinSubst) {u : List (Fin 2)} (hu : u ≠ []) :
    φ.evalSeq (periodicWord u) = periodicWord (φ.evalWord u) := by
  symm
  rw [periodicWord_eq_iff_prependWord_eq (φ.evalWord_ne_nil hu), ← evalSeq_prependWord,
    prependWord_periodicWord]

@[simp]
theorem evalSeq_zeroSeq (φ : BinSubst) : φ.evalSeq zeroSeq = periodicWord φ.w0 := by
  simpa using φ.evalSeq_periodicWord (u := [0]) (by simp)

@[simp]
theorem evalSeq_oneSeq (φ : BinSubst) : φ.evalSeq oneSeq = periodicWord φ.w1 := by
  simpa using φ.evalSeq_periodicWord (u := [1]) (by simp)

@[fun_prop]
theorem continuous_evalSeq (φ : BinSubst) : Continuous φ.evalSeq := by
  refine continuous_pi fun n ↦ ?_
  let f : (Fin (n + 1) → Fin 2) → Fin 2 := fun z ↦
    (φ.evalWord (List.ofFn z))[n]'(by
      have := φ.length_le_length_evalWord (List.ofFn z)
      rw [List.length_ofFn] at this
      omega)
  have hf : Continuous f := continuous_of_discreteTopology
  exact hf.comp (continuous_pi fun i : Fin (n + 1) ↦ continuous_apply i.1)

private theorem toLex_evalSeq_lt_of_lt (φ : BinSubst) {x y : ℕ → Fin 2}
    (hxy : toLex x < toLex y) : toLex (φ.evalSeq x) < toLex (φ.evalSeq y) := by
  rw [toLex_lt_toLex_iff] at hxy
  rcases hxy with ⟨k, hpre, hlt⟩
  have hpref : prefixList x k = prefixList y k :=
    List.ext_getElem (by simp) fun i hi1 _ ↦ by
      rw [getElem_prefixList, getElem_prefixList]
      exact hpre i (by simpa using hi1)
  conv_lhs => rw [← prependWord_prefixList_shift x k]
  conv_rhs => rw [← prependWord_prefixList_shift y k]
  rw [hpref, evalSeq_prependWord, evalSeq_prependWord, toLex_prependWord_lt_iff, toLex_lt_toLex_iff]
  exact ⟨0, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, by simpa using hlt⟩

/-- Every binary substitution $\varphi$ with $\varphi(0) \in 0\{0,1\}^*$ and
$\varphi(1) \in 1\{0,1\}^*$ is strictly lexicographically monotone on `ℕ → Fin 2`. -/
@[simp]
theorem toLex_evalSeq_lt_iff (φ : BinSubst) {x y : ℕ → Fin 2} :
    toLex (φ.evalSeq x) < toLex (φ.evalSeq y) ↔ toLex x < toLex y := by
  refine ⟨fun h ↦ ?_, φ.toLex_evalSeq_lt_of_lt⟩
  rcases lt_trichotomy (toLex x) (toLex y) with hlt | heq | hgt
  · exact hlt
  · rw [toLex_inj.mp heq] at h
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (φ.toLex_evalSeq_lt_of_lt hgt)).elim

@[simp]
theorem toLex_evalSeq_le_iff (φ : BinSubst) {x y : ℕ → Fin 2} :
    toLex (φ.evalSeq x) ≤ toLex (φ.evalSeq y) ↔ toLex x ≤ toLex y :=
  le_iff_le_iff_lt_iff_lt.mpr φ.toLex_evalSeq_lt_iff

theorem evalSeq_injective (φ : BinSubst) : Injective φ.evalSeq := fun x y h ↦ by
  rw [← toLex_inj]
  exact le_antisymm ((φ.toLex_evalSeq_le_iff).mp (by rw [h]))
    ((φ.toLex_evalSeq_le_iff).mp (by rw [h]))

@[simp]
theorem evalSeq_inj (φ : BinSubst) {x y : ℕ → Fin 2} :
    φ.evalSeq x = φ.evalSeq y ↔ x = y :=
  φ.evalSeq_injective.eq_iff

end BinSubst

/-! ### 3. Open-hole subshift, extrema, admissible pairs, and witness checks -/

/-- The open-hole shift set $\Omega_{\mathbf{a},\mathbf{b}}$ of binary sequences whose shifts
avoid the open lexicographic interval ${]\mathbf{a}, \mathbf{b}[}$. -/
def holeShift (a b : ℕ → Fin 2) : Set (ℕ → Fin 2) :=
  {x | ∀ n : ℕ, ¬ (toLex a < toLex (shift n x) ∧ toLex (shift n x) < toLex b)}

theorem holeShift_def (a b : ℕ → Fin 2) :
    holeShift a b =
      {x | ∀ n : ℕ, ¬ (toLex a < toLex (shift n x) ∧ toLex (shift n x) < toLex b)} := rfl

@[grind =]
theorem mem_holeShift_iff {a b x : ℕ → Fin 2} :
    x ∈ holeShift a b ↔
      ∀ n : ℕ, ¬ (toLex a < toLex (shift n x) ∧ toLex (shift n x) < toLex b) := Iff.rfl

theorem mem_holeShift_iff_le_or_le {a b x : ℕ → Fin 2} :
    x ∈ holeShift a b ↔ ∀ n : ℕ, toLex (shift n x) ≤ toLex a ∨ toLex b ≤ toLex (shift n x) :=
  forall_congr' fun _ ↦ by simp only [not_and_or, not_toLex_lt_iff]

theorem holeShift_mono {a b a' b' : ℕ → Fin 2} (ha : toLex a' ≤ toLex a)
    (hb : toLex b ≤ toLex b') : holeShift a' b' ⊆ holeShift a b := fun _ hx n ⟨h1, h2⟩ ↦
  hx n ⟨ha.trans_lt h1, h2.trans_le hb⟩

theorem holeShift_eq_univ_of_le {a b : ℕ → Fin 2} (hba : toLex b ≤ toLex a) :
    holeShift a b = univ :=
  eq_univ_of_forall fun _ _ ⟨h1, h2⟩ ↦ (h1.trans h2).not_ge hba

/-- Every open-hole shift set $\Omega_{\mathbf{a},\mathbf{b}}$ is closed in the product topology on
`ℕ → Fin 2`. -/
theorem isClosed_holeShift (a b : ℕ → Fin 2) : IsClosed (holeShift a b) := by
  have heq : holeShift a b =
      ⋂ n : ℕ, shift n ⁻¹' {u : ℕ → Fin 2 | toLex a < toLex u ∧ toLex u < toLex b}ᶜ := by
    ext x; simp [holeShift]
  rw [heq]
  exact isClosed_iInter fun n ↦ (isOpen_lexOpenInterval a b).isClosed_compl.preimage
    (continuous_shift n)

/-- Every open-hole shift set $\Omega_{\mathbf{a},\mathbf{b}}$ is invariant under `shift k`. -/
theorem mapsTo_shift_holeShift (a b : ℕ → Fin 2) (k : ℕ) :
    MapsTo (shift k) (holeShift a b) (holeShift a b) := fun x hx n ↦ by
  rw [← shift_add]
  exact hx (k + n)

/-- Bundled one-sided subshift structure on $\Omega_{\mathbf{a},\mathbf{b}}$. -/
def holeSubshift (a b : ℕ → Fin 2) : Subshift (Fin 2) ℕ where
  carrier := holeShift a b
  isClosed := isClosed_holeShift a b
  mapsTo := mapsTo_shift_holeShift a b

theorem holeSubshift_def (a b : ℕ → Fin 2) :
    holeSubshift a b = ⟨holeShift a b, isClosed_holeShift a b, mapsTo_shift_holeShift a b⟩ := rfl

@[simp, norm_cast]
theorem coe_holeSubshift (a b : ℕ → Fin 2) :
    ((holeSubshift a b : Subshift (Fin 2) ℕ) : Set (ℕ → Fin 2)) = holeShift a b := rfl

@[simp, grind =]
theorem mem_holeSubshift_iff {a b x : ℕ → Fin 2} :
    x ∈ holeSubshift a b ↔ x ∈ holeShift a b := Iff.rfl

@[simp]
theorem zeroSeq_mem_holeShift (a b : ℕ → Fin 2) : zeroSeq ∈ holeShift a b := fun n ⟨h1, _⟩ ↦ by
  rw [shift_zeroSeq] at h1
  exact h1.not_ge (toLex_zeroSeq_le a)

@[simp]
theorem oneSeq_mem_holeShift (a b : ℕ → Fin 2) : oneSeq ∈ holeShift a b := fun n ⟨_, h2⟩ ↦ by
  rw [shift_oneSeq] at h2
  exact h2.not_ge (le_toLex_oneSeq b)

theorem holeShift_nonempty (a b : ℕ → Fin 2) : (holeShift a b).Nonempty :=
  ⟨zeroSeq, zeroSeq_mem_holeShift a b⟩

theorem isCompact_holeShift (a b : ℕ → Fin 2) : IsCompact (holeShift a b) :=
  (isClosed_holeShift a b).isCompact

@[simp]
theorem mem_holeShift_flipSeq_iff {a b x : ℕ → Fin 2} :
    flipSeq x ∈ holeShift (flipSeq b) (flipSeq a) ↔ x ∈ holeShift a b := by
  simp only [mem_holeShift_iff, shift_flipSeq, toLex_flipSeq_lt_iff, and_comm]

theorem image_flipSeq_holeShift (a b : ℕ → Fin 2) :
    flipSeq '' holeShift a b = holeShift (flipSeq b) (flipSeq a) := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨flipSeq y, ?_, flipSeq_flipSeq y⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_holeShift_flipSeq_iff.mpr hx
  · rwa [← mem_holeShift_flipSeq_iff, flipSeq_flipSeq]

/-- When `a 0 = 0` and `b 0 = 1`, membership in `holeShift a b` is equivalent to `shift n x ≤ a`
whenever `x n = 0` and `b ≤ shift n x` whenever `x n = 1`. -/
theorem mem_holeShift_iff_of_zero_one {a b x : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1) :
    x ∈ holeShift a b ↔
      (∀ n, x n = 0 → toLex (shift n x) ≤ toLex a) ∧
        (∀ n, x n = 1 → toLex b ≤ toLex (shift n x)) := by
  rw [mem_holeShift_iff_le_or_le]
  refine ⟨fun h ↦ ⟨fun n hxn ↦ (h n).resolve_right ?_, fun n hxn ↦ (h n).resolve_left ?_⟩,
    fun ⟨h0, h1⟩ n ↦ ?_⟩
  · refine not_le_of_gt (toLex_lt_of_prefix_eq (k := 0) (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) ?_)
    simp [hxn, hb0]
  · refine not_le_of_gt (toLex_lt_of_prefix_eq (k := 0) (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) ?_)
    simp [ha0, hxn]
  · rcases fin2_eq_zero_or_one (x n) with hxn | hxn
    · exact .inl (h0 n hxn)
    · exact .inr (h1 n hxn)

/-- The cylinder $[w]_{\mathbf{a},\mathbf{b}} = \Omega_{\mathbf{a},\mathbf{b}} \cap
w\{0,1\}^\infty$ of a finite word `w` inside `holeShift a b`. -/
def holeCyl (a b : ℕ → Fin 2) (w : List (Fin 2)) : Set (ℕ → Fin 2) :=
  holeShift a b ∩ wordCylinder w

theorem holeCyl_def (a b : ℕ → Fin 2) (w : List (Fin 2)) :
    holeCyl a b w = holeShift a b ∩ wordCylinder w := rfl

@[simp, grind =]
theorem mem_holeCyl_iff {a b : ℕ → Fin 2} {w : List (Fin 2)} {x : ℕ → Fin 2} :
    x ∈ holeCyl a b w ↔ x ∈ holeShift a b ∧ x ∈ wordCylinder w := Iff.rfl

theorem isClosed_holeCyl (a b : ℕ → Fin 2) (w : List (Fin 2)) : IsClosed (holeCyl a b w) :=
  (isClosed_holeShift a b).inter (isClosed_wordCylinder w)

theorem isCompact_holeCyl (a b : ℕ → Fin 2) (w : List (Fin 2)) : IsCompact (holeCyl a b w) :=
  (isClosed_holeCyl a b w).isCompact

/-- The length-`n` prefix language $L_{\mathbf{a},\mathbf{b},n}$ of
$\Omega_{\mathbf{a},\mathbf{b}}$, defined as `prefixBlocks (holeShift a b) n`. -/
def holeLang (a b : ℕ → Fin 2) (n : ℕ) : Set (Fin n → Fin 2) :=
  prefixBlocks (holeShift a b) n

theorem holeLang_def (a b : ℕ → Fin 2) (n : ℕ) :
    holeLang a b n = prefixBlocks (holeShift a b) n := rfl

@[grind =]
theorem mem_holeLang_iff {a b : ℕ → Fin 2} {n : ℕ} {w : Fin n → Fin 2} :
    w ∈ holeLang a b n ↔ ∃ x ∈ holeShift a b, (fun i : Fin n ↦ x i.1) = w := Iff.rfl

/-- Characterization of $L_{\mathbf{a},\mathbf{b},n}$ as those words of length `n` whose cylinder
in $\Omega_{\mathbf{a},\mathbf{b}}$ is nonempty. -/
theorem mem_holeLang_iff_holeCyl_nonempty {a b : ℕ → Fin 2} {n : ℕ} {w : Fin n → Fin 2} :
    w ∈ holeLang a b n ↔ (holeCyl a b (List.ofFn w)).Nonempty := by
  rw [mem_holeLang_iff]
  refine ⟨fun ⟨x, hx, hxw⟩ ↦ ⟨x, hx, mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩,
    fun ⟨x, hx, hcyl⟩ ↦ ⟨x, hx, funext fun i ↦ ?_⟩⟩
  · rw [List.length_ofFn] at hi
    simpa [List.getElem_ofFn] using congrFun hxw ⟨i, hi⟩
  · simpa [List.getElem_ofFn] using mem_wordCylinder_iff.mp hcyl i.1 (by simp)

theorem holeLang_eq_setOf_holeCyl_nonempty (a b : ℕ → Fin 2) (n : ℕ) :
    holeLang a b n = {w : Fin n → Fin 2 | (holeCyl a b (List.ofFn w)).Nonempty} :=
  Set.ext fun _ ↦ mem_holeLang_iff_holeCyl_nonempty

@[simp]
theorem mem_holeLang_flipSeq_iff {a b : ℕ → Fin 2} {n : ℕ} {w : Fin n → Fin 2} :
    flipBit ∘ w ∈ holeLang (flipSeq b) (flipSeq a) n ↔ w ∈ holeLang a b n := by
  simp only [mem_holeLang_iff]
  refine ⟨fun ⟨y, hy, hyw⟩ ↦ ⟨flipSeq y, ?_, funext fun i ↦ ?_⟩,
    fun ⟨x, hx, hxw⟩ ↦ ⟨flipSeq x, mem_holeShift_flipSeq_iff.mpr hx, funext fun i ↦ ?_⟩⟩
  · rwa [← mem_holeShift_flipSeq_iff, flipSeq_flipSeq]
  · have h := congrFun hyw i
    simpa [comp_apply] using congrArg flipBit h
  · simp [← hxw]

/-- The decomposition word set $Q_{\mathbf{a},\mathbf{b},n} = \{w \in L_{\mathbf{a},\mathbf{b},n} :
w\mathbf{a}, w\mathbf{b} \in \Omega_{\mathbf{a},\mathbf{b}}\}$. -/
def holeDecompSet (a b : ℕ → Fin 2) (n : ℕ) : Set (Fin n → Fin 2) :=
  {w ∈ holeLang a b n |
    prependWord (List.ofFn w) a ∈ holeShift a b ∧ prependWord (List.ofFn w) b ∈ holeShift a b}

theorem holeDecompSet_def (a b : ℕ → Fin 2) (n : ℕ) :
    holeDecompSet a b n =
      {w ∈ holeLang a b n | prependWord (List.ofFn w) a ∈ holeShift a b ∧
        prependWord (List.ofFn w) b ∈ holeShift a b} := rfl

@[grind =]
theorem mem_holeDecompSet_iff {a b : ℕ → Fin 2} {n : ℕ} {w : Fin n → Fin 2} :
    w ∈ holeDecompSet a b n ↔ w ∈ holeLang a b n ∧
      prependWord (List.ofFn w) a ∈ holeShift a b ∧
        prependWord (List.ofFn w) b ∈ holeShift a b := Iff.rfl

@[simp]
theorem mem_holeDecompSet_flipSeq_iff {a b : ℕ → Fin 2} {n : ℕ} {w : Fin n → Fin 2} :
    flipBit ∘ w ∈ holeDecompSet (flipSeq b) (flipSeq a) n ↔ w ∈ holeDecompSet a b n := by
  have hmap : List.ofFn (flipBit ∘ w) = (List.ofFn w).map flipBit := by
    rw [List.map_ofFn]
  rw [mem_holeDecompSet_iff, mem_holeDecompSet_iff, mem_holeLang_flipSeq_iff, hmap,
    ← flipSeq_prependWord, ← flipSeq_prependWord, mem_holeShift_flipSeq_iff,
    mem_holeShift_flipSeq_iff, and_comm (a := prependWord (List.ofFn w) b ∈ holeShift a b)]

/-- The extremal left sequence $\ell(\mathbf{a},\mathbf{b}) =
\max\{\mathbf{u} \in \Omega_{\mathbf{a},\mathbf{b}} : \mathbf{u} \preceq \mathbf{a}\}$. -/
def leftExt (a b : ℕ → Fin 2) : ℕ → Fin 2 :=
  ofLex (sSup (toLex '' {u ∈ holeShift a b | toLex u ≤ toLex a}))

theorem leftExt_def (a b : ℕ → Fin 2) :
    leftExt a b = ofLex (sSup (toLex '' {u ∈ holeShift a b | toLex u ≤ toLex a})) := rfl

/-- The extremal right sequence $r(\mathbf{a},\mathbf{b}) =
\min\{\mathbf{u} \in \Omega_{\mathbf{a},\mathbf{b}} : \mathbf{b} \preceq \mathbf{u}\}$. -/
def rightExt (a b : ℕ → Fin 2) : ℕ → Fin 2 :=
  ofLex (sInf (toLex '' {u ∈ holeShift a b | toLex b ≤ toLex u}))

theorem rightExt_def (a b : ℕ → Fin 2) :
    rightExt a b = ofLex (sInf (toLex '' {u ∈ holeShift a b | toLex b ≤ toLex u})) := rfl

private theorem isClosed_holeShift_inter_le (a b : ℕ → Fin 2) :
    IsClosed {u ∈ holeShift a b | toLex u ≤ toLex a} := by
  have heq : {u ∈ holeShift a b | toLex u ≤ toLex a} =
      holeShift a b ∩ {u : ℕ → Fin 2 | toLex a < toLex u}ᶜ := by
    ext u
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_toLex_lt_iff]
  rw [heq]
  exact (isClosed_holeShift a b).inter (isOpen_Ioi_toLex a).isClosed_compl

private theorem isClosed_holeShift_inter_ge (a b : ℕ → Fin 2) :
    IsClosed {u ∈ holeShift a b | toLex b ≤ toLex u} := by
  have heq : {u ∈ holeShift a b | toLex b ≤ toLex u} =
      holeShift a b ∩ {u : ℕ → Fin 2 | toLex u < toLex b}ᶜ := by
    ext u
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_toLex_lt_iff]
  rw [heq]
  exact (isClosed_holeShift a b).inter (isOpen_Iio_toLex b).isClosed_compl

/-- `leftExt a b` attains the lexicographic maximum of `{u ∈ holeShift a b | toLex u ≤ toLex a}`. -/
theorem isGreatest_leftExt (a b : ℕ → Fin 2) :
    IsGreatest (toLex '' {u ∈ holeShift a b | toLex u ≤ toLex a}) (toLex (leftExt a b)) :=
  isGreatest_sSup_of_isClosed (isClosed_holeShift_inter_le a b)
    ⟨zeroSeq, zeroSeq_mem_holeShift a b, toLex_zeroSeq_le a⟩

@[simp]
theorem leftExt_mem_holeShift (a b : ℕ → Fin 2) : leftExt a b ∈ holeShift a b := by
  rcases (isGreatest_leftExt a b).1 with ⟨u, hu, heq⟩
  rw [← toLex_inj.mp heq]
  exact hu.1

theorem toLex_leftExt_le (a b : ℕ → Fin 2) : toLex (leftExt a b) ≤ toLex a := by
  rcases (isGreatest_leftExt a b).1 with ⟨u, hu, heq⟩
  rw [← heq]
  exact hu.2

theorem le_toLex_leftExt {a b u : ℕ → Fin 2} (hu : u ∈ holeShift a b) (hle : toLex u ≤ toLex a) :
    toLex u ≤ toLex (leftExt a b) :=
  (isGreatest_leftExt a b).2 ⟨u, ⟨hu, hle⟩, rfl⟩

@[simp]
theorem leftExt_eq_self_iff {a b : ℕ → Fin 2} : leftExt a b = a ↔ a ∈ holeShift a b :=
  ⟨fun h ↦ by have hm := leftExt_mem_holeShift a b; nth_rw 1 [h] at hm; exact hm,
    fun ha ↦ toLex_inj.mp (le_antisymm (toLex_leftExt_le a b) (le_toLex_leftExt ha le_rfl))⟩

/-- `rightExt a b` attains the lexicographic minimum of
`{u ∈ holeShift a b | toLex b ≤ toLex u}`. -/
theorem isLeast_rightExt (a b : ℕ → Fin 2) :
    IsLeast (toLex '' {u ∈ holeShift a b | toLex b ≤ toLex u}) (toLex (rightExt a b)) :=
  isLeast_sInf_of_isClosed (isClosed_holeShift_inter_ge a b)
    ⟨oneSeq, oneSeq_mem_holeShift a b, le_toLex_oneSeq b⟩

@[simp]
theorem rightExt_mem_holeShift (a b : ℕ → Fin 2) : rightExt a b ∈ holeShift a b := by
  rcases (isLeast_rightExt a b).1 with ⟨u, hu, heq⟩
  rw [← toLex_inj.mp heq]
  exact hu.1

theorem toLex_le_rightExt (a b : ℕ → Fin 2) : toLex b ≤ toLex (rightExt a b) := by
  rcases (isLeast_rightExt a b).1 with ⟨u, hu, heq⟩
  rw [← heq]
  exact hu.2

theorem toLex_rightExt_le {a b u : ℕ → Fin 2} (hu : u ∈ holeShift a b) (hge : toLex b ≤ toLex u) :
    toLex (rightExt a b) ≤ toLex u :=
  (isLeast_rightExt a b).2 ⟨u, ⟨hu, hge⟩, rfl⟩

@[simp]
theorem rightExt_eq_self_iff {a b : ℕ → Fin 2} : rightExt a b = b ↔ b ∈ holeShift a b :=
  ⟨fun h ↦ by have hm := rightExt_mem_holeShift a b; nth_rw 1 [h] at hm; exact hm,
    fun hb ↦ toLex_inj.mp (le_antisymm (toLex_rightExt_le hb le_rfl) (toLex_le_rightExt a b))⟩

@[simp]
theorem flipSeq_leftExt (a b : ℕ → Fin 2) :
    flipSeq (leftExt a b) = rightExt (flipSeq b) (flipSeq a) := by
  rw [← toLex_inj]
  apply le_antisymm
  · rw [← toLex_flipSeq_le_iff, flipSeq_flipSeq]
    refine le_toLex_leftExt ?_ ?_
    · rw [← mem_holeShift_flipSeq_iff, flipSeq_flipSeq]
      exact rightExt_mem_holeShift (flipSeq b) (flipSeq a)
    · rw [← toLex_flipSeq_le_iff, flipSeq_flipSeq]
      exact toLex_le_rightExt (flipSeq b) (flipSeq a)
  · refine toLex_rightExt_le (mem_holeShift_flipSeq_iff.mpr (leftExt_mem_holeShift a b)) ?_
    rw [toLex_flipSeq_le_iff]
    exact toLex_leftExt_le a b

@[simp]
theorem flipSeq_rightExt (a b : ℕ → Fin 2) :
    flipSeq (rightExt a b) = leftExt (flipSeq b) (flipSeq a) := by
  rw [← flipSeq_inj, flipSeq_flipSeq, flipSeq_leftExt, flipSeq_flipSeq, flipSeq_flipSeq]

@[simp]
theorem leftExt_zero_of_zero {a b : ℕ → Fin 2} (ha0 : a 0 = 0) : leftExt a b 0 = 0 :=
  le_antisymm (ha0 ▸ Pi.apply_le_of_toLex (toLex_leftExt_le a b)
    fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) (fin2_zero_le _)

@[simp]
theorem rightExt_zero_of_one {a b : ℕ → Fin 2} (hb0 : b 0 = 1) : rightExt a b 0 = 1 :=
  le_antisymm (fin2_le_one _) (hb0 ▸ Pi.apply_le_of_toLex (toLex_le_rightExt a b)
    fun _ hj ↦ (Nat.not_lt_zero _ hj).elim)

/-- The set $W = \{(\mathbf{a},\mathbf{b}) \in 0\{0,1\}^\infty \times 1\{0,1\}^\infty :
\mathbf{a}, \mathbf{b} \in \Omega_{\mathbf{a},\mathbf{b}}\}$ of admissible endpoint pairs. -/
def admissiblePairs : Set ((ℕ → Fin 2) × (ℕ → Fin 2)) :=
  {p | p.1 0 = 0 ∧ p.2 0 = 1 ∧ p.1 ∈ holeShift p.1 p.2 ∧ p.2 ∈ holeShift p.1 p.2}

theorem admissiblePairs_def :
    admissiblePairs =
      {p | p.1 0 = 0 ∧ p.2 0 = 1 ∧ p.1 ∈ holeShift p.1 p.2 ∧ p.2 ∈ holeShift p.1 p.2} := rfl

@[grind =]
theorem mem_admissiblePairs_iff {a b : ℕ → Fin 2} :
    (a, b) ∈ admissiblePairs ↔ a 0 = 0 ∧ b 0 = 1 ∧ a ∈ holeShift a b ∧ b ∈ holeShift a b :=
  Iff.rfl

theorem toLex_lt_of_zero_one {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1) :
    toLex a < toLex b :=
  toLex_lt_of_prefix_eq (k := 0) (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) (by simp [ha0, hb0])

theorem toLex_lt_of_mem_admissiblePairs {a b : ℕ → Fin 2} (h : (a, b) ∈ admissiblePairs) :
    toLex a < toLex b :=
  toLex_lt_of_zero_one h.1 h.2.1

@[simp]
theorem flipSeq_mem_admissiblePairs_iff {a b : ℕ → Fin 2} :
    (flipSeq b, flipSeq a) ∈ admissiblePairs ↔ (a, b) ∈ admissiblePairs := by
  simp only [mem_admissiblePairs_iff, flipSeq_apply, flipBit_eq_zero_iff, flipBit_eq_one_iff,
    mem_holeShift_flipSeq_iff]
  tauto

/-- Replacing endpoints $(\mathbf{a},\mathbf{b})$ by their extrema
$(\ell(\mathbf{a},\mathbf{b}), r(\mathbf{a},\mathbf{b}))$ leaves the open-hole subshift
$\Omega_{\mathbf{a},\mathbf{b}}$ unchanged. -/
@[simp]
theorem holeShift_leftExt_rightExt (a b : ℕ → Fin 2) :
    holeShift (leftExt a b) (rightExt a b) = holeShift a b := by
  refine Subset.antisymm
    (holeShift_mono (toLex_leftExt_le a b) (toLex_le_rightExt a b)) fun x hx ↦ ?_
  rw [mem_holeShift_iff_le_or_le]
  intro n
  have hsh : shift n x ∈ holeShift a b := mapsTo_shift_holeShift a b n hx
  rcases mem_holeShift_iff_le_or_le.mp hx n with hle | hge
  · exact .inl (le_toLex_leftExt hsh hle)
  · exact .inr (toLex_rightExt_le hsh hge)

theorem leftExt_mem_holeShift_leftExt_rightExt (a b : ℕ → Fin 2) :
    leftExt a b ∈ holeShift (leftExt a b) (rightExt a b) := by
  rw [holeShift_leftExt_rightExt]
  exact leftExt_mem_holeShift a b

theorem rightExt_mem_holeShift_leftExt_rightExt (a b : ℕ → Fin 2) :
    rightExt a b ∈ holeShift (leftExt a b) (rightExt a b) := by
  rw [holeShift_leftExt_rightExt]
  exact rightExt_mem_holeShift a b

/-- Whenever $\mathbf{a} \in 0\{0,1\}^\infty$ and $\mathbf{b} \in 1\{0,1\}^\infty$, the extremal
pair $(\ell(\mathbf{a},\mathbf{b}), r(\mathbf{a},\mathbf{b}))$ belongs to $W$. -/
theorem leftExt_rightExt_mem_admissiblePairs {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1) :
    (leftExt a b, rightExt a b) ∈ admissiblePairs :=
  ⟨leftExt_zero_of_zero ha0, rightExt_zero_of_one hb0,
    leftExt_mem_holeShift_leftExt_rightExt a b, rightExt_mem_holeShift_leftExt_rightExt a b⟩

/-- Positive witness for `admissiblePairs`: `(zeroSeq, oneSeq) ∈ admissiblePairs`. -/
theorem zeroSeq_oneSeq_mem_admissiblePairs : (zeroSeq, oneSeq) ∈ admissiblePairs :=
  ⟨rfl, rfl, zeroSeq_mem_holeShift zeroSeq oneSeq, oneSeq_mem_holeShift zeroSeq oneSeq⟩

/-- Nontrivial periodic positive witness for `admissiblePairs`:
`((01)^\infty, (10)^\infty) ∈ admissiblePairs`. -/
theorem periodicWord_01_10_mem_admissiblePairs :
    (periodicWord [0, 1], periodicWord [1, 0]) ∈ admissiblePairs := by
  have ha0 : periodicWord [0, 1] 0 = 0 := rfl
  have hb0 : periodicWord [1, 0] 0 = 1 := rfl
  have hsh1_a : shift 1 (periodicWord [0, 1]) = periodicWord [1, 0] := by
    ext n
    simp only [shift_apply,
      periodicWord_apply_of_ne_nil (by simp : ([0, 1] : List (Fin 2)) ≠ []),
      periodicWord_apply_of_ne_nil (by simp : ([1, 0] : List (Fin 2)) ≠ []),
      List.length_cons, List.length_nil]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
      have h1 : (1 + n) % 2 = 1 - n % 2 := by omega
    · simp [hn, h1]
    · simp [hn, h1]
  have ha_mem : periodicWord [0, 1] ∈ holeShift (periodicWord [0, 1]) (periodicWord [1, 0]) := by
    intro n
    have hmod : shift n (periodicWord [0, 1]) = periodicWord [0, 1] ∨
        shift n (periodicWord [0, 1]) = periodicWord [1, 0] := by
      have h : shift (n / 2 * 2) (periodicWord [0, 1]) = periodicWord [0, 1] :=
        shift_mul_length_periodicWord [0, 1] (n / 2)
      have hdiv : shift n (periodicWord [0, 1]) = shift (n % 2) (periodicWord [0, 1]) := by
        conv_lhs => rw [← Nat.div_add_mod' n 2, shift_add]
        rw [h]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · left; rw [hdiv, hn, shift_zero]
      · right; rw [hdiv, hn, hsh1_a]
    rcases hmod with h | h <;> rw [h]
    · exact fun ⟨hlt, _⟩ ↦ lt_irrefl _ hlt
    · exact fun ⟨_, hlt⟩ ↦ lt_irrefl _ hlt
  have hb_mem : periodicWord [1, 0] ∈ holeShift (periodicWord [0, 1]) (periodicWord [1, 0]) := by
    have h := mapsTo_shift_holeShift (periodicWord [0, 1]) (periodicWord [1, 0]) 1 ha_mem
    rwa [hsh1_a] at h
  exact ⟨ha0, hb0, ha_mem, hb_mem⟩

/-- Negative witness for `holeShift`: $010^\infty \notin \Omega_{0^\infty, 1^\infty}$. -/
theorem prependWord_01_zeroSeq_notMem_holeShift_zeroSeq_oneSeq :
    prependWord [0, 1] zeroSeq ∉ holeShift zeroSeq oneSeq := by
  intro h
  refine h 0 ⟨toLex_lt_of_prefix_eq (k := 1) (fun j hj ↦ ?_) ?_,
    toLex_lt_of_prefix_eq (k := 0) (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) ?_⟩
  · obtain rfl : j = 0 := by omega
    rw [shift_zero, prependWord_apply_of_lt (by simp)]; rfl
  · rw [shift_zero, prependWord_apply_of_lt (by simp)]; decide
  · rw [shift_zero, prependWord_apply_of_lt (by simp)]; decide

/-- Negative witness for `admissiblePairs`: $(010^\infty, 1^\infty) \notin W$. -/
theorem prependWord_01_zeroSeq_oneSeq_notMem_admissiblePairs :
    (prependWord [0, 1] zeroSeq, oneSeq) ∉ admissiblePairs := by
  rw [mem_admissiblePairs_iff]
  rintro ⟨_, _, ha_mem, _⟩
  refine ha_mem 1 ⟨toLex_lt_of_prefix_eq (k := 0) (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) ?_,
    toLex_lt_of_prefix_eq (k := 1) (fun j hj ↦ ?_) ?_⟩
  · rw [shift_apply, prependWord_apply_of_lt (by simp), prependWord_apply_of_lt (by simp)]; decide
  · obtain rfl : j = 0 := by omega
    rw [shift_apply, prependWord_apply_of_lt (by simp)]; rfl
  · rw [shift_apply, prependWord_apply_of_le (by simp)]; decide

/-- Positive witness for `holeDecompSet` at $n = 1$: the word $0$ belongs to
$Q_{(01)^\infty, (10)^\infty, 1}$. -/
theorem const_zero_mem_holeDecompSet_periodicWord_01_10 :
    (fun _ : Fin 1 ↦ 0) ∈ holeDecompSet (periodicWord [0, 1]) (periodicWord [1, 0]) 1 := by
  have hW := periodicWord_01_10_mem_admissiblePairs
  rw [mem_admissiblePairs_iff] at hW
  rcases hW with ⟨_, _, ha_mem, _⟩
  have hofFn : List.ofFn (fun _ : Fin 1 ↦ (0 : Fin 2)) = [0] := rfl
  rw [mem_holeDecompSet_iff, hofFn]
  have h0b_eq_a : prependWord [0] (periodicWord [1, 0]) = periodicWord [0, 1] := by
    ext n
    rcases n with _ | n
    · rw [prependWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; rfl
    · simp only [prependWord_apply_of_le (by simp : ([0] : List (Fin 2)).length ≤ n + 1),
        Nat.add_sub_cancel,
        periodicWord_apply_of_ne_nil (by simp : ([0, 1] : List (Fin 2)) ≠ []),
        periodicWord_apply_of_ne_nil (by simp : ([1, 0] : List (Fin 2)) ≠ []),
        List.length_cons, List.length_nil]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        have h1 : (n + 1) % 2 = 1 - n % 2 := by omega
      · simp [hn, h1]
      · simp [hn, h1]
  have h0a_mem : prependWord [0] (periodicWord [0, 1]) ∈
      holeShift (periodicWord [0, 1]) (periodicWord [1, 0]) := by
    intro n
    rcases n with _ | n
    · simp only [shift_zero, not_and_or, not_toLex_lt_iff]
      left
      refine (toLex_lt_of_prefix_eq (k := 1) (fun j hj ↦ ?_) ?_).le
      · obtain rfl : j = 0 := by omega
        rw [prependWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; rfl
      · rw [prependWord_apply_of_le (by simp), periodicWord_apply_of_lt (by simp),
          periodicWord_apply_of_lt (by simp)]; decide
    · have hsh : shift (n + 1) (prependWord [0] (periodicWord [0, 1])) =
          shift n (periodicWord [0, 1]) := by
        rw [shift_prependWord_of_le (by simp)]; simp
      rw [hsh]
      exact ha_mem n
  exact ⟨⟨periodicWord [0, 1], ha_mem, funext fun i ↦ by fin_cases i; rfl⟩,
    h0a_mem, h0b_eq_a.symm ▸ ha_mem⟩

/-- Negative witness for `holeDecompSet` at $n = 1$: the word $0$ does not belong to
$Q_{0^\infty, 1^\infty, 1}$. -/
theorem const_zero_notMem_holeDecompSet_zeroSeq_oneSeq :
    (fun _ : Fin 1 ↦ 0) ∉ holeDecompSet zeroSeq oneSeq 1 := by
  rw [mem_holeDecompSet_iff]
  rintro ⟨_, _, h01⟩
  have hofFn : List.ofFn (fun _ : Fin 1 ↦ (0 : Fin 2)) = [0] := rfl
  rw [hofFn] at h01
  refine h01 0 ⟨toLex_lt_of_prefix_eq (k := 1) (fun j hj ↦ ?_) ?_,
    toLex_lt_of_prefix_eq (k := 0) (fun _ hj ↦ (Nat.not_lt_zero _ hj).elim) ?_⟩
  · obtain rfl : j = 0 := by omega
    rw [shift_zero, prependWord_apply_of_lt (by simp)]; rfl
  · rw [shift_zero, prependWord_apply_of_le (by simp)]; decide
  · rw [shift_zero, prependWord_apply_of_lt (by simp)]; decide

end Papers.arxiv_2509_04227
