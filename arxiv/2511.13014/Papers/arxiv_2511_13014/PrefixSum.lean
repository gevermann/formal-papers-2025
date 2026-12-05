module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Maximal Palindromes in
   MPC: Simple and Optimal", arXiv:2511.13014, https://arxiv.org/abs/2511.13014. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2511_13014.ParallelModels
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.FinRange

/-!
# Parallel `s`-ary Tree AMPC Prefix-Product (Goodrich–Sitchinava–Zhang)

Implements and verifies the `2h`-round `s`-ary tree AMPC prefix-product algorithm used in the
proof of Corollary 3.7 (`coro:main`) of Solon P. Pissis, *Maximal Palindromes in MPC: Simple and
Optimal* (`arXiv:2511.13014`).

## Main definitions

* `Papers.arxiv_2511_13014.TreeAddr`: shared-memory address space for the `s`-ary reduction tree.
* `Papers.arxiv_2511_13014.levelCount`: node counts across tree levels `0, ..., h`.
* `Papers.arxiv_2511_13014.ampcPrefixProduct`: the `2h`-round `s`-ary tree AMPC protocol.

## Main results

* `Papers.arxiv_2511_13014.ampcPrefixProduct_correct`: after `2h` AMPC rounds, shared memory
  stores `some ((A.take k).prod)` at `TreeAddr.globalPref 0 k` for every `0 ≤ k ≤ N`.
* `Papers.arxiv_2511_13014.ampcPrefixProduct_resources`: `2h` rounds, `O(s)` per-machine
  memory, and `O(N + h)` total shared memory and work.
-/

public section

namespace Papers.arxiv_2511_13014

/-! ### Part 4: `2h`-Round `s`-ary Tree AMPC Prefix-Product (Goodrich–Sitchinava–Zhang [GSZ11]) -/

/-- Read a list of shared-memory addresses sequentially via `AdaptiveProc`. -/
@[expose] def AdaptiveProc.readList {Addr Val : Type*} :
    List Addr → AdaptiveProc Addr Val (List (Option Val))
  | [] => .done [] 0
  | a :: as => .read a fun v => (readList as).seq fun vs => .done (v :: vs) 1

/-- Evaluation of `AdaptiveProc.readList` returns `as.map mem`. -/
theorem AdaptiveProc.eval_readList {Addr Val : Type*} (mem : Addr → Option Val) (as : List Addr) :
    (AdaptiveProc.readList as).eval mem = as.map mem := by
  induction as with
  | nil => rfl
  | cons a tl ih =>
    simp only [readList, eval_read, eval_seq, eval_done, ih, List.map_cons]

/-- Read count of `AdaptiveProc.readList` equals `as.length`. -/
theorem AdaptiveProc.reads_readList {Addr Val : Type*} (mem : Addr → Option Val) (as : List Addr) :
    (AdaptiveProc.readList as).reads mem = as.length := by
  induction as with
  | nil => rfl
  | cons a tl ih =>
    simp only [readList, reads_read, reads_seq, reads_done, ih, List.length_cons]
    omega

/-- Work of `AdaptiveProc.readList` equals `2 * as.length`. -/
theorem AdaptiveProc.work_readList {Addr Val : Type*} (mem : Addr → Option Val) (as : List Addr) :
    (AdaptiveProc.readList as).work mem = 2 * as.length := by
  induction as with
  | nil => rfl
  | cons a tl ih =>
    simp only [readList, work_read, work_seq, work_done, ih, List.length_cons]
    omega

/-- Address space for the `s`-ary tree AMPC prefix-product protocol. -/
inductive TreeAddr where
  /-- Aggregated block value at tree level `lvl` and index `idx`. -/
  | levelVal (lvl idx : ℕ) : TreeAddr
  /-- Local prefix product of the first `off` items inside block `blk` at level `lvl`. -/
  | localPref (lvl blk off : ℕ) : TreeAddr
  /-- Exact global prefix product of the first `idx` elements at level `lvl`. -/
  | globalPref (lvl idx : ℕ) : TreeAddr
  deriving DecidableEq

/-- Number of elements at level `r` of an `s`-ary reduction tree starting from `N` leaves. -/
@[expose] def levelCount (N s : ℕ) : ℕ → ℕ
  | 0 => N
  | r + 1 => (levelCount N s r + s - 1) / s

/-- Recurrence equation for `levelCount` at successor levels. -/
theorem levelCount_succ (N s r : ℕ) :
    levelCount N s (r + 1) = (levelCount N s r + s - 1) / s := rfl

/-- Covering invariant: `N ≤ levelCount N s r * s ^ r`. -/
theorem le_levelCount_mul_pow (N : ℕ) {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    N ≤ levelCount N s r * s ^ r := by
  induction r with
  | zero => simp [levelCount]
  | succ r ih =>
    have hdiv : levelCount N s r ≤ levelCount N s (r + 1) * s := by
      rw [levelCount_succ, mul_comm]
      have h1 := Nat.div_add_mod (levelCount N s r + s - 1) s
      have h2 := Nat.mod_lt (levelCount N s r + s - 1) (by omega : 0 < s)
      omega
    calc
      N ≤ levelCount N s r * s ^ r := ih
      _ ≤ (levelCount N s (r + 1) * s) * s ^ r := Nat.mul_le_mul_right _ hdiv
      _ = levelCount N s (r + 1) * s ^ (r + 1) := by rw [pow_succ]; ring

/-- Monotonicity of `levelCount` in `r`: `levelCount N s (r + 1) ≤ levelCount N s r`. -/
theorem levelCount_succ_le (N : ℕ) {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    levelCount N s (r + 1) ≤ levelCount N s r := by
  rw [levelCount_succ]
  rcases Nat.eq_zero_or_pos (levelCount N s r) with h0 | hpos
  · rw [h0, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · have hle : levelCount N s r + s - 1 ≤ s * levelCount N s r := by
      have : levelCount N s r + s ≤ s * levelCount N s r + 1 := by nlinarith
      omega
    exact Nat.div_le_of_le_mul hle

/-- Upper bound `levelCount N s r ≤ levelCount N s 1` for `r ≥ 1`. -/
theorem levelCount_le_one (N : ℕ) {s : ℕ} (hs : 1 ≤ s) {r : ℕ} (hr : 1 ≤ r) :
    levelCount N s r ≤ levelCount N s 1 := by
  induction r with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact le_rfl
    · exact (levelCount_succ_le N hs k).trans (ih hkpos)

/-- If `N ≤ s ^ h` (`1 ≤ s`), then the top level has at most `1` element:
`levelCount N s h ≤ 1`. -/
theorem levelCount_le_one_of_le_pow {N s h : ℕ} (hs : 1 ≤ s) (hN : N ≤ s ^ h) :
    levelCount N s h ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hzero : ∀ r, levelCount 0 s r = 0 := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [levelCount_succ, ih]; exact Nat.div_eq_of_lt (by omega)
    rw [hzero h]; exact Nat.zero_le _
  have hgen : ∀ r, levelCount N s r ≤ (N + s ^ r - 1) / s ^ r := by
    intro r
    induction r with
    | zero => simp [levelCount]
    | succ r ih =>
      rw [levelCount_succ]
      have hpow_pos : 0 < s ^ r := Nat.pow_pos (by omega)
      have h1 : levelCount N s r + s - 1 ≤ (N + s ^ r - 1) / s ^ r + s - 1 := by omega
      have h2 : ((N + s ^ r - 1) / s ^ r + s - 1) / s ≤ (N + s ^ (r + 1) - 1) / s ^ (r + 1) := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        apply Nat.div_le_div_right
        rw [Nat.le_div_iff_mul_le hpow_pos]
        have h1' : ((N + s ^ r - 1) / s ^ r + s - 1) * s ^ r =
            s ^ r * ((N + s ^ r - 1) / s ^ r) + (s - 1) * s ^ r := by
          have : (N + s ^ r - 1) / s ^ r + s - 1 = (N + s ^ r - 1) / s ^ r + (s - 1) := by omega
          rw [this, add_mul, mul_comm ((N + s ^ r - 1) / s ^ r) (s ^ r)]
        have h2' : (s - 1) * s ^ r + s ^ r = s ^ r * s := by
          have hs1 : (s - 1) + 1 = s := Nat.sub_add_cancel hs
          calc
            (s - 1) * s ^ r + s ^ r = ((s - 1) + 1) * s ^ r := (Nat.succ_mul (s - 1) (s ^ r)).symm
            _ = s * s ^ r := by rw [hs1]
            _ = s ^ r * s := mul_comm _ _
        have h3' : s ^ r * ((N + s ^ r - 1) / s ^ r) ≤ N + s ^ r - 1 := Nat.mul_div_le _ _
        rw [h1']
        omega
      exact (Nat.div_le_div_right h1).trans h2
  refine (hgen h).trans ?_
  have hpow_pos : 0 < s ^ h := Nat.pow_pos (by omega)
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpow_pos).mpr (by omega))

/-- Step halving bound: for `s ≥ 2`, `2 * levelCount N s (k + 1) ≤ levelCount N s k + 1`. -/
private theorem two_mul_levelCount_succ_le {N s : ℕ} (hs : 2 ≤ s) (k : ℕ) :
    2 * levelCount N s (k + 1) ≤ levelCount N s k + 1 := by
  rw [levelCount_succ]
  have h1 : s * ((levelCount N s k + s - 1) / s) ≤ levelCount N s k + s - 1 := Nat.mul_div_le _ _
  set q := (levelCount N s k + s - 1) / s
  by_cases hq0 : q = 0
  · omega
  · have hqpos : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hge : (q - 1) * s + 1 ≤ levelCount N s k := by
      have hq_le : q * s ≤ levelCount N s k + s - 1 := by rw [mul_comm]; exact h1
      have hqs : (q - 1) * s + s = q * s := by
        have hq1 : (q - 1) + 1 = q := Nat.sub_add_cancel hqpos
        calc
          (q - 1) * s + s = ((q - 1) + 1) * s := (Nat.succ_mul (q - 1) s).symm
          _ = q * s := by rw [hq1]
      omega
    have h2q : 2 * (q - 1) ≤ (q - 1) * s := by nlinarith
    have h2q' : 2 * q = 2 * (q - 1) + 2 := by omega
    omega

/-- Geometric series bound on total tree nodes: for `s ≥ 2`,
`∑ r ∈ Finset.range h, levelCount N s r ≤ 2 * N + h`. -/
theorem sum_levelCount_le {N s : ℕ} (hs : 2 ≤ s) (h : ℕ) :
    ∑ r ∈ Finset.range h, levelCount N s r ≤ 2 * N + h := by
  have htel : ∀ t, (∑ r ∈ Finset.range t, levelCount N s r) + 2 * levelCount N s t ≤ 2 * N + t := by
    intro t
    induction t with
    | zero => simp [levelCount]
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have hs' := two_mul_levelCount_succ_le (N := N) hs t
      omega
  have := htel h
  omega

/-- Local prefix products `[1, a₀, a₀*a₁, ..., a₀*...*a_{k-1}]` of a list `vals : List G`. -/
@[expose] def scanProd {G : Type*} [Monoid G] (vals : List G) : List G :=
  (List.range (vals.length + 1)).map fun j => (vals.take j).prod

/-- Length of `scanProd vals` is `vals.length + 1`. -/
@[simp] theorem length_scanProd {G : Type*} [Monoid G] (vals : List G) :
    (scanProd vals).length = vals.length + 1 := by
  simp [scanProd]

/-- Indexing into `scanProd vals`. -/
theorem getElem_scanProd {G : Type*} [Monoid G] (vals : List G) {j : ℕ} (hj : j ≤ vals.length) :
    (scanProd vals)[j]'(by simp; omega) = (vals.take j).prod := by
  simp [scanProd]

/-- Up-sweep AMPC round at level `r < h`. -/
@[expose] def prefixUpRound {G : Type*} [Monoid G] (M N s h r : ℕ) :
    AMPCRound M Unit TreeAddr G where
  run b _ :=
    if b.val < levelCount N s (r + 1) then
      let len := min s (levelCount N s r - b.val * s)
      let addrs := (List.range len).map fun j => TreeAddr.levelVal r (b.val * s + j)
      (AdaptiveProc.readList addrs).seq fun opts =>
        let vals := opts.map (·.getD 1)
        let prefs := scanProd vals
        let localWrites := (List.range (len + 1)).map fun j =>
          (TreeAddr.localPref r b.val j, prefs.getD j 1)
        let topWrite := (TreeAddr.levelVal (r + 1) b.val, prefs.getD len 1)
        let rootInit := if r + 1 = h ∧ b.val = 0 then [(TreeAddr.globalPref h 0, (1 : G))] else []
        .done ((), localWrites ++ topWrite :: rootInit) (2 * len + 4)
    else
      .done ((), []) 1

/-- Down-sweep AMPC round at level `lvl` (`lvl = h - 1, ..., 0`). -/
@[expose] def prefixDownRound {G : Type*} [Monoid G] (M N s lvl : ℕ) :
    AMPCRound M Unit TreeAddr G where
  run b _ :=
    if b.val < levelCount N s (lvl + 1) then
      let len := min s (levelCount N s lvl - b.val * s)
      let addrs := TreeAddr.globalPref (lvl + 1) b.val ::
        (List.range (len + 1)).map fun j => TreeAddr.localPref lvl b.val j
      (AdaptiveProc.readList addrs).seq fun opts =>
        let base := (opts.getD 0 none).getD 1
        let locVals := opts.tail.map (·.getD 1)
        let bodyWrites := (List.range len).map fun j =>
          (TreeAddr.globalPref lvl (b.val * s + j), base * locVals.getD j 1)
        let tailWrite :=
          if b.val + 1 = levelCount N s (lvl + 1) then
            [(TreeAddr.globalPref lvl (b.val * s + len), base * locVals.getD len 1)]
          else []
        .done ((), bodyWrites ++ tailWrite) (2 * len + 4)
    else
      .done ((), []) 1

/-- Initial shared memory holding leaf values `A[0], ..., A[N-1]` at `TreeAddr.levelVal 0 idx`. -/
@[expose] def initTreeMem {G : Type*} (A : List G) : TreeAddr → Option G
  | .levelVal 0 idx => A[idx]?
  | _ => none

/-- The complete `2h`-round AMPC `s`-ary tree prefix-product protocol over `[Monoid G]`. -/
@[expose] def ampcPrefixProduct {G : Type*} [Monoid G] (M N s h : ℕ) :
    AMPCProtocol M (List G) (ℕ → Option G) Unit TreeAddr G where
  stateWords _ := 1
  valWords _ := 1
  initState _ _ := ()
  initMem A := initTreeMem A
  initSharedWords A := A.length
  rounds :=
    ((List.range h).map fun r => prefixUpRound M N s h r) ++
    ((List.range h).reverse.map fun lvl => prefixDownRound M N s lvl)
  collect _ mem k := mem (TreeAddr.globalPref 0 k)

/-- Value-words field of `ampcPrefixProduct`. -/
@[simp] theorem ampcPrefixProduct_valWords {G : Type*} [Monoid G] (M N s h : ℕ) :
    (ampcPrefixProduct (G := G) M N s h).valWords = fun _ => 1 := rfl

/-- Initial state field of `ampcPrefixProduct`. -/
@[simp] theorem ampcPrefixProduct_initState {G : Type*} [Monoid G] (M N s h : ℕ) (A : List G) :
    (ampcPrefixProduct (G := G) M N s h).initState A = fun _ => () := rfl

/-- Initial shared memory of `ampcPrefixProduct`. -/
@[simp] theorem ampcPrefixProduct_initMem {G : Type*} [Monoid G] (M N s h : ℕ) (A : List G) :
    (ampcPrefixProduct (G := G) M N s h).initMem A = initTreeMem A := rfl

/-- Rounds list of `ampcPrefixProduct`. -/
@[simp] theorem ampcPrefixProduct_rounds {G : Type*} [Monoid G] (M N s h : ℕ) :
    (ampcPrefixProduct (G := G) M N s h).rounds =
      ((List.range h).map fun r => prefixUpRound M N s h r) ++
      ((List.range h).reverse.map fun lvl => prefixDownRound M N s lvl) := rfl

/-- List extract concatenation identity for monoid products. -/
private theorem prod_extract_append {G : Type*} [Monoid G] (A : List G) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (A.extract a b).prod * (A.extract b c).prod = (A.extract a c).prod := by
  rw [← List.prod_append]
  congr 1
  simp only [List.extract_eq_take_drop]
  have h1 : A.drop a = (A.drop a).take (b - a) ++ (A.drop a).drop (b - a) :=
    (List.take_append_drop _ _).symm
  have h2 : (A.drop a).take (c - a) =
      (A.drop a).take (b - a) ++ ((A.drop a).drop (b - a)).take (c - b) := by
    conv_lhs => rw [← List.take_append_drop (b - a) ((A.drop a).take (c - a))]
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take]
    have hsub : c - a - (b - a) = c - b := by omega
    rw [hsub]
  rw [List.drop_drop, show a + (b - a) = b by omega] at h2
  exact h2.symm

/-- Product of `j` contiguous `s^r`-blocks of `A` equals the single extracted block product. -/
private theorem prod_map_extract_blocks {G : Type*} [Monoid G] (A : List G) (base step j : ℕ) :
    ((List.range j).map fun t => (A.extract (base + t * step) (base + (t + 1) * step)).prod).prod =
      (A.extract base (base + j * step)).prod := by
  induction j with
  | zero => simp [List.extract_eq_take_drop]
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih]
    exact prod_extract_append A (Nat.le_add_right _ _)
      (Nat.add_le_add_left (Nat.mul_le_mul_right step (Nat.le_succ j)) base)

/-- **Correctness of `2h`-round AMPC `s`-ary tree prefix-product (Goodrich–Sitchinava–Zhang)**:
For any monoid `G`, input array `A : List G` of length `N ≥ 1`, fan-out `s ≥ 2`, height `h ≥ 1`,
and `M` machines satisfying `N ≤ M * s` and `N ≤ s ^ h`, after `2h` AMPC rounds shared memory
stores `some ((A.take k).prod)` at `TreeAddr.globalPref 0 k` for every `0 ≤ k ≤ N`. -/
theorem ampcPrefixProduct_correct {G : Type*} [Monoid G] {M N s h : ℕ} {A : List G}
    (hA : A.length = N) (hN : 1 ≤ N) (hs : 2 ≤ s) (hh : 1 ≤ h)
    (hM : N ≤ M * s) (hpow : N ≤ s ^ h) :
    let res := runAMPCRounds (ampcPrefixProduct (G := G) M N s h).rounds
      (fun _ => ()) (initTreeMem A)
    ∀ k ≤ N, res.2 (TreeAddr.globalPref 0 k) = some ((A.take k).prod) := by
  have hs1 : 1 ≤ s := by omega
  have hM_lvl : ∀ r, levelCount N s (r + 1) ≤ M := fun r => by
    have h1 := levelCount_le_one N hs1 (r := r + 1) (Nat.succ_le_succ (Nat.zero_le _))
    have h2 : levelCount N s 1 ≤ M := by
      have h1' : levelCount N s 1 = (N + s - 1) / s := rfl
      rw [h1']
      exact Nat.le_of_lt_succ
        ((Nat.div_lt_iff_lt_mul (by omega : 0 < s)).mpr (by rw [Nat.succ_mul]; omega))
    exact h1.trans h2
  -- Helper: up-sweep invariant after the first `t ≤ h` up-sweep rounds.
  let upInv (t : ℕ) (mem : TreeAddr → Option G) : Prop :=
    (∀ r ≤ t, ∀ idx < levelCount N s r,
      mem (TreeAddr.levelVal r idx) =
        some ((A.extract (idx * s ^ r) ((idx + 1) * s ^ r)).prod)) ∧
    (∀ r < t, ∀ b < levelCount N s (r + 1), ∀ j ≤ min s (levelCount N s r - b * s),
      mem (TreeAddr.localPref r b j) =
        some ((A.extract (b * s ^ (r + 1)) (b * s ^ (r + 1) + j * s ^ r)).prod)) ∧
    (t = h → mem (TreeAddr.globalPref h 0) = some 1)
  have hup_step : ∀ t, t < h → ∀ mem, upInv t mem →
      upInv (t + 1) ((prefixUpRound (G := G) M N s h t).step (fun _ => ()) mem).2 := by
    intro t ht mem hinv
    obtain ⟨hval, hloc, _⟩ := hinv
    set r := prefixUpRound (G := G) M N s h t
    set ws := r.allWrites (fun _ => ()) mem
    -- Characterize each active machine `b`'s write list.
    have hb_writes : ∀ b : Fin M,
        ((r.run b ()).eval mem).2 =
          if b.val < levelCount N s (t + 1) then
            let len := min s (levelCount N s t - b.val * s)
            let vals := (List.range len).map fun j =>
              (A.extract ((b.val * s + j) * s ^ t) ((b.val * s + j + 1) * s ^ t)).prod
            ((List.range (len + 1)).map fun j =>
              (TreeAddr.localPref t b.val j, (vals.take j).prod)) ++
              (TreeAddr.levelVal (t + 1) b.val, vals.prod) ::
                (if t + 1 = h ∧ b.val = 0 then [(TreeAddr.globalPref h 0, (1 : G))] else [])
          else [] := by
      intro b
      unfold r prefixUpRound
      dsimp only
      by_cases hb : b.val < levelCount N s (t + 1)
      · simp only [hb, ↓reduceIte]
        rw [AdaptiveProc.eval_seq, AdaptiveProc.eval_readList]
        simp only [AdaptiveProc.eval_done]
        set len := min s (levelCount N s t - b.val * s)
        have hvals : (((List.range len).map fun j => TreeAddr.levelVal t (b.val * s + j)).map
            mem).map (·.getD 1) =
            (List.range len).map fun j =>
              (A.extract ((b.val * s + j) * s ^ t) ((b.val * s + j + 1) * s ^ t)).prod := by
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun j hj => ?_
          rw [List.mem_range] at hj
          have hlt : b.val * s + j < levelCount N s t := by
            have hbs : b.val * s < levelCount N s t := by
              unfold levelCount at hb
              have hdiv := Nat.div_add_mod (levelCount N s t + s - 1) s
              have hle : (b.val + 1) * s ≤ s * ((levelCount N s t + s - 1) / s) := by
                rw [mul_comm]; exact Nat.mul_le_mul_left s hb
              have hsucc : (b.val + 1) * s = b.val * s + s := Nat.succ_mul b.val s
              omega
            omega
          simp only [Function.comp_apply, hval t le_rfl (b.val * s + j) hlt, Option.getD_some]
        rw [hvals]
        set vals := (List.range len).map fun j =>
          (A.extract ((b.val * s + j) * s ^ t) ((b.val * s + j + 1) * s ^ t)).prod
        have hvlen : vals.length = len := by simp [vals]
        congr 1
        · refine List.map_congr_left fun j hj => ?_
          rw [List.mem_range] at hj
          have hget : (scanProd vals).getD j 1 = (vals.take j).prod := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hvlen]; omega),
              Option.getD_some, getElem_scanProd vals (by omega)]
          rw [hget]
        · congr 1
          have hget : (scanProd vals).getD len 1 = vals.prod := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hvlen]),
              Option.getD_some, getElem_scanProd vals (by omega), List.take_of_length_le (by omega)]
          rw [hget]
      · simp only [hb, ↓reduceIte, AdaptiveProc.eval_done]
    -- Prove `ws` has unique keys (`Nodup` on `Prod.fst`).
    have hnodup : (ws.map Prod.fst).Nodup := by
      rw [show ws = r.allWrites (fun _ => ()) mem from rfl, AMPCRound.allWrites_eq_flatMap]
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun b _ => ?_, ?_⟩
      · rw [hb_writes b]
        by_cases hb : b.val < levelCount N s (t + 1)
        · simp only [hb, ↓reduceIte]
          set len := min s (levelCount N s t - b.val * s)
          rw [List.map_append, List.map_cons, List.map_map]
          have h1 : ((List.range (len + 1)).map
              (Prod.fst ∘ fun j => (TreeAddr.localPref t b.val j,
                (((List.range len).map fun u =>
                  (A.extract ((b.val * s + u) * s ^ t) ((b.val * s + u + 1) * s ^ t)).prod).take
                    j).prod))).Nodup :=
            List.nodup_range.map fun a c hac => by injection hac
          have htail : (TreeAddr.levelVal (t + 1) b.val ::
              (if t + 1 = h ∧ b.val = 0 then [(TreeAddr.globalPref h 0, (1 : G))] else []).map
                Prod.fst).Nodup := by
            by_cases hroot : t + 1 = h ∧ b.val = 0 <;> simp [hroot]
          rw [List.nodup_append]
          refine ⟨h1, htail, fun a ha c hc => ?_⟩
          rw [List.mem_map] at ha
          obtain ⟨j, _, rfl⟩ := ha
          by_cases hroot : t + 1 = h ∧ b.val = 0
          · simp only [hroot.1, hroot.2, and_self, ↓reduceIte, List.map_cons, List.map_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> intro hEq <;> cases hEq
          · simp only [hroot, ↓reduceIte, List.map_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hc
            rw [hc]; intro hEq; cases hEq
        · simp [hb]
      · refine (List.nodup_finRange M).imp_of_mem fun {b₁ b₂} _ _ hne => ?_
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro a ha₁ ha₂
        rw [List.mem_map] at ha₁ ha₂
        obtain ⟨p₁, hp₁, rfl⟩ := ha₁
        obtain ⟨p₂, hp₂, hpEq⟩ := ha₂
        rw [hb_writes b₁] at hp₁
        rw [hb_writes b₂] at hp₂
        by_cases hb₁ : b₁.val < levelCount N s (t + 1)
        · by_cases hb₂ : b₂.val < levelCount N s (t + 1)
          · simp only [hb₁, hb₂, ↓reduceIte] at hp₁ hp₂
            have hkeys : ∀ b (p : TreeAddr × G),
                p ∈ (((List.range (min s (levelCount N s t - b * s) + 1)).map fun j =>
                  (TreeAddr.localPref t b j,
                    (((List.range (min s (levelCount N s t - b * s))).map fun u =>
                      (A.extract ((b * s + u) * s ^ t)
                        ((b * s + u + 1) * s ^ t)).prod).take j).prod)) ++
                  (TreeAddr.levelVal (t + 1) b,
                    ((List.range (min s (levelCount N s t - b * s))).map fun u =>
                      (A.extract ((b * s + u) * s ^ t) ((b * s + u + 1) * s ^ t)).prod).prod) ::
                    (if t + 1 = h ∧ b = 0 then [(TreeAddr.globalPref h 0, (1 : G))] else [])) →
                (∃ j, p.1 = TreeAddr.localPref t b j) ∨ p.1 = TreeAddr.levelVal (t + 1) b ∨
                  (b = 0 ∧ p.1 = TreeAddr.globalPref h 0) := by
              intro b p hp
              rw [List.mem_append, List.mem_cons] at hp
              rcases hp with hloc' | rfl | hroot
              · rw [List.mem_map] at hloc'
                obtain ⟨j, _, rfl⟩ := hloc'
                exact Or.inl ⟨j, rfl⟩
              · exact Or.inr (Or.inl rfl)
              · by_cases hr : t + 1 = h ∧ b = 0
                · simp only [hr.1, hr.2, and_self, ↓reduceIte, List.mem_singleton] at hroot
                  subst hroot
                  exact Or.inr (Or.inr ⟨hr.2, rfl⟩)
                · simp only [hr, ↓reduceIte, List.not_mem_nil] at hroot
            have hk1 := hkeys b₁.val p₁ hp₁
            have hk2 := hkeys b₂.val p₂ hp₂
            rw [hpEq] at hk2
            rcases hk1 with ⟨j₁, heq1⟩ | heq1 | ⟨hb0₁, heq1⟩ <;>
              rcases hk2 with ⟨j₂, heq2⟩ | heq2 | ⟨hb0₂, heq2⟩ <;>
              rw [heq1] at heq2
            · injection heq2 with _ hEq _; exact hne (Fin.ext hEq)
            · cases heq2
            · cases heq2
            · cases heq2
            · injection heq2 with _ hEq; exact hne (Fin.ext hEq)
            · cases heq2
            · cases heq2
            · cases heq2
            · exact hne (Fin.ext (hb0₁.trans hb0₂.symm))
          · simp [hb₂] at hp₂
        · simp [hb₁] at hp₁
    -- Helper: `ws` never touches `levelVal r'` for `r' ≤ t` or `localPref r'` for `r' < t`.
    have hws_disj : ∀ a,
        (∃ r' ≤ t, ∃ idx, a = TreeAddr.levelVal r' idx) ∨
        (∃ r' < t, ∃ b j, a = TreeAddr.localPref r' b j) →
        ∀ p ∈ ws, p.1 ≠ a := by
      intro a ha p hp
      rw [show ws = r.allWrites (fun _ => ()) mem from rfl, AMPCRound.allWrites_eq_flatMap] at hp
      rw [List.mem_flatMap] at hp
      obtain ⟨b, _, hpb⟩ := hp
      rw [hb_writes b] at hpb
      by_cases hb : b.val < levelCount N s (t + 1)
      · simp only [hb, ↓reduceIte] at hpb
        rw [List.mem_append, List.mem_cons] at hpb
        rcases hpb with hloc' | rfl | hroot
        · rw [List.mem_map] at hloc'
          obtain ⟨j, _, rfl⟩ := hloc'
          rcases ha with ⟨r', _, idx, rfl⟩ | ⟨r', hr', b', j', rfl⟩
          · intro hEq; cases hEq
          · intro hEq; cases hEq; omega
        · rcases ha with ⟨r', hr', idx, rfl⟩ | ⟨r', _, b', j', rfl⟩
          · intro hEq; cases hEq; omega
          · intro hEq; cases hEq
        · by_cases hr : t + 1 = h ∧ b.val = 0
          · simp only [hr.1, hr.2, and_self, ↓reduceIte, List.mem_singleton] at hroot
            subst hroot
            rcases ha with ⟨r', _, idx, rfl⟩ | ⟨r', _, b', j', rfl⟩ <;> intro hEq <;> cases hEq
          · simp only [hr, ↓reduceIte, List.not_mem_nil] at hroot
      · simp [hb] at hpb
    -- Now verify all three components of `upInv (t + 1)`.
    refine ⟨?_, ?_, ?_⟩
    · intro lvl hlvl idx hidx
      rcases lt_or_eq_of_le hlvl with hlt | rfl
      · change applySharedWrites mem ws (TreeAddr.levelVal lvl idx) = _
        rw [applySharedWrites_of_not_mem _ _ (hws_disj _ (Or.inl ⟨lvl, by omega, idx, rfl⟩))]
        exact hval lvl (by omega) idx hidx
      · have hidxM : idx < M := lt_of_lt_of_le hidx (hM_lvl t)
        let b : Fin M := ⟨idx, hidxM⟩
        set len := min s (levelCount N s t - idx * s)
        set vals := (List.range len).map fun j =>
          (A.extract ((idx * s + j) * s ^ t) ((idx * s + j + 1) * s ^ t)).prod
        have hmem : (TreeAddr.levelVal (t + 1) idx, vals.prod) ∈ ws := by
          rw [show ws = r.allWrites (fun _ => ()) mem from rfl, AMPCRound.allWrites_eq_flatMap]
          rw [List.mem_flatMap]
          refine ⟨b, List.mem_finRange b, ?_⟩
          rw [hb_writes b]
          simp only [b, hidx, ↓reduceIte]
          exact List.mem_append_right _ List.mem_cons_self
        change applySharedWrites mem ws (TreeAddr.levelVal (t + 1) idx) = _
        rw [applySharedWrites_of_mem_nodup _ _ hnodup hmem]
        congr 1
        have hvals_eq : vals = (List.range len).map fun j =>
            (A.extract (idx * s ^ (t + 1) + j * s ^ t)
              (idx * s ^ (t + 1) + (j + 1) * s ^ t)).prod := by
          refine List.map_congr_left fun j _ => ?_
          congr 2 <;> (rw [pow_succ]; ring)
        rw [hvals_eq, prod_map_extract_blocks]
        by_cases hlen_s : s ≤ levelCount N s t - idx * s
        · have hlen_eq : len = s := Nat.min_eq_left hlen_s
          rw [hlen_eq]
          congr 2; rw [pow_succ]; ring
        · have hlen_eq : len = levelCount N s t - idx * s := Nat.min_eq_right (by omega)
          have hgeN : A.length ≤ idx * s ^ (t + 1) + len * s ^ t := by
            have hcov := le_levelCount_mul_pow N hs1 t
            have hbs : idx * s ≤ levelCount N s t := by
              unfold levelCount at hidx
              have hdiv := Nat.div_add_mod (levelCount N s t + s - 1) s
              have hle : (idx + 1) * s ≤ s * ((levelCount N s t + s - 1) / s) := by
                rw [mul_comm]; exact Nat.mul_le_mul_left s hidx
              have hsucc : (idx + 1) * s = idx * s + s := Nat.succ_mul idx s
              omega
            have heq1 : idx * s ^ (t + 1) + len * s ^ t = levelCount N s t * s ^ t := by
              rw [hlen_eq, pow_succ]
              calc
                idx * (s ^ t * s) + (levelCount N s t - idx * s) * s ^ t
                    = (idx * s + (levelCount N s t - idx * s)) * s ^ t := by ring
                _ = levelCount N s t * s ^ t := by rw [Nat.add_sub_cancel' hbs]
            omega
          have hgeN2 : A.length ≤ (idx + 1) * s ^ (t + 1) := by
            have hle : idx * s ^ (t + 1) + len * s ^ t ≤ (idx + 1) * s ^ (t + 1) := by
              have hls : len ≤ s := Nat.min_le_left _ _
              have hmul : len * s ^ t ≤ s * s ^ t := Nat.mul_le_mul_right (s ^ t) hls
              have hpow_eq : (idx + 1) * s ^ (t + 1) = idx * s ^ (t + 1) + s * s ^ t := by
                rw [pow_succ]; ring
              omega
            exact hgeN.trans hle
          congr 1
          simp only [List.extract_eq_take_drop]
          rw [List.take_of_length_le (by rw [List.length_drop]; omega),
            List.take_of_length_le (by rw [List.length_drop]; omega)]
    · intro lvl hlvl b hb j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlvl with hlt | hlvleq
      · change applySharedWrites mem ws (TreeAddr.localPref lvl b j) = _
        rw [applySharedWrites_of_not_mem _ _ (hws_disj _ (Or.inr ⟨lvl, hlt, b, j, rfl⟩))]
        exact hloc lvl hlt b hb j hj
      · subst hlvleq
        have hbM : b < M := lt_of_lt_of_le hb (hM_lvl lvl)
        let bf : Fin M := ⟨b, hbM⟩
        set len := min s (levelCount N s lvl - b * s)
        set vals := (List.range len).map fun u =>
          (A.extract ((b * s + u) * s ^ lvl) ((b * s + u + 1) * s ^ lvl)).prod
        have hmem : (TreeAddr.localPref lvl b j, (vals.take j).prod) ∈ ws := by
          rw [show ws = r.allWrites (fun _ => ()) mem from rfl, AMPCRound.allWrites_eq_flatMap]
          rw [List.mem_flatMap]
          refine ⟨bf, List.mem_finRange bf, ?_⟩
          rw [hb_writes bf]
          simp only [bf, hb, ↓reduceIte]
          refine List.mem_append_left _ ?_
          rw [List.mem_map]
          exact ⟨j, List.mem_range.mpr (by omega), rfl⟩
        change applySharedWrites mem ws (TreeAddr.localPref lvl b j) = _
        rw [applySharedWrites_of_mem_nodup _ _ hnodup hmem]
        congr 1
        have htake : vals.take j = (List.range j).map fun u =>
            (A.extract (b * s ^ (lvl + 1) + u * s ^ lvl)
              (b * s ^ (lvl + 1) + (u + 1) * s ^ lvl)).prod := by
          rw [show vals = (List.range len).map fun u =>
              (A.extract (b * s ^ (lvl + 1) + u * s ^ lvl)
                (b * s ^ (lvl + 1) + (u + 1) * s ^ lvl)).prod from
            List.map_congr_left fun u _ => by congr 2 <;> (rw [pow_succ]; ring)]
          rw [← List.map_take, List.take_range, Nat.min_eq_left hj]
        rw [htake, prod_map_extract_blocks]
    · intro heq
      have h0_lt : 0 < levelCount N s (t + 1) := by
        have hcov := le_levelCount_mul_pow N hs1 (t + 1)
        by_contra h0
        have : levelCount N s (t + 1) = 0 := by omega
        rw [this, zero_mul] at hcov
        omega
      have hM0 : 0 < M := lt_of_lt_of_le h0_lt (hM_lvl t)
      let b0 : Fin M := ⟨0, hM0⟩
      have hmem : (TreeAddr.globalPref h 0, (1 : G)) ∈ ws := by
        rw [show ws = r.allWrites (fun _ => ()) mem from rfl, AMPCRound.allWrites_eq_flatMap]
        rw [List.mem_flatMap]
        refine ⟨b0, List.mem_finRange b0, ?_⟩
        rw [hb_writes b0]
        have h0_lt' : 0 < levelCount N s h := heq ▸ h0_lt
        simp only [b0, heq, h0_lt', and_self, ↓reduceIte]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      change applySharedWrites mem ws (TreeAddr.globalPref h 0) = _
      rw [applySharedWrites_of_mem_nodup _ _ hnodup hmem]
  -- Run induction over all `h` up-sweep rounds.
  have hup_base : upInv 0 (initTreeMem A) := by
    refine ⟨fun r hr idx hidx => ?_, fun r hr => by omega, fun h0 => by omega⟩
    have hr0 : r = 0 := by omega
    subst hr0
    simp only [levelCount] at hidx
    simp only [initTreeMem, pow_zero, mul_one, List.getElem?_eq_getElem (by omega : idx < A.length)]
    congr 1
    have h1 : A.extract idx (idx + 1) = [A[idx]'(by omega)] := by
      apply List.ext_getElem
      · simp [List.extract_eq_take_drop]; omega
      · intro u hu1 hu2
        have hu0 : u = 0 := by simp at hu2; omega
        subst hu0
        simp [List.extract_eq_take_drop]
    rw [h1, List.prod_singleton]
  have hup_all : ∀ t ≤ h,
      upInv t (runAMPCRounds ((List.range t).map fun r => prefixUpRound (G := G) M N s h r)
        (fun _ => ()) (initTreeMem A)).2 := by
    intro t ht
    induction t with
    | zero => simpa only [List.range_zero, List.map_nil, runAMPCRounds_nil] using hup_base
    | succ t ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, runAMPCRounds_append]
      dsimp only
      have hst_eq : (runAMPCRounds ((List.range t).map fun r => prefixUpRound (G := G) M N s h r)
          (fun _ => ()) (initTreeMem A)).1 = fun _ => () :=
        Subsingleton.elim _ _
      rw [hst_eq]
      exact hup_step t (by omega) _ (ih (by omega))
  -- Now prove the down-sweep invariant for levels `h - d` (`d = 0, ..., h`).
  set mid := runAMPCRounds ((List.range h).map fun r => prefixUpRound (G := G) M N s h r)
    (fun _ => ()) (initTreeMem A)
  have hmid_inv : upInv h mid.2 := hup_all h le_rfl
  let downInv (lvl : ℕ) (mem : TreeAddr → Option G) : Prop :=
    (∀ k, (k < levelCount N s lvl ∨ (lvl < h ∧ k = levelCount N s lvl)) →
      mem (TreeAddr.globalPref lvl k) = some ((A.take (k * s ^ lvl)).prod)) ∧
    (∀ r < lvl, ∀ b < levelCount N s (r + 1), ∀ j ≤ min s (levelCount N s r - b * s),
      mem (TreeAddr.localPref r b j) =
        some ((A.extract (b * s ^ (r + 1)) (b * s ^ (r + 1) + j * s ^ r)).prod))
  have hdown_step : ∀ lvl, lvl < h → ∀ mem, downInv (lvl + 1) mem →
      downInv lvl ((prefixDownRound (G := G) M N s lvl).step (fun _ => ()) mem).2 := by
    intro lvl hlvl mem hinv
    obtain ⟨hglob, hloc⟩ := hinv
    set r := prefixDownRound (G := G) M N s lvl
    set ws := r.allWrites (fun _ => ()) mem
    have hb_writes : ∀ b : Fin M,
        ((r.run b ()).eval mem).2 =
          if b.val < levelCount N s (lvl + 1) then
            let len := min s (levelCount N s lvl - b.val * s)
            let base := (A.take (b.val * s ^ (lvl + 1))).prod
            ((List.range len).map fun j =>
              (TreeAddr.globalPref lvl (b.val * s + j),
                base * (A.extract (b.val * s ^ (lvl + 1))
                  (b.val * s ^ (lvl + 1) + j * s ^ lvl)).prod)) ++
              if b.val + 1 = levelCount N s (lvl + 1) then
                [(TreeAddr.globalPref lvl (b.val * s + len),
                  base * (A.extract (b.val * s ^ (lvl + 1))
                    (b.val * s ^ (lvl + 1) + len * s ^ lvl)).prod)]
              else []
          else [] := by
      intro b
      unfold r prefixDownRound
      dsimp only
      by_cases hb : b.val < levelCount N s (lvl + 1)
      · simp only [hb, ↓reduceIte]
        rw [AdaptiveProc.eval_seq, AdaptiveProc.eval_readList]
        simp only [AdaptiveProc.eval_done]
        set len := min s (levelCount N s lvl - b.val * s)
        have hbase : (mem (TreeAddr.globalPref (lvl + 1) b.val)).getD 1 =
            (A.take (b.val * s ^ (lvl + 1))).prod := by
          rw [hglob b.val (Or.inl hb), Option.getD_some]
        have hloc_list : (((List.range (len + 1)).map fun j =>
            TreeAddr.localPref lvl b.val j).map mem).map (·.getD 1) =
            (List.range (len + 1)).map fun j =>
              (A.extract (b.val * s ^ (lvl + 1))
                (b.val * s ^ (lvl + 1) + j * s ^ lvl)).prod := by
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun j hj => ?_
          rw [List.mem_range] at hj
          simp only [Function.comp_apply, hloc lvl (Nat.lt_succ_self lvl) b.val hb j (by omega),
            Option.getD_some]
        simp only [List.map_cons, List.getD_cons_zero, List.tail_cons, hbase, hloc_list]
        have hget : ∀ j ≤ len,
            ((List.range (len + 1)).map fun j =>
              (A.extract (b.val * s ^ (lvl + 1))
                (b.val * s ^ (lvl + 1) + j * s ^ lvl)).prod).getD j 1 =
            (A.extract (b.val * s ^ (lvl + 1))
              (b.val * s ^ (lvl + 1) + j * s ^ lvl)).prod := by
          intro j hj
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
            Option.getD_some, List.getElem_map, List.getElem_range]
        congr 1
        · refine List.map_congr_left fun j hj => ?_
          rw [List.mem_range] at hj
          rw [hget j (by omega)]
        · by_cases hlast : b.val + 1 = levelCount N s (lvl + 1)
          · simp only [hlast, ↓reduceIte, hget len le_rfl]
          · simp only [hlast, ↓reduceIte]
      · simp only [hb, ↓reduceIte, AdaptiveProc.eval_done]
    have hnodup : (ws.map Prod.fst).Nodup := by
      rw [show ws = r.allWrites (fun _ => ()) mem from rfl, AMPCRound.allWrites_eq_flatMap]
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun b _ => ?_, ?_⟩
      · rw [hb_writes b]
        by_cases hb : b.val < levelCount N s (lvl + 1)
        · simp only [hb, ↓reduceIte]
          set len := min s (levelCount N s lvl - b.val * s)
          rw [List.map_append, List.map_map]
          have h1 : ((List.range len).map
              (Prod.fst ∘ fun j => (TreeAddr.globalPref lvl (b.val * s + j),
                (A.take (b.val * s ^ (lvl + 1))).prod *
                  (A.extract (b.val * s ^ (lvl + 1))
                    (b.val * s ^ (lvl + 1) + j * s ^ lvl)).prod))).Nodup :=
            List.nodup_range.map fun a c hac => by injection hac with _ h; omega
          by_cases hlast : b.val + 1 = levelCount N s (lvl + 1)
          · simp only [hlast, ↓reduceIte, List.map_cons, List.map_nil, List.nodup_append,
              List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
              true_and, List.mem_singleton]
            refine ⟨h1, fun a ha c hc => ?_⟩
            subst hc
            rw [List.mem_map] at ha
            obtain ⟨j, hj, rfl⟩ := ha
            rw [List.mem_range] at hj
            intro hEq; injection hEq with _ h; omega
          · simp only [hlast, ↓reduceIte, List.map_nil, List.append_nil]
            exact h1
        · simp [hb]
      · refine (List.nodup_finRange M).imp_of_mem fun {b₁ b₂} _ _ hne => ?_
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro a ha₁ ha₂
        rw [List.mem_map] at ha₁ ha₂
        obtain ⟨p₁, hp₁, rfl⟩ := ha₁
        obtain ⟨p₂, hp₂, hpEq⟩ := ha₂
        rw [hb_writes b₁] at hp₁
        rw [hb_writes b₂] at hp₂
        by_cases hb₁ : b₁.val < levelCount N s (lvl + 1)
        · by_cases hb₂ : b₂.val < levelCount N s (lvl + 1)
          · simp only [hb₁, hb₂, ↓reduceIte] at hp₁ hp₂
            have hrange : ∀ b (hb : b < levelCount N s (lvl + 1)) (p : TreeAddr × G),
                p ∈ (((List.range (min s (levelCount N s lvl - b * s))).map fun j =>
                  (TreeAddr.globalPref lvl (b * s + j),
                    (A.take (b * s ^ (lvl + 1))).prod *
                      (A.extract (b * s ^ (lvl + 1))
                        (b * s ^ (lvl + 1) + j * s ^ lvl)).prod)) ++
                  if b + 1 = levelCount N s (lvl + 1) then
                    [(TreeAddr.globalPref lvl (b * s + min s (levelCount N s lvl - b * s)),
                      (A.take (b * s ^ (lvl + 1))).prod *
                        (A.extract (b * s ^ (lvl + 1))
                          (b * s ^ (lvl + 1) + min s (levelCount N s lvl - b * s) * s ^ lvl)).prod)]
                  else []) →
                ∃ idx, p.1 = TreeAddr.globalPref lvl idx ∧
                  b * s ≤ idx ∧ (idx < (b + 1) * s ∨ b + 1 = levelCount N s (lvl + 1)) := by
              intro b hb p hp
              rw [List.mem_append] at hp
              rcases hp with hbody | htail
              · rw [List.mem_map] at hbody
                obtain ⟨j, hj, rfl⟩ := hbody
                rw [List.mem_range] at hj
                have : min s (levelCount N s lvl - b * s) ≤ s := Nat.min_le_left _ _
                exact ⟨b * s + j, rfl, Nat.le_add_right _ _, Or.inl (by nlinarith)⟩
              · by_cases hlast : b + 1 = levelCount N s (lvl + 1)
                · simp only [hlast, ↓reduceIte, List.mem_singleton] at htail
                  subst htail
                  exact ⟨b * s + min s (levelCount N s lvl - b * s), rfl,
                    Nat.le_add_right _ _, Or.inr hlast⟩
                · simp only [hlast, ↓reduceIte, List.not_mem_nil] at htail
            obtain ⟨idx₁, heq1, hlo1, hhi1⟩ := hrange b₁.val hb₁ p₁ hp₁
            obtain ⟨idx₂, heq2, hlo2, hhi2⟩ := hrange b₂.val hb₂ p₂ hp₂
            rw [hpEq, heq1] at heq2
            injection heq2 with _ hidxEq
            subst hidxEq
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · rcases hhi1 with h1 | h1
              · nlinarith
              · omega
            · rcases hhi2 with h2 | h2
              · nlinarith
              · omega
          · simp [hb₂] at hp₂
        · simp [hb₁] at hp₁
    -- Verify `downInv lvl`.
    refine ⟨?_, ?_⟩
    · intro k hk'
      have hk : k ≤ levelCount N s lvl := by
        rcases hk' with h1 | ⟨_, h2⟩ <;> omega
      have hprod_eq : ∀ b j,
          (A.take (b * s ^ (lvl + 1))).prod *
            (A.extract (b * s ^ (lvl + 1)) (b * s ^ (lvl + 1) + j * s ^ lvl)).prod =
          (A.take ((b * s + j) * s ^ lvl)).prod := by
        intro b j
        have h1 : A.take (b * s ^ (lvl + 1)) = A.extract 0 (b * s ^ (lvl + 1)) := by
          simp [List.extract_eq_take_drop]
        have h2 : A.take ((b * s + j) * s ^ lvl) = A.extract 0 ((b * s + j) * s ^ lvl) := by
          simp [List.extract_eq_take_drop]
        rw [h1, h2, prod_extract_append A (Nat.zero_le _) (Nat.le_add_right _ _)]
        congr 2; rw [pow_succ]; ring
      rcases lt_or_eq_of_le hk with hlt | rfl
      · set b := k / s
        set j := k % s
        have hjlt : j < s := Nat.mod_lt k (by omega)
        have hkj : b * s + j = k := by
          have := Nat.div_add_mod k s; rw [mul_comm] at this; exact this
        have hb_lt : b < levelCount N s (lvl + 1) := by
          unfold levelCount
          rw [Nat.lt_div_iff_mul_lt (by omega : 0 < s)]
          have : b * s < levelCount N s lvl := by omega
          omega
        have hbM : b < M := lt_of_lt_of_le hb_lt (hM_lvl lvl)
        let bf : Fin M := ⟨b, hbM⟩
        have hlen_gt : j < min s (levelCount N s lvl - b * s) := by omega
        have hmem : (TreeAddr.globalPref lvl k,
            (A.take (b * s ^ (lvl + 1))).prod *
              (A.extract (b * s ^ (lvl + 1)) (b * s ^ (lvl + 1) + j * s ^ lvl)).prod) ∈ ws := by
          rw [show ws = r.allWrites (fun _ => ()) mem from rfl, AMPCRound.allWrites_eq_flatMap]
          rw [List.mem_flatMap]
          refine ⟨bf, List.mem_finRange bf, ?_⟩
          rw [hb_writes bf]
          simp only [bf, hb_lt, ↓reduceIte]
          refine List.mem_append_left _ ?_
          rw [List.mem_map]
          exact ⟨j, List.mem_range.mpr hlen_gt, by rw [hkj]⟩
        change applySharedWrites mem ws (TreeAddr.globalPref lvl k) = _
        rw [applySharedWrites_of_mem_nodup _ _ hnodup hmem, hprod_eq, hkj]
      · have hpos : 0 < levelCount N s (lvl + 1) := by
          have hcov := le_levelCount_mul_pow N hs1 (lvl + 1)
          by_contra h0; have : levelCount N s (lvl + 1) = 0 := by omega
          rw [this, zero_mul] at hcov; omega
        set b := levelCount N s (lvl + 1) - 1
        have hb_lt : b < levelCount N s (lvl + 1) := by omega
        have hbM : b < M := lt_of_lt_of_le hb_lt (hM_lvl lvl)
        let bf : Fin M := ⟨b, hbM⟩
        set len := min s (levelCount N s lvl - b * s)
        have hlast_eq : b * s + len = levelCount N s lvl := by
          have hcov1 : levelCount N s lvl ≤ (b + 1) * s := by
            have h1 : b + 1 = levelCount N s (lvl + 1) := by omega
            rw [h1, levelCount_succ, mul_comm]
            have hdiv := Nat.div_add_mod (levelCount N s lvl + s - 1) s
            have hmod := Nat.mod_lt (levelCount N s lvl + s - 1) (by omega : 0 < s)
            omega
          have hcov2 : b * s ≤ levelCount N s lvl := by
            have h1 : b + 1 ≤ (levelCount N s lvl + s - 1) / s := hb_lt
            have hdiv := Nat.div_add_mod (levelCount N s lvl + s - 1) s
            have hmul : (b + 1) * s ≤ s * ((levelCount N s lvl + s - 1) / s) := by
              rw [mul_comm]; exact Nat.mul_le_mul_left s h1
            have hbs : (b + 1) * s = b * s + s := Nat.succ_mul b s
            omega
          have hsub_le : levelCount N s lvl - b * s ≤ s := by
            have hbs : (b + 1) * s = b * s + s := Nat.succ_mul b s
            omega
          have hlen_eq : len = levelCount N s lvl - b * s := Nat.min_eq_right hsub_le
          omega
        have hmem : (TreeAddr.globalPref lvl (levelCount N s lvl),
            (A.take (b * s ^ (lvl + 1))).prod *
              (A.extract (b * s ^ (lvl + 1)) (b * s ^ (lvl + 1) + len * s ^ lvl)).prod) ∈ ws := by
          rw [show ws = r.allWrites (fun _ => ()) mem from rfl, AMPCRound.allWrites_eq_flatMap]
          rw [List.mem_flatMap]
          refine ⟨bf, List.mem_finRange bf, ?_⟩
          rw [hb_writes bf]
          have hb_eq : b + 1 = levelCount N s (lvl + 1) := by omega
          simp only [bf, hb_lt, hb_eq, ↓reduceIte]
          refine List.mem_append_right _ ?_
          rw [hlast_eq]
          exact List.mem_singleton_self _
        change applySharedWrites mem ws (TreeAddr.globalPref lvl (levelCount N s lvl)) = _
        rw [applySharedWrites_of_mem_nodup _ _ hnodup hmem, hprod_eq, hlast_eq]
    · intro r' hr' b hb j hj
      change applySharedWrites mem ws (TreeAddr.localPref r' b j) = _
      rw [applySharedWrites_of_not_mem]
      · exact hloc r' (Nat.lt_succ_of_lt hr') b hb j hj
      · intro p hp
        rw [show ws = r.allWrites (fun _ => ()) mem from rfl, AMPCRound.allWrites_eq_flatMap] at hp
        rw [List.mem_flatMap] at hp
        obtain ⟨b', _, hpb⟩ := hp
        rw [hb_writes b'] at hpb
        by_cases hb' : b'.val < levelCount N s (lvl + 1)
        · simp only [hb', ↓reduceIte] at hpb
          rw [List.mem_append] at hpb
          rcases hpb with hbody | htail
          · rw [List.mem_map] at hbody
            obtain ⟨u, _, rfl⟩ := hbody
            intro hEq; cases hEq
          · by_cases hlast : b'.val + 1 = levelCount N s (lvl + 1)
            · simp only [hlast, ↓reduceIte, List.mem_singleton] at htail
              subst htail; intro hEq; cases hEq
            · simp only [hlast, ↓reduceIte, List.not_mem_nil] at htail
        · simp [hb'] at hpb
  -- Run down-sweep induction over `d = 0, ..., h`.
  have hdown_base : downInv h mid.2 := by
    refine ⟨fun k hk => ?_, hmid_inv.2.1⟩
    have htop := levelCount_le_one_of_le_pow hs1 hpow
    have hk0 : k = 0 := by
      rcases hk with hlt | ⟨hlt, _⟩ <;> omega
    subst hk0
    simpa using hmid_inv.2.2 rfl
  -- Note `(List.range h).reverse = [h - 1, h - 2, ..., 0]`.
  have hrev_drop : ∀ d ≤ h,
      downInv (h - d) (runAMPCRounds
        (((List.range h).reverse.take d).map fun lvl => prefixDownRound (G := G) M N s lvl)
        (fun _ => ()) mid.2).2 := by
    intro d hd
    induction d with
    | zero =>
      simpa only [List.take_zero, List.map_nil, runAMPCRounds_nil, Nat.sub_zero] using hdown_base
    | succ d ih =>
      have htake_eq : (List.range h).reverse.take (d + 1) =
          (List.range h).reverse.take d ++ [h - (d + 1)] := by
        have hlen : ((List.range h).reverse).length = h := by simp
        rw [List.take_succ_eq_append_getElem (by omega)]
        congr 2
        rw [List.getElem_reverse, List.getElem_range]
        simp only [List.length_range]
        omega
      rw [htake_eq, List.map_append, List.map_singleton, runAMPCRounds_append]
      dsimp only
      have hst_eq : (runAMPCRounds
          (((List.range h).reverse.take d).map fun lvl => prefixDownRound (G := G) M N s lvl)
          (fun _ => ()) mid.2).1 = fun _ => () :=
        Subsingleton.elim _ _
      rw [hst_eq]
      have hprev := ih (by omega)
      have hsub_eq : h - d = (h - (d + 1)) + 1 := by omega
      rw [hsub_eq] at hprev
      exact hdown_step (h - (d + 1)) (by omega) _ hprev
  dsimp only
  unfold ampcPrefixProduct
  dsimp only
  rw [runAMPCRounds_append]
  have hmid_st : mid.1 = fun _ => () := by funext x; cases _ : mid.1 x; rfl
  change ∀ k ≤ N,
    (runAMPCRounds ((List.range h).reverse.map fun lvl => prefixDownRound (G := G) M N s lvl)
      mid.1 mid.2).2 (TreeAddr.globalPref 0 k) = some ((A.take k).prod)
  rw [hmid_st]
  have hfinal := hrev_drop h le_rfl
  rw [List.take_of_length_le (by simp), Nat.sub_self] at hfinal
  intro k hk
  have hk_disj : k < levelCount N s 0 ∨ (0 < h ∧ k = levelCount N s 0) := by
    simp only [levelCount]
    rcases lt_or_eq_of_le hk with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨hh, rfl⟩
  simpa [pow_zero, mul_one] using hfinal.1 k hk_disj

private theorem sum_const_two_eq {α : Type*} (l : List α) :
    (l.map fun _ => (1 + 1 : ℕ)).sum = 2 * l.length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem prefixUpRound_bounds {G : Type*} [Monoid G] (M N s h r : ℕ)
    (mem : TreeAddr → Option G) (b : Fin M) :
    let rd := prefixUpRound (G := G) M N s h r
    let len := min s (levelCount N s r - b.val * s)
    (rd.run b ()).reads mem ≤ (if b.val < levelCount N s (r + 1) then len else 0) ∧
    rd.writeWords (fun _ => 1) (fun _ => ()) mem b ≤
      (if b.val < levelCount N s (r + 1) then 2 * len + 6 else 0) ∧
    rd.localWork (fun _ => 1) (fun _ => ()) mem b ≤
      (if b.val < levelCount N s (r + 1) then 6 * len + 10 else 1) ∧
    ((rd.run b ()).eval mem).2.length ≤
      (if b.val < levelCount N s (r + 1) then len + 3 else 0) := by
  dsimp only
  rw [AMPCRound.localWork_eq, AMPCRound.writeWords_eq_sum]
  unfold prefixUpRound
  dsimp only
  by_cases hb : b.val < levelCount N s (r + 1)
  · simp only [hb, ↓reduceIte]
    rw [AdaptiveProc.reads_seq, AdaptiveProc.reads_readList, AdaptiveProc.work_seq,
      AdaptiveProc.work_readList, AdaptiveProc.eval_seq, AdaptiveProc.eval_readList]
    simp only [List.length_map, List.length_range, AdaptiveProc.reads_done, AdaptiveProc.work_done,
      AdaptiveProc.eval_done, Nat.add_zero]
    rw [sum_const_two_eq, List.length_append, List.length_cons, List.length_map, List.length_range]
    have hroot_le : (if r + 1 = h ∧ b.val = 0 then
        [(TreeAddr.globalPref h 0, (1 : G))] else []).length ≤ 1 := by
      by_cases hr : r + 1 = h ∧ b.val = 0 <;> simp [hr]
    omega
  · simp only [hb, ↓reduceIte, AdaptiveProc.reads_done, AdaptiveProc.work_done,
      AdaptiveProc.eval_done, List.map_nil, List.sum_nil, List.length_nil]
    omega

private theorem prefixDownRound_bounds {G : Type*} [Monoid G] (M N s lvl : ℕ)
    (mem : TreeAddr → Option G) (b : Fin M) :
    let rd := prefixDownRound (G := G) M N s lvl
    let len := min s (levelCount N s lvl - b.val * s)
    (rd.run b ()).reads mem ≤ (if b.val < levelCount N s (lvl + 1) then len + 2 else 0) ∧
    rd.writeWords (fun _ => 1) (fun _ => ()) mem b ≤
      (if b.val < levelCount N s (lvl + 1) then 2 * len + 2 else 0) ∧
    rd.localWork (fun _ => 1) (fun _ => ()) mem b ≤
      (if b.val < levelCount N s (lvl + 1) then 6 * len + 10 else 1) ∧
    ((rd.run b ()).eval mem).2.length ≤
      (if b.val < levelCount N s (lvl + 1) then len + 1 else 0) := by
  dsimp only
  rw [AMPCRound.localWork_eq, AMPCRound.writeWords_eq_sum]
  unfold prefixDownRound
  dsimp only
  by_cases hb : b.val < levelCount N s (lvl + 1)
  · simp only [hb, ↓reduceIte]
    rw [AdaptiveProc.reads_seq, AdaptiveProc.reads_readList, AdaptiveProc.work_seq,
      AdaptiveProc.work_readList, AdaptiveProc.eval_seq, AdaptiveProc.eval_readList]
    simp only [List.length_cons, List.length_map, List.length_range, AdaptiveProc.reads_done,
      AdaptiveProc.work_done, AdaptiveProc.eval_done, Nat.add_zero]
    rw [sum_const_two_eq, List.length_append, List.length_map, List.length_range]
    by_cases hl : b.val + 1 = levelCount N s (lvl + 1) <;>
      simp only [hl, ↓reduceIte, List.length_cons, List.length_nil] <;> omega
  · simp only [hb, ↓reduceIte, AdaptiveProc.reads_done, AdaptiveProc.work_done,
      AdaptiveProc.eval_done, List.map_nil, List.sum_nil, List.length_nil]
    omega

/-- Per-round read and write-count bounds for every round in `ampcPrefixProduct`:
every machine issues at most `s + 2` adaptive reads and emits at most `s + 3` writes. -/
theorem ampcPrefixProduct_round_reads_writes_le {G : Type*} [Monoid G] (M N s h : ℕ)
    {rd : AMPCRound M Unit TreeAddr G}
    (hrd : rd ∈ (ampcPrefixProduct (G := G) M N s h).rounds)
    (mem : TreeAddr → Option G) (b : Fin M) :
    (rd.run b ()).reads mem ≤ s + 2 ∧ ((rd.run b ()).eval mem).2.length ≤ s + 3 := by
  rw [ampcPrefixProduct_rounds, List.mem_append, List.mem_map, List.mem_map] at hrd
  rcases hrd with ⟨r, _, rfl⟩ | ⟨lvl, _, rfl⟩
  · have hb := prefixUpRound_bounds (G := G) M N s h r mem b
    have hmin : min s (levelCount N s r - b.val * s) ≤ s := Nat.min_le_left _ _
    split_ifs at hb <;> omega
  · have hb := prefixDownRound_bounds (G := G) M N s lvl mem b
    have hmin : min s (levelCount N s lvl - b.val * s) ≤ s := Nat.min_le_left _ _
    split_ifs at hb <;> omega

private theorem sum_levelCount_block_len_le (M N s r : ℕ) :
    (∑ b : Fin M, if b.val < levelCount N s (r + 1) then
      min s (levelCount N s r - b.val * s) else 0) ≤ levelCount N s r := by
  have hgen : ∀ (k : ℕ),
      (∑ b ∈ Finset.range k, min s (levelCount N s r - b * s)) ≤ levelCount N s r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      by_cases hle : k * s ≤ levelCount N s r
      · have hprev : ∑ b ∈ Finset.range k, min s (levelCount N s r - b * s) = k * s := by
          have hterm : ∀ b ∈ Finset.range k, min s (levelCount N s r - b * s) = s := by
            intro b hb
            rw [Finset.mem_range] at hb
            have h1 : (b + 1) * s ≤ k * s := Nat.mul_le_mul_right s hb
            have h2 : b * s + s = (b + 1) * s := (Nat.succ_mul b s).symm
            exact Nat.min_eq_left (by omega)
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
        rw [hprev]
        have : min s (levelCount N s r - k * s) ≤ levelCount N s r - k * s := Nat.min_le_right _ _
        omega
      · have h0 : levelCount N s r - k * s = 0 := by omega
        rw [h0, Nat.min_zero, add_zero]
        exact ih
  calc
    (∑ b : Fin M, if b.val < levelCount N s (r + 1) then
        min s (levelCount N s r - b.val * s) else 0)
        ≤ ∑ b : Fin M, min s (levelCount N s r - b.val * s) :=
      Finset.sum_le_sum fun b _ => by split_ifs <;> omega
    _ = ∑ b ∈ Finset.range M, min s (levelCount N s r - b * s) :=
      Fin.sum_univ_eq_sum_range (fun b => min s (levelCount N s r - b * s)) M
    _ ≤ levelCount N s r := hgen M

private theorem sum_levelCount_active_le (M N s r : ℕ) :
    (∑ b : Fin M, if b.val < levelCount N s (r + 1) then 1 else 0) ≤
      levelCount N s (r + 1) := by
  have h1 : (∑ b : Fin M, if b.val < levelCount N s (r + 1) then 1 else 0) =
      (Finset.univ.filter fun b : Fin M => b.val < levelCount N s (r + 1)).card := by
    simp
  rw [h1]
  have hinj : Function.Injective (Fin.val : Fin M → ℕ) := Fin.val_injective
  calc
    (Finset.univ.filter fun b : Fin M => b.val < levelCount N s (r + 1)).card
        = ((Finset.univ.filter fun b : Fin M =>
            b.val < levelCount N s (r + 1)).image Fin.val).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.range (levelCount N s (r + 1))).card := by
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
    _ = levelCount N s (r + 1) := Finset.card_range _

private theorem ampcMaxLocalMemRounds_unit_le {G : Type*} {M s : ℕ}
    (rs : List (AMPCRound M Unit TreeAddr G)) (st : Fin M → Unit) (mem : TreeAddr → Option G)
    (hall : ∀ rd ∈ rs, ∀ m (b : Fin M),
      (rd.run b ()).reads m ≤ s + 2 ∧
      rd.writeWords (fun _ => 1) (fun _ => ()) m b ≤ 2 * s + 6) :
    ampcMaxLocalMemRounds (fun _ => 1) (fun _ => 1) rs st mem ≤ 2 * s + 6 := by
  induction rs generalizing st mem with
  | nil =>
    exact ampcMaxLocalMemRounds_nil_le _ _ _ _ fun _ => by omega
  | cons rd tl ih =>
    have hst_u : st = fun _ => () := by funext x; cases st x; rfl
    subst hst_u
    refine ampcMaxLocalMemRounds_cons_le _ _ _ _ _ _ (fun b => ?_)
      (ih _ _ fun r' hr' => hall r' (List.mem_cons_of_mem _ hr'))
    have hb := hall rd List.mem_cons_self mem b
    exact AMPCRound.localMem_le (by omega) (by omega) (by omega) (by omega)

private theorem ampcSharedWordsRounds_map_unit_le {G ι : Type*} {M : ℕ}
    (l : List ι) (f : ι → AMPCRound M Unit TreeAddr G) (bound : ι → ℕ)
    (st : Fin M → Unit) (mem : TreeAddr → Option G)
    (hb : ∀ a ∈ l, ∀ m, ∑ b : Fin M, (f a).writeWords (fun _ => 1) (fun _ => ()) m b ≤ bound a) :
    ampcSharedWordsRounds (fun _ => 1) (l.map f) st mem ≤ (l.map bound).sum := by
  induction l generalizing st mem with
  | nil => simp
  | cons a tl ih =>
    have hst_u : st = fun _ => () := by funext x; cases st x; rfl
    subst hst_u
    simp only [List.map_cons, ampcSharedWordsRounds_cons, List.sum_cons]
    have h1 := hb a List.mem_cons_self mem
    have h2 := ih ((f a).step (fun _ => ()) mem).1 ((f a).step (fun _ => ()) mem).2
      fun c hc => hb c (List.mem_cons_of_mem _ hc)
    omega

private theorem ampcTotalWorkRounds_map_unit_le {G ι : Type*} {M : ℕ}
    (l : List ι) (f : ι → AMPCRound M Unit TreeAddr G) (bound : ι → ℕ)
    (st : Fin M → Unit) (mem : TreeAddr → Option G)
    (hb : ∀ a ∈ l, ∀ m, ∑ b : Fin M, (f a).localWork (fun _ => 1) (fun _ => ()) m b ≤ bound a) :
    ampcTotalWorkRounds (fun _ => 1) (l.map f) st mem ≤ (l.map bound).sum := by
  induction l generalizing st mem with
  | nil => simp
  | cons a tl ih =>
    have hst_u : st = fun _ => () := by funext x; cases st x; rfl
    subst hst_u
    simp only [List.map_cons, ampcTotalWorkRounds_cons, List.sum_cons]
    have h1 := hb a List.mem_cons_self mem
    have h2 := ih ((f a).step (fun _ => ()) mem).1 ((f a).step (fun _ => ()) mem).2
      fun c hc => hb c (List.mem_cons_of_mem _ hc)
    omega

private theorem list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

/-- **Resource bounds of `2h`-round AMPC `s`-ary tree prefix-product**:
For `s ≥ 2`, the protocol executes in `2 * h` rounds with per-machine local memory `≤ 2 * s + 6`,
total shared memory written `≤ 16 * N + 16 * h`, and total work `≤ 44 * N + 36 * h + 2 * h * M`. -/
theorem ampcPrefixProduct_resources {G : Type*} [Monoid G] {M N s h : ℕ}
    (hs : 2 ≤ s) (A : List G) :
    let P := ampcPrefixProduct (G := G) M N s h
    P.numRounds = 2 * h ∧
      P.maxLocalMem A ≤ 2 * s + 6 ∧
      ampcSharedWordsRounds P.valWords P.rounds (P.initState A) (P.initMem A) ≤ 16 * N + 16 * h ∧
      ampcTotalWorkRounds P.valWords P.rounds (P.initState A) (P.initMem A) ≤
        44 * N + 36 * h + 2 * h * M := by
  have hnum : (ampcPrefixProduct (G := G) M N s h).numRounds = 2 * h := by
    rw [AMPCProtocol.numRounds_eq]
    simp; omega
  have hlocal : (ampcPrefixProduct (G := G) M N s h).maxLocalMem A ≤ 2 * s + 6 := by
    rw [AMPCProtocol.maxLocalMem_eq]
    unfold ampcPrefixProduct
    dsimp only
    apply ampcMaxLocalMemRounds_unit_le
    intro rd hrd m b
    rw [List.mem_append, List.mem_map, List.mem_map] at hrd
    rcases hrd with ⟨r, _, rfl⟩ | ⟨lvl, _, rfl⟩
    · have hb := prefixUpRound_bounds (G := G) M N s h r m b
      have hmin : min s (levelCount N s r - b.val * s) ≤ s := Nat.min_le_left _ _
      split_ifs at hb <;> omega
    · have hb := prefixDownRound_bounds (G := G) M N s lvl m b
      have hmin : min s (levelCount N s lvl - b.val * s) ≤ s := Nat.min_le_left _ _
      split_ifs at hb <;> omega
  have hsum_lc : ∑ r ∈ Finset.range h, levelCount N s r ≤ 2 * N + h := sum_levelCount_le hs h
  have hsum_lc1_tight : ∑ r ∈ Finset.range h, levelCount N s (r + 1) ≤ N + h := by
    have h2 : 2 * ∑ r ∈ Finset.range h, levelCount N s (r + 1) ≤
        (∑ r ∈ Finset.range h, levelCount N s r) + h := by
      calc
        2 * ∑ r ∈ Finset.range h, levelCount N s (r + 1)
            = ∑ r ∈ Finset.range h, 2 * levelCount N s (r + 1) := Finset.mul_sum ..
        _ ≤ ∑ r ∈ Finset.range h, (levelCount N s r + 1) :=
          Finset.sum_le_sum fun r _ => two_mul_levelCount_succ_le (N := N) hs r
        _ = (∑ r ∈ Finset.range h, levelCount N s r) + h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  set upRs := (List.range h).map fun r => prefixUpRound (G := G) M N s h r
  set mid := runAMPCRounds upRs (fun _ => ()) (initTreeMem A)
  have hshared : ampcSharedWordsRounds (ampcPrefixProduct (G := G) M N s h).valWords
      (ampcPrefixProduct (G := G) M N s h).rounds
      ((ampcPrefixProduct (G := G) M N s h).initState A)
      ((ampcPrefixProduct (G := G) M N s h).initMem A) ≤ 16 * N + 16 * h := by
    unfold ampcPrefixProduct
    dsimp only
    rw [ampcSharedWordsRounds_append]
    have hup_s := ampcSharedWordsRounds_map_unit_le (List.range h)
      (fun r => prefixUpRound (G := G) M N s h r)
      (fun r => 2 * levelCount N s r + 6 * levelCount N s (r + 1)) (fun _ => ()) (initTreeMem A)
      (fun r _ m => by
        calc
          ∑ b : Fin M,
              (prefixUpRound (G := G) M N s h r).writeWords (fun _ => 1) (fun _ => ()) m b
              ≤ ∑ b : Fin M, (if b.val < levelCount N s (r + 1) then
                  2 * min s (levelCount N s r - b.val * s) + 6 else 0) :=
            Finset.sum_le_sum fun b _ => (prefixUpRound_bounds (G := G) M N s h r m b).2.1
          _ = 2 * (∑ b : Fin M, if b.val < levelCount N s (r + 1) then
                min s (levelCount N s r - b.val * s) else 0) +
              6 * (∑ b : Fin M, if b.val < levelCount N s (r + 1) then 1 else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> ring
          _ ≤ 2 * levelCount N s r + 6 * levelCount N s (r + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 (sum_levelCount_block_len_le M N s r))
              (Nat.mul_le_mul_left 6 (sum_levelCount_active_le M N s r)))
    have hdown_s := ampcSharedWordsRounds_map_unit_le (List.range h).reverse
      (fun lvl => prefixDownRound (G := G) M N s lvl)
      (fun lvl => 2 * levelCount N s lvl + 2 * levelCount N s (lvl + 1)) mid.1 mid.2
      (fun lvl _ m => by
        calc
          ∑ b : Fin M,
              (prefixDownRound (G := G) M N s lvl).writeWords (fun _ => 1) (fun _ => ()) m b
              ≤ ∑ b : Fin M, (if b.val < levelCount N s (lvl + 1) then
                  2 * min s (levelCount N s lvl - b.val * s) + 2 else 0) :=
            Finset.sum_le_sum fun b _ => (prefixDownRound_bounds (G := G) M N s lvl m b).2.1
          _ = 2 * (∑ b : Fin M, if b.val < levelCount N s (lvl + 1) then
                min s (levelCount N s lvl - b.val * s) else 0) +
              2 * (∑ b : Fin M, if b.val < levelCount N s (lvl + 1) then 1 else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> ring
          _ ≤ 2 * levelCount N s lvl + 2 * levelCount N s (lvl + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 (sum_levelCount_block_len_le M N s lvl))
              (Nat.mul_le_mul_left 2 (sum_levelCount_active_le M N s lvl)))
    have hup_tight : ((List.range h).map fun r =>
        2 * levelCount N s r + 6 * levelCount N s (r + 1)).sum ≤ 10 * N + 8 * h := by
      rw [list_sum_map_range, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      omega
    have hdown_tight : (((List.range h).reverse).map fun lvl =>
        2 * levelCount N s lvl + 2 * levelCount N s (lvl + 1)).sum ≤ 6 * N + 4 * h := by
      rw [List.map_reverse, List.sum_reverse, list_sum_map_range,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      omega
    dsimp only [mid, upRs] at hdown_s
    omega
  have hwork : ampcTotalWorkRounds (ampcPrefixProduct (G := G) M N s h).valWords
      (ampcPrefixProduct (G := G) M N s h).rounds
      ((ampcPrefixProduct (G := G) M N s h).initState A)
      ((ampcPrefixProduct (G := G) M N s h).initMem A) ≤ 44 * N + 36 * h + 2 * h * M := by
    unfold ampcPrefixProduct
    dsimp only
    rw [ampcTotalWorkRounds_append]
    have hup_w := ampcTotalWorkRounds_map_unit_le (List.range h)
      (fun r => prefixUpRound (G := G) M N s h r)
      (fun r => 6 * levelCount N s r + 10 * levelCount N s (r + 1) + M)
      (fun _ => ()) (initTreeMem A)
      (fun r _ m => by
        calc
          ∑ b : Fin M,
              (prefixUpRound (G := G) M N s h r).localWork (fun _ => 1) (fun _ => ()) m b
              ≤ ∑ b : Fin M, ((if b.val < levelCount N s (r + 1) then
                  6 * min s (levelCount N s r - b.val * s) + 10 else 0) + 1) :=
            Finset.sum_le_sum fun b _ => by
              have hb := (prefixUpRound_bounds (G := G) M N s h r m b).2.2.1
              split_ifs at hb ⊢ <;> omega
          _ = 6 * (∑ b : Fin M, if b.val < levelCount N s (r + 1) then
                min s (levelCount N s r - b.val * s) else 0) +
              10 * (∑ b : Fin M, if b.val < levelCount N s (r + 1) then 1 else 0) + M := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> ring
          _ ≤ 6 * levelCount N s r + 10 * levelCount N s (r + 1) + M :=
            Nat.add_le_add_right
              (Nat.add_le_add (Nat.mul_le_mul_left 6 (sum_levelCount_block_len_le M N s r))
                (Nat.mul_le_mul_left 10 (sum_levelCount_active_le M N s r))) M)
    have hdown_w := ampcTotalWorkRounds_map_unit_le (List.range h).reverse
      (fun lvl => prefixDownRound (G := G) M N s lvl)
      (fun lvl => 6 * levelCount N s lvl + 10 * levelCount N s (lvl + 1) + M) mid.1 mid.2
      (fun lvl _ m => by
        calc
          ∑ b : Fin M,
              (prefixDownRound (G := G) M N s lvl).localWork (fun _ => 1) (fun _ => ()) m b
              ≤ ∑ b : Fin M, ((if b.val < levelCount N s (lvl + 1) then
                  6 * min s (levelCount N s lvl - b.val * s) + 10 else 0) + 1) :=
            Finset.sum_le_sum fun b _ => by
              have hb := (prefixDownRound_bounds (G := G) M N s lvl m b).2.2.1
              split_ifs at hb ⊢ <;> omega
          _ = 6 * (∑ b : Fin M, if b.val < levelCount N s (lvl + 1) then
                min s (levelCount N s lvl - b.val * s) else 0) +
              10 * (∑ b : Fin M, if b.val < levelCount N s (lvl + 1) then 1 else 0) + M := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> ring
          _ ≤ 6 * levelCount N s lvl + 10 * levelCount N s (lvl + 1) + M :=
            Nat.add_le_add_right
              (Nat.add_le_add (Nat.mul_le_mul_left 6 (sum_levelCount_block_len_le M N s lvl))
                (Nat.mul_le_mul_left 10 (sum_levelCount_active_le M N s lvl))) M)
    have hsum_w : ((List.range h).map fun r =>
        6 * levelCount N s r + 10 * levelCount N s (r + 1) + M).sum ≤
        22 * N + 16 * h + h * M := by
      rw [list_sum_map_range, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    have hsum_w_rev : (((List.range h).reverse).map fun lvl =>
        6 * levelCount N s lvl + 10 * levelCount N s (lvl + 1) + M).sum ≤
        22 * N + 16 * h + h * M := by
      rw [List.map_reverse, List.sum_reverse]
      exact hsum_w
    have : 2 * h * M = h * M + h * M := by ring
    dsimp only [mid, upRs] at hdown_w
    omega
  exact ⟨hnum, hlocal, hshared, hwork⟩

end Papers.arxiv_2511_13014

