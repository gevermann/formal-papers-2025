module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.Singletons

import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Product Arena and Backward Attractor DP for Mostly-Singleton Games

This module formalizes the game-theoretic core of **Theorem 4** (`\label{thm:genReachFPT}`,
`main.tex:480–528`):

* `prodGame`: the product arena `V × 2^{[k]}` tracking visited non-singleton targets `F_0, …,
  F_{k-1}`, with exact vertex count `|V| · 2^k` (`prodGame_numVerts`) and exact edge count
  `|E| · 2^k` (`prodGame_numEdges`).
* `prodDP`: backward attractor dynamic programming over deduplicated singleton targets with
  strictly increasing Eve-attractors.
* `evWinsGenReach_prodDP_iff`: exact equivalence between Eve winning `G` and membership of the
  initial product state in `prodDP`.
-/

public section

namespace Papers.arxiv_2509_14091

open GenReachGame

/-! ### Bitmask Helpers and Product Arena `V × 2^{[k]}` -/

/-- Bitmask `< 2 ^ ns.length` whose `j`-th bit is `1` iff `v ∈ ns[j]`. -/
@[expose]
def hitMask {n : ℕ} : List (Finset (Fin n)) → Fin n → ℕ
  | [], _ => 0
  | F :: rest, v => (if v ∈ F then 1 else 0) + 2 * hitMask rest v

/-- `hitMask` on the empty list is `0`. -/
theorem hitMask_nil {n : ℕ} (v : Fin n) : hitMask ([] : List (Finset (Fin n))) v = 0 := rfl

/-- Recursive step for `hitMask`. -/
theorem hitMask_cons {n : ℕ} (F : Finset (Fin n)) (rest : List (Finset (Fin n))) (v : Fin n) :
    hitMask (F :: rest) v = (if v ∈ F then 1 else 0) + 2 * hitMask rest v := rfl

/-- `hitMask ns v < 2 ^ ns.length`. -/
theorem hitMask_lt {n : ℕ} (ns : List (Finset (Fin n))) (v : Fin n) :
    hitMask ns v < 2 ^ ns.length := by
  induction ns with
  | nil => simp [hitMask]
  | cons F rest ih =>
    simp only [hitMask, List.length_cons, pow_succ']
    split_ifs <;> omega

/-- Bit `j` of `hitMask ns v` tests membership `v ∈ ns[j]`. -/
theorem testBit_hitMask {n : ℕ} (ns : List (Finset (Fin n))) (v : Fin n) (j : ℕ) :
    (hitMask ns v).testBit j =
      if hj : j < ns.length then decide (v ∈ ns[j]'hj) else false := by
  induction ns generalizing j with
  | nil => simp [hitMask]
  | cons F rest ih =>
    cases j with
    | zero =>
      simp only [hitMask, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      by_cases hv : v ∈ F <;> simp [hv, Nat.testBit_zero]
    | succ j =>
      simp only [hitMask, List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have hdiv : ((if v ∈ F then 1 else 0) + 2 * hitMask rest v) / 2 = hitMask rest v := by
        split_ifs <;> omega
      rw [Nat.testBit_succ, hdiv]
      exact ih j

private theorem testBit_eq_false_of_lt_two_pow {m k j : ℕ} (hm : m < 2 ^ k) (hj : k ≤ j) :
    m.testBit j = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hj))

/-- Bitwise OR of two `< 2 ^ k` masks stays `< 2 ^ k`. -/
theorem or_lt_two_pow {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) : (a ||| b) < 2 ^ k := by
  induction k generalizing a b with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; simp
  | succ k ih =>
    have ha' : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
    have hb' : b / 2 < 2 ^ k := by rw [pow_succ'] at hb; omega
    have hdiv : (a ||| b) / 2 = a / 2 ||| b / 2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [← Nat.testBit_succ, Nat.testBit_or, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
    have hlt := ih ha' hb'
    rw [pow_succ']
    omega

/-- Full bitmask `2 ^ k - 1` (all `k` bits set). -/
@[expose]
def fullMask (k : ℕ) : Fin (2 ^ k) :=
  ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩

/-- Underlying natural number of `fullMask k`. -/
theorem fullMask_val (k : ℕ) : (fullMask k).val = 2 ^ k - 1 := rfl

/-- Bit `j < k` of `2 ^ k - 1` is `true`. -/
theorem testBit_fullMask {k j : ℕ} (hj : j < k) : (2 ^ k - 1).testBit j = true := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero =>
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      simp only [Nat.testBit_zero, decide_eq_true_eq]
      rw [pow_succ']
      omega
    | succ j =>
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
        rw [pow_succ']; omega
      rw [Nat.testBit_succ, hdiv]
      exact ih (by omega)

/-- A `< 2 ^ k` natural whose bits `0, …, k - 1` are all `true` equals `2 ^ k - 1`. -/
theorem eq_fullMask_of_forall_testBit {m k : ℕ} (hm : m < 2 ^ k)
    (hbits : ∀ j < k, m.testBit j = true) : m = 2 ^ k - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · rw [hbits j hj, testBit_fullMask hj]
  · have h1 : m.testBit j = false := testBit_eq_false_of_lt_two_pow hm (by omega)
    have h2 : (2 ^ k - 1).testBit j = false :=
      testBit_eq_false_of_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos) (by omega)
    rw [h1, h2]

/-- Product arena `V × 2^{[k]}` (`main.tex:493–495`) with vertices indexed by `m * |V| + u`
and deterministic memory updates `(u, m) → (v, m ||| hitMask ns v)` for each edge `u → v` of `G`. -/
@[expose]
def prodGame (G : GenReachGame) (ns : List (Finset (Fin G.numVerts))) : GenReachGame where
  numVerts := G.numVerts * 2 ^ ns.length
  adj x y :=
    let u : Fin G.numVerts := ⟨x.val % G.numVerts, Nat.mod_lt _ (Fin.pos G.start)⟩
    let v : Fin G.numVerts := ⟨y.val % G.numVerts, Nat.mod_lt _ (Fin.pos G.start)⟩
    G.adj u v && decide (y.val / G.numVerts = (x.val / G.numVerts) ||| hitMask ns v)
  deadlockFree x := by
    let u : Fin G.numVerts := ⟨x.val % G.numVerts, Nat.mod_lt _ (Fin.pos G.start)⟩
    obtain ⟨v, hv⟩ := G.deadlockFree u
    have hm_lt : x.val / G.numVerts < 2 ^ ns.length := Nat.div_lt_of_lt_mul x.isLt
    have hm'_lt : (x.val / G.numVerts) ||| hitMask ns v < 2 ^ ns.length :=
      or_lt_two_pow hm_lt (hitMask_lt ns v)
    let y : Fin (G.numVerts * 2 ^ ns.length) :=
      ⟨((x.val / G.numVerts) ||| hitMask ns v) * G.numVerts + v.val, by
        have h1 := Nat.mul_add_lt_mul_of_lt_of_lt hm'_lt v.isLt
        linarith [Nat.mul_comm G.numVerts (2 ^ ns.length)]⟩
    refine ⟨y, ?_⟩
    have hy_mod : y.val % G.numVerts = v.val := by
      simp [y, Nat.add_mod, Nat.mod_eq_of_lt v.isLt]
    have hy_div : y.val / G.numVerts = (x.val / G.numVerts) ||| hitMask ns v := by
      simp only [y]
      rw [Nat.mul_comm, Nat.mul_add_div (Fin.pos G.start), Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hv_eq : (⟨y.val % G.numVerts, Nat.mod_lt _ (Fin.pos G.start)⟩ : Fin G.numVerts) = v :=
      Fin.ext hy_mod
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [hv_eq, hy_div]
    exact ⟨hv, rfl⟩
  isEve x := G.isEve ⟨x.val % G.numVerts, Nat.mod_lt _ (Fin.pos G.start)⟩
  start := ⟨hitMask ns G.start * G.numVerts + G.start.val, by
    have h1 := Nat.mul_add_lt_mul_of_lt_of_lt (hitMask_lt ns G.start) G.start.isLt
    linarith [Nat.mul_comm G.numVerts (2 ^ ns.length)]⟩
  numTargets := 0
  targets i := Fin.elim0 i

/-- Vertex encoding `(u, mask) ↦ mask * n + u` into `Fin (prodGame G ns).numVerts`. -/
@[expose]
def prodVert (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (u : Fin G.numVerts) (m : Fin (2 ^ ns.length)) :
    Fin (prodGame G ns).numVerts :=
  ⟨m.val * G.numVerts + u.val, by
    have h1 := Nat.mul_add_lt_mul_of_lt_of_lt m.isLt u.isLt
    change m.val * G.numVerts + u.val < G.numVerts * 2 ^ ns.length
    linarith [Nat.mul_comm G.numVerts (2 ^ ns.length)]⟩

/-- First projection `vertOf (m, u) = u`. -/
@[expose]
def vertOf (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (x : Fin (prodGame G ns).numVerts) : Fin G.numVerts :=
  ⟨x.val % G.numVerts, Nat.mod_lt _ (Fin.pos G.start)⟩

/-- Second projection `maskOf (m, u) = m`. -/
@[expose]
def maskOf (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (x : Fin (prodGame G ns).numVerts) : Fin (2 ^ ns.length) :=
  ⟨x.val / G.numVerts, Nat.div_lt_of_lt_mul x.isLt⟩

/-- Underlying index of `prodVert G ns u m`. -/
theorem prodVert_val (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (u : Fin G.numVerts) (m : Fin (2 ^ ns.length)) :
    (prodVert G ns u m).val = m.val * G.numVerts + u.val := rfl

/-- Underlying index of `vertOf G ns x`. -/
theorem vertOf_val (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (x : Fin (prodGame G ns).numVerts) :
    (vertOf G ns x).val = x.val % G.numVerts := rfl

/-- Underlying index of `maskOf G ns x`. -/
theorem maskOf_val (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (x : Fin (prodGame G ns).numVerts) :
    (maskOf G ns x).val = x.val / G.numVerts := rfl

@[simp]
theorem vertOf_prodVert (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (u : Fin G.numVerts) (m : Fin (2 ^ ns.length)) :
    vertOf G ns (prodVert G ns u m) = u := by
  ext
  simp [vertOf, prodVert, Nat.add_mod, Nat.mod_eq_of_lt u.isLt]

@[simp]
theorem maskOf_prodVert (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (u : Fin G.numVerts) (m : Fin (2 ^ ns.length)) :
    maskOf G ns (prodVert G ns u m) = m := by
  ext
  simp only [maskOf, prodVert]
  rw [Nat.mul_comm, Nat.mul_add_div (Fin.pos G.start), Nat.div_eq_of_lt u.isLt, Nat.add_zero]

@[simp]
theorem prodVert_vertOf_maskOf (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (x : Fin (prodGame G ns).numVerts) :
    prodVert G ns (vertOf G ns x) (maskOf G ns x) = x := by
  ext
  simp only [prodVert, vertOf, maskOf]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod x.val G.numVerts

theorem prodGame_adj_iff (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (x y : Fin (prodGame G ns).numVerts) :
    (prodGame G ns).adj x y = true ↔
      G.adj (vertOf G ns x) (vertOf G ns y) = true ∧
      (maskOf G ns y).val = (maskOf G ns x).val ||| hitMask ns (vertOf G ns y) := by
  simp [prodGame, vertOf, maskOf]

theorem prodGame_isEve (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (x : Fin (prodGame G ns).numVerts) :
    (prodGame G ns).isEve x = G.isEve (vertOf G ns x) := rfl

/-- The product arena has exactly `|V| · 2^k` vertices (`main.tex:525`). -/
theorem prodGame_numVerts (G : GenReachGame) (ns : List (Finset (Fin G.numVerts))) :
    (prodGame G ns).numVerts = G.numVerts * 2 ^ ns.length := rfl

/-- The product arena has exactly `|E| · 2^k` edges (`main.tex:526`). -/
theorem prodGame_numEdges (G : GenReachGame) (ns : List (Finset (Fin G.numVerts))) :
    (Finset.univ.filter fun p : Fin (prodGame G ns).numVerts × Fin (prodGame G ns).numVerts =>
      (prodGame G ns).adj p.1 p.2 = true).card =
    (Finset.univ.filter fun p : Fin G.numVerts × Fin G.numVerts => G.adj p.1 p.2 = true).card *
      2 ^ ns.length := by
  let S := Finset.univ.filter fun p : Fin G.numVerts × Fin G.numVerts => G.adj p.1 p.2 = true
  let T := Finset.univ.filter fun p : Fin (prodGame G ns).numVerts × Fin (prodGame G ns).numVerts =>
    (prodGame G ns).adj p.1 p.2 = true
  have hcard : T.card = (S ×ˢ (Finset.univ : Finset (Fin (2 ^ ns.length)))).card := by
    refine Finset.card_bij
      (fun p _ => ((vertOf G ns p.1, vertOf G ns p.2), maskOf G ns p.1))
      (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_) (fun q hq => ?_)
    · have hp' := (Finset.mem_filter.mp hp).2
      rw [prodGame_adj_iff] at hp'
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.1⟩,
        Finset.mem_univ _⟩
    · have hp₁' := (prodGame_adj_iff G ns p₁.1 p₁.2).mp (Finset.mem_filter.mp hp₁).2
      have hp₂' := (prodGame_adj_iff G ns p₂.1 p₂.2).mp (Finset.mem_filter.mp hp₂).2
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨hu, hv⟩, hm⟩ := h
      have hm2 : maskOf G ns p₁.2 = maskOf G ns p₂.2 := by
        ext; rw [hp₁'.2, hp₂'.2, hm, hv]
      exact Prod.ext
        (by rw [← prodVert_vertOf_maskOf G ns p₁.1, ← prodVert_vertOf_maskOf G ns p₂.1, hu, hm])
        (by rw [← prodVert_vertOf_maskOf G ns p₁.2, ← prodVert_vertOf_maskOf G ns p₂.2, hv, hm2])
    · rcases q with ⟨⟨u, v⟩, m⟩
      have hq' := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
      let m' : Fin (2 ^ ns.length) :=
        ⟨m.val ||| hitMask ns v, or_lt_two_pow m.isLt (hitMask_lt ns v)⟩
      refine ⟨(prodVert G ns u m, prodVert G ns v m'), ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [prodGame_adj_iff]
      simp [hq', m']
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-! ### Backward Attractor Dynamic Programming (`main.tex:497–524`) -/

/-- Backward attractor DP sets `A_i` on `prodGame G ns`:
* `prodDP G ns [] = Attr_P(V × {fullMask})`
* `prodDP G ns (t :: rest) = Attr_P({(t, m) ∈ prodDP G ns rest})` (`main.tex:497–498`). -/
@[expose]
def prodDP (G : GenReachGame) (ns : List (Finset (Fin G.numVerts))) :
    List (Fin G.numVerts) → Finset (Fin (prodGame G ns).numVerts)
  | [] =>
    (prodGame G ns).attr (Finset.univ.image fun u => prodVert G ns u (fullMask ns.length))
  | t :: rest =>
    (prodGame G ns).attr ((prodDP G ns rest).filter fun x => vertOf G ns x = t)

/-- Base case of the backward attractor DP `prodDP`. -/
theorem prodDP_nil (G : GenReachGame) (ns : List (Finset (Fin G.numVerts))) :
    prodDP G ns [] =
      (prodGame G ns).attr (Finset.univ.image fun u => prodVert G ns u (fullMask ns.length)) := rfl

/-- Inductive step of the backward attractor DP `prodDP`. -/
theorem prodDP_cons (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (t : Fin G.numVerts) (rest : List (Fin G.numVerts)) :
    prodDP G ns (t :: rest) =
      (prodGame G ns).attr ((prodDP G ns rest).filter fun x => vertOf G ns x = t) := rfl

/-- Auxiliary target set `D_i` at the head of `ts` in the backward DP. -/
private def prodDPTarget (G : GenReachGame) (ns : List (Finset (Fin G.numVerts))) :
    List (Fin G.numVerts) → Finset (Fin (prodGame G ns).numVerts)
  | [] => Finset.univ.image fun u => prodVert G ns u (fullMask ns.length)
  | t :: rest => (prodDP G ns rest).filter fun x => vertOf G ns x = t

private theorem prodDP_eq_attr_target (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (ts : List (Fin G.numVerts)) :
    prodDP G ns ts = (prodGame G ns).attr (prodDPTarget G ns ts) := by
  cases ts <;> rfl

/-- Deterministic cumulative hit-mask along a history list `l` in `G`. -/
private def histMask {n : ℕ} (ns : List (Finset (Fin n))) (l : List (Fin n)) : ℕ :=
  l.foldl (fun acc v => acc ||| hitMask ns v) 0

private theorem histMask_append_singleton {n : ℕ} (ns : List (Finset (Fin n)))
    (l : List (Fin n)) (v : Fin n) :
    histMask ns (l ++ [v]) = histMask ns l ||| hitMask ns v := by
  simp [histMask]

private theorem histMask_lt {n : ℕ} (ns : List (Finset (Fin n))) (l : List (Fin n)) :
    histMask ns l < 2 ^ ns.length := by
  have hfold : ∀ (l : List (Fin n)) (acc : ℕ), acc < 2 ^ ns.length →
      l.foldl (fun a v => a ||| hitMask ns v) acc < 2 ^ ns.length := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons v l ih => intro acc h; exact ih _ (or_lt_two_pow h (hitMask_lt ns v))
  exact hfold l 0 (Nat.two_pow_pos _)

private theorem testBit_histMask_iff {n : ℕ} (ns : List (Finset (Fin n))) (l : List (Fin n))
    {j : ℕ} (hj : j < ns.length) :
    (histMask ns l).testBit j = true ↔ ∃ v ∈ l, v ∈ ns[j]'hj := by
  have hfold : ∀ (l : List (Fin n)) (acc : ℕ),
      (l.foldl (fun a v => a ||| hitMask ns v) acc).testBit j = true ↔
        acc.testBit j = true ∨ ∃ v ∈ l, v ∈ ns[j]'hj := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons v l ih =>
      intro acc
      rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, testBit_hitMask]
      simp [hj, or_assoc]
  simpa [histMask] using hfold l 0

/-- Lift a nonempty prefix `h ++ [u]` of `G` into the product history of `prodGame G ns`. -/
private def liftHist (G : GenReachGame) (ns : List (Finset (Fin G.numVerts))) :
    List (Fin G.numVerts) → ℕ → List (Fin (prodGame G ns).numVerts)
  | [], _ => []
  | v :: rest, acc =>
    let acc' := acc ||| hitMask ns v
    if hlt : acc' < 2 ^ ns.length then
      prodVert G ns v ⟨acc', hlt⟩ :: liftHist G ns rest acc'
    else []

private theorem liftHist_append (G : GenReachGame) (ns : List (Finset (Fin G.numVerts)))
    (l : List (Fin G.numVerts)) (v : Fin G.numVerts) (acc : ℕ) (hacc : acc < 2 ^ ns.length) :
    liftHist G ns (l ++ [v]) acc =
      liftHist G ns l acc ++
        [prodVert G ns v ⟨l.foldl (fun a w => a ||| hitMask ns w) acc ||| hitMask ns v,
          or_lt_two_pow (by
            clear v
            induction l generalizing acc with
            | nil => exact hacc
            | cons w _ ih => exact ih _ (or_lt_two_pow hacc (hitMask_lt ns w)))
            (hitMask_lt ns v)⟩] := by
  induction l generalizing acc with
  | nil =>
    have hlt := or_lt_two_pow hacc (hitMask_lt ns v)
    simp [liftHist, hlt]
  | cons w l ih =>
    have hlt := or_lt_two_pow hacc (hitMask_lt ns w)
    simp only [List.cons_append, liftHist, hlt, ↓reduceDIte, List.foldl_cons]
    exact congrArg _ (ih _ hlt)

/-- **Theorem 4 Exact Product-DP Characterization (`main.tex:501–524`)**:
Suppose `ts` is a list of singleton target vertices with strictly increasing Eve-attractors
(`∀ i < j, (G.attr {ts[i]}).card < (G.attr {ts[j]}).card`) and `u₀ ∈ G.attr {ts[i]}` for all `i`.
Then Eve wins the generalised reachability family `ns.toFinset ∪ {{t} | t ∈ ts}` from `u₀` if and
only if `(u₀, hitMask ns u₀) ∈ prodDP G ns ts`. -/
theorem evWinsGenReach_prodDP_iff (G : GenReachGame) (u₀ : Fin G.numVerts)
    (ns : List (Finset (Fin G.numVerts))) (ts : List (Fin G.numVerts))
    (hstrict : ∀ i j (hi : i < ts.length) (hj : j < ts.length), i < j →
      (G.attr {ts[i]'hi}).card < (G.attr {ts[j]'hj}).card)
    (hstart : ∀ i (hi : i < ts.length), u₀ ∈ G.attr {ts[i]'hi}) :
    G.EvWinsGenReachFamilyFrom u₀ (ns.toFinset ∪ ts.toFinset.image fun t => {t}) ↔
      prodVert G ns u₀ ⟨hitMask ns u₀, hitMask_lt ns u₀⟩ ∈ prodDP G ns ts := by
  let P := prodGame G ns
  let x₀ : Fin P.numVerts := prodVert G ns u₀ ⟨hitMask ns u₀, hitMask_lt ns u₀⟩
  have hnot_attr : ∀ i j (hi : i < ts.length) (hj : j < ts.length), i < j →
      ts[j]'hj ∉ G.attr {ts[i]'hi} := by
    intro i j hi hj hij hmem
    have hsub : G.attr {ts[j]'hj} ⊆ G.attr {ts[i]'hi} :=
      (G.mem_attr_singleton_iff_subset _ _).mp hmem
    have hle := Finset.card_le_card hsub
    have hlt := hstrict i j hi hj hij
    omega
  have hne_idx : ∀ i j (hi : i < ts.length) (hj : j < ts.length), i < j →
      ts[i]'hi ≠ ts[j]'hj := by
    intro i j hi hj hij hEq
    exact hnot_attr i j hi hj hij (hEq ▸ G.subset_attr _ (Finset.mem_singleton_self _))
  constructor
  · intro hwin
    by_contra hx0_not
    classical
    let minUnvisited (vis : Finset (Fin G.numVerts)) : ℕ :=
      ((List.range ts.length).find? fun j =>
        if hj : j < ts.length then decide (ts[j]'hj ∉ vis) else false).getD ts.length
    have hmin_le : ∀ vis, minUnvisited vis ≤ ts.length := by
      intro vis
      unfold minUnvisited
      cases h : (List.range ts.length).find? _ with
      | none => exact le_rfl
      | some j => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some h))
    have hmin_spec : ∀ vis,
        (∀ j (hj : j < ts.length), j < minUnvisited vis → ts[j]'hj ∈ vis) ∧
        (∀ hm : minUnvisited vis < ts.length, ts[minUnvisited vis]'hm ∉ vis) := by
      intro vis
      have hopt : ∀ opt, (List.range ts.length).find? (fun j =>
          if hj : j < ts.length then decide (ts[j]'hj ∉ vis) else false) = opt →
          (∀ j (hj : j < ts.length), j < opt.getD ts.length → ts[j]'hj ∈ vis) ∧
          (∀ hm : opt.getD ts.length < ts.length, ts[opt.getD ts.length]'hm ∉ vis) := by
        intro opt h
        cases opt with
        | none =>
          simp only [Option.getD_none, lt_irrefl, IsEmpty.forall_iff, and_true]
          intro j hj _
          have hf := List.find?_eq_none.mp h j (List.mem_range.mpr hj)
          simpa [hj] using hf
        | some m =>
          simp only [Option.getD_some]
          have hm_lt : m < ts.length := List.mem_range.mp (List.mem_of_find?_eq_some h)
          have hm_not : ts[m]'hm_lt ∉ vis := by simpa [hm_lt] using List.find?_some h
          refine ⟨fun j hj hjm => ?_, fun _ => hm_not⟩
          by_contra hnot
          obtain ⟨-, l₁, l₂, hl, hbefore⟩ := List.find?_eq_some_iff_append.mp h
          have hget : ∀ k (hk : k < ts.length), (l₁ ++ m :: l₂)[k]'(hl ▸ by simp [hk]) = k :=
            fun k hk => by simp [← hl]
          have hl1_len : l₁.length = m := by
            have := hget l₁.length (by
              have : l₁.length < (l₁ ++ m :: l₂).length := by simp
              rwa [← hl, List.length_range] at this)
            simpa using this.symm
          have hj1 : j < l₁.length := by omega
          have hgetj := hget j hj
          rw [List.getElem_append_left hj1] at hgetj
          have hjm_mem : j ∈ l₁ := hgetj ▸ List.getElem_mem _
          have hfalse := hbefore j hjm_mem
          simp [hj, hnot] at hfalse
      exact hopt _ rfl
    let τ : G.AdamStrategy :=
      { move := fun h u =>
          let vis := (h ++ [u]).toFinset
          let p := minUnvisited vis
          if hp1 : p < ts.length then
            if u ∉ G.attr {ts[p]'hp1} then
              (G.attrAdamSafetyStrategy {ts[p]'hp1}).move h u
            else
              let x : Fin P.numVerts := prodVert G ns u ⟨histMask ns (h ++ [u]), histMask_lt ns _⟩
              vertOf G ns ((P.attrAdamSafetyStrategy (prodDPTarget G ns (ts.drop p))).move [] x)
          else
            let x : Fin P.numVerts := prodVert G ns u ⟨histMask ns (h ++ [u]), histMask_lt ns _⟩
            vertOf G ns ((P.attrAdamSafetyStrategy (prodDPTarget G ns (ts.drop p))).move [] x)
        valid := fun h u ha => by
          dsimp only
          by_cases hp1 : minUnvisited (h ++ [u]).toFinset < ts.length
          · simp only [hp1, ↓reduceDIte]
            by_cases hp2 : u ∉ G.attr {ts[minUnvisited (h ++ [u]).toFinset]'hp1}
            · simp only [hp2]
              exact (G.attrAdamSafetyStrategy _).valid h u ha
            · simp only [hp2, ↓reduceIte]
              let x : Fin P.numVerts := prodVert G ns u ⟨histMask ns (h ++ [u]), histMask_lt ns _⟩
              have hax : P.isEve x = false := by
                rw [prodGame_isEve, vertOf_prodVert]; exact ha
              have hadj := (P.attrAdamSafetyStrategy (prodDPTarget G ns
                (ts.drop (minUnvisited (h ++ [u]).toFinset)))).valid [] x hax
              rw [prodGame_adj_iff, vertOf_prodVert] at hadj
              exact hadj.1
          · simp only [hp1, ↓reduceDIte]
            let x : Fin P.numVerts := prodVert G ns u ⟨histMask ns (h ++ [u]), histMask_lt ns _⟩
            have hax : P.isEve x = false := by
              rw [prodGame_isEve, vertOf_prodVert]; exact ha
            have hadj := (P.attrAdamSafetyStrategy (prodDPTarget G ns
              (ts.drop (minUnvisited (h ++ [u]).toFinset)))).valid [] x hax
            rw [prodGame_adj_iff, vertOf_prodVert] at hadj
            exact hadj.1 }
    obtain ⟨σ, hσ⟩ := hwin
    let vis (k : ℕ) : Finset (Fin G.numVerts) :=
      ((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k]).toFinset
    let ph (k : ℕ) : ℕ := minUnvisited (vis k)
    let mk (k : ℕ) : Fin (2 ^ ns.length) :=
      ⟨histMask ns ((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k]), histMask_lt ns _⟩
    let px (k : ℕ) : Fin P.numVerts := prodVert G ns (G.play σ τ u₀ k) (mk k)
    have hph_bdd : ∀ k, ph k ≤ ts.length := fun k => hmin_le (vis k)
    have hph_spec : ∀ k,
        (∀ j (hj : j < ts.length), j < ph k → ts[j]'hj ∈ vis k) ∧
        (∀ hm : ph k < ts.length, ts[ph k]'hm ∉ vis k) := fun k => hmin_spec (vis k)
    have hvis_mem : ∀ k v, v ∈ vis k ↔ ∃ j ≤ k, G.play σ τ u₀ j = v := by
      intro k v
      simp only [vis, List.mem_toFinset, List.mem_append, List.mem_singleton,
        G.mem_playPrefix_fst_iff]
      constructor
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, by omega, rfl⟩
        · exact ⟨k, le_rfl, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨j, hlt, rfl⟩
    have hvis_succ : ∀ k, vis (k + 1) = insert (G.play σ τ u₀ (k + 1)) (vis k) := by
      intro k
      ext v
      simp only [hvis_mem, Finset.mem_insert]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨j, by omega, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨k + 1, le_rfl, rfl⟩
        · exact ⟨j, by omega, rfl⟩
    have hmk_succ : ∀ k, (mk (k + 1)).val = (mk k).val ||| hitMask ns (G.play σ τ u₀ (k + 1)) :=
      fun k => by
        change histMask ns (((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k]) ++
          [G.play σ τ u₀ (k + 1)]) = _
        rw [histMask_append_singleton]
    have hpx_adj : ∀ k, P.adj (px k) (px (k + 1)) = true := fun k => by
      rw [prodGame_adj_iff]
      simp only [px, vertOf_prodVert, maskOf_prodVert]
      exact ⟨G.play_adj σ τ u₀ k, hmk_succ k⟩
    let Inv (k : ℕ) : Prop :=
      (∃ hlt : ph k < ts.length, G.play σ τ u₀ k ∉ G.attr {ts[ph k]'hlt}) ∨
      (px k ∉ prodDP G ns (ts.drop (ph k)) ∧
        ∀ j (hj : j < ts.length), ph k < j → ts[j]'hj ∉ vis k)
    have hInv : ∀ k, Inv k := by
      intro k
      induction k with
      | zero =>
        right
        have hv0 : vis 0 = {u₀} := by ext v; simp [hvis_mem, play, playPrefix, eq_comm]
        have hpx0 : px 0 = x₀ := by
          ext
          simp only [px, x₀, mk, prodVert, play, playPrefix, List.nil_append, histMask,
            List.foldl_cons, List.foldl_nil, Nat.zero_or]
        have hph0_le1 : ph 0 ≤ 1 := by
          by_contra hgt
          have h0lt : 0 < ts.length := by have := hph_bdd 0; omega
          have h1lt : 1 < ts.length := by have := hph_bdd 0; omega
          have h0m : ts[0]'h0lt ∈ vis 0 := (hph_spec 0).1 0 h0lt (by omega)
          have h1m : ts[1]'h1lt ∈ vis 0 := (hph_spec 0).1 1 h1lt (by omega)
          rw [hv0, Finset.mem_singleton] at h0m h1m
          exact hne_idx 0 1 h0lt h1lt Nat.zero_lt_one (h0m.trans h1m.symm)
        have hno_gt : ∀ j (hj : j < ts.length), ph 0 < j → ts[j]'hj ∉ vis 0 := by
          intro j hj hgt hmem
          rw [hv0, Finset.mem_singleton] at hmem
          have hplt : ph 0 < ts.length := by omega
          exact hnot_attr (ph 0) j hplt hj hgt (hmem.symm ▸ hstart (ph 0) hplt)
        refine ⟨?_, hno_gt⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hph0_le1 with h0 | h1
        · rw [h0, List.drop_zero, hpx0]; exact hx0_not
        · have h0lt : 0 < ts.length := by have := hph_bdd 0; omega
          have h0m : ts[0]'h0lt ∈ vis 0 := (hph_spec 0).1 0 h0lt (by omega)
          rw [hv0, Finset.mem_singleton] at h0m
          cases hts : ts with
          | nil => simp [hts] at h0lt
          | cons t₀ rest =>
            have ht0_eq : t₀ = u₀ := by simpa [hts] using h0m
            rw [h1, List.drop_succ_cons, List.drop_zero, hpx0]
            intro hx_in
            apply hx0_not
            rw [hts, prodDP]
            apply P.subset_attr
            simp only [Finset.mem_filter, vertOf_prodVert]
            exact ⟨hx_in, ht0_eq.symm⟩
      | succ k ih =>
        set u := G.play σ τ u₀ k
        set v := G.play σ τ u₀ (k + 1)
        have hphk_le := hph_bdd k
        have hphk1_le := hph_bdd (k + 1)
        have hph_mono : ph k ≤ ph (k + 1) := by
          by_contra hlt
          have h1 : ph (k + 1) < ph k := by omega
          have h2 : ts[ph (k + 1)]'(by omega) ∈ vis k :=
            (hph_spec k).1 (ph (k + 1)) (by omega) h1
          have h3 : ts[ph (k + 1)]'(by omega) ∈ vis (k + 1) := by
            rw [hvis_succ]; exact Finset.mem_insert_of_mem h2
          exact (hph_spec (k + 1)).2 (by omega) h3
        have hcaseA_of_v : ∀ (hplt : ph k < ts.length), v ∉ G.attr {ts[ph k]'hplt} →
            Inv (k + 1) := by
          intro hplt hvnot
          left
          have hv_ne : v ≠ ts[ph k]'hplt := fun hEq =>
            hvnot (hEq ▸ G.subset_attr _ (Finset.mem_singleton_self _))
          have hph_eq : ph (k + 1) = ph k := by
            by_contra hne
            have hlt : ph k < ph (k + 1) := by omega
            have hmem : ts[ph k]'hplt ∈ vis (k + 1) := (hph_spec (k + 1)).1 (ph k) hplt hlt
            rw [hvis_succ, Finset.mem_insert] at hmem
            rcases hmem with hEq | hmemk
            · exact hv_ne hEq.symm
            · exact (hph_spec k).2 hplt hmemk
          refine ⟨hph_eq.symm ▸ hplt, ?_⟩
          have hts_eq : ts[ph (k + 1)]'(hph_eq.symm ▸ hplt) = ts[ph k]'hplt := by
            congr 1
          rwa [hts_eq]
        have hstep_A : ∀ (hplt : ph k < ts.length), u ∉ G.attr {ts[ph k]'hplt} →
            v ∉ G.attr {ts[ph k]'hplt} := by
          intro hplt hunot
          have hstep : v = if G.isEve u then σ.move (G.playPrefix σ τ u₀ k).1 u
              else τ.move (G.playPrefix σ τ u₀ k).1 u := G.play_succ σ τ u₀ k
          rw [hstep]
          cases he : G.isEve u
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have htau : τ.move (G.playPrefix σ τ u₀ k).1 u =
                (G.attrAdamSafetyStrategy {ts[ph k]'hplt}).move (G.playPrefix σ τ u₀ k).1 u := by
              change (if hp1 : ph k < ts.length then
                if u ∉ G.attr {ts[ph k]'hp1} then
                  (G.attrAdamSafetyStrategy {ts[ph k]'hp1}).move (G.playPrefix σ τ u₀ k).1 u
                else _ else _) = _
              simp only [hplt, ↓reduceDIte, hunot, not_false_eq_true, ↓reduceIte]
            rw [htau]
            exact G.attrAdamSafetyStrategy_notMem_attr hunot he
          · simp only [↓reduceIte]
            exact G.notMem_attr_of_isEve_edge hunot he (σ.valid _ _ he)
        rcases ih with ⟨hplt, hunot⟩ | ⟨hpx_not, hno_gt⟩
        · exact hcaseA_of_v hplt (hstep_A hplt hunot)
        · by_cases hA : ∃ hplt : ph k < ts.length, u ∉ G.attr {ts[ph k]'hplt}
          · exact hcaseA_of_v hA.1 (hstep_A hA.1 hA.2)
          · have hpx1_not : px (k + 1) ∉ prodDP G ns (ts.drop (ph k)) := by
              rw [prodDP_eq_attr_target] at hpx_not ⊢
              cases he : G.isEve u
              · have heP : P.isEve (px k) = false := by
                  rw [prodGame_isEve, vertOf_prodVert]; exact he
                have hmv_not := P.attrAdamSafetyStrategy_notMem_attr hpx_not heP (h := [])
                have hv_eq : v = vertOf G ns
                    ((P.attrAdamSafetyStrategy (prodDPTarget G ns (ts.drop (ph k)))).move []
                      (px k)) := by
                  have hstep := G.play_succ σ τ u₀ k
                  rw [he] at hstep
                  simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                  change G.play σ τ u₀ (k + 1) = _
                  rw [hstep]
                  change (if hp1 : ph k < ts.length then
                    if u ∉ G.attr {ts[ph k]'hp1} then _
                    else vertOf G ns ((P.attrAdamSafetyStrategy
                      (prodDPTarget G ns (ts.drop (ph k)))).move [] (px k))
                    else vertOf G ns ((P.attrAdamSafetyStrategy
                      (prodDPTarget G ns (ts.drop (ph k)))).move [] (px k))) = _
                  by_cases hplt : ph k < ts.length
                  · have hu_in : u ∈ G.attr {ts[ph k]'hplt} := by
                      by_contra hnot; exact hA ⟨hplt, hnot⟩
                    simp only [hplt, ↓reduceDIte, hu_in, not_true_eq_false, ↓reduceIte]
                  · simp only [hplt, ↓reduceDIte]
                have hmv_adj := (P.attrAdamSafetyStrategy
                  (prodDPTarget G ns (ts.drop (ph k)))).valid [] (px k) heP
                rw [prodGame_adj_iff] at hmv_adj
                simp only [px, vertOf_prodVert, maskOf_prodVert] at hmv_adj
                have hpx1_eq : px (k + 1) =
                    (P.attrAdamSafetyStrategy (prodDPTarget G ns (ts.drop (ph k)))).move []
                      (px k) := by
                  rw [← prodVert_vertOf_maskOf G ns
                    ((P.attrAdamSafetyStrategy _).move [] (px k))]
                  exact congrArg₂ (prodVert G ns) hv_eq
                    (Fin.ext (by rw [hmk_succ k, hmv_adj.2, ← hv_eq]))
                rwa [hpx1_eq]
              · have heP : P.isEve (px k) = true := by
                  rw [prodGame_isEve, vertOf_prodVert]; exact he
                exact P.notMem_attr_of_isEve_edge hpx_not heP (hpx_adj k)
            by_cases hhit_gt : ∃ j : ℕ, ∃ hj : j < ts.length, ph k < j ∧ v = ts[j]'hj
            · obtain ⟨j, hj, hgt, hEq⟩ := hhit_gt
              have hplt : ph k < ts.length := by omega
              exact hcaseA_of_v hplt (hEq ▸ hnot_attr (ph k) j hplt hj hgt)
            · push Not at hhit_gt
              have hno_gt1_k : ∀ j (hj : j < ts.length), ph k < j → ts[j]'hj ∉ vis (k + 1) := by
                intro j hj hgt hmem
                rw [hvis_succ, Finset.mem_insert] at hmem
                rcases hmem with hEq | hmemk
                · exact hhit_gt j hj hgt hEq.symm
                · exact hno_gt j hj hgt hmemk
              right
              refine ⟨?_, fun j hj hgt => hno_gt1_k j hj (by omega)⟩
              by_cases hph_eq : ph (k + 1) = ph k
              · rwa [hph_eq]
              · have hplt : ph k < ts.length := by omega
                have hph_eq1 : ph (k + 1) = ph k + 1 := by
                  by_contra hne
                  have hgt : ph k + 1 < ph (k + 1) := by omega
                  have h1lt : ph k + 1 < ts.length := by omega
                  have hmem := (hph_spec (k + 1)).1 (ph k + 1) h1lt hgt
                  exact hno_gt1_k (ph k + 1) h1lt (Nat.lt_succ_self _) hmem
                have hpk_mem : ts[ph k]'hplt ∈ vis (k + 1) :=
                  (hph_spec (k + 1)).1 (ph k) hplt (by omega)
                rw [hvis_succ, Finset.mem_insert] at hpk_mem
                have hv_eq_t : v = ts[ph k]'hplt := by
                  rcases hpk_mem with hEq | hmemk
                  · exact hEq.symm
                  · exact absurd hmemk ((hph_spec k).2 hplt)
                have hdrop : ts.drop (ph k) = ts[ph k]'hplt :: ts.drop (ph k + 1) :=
                  List.drop_eq_getElem_cons hplt
                rw [hph_eq1]
                intro hx_in
                apply hpx1_not
                rw [hdrop, prodDP]
                apply P.subset_attr
                simp only [Finset.mem_filter, px, vertOf_prodVert]
                exact ⟨hx_in, hv_eq_t⟩
    have hallT : ∀ i (hi : i < ts.length), ∃ j, G.play σ τ u₀ j = ts[i]'hi := by
      intro i hi
      have hmem : ({ts[i]'hi} : Finset (Fin G.numVerts)) ∈
          ns.toFinset ∪ ts.toFinset.image fun t => {t} :=
        Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨ts[i]'hi, List.mem_toFinset.mpr (List.getElem_mem _), rfl⟩)
      obtain ⟨j, hj⟩ := hσ τ _ hmem
      exact ⟨j, Finset.mem_singleton.mp hj⟩
    have hallN : ∀ i (hi : i < ns.length), ∃ j, G.play σ τ u₀ j ∈ ns[i]'hi := by
      intro i hi
      have hmem : ns[i]'hi ∈ ns.toFinset ∪ ts.toFinset.image fun t => {t} :=
        Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _))
      exact hσ τ _ hmem
    let K := max
      ((Finset.univ : Finset (Fin ts.length)).sup fun i => (hallT i.val i.isLt).choose)
      ((Finset.univ : Finset (Fin ns.length)).sup fun i => (hallN i.val i.isLt).choose)
    have hphK : ph K = ts.length := by
      by_contra hne
      have hlt : ph K < ts.length := lt_of_le_of_ne (hph_bdd K) hne
      let i : Fin ts.length := ⟨ph K, hlt⟩
      have hj_le : (hallT i.val i.isLt).choose ≤ K :=
        le_trans (Finset.le_sup (f := fun x : Fin ts.length => (hallT x.val x.isLt).choose)
          (Finset.mem_univ i)) (le_max_left _ _)
      have ht_vis : ts[ph K]'hlt ∈ vis K :=
        (hvis_mem K _).mpr ⟨(hallT i.val i.isLt).choose, hj_le, (hallT i.val i.isLt).choose_spec⟩
      exact (hph_spec K).2 hlt ht_vis
    have hmkK : mk K = fullMask ns.length := by
      ext
      refine eq_fullMask_of_forall_testBit (mk K).isLt fun j hj => ?_
      rw [testBit_histMask_iff ns _ hj]
      let i : Fin ns.length := ⟨j, hj⟩
      have hj_le : (hallN i.val i.isLt).choose ≤ K :=
        le_trans (Finset.le_sup (f := fun x : Fin ns.length => (hallN x.val x.isLt).choose)
          (Finset.mem_univ i)) (le_max_right _ _)
      refine ⟨G.play σ τ u₀ (hallN i.val i.isLt).choose, ?_, (hallN i.val i.isLt).choose_spec⟩
      have hmem_vis : G.play σ τ u₀ (hallN i.val i.isLt).choose ∈ vis K :=
        (hvis_mem K _).mpr ⟨_, hj_le, rfl⟩
      exact List.mem_toFinset.mp hmem_vis
    rcases hInv K with ⟨hlt, _⟩ | ⟨hpx_not, _⟩
    · omega
    · rw [hphK, List.drop_length, prodDP] at hpx_not
      apply hpx_not
      apply P.subset_attr
      refine Finset.mem_image.mpr ⟨G.play σ τ u₀ K, Finset.mem_univ _, ?_⟩
      simp [px, hmkK]
  · intro hx0
    let S : List (Finset (Fin P.numVerts)) :=
      (List.range (ts.length + 1)).map fun i => prodDPTarget G ns (ts.drop i)
    have hS_len : S.length = ts.length + 1 := by simp [S]
    have hS_get : ∀ i (hi : i < S.length), S[i]'hi = prodDPTarget G ns (ts.drop i) := fun i hi => by
      simp [S]
    obtain ⟨σP, hσP⟩ := P.evWinsGenReach_chain (u₀ := x₀) S
      (fun h0 => by
        rw [hS_get 0 h0, List.drop_zero, ← prodDP_eq_attr_target]
        exact hx0)
      (fun i hi => by
        have hi' : i + 1 < ts.length + 1 := hS_len ▸ hi
        rw [hS_get i (by omega), hS_get (i + 1) hi, ← prodDP_eq_attr_target]
        have hilt : i < ts.length := by omega
        rw [List.drop_eq_getElem_cons hilt, prodDPTarget]
        exact Finset.filter_subset _ _)
    let σ : G.EveStrategy :=
      { move := fun h u =>
          let x := prodVert G ns u ⟨histMask ns (h ++ [u]), histMask_lt ns _⟩
          vertOf G ns (σP.move (liftHist G ns h 0) x)
        valid := fun h u he => by
          let x : Fin P.numVerts := prodVert G ns u ⟨histMask ns (h ++ [u]), histMask_lt ns _⟩
          have heP : P.isEve x = true := by rw [prodGame_isEve, vertOf_prodVert]; exact he
          have hadj := σP.valid (liftHist G ns h 0) x heP
          rw [prodGame_adj_iff, vertOf_prodVert] at hadj
          exact hadj.1 }
    refine ⟨σ, fun τ => ?_⟩
    let τP : P.AdamStrategy :=
      { move := fun hP x =>
          let v := τ.move (hP.map (vertOf G ns)) (vertOf G ns x)
          prodVert G ns v ⟨(maskOf G ns x).val ||| hitMask ns v,
            or_lt_two_pow (maskOf G ns x).isLt (hitMask_lt ns v)⟩
        valid := fun hP x ha => by
          have haG : G.isEve (vertOf G ns x) = false := ha
          have hadj := τ.valid (hP.map (vertOf G ns)) (vertOf G ns x) haG
          rw [prodGame_adj_iff]
          simp [hadj] }
    have hsim : ∀ k,
        (P.playPrefix σP τP x₀ k).1 = liftHist G ns (G.playPrefix σ τ u₀ k).1 0 ∧
        P.play σP τP x₀ k =
          prodVert G ns (G.play σ τ u₀ k)
            ⟨histMask ns ((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k]), histMask_lt ns _⟩ := by
      intro k
      induction k with
      | zero =>
        refine ⟨rfl, ?_⟩
        ext
        simp only [P, x₀, play, playPrefix, prodVert, List.nil_append, histMask,
          List.foldl_cons, List.foldl_nil, Nat.zero_or]
      | succ k ih =>
        obtain ⟨hh, hv⟩ := ih
        have hh_map : (P.playPrefix σP τP x₀ k).1.map (vertOf G ns) =
            (G.playPrefix σ τ u₀ k).1 := by
          rw [hh]
          have hmv : ∀ (l : List (Fin G.numVerts)) (acc : ℕ), acc < 2 ^ ns.length →
              (liftHist G ns l acc).map (vertOf G ns) = l := by
            intro l
            induction l with
            | nil => intro _ _; rfl
            | cons w l ih' =>
              intro acc hacc
              have hlt := or_lt_two_pow hacc (hitMask_lt ns w)
              simp only [liftHist, hlt, ↓reduceDIte, List.map_cons, vertOf_prodVert]
              exact congrArg _ (ih' _ hlt)
          exact hmv _ 0 (Nat.two_pow_pos _)
        have hh1 : (P.playPrefix σP τP x₀ (k + 1)).1 =
            liftHist G ns (G.playPrefix σ τ u₀ (k + 1)).1 0 := by
          change (P.playPrefix σP τP x₀ k).1 ++ [P.play σP τP x₀ k] =
            liftHist G ns ((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k]) 0
          rw [hh, hv, liftHist_append G ns _ _ 0 (Nat.two_pow_pos _)]
          congr 2; ext
          simp [prodVert, histMask]
        refine ⟨hh1, ?_⟩
        rw [P.play_succ, G.play_succ, hv]
        cases he : G.isEve (G.play σ τ u₀ k)
        · have heP : P.isEve (prodVert G ns (G.play σ τ u₀ k)
              ⟨histMask ns ((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k]),
                histMask_lt ns _⟩) = false := by
            rw [prodGame_isEve, vertOf_prodVert]; exact he
          simp only [heP, Bool.false_eq_true, ↓reduceIte, τP, hh_map, vertOf_prodVert,
            maskOf_prodVert]
          congr 1
          ext
          dsimp only
          rw [show (G.playPrefix σ τ u₀ (k + 1)).1 =
              (G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k] from rfl,
            histMask_append_singleton ns ((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k])]
        · have heP : P.isEve (prodVert G ns (G.play σ τ u₀ k)
              ⟨histMask ns ((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k]),
                histMask_lt ns _⟩) = true := by
            rw [prodGame_isEve, vertOf_prodVert]; exact he
          simp only [heP, ↓reduceIte, hh]
          let x := prodVert G ns (G.play σ τ u₀ k)
            ⟨histMask ns ((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k]), histMask_lt ns _⟩
          have hadj := σP.valid (liftHist G ns (G.playPrefix σ τ u₀ k).1 0) x heP
          rw [prodGame_adj_iff] at hadj
          simp only [x, vertOf_prodVert, maskOf_prodVert] at hadj
          rw [← prodVert_vertOf_maskOf G ns (σP.move (liftHist G ns (G.playPrefix σ τ u₀ k).1 0) x)]
          congr 1
          ext
          dsimp only
          rw [hadj.2, show (G.playPrefix σ τ u₀ (k + 1)).1 =
              (G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k] from rfl,
            histMask_append_singleton ns ((G.playPrefix σ τ u₀ k).1 ++ [G.play σ τ u₀ k])]
    intro F hF
    rcases Finset.mem_union.mp hF with hN | hT
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hN)
      obtain ⟨K, hK⟩ := hσP τP ts.length (by rw [hS_len]; omega)
      rw [hS_get ts.length (by rw [hS_len]; omega), List.drop_length, prodDPTarget,
        Finset.mem_image] at hK
      obtain ⟨u, -, hu⟩ := hK
      have hsimK := (hsim K).2
      rw [← hu] at hsimK
      have hmask_eq : histMask ns ((G.playPrefix σ τ u₀ K).1 ++ [G.play σ τ u₀ K]) =
          2 ^ ns.length - 1 := by
        have := congrArg (fun x => (maskOf G ns x).val) hsimK
        simpa [fullMask] using this.symm
      have hbit : (histMask ns ((G.playPrefix σ τ u₀ K).1 ++ [G.play σ τ u₀ K])).testBit j = true :=
        by rw [hmask_eq]; exact testBit_fullMask hj
      obtain ⟨v, hv_mem, hv_in⟩ := (testBit_histMask_iff ns _ hj).mp hbit
      simp only [List.mem_append, List.mem_singleton, G.mem_playPrefix_fst_iff] at hv_mem
      rcases hv_mem with ⟨t, -, rfl⟩ | rfl
      · exact ⟨t, hv_in⟩
      · exact ⟨K, hv_in⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ht)
      obtain ⟨K, hK⟩ := hσP τP i (by rw [hS_len]; omega)
      rw [hS_get i (by rw [hS_len]; omega), List.drop_eq_getElem_cons hi, prodDPTarget,
        Finset.mem_filter, (hsim K).2, vertOf_prodVert] at hK
      exact ⟨K, Finset.mem_singleton.mpr hK.2⟩

end Papers.arxiv_2509_14091
