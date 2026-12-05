module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20107.LCA
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Interval-Biased Search Trees (IBST) and Hint-Accelerated Interval Search

This module formalizes Section 5.1.1 and Appendix B (`lem:IBST_intervalsearch`,
`main.tex:471-501, 901-924`) of the paper, following Bille et al. (2015):
- `IsIBST`: recursive midpoint definition of an interval-biased search tree over consecutive
  disjoint intervals `[a 0, a 1), ..., [a (m - 1), a m)` with strictly increasing boundaries.
- `buildIBST`: linear-time `O(m)` construction via two-sided exponential (galloping) search
  and binary search (`buildIBST_ops_le : ops ≤ 10 * m`).
- `ibstSearch`: top-down search locating `x` with `a x ≤ q < a (x + 1)` in
  `≤ 1 + Nat.log 2 ((a hi - a lo) / (a (x + 1) - a x))` steps.
- `IBSTIndex` & `IBSTIndex.searchWithHint` (`lem:IBST_intervalsearch`): `O(m + h)`-time
  preprocessing of `3`-node LCA hints via `SVLCA` supporting queries `q ∈ [a i, a j)` in
  `≤ 4 + Nat.log 2 ((a j - a i) / (a (x + 1) - a x))` steps.
-/

namespace Papers.arxiv_2506_20107

public section

/-! ### Monotonicity helpers for strictly increasing boundary sequences -/

theorem strictMono_of_step {a : ℕ → ℕ} {m : ℕ} (hmono : ∀ i < m, a i < a (i + 1)) :
    ∀ {i j : ℕ}, i < j → j ≤ m → a i < a j := by
  intro i j hij hjm
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst h; exact hmono i (by omega)
    · exact lt_trans (ih (by omega) (by omega)) (hmono j (by omega))

theorem mono_of_step {a : ℕ → ℕ} {m : ℕ} (hmono : ∀ i < m, a i < a (i + 1)) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ m → a i ≤ a j := by
  intro i j hij hjm
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (strictMono_of_step hmono hlt hjm)

theorem interval_unique_of_step {a : ℕ → ℕ} {m : ℕ} (hmono : ∀ i < m, a i < a (i + 1))
    {i j q : ℕ} (hi : i < m) (hj : j < m)
    (hqi : a i ≤ q ∧ q < a (i + 1)) (hqj : a j ≤ q ∧ q < a (j + 1)) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := mono_of_step hmono (show i + 1 ≤ j by omega) (le_of_lt hj)
    omega
  · have h1 := mono_of_step hmono (show j + 1 ≤ i by omega) (le_of_lt hi)
    omega

/-! ### Recursive IBST specification (`main.tex:471-483`) -/

/-- `IsIBST a lo hi t` states that `t : IdxBinTree m` is an interval-biased search tree over the
intervals `[a lo, a (lo + 1)), ..., [a (hi - 1), a hi)`. Note that the midpoint of `[a lo, a hi)`
is `(a lo + a hi) / 2` (correcting the typographical `(a_m - a_0)/2` in `main.tex:480, 915`;
compare `main.tex:916`). -/
inductive IsIBST {m : ℕ} (a : ℕ → ℕ) : ℕ → ℕ → IdxBinTree m → Prop
  | leaf (lo : ℕ) : IsIBST a lo lo .leaf
  | node {lo hi : ℕ} {r : Fin m} {l rt : IdxBinTree m}
      (hlo : lo ≤ r.1) (hhi : r.1 < hi)
      (hmidL : a r.1 ≤ (a lo + a hi) / 2)
      (hmidR : (a lo + a hi) / 2 < a (r.1 + 1))
      (hl : IsIBST a lo r.1 l)
      (hr : IsIBST a (r.1 + 1) hi rt) :
      IsIBST a lo hi (.node r l rt)

namespace IsIBST

theorem le {m : ℕ} {a : ℕ → ℕ} {lo hi : ℕ} {t : IdxBinTree m} (h : IsIBST a lo hi t) :
    lo ≤ hi := by
  induction h with
  | leaf => exact le_rfl
  | node hlo hhi _ _ _ _ _ _ => omega

theorem mem_iff {m : ℕ} {a : ℕ → ℕ} {lo hi : ℕ} {t : IdxBinTree m} (h : IsIBST a lo hi t)
    (x : Fin m) : t.Mem x ↔ lo ≤ x.1 ∧ x.1 < hi := by
  induction h with
  | leaf => simp [IdxBinTree.mem_leaf]
  | @node lo hi r l rt hlo hhi _ _ _ _ ihl ihr =>
    simp only [IdxBinTree.mem_node, ihl, ihr]
    constructor
    · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    · rintro ⟨h1, h2⟩
      by_cases hx : x.1 = r.1
      · exact Or.inl (Fin.ext hx)
      · rcases lt_or_gt_of_ne hx with hlt | hgt
        · exact Or.inr (Or.inl ⟨h1, hlt⟩)
        · exact Or.inr (Or.inr ⟨by omega, h2⟩)

theorem size_eq {m : ℕ} {a : ℕ → ℕ} {lo hi : ℕ} {t : IdxBinTree m} (h : IsIBST a lo hi t) :
    t.size = hi - lo := by
  induction h with
  | leaf => simp [IdxBinTree.size_leaf]
  | node hlo hhi _ _ _ _ ihl ihr =>
    simp only [IdxBinTree.size_node, ihl, ihr]; omega

theorem preorder_nodup {m : ℕ} {a : ℕ → ℕ} {lo hi : ℕ} {t : IdxBinTree m} (h : IsIBST a lo hi t) :
    t.preorder.Nodup := by
  induction h with
  | leaf => simp [IdxBinTree.preorder_leaf]
  | node hlo hhi _ _ hl hr ihl ihr =>
    simp only [IdxBinTree.preorder_node, List.nodup_cons, List.mem_append, not_or,
      List.nodup_append]
    refine ⟨⟨fun hm ↦ ?_, fun hm ↦ ?_⟩, ihl, ihr, fun x hx y hy hxy ↦ ?_⟩
    · have := (hl.mem_iff _).mp (IdxBinTree.mem_iff_mem_preorder.mpr hm); omega
    · have := (hr.mem_iff _).mp (IdxBinTree.mem_iff_mem_preorder.mpr hm); omega
    · subst hxy
      have h1 := (hl.mem_iff x).mp (IdxBinTree.mem_iff_mem_preorder.mpr hx)
      have h2 := (hr.mem_iff x).mp (IdxBinTree.mem_iff_mem_preorder.mpr hy)
      omega

theorem wellLabelled {m : ℕ} {a : ℕ → ℕ} {t : IdxBinTree m} (h : IsIBST a 0 m t) :
    t.WellLabelled :=
  ⟨h.preorder_nodup, fun x ↦ (h.mem_iff x).mpr ⟨Nat.zero_le _, x.2⟩⟩

end IsIBST

/-! ### Top-down IBST search and logarithmic step bound (`main.tex:486-488`) -/

/-- Top-down IBST search returning `(result, steps)` where `steps` counts visited nodes. -/
def ibstSearchAux {m : ℕ} (a : ℕ → ℕ) (q : ℕ) : IdxBinTree m → Option (Fin m) × ℕ
  | .leaf => (none, 0)
  | .node r l rt =>
    if q < a r.1 then
      let res := ibstSearchAux a q l
      (res.1, res.2 + 1)
    else if a (r.1 + 1) ≤ q then
      let res := ibstSearchAux a q rt
      (res.1, res.2 + 1)
    else
      (some r, 1)

private theorem nat_log2_halving_step {A B w : ℕ} (hw : 0 < w) (hwA : w ≤ A) (h2 : 2 * A ≤ B) :
    Nat.log 2 (A / w) + 1 ≤ Nat.log 2 (B / w) := by
  have hq : 1 ≤ A / w := (Nat.le_div_iff_mul_le hw).mpr (by simpa using hwA)
  have h2q : (A / w) * 2 ≤ B / w := by
    rw [Nat.le_div_iff_mul_le hw]
    have hdm := Nat.div_mul_le_self A w
    calc (A / w) * 2 * w = 2 * ((A / w) * w) := by rw [mul_right_comm, mul_comm]
      _ ≤ 2 * A := Nat.mul_le_mul_left 2 hdm
      _ ≤ B := h2
  calc Nat.log 2 (A / w) + 1 = Nat.log 2 ((A / w) * 2) :=
        (Nat.log_mul_base (by omega) (by omega)).symm
    _ ≤ Nat.log 2 (B / w) := Nat.log_mono_right h2q

theorem ibstSearchAux_spec {m : ℕ} {a : ℕ → ℕ} (hmono : ∀ i < m, a i < a (i + 1))
    {lo hi : ℕ} (hhi : hi ≤ m) {t : IdxBinTree m} (ht : IsIBST a lo hi t)
    {q : ℕ} (hql : a lo ≤ q) (hqr : q < a hi) :
    ∃ x : Fin m, (ibstSearchAux a q t).1 = some x ∧
      lo ≤ x.1 ∧ x.1 < hi ∧ a x.1 ≤ q ∧ q < a (x.1 + 1) ∧
      (ibstSearchAux a q t).2 ≤ 1 + Nat.log 2 ((a hi - a lo) / (a (x.1 + 1) - a x.1)) := by
  induction ht with
  | leaf lo => omega
  | @node lo hi r l rt hlo hrh hmidL hmidR hl hr ihl ihr =>
    simp only [ibstSearchAux]
    split_ifs with hlt hge
    · rcases ihl (by omega) hql hlt with ⟨x, hres, hxlo, hxhi, haxl, haxr, hsteps⟩
      refine ⟨x, hres, hxlo, by omega, haxl, haxr, ?_⟩
      have hwpos : 0 < a (x.1 + 1) - a x.1 := by
        have := hmono x.1 (by omega); omega
      have hwA : a (x.1 + 1) - a x.1 ≤ a r.1 - a lo := by
        have h1 := mono_of_step hmono hxlo (by omega)
        have h2 := mono_of_step hmono (show x.1 + 1 ≤ r.1 by omega) (by omega)
        omega
      have h2 : 2 * (a r.1 - a lo) ≤ a hi - a lo := by
        have h1 := mono_of_step hmono hlo (by omega)
        omega
      have hlog := nat_log2_halving_step hwpos hwA h2
      omega
    · rcases ihr hhi hge hqr with ⟨x, hres, hxlo, hxhi, haxl, haxr, hsteps⟩
      refine ⟨x, hres, by omega, hxhi, haxl, haxr, ?_⟩
      have hwpos : 0 < a (x.1 + 1) - a x.1 := by
        have := hmono x.1 (by omega); omega
      have hwA : a (x.1 + 1) - a x.1 ≤ a hi - a (r.1 + 1) := by
        have h1 := mono_of_step hmono hxlo (by omega)
        have h2 := mono_of_step hmono (show x.1 + 1 ≤ hi by omega) hhi
        omega
      have h2 : 2 * (a hi - a (r.1 + 1)) ≤ a hi - a lo := by
        have h1 := mono_of_step hmono (show r.1 + 1 ≤ hi by omega) hhi
        omega
      have hlog := nat_log2_halving_step hwpos hwA h2
      omega
    · refine ⟨r, rfl, hlo, hrh, by omega, by omega, by omega⟩

/-! ### Linear-time `O(m)` IBST construction (`main.tex:501`) -/

/-- Binary search on `[bl, br]` for the unique `r` with `a r ≤ mid < a (r + 1)`.
Returns `(r, ops)`. -/
private def bsearchMid (a : ℕ → ℕ) (mid : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | bl, _, 0 => (bl, 1)
  | bl, br, fuel + 1 =>
    if bl < br then
      let m := (bl + br) / 2
      if a (m + 1) ≤ mid then
        let res := bsearchMid a mid (m + 1) br fuel
        (res.1, res.2 + 1)
      else
        let res := bsearchMid a mid bl m fuel
        (res.1, res.2 + 1)
    else (bl, 1)

private theorem bsearchMid_spec {a : ℕ → ℕ} {m : ℕ} {mid : ℕ} :
    ∀ (d fuel bl br : ℕ), br < m → bl ≤ br → br - bl + 1 ≤ 2 ^ d → d ≤ fuel →
      a bl ≤ mid → mid < a (br + 1) →
      let res := bsearchMid a mid bl br fuel
      bl ≤ res.1 ∧ res.1 ≤ br ∧ a res.1 ≤ mid ∧ mid < a (res.1 + 1) ∧ res.2 ≤ d + 1 := by
  intro d
  induction d with
  | zero =>
    intro fuel bl br _ hle hwid _ hbl hbr
    have heq : bl = br := by simp at hwid; omega
    subst heq
    cases fuel with
    | zero => exact ⟨le_rfl, le_rfl, hbl, hbr, le_rfl⟩
    | succ f =>
      simp only [bsearchMid, lt_irrefl, ↓reduceIte]
      exact ⟨le_rfl, le_rfl, hbl, hbr, le_rfl⟩
  | succ d ih =>
    intro fuel bl br hbm hle hwid hfuel hbl hbr
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [bsearchMid]
      split_ifs with hlt hmid
      · set md := (bl + br) / 2
        have hwid' : br - (md + 1) + 1 ≤ 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
          omega
        have hrec := ih fuel (md + 1) br hbm (by omega) hwid' (by omega) hmid hbr
        refine ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by omega⟩
      · set md := (bl + br) / 2
        have hwid' : md - bl + 1 ≤ 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
          omega
        have hrec := ih fuel bl md (by omega) (by omega) hwid' (by omega) hbl (by omega)
        refine ⟨hrec.1, by omega, hrec.2.2.1, hrec.2.2.2.1, by omega⟩
      · have heq : bl = br := by omega
        subst heq
        exact ⟨le_rfl, le_rfl, hbl, hbr, by omega⟩

/-- Two-sided galloping bracket around `[lo, hi)` starting at step `s = 2 ^ k`.
Returns `(bl, br, kFinal, ops)`. -/
private def gallopBracket (a : ℕ → ℕ) (mid lo hi : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | k, _, 0 => (lo, hi - 1, k, 1)
  | k, s, fuel + 1 =>
    if hi ≤ lo + 2 * s then (lo, hi - 1, k, 1)
    else if mid < a (lo + s) then (lo, lo + s - 1, k, 2)
    else if a (hi - 1 - s) ≤ mid then (hi - 1 - s, hi - 1, k, 2)
    else
      let res := gallopBracket a mid lo hi (k + 1) (2 * s) fuel
      (res.1, res.2.1, res.2.2.1, res.2.2.2 + 2)

private theorem gallopBracket_k_ge (a : ℕ → ℕ) (mid lo hi : ℕ) :
    ∀ fuel k s, k ≤ (gallopBracket a mid lo hi k s fuel).2.2.1 := by
  intro fuel
  induction fuel with
  | zero => intro k s; simp [gallopBracket]
  | succ fuel ih =>
    intro k s
    simp only [gallopBracket]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_trans (Nat.le_succ k) (ih (k + 1) (2 * s))

private theorem gallopBracket_spec {a : ℕ → ℕ} {m : ℕ} (hmono : ∀ i < m, a i < a (i + 1))
    {mid lo hi r : ℕ} (hhi : hi ≤ m) (hlo : lo ≤ r) (hrh : r < hi)
    (hrL : a r ≤ mid) (hrR : mid < a (r + 1)) :
    ∀ (fuel k : ℕ), hi - lo ≤ 2 ^ (k + fuel) →
      (k = 0 ∨ (lo + 2 ^ (k - 1) ≤ r ∧ r + 2 ^ (k - 1) < hi - 1)) →
      let res := gallopBracket a mid lo hi k (2 ^ k) fuel
      lo ≤ res.1 ∧ res.1 ≤ r ∧ r ≤ res.2.1 ∧ res.2.1 < hi ∧
      res.2.1 - res.1 + 1 ≤ 2 ^ (res.2.2.1 + 1) ∧
      res.2.2.2 ≤ 2 * (res.2.2.1 - k + 1) ∧
      (res.2.2.1 = 0 ∨ 2 ^ (res.2.2.1 - 1) ≤ min (r - lo) (hi - 1 - r)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hpow hinv
    simp only [gallopBracket, Nat.add_zero] at hpow ⊢
    have hpow2 : hi - lo ≤ 2 ^ (k + 1) :=
      le_trans hpow (Nat.pow_le_pow_right (by omega) (by omega))
    refine ⟨le_rfl, hlo, by omega, by omega, by omega, by omega, ?_⟩
    rcases hinv with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · right; exact le_min (by omega) (by omega)
  | succ fuel ih =>
    intro k hpow hinv
    simp only [gallopBracket]
    have h2pow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
    split_ifs with hstop hL hR
    · dsimp only
      refine ⟨le_rfl, hlo, by omega, by omega, by omega, by omega, ?_⟩
      rcases hinv with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · right; exact le_min (by omega) (by omega)
    · dsimp only
      have hrl : r < lo + 2 ^ k := by
        by_contra hge
        have h1 := mono_of_step hmono (show lo + 2 ^ k ≤ r by omega) (by omega)
        omega
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      refine ⟨le_rfl, hlo, by omega, by omega, by omega, by omega, ?_⟩
      rcases hinv with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · right; exact le_min (by omega) (by omega)
    · dsimp only
      have hrr : hi - 1 - 2 ^ k ≤ r := by
        by_contra hlt
        have h1 := mono_of_step hmono (show r + 1 ≤ hi - 1 - 2 ^ k by omega) (by omega)
        omega
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      refine ⟨by omega, hrr, by omega, by omega, by omega, by omega, ?_⟩
      rcases hinv with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · right; exact le_min (by omega) (by omega)
    · rw [h2pow]
      dsimp only
      have hrl : lo + 2 ^ k ≤ r := by
        by_contra hlt
        have h1 := mono_of_step hmono (show r + 1 ≤ lo + 2 ^ k by omega) (by omega)
        omega
      have hrr : r < hi - 1 - 2 ^ k := by
        by_contra hge
        have h1 := mono_of_step hmono (show hi - 1 - 2 ^ k ≤ r by omega) (by omega)
        omega
      have hpow' : hi - lo ≤ 2 ^ ((k + 1) + fuel) := by
        simpa [show (k + 1) + fuel = k + (fuel + 1) by omega] using hpow
      have hinv' : k + 1 = 0 ∨ (lo + 2 ^ (k + 1 - 1) ≤ r ∧ r + 2 ^ (k + 1 - 1) < hi - 1) :=
        Or.inr ⟨by simpa using hrl, by simp; omega⟩
      have hrec := ih (k + 1) hpow' hinv'
      have hk_ge : k + 1 ≤ (gallopBracket a mid lo hi (k + 1) (2 ^ (k + 1)) fuel).2.2.1 :=
        gallopBracket_k_ge a mid lo hi fuel (k + 1) (2 ^ (k + 1))
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_,
        hrec.2.2.2.2.2.2⟩
      have hrec_ops := hrec.2.2.2.2.2.1
      omega

/-- Find the midpoint split index `r ∈ [lo, hi)` using two-sided galloping + binary search.
Returns `(r, ops)`. -/
private def findMid (a : ℕ → ℕ) (lo hi : ℕ) : ℕ × ℕ :=
  let mid := (a lo + a hi) / 2
  let g := gallopBracket a mid lo hi 0 1 (hi - lo)
  let b := bsearchMid a mid g.1 g.2.1 (g.2.2.1 + 1)
  (b.1, g.2.2.2 + b.2)

private theorem exists_mid_index {a : ℕ → ℕ} {m : ℕ}
    {lo hi mid : ℕ} (hle : lo ≤ hi) (hhi : hi ≤ m) (hql : a lo ≤ mid) (hqr : mid < a hi) :
    ∃ r, lo ≤ r ∧ r < hi ∧ a r ≤ mid ∧ mid < a (r + 1) := by
  induction hi with
  | zero =>
    have : lo = 0 := by omega
    subst this; omega
  | succ hi ih =>
    by_cases h : a hi ≤ mid
    · have hlo : lo ≤ hi := by
        by_contra hgt
        have : lo = hi + 1 := by omega
        subst this; omega
      exact ⟨hi, hlo, Nat.lt_succ_self hi, h, hqr⟩
    · have hlo : lo ≤ hi := by
        by_contra hgt
        have : lo = hi + 1 := by omega
        subst this; omega
      rcases ih hlo (by omega) (by omega) with ⟨r, h1, h2, h3, h4⟩
      exact ⟨r, h1, by omega, h3, h4⟩

private theorem findMid_spec {a : ℕ → ℕ} {m : ℕ} (hmono : ∀ i < m, a i < a (i + 1))
    {lo hi : ℕ} (hlt : lo < hi) (hhi : hi ≤ m) :
    let res := findMid a lo hi
    lo ≤ res.1 ∧ res.1 < hi ∧
    a res.1 ≤ (a lo + a hi) / 2 ∧ (a lo + a hi) / 2 < a (res.1 + 1) ∧
    res.2 ≤ 3 * Nat.log 2 (min (res.1 - lo) (hi - 1 - res.1) + 1) + 7 := by
  set mid := (a lo + a hi) / 2
  have hlo_lt_hi : a lo < a hi := strictMono_of_step hmono hlt hhi
  have hmid_lo : a lo ≤ mid := by omega
  have hmid_hi : mid < a hi := by omega
  rcases exists_mid_index (m := m) (le_of_lt hlt) hhi hmid_lo hmid_hi with ⟨r, hlor, hrhi, hrL, hrR⟩
  have hpow : hi - lo ≤ 2 ^ (0 + (hi - lo)) := by
    simpa using le_of_lt (Nat.lt_two_pow_self (n := hi - lo))
  have hg := gallopBracket_spec hmono hhi hlor hrhi hrL hrR (hi - lo) 0 hpow (Or.inl rfl)
  set g := gallopBracket a mid lo hi 0 1 (hi - lo)
  have hg' : lo ≤ g.1 ∧ g.1 ≤ r ∧ r ≤ g.2.1 ∧ g.2.1 < hi ∧
      g.2.1 - g.1 + 1 ≤ 2 ^ (g.2.2.1 + 1) ∧ g.2.2.2 ≤ 2 * (g.2.2.1 - 0 + 1) ∧
      (g.2.2.1 = 0 ∨ 2 ^ (g.2.2.1 - 1) ≤ min (r - lo) (hi - 1 - r)) := hg
  have hbl_le_br : g.1 ≤ g.2.1 := le_trans hg'.2.1 hg'.2.2.1
  have hab_bl : a g.1 ≤ mid := le_trans (mono_of_step hmono hg'.2.1 (by omega)) hrL
  have hab_br : mid < a (g.2.1 + 1) :=
    lt_of_lt_of_le hrR (mono_of_step hmono (show r + 1 ≤ g.2.1 + 1 by omega) (by omega))
  have hb := bsearchMid_spec (m := m) (g.2.2.1 + 1) (g.2.2.1 + 1) g.1 g.2.1
    (by omega) hbl_le_br hg'.2.2.2.2.1 le_rfl hab_bl hab_br
  set b := bsearchMid a mid g.1 g.2.1 (g.2.2.1 + 1)
  have hb' : g.1 ≤ b.1 ∧ b.1 ≤ g.2.1 ∧ a b.1 ≤ mid ∧ mid < a (b.1 + 1) ∧
      b.2 ≤ g.2.2.1 + 1 + 1 := hb
  have hbr_eq : b.1 = r :=
    interval_unique_of_step hmono (by omega) (by omega) ⟨hb'.2.2.1, hb'.2.2.2.1⟩ ⟨hrL, hrR⟩
  have hk_bound : g.2.2.1 ≤ Nat.log 2 (min (r - lo) (hi - 1 - r) + 1) + 1 := by
    rcases hg'.2.2.2.2.2.2 with h0 | hmin
    · omega
    · have hle : 2 ^ (g.2.2.1 - 1) ≤ min (r - lo) (hi - 1 - r) + 1 := by omega
      have hlog := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hle
      omega
  refine ⟨?_, ?_, hb'.2.2.1, hb'.2.2.2.1, ?_⟩
  · change lo ≤ b.1; rw [hbr_eq]; exact hlor
  · change b.1 < hi; rw [hbr_eq]; exact hrhi
  · change g.2.2.2 + b.2 ≤ 3 * Nat.log 2 (min (b.1 - lo) (hi - 1 - b.1) + 1) + 7
    rw [hbr_eq]
    have hg_ops : g.2.2.2 ≤ 2 * (g.2.2.1 + 1) := by simpa using hg'.2.2.2.2.2.1
    have hb_ops : b.2 ≤ g.2.2.1 + 2 := hb'.2.2.2.2
    omega

/-- Recursive linear-time IBST builder on `[lo, hi)` returning `(tree, ops)`. -/
def buildIBSTAux {m : ℕ} (a : ℕ → ℕ) (lo hi : ℕ) (hhi : hi ≤ m) :
    IdxBinTree m × ℕ :=
  if hlt : lo < hi then
    if hvalid : lo ≤ (findMid a lo hi).1 ∧ (findMid a lo hi).1 < hi then
      let left := buildIBSTAux a lo (findMid a lo hi).1 (by omega)
      let right := buildIBSTAux a ((findMid a lo hi).1 + 1) hi hhi
      (.node ⟨(findMid a lo hi).1, by omega⟩ left.1 right.1,
       left.2 + right.2 + (findMid a lo hi).2)
    else
      (.leaf, (findMid a lo hi).2)
  else
    (.leaf, 0)
termination_by hi - lo
decreasing_by all_goals omega

private theorem buildIBSTAux_spec {m : ℕ} {a : ℕ → ℕ} (hmono : ∀ i < m, a i < a (i + 1)) :
    ∀ (d lo hi : ℕ) (hhi : hi ≤ m), hi - lo = d → lo ≤ hi →
      let res := buildIBSTAux a lo hi hhi
      IsIBST a lo hi res.1 ∧ res.2 + 3 * Nat.log 2 (hi - lo + 1) ≤ 10 * (hi - lo) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo hi hhi hd hle
    unfold buildIBSTAux
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      have hfm := findMid_spec hmono hlt hhi
      have hval : lo ≤ (findMid a lo hi).1 ∧ (findMid a lo hi).1 < hi := ⟨hfm.1, hfm.2.1⟩
      simp only [hval]
      set r := (findMid a lo hi).1
      set k1 := r - lo
      set k2 := hi - 1 - r
      have hL := ih k1 (by omega) lo r (by omega) rfl hfm.1
      have hR := ih k2 (by omega) (r + 1) hi hhi (by omega) (by omega)
      refine ⟨IsIBST.node hfm.1 hfm.2.1 hfm.2.2.1 hfm.2.2.2.1 hL.1 hR.1, ?_⟩
      have hlog_step : ∀ x y : ℕ, x ≤ y → x + y + 1 = hi - lo →
          Nat.log 2 (hi - lo + 1) ≤ Nat.log 2 (y + 1) + 1 := by
        intro x y hxy hsum
        have hle2 : hi - lo + 1 ≤ (y + 1) * 2 := by omega
        calc Nat.log 2 (hi - lo + 1) ≤ Nat.log 2 ((y + 1) * 2) := Nat.log_mono_right hle2
          _ = Nat.log 2 (y + 1) + 1 := Nat.log_mul_base (by omega) (by omega)
      have hrm : r ≤ m := by omega
      change (buildIBSTAux a lo r hrm).2 + (buildIBSTAux a (r + 1) hi hhi).2 +
          (findMid a lo hi).2 + 3 * Nat.log 2 (hi - lo + 1) ≤ 10 * (hi - lo)
      have hops : (findMid a lo hi).2 ≤ 3 * Nat.log 2 (min k1 k2 + 1) + 7 := hfm.2.2.2.2
      have hL2 : (buildIBSTAux a lo r hrm).2 + 3 * Nat.log 2 (k1 + 1) ≤ 10 * k1 := hL.2
      have hR2 : (buildIBSTAux a (r + 1) hi hhi).2 + 3 * Nat.log 2 (k2 + 1) ≤ 10 * k2 := by
        have := hR.2; rwa [show hi - (r + 1) = k2 by omega] at this
      by_cases h12 : k1 ≤ k2
      · have hmin : min k1 k2 = k1 := min_eq_left h12
        rw [hmin] at hops
        have hlog := hlog_step k1 k2 h12 (by omega)
        omega
      · have h21 : k2 ≤ k1 := by omega
        have hmin : min k1 k2 = k2 := min_eq_right h21
        rw [hmin] at hops
        have hlog := hlog_step k2 k1 h21 (by omega)
        omega
    · simp only [hlt, ↓reduceDIte]
      have heq : hi = lo := by omega
      subst heq
      simp only [Nat.sub_self, Nat.zero_add, Nat.log_one_right, mul_zero, add_zero, le_refl,
        and_true]
      exact IsIBST.leaf hi

/-- Construct the IBST on `[a 0, a 1), ..., [a (m - 1), a m)` in `O(m)` time (`≤ 10 * m` ops). -/
def buildIBST {m : ℕ} (a : ℕ → ℕ) : IdxBinTree m × ℕ :=
  buildIBSTAux a 0 m le_rfl

theorem buildIBST_isIBST {m : ℕ} {a : ℕ → ℕ} (hmono : ∀ i < m, a i < a (i + 1)) :
    IsIBST a 0 m (buildIBST (m := m) a).1 :=
  (buildIBSTAux_spec hmono m 0 m le_rfl (by omega) (Nat.zero_le m)).1

theorem buildIBST_ops_le {m : ℕ} {a : ℕ → ℕ} (hmono : ∀ i < m, a i < a (i + 1)) :
    (buildIBST (m := m) a).2 ≤ 10 * m := by
  have h := (buildIBSTAux_spec hmono m 0 m le_rfl (by omega) (Nat.zero_le m)).2
  change (buildIBSTAux a 0 m le_rfl).2 ≤ 10 * m
  omega

/-! ### Subtree lookup table & LCA interval properties (`main.tex:901-924`) -/

private def buildSubtreeMapAux {m : ℕ} :
    IdxBinTree m → (Fin m → IdxBinTree m) × ℕ → (Fin m → IdxBinTree m) × ℕ
  | .leaf, (f, ops) => (f, ops + 1)
  | t@(.node r l rt), (f, ops) =>
    let st1 := (Function.update f r t, ops + 1)
    let stL := buildSubtreeMapAux l st1
    buildSubtreeMapAux rt stL

private theorem buildSubtreeMapAux_spec {m : ℕ} {a : ℕ → ℕ} {lo hi : ℕ} {t : IdxBinTree m}
    (ht : IsIBST a lo hi t) (f : Fin m → IdxBinTree m) (ops : ℕ) :
    let res := buildSubtreeMapAux t (f, ops)
    res.2 = ops + 2 * t.size + 1 ∧
    (∀ x, ¬ t.Mem x → res.1 x = f x) ∧
    (∀ x, t.Mem x → ∃ lo' hi' l' rt',
      lo ≤ lo' ∧ lo' ≤ x.1 ∧ x.1 < hi' ∧ hi' ≤ hi ∧
      res.1 x = .node x l' rt' ∧
      IsIBST a lo' hi' (res.1 x) ∧
      (∀ y, (res.1 x).Mem y ↔ t.IsAncestor x y)) := by
  induction ht generalizing f ops with
  | leaf lo =>
    simp [buildSubtreeMapAux, IdxBinTree.size_leaf, IdxBinTree.mem_leaf]
  | @node lo hi r l rt hlo hhi hmidL hmidR hl hr ihl ihr =>
    set st1 := (Function.update f r (.node r l rt), ops + 1)
    set stL := buildSubtreeMapAux l st1
    set stR := buildSubtreeMapAux rt stL
    have hL := ihl st1.1 st1.2
    have hR := ihr stL.1 stL.2
    have hnotL_r : ¬ l.Mem r := by rw [hl.mem_iff]; omega
    have hnotR_r : ¬ rt.Mem r := by rw [hr.mem_iff]; omega
    have hLR : ∀ x, l.Mem x → ¬ rt.Mem x := by
      intro x hx; rw [hl.mem_iff] at hx; rw [hr.mem_iff]; omega
    have hRL : ∀ x, rt.Mem x → ¬ l.Mem x := fun x hx hy ↦ hLR x hy hx
    refine ⟨?_, ?_, ?_⟩
    · change stR.2 = ops + 2 * (1 + l.size + rt.size) + 1
      have h1 : stL.2 = ops + 1 + 2 * l.size + 1 := hL.1
      have h2 : stR.2 = stL.2 + 2 * rt.size + 1 := hR.1
      omega
    · intro x hnot
      simp only [IdxBinTree.mem_node, not_or] at hnot
      change stR.1 x = f x
      rw [hR.2.1 x hnot.2.2, hL.2.1 x hnot.2.1]
      exact Function.update_of_ne hnot.1 _ _
    · intro x hx
      rcases hx with rfl | hxL | hxR
      · refine ⟨lo, hi, l, rt, le_rfl, hlo, hhi, le_rfl, ?_, ?_, ?_⟩
        · change stR.1 x = .node x l rt
          rw [hR.2.1 x hnotR_r, hL.2.1 x hnotL_r]
          exact Function.update_self x _ f
        · change IsIBST a lo hi (stR.1 x)
          rw [hR.2.1 x hnotR_r, hL.2.1 x hnotL_r, show st1.1 x = .node x l rt from
            Function.update_self x _ f]
          exact IsIBST.node hlo hhi hmidL hmidR hl hr
        · intro y
          change (stR.1 x).Mem y ↔ _
          rw [hR.2.1 x hnotR_r, hL.2.1 x hnotL_r, show st1.1 x = .node x l rt from
            Function.update_self x _ f]
          simp only [IdxBinTree.mem_node, IdxBinTree.isAncestor_node, true_and]
          constructor
          · intro hy; exact Or.inl hy
          · rintro (hy | hL' | hR')
            · exact hy
            · exact (hnotL_r (IdxBinTree.isAncestor_mem_left hL')).elim
            · exact (hnotR_r (IdxBinTree.isAncestor_mem_left hR')).elim
      · rcases hL.2.2 x hxL with ⟨lo', hi', l', rt', h1, h2, h3, h4, hnode, hibst, hanc⟩
        have hpres : stR.1 x = stL.1 x := hR.2.1 x (hLR x hxL)
        refine ⟨lo', hi', l', rt', h1, h2, h3, by omega, hpres.trans hnode,
          hpres.symm ▸ hibst, fun y ↦ ?_⟩
        rw [show (buildSubtreeMapAux (.node r l rt) (f, ops)).1 x = stL.1 x from hpres, hanc y]
        simp only [IdxBinTree.isAncestor_node]
        constructor
        · intro h; exact Or.inr (Or.inl h)
        · rintro (⟨rfl, _⟩ | hL' | hR')
          · exact (hnotL_r hxL).elim
          · exact hL'
          · exact (hLR x hxL (IdxBinTree.isAncestor_mem_left hR')).elim
      · rcases hR.2.2 x hxR with ⟨lo', hi', l', rt', h1, h2, h3, h4, hnode, hibst, hanc⟩
        refine ⟨lo', hi', l', rt', by omega, h2, h3, h4, hnode, hibst, fun y ↦ ?_⟩
        change (stR.1 x).Mem y ↔ _
        rw [hanc y]
        simp only [IdxBinTree.isAncestor_node]
        constructor
        · intro h; exact Or.inr (Or.inr h)
        · rintro (⟨rfl, _⟩ | hL' | hR')
          · exact (hnotR_r hxR).elim
          · exact (hRL x hxR (IdxBinTree.isAncestor_mem_left hL')).elim
          · exact hR'

/-- In an IBST, `lca u v` lies numerically between `u` and `v`: if `u ≤ v` then
`u ≤ lca u v ≤ v`. -/
private theorem isIBST_lca_between {m : ℕ} {a : ℕ → ℕ} {lo hi : ℕ} {t : IdxBinTree m}
    (ht : IsIBST a lo hi t) {u v w : Fin m} (huv : u.1 ≤ v.1)
    (hw : t.IsAncestor w u ∧ t.IsAncestor w v ∧
      ∀ z, t.IsAncestor z u → t.IsAncestor z v → t.IsAncestor z w) :
    u.1 ≤ w.1 ∧ w.1 ≤ v.1 := by
  induction ht with
  | leaf => exact hw.1.elim
  | @node lo hi r l rt hlo hhi _ _ hl hr ihl ihr =>
    have hnotL_r : ¬ l.Mem r := by rw [hl.mem_iff]; omega
    have hnotR_r : ¬ rt.Mem r := by rw [hr.mem_iff]; omega
    have hLR : ∀ x, l.Mem x → ¬ rt.Mem x := by
      intro x hx; rw [hl.mem_iff] at hx; rw [hr.mem_iff]; omega
    have hRL : ∀ x, rt.Mem x → ¬ l.Mem x := fun x hx hy ↦ hLR x hy hx
    rcases hw with ⟨hwu, hwv, hmax⟩
    rcases hwu with ⟨rfl, hu⟩ | hwuL | hwuR
    · rcases hu with rfl | huL | huR
      · exact ⟨le_rfl, huv⟩
      · have hu_lt : u.1 < w.1 := ((hl.mem_iff u).mp huL).2
        rcases hwv with ⟨_, rfl | hvL | hvR⟩ | hwvL | hwvR
        · exact ⟨le_of_lt hu_lt, le_rfl⟩
        · -- Both `u` and `v` are in `l`, contradicting maximality of `w = r`
          have hsome := IdxBinTree.lcaOpt_isSome_iff.mpr ⟨huL, hvL⟩
          cases hopt : l.lcaOpt u v with
          | none => rw [hopt] at hsome; simp at hsome
          | some wl =>
            have hspec := (IdxBinTree.lcaOpt_eq_some_iff hl.preorder_nodup).mp hopt
            have hanc := hmax wl (Or.inr (Or.inl hspec.1)) (Or.inr (Or.inl hspec.2.1))
            rcases hanc with ⟨rfl, _⟩ | hL' | hR'
            · exact (hnotL_r (IdxBinTree.isAncestor_mem_left hspec.1)).elim
            · exact (hnotL_r (IdxBinTree.isAncestor_mem_right hL')).elim
            · exact (hLR wl (IdxBinTree.isAncestor_mem_left hspec.1)
                (IdxBinTree.isAncestor_mem_left hR')).elim
        · have hv_gt : w.1 < v.1 := ((hr.mem_iff v).mp hvR).1
          exact ⟨le_of_lt hu_lt, le_of_lt hv_gt⟩
        · exact (hnotL_r (IdxBinTree.isAncestor_mem_left hwvL)).elim
        · exact (hnotR_r (IdxBinTree.isAncestor_mem_left hwvR)).elim
      · have hu_gt : w.1 < u.1 := ((hr.mem_iff u).mp huR).1
        have hv_gt : w.1 < v.1 := lt_of_lt_of_le hu_gt huv
        have hvR : rt.Mem v := by
          have hv_mem := IdxBinTree.isAncestor_mem_right hwv
          rcases hv_mem with rfl | hvL | hvR
          · omega
          · have := ((hl.mem_iff v).mp hvL).2; omega
          · exact hvR
        have hsome := IdxBinTree.lcaOpt_isSome_iff.mpr ⟨huR, hvR⟩
        cases hopt : rt.lcaOpt u v with
        | none => rw [hopt] at hsome; simp at hsome
        | some wr =>
          have hspec := (IdxBinTree.lcaOpt_eq_some_iff hr.preorder_nodup).mp hopt
          have hanc := hmax wr (Or.inr (Or.inr hspec.1)) (Or.inr (Or.inr hspec.2.1))
          rcases hanc with ⟨rfl, _⟩ | hL' | hR'
          · exact (hnotR_r (IdxBinTree.isAncestor_mem_left hspec.1)).elim
          · exact (hRL wr (IdxBinTree.isAncestor_mem_left hspec.1)
              (IdxBinTree.isAncestor_mem_left hL')).elim
          · exact (hnotR_r (IdxBinTree.isAncestor_mem_right hR')).elim
    · rcases hwv with ⟨rfl, _⟩ | hwvL | hwvR
      · exact (hnotL_r (IdxBinTree.isAncestor_mem_left hwuL)).elim
      · exact ihl ⟨hwuL, hwvL, fun z hzu hzv ↦ by
          have hanc := hmax z (Or.inr (Or.inl hzu)) (Or.inr (Or.inl hzv))
          rcases hanc with ⟨rfl, _⟩ | hL' | hR'
          · exact (hnotL_r (IdxBinTree.isAncestor_mem_left hzu)).elim
          · exact hL'
          · exact (hLR z (IdxBinTree.isAncestor_mem_left hzu)
              (IdxBinTree.isAncestor_mem_left hR')).elim⟩
      · exact (hLR w (IdxBinTree.isAncestor_mem_left hwuL)
          (IdxBinTree.isAncestor_mem_left hwvR)).elim
    · rcases hwv with ⟨rfl, _⟩ | hwvL | hwvR
      · exact (hnotR_r (IdxBinTree.isAncestor_mem_left hwuR)).elim
      · exact (hRL w (IdxBinTree.isAncestor_mem_left hwuR)
          (IdxBinTree.isAncestor_mem_left hwvL)).elim
      · exact ihr ⟨hwuR, hwvR, fun z hzu hzv ↦ by
          have hanc := hmax z (Or.inr (Or.inr hzu)) (Or.inr (Or.inr hzv))
          rcases hanc with ⟨rfl, _⟩ | hL' | hR'
          · exact (hnotR_r (IdxBinTree.isAncestor_mem_left hzu)).elim
          · exact (hRL z (IdxBinTree.isAncestor_mem_left hzu)
              (IdxBinTree.isAncestor_mem_left hL')).elim
          · exact hR'⟩

private theorem nat_log2_double_div_le {D w : ℕ} (hw : 0 < w) (hwD : w ≤ D) :
    Nat.log 2 ((2 * D) / w) ≤ Nat.log 2 (D / w) + 2 := by
  set q := D / w
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hw).mpr (by simpa using hwD)
  have hdm := Nat.div_add_mod D w
  have hmod : D % w < w := Nat.mod_lt D hw
  have h2D : 2 * D < (q * 2 * 2) * w := by
    have hD_lt : D < (q + 1) * w := by
      have : D = w * q + D % w := hdm.symm
      nlinarith
    have h2q : q + 1 ≤ 2 * q := by omega
    nlinarith
  have hdiv_le : (2 * D) / w ≤ q * 2 * 2 :=
    le_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm w]; exact h2D))
  calc Nat.log 2 ((2 * D) / w) ≤ Nat.log 2 (q * 2 * 2) := Nat.log_mono_right hdiv_le
    _ = Nat.log 2 (q * 2) + 1 := Nat.log_mul_base (by omega) (by omega)
    _ = Nat.log 2 q + 2 := by rw [Nat.log_mul_base (by omega) (by omega)]

/-! ### Hint-accelerated IBST index (`lem:IBST_intervalsearch`, `main.tex:494-500, 901-924`) -/

/-- Constant-size (`≤ 3`-node) hint associated with a boundary interval `[a i, a j)`. -/
structure IBSTHint (m : ℕ) where
  /-- Lowest common ancestor `v_c = lca(v_i, v_{j-1})`. -/
  vc : Fin m
  /-- Left subtree hint `v_l = lca(v_i, v_{c-1})` when `i < c`. -/
  vl : Option (Fin m)
  /-- Right subtree hint `v_r = lca(v_{c+1}, v_{j-1})` when `c + 1 < j`. -/
  vr : Option (Fin m)

/-- Full IBST index supporting `O(m)` construction, `O(1)`-time hint computation per query
interval, top-down search, and hint-accelerated interval search (`lem:IBST_intervalsearch`). -/
structure IBSTIndex (m : ℕ) where
  /-- Strictly increasing boundary sequence `a 0 < a 1 < ... < a m`. -/
  a : ℕ → ℕ
  /-- Underlying interval-biased binary search tree on `Fin m`. -/
  tree : IdxBinTree m
  /-- Precomputed Schieber–Vishkin `O(1)`-time LCA index on `tree`. -/
  lca : SVLCA m
  /-- Lookup table mapping each node `v : Fin m` to the subtree of `tree` rooted at `v`. -/
  subtreeOf : Fin m → IdxBinTree m
  /-- Total preprocessing operations (tree build + SVLCA + subtree pointers). -/
  buildOps : ℕ

namespace IBSTIndex

/-- Build the IBST index over `a 0 < a 1 < ... < a m` in `O(m)` time (`≤ 16 * m + 3` ops). -/
def build (m : ℕ) (a : ℕ → ℕ) : IBSTIndex m :=
  let (t, ibstOps) := buildIBST (m := m) a
  let (subMap, mapOps) := buildSubtreeMapAux t (fun _ ↦ .leaf, 0)
  let sv := SVLCA.build t
  { a := a
    tree := t
    lca := sv
    subtreeOf := subMap
    buildOps := ibstOps + mapOps + sv.buildOps }

theorem build_isIBST {m : ℕ} {a : ℕ → ℕ} (hmono : ∀ i < m, a i < a (i + 1)) :
    IsIBST a 0 m (build m a).tree :=
  buildIBST_isIBST hmono

theorem build_ops_le {m : ℕ} {a : ℕ → ℕ} (hmono : ∀ i < m, a i < a (i + 1)) :
    (build m a).buildOps ≤ 16 * m + 3 := by
  have hibst := buildIBST_isIBST (m := m) hmono
  have hops1 := buildIBST_ops_le (m := m) hmono
  have hmap : (buildSubtreeMapAux (buildIBST (m := m) a).1 (fun _ ↦ .leaf, 0)).2 =
      0 + 2 * (buildIBST (m := m) a).1.size + 1 :=
    (buildSubtreeMapAux_spec hibst (fun _ ↦ .leaf) 0).1
  have hsz : (buildIBST (m := m) a).1.size = m := hibst.size_eq
  have hlca := SVLCA.buildOps_eq (buildIBST (m := m) a).1 hibst.wellLabelled
  change (buildIBST (m := m) a).2 +
    (buildSubtreeMapAux (buildIBST (m := m) a).1 (fun _ ↦ .leaf, 0)).2 +
    (SVLCA.build (buildIBST (m := m) a).1).buildOps ≤ 16 * m + 3
  omega

/-- Top-down search from the root of `idx.tree`, locating `[a x, a (x + 1))` containing `q` in
`≤ 1 + Nat.log 2 ((a m - a 0) / (a (x + 1) - a x))` steps. -/
def search {m : ℕ} (idx : IBSTIndex m) (q : ℕ) : Option (Fin m) × ℕ :=
  ibstSearchAux idx.a q idx.tree

theorem search_spec {m : ℕ} {a : ℕ → ℕ} (hmono : ∀ i < m, a i < a (i + 1))
    {q : ℕ} (hql : a 0 ≤ q) (hqr : q < a m) :
    let idx := build m a
    ∃ x : Fin m, (idx.search q).1 = some x ∧
      a x.1 ≤ q ∧ q < a (x.1 + 1) ∧
      (idx.search q).2 ≤ 1 + Nat.log 2 ((a m - a 0) / (a (x.1 + 1) - a x.1)) := by
  rcases ibstSearchAux_spec hmono le_rfl (build_isIBST hmono) hql hqr with
    ⟨x, hres, _, _, haxl, haxr, hsteps⟩
  exact ⟨x, hres, haxl, haxr, hsteps⟩

/-- Compute the 3 hint nodes `(vc, vl, vr)` for interval `[a i, a j)` (`i < j ≤ m`) in `O(1)`
time (`≤ 3` `SVLCA.query` calls). -/
def computeHint {m : ℕ} (idx : IBSTIndex m) {i j : ℕ} (hij : i < j) (hjm : j ≤ m) :
    IBSTHint m :=
  let vc := idx.lca.query ⟨i, by omega⟩ ⟨j - 1, by omega⟩
  let vl := if h : i < vc.1 then some (idx.lca.query ⟨i, by omega⟩ ⟨vc.1 - 1, by omega⟩) else none
  let vr := if h : vc.1 + 1 < j then
      some (idx.lca.query ⟨vc.1 + 1, by omega⟩ ⟨j - 1, by omega⟩)
    else none
  ⟨vc, vl, vr⟩

/-- Precompute hints for a list of `h` valid intervals in `O(m + h)` total time (`≤ 16 * m + 3 * h
+ 3` ops). -/
def precomputeHints {m : ℕ} (idx : IBSTIndex m)
    (intervals : List { p : ℕ × ℕ // p.1 < p.2 ∧ p.2 ≤ m }) :
    List (IBSTHint m) × ℕ :=
  (intervals.map fun p ↦ idx.computeHint p.2.1 p.2.2, 3 * intervals.length)

theorem precomputeHints_ops_le {m : ℕ} {a : ℕ → ℕ} (hmono : ∀ i < m, a i < a (i + 1))
    (intervals : List { p : ℕ × ℕ // p.1 < p.2 ∧ p.2 ≤ m }) :
    let idx := build m a
    idx.buildOps + (idx.precomputeHints intervals).2 ≤ 16 * m + 3 * intervals.length + 3 := by
  have h1 := build_ops_le hmono
  change (build m a).buildOps + 3 * intervals.length ≤ _
  omega

/-- Hint-accelerated search for `q ∈ [a i, a j)` using the precomputed 3-node hint.
Returns `(result, steps)`. -/
def searchWithHint {m : ℕ} (idx : IBSTIndex m) (hint : IBSTHint m) (q : ℕ) :
    Option (Fin m) × ℕ :=
  if q < idx.a hint.vc.1 then
    match hint.vl with
    | some v =>
      let res := ibstSearchAux idx.a q (idx.subtreeOf v)
      (res.1, res.2 + 1)
    | none => (none, 1)
  else if idx.a (hint.vc.1 + 1) ≤ q then
    match hint.vr with
    | some v =>
      let res := ibstSearchAux idx.a q (idx.subtreeOf v)
      (res.1, res.2 + 1)
    | none => (none, 1)
  else
    (some hint.vc, 1)

/-- **Lemma `lem:IBST_intervalsearch` (`main.tex:494-500, 901-924`)**:
Using the precomputed 3-node hint for `[a i, a j)`, any query `q ∈ [a i, a j)` locates the unique
interval `[a x, a (x + 1))` containing `q` in `≤ 4 + Nat.log 2 ((a j - a i) / (a (x + 1) - a x))`
steps. -/
theorem searchWithHint_spec {m : ℕ} {a : ℕ → ℕ} (hmono : ∀ i < m, a i < a (i + 1))
    {i j q : ℕ} (hij : i < j) (hjm : j ≤ m) (hql : a i ≤ q) (hqr : q < a j) :
    let idx := build m a
    let hint := idx.computeHint hij hjm
    ∃ x : Fin m, (idx.searchWithHint hint q).1 = some x ∧
      i ≤ x.1 ∧ x.1 < j ∧ a x.1 ≤ q ∧ q < a (x.1 + 1) ∧
      (idx.searchWithHint hint q).2 ≤ 4 + Nat.log 2 ((a j - a i) / (a (x.1 + 1) - a x.1)) := by
  set idx := build m a
  set hint := idx.computeHint hij hjm
  have hibst : IsIBST a 0 m idx.tree := build_isIBST hmono
  have hw : idx.tree.WellLabelled := hibst.wellLabelled
  have hsub := (buildSubtreeMapAux_spec hibst (fun _ ↦ .leaf) 0).2.2
  have hvc_eq : hint.vc = idx.tree.lca hw ⟨i, by omega⟩ ⟨j - 1, by omega⟩ :=
    SVLCA.query_spec idx.tree hw ⟨i, by omega⟩ ⟨j - 1, by omega⟩
  have hvc_spec : idx.tree.IsAncestor hint.vc ⟨i, by omega⟩ ∧
      idx.tree.IsAncestor hint.vc ⟨j - 1, by omega⟩ ∧
      ∀ z, idx.tree.IsAncestor z ⟨i, by omega⟩ → idx.tree.IsAncestor z ⟨j - 1, by omega⟩ →
        idx.tree.IsAncestor z hint.vc := by
    rw [hvc_eq]; exact idx.tree.lca_spec hw ⟨i, by omega⟩ ⟨j - 1, by omega⟩
  have hvc_btw : i ≤ hint.vc.1 ∧ hint.vc.1 ≤ j - 1 :=
    isIBST_lca_between hibst (show i ≤ j - 1 by omega) hvc_spec
  have hvc_in : i ≤ hint.vc.1 ∧ hint.vc.1 < j := ⟨hvc_btw.1, by omega⟩
  simp only [searchWithHint]
  split_ifs with hlt hge
  · -- Case 1: `q < a vc`, search under `vl = lca(i, vc - 1)`
    change q < a hint.vc.1 at hlt
    have hivc : i < hint.vc.1 := by
      by_contra hle
      have : hint.vc.1 = i := by omega
      rw [this] at hlt; omega
    have hvl_eq : hint.vl = some (idx.tree.lca hw ⟨i, by omega⟩ ⟨hint.vc.1 - 1, by omega⟩) := by
      have hivc' : i < (idx.lca.query ⟨i, by omega⟩ ⟨j - 1, by omega⟩).1 := hivc
      simp only [hint, computeHint, hivc', ↓reduceDIte]
      exact congrArg some (SVLCA.query_spec idx.tree hw ⟨i, by omega⟩ ⟨hint.vc.1 - 1, by omega⟩)
    set vl := idx.tree.lca hw ⟨i, by omega⟩ ⟨hint.vc.1 - 1, by omega⟩
    rw [hvl_eq]
    dsimp only
    have hvl_spec := idx.tree.lca_spec hw ⟨i, by omega⟩ ⟨hint.vc.1 - 1, by omega⟩
    have hvl_btw : i ≤ vl.1 ∧ vl.1 ≤ hint.vc.1 - 1 :=
      isIBST_lca_between hibst (show i ≤ hint.vc.1 - 1 by omega) hvl_spec
    rcases hsub vl (hw.2 vl) with
      ⟨lo_l, hi_l, ll, rlt, _, hlo_vl, hvl_hi, hhi_m, hnode_l, hibst_l, hanc_l⟩
    have hvc_sub := hsub hint.vc (hw.2 hint.vc)
    rcases hvc_sub with ⟨lo_c, hi_c, lc, rc, _, _, _, _, hnode_c, hibst_c, hanc_c⟩
    have hvl_ne_vc : vl ≠ hint.vc := fun h ↦ by
      have := congrArg Fin.val h; omega
    have hi_in_sub : lo_l ≤ i ∧ i < hi_l := (hibst_l.mem_iff ⟨i, by omega⟩).mp
      ((hanc_l _).mpr hvl_spec.1)
    have hvm1_in_sub : lo_l ≤ hint.vc.1 - 1 ∧ hint.vc.1 - 1 < hi_l :=
      (hibst_l.mem_iff ⟨hint.vc.1 - 1, by omega⟩).mp ((hanc_l _).mpr hvl_spec.2.1)
    have hvc_anc_vm1 : idx.tree.IsAncestor hint.vc ⟨hint.vc.1 - 1, by omega⟩ := by
      rw [← hanc_c, hibst_c.mem_iff]
      have hi_c' : lo_c ≤ i ∧ i < hi_c :=
        (hibst_c.mem_iff ⟨i, by omega⟩).mp ((hanc_c _).mpr hvc_spec.1)
      have hj_c' : lo_c ≤ j - 1 ∧ j - 1 < hi_c :=
        (hibst_c.mem_iff ⟨j - 1, by omega⟩).mp ((hanc_c _).mpr hvc_spec.2.1)
      dsimp only
      exact ⟨by omega, by omega⟩
    have hvc_anc_vl : idx.tree.IsAncestor hint.vc vl :=
      hvl_spec.2.2 hint.vc hvc_spec.1 hvc_anc_vm1
    have hnot_vl_anc_vc : ¬ idx.tree.IsAncestor vl hint.vc := fun h ↦
      hvl_ne_vc (IdxBinTree.isAncestor_antisymm hw.1 h hvc_anc_vl)
    have hhi_l_eq : hi_l = hint.vc.1 := by
      by_contra hne
      have hgt : hint.vc.1 < hi_l := by omega
      exact hnot_vl_anc_vc ((hanc_l hint.vc).mp ((hibst_l.mem_iff hint.vc).mpr ⟨by omega, hgt⟩))
    have hmidL : a vl.1 ≤ (a lo_l + a hi_l) / 2 := by
      rw [hnode_l] at hibst_l
      cases hibst_l with
      | node _ _ hmidL _ _ _ => exact hmidL
    have hlo_q : a lo_l ≤ q := le_trans (mono_of_step hmono hi_in_sub.1 (by omega)) hql
    have hhi_q : q < a hi_l := by rw [hhi_l_eq]; exact hlt
    rcases ibstSearchAux_spec hmono hhi_m hibst_l hlo_q hhi_q with
      ⟨x, hres, hxlo, hxhi, haxl, haxr, hsteps⟩
    have hix : i ≤ x.1 := by
      by_contra hlt'
      have := mono_of_step hmono (show x.1 + 1 ≤ i by omega) (by omega)
      omega
    have hxj : x.1 < j := by omega
    refine ⟨x, hres, hix, hxj, haxl, haxr, ?_⟩
    have hspan : a hi_l - a lo_l ≤ 2 * (a j - a i) := by
      have h1 := mono_of_step hmono hvl_btw.1 (by omega)
      have h2 := mono_of_step hmono (le_of_lt hvc_in.2) hjm
      have h3 := mono_of_step hmono hlo_vl (by omega)
      have h4 := mono_of_step hmono (le_of_lt hij) hjm
      have h5 := mono_of_step hmono (show vl.1 ≤ hint.vc.1 by omega) (by omega)
      rw [hhi_l_eq] at hmidL ⊢
      omega
    have hwpos : 0 < a (x.1 + 1) - a x.1 := by have := hmono x.1 (by omega); omega
    have hwD : a (x.1 + 1) - a x.1 ≤ a j - a i := by
      have h1 := mono_of_step hmono hix (by omega)
      have h2 := mono_of_step hmono (show x.1 + 1 ≤ j by omega) hjm
      omega
    have hlog1 : Nat.log 2 ((a hi_l - a lo_l) / (a (x.1 + 1) - a x.1)) ≤
        Nat.log 2 ((2 * (a j - a i)) / (a (x.1 + 1) - a x.1)) :=
      Nat.log_mono_right (Nat.div_le_div_right hspan)
    have hlog2 := nat_log2_double_div_le hwpos hwD
    have hsteps' : (ibstSearchAux idx.a q (idx.subtreeOf vl)).2 ≤
        1 + Nat.log 2 ((a hi_l - a lo_l) / (a (x.1 + 1) - a x.1)) := hsteps
    omega
  · -- Case 2: `a (vc + 1) ≤ q`, search under `vr = lca(vc + 1, j - 1)`
    change a (hint.vc.1 + 1) ≤ q at hge
    have hvcj : hint.vc.1 + 1 < j := by
      by_contra hle
      have : hint.vc.1 + 1 = j := by omega
      rw [this] at hge; omega
    have hvr_eq : hint.vr = some (idx.tree.lca hw ⟨hint.vc.1 + 1, by omega⟩ ⟨j - 1, by omega⟩) := by
      have hvcj' : (idx.lca.query ⟨i, by omega⟩ ⟨j - 1, by omega⟩).1 + 1 < j := hvcj
      simp only [hint, computeHint, hvcj', ↓reduceDIte]
      exact congrArg some
        (SVLCA.query_spec idx.tree hw ⟨hint.vc.1 + 1, by omega⟩ ⟨j - 1, by omega⟩)
    set vr := idx.tree.lca hw ⟨hint.vc.1 + 1, by omega⟩ ⟨j - 1, by omega⟩
    rw [hvr_eq]
    dsimp only
    have hvr_spec := idx.tree.lca_spec hw ⟨hint.vc.1 + 1, by omega⟩ ⟨j - 1, by omega⟩
    have hvr_btw : hint.vc.1 + 1 ≤ vr.1 ∧ vr.1 ≤ j - 1 :=
      isIBST_lca_between hibst (show hint.vc.1 + 1 ≤ j - 1 by omega) hvr_spec
    rcases hsub vr (hw.2 vr) with
      ⟨lo_r, hi_r, lr, rrt, _, hlo_vr, hvr_hi, hhi_m, hnode_r, hibst_r, hanc_r⟩
    rcases hsub hint.vc (hw.2 hint.vc) with
      ⟨lo_c, hi_c, lc, rc, _, _, _, _, hnode_c, hibst_c, hanc_c⟩
    have hvr_ne_vc : vr ≠ hint.vc := fun h ↦ by
      have := congrArg Fin.val h; omega
    have hvp1_in_sub : lo_r ≤ hint.vc.1 + 1 ∧ hint.vc.1 + 1 < hi_r :=
      (hibst_r.mem_iff ⟨hint.vc.1 + 1, by omega⟩).mp ((hanc_r _).mpr hvr_spec.1)
    have hjm1_in_sub : lo_r ≤ j - 1 ∧ j - 1 < hi_r :=
      (hibst_r.mem_iff ⟨j - 1, by omega⟩).mp ((hanc_r _).mpr hvr_spec.2.1)
    have hvc_anc_vp1 : idx.tree.IsAncestor hint.vc ⟨hint.vc.1 + 1, by omega⟩ := by
      rw [← hanc_c, hibst_c.mem_iff]
      have hi_c' : lo_c ≤ i ∧ i < hi_c :=
        (hibst_c.mem_iff ⟨i, by omega⟩).mp ((hanc_c _).mpr hvc_spec.1)
      have hj_c' : lo_c ≤ j - 1 ∧ j - 1 < hi_c :=
        (hibst_c.mem_iff ⟨j - 1, by omega⟩).mp ((hanc_c _).mpr hvc_spec.2.1)
      dsimp only
      exact ⟨by omega, by omega⟩
    have hvc_anc_vr : idx.tree.IsAncestor hint.vc vr :=
      hvr_spec.2.2 hint.vc hvc_anc_vp1 hvc_spec.2.1
    have hnot_vr_anc_vc : ¬ idx.tree.IsAncestor vr hint.vc := fun h ↦
      hvr_ne_vc (IdxBinTree.isAncestor_antisymm hw.1 h hvc_anc_vr)
    have hlo_r_eq : lo_r = hint.vc.1 + 1 := by
      by_contra hne
      have hlt' : lo_r ≤ hint.vc.1 := by omega
      exact hnot_vr_anc_vc ((hanc_r hint.vc).mp ((hibst_r.mem_iff hint.vc).mpr ⟨hlt', by omega⟩))
    have hmidR : (a lo_r + a hi_r) / 2 < a (vr.1 + 1) := by
      rw [hnode_r] at hibst_r
      cases hibst_r with
      | node _ _ _ hmidR _ _ => exact hmidR
    have hlo_q : a lo_r ≤ q := by rw [hlo_r_eq]; exact hge
    have hhi_q : q < a hi_r := lt_of_lt_of_le hqr (mono_of_step hmono (by omega) hhi_m)
    rcases ibstSearchAux_spec hmono hhi_m hibst_r hlo_q hhi_q with
      ⟨x, hres, hxlo, hxhi, haxl, haxr, hsteps⟩
    have hix : i ≤ x.1 := by omega
    have hxj : x.1 < j := by
      by_contra hge'
      have := mono_of_step hmono (show j ≤ x.1 by omega) (by omega)
      omega
    refine ⟨x, hres, hix, hxj, haxl, haxr, ?_⟩
    have hspan : a hi_r - a lo_r ≤ 2 * (a j - a i) := by
      have h1 := mono_of_step hmono (show i ≤ hint.vc.1 + 1 by omega) (by omega)
      have h2 := mono_of_step hmono (show vr.1 + 1 ≤ j by omega) hjm
      have h3 := mono_of_step hmono (le_of_lt hij) hjm
      have h4 := mono_of_step hmono (show hint.vc.1 + 1 ≤ vr.1 + 1 by omega) (by omega)
      have h5 := mono_of_step hmono (show hint.vc.1 + 1 ≤ hi_r by omega) hhi_m
      rw [hlo_r_eq] at hmidR ⊢
      omega
    have hwpos : 0 < a (x.1 + 1) - a x.1 := by have := hmono x.1 (by omega); omega
    have hwD : a (x.1 + 1) - a x.1 ≤ a j - a i := by
      have h1 := mono_of_step hmono hix (by omega)
      have h2 := mono_of_step hmono (show x.1 + 1 ≤ j by omega) hjm
      omega
    have hlog1 : Nat.log 2 ((a hi_r - a lo_r) / (a (x.1 + 1) - a x.1)) ≤
        Nat.log 2 ((2 * (a j - a i)) / (a (x.1 + 1) - a x.1)) :=
      Nat.log_mono_right (Nat.div_le_div_right hspan)
    have hlog2 := nat_log2_double_div_le hwpos hwD
    have hsteps' : (ibstSearchAux idx.a q (idx.subtreeOf vr)).2 ≤
        1 + Nat.log 2 ((a hi_r - a lo_r) / (a (x.1 + 1) - a x.1)) := hsteps
    omega
  · -- Case 3: `q ∈ [a vc, a (vc + 1))`
    change ¬ q < a hint.vc.1 at hlt
    change ¬ a (hint.vc.1 + 1) ≤ q at hge
    exact ⟨hint.vc, rfl, hvc_in.1, hvc_in.2, by omega, by omega, by omega⟩

end IBSTIndex

end

end Papers.arxiv_2506_20107
