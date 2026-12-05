module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Xu Wei, "New Sorting Algorithm Wave
   Sort (W-Sort)", arXiv:2505.13552, https://arxiv.org/abs/2505.13552. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13552.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Wave Sort Block-Swap Algorithms (Section 1.3.2, Listings 4–6)

This module formalizes the two in-place block-swap subroutines (`blockSwapSl` for `ll < lr`,
Listing 4, `main.tex:183-205`; `blockSwapSr` for `lr ≤ ll`, Listing 5, `main.tex:213-225`) and
their dispatcher `blockSwap` (Listing 6, `main.tex:233-244`; Appendix A, `main.tex:683-705`) from
Jia Xu Wei's *New Sorting Algorithm Wave Sort (W-Sort)* (`arXiv:2505.13552`).

## Main definitions

* `Papers.arxiv_2505_13552.BlockSwapResult`: Output array plus swap and block-swap move counts.
* `Papers.arxiv_2505_13552.blockSwapSr`: Short-right block swap (`lr ≤ ll`, Listing 5).
* `Papers.arxiv_2505_13552.blockSwapSl`: Short-left juggling rotation (`ll < lr`, Listing 4).
* `Papers.arxiv_2505_13552.blockSwap`: Unified dispatcher (Listing 6 / Appendix A).

## Main results

* `Papers.arxiv_2505_13552.blockSwapSr_get`: Exact pointwise output formula for `blockSwapSr`.
* `Papers.arxiv_2505_13552.blockSwapSl_get`: Exact left-rotation formula for `blockSwapSl`.
* `Papers.arxiv_2505_13552.blockSwap_spec`: Unified correctness theorem showing that
  `blockSwap` permutes `[m, p]`, copies the sorted right block `[r, p]` verbatim into
  `[m, m + (p - r)]`, moves a permutation of `[m, r - 1]` into `[m + (p - r) + 1, p]`, and
  performs at most `ll + lr` element moves (`main.tex:208, 228, 616`).
-/

public section

namespace Papers.arxiv_2505_13552

universe u

/-- Output of `blockSwap`: updated array, single-swap count, and block-swap element-move count. -/
@[ext]
structure BlockSwapResult (α : Type u) where
  /-- Array after block swapping `[m, r - 1]` and `[r, p]`. -/
  arr : Array α
  /-- Single-swap count (incremented in Appendix A when `lr = 1`). -/
  swaps : ℕ
  /-- Element-move count (`2 * lr` in `blockSwapSr`, `ll + lr` in `blockSwapSl`). -/
  blockSwaps : ℕ
  deriving DecidableEq, Repr

/-! ### Short-right block swap (`blockSwap_sr`, Listing 5, `main.tex:213-225`) -/

/-- Loop body of `blockSwap_sr` (`for j < p { s[i] = s[j]; i++; s[j] = s[i]; j++ }`). -/
def blockSwapSrLoop {α : Type u} (s : Array α) (p i j : ℕ)
    (hp : p < s.size) (hij : i + (p - j) < j ∨ j = p) (_hjp : j ≤ p) : Array α :=
  if h : j < p then
    let s₁ := s.set i (s[j]'(by omega)) (by omega)
    let s₂ := s₁.set j (s₁[i + 1]'(by rw [Array.size_set]; omega)) (by rw [Array.size_set]; omega)
    blockSwapSrLoop s₂ p (i + 1) (j + 1)
      (by simp only [s₂, s₁, Array.size_set]; exact hp)
      (by omega)
      (by omega)
  else
    s
termination_by p - j
decreasing_by omega

/-- Short-right block swap (`blockSwap_sr`, Listing 5, `main.tex:213-225`), used when
`lr = p - r + 1 ≤ r - m = ll`. Copies `[r, p]` verbatim to `[m, m + lr - 1]` while cycling
`[m, m + lr - 1]` into `[r, p]` using a single temporary variable and `2 * lr` element moves. -/
def blockSwapSr {α : Type u} (s : Array α) (m r p : ℕ)
    (hmr : m < r) (hrp : r ≤ p) (hp : p < s.size) (hlr : p - r + 1 ≤ r - m) : Array α :=
  let tmp := s[m]'(by omega)
  let s₁ := blockSwapSrLoop s p m r hp (by omega) hrp
  have hs₁ : s₁.size = s.size := by
    have aux : ∀ (a : Array α) (i j : ℕ) (hpa : p < a.size) (h1 : i + (p - j) < j ∨ j = p)
        (h2 : j ≤ p), (blockSwapSrLoop a p i j hpa h1 h2).size = a.size := by
      intro a i j hpa h1 h2
      fun_induction blockSwapSrLoop a p i j hpa h1 h2 with
      | case1 a i j hpa h1 h2 h s₁ s₂ ih =>
        simpa [s₂, s₁, Array.size_set] using ih
      | case2 => rfl
    exact aux s m r hp (by omega) hrp
  let iEnd := m + (p - r)
  let s₂ := s₁.set iEnd (s₁[p]'(by omega)) (by omega)
  s₂.set p tmp (by simp [s₂, Array.size_set, hs₁]; omega)

private theorem blockSwapSrLoop_size {α : Type u} (s : Array α) (p i j : ℕ)
    (hp : p < s.size) (hij : i + (p - j) < j ∨ j = p) (hjp : j ≤ p) :
    (blockSwapSrLoop s p i j hp hij hjp).size = s.size := by
  fun_induction blockSwapSrLoop s p i j hp hij hjp with
  | case1 a i j hpa h1 h2 h s₁ s₂ ih =>
    simpa [s₂, s₁, Array.size_set] using ih
  | case2 => rfl

/-- Exact pointwise specification of `blockSwapSrLoop`: starting at `(i, j)` with `j ≤ p`,
indices `[i, i + (p - j))` receive `s[j + (k - i)]`, indices `[j, p)` receive
`s[i + 1 + (k - j)]`, and all other indices remain equal to `s[k]`. -/
private theorem blockSwapSrLoop_get {α : Type u} (s : Array α) (p i j : ℕ)
    (hp : p < s.size) (hij : i + (p - j) < j ∨ j = p) (hjp : j ≤ p)
    (k : ℕ) (hk : k < s.size) :
    (blockSwapSrLoop s p i j hp hij hjp)[k]'(by
      rw [blockSwapSrLoop_size]; exact hk) =
      if h₁ : i ≤ k ∧ k < i + (p - j) then
        s[j + (k - i)]'(by omega)
      else if h₂ : j ≤ k ∧ k < p then
        s[i + 1 + (k - j)]'(by omega)
      else
        s[k]'hk := by
  fun_induction blockSwapSrLoop s p i j hp hij hjp with
  | case1 a i j hpa h1 h2 h s₁ s₂ ih =>
    have hstep_eq : blockSwapSrLoop a p i j hpa h1 h2 =
        blockSwapSrLoop s₂ p (i + 1) (j + 1) (by simp only [s₂, s₁, Array.size_set]; exact hpa)
          (by omega) (by omega) := by
      rw [blockSwapSrLoop]
      simp [h, s₁, s₂]
    have hs₂ : s₂.size = a.size := by simp [s₂, s₁, Array.size_set]
    have hstep := ih (by rw [hs₂]; exact hk)
    simp only [hstep_eq]
    rw [hstep]
    have hij_lt : i + (p - j) < j := by omega
    have hi_ne_j : i ≠ j := by omega
    have hi1_ne_i : i + 1 ≠ i := by omega
    -- Compute `s₂[idx]` cleanly in terms of `a`.
    have hs₂_get : ∀ idx (hidx : idx < a.size),
        s₂[idx]'(by rw [hs₂]; exact hidx) =
          if idx = j then a[i + 1]'(by omega)
          else if idx = i then a[j]'(by omega)
          else a[idx]'hidx := by
      intro idx hidx
      by_cases hxj : idx = j
      · subst idx
        dsimp only [s₂, s₁]
        rw [Array.getElem_set_self,
          Array.getElem_set_ne (pj := by omega) (h := Ne.symm hi1_ne_i)]
        simp
      · by_cases hxi : idx = i
        · subst idx
          dsimp only [s₂, s₁]
          rw [Array.getElem_set_ne (pj := by rw [Array.size_set]; omega) (h := Ne.symm hxj),
            Array.getElem_set_self]
          simp [hxj]
        · dsimp only [s₂, s₁]
          rw [Array.getElem_set_ne (pj := by rw [Array.size_set]; omega) (h := Ne.symm hxj),
            Array.getElem_set_ne (pj := by omega) (h := Ne.symm hxi)]
          simp [hxj, hxi]
    split_ifs with c1 c2 c3 c4 c5 c6
    all_goals try omega
    · -- `i + 1 ≤ k < i + 1 + (p - (j + 1))`
      rw [hs₂_get (j + 1 + (k - (i + 1))) (by omega)]
      have hneq1 : j + 1 + (k - (i + 1)) ≠ j := by omega
      have hneq2 : j + 1 + (k - (i + 1)) ≠ i := by omega
      simp only [hneq1, ↓reduceIte, hneq2]
      congr 1; omega
    · -- `j + 1 ≤ k < p`
      rw [hs₂_get (i + 1 + 1 + (k - (j + 1))) (by omega)]
      have hneq1 : i + 1 + 1 + (k - (j + 1)) ≠ j := by omega
      have hneq2 : i + 1 + 1 + (k - (j + 1)) ≠ i := by omega
      simp only [hneq1, ↓reduceIte, hneq2]
      congr 1; omega
    · -- `k = i` (falls in `c4` but not `c1` or `c2`)
      have hki : k = i := by omega
      subst k
      rw [hs₂_get i hk]
      simp [hi_ne_j]
    · -- `k = j` (falls in `c5` but not `c1` or `c2`)
      have hkj : k = j := by omega
      subst k
      rw [hs₂_get j hk]
      simp
    · -- outside both intervals
      rw [hs₂_get k hk]
      have hneq1 : k ≠ j := by omega
      have hneq2 : k ≠ i := by omega
      simp [hneq1, hneq2]
  | case2 a i j hpa h1 h2 h =>
    have hstep_eq : blockSwapSrLoop a p i j hpa h1 h2 = a := by
      rw [blockSwapSrLoop]
      simp [h]
    have hjeq : j = p := by omega
    subst hjeq
    have hnot1 : ¬ (i ≤ k ∧ k < i + (j - j)) := by omega
    have hnot2 : ¬ (j ≤ k ∧ k < j) := by omega
    simp only [hstep_eq, hnot1, ↓reduceDIte, hnot2]

/-- `blockSwapSr` preserves array size. -/
theorem blockSwapSr_size {α : Type u} (s : Array α) (m r p : ℕ)
    (hmr : m < r) (hrp : r ≤ p) (hp : p < s.size) (hlr : p - r + 1 ≤ r - m) :
    (blockSwapSr s m r p hmr hrp hp hlr).size = s.size := by
  unfold blockSwapSr
  simp [Array.size_set, blockSwapSrLoop_size]

/-- Exact pointwise formula for `blockSwapSr`:
* For `m ≤ k < m + (p - r + 1)`: result at `k` equals `s[r + (k - m)]` (exact copy of `[r, p]`).
* For `r ≤ k < p`: result at `k` equals `s[m + 1 + (k - r)]`.
* For `k = p`: result at `p` equals `s[m]`.
* For all other `k`: result at `k` equals `s[k]`. -/
theorem blockSwapSr_get {α : Type u} (s : Array α) (m r p : ℕ)
    (hmr : m < r) (hrp : r ≤ p) (hp : p < s.size) (hlr : p - r + 1 ≤ r - m)
    (k : ℕ) (hk : k < s.size) :
    (blockSwapSr s m r p hmr hrp hp hlr)[k]'(by
      rw [blockSwapSr_size]; exact hk) =
      if h₁ : m ≤ k ∧ k ≤ m + (p - r) then
        s[r + (k - m)]'(by omega)
      else if h₂ : r ≤ k ∧ k < p then
        s[m + 1 + (k - r)]'(by omega)
      else if h₃ : k = p then
        s[m]'(by omega)
      else
        s[k]'hk := by
  set s₁ := blockSwapSrLoop s p m r hp (by omega) hrp
  have hs₁_size : s₁.size = s.size := blockSwapSrLoop_size s p m r hp (by omega) hrp
  set iEnd := m + (p - r)
  have hiEnd_lt_p : iEnd < p := by omega
  have hdef : blockSwapSr s m r p hmr hrp hp hlr =
      (s₁.set iEnd (s₁[p]'(by omega)) (by omega)).set p (s[m]'(by omega))
        (by rw [Array.size_set]; omega) := rfl
  simp only [hdef]
  by_cases hkp : k = p
  · subst k
    have hnot1 : ¬ (m ≤ p ∧ p ≤ m + (p - r)) := by omega
    have hnot2 : ¬ (r ≤ p ∧ p < p) := by omega
    simp only [hnot1, ↓reduceDIte, hnot2, Array.getElem_set_self]
  · by_cases hki : k = iEnd
    · subst k
      have h1 : m ≤ iEnd ∧ iEnd ≤ m + (p - r) := by omega
      simp only [h1]
      rw [Array.getElem_set_ne (pj := by rw [Array.size_set]; omega) (h := Ne.symm hkp),
        Array.getElem_set_self]
      have hs₁p := blockSwapSrLoop_get s p m r hp (by omega) hrp p hp
      have hnp1 : ¬ (m ≤ p ∧ p < m + (p - r)) := by omega
      have hnp2 : ¬ (r ≤ p ∧ p < p) := by omega
      simp only [hnp1, ↓reduceDIte, hnp2] at hs₁p
      simpa [s₁, show r + (iEnd - m) = p by omega] using hs₁p
    · rw [Array.getElem_set_ne (pj := by rw [Array.size_set]; omega) (h := Ne.symm hkp),
        Array.getElem_set_ne (pj := by omega) (h := Ne.symm hki)]
      have hloop := blockSwapSrLoop_get s p m r hp (by omega) hrp k hk
      rw [show s₁[k]'(by omega) = _ from hloop]
      split_ifs <;> first | rfl | omega

/-- Forward index map for `blockSwapSrPerm`. -/
private def blockSwapSrTo (m r p k : ℕ) : ℕ :=
  if m ≤ k ∧ k ≤ m + (p - r) then r + (k - m)
  else if r ≤ k ∧ k < p then m + 1 + (k - r)
  else if k = p then m
  else k

/-- Inverse index map for `blockSwapSrPerm`. -/
private def blockSwapSrInv (m r p k : ℕ) : ℕ :=
  if r ≤ k ∧ k ≤ p then m + (k - r)
  else if k = m then p
  else if m < k ∧ k ≤ m + (p - r) then r + (k - m - 1)
  else k

/-- The explicit index permutation realized by `blockSwapSr`. -/
private def blockSwapSrPerm (n m r p : ℕ) (hmr : m < r) (hrp : r ≤ p) (hp : p < n)
    (hlr : p - r + 1 ≤ r - m) : Equiv.Perm (Fin n) where
  toFun k := ⟨blockSwapSrTo m r p k.val, by
    have := k.isLt; unfold blockSwapSrTo; split_ifs <;> omega⟩
  invFun k := ⟨blockSwapSrInv m r p k.val, by
    have := k.isLt; unfold blockSwapSrInv; split_ifs <;> omega⟩
  left_inv k := by
    ext
    dsimp only [blockSwapSrTo, blockSwapSrInv]
    have := k.isLt
    split_ifs <;> omega
  right_inv k := by
    ext
    dsimp only [blockSwapSrTo, blockSwapSrInv]
    have := k.isLt
    split_ifs <;> omega

/-- `blockSwapSr` is a `PermRange` on `[m, p]`. -/
theorem blockSwapSr_permRange {α : Type u} (s : Array α) (m r p : ℕ)
    (hmr : m < r) (hrp : r ≤ p) (hp : p < s.size) (hlr : p - r + 1 ≤ r - m) :
    PermRange s (blockSwapSr s m r p hmr hrp hp hlr) m p := by
  have hsize := blockSwapSr_size s m r p hmr hrp hp hlr
  refine ⟨perm_of_bijection hsize (blockSwapSrPerm s.size m r p hmr hrp hp hlr) ?_, hsize, ?_⟩
  · intro k
    rw [blockSwapSr_get s m r p hmr hrp hp hlr k.val k.isLt]
    simp only [blockSwapSrPerm, Equiv.coe_fn_mk, blockSwapSrTo]
    split_ifs <;> rfl
  · intro k hk hk' hout
    rw [blockSwapSr_get s m r p hmr hrp hp hlr k hk]
    split_ifs <;> first | rfl | omega

/-! ### Short-left block swap / juggling rotation (`blockSwap_sl`, Listing 4, `main.tex:183-205`) -/

/-- Exact functional loop of `blockSwap_sl` (Listing 4, `main.tex:183-205`) executing `rem`
remaining iterations out of `L = p - m + 1`. -/
def blockSwapSlLoop {α : Type u} (s : Array α) (m p ll : ℕ)
    (hll_pos : 0 < ll) (hll_lt : ll < p - m + 1) (hp : p < s.size)
    (rem init j : ℕ) (tmp : α) (hj_ge : m ≤ j) (hj_le : j ≤ p) : Array α :=
  match rem with
  | 0 => s
  | rem' + 1 =>
    let nm := p - ll + 1
    if hj_nm : nm ≤ j then
      let k := j - nm + m
      if hk_init : k = init then
        let init' := init + 1
        let s₁ := s.set j tmp (by omega)
        let j' := init'
        if hj'_le : j' ≤ p then
          let tmp' := s₁[j']'(by rw [Array.size_set]; omega)
          blockSwapSlLoop s₁ m p ll hll_pos hll_lt (by rw [Array.size_set]; exact hp)
            rem' init' j' tmp' (by omega) hj'_le
        else
          s₁
      else
        let s₁ := s.set j (s[k]'(by omega)) (by omega)
        blockSwapSlLoop s₁ m p ll hll_pos hll_lt (by rw [Array.size_set]; exact hp)
          rem' init k tmp (by omega) (by omega)
    else
      let k := j + ll
      let s₁ := s.set j (s[k]'(by omega)) (by omega)
      blockSwapSlLoop s₁ m p ll hll_pos hll_lt (by rw [Array.size_set]; exact hp)
        rem' init k tmp (by omega) (by omega)

/-- Short-left block swap (`blockSwap_sl`, Listing 4, `main.tex:183-205`), rotating `s[m..p]`
left by `ll = r - m` when `0 < ll < lr = p - r + 1`. -/
def blockSwapSl {α : Type u} (s : Array α) (m p ll : ℕ)
    (hll_pos : 0 < ll) (hll_lt : ll < p - m + 1) (hp : p < s.size) : Array α :=
  blockSwapSlLoop s m p ll hll_pos hll_lt hp (p - m + 1) m m (s[m]'(by omega)) (le_refl m)
    (by omega)

private theorem blockSwapSlLoop_size {α : Type u} (s : Array α) (m p ll : ℕ)
    (hll_pos : 0 < ll) (hll_lt : ll < p - m + 1) (hp : p < s.size)
    (rem init j : ℕ) (tmp : α) (hj_ge : m ≤ j) (hj_le : j ≤ p) :
    (blockSwapSlLoop s m p ll hll_pos hll_lt hp rem init j tmp hj_ge hj_le).size = s.size := by
  induction rem generalizing s init j tmp hj_ge hj_le with
  | zero => rfl
  | succ rem' ih =>
    unfold blockSwapSlLoop
    dsimp only
    split_ifs with h1 h2 h3
    · rw [ih]; simp [Array.size_set]
    · simp [Array.size_set]
    · rw [ih]; simp [Array.size_set]
    · rw [ih]; simp [Array.size_set]

/-- `blockSwapSl` preserves array size. -/
theorem blockSwapSl_size {α : Type u} (s : Array α) (m p ll : ℕ)
    (hll_pos : 0 < ll) (hll_lt : ll < p - m + 1) (hp : p < s.size) :
    (blockSwapSl s m p ll hll_pos hll_lt hp).size = s.size :=
  blockSwapSlLoop_size s m p ll hll_pos hll_lt hp (p - m + 1) m m _ _ _

/-! #### Number-theoretic cycle decomposition for `blockSwapSl` -/

/-- Cycle-coordinate map `(q, r) ↦ (q + r * ll) % L` for rotating a block of length `L` by `ll`. -/
private def cycleCoord (L ll q r : ℕ) : ℕ :=
  (q + r * ll) % L

private theorem cycleCoord_injective {L ll : ℕ} (hL : 0 < L) :
    let g := Nat.gcd L ll
    let c := L / g
    Function.Injective (fun p : Fin g × Fin c => cycleCoord L ll p.1.val p.2.val) := by
  intro g c ⟨⟨q₁, hq₁⟩, ⟨r₁, hr₁⟩⟩ ⟨⟨q₂, hq₂⟩, ⟨r₂, hr₂⟩⟩ heq
  dsimp only [cycleCoord] at heq
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left ll hL
  have hgL : g ∣ L := Nat.gcd_dvd_left L ll
  have hgll : g ∣ ll := Nat.gcd_dvd_right L ll
  -- First show `q₁ = q₂` by reducing modulo `g`.
  have hmodg : (q₁ + r₁ * ll) % g = (q₂ + r₂ * ll) % g := by
    have h1 : (q₁ + r₁ * ll) % L % g = (q₁ + r₁ * ll) % g := Nat.mod_mod_of_dvd _ hgL
    have h2 : (q₂ + r₂ * ll) % L % g = (q₂ + r₂ * ll) % g := Nat.mod_mod_of_dvd _ hgL
    rw [← h1, heq, h2]
  have hqeq : q₁ = q₂ := by
    obtain ⟨k, hk⟩ := hgll
    have h1 : (q₁ + r₁ * (g * k)) % g = q₁ % g := by
      rw [show r₁ * (g * k) = g * (r₁ * k) by ring, Nat.add_mul_mod_self_left]
    have h2 : (q₂ + r₂ * (g * k)) % g = q₂ % g := by
      rw [show r₂ * (g * k) = g * (r₂ * k) by ring, Nat.add_mul_mod_self_left]
    rw [hk, h1, h2, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] at hmodg
    exact hmodg
  subst hqeq
  -- Next show `r₁ = r₂` using `Nat.coprime_div_gcd_div_gcd`.
  have hcop : Nat.Coprime c (ll / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hL_eq : L = g * c := (Nat.mul_div_cancel' hgL).symm
  have hll_eq : ll = g * (ll / g) := (Nat.mul_div_cancel' hgll).symm
  have hdiff_dvd : ∀ {a b : ℕ}, a < c → b < c → b ≤ a →
      (q₁ + a * ll) % L = (q₁ + b * ll) % L → a = b := by
    intro a b ha hb hba hmod
    have hmod' : (q₁ + b * ll + (a - b) * ll) % L = (q₁ + b * ll) % L := by
      have : q₁ + b * ll + (a - b) * ll = q₁ + a * ll := by
        have h1 : b * ll + (a - b) * ll = a * ll := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hba]
        omega
      rw [this]; exact hmod
    have hdvd : L ∣ (a - b) * ll := by
      have hsub := Nat.ModEq.symm (show (q₁ + b * ll + (a - b) * ll) ≡ (q₁ + b * ll) [MOD L] from
        hmod')
      have h0 : (q₁ + b * ll) + 0 ≡ (q₁ + b * ll) + (a - b) * ll [MOD L] := by
        simpa using hsub
      exact Nat.dvd_of_mod_eq_zero ((Nat.ModEq.add_left_cancel' (q₁ + b * ll) h0).symm)
    rw [hL_eq, hll_eq, show (a - b) * (g * (ll / g)) = g * ((a - b) * (ll / g)) by ring] at hdvd
    have hdvd2 : c ∣ (a - b) * (ll / g) := (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd
    have hdvd3 : c ∣ (a - b) := hcop.dvd_of_dvd_mul_right hdvd2
    have hzero : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd3 (by omega)
    omega
  have hreq : r₁ = r₂ := by
    rcases le_total r₁ r₂ with hle | hle
    · exact (hdiff_dvd hr₂ hr₁ hle heq.symm).symm
    · exact hdiff_dvd hr₁ hr₂ hle heq
  subst hreq
  rfl

private theorem cycleCoord_surjective {L ll : ℕ} (hL : 0 < L) (x : ℕ) (hx : x < L) :
    let g := Nat.gcd L ll
    let c := L / g
    ∃ q < g, ∃ r < c, cycleCoord L ll q r = x := by
  intro g c
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left ll hL
  have hcard : Fintype.card (Fin g × Fin c) = Fintype.card (Fin L) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left L ll)
  let f : Fin g × Fin c → Fin L :=
    fun p => ⟨cycleCoord L ll p.1.val p.2.val, Nat.mod_lt _ hL⟩
  have hfinj : Function.Injective f := by
    intro p₁ p₂ h
    exact cycleCoord_injective hL (congrArg Fin.val h)
  have hfsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩ |>.2
  obtain ⟨⟨⟨q, hq⟩, ⟨r, hr⟩⟩, hval⟩ := hfsurj ⟨x, hx⟩
  exact ⟨q, hq, r, hr, congrArg Fin.val hval⟩

private theorem cycleCoord_step_eq_init_iff {L ll q r : ℕ} (hL : 0 < L)
    (hq : q < Nat.gcd L ll) (hr : r < L / Nat.gcd L ll) :
    cycleCoord L ll q (r + 1) = q ↔ r + 1 = L / Nat.gcd L ll := by
  set g := Nat.gcd L ll
  set c := L / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left ll hL
  have hL_eq : L = g * c := (Nat.mul_div_cancel' (Nat.gcd_dvd_left L ll)).symm
  have hll_eq : ll = g * (ll / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right L ll)).symm
  have hq_lt_L : q < L := lt_of_lt_of_le hq (Nat.gcd_le_left ll hL)
  constructor
  · intro heq
    have hmod : (q + (r + 1) * ll) ≡ q + 0 [MOD L] := by
      rw [Nat.ModEq]
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hq_lt_L]
      exact heq
    have hdvd : L ∣ (r + 1) * ll :=
      Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_left_cancel' q hmod)
    rw [hL_eq, hll_eq, show (r + 1) * (g * (ll / g)) = g * ((r + 1) * (ll / g)) by ring] at hdvd
    have hdvd2 : c ∣ (r + 1) * (ll / g) := (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd
    have hdvd3 : c ∣ (r + 1) := (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_right hdvd2
    have hle : c ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) hdvd3
    omega
  · intro heq
    dsimp only [cycleCoord]
    rw [heq]
    have hmul : c * ll = L * (ll / g) := by
      calc c * ll = c * (g * (ll / g)) := by nth_rw 1 [hll_eq]
        _ = (g * c) * (ll / g) := by ring
        _ = L * (ll / g) := by rw [← hL_eq]
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq_lt_L]

/-- Loop invariant for `blockSwapSlLoop`: after `t` completed steps (`rem = L - t`), every index
visited at steps `< t` holds its rotated original value, every unvisited index holds its
original value, and `tmp` holds the start value of the current cycle. -/
private theorem blockSwapSlLoop_invariant {α : Type u} (orig cur : Array α) (m p ll : ℕ)
    (hll_pos : 0 < ll) (hll_lt : ll < p - m + 1) (hp_orig : p < orig.size)
    (hsize : cur.size = orig.size)
    (rem : ℕ) (hrem : rem ≤ p - m + 1)
    (init j : ℕ) (tmp : α) (hj_ge : m ≤ j) (hj_le : j ≤ p)
    (hinit : init = m + ((p - m + 1) - rem) / ((p - m + 1) / Nat.gcd (p - m + 1) ll))
    (hj_eq : j = m + cycleCoord (p - m + 1) ll
      (((p - m + 1) - rem) / ((p - m + 1) / Nat.gcd (p - m + 1) ll))
      (((p - m + 1) - rem) % ((p - m + 1) / Nat.gcd (p - m + 1) ll)))
    (htmp : ∀ (_hq : ((p - m + 1) - rem) / ((p - m + 1) / Nat.gcd (p - m + 1) ll) <
        Nat.gcd (p - m + 1) ll),
      tmp = orig[m + ((p - m + 1) - rem) / ((p - m + 1) / Nat.gcd (p - m + 1) ll)]'(by
        have hg_le : Nat.gcd (p - m + 1) ll ≤ ll := Nat.gcd_le_right (p - m + 1) hll_pos
        omega))
    (hcur : ∀ idx (hidx : idx < orig.size),
      cur[idx]'(by rw [hsize]; exact hidx) =
        if m ≤ idx ∧ idx ≤ p then
          if ∃ q' < Nat.gcd (p - m + 1) ll,
              ∃ r' < (p - m + 1) / Nat.gcd (p - m + 1) ll,
                q' * ((p - m + 1) / Nat.gcd (p - m + 1) ll) + r' < (p - m + 1) - rem ∧
                cycleCoord (p - m + 1) ll q' r' = idx - m then
            orig[m + ((idx - m) + ll) % (p - m + 1)]'(by
              have := Nat.mod_lt ((idx - m) + ll) (show 0 < p - m + 1 by omega)
              omega)
          else
            orig[idx]'hidx
        else
          orig[idx]'hidx) :
    ∀ idx (hidx : idx < orig.size),
      (blockSwapSlLoop cur m p ll hll_pos hll_lt (by rw [hsize]; exact hp_orig)
        rem init j tmp hj_ge hj_le)[idx]'(by rw [blockSwapSlLoop_size, hsize]; exact hidx) =
        if m ≤ idx ∧ idx ≤ p then
          orig[m + ((idx - m) + ll) % (p - m + 1)]'(by
            have := Nat.mod_lt ((idx - m) + ll) (show 0 < p - m + 1 by omega)
            omega)
        else
          orig[idx]'hidx := by
  classical
  let L := p - m + 1
  let g := Nat.gcd L ll
  let c := L / g
  have hL_pos : 0 < L := by omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left ll hL_pos
  have hgc : g * c = L := Nat.mul_div_cancel' (Nat.gcd_dvd_left L ll)
  have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd hL_pos (Nat.gcd_dvd_left L ll)) hg_pos
  have hg_le_ll : g ≤ ll := Nat.gcd_le_right L hll_pos
  induction rem generalizing cur hsize init j tmp hj_ge hj_le with
  | zero =>
    intro idx hidx
    simp only [blockSwapSlLoop]
    rw [hcur idx hidx]
    by_cases hIn : m ≤ idx ∧ idx ≤ p
    · simp only [hIn, and_self, ↓reduceIte]
      have hx_lt : idx - m < L := by omega
      obtain ⟨q', hq', r', hr', hcoord⟩ := cycleCoord_surjective hL_pos (idx - m) hx_lt
      have hr'' : r' < c := hr'
      have ht_lt : q' * c + r' < L - 0 := by
        have h1 : q' * c + c ≤ g * c := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right c hq'
        omega
      have hex : ∃ q' < g, ∃ r' < c, q' * c + r' < L - 0 ∧ cycleCoord L ll q' r' = idx - m :=
        ⟨q', hq', r', hr'', ht_lt, hcoord⟩
      change (if ∃ q' < g, ∃ r' < c, q' * c + r' < L - 0 ∧ cycleCoord L ll q' r' = idx - m then
          orig[m + ((idx - m) + ll) % L]'_ else orig[idx]'hidx) = _
      simp only [hex, ↓reduceIte]
      rfl
    · simp only [hIn, ↓reduceIte]
  | succ rem' ih =>
    intro idx hidx
    set t := L - (rem' + 1)
    set q := t / c
    set r := t % c
    have ht_lt : t < L := by omega
    have hqr_eq : q * c + r = t := by
      have h1 := Nat.div_add_mod t c
      rw [Nat.mul_comm] at h1
      exact h1
    have hq_lt : q < g := by
      have : q * c < g * c := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hr_lt : r < c := Nat.mod_lt t hc_pos
    have ht_next : L - rem' = t + 1 := by omega
    set xj := cycleCoord L ll q r
    have hxj_lt : xj < L := Nat.mod_lt _ hL_pos
    have hnext_mod : (xj + ll) % L = cycleCoord L ll q (r + 1) := by
      dsimp only [xj, cycleCoord]
      rw [Nat.mod_add_mod]
      congr 1
      ring
    have hwrite_step : ∀ (val : α) (hval : val = orig[m + (xj + ll) % L]'(by
        have := Nat.mod_lt (xj + ll) hL_pos; omega)),
        ∀ idx' (hidx' : idx' < orig.size),
          (cur.set j val (by rw [hsize]; omega))[idx']'(by
            rw [Array.size_set, hsize]; exact hidx') =
            if m ≤ idx' ∧ idx' ≤ p then
              if ∃ q' < g, ∃ r' < c, q' * c + r' < L - rem' ∧
                  cycleCoord L ll q' r' = idx' - m then
                orig[m + ((idx' - m) + ll) % L]'(by
                  have := Nat.mod_lt ((idx' - m) + ll) hL_pos; omega)
              else
                orig[idx']'hidx'
            else
              orig[idx']'hidx' := by
      intro val hval idx' hidx'
      by_cases hidx_j : idx' = j
      · subst idx'
        rw [Array.getElem_set_self]
        have hIn : m ≤ j ∧ j ≤ p := ⟨hj_ge, hj_le⟩
        have hx_eq : j - m = xj := by
          have : j = m + xj := hj_eq
          omega
        have hex : ∃ q' < g, ∃ r' < c, q' * c + r' < L - rem' ∧ cycleCoord L ll q' r' = j - m :=
          ⟨q, hq_lt, r, hr_lt, by omega, hx_eq.symm⟩
        simp only [hIn, and_self, ↓reduceIte, hex]
        rw [hval]
        congr 1
        rw [hx_eq]
      · rw [Array.getElem_set_ne (pj := by rw [hsize]; exact hidx') (h := Ne.symm hidx_j)]
        rw [hcur idx' hidx']
        by_cases hIn : m ≤ idx' ∧ idx' ≤ p
        · simp only [hIn, and_self, ↓reduceIte]
          have hiff : (∃ q' < g, ∃ r' < c, q' * c + r' < t ∧ cycleCoord L ll q' r' = idx' - m) ↔
              (∃ q' < g, ∃ r' < c, q' * c + r' < L - rem' ∧
                cycleCoord L ll q' r' = idx' - m) := by
            constructor
            · rintro ⟨q', hq', r', hr', hlt, hc⟩
              exact ⟨q', hq', r', hr', by omega, hc⟩
            · rintro ⟨q', hq', r', hr', hlt, hc⟩
              by_cases heq_t : q' * c + r' = t
              · exfalso
                have hq'_eq : q' = q := by
                  have hdiv : (q' * c + r') / c = q' := by
                    rw [Nat.mul_comm, Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hr', Nat.add_zero]
                  rw [← hdiv, heq_t]
                have hr'_eq : r' = r := by
                  have hmod : (q' * c + r') % c = r' := by
                    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']
                  rw [← hmod, heq_t]
                subst hq'_eq; subst hr'_eq
                have hj_m : j = m + xj := hj_eq
                exact hidx_j (by omega)
              · exact ⟨q', hq', r', hr', by omega, hc⟩
          change (if ∃ q' < g, ∃ r' < c, q' * c + r' < t ∧ cycleCoord L ll q' r' = idx' - m then
              orig[m + ((idx' - m) + ll) % L]'_ else orig[idx']'hidx') = _
          simp only [hiff]
        · simp only [hIn, ↓reduceIte]
    have hunvisited : ∀ q' r', q' < g → r' < c → t ≤ q' * c + r' →
        let idx' := m + cycleCoord L ll q' r'
        cur[idx']'(by
          have hlt := Nat.mod_lt (q' + r' * ll) hL_pos
          change m + (q' + r' * ll) % L < cur.size
          rw [hsize]; omega) =
          orig[idx']'(by
            have hlt := Nat.mod_lt (q' + r' * ll) hL_pos
            change m + (q' + r' * ll) % L < orig.size; omega) := by
      intro q' r' hq' hr' hge idx'
      have hcoord_lt : cycleCoord L ll q' r' < L := Nat.mod_lt _ hL_pos
      rw [hcur idx' (by omega)]
      have hIn : m ≤ idx' ∧ idx' ≤ p := by omega
      have hnot : ¬ ∃ q'' < g, ∃ r'' < c, q'' * c + r'' < t ∧
          cycleCoord L ll q'' r'' = idx' - m := by
        rintro ⟨q'', hq'', r'', hr'', hlt, hc⟩
        have hsub : idx' - m = cycleCoord L ll q' r' := Nat.add_sub_cancel_left m _
        have heq_p := cycleCoord_injective hL_pos (a₁ := (⟨q'', hq''⟩, ⟨r'', hr''⟩))
          (a₂ := (⟨q', hq'⟩, ⟨r', hr'⟩)) (by dsimp only; exact hc.trans hsub)
        have hqeq : q'' = q' := congrArg (fun p => p.1.val) heq_p
        have hreq : r'' = r' := congrArg (fun p => p.2.val) heq_p
        subst hqeq; subst hreq
        omega
      change (if m ≤ idx' ∧ idx' ≤ p then
          if ∃ q'' < g, ∃ r'' < c, q'' * c + r'' < t ∧ cycleCoord L ll q'' r'' = idx' - m then
            orig[m + ((idx' - m) + ll) % L]'_ else orig[idx']'_
        else orig[idx']'_) = _
      simp only [hIn, and_self, ↓reduceIte, hnot]
    -- Unfold one step of `blockSwapSlLoop`.
    unfold blockSwapSlLoop
    dsimp only
    by_cases hj_nm : p - ll + 1 ≤ j
    · -- Branch `nm ≤ j`, so `k = j - nm + m = m + (xj + ll) % L`.
      simp only [hj_nm, ↓reduceDIte]
      set k := j - (p - ll + 1) + m
      have hk_eq : k = m + (xj + ll) % L := by
        have h1 : xj + ll ≥ L := by omega
        have h2 : xj + ll < 2 * L := by omega
        have hmod : (xj + ll) % L = xj + ll - L := by
          rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
        omega
      have hk_coord : k - m = cycleCoord L ll q (r + 1) := by omega
      by_cases hk_init : j - (p - ll + 1) + m = init
      · -- End of cycle: `k == init`, so `r + 1 = c`!
        simp only [hk_init, ↓reduceDIte]
        have hr_end : r + 1 = c :=
          (cycleCoord_step_eq_init_iff hL_pos hq_lt hr_lt).mp (by omega)
        have hq_next : (L - rem') / c = q + 1 := by
          have : L - rem' = (q + 1) * c := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [this, Nat.mul_div_cancel _ hc_pos]
        have hr_next : (L - rem') % c = 0 := by
          have : L - rem' = (q + 1) * c := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [this, Nat.mul_mod_left]
        have htmp_val : tmp = orig[m + (xj + ll) % L]'(by
            have := Nat.mod_lt (xj + ll) hL_pos; omega) := by
          rw [htmp hq_lt]
          congr 1
          omega
        set s₁ := cur.set j tmp (by rw [hsize]; omega)
        have hs₁_inv := hwrite_step tmp htmp_val
        have hinit'_le : init + 1 ≤ p := by omega
        simp only [hinit'_le, ↓reduceDIte]
        have hj'_coord : init + 1 = m + cycleCoord L ll (q + 1) 0 := by
          have hq1_lt_L : q + 1 < L := by omega
          simp only [cycleCoord, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hq1_lt_L]
          omega
        refine ih s₁ (by rw [Array.size_set, hsize]) (by omega) (init + 1) (init + 1)
          (s₁[init + 1]'(by rw [Array.size_set, hsize]; omega)) (by omega) hinit'_le
          ?_ ?_ ?_ ?_ idx hidx
        · change init + 1 = m + (L - rem') / c
          rw [hq_next]
          have : init = m + q := hinit
          omega
        · change init + 1 = m + cycleCoord L ll ((L - rem') / c) ((L - rem') % c)
          rw [hq_next, hr_next]; exact hj'_coord
        · intro hq1_lt
          change (L - rem') / c < g at hq1_lt
          rw [hq_next] at hq1_lt
          have hq1_ne_j : init + 1 ≠ j := by
            intro heq
            have h1 : cycleCoord L ll (q + 1) 0 = cycleCoord L ll q r := by
              have hltL : q + 1 < L := by omega
              have hleft : cycleCoord L ll (q + 1) 0 = q + 1 := by
                simp [cycleCoord, Nat.mod_eq_of_lt hltL]
              have hje : j = m + xj := hj_eq
              have hie : init = m + q := hinit
              rw [hleft]
              change q + 1 = xj
              omega
            have hp_eq := cycleCoord_injective hL_pos (a₁ := (⟨q + 1, hq1_lt⟩, ⟨0, hc_pos⟩))
              (a₂ := (⟨q, hq_lt⟩, ⟨r, hr_lt⟩)) h1
            have : q + 1 = q := congrArg (fun p => p.1.val) hp_eq
            omega
          have hget : s₁[init + 1]'(by rw [Array.size_set, hsize]; omega) =
              cur[init + 1]'(by rw [hsize]; omega) := by
            dsimp only [s₁]
            exact Array.getElem_set_ne (by rw [hsize]; omega)
              (pj := by rw [hsize]; omega) (h := Ne.symm hq1_ne_j)
          rw [hget]
          have hltL : q + 1 < L := by omega
          have hcoord0 : cycleCoord L ll (q + 1) 0 = q + 1 := by
            simp [cycleCoord, Nat.mod_eq_of_lt hltL]
          have hge_t : t ≤ (q + 1) * c + 0 := by
            rw [Nat.add_zero, Nat.add_mul, Nat.one_mul]; omega
          have hunv := hunvisited (q + 1) 0 hq1_lt hc_pos hge_t
          change cur[init + 1]'_ = orig[m + (L - rem') / c]'_
          simp only [hq_next]
          simpa [hcoord0, show init = m + q from hinit, Nat.add_assoc] using hunv
        · exact hs₁_inv
      · -- Within cycle (`k ≠ init`), so `r + 1 < c`!
        simp only [hk_init, ↓reduceDIte]
        have hr1_lt : r + 1 < c := by
          have hne : r + 1 ≠ c := by
            intro heq
            have := (cycleCoord_step_eq_init_iff hL_pos hq_lt hr_lt).mpr heq
            have : init = m + q := hinit
            exact hk_init (by omega)
          omega
        have hq_next : (L - rem') / c = q := by
          have : L - rem' = c * q + (r + 1) := by rw [Nat.mul_comm]; omega
          rw [this, Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hr1_lt, Nat.add_zero]
        have hr_next : (L - rem') % c = r + 1 := by
          have : L - rem' = c * q + (r + 1) := by rw [Nat.mul_comm]; omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt]
        have hcur_k : cur[k]'(by rw [hsize]; omega) =
            orig[m + (xj + ll) % L]'(by have := Nat.mod_lt (xj + ll) hL_pos; omega) := by
          have hunv := hunvisited q (r + 1) hq_lt hr1_lt (by omega)
          simpa [show m + cycleCoord L ll q (r + 1) = k by omega, hk_eq] using hunv
        set s₁ := cur.set j (cur[k]'(by rw [hsize]; omega)) (by rw [hsize]; omega)
        refine ih s₁ (by rw [Array.size_set, hsize]) (by omega) init k tmp (by omega) (by omega)
          ?_ ?_ ?_ ?_ idx hidx
        · change init = m + (L - rem') / c
          rw [hq_next]; exact hinit
        · change k = m + cycleCoord L ll ((L - rem') / c) ((L - rem') % c)
          rw [hq_next, hr_next]; omega
        · intro _
          change tmp = orig[m + (L - rem') / c]'_
          simp only [hq_next]
          exact htmp hq_lt
        · exact hwrite_step _ hcur_k
    · -- Branch `j < nm`, so `k = j + ll = m + (xj + ll) % L` and `r + 1 < c`.
      simp only [hj_nm, ↓reduceDIte]
      set k := j + ll
      have hk_eq : k = m + (xj + ll) % L := by
        have hlt : xj + ll < L := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have : j = m + xj := hj_eq
        omega
      have hk_coord : k - m = cycleCoord L ll q (r + 1) := by omega
      have hr1_lt : r + 1 < c := by
        have hne : r + 1 ≠ c := by
          intro heq
          have h1 := (cycleCoord_step_eq_init_iff hL_pos hq_lt hr_lt).mpr heq
          have : xj + ll < L := by omega
          rw [Nat.mod_eq_of_lt this] at hnext_mod
          omega
        omega
      have hq_next : (L - rem') / c = q := by
        have : L - rem' = c * q + (r + 1) := by rw [Nat.mul_comm]; omega
        rw [this, Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hr1_lt, Nat.add_zero]
      have hr_next : (L - rem') % c = r + 1 := by
        have : L - rem' = c * q + (r + 1) := by rw [Nat.mul_comm]; omega
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt]
      have hcur_k : cur[k]'(by rw [hsize]; omega) =
          orig[m + (xj + ll) % L]'(by have := Nat.mod_lt (xj + ll) hL_pos; omega) := by
        have hunv := hunvisited q (r + 1) hq_lt hr1_lt (by omega)
        simpa [show m + cycleCoord L ll q (r + 1) = k by omega, hk_eq] using hunv
      set s₁ := cur.set j (cur[k]'(by rw [hsize]; omega)) (by rw [hsize]; omega)
      refine ih s₁ (by rw [Array.size_set, hsize]) (by omega) init k tmp (by omega) (by omega)
        ?_ ?_ ?_ ?_ idx hidx
      · change init = m + (L - rem') / c
        rw [hq_next]; exact hinit
      · change k = m + cycleCoord L ll ((L - rem') / c) ((L - rem') % c)
        rw [hq_next, hr_next]; omega
      · intro _
        change tmp = orig[m + (L - rem') / c]'_
        simp only [hq_next]
        exact htmp hq_lt
      · exact hwrite_step _ hcur_k

/-- Exact left-rotation formula for `blockSwapSl` (Listing 4, `main.tex:183-205`): every index
`idx ∈ [m, p]` receives `s[m + ((idx - m) + ll) % (p - m + 1)]`, and all other indices are
unchanged. -/
theorem blockSwapSl_get {α : Type u} (s : Array α) (m p ll : ℕ)
    (hll_pos : 0 < ll) (hll_lt : ll < p - m + 1) (hp : p < s.size)
    (idx : ℕ) (hidx : idx < s.size) :
    (blockSwapSl s m p ll hll_pos hll_lt hp)[idx]'(by
      rw [blockSwapSl_size]; exact hidx) =
      if m ≤ idx ∧ idx ≤ p then
        s[m + ((idx - m) + ll) % (p - m + 1)]'(by
          have := Nat.mod_lt ((idx - m) + ll) (show 0 < p - m + 1 by omega)
          omega)
      else
        s[idx]'hidx := by
  unfold blockSwapSl
  have hL_pos : 0 < p - m + 1 := by omega
  refine blockSwapSlLoop_invariant s s m p ll hll_pos hll_lt hp rfl (p - m + 1) (le_refl _)
    m m (s[m]'(by omega)) (le_refl m) (by omega) ?_ ?_ ?_ ?_ idx hidx
  · simp
  · simp [cycleCoord, Nat.mod_eq_of_lt hL_pos]
  · intro _; simp
  · intro i hi
    by_cases hIn : m ≤ i ∧ i ≤ p
    · simp only [hIn, and_self, ↓reduceIte]
      simp
    · simp [hIn]

/-- Forward index map for `blockSwapSlPerm`. -/
private def blockSwapSlTo (m p ll k : ℕ) : ℕ :=
  if m ≤ k ∧ k ≤ p then m + ((k - m) + ll) % (p - m + 1) else k

/-- Inverse index map for `blockSwapSlPerm`. -/
private def blockSwapSlInv (m p ll k : ℕ) : ℕ :=
  if m ≤ k ∧ k ≤ p then m + ((k - m) + ((p - m + 1) - ll)) % (p - m + 1) else k

/-- The cyclic-rotation bijection realized by `blockSwapSl` on `[m, p]`. -/
private def blockSwapSlPerm (n m p ll : ℕ) (hll_lt : ll < p - m + 1) (hp : p < n) :
    Equiv.Perm (Fin n) :=
  have hL : 0 < p - m + 1 := by omega
  { toFun := fun k => ⟨blockSwapSlTo m p ll k.val, by
      have := k.isLt; unfold blockSwapSlTo
      split_ifs
      · have := Nat.mod_lt ((k.val - m) + ll) hL; omega
      · exact this⟩
    invFun := fun k => ⟨blockSwapSlInv m p ll k.val, by
      have := k.isLt; unfold blockSwapSlInv
      split_ifs
      · have := Nat.mod_lt ((k.val - m) + (p - m + 1 - ll)) hL; omega
      · exact this⟩
    left_inv := fun k => by
      ext
      dsimp only [blockSwapSlTo, blockSwapSlInv]
      by_cases h : m ≤ k.val ∧ k.val ≤ p
      · have hmod_lt : ((k.val - m) + ll) % (p - m + 1) < p - m + 1 := Nat.mod_lt _ hL
        have hIn : m ≤ m + ((k.val - m) + ll) % (p - m + 1) ∧
            m + ((k.val - m) + ll) % (p - m + 1) ≤ p := by omega
        simp only [h, and_self, ↓reduceIte]
        simp only [hIn, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [Nat.mod_add_mod,
          show k.val - m + ll + (p - m + 1 - ll) = (k.val - m) + (p - m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · simp [h]
    right_inv := fun k => by
      ext
      dsimp only [blockSwapSlTo, blockSwapSlInv]
      by_cases h : m ≤ k.val ∧ k.val ≤ p
      · have hmod_lt : ((k.val - m) + (p - m + 1 - ll)) % (p - m + 1) < p - m + 1 :=
          Nat.mod_lt _ hL
        have hIn : m ≤ m + ((k.val - m) + (p - m + 1 - ll)) % (p - m + 1) ∧
            m + ((k.val - m) + (p - m + 1 - ll)) % (p - m + 1) ≤ p := by omega
        simp only [h, and_self, ↓reduceIte]
        simp only [hIn, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [Nat.mod_add_mod,
          show k.val - m + (p - m + 1 - ll) + ll = (k.val - m) + (p - m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · simp [h] }

/-- `blockSwapSl` is a `PermRange` on `[m, p]`. -/
theorem blockSwapSl_permRange {α : Type u} (s : Array α) (m p ll : ℕ)
    (hll_pos : 0 < ll) (hll_lt : ll < p - m + 1) (hp : p < s.size) :
    PermRange s (blockSwapSl s m p ll hll_pos hll_lt hp) m p := by
  have hsize := blockSwapSl_size s m p ll hll_pos hll_lt hp
  refine ⟨perm_of_bijection hsize (blockSwapSlPerm s.size m p ll hll_lt hp) ?_, hsize, ?_⟩
  · intro k
    rw [blockSwapSl_get s m p ll hll_pos hll_lt hp k.val k.isLt]
    simp only [blockSwapSlPerm, Equiv.coe_fn_mk, blockSwapSlTo]
    split_ifs <;> rfl
  · intro k hk hk' hout
    rw [blockSwapSl_get s m p ll hll_pos hll_lt hp k hk]
    have hnot : ¬ (m ≤ k ∧ k ≤ p) := by omega
    simp [hnot]

/-! ### Unified `blockSwap` dispatcher (Listing 6 & Appendix A, `main.tex:233-244, 683-705`) -/

/-- Unified Wave Sort block swap (`blockSwap`, Listing 6 / Appendix A, `main.tex:233-244, 683-705`):
exchanges the unsorted right sub-block `[m, r - 1]` (length `ll = r - m`) with the sorted left
sub-block `[r, p]` (length `lr = p - r + 1`), placing `[r, p]` verbatim in `[m, m + lr - 1]` and
a permutation of `[m, r - 1]` in `[m + lr, p]`. -/
def blockSwap {α : Type u} (s : Array α) (m r p : ℕ)
    (hmr : m ≤ r) (hrp : r ≤ p) (hp : p < s.size) : BlockSwapResult α :=
  let ll := r - m
  if hll : ll = 0 then
    ⟨s, 0, 0⟩
  else
    let lr := p - r + 1
    if hlr1 : lr = 1 then
      ⟨s.swap m p (by omega) hp, 1, 0⟩
    else if hlr : lr ≤ ll then
      ⟨blockSwapSr s m r p (by omega) hrp hp hlr, 0, 2 * lr⟩
    else
      ⟨blockSwapSl s m p ll (by omega) (by omega) hp, 0, ll + lr⟩

/-- `blockSwap` preserves array size. -/
theorem blockSwap_size {α : Type u} (s : Array α) (m r p : ℕ)
    (hmr : m ≤ r) (hrp : r ≤ p) (hp : p < s.size) :
    (blockSwap s m r p hmr hrp hp).arr.size = s.size := by
  unfold blockSwap
  dsimp only
  split_ifs with h1 h2 h3
  · rfl
  · exact Array.size_swap
  · exact blockSwapSr_size s m r p (by omega) hrp hp h3
  · exact blockSwapSl_size s m p (r - m) (by omega) (by omega) hp

/-- `blockSwap` is a `PermRange` on `[m, p]`. -/
theorem blockSwap_permRange {α : Type u} (s : Array α) (m r p : ℕ)
    (hmr : m ≤ r) (hrp : r ≤ p) (hp : p < s.size) :
    PermRange s (blockSwap s m r p hmr hrp hp).arr m p := by
  unfold blockSwap
  dsimp only
  split_ifs with h1 h2 h3
  · exact permRange_refl s m p
  · exact permRange_swap s (by omega) hp (le_refl m) (by omega) (by omega) (le_refl p)
  · exact blockSwapSr_permRange s m r p (by omega) hrp hp h3
  · exact blockSwapSl_permRange s m p (r - m) (by omega) (by omega) hp

/-- `blockSwap` copies the sorted right block `[r, p]` verbatim in order into
`[m, m + (p - r)]`. -/
theorem blockSwap_left_part {α : Type u} (s : Array α) (m r p : ℕ)
    (hmr : m ≤ r) (hrp : r ≤ p) (hp : p < s.size)
    (k : ℕ) (hkm : m ≤ k) (hku : k ≤ m + (p - r)) :
    (blockSwap s m r p hmr hrp hp).arr[k]'(by rw [blockSwap_size]; omega) =
      s[r + (k - m)]'(by omega) := by
  unfold blockSwap
  dsimp only
  split_ifs with h1 h2 h3
  · have hmr_eq : m = r := by omega
    subst r
    congr 1; omega
  · have hrp_eq : r = p := by omega
    have hkm_eq : k = m := by omega
    subst r; subst k
    simp
  · dsimp only
    rw [blockSwapSr_get s m r p (by omega) hrp hp h3 k (by omega)]
    have hcond : m ≤ k ∧ k ≤ m + (p - r) := ⟨hkm, hku⟩
    simp [hcond]
  · dsimp only
    rw [blockSwapSl_get s m p (r - m) (by omega) (by omega) hp k (by omega)]
    have hcond : m ≤ k ∧ k ≤ p := ⟨hkm, by omega⟩
    simp only [hcond, and_self, ↓reduceIte]
    have hlt : k - m + (r - m) < p - m + 1 := by omega
    congr 1
    rw [Nat.mod_eq_of_lt hlt]
    omega

/-- Every element in the new unsorted right block `[m + (p - r) + 1, p]` after `blockSwap`
originated from the old unsorted left block `[m, r - 1]`. -/
theorem blockSwap_right_part_mem {α : Type u} (s : Array α) (m r p : ℕ)
    (hmr : m < r) (hrp : r ≤ p) (hp : p < s.size)
    (k : ℕ) (hkl : m + (p - r) + 1 ≤ k) (hku : k ≤ p) :
    ∃ (k₀ : ℕ) (hk₀ : m ≤ k₀ ∧ k₀ < r),
      (blockSwap s m r p (le_of_lt hmr) hrp hp).arr[k]'(by rw [blockSwap_size]; omega) =
        s[k₀]'(by omega) := by
  unfold blockSwap
  dsimp only
  split_ifs with h1 h2 h3
  · omega
  · have hrp_eq : r = p := by omega
    subst r
    by_cases hkp : k = p
    · subst k
      refine ⟨m, ⟨le_refl m, hmr⟩, ?_⟩
      simp
    · refine ⟨k, ⟨by omega, by omega⟩, ?_⟩
      simp [show k ≠ m by omega, hkp]
  · dsimp only
    have hget := blockSwapSr_get s m r p hmr hrp hp h3 k (by omega)
    have hnot1 : ¬ (m ≤ k ∧ k ≤ m + (p - r)) := by omega
    by_cases h2' : r ≤ k ∧ k < p
    · refine ⟨m + 1 + (k - r), ⟨by omega, by omega⟩, ?_⟩
      simpa [hnot1, h2'] using hget
    · by_cases hkp : k = p
      · subst k
        refine ⟨m, ⟨le_refl m, hmr⟩, ?_⟩
        simpa [hnot1] using hget
      · refine ⟨k, ⟨by omega, by omega⟩, ?_⟩
        simpa [hnot1, h2', hkp] using hget
  · dsimp only
    have hget := blockSwapSl_get s m p (r - m) (by omega) (by omega) hp k (by omega)
    have hcond : m ≤ k ∧ k ≤ p := ⟨by omega, hku⟩
    have hge : p - m + 1 ≤ k - m + (r - m) := by omega
    have hlt2 : k - m + (r - m) - (p - m + 1) < p - m + 1 := by omega
    have hmod : (k - m + (r - m)) % (p - m + 1) = k - m + (r - m) - (p - m + 1) := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    refine ⟨m + (k - m + (r - m) - (p - m + 1)), ⟨by omega, by omega⟩, ?_⟩
    simp only [hcond, and_self, ↓reduceIte] at hget
    rw [hget]
    congr 1
    rw [hmod]

/-- Move-count efficiency theorem (`main.tex:208, 228, 616`): `blockSwap` performs at most
`ll + lr` element moves (`2 * lr` when `lr ≤ ll` and `ll + lr` when `ll < lr`; when `lr = 1`
it performs `1` swap = `2` element moves). -/
theorem blockSwap_moves_le {α : Type u} (s : Array α) (m r p : ℕ)
    (hmr : m ≤ r) (hrp : r ≤ p) (hp : p < s.size) :
    let res := blockSwap s m r p hmr hrp hp
    res.blockSwaps + 2 * res.swaps ≤ (r - m) + (p - r + 1) := by
  unfold blockSwap
  dsimp only
  split_ifs <;> simp <;> omega

/-- Exact move count of `blockSwap` in the short-left regime (`0 < ll < lr`): `ll + lr`. -/
theorem blockSwap_moves_sl {α : Type u} (s : Array α) (m r p : ℕ)
    (hmr : m < r) (hrp : r ≤ p) (hp : p < s.size) (hsl : r - m < p - r + 1) :
    (blockSwap s m r p (le_of_lt hmr) hrp hp).blockSwaps = (r - m) + (p - r + 1) := by
  unfold blockSwap
  dsimp only
  have h1 : ¬ (r - m = 0) := by omega
  have h2 : ¬ (p - r = 0) := by omega
  have h3 : ¬ (p - r + 1 ≤ r - m) := by omega
  simp [h1, h2, h3]

/-- Exact move count of `blockSwap` in the short-right regime (`2 ≤ lr ≤ ll`): `2 * lr`. -/
theorem blockSwap_moves_sr {α : Type u} (s : Array α) (m r p : ℕ)
    (hmr : m < r) (hrp : r < p) (hp : p < s.size) (hsr : p - r + 1 ≤ r - m) :
    (blockSwap s m r p (le_of_lt hmr) (le_of_lt hrp) hp).blockSwaps = 2 * (p - r + 1) := by
  unfold blockSwap
  dsimp only
  have h1 : ¬ (r - m = 0) := by omega
  have h2 : ¬ (p - r = 0) := by omega
  simp [h1, h2, hsr]

/-- Unified `blockSwap` specification needed by `downwave`: preserves `PermRange` on `[m, p]`,
preserves sortedness of `[r, p]` after moving it to `[m, m + (p - r)]`, preserves the pivot at
`m + (p - r)`, and preserves any range bound on `[m, r - 1]` after moving it to
`[m + (p - r) + 1, p]`. -/
theorem blockSwap_spec {α : Type u} {rRel : α → α → Prop} (s : Array α) (m r p : ℕ)
    (hmr : m < r) (hrp : r ≤ p) (hp : p < s.size)
    (hsort : SortedRange rRel s r p)
    (hge : AllRelLeft rRel s m (r - 1) (s[p]'hp)) :
    let res := blockSwap s m r p (le_of_lt hmr) hrp hp
    let pivIdx := m + (p - r)
    PermRange s res.arr m p ∧
    res.arr[pivIdx]'(by rw [blockSwap_size]; omega) = s[p]'hp ∧
    SortedRange rRel res.arr m pivIdx ∧
    AllRelLeft rRel res.arr (pivIdx + 1) p (s[p]'hp) := by
  refine ⟨blockSwap_permRange .., ?_, ?_, ?_⟩
  · have h := blockSwap_left_part s m r p (le_of_lt hmr) hrp hp (m + (p - r)) (by omega) (le_refl _)
    rw [h]
    congr 1; omega
  · intro i j hi hij hj hi' hj'
    rw [blockSwap_left_part s m r p (le_of_lt hmr) hrp hp i hi (by omega),
      blockSwap_left_part s m r p (le_of_lt hmr) hrp hp j (by omega) hj]
    exact hsort (r + (i - m)) (r + (j - m)) (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro k hkl hku hk
    obtain ⟨k₀, ⟨hk₀m, hk₀r⟩, heq⟩ := blockSwap_right_part_mem s m r p hmr hrp hp k hkl hku
    rw [heq]
    exact hge k₀ hk₀m (by omega) (by omega)

/-- Exact entrywise formula for `(blockSwap s m r p).arr[k]` across all four regimes. -/
theorem blockSwap_get {α : Type u} (s : Array α) (m r p : ℕ)
    (hmr : m ≤ r) (hrp : r ≤ p) (hp : p < s.size) (k : ℕ) (hk : k < s.size) :
    (blockSwap s m r p hmr hrp hp).arr[k]'(by rw [blockSwap_size]; exact hk) =
      if r = m then
        s[k]'hk
      else if p = r then
        (s.swap m p (by omega) hp)[k]'(by rw [Array.size_swap]; exact hk)
      else if p - r + 1 ≤ r - m then
        if h₁ : m ≤ k ∧ k ≤ m + (p - r) then
          s[r + (k - m)]'(by omega)
        else if h₂ : r ≤ k ∧ k < p then
          s[m + 1 + (k - r)]'(by omega)
        else if h₃ : k = p then
          s[m]'(by omega)
        else
          s[k]'hk
      else
        if m ≤ k ∧ k ≤ p then
          s[m + ((k - m) + (r - m)) % (p - m + 1)]'(by
            have := Nat.mod_lt ((k - m) + (r - m)) (by omega : 0 < p - m + 1); omega)
        else
          s[k]'hk := by
  unfold blockSwap
  dsimp only
  split_ifs with h1 h2 h3
  · have hrm : r = m := by omega
    simp [hrm]
  · have hrm : r ≠ m := by omega
    have hpr : p = r := by omega
    simp [hrm, hpr]
  · have hrm : r ≠ m := by omega
    have hpr : p ≠ r := by omega
    simp only [hrm, hpr, ↓reduceIte]
    exact blockSwapSr_get s m r p (by omega) hrp hp h3 k hk
  · have hrm : r ≠ m := by omega
    have hpr : p ≠ r := by omega
    simp only [hrm, hpr, ↓reduceIte]
    exact blockSwapSl_get s m p (r - m) (by omega) (by omega) hp k hk

end Papers.arxiv_2505_13552
