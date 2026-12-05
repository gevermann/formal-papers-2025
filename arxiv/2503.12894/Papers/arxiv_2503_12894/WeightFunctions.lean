module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, Eitan
   Yaakobi, "Function-Correcting Codes for b-Symbol Read Channels", arXiv:2503.12894 (v1),
   https://arxiv.org/abs/2503.12894. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12894.FunctionBounds
public import Papers.arxiv_2503_12894.IrregularBounds
public import Papers.arxiv_2503_12894.IrregularAsymptotics
public import Papers.arxiv_2503_12894.WeightDistribution

/-!
# Function-Correcting $b$-Symbol Codes for $b$-Symbol Weight Functions (`arXiv:2503.12894v1`)

This module formalizes Section 6 of Anamika Singh, Abhay Kumar Singh, and Eitan Yaakobi,
*"Function-Correcting Codes for $b$-Symbol Read Channels"* (`arXiv:2503.12894v1`), inside
`namespace Papers.«arxiv-2503.12894»`.

## Main declarations

* `wtVal`, `wtPrefixWord`: canonical enumeration of the `k - b + 2` values `{0, b, ..., k}` of
  `wt_b` on `Fin k → F` and the corresponding prefix words `(a^i 0^{k-i})`.
* `lemma_6_1`: closed-form entries of `funcBSymbolDistMatrix₂ (wt_b) b t (wtVal b k)` and the
  upper bound `r_b^{wt_b}(k, t) ≤ N_b(B_{wt_b}^{(2)}(t, g_1, ..., g_{k-b+2}))`.
* `lemma_6_2`: closed-form entries of `bSymbolDistMatrix₁ (wt_b) b t (wtPrefixWord k a)` and the
  lower bound `N_b(B_{wt_b}^{(1)}(t, x_0, ..., x_{k-b+1})) ≤ r_b^{wt_b}(k, t)`.
* `example_6_1_B2`, `example_6_1_B1`, `example_6_1_B1_entry_0_4_discrepancy`: exact matrix
  evaluations for `q = 2, k = 6, b = 3, t = 3` (Example 6.1), including verification of the
  `(0, 4)` / `(4, 0)` entry `0` versus the paper's printed `1`.
* `corollary_6_1`: Plotkin lower bound
  `5 * q^b * (t - b + 2) * (t - b + 1) / (3 * (q^b - 1) * (t - b + 3)) ≤ r_b^{wt_b}(k, t)` for
  `b ≤ t + 2` and `t < k`, plus `corollary_6_1_denom_vanishes` showing the denominator `t - b + 3`
  vanishes at `(q, b, k, t) = (2, 6, 7, 3)` and `(2, 7, 8, 4)` (both satisfying `2 < b < k`,
  `t > ⌊(b - 1) / 2⌋`, and `k > t`).
* `corollary_6_2`: unconditional asymptotic upper bound on `r_b^{wt_b}(k, t)` for `2 ≤ q`,
  `1 ≤ b ≤ k`, `9 + b ≤ 2 * t`, and `k ≤ (2 * t - b + 1) ^ 2`.
* `lemma_6_3`: improved lower bound `2 * t - b + 1 ≤ r_b^{wt_b}(k, t)`.
* `weightFuncRedundancy`, `weightFuncEncoder`, `construction_6_1`: explicit `smod (2 * t + 1)`
  function-correcting $b$-symbol code construction for `wt_b`.
-/

public section

namespace Papers.arxiv_2503_12894

open Finset

/-! ### 1. Prefix Words and $b$-Symbol Weight Values (Section 6) -/

section WeightValues

/-- Enumeration of the `k - b + 2` possible $b$-symbol weights `{0, b, b + 1, ..., k}`:
`wtVal b k 0 = 0` and `wtVal b k (i + 1) = b + i`. -/
def wtVal (b k : ℕ) (i : Fin (k - b + 2)) : ℕ :=
  if i.1 = 0 then 0 else b + (i.1 - 1)

theorem wtVal_zero (b k : ℕ) : wtVal b k ⟨0, by omega⟩ = 0 := by
  simp [wtVal]

@[simp, grind =]
theorem wtVal_apply_zero (b k : ℕ) [NeZero (k - b + 2)] : wtVal b k 0 = 0 := by
  simp [wtVal]

@[simp, grind =]
theorem wtVal_pos (b k : ℕ) (i : Fin (k - b + 2)) (hi : 0 < i.1) :
    wtVal b k i = b + (i.1 - 1) := by
  simp [wtVal, Nat.ne_of_gt hi]

theorem wtVal_injective {b k : ℕ} (hb : 1 ≤ b) : Function.Injective (wtVal b k) := by
  intro i j hij
  dsimp [wtVal] at hij
  split_ifs at hij with hi hj hj
  · exact Fin.ext (by omega)
  · omega
  · omega
  · exact Fin.ext (by omega)

/-- Prefix word `(a^i 0^{k - i}) : Fin k → F` with `i` leading copies of `a` followed by zeros. -/
def wtPrefixWord (k : ℕ) {F : Type*} [Zero F] (a : F) (i : ℕ) : Fin k → F :=
  fun pos ↦ if pos.1 < i then a else 0

@[simp, grind =]
theorem wtPrefixWord_apply (k : ℕ) {F : Type*} [Zero F] (a : F) (i : ℕ) (pos : Fin k) :
    wtPrefixWord k a i pos = if pos.1 < i then a else 0 := by
  simp [wtPrefixWord]

/-- Distance between two prefix words `wtPrefixWord k a i` and `wtPrefixWord k a j` for
`i, j ≤ k - b + 1` (`1 ≤ b ≤ k`, `a ≠ 0`). -/
theorem bSymbolDist_wtPrefixWord {b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k)
    {F : Type*} [Zero F] [DecidableEq F] {a : F} (ha : a ≠ 0)
    {i j : ℕ} (hi : i ≤ k - b + 1) (hj : j ≤ k - b + 1) (hij : i ≠ j) :
    TauCeti.bSymbolDist b (wtPrefixWord k a i) (wtPrefixWord k a j) =
      (max i j - min i j) + b - 1 := by
  suffices hlt : ∀ u v : ℕ, u < v → v ≤ k - b + 1 →
      TauCeti.bSymbolDist b (wtPrefixWord k a u) (wtPrefixWord k a v) = v - u + b - 1 by
    rcases lt_or_gt_of_ne hij with h | h
    · rw [max_eq_right h.le, min_eq_left h.le]
      exact hlt i j h hj
    · rw [TauCeti.bSymbolDist_comm, max_eq_left h.le, min_eq_right h.le]
      exact hlt j i h hi
  intro u v huv hv
  have : NeZero k := ⟨by omega⟩
  let L := v - u + b - 1
  have hL_le : L ≤ k := by omega
  let base := u + k - (b - 1)
  let g : Fin L → Fin k := fun s ↦ ⟨(base + s.1) % k, Nat.mod_lt _ (by omega)⟩
  have hmod_inj : ∀ x y : ℕ, x < k → y < k → (base + x) % k = (base + y) % k → x = y := by
    intro x y hx hy heq
    have hdx := Nat.div_add_mod' (base + x) k
    have hdy := Nat.div_add_mod' (base + y) k
    by_cases hq : (base + x) / k = (base + y) / k
    · rw [hq, heq] at hdx; omega
    · rcases Nat.lt_or_gt_of_ne hq with hlt | hgt
      · have hm := Nat.mul_le_mul_right k hlt
        rw [Nat.succ_eq_add_one] at hm
        have he : ((base + x) / k + 1) * k = ((base + x) / k) * k + k :=
          (Nat.add_mul _ 1 k).trans (by simp)
        omega
      · have hm := Nat.mul_le_mul_right k hgt
        rw [Nat.succ_eq_add_one] at hm
        have he : ((base + y) / k + 1) * k = ((base + y) / k) * k + k :=
          (Nat.add_mul _ 1 k).trans (by simp)
        omega
  have hg_inj : Function.Injective g := fun s₁ s₂ h ↦
    Fin.ext (hmod_inj s₁.1 s₂.1 (lt_of_lt_of_le s₁.2 hL_le) (lt_of_lt_of_le s₂.2 hL_le)
      (by simpa [g] using congrArg Fin.val h))
  have hfilt_eq : (Finset.univ.filter fun idx : Fin k ↦
      TauCeti.bSymbolRead b k (wtPrefixWord k a u) idx ≠
        TauCeti.bSymbolRead b k (wtPrefixWord k a v) idx) =
      (Finset.univ : Finset (Fin L)).image g := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hne
      obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
      rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val,
        wtPrefixWord_apply, wtPrefixWord_apply] at hr
      let p := (idx.1 + r.1) % k
      have hp_range : u ≤ p ∧ p < v := by
        by_contra hnot
        have hiff : (p < u) ↔ (p < v) := by omega
        exact hr (by simp [p, hiff])
      have hp_lt_k : p < k := Nat.mod_lt _ (by omega)
      let s_val := (p - u) + (b - 1 - r.1)
      have hs_lt : s_val < L := by have := r.2; omega
      refine ⟨⟨s_val, hs_lt⟩, Fin.ext ?_⟩
      dsimp [g, base, s_val]
      by_cases hrp : r.1 ≤ p
      · have hsum : u + k - (b - 1) + (p - u + (b - 1 - r.1)) = k + (p - r.1) := by
          have := r.2; omega
        have hidx_eq : idx.1 = p - r.1 := by
          have hpr : (idx.1 + r.1) % k = p := rfl
          have h1 : idx.1 + r.1 < k := by
            by_contra hge
            have hmod : (idx.1 + r.1) % k = idx.1 + r.1 - k := by
              conv_lhs => rw [show idx.1 + r.1 = k + (idx.1 + r.1 - k) by omega]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := idx.2; have := r.2; omega)]
            omega
          rw [Nat.mod_eq_of_lt h1] at hpr
          omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), hidx_eq]
      · have hidx_eq : idx.1 = p + k - r.1 := by
          have hpr : (idx.1 + r.1) % k = p := rfl
          have h1 : k ≤ idx.1 + r.1 := by
            by_contra hlt
            rw [Nat.mod_eq_of_lt (by omega)] at hpr
            omega
          have hmod : (idx.1 + r.1) % k = idx.1 + r.1 - k := by
            conv_lhs => rw [show idx.1 + r.1 = k + (idx.1 + r.1 - k) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := idx.2; have := r.2; omega)]
          omega
        have hsum2 : u + k - (b - 1) + (p - u + (b - 1 - r.1)) = p + k - r.1 := by
          have := r.2; omega
        rw [hsum2, Nat.mod_eq_of_lt (by omega), hidx_eq]
    · rintro ⟨s, rfl⟩
      intro heq
      by_cases hsb : s.1 < b - 1
      · let r : Fin b := ⟨b - 1 - s.1, by omega⟩
        have hr := congrFun heq r
        rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val,
          wtPrefixWord_apply, wtPrefixWord_apply] at hr
        have hmod : ((g s).1 + r.1) % k = u := by
          dsimp [g]
          rw [Nat.mod_add_mod]
          have hsum : base + s.1 + r.1 = k + u := by dsimp [base, r]; omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod, lt_irrefl, ↓reduceIte, huv] at hr
        exact ha hr.symm
      · let r : Fin b := ⟨0, by omega⟩
        have hr := congrFun heq r
        rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val,
          wtPrefixWord_apply, wtPrefixWord_apply] at hr
        have hmod : ((g s).1 + r.1) % k = u + (s.1 - (b - 1)) := by
          dsimp [g, r]
          rw [Nat.mod_mod]
          have hsum : base + s.1 = k + (u + (s.1 - (b - 1))) := by dsimp [base]; omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := s.2; omega)]
        have hlt_v : u + (s.1 - (b - 1)) < v := by have := s.2; omega
        have hnot_u : ¬ u + (s.1 - (b - 1)) < u := by omega
        simp only [hmod, hnot_u, hlt_v, ↓reduceIte] at hr
        exact ha hr.symm
  rw [TauCeti.bSymbolDist_def, hammingDist, hfilt_eq, Finset.card_image_of_injective _ hg_inj,
    Finset.card_univ, Fintype.card_fin]

/-- Exact $b$-symbol weight of `wtPrefixWord k a i`: `0` when `i = 0`, and `b + (i - 1)` when
`1 ≤ i ≤ k - b + 1`. -/
theorem bSymbolWeight_wtPrefixWord {b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k)
    {F : Type*} [Zero F] [DecidableEq F] {a : F} (ha : a ≠ 0)
    {i : ℕ} (hi : i ≤ k - b + 1) :
    TauCeti.bSymbolWeight b (wtPrefixWord k a i) = if i = 0 then 0 else b + (i - 1) := by
  by_cases hi0 : i = 0
  · subst hi0
    have hzero : wtPrefixWord k a 0 = (0 : Fin k → F) := by ext pos; simp [wtPrefixWord]
    rw [hzero]
    simp [TauCeti.bSymbolWeight_def, hammingNorm]
  · simp only [hi0, ↓reduceIte]
    have hzero : wtPrefixWord k a 0 = (0 : Fin k → F) := by ext pos; simp [wtPrefixWord]
    have hdist : TauCeti.bSymbolWeight b (wtPrefixWord k a i) =
        TauCeti.bSymbolDist b (wtPrefixWord k a 0) (wtPrefixWord k a i) := by
      rw [hzero, TauCeti.bSymbolDist_comm]
      exact (TauCeti.bSymbolDist_zero_right b (wtPrefixWord k a i)).symm
    rw [hdist, bSymbolDist_wtPrefixWord hb hbk ha (Nat.zero_le _) hi (Ne.symm hi0)]
    simp only [Nat.max_eq_right (Nat.zero_le i), Nat.min_eq_left (Nat.zero_le i), Nat.sub_zero]
    omega

/-- Range of `TauCeti.bSymbolWeight b` on `Fin k → F` (`1 ≤ b ≤ k`, `Nontrivial F`) is
precisely `Set.range (wtVal b k)`. -/
theorem range_bSymbolWeight_eq {b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k)
    {F : Type*} [Zero F] [DecidableEq F] (hF : Nontrivial F) :
    Set.range (TauCeti.bSymbolWeight (α := F) (n := k) b) = Set.range (wtVal b k) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : F)
  ext w
  simp only [Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx0 : x = 0
    · subst hx0
      refine ⟨⟨0, by omega⟩, ?_⟩
      simp [wtVal, TauCeti.bSymbolWeight_def, hammingNorm]
    · have hge_b : b ≤ TauCeti.bSymbolWeight b x := by
        have hpos : 0 < hammingDist x 0 := hammingDist_pos.mpr hx0
        rcases lemma_2_1 hb hbk x 0 with ⟨h1, h2, -⟩
        rw [TauCeti.bSymbolDist_zero_right] at h1 h2
        by_cases hle : hammingDist x 0 ≤ k - (b - 1)
        · have := (h1 hpos hle).1; omega
        · have := h2 (by omega); omega
      have hle_k : TauCeti.bSymbolWeight b x ≤ k := by
        rw [← TauCeti.bSymbolDist_zero_right]
        exact TauCeti.bSymbolDist_le b x 0
      refine ⟨⟨TauCeti.bSymbolWeight b x - b + 1, by omega⟩, ?_⟩
      rw [wtVal_pos b k _ (by dsimp; omega)]
      dsimp; omega
  · rintro ⟨i, rfl⟩
    refine ⟨wtPrefixWord k a i.1, ?_⟩
    rw [bSymbolWeight_wtPrefixWord hb hbk ha (by have := i.2; omega)]
    rfl

end WeightValues

/-! ### 2. Distance Matrix Lemmas & Example 6.1 (Lemmas 6.1–6.2, Example 6.1) -/

section WeightDistanceMatrices

/-- Exact fiber $b$-symbol distance `d_b^{wt_b}(wtVal b k i, wtVal b k j)` between distinct
weights (`1 ≤ b ≤ k`, `Nontrivial F`). -/
theorem funcValBSymbolDist_bSymbolWeight {b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k)
    {F : Type*} [Zero F] [DecidableEq F] (hF : Nontrivial F)
    (i j : Fin (k - b + 2)) (hij : i ≠ j) :
    funcValBSymbolDist (TauCeti.bSymbolWeight (α := F) (n := k) b) b (wtVal b k i) (wtVal b k j) =
      if i.1 = 0 ∨ j.1 = 0 then b + max i.1 j.1 - 1
      else if max i.1 j.1 - min i.1 j.1 < b then b
      else max i.1 j.1 - min i.1 j.1 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : F)
  have hmem (m : Fin (k - b + 2)) :
      wtVal b k m ∈ Set.range (TauCeti.bSymbolWeight (α := F) (n := k) b) := by
    rw [range_bSymbolWeight_eq hb hbk hF]; exact ⟨m, rfl⟩
  have hwt_tri (x y : Fin k → F) :
      TauCeti.bSymbolWeight b x ≤ TauCeti.bSymbolWeight b y + TauCeti.bSymbolDist b x y := by
    rw [← TauCeti.bSymbolDist_zero_right b x, ← TauCeti.bSymbolDist_zero_right b y]
    exact (TauCeti.bSymbolDist_triangle b x y 0).trans (by rw [add_comm])
  have hdb_ge_b (x y : Fin k → F) (hxy : x ≠ y) : b ≤ TauCeti.bSymbolDist b x y := by
    have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hxy
    rcases lemma_2_1 hb hbk x y with ⟨h1, h2, -⟩
    by_cases hle : hammingDist x y ≤ k - (b - 1)
    · have := (h1 hpos hle).1; omega
    · have := h2 (by omega); omega
  -- Case 1: one of `i, j` is `0`.
  by_cases hz : i.1 = 0 ∨ j.1 = 0
  · simp only [hz, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · have hle := funcValBSymbolDist_le (TauCeti.bSymbolWeight (α := F) (n := k) b) b
        (x₁ := wtPrefixWord k a i.1) (x₂ := wtPrefixWord k a j.1)
      have hwi : TauCeti.bSymbolWeight b (wtPrefixWord k a i.1) = wtVal b k i :=
        bSymbolWeight_wtPrefixWord hb hbk ha (by have := i.2; omega)
      have hwj : TauCeti.bSymbolWeight b (wtPrefixWord k a j.1) = wtVal b k j :=
        bSymbolWeight_wtPrefixWord hb hbk ha (by have := j.2; omega)
      rw [hwi, hwj] at hle
      refine hle.trans ?_
      rw [bSymbolDist_wtPrefixWord hb hbk ha (by have := i.2; omega) (by have := j.2; omega)
        (fun h ↦ hij (Fin.ext h))]
      rcases hz with hi0 | hj0
      · rw [hi0, Nat.min_eq_left (Nat.zero_le _), Nat.sub_zero]; omega
      · rw [hj0, Nat.min_eq_right (Nat.zero_le _), Nat.sub_zero]; omega
    · obtain ⟨x₁, x₂, hx₁, hx₂, hd⟩ := exists_eq_funcValBSymbolDist
        (TauCeti.bSymbolWeight (α := F) (n := k) b) b (hmem i) (hmem j)
      rw [← hd]
      rcases hz with hi0 | hj0
      · have hjpos : 0 < j.1 := by
          have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega
        have hx1_zero : x₁ = 0 := by
          have hw0 : TauCeti.bSymbolWeight b x₁ = 0 := by rw [hx₁]; simp [wtVal, hi0]
          exact (TauCeti.bSymbolDist_eq_zero_iff hb).mp
            (by rwa [TauCeti.bSymbolDist_zero_right])
        subst hx1_zero
        rw [TauCeti.bSymbolDist_comm, TauCeti.bSymbolDist_zero_right, hx₂, wtVal_pos b k j hjpos,
          hi0, Nat.max_eq_right (Nat.zero_le _)]
        omega
      · have hipos : 0 < i.1 := by
          have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega
        have hx2_zero : x₂ = 0 := by
          have hw0 : TauCeti.bSymbolWeight b x₂ = 0 := by rw [hx₂]; simp [wtVal, hj0]
          exact (TauCeti.bSymbolDist_eq_zero_iff hb).mp
            (by rwa [TauCeti.bSymbolDist_zero_right])
        subst hx2_zero
        rw [TauCeti.bSymbolDist_zero_right, hx₁, wtVal_pos b k i hipos,
          hj0, Nat.max_eq_left (Nat.zero_le _)]
        omega
  · -- Case 2: both `i.1 > 0` and `j.1 > 0`.
    simp only [hz, ↓reduceIte]
    push Not at hz
    have hipos : 0 < i.1 := Nat.pos_of_ne_zero hz.1
    have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hz.2
    have hval_ne : wtVal b k i ≠ wtVal b k j := fun h ↦ hij (wtVal_injective hb h)
    have hlower : ∀ d : ℕ, d = funcValBSymbolDist (TauCeti.bSymbolWeight (α := F) (n := k) b) b
        (wtVal b k i) (wtVal b k j) →
        max b (max i.1 j.1 - min i.1 j.1) ≤ d := by
      intro d hd_eq
      obtain ⟨x₁, x₂, hx₁, hx₂, hd⟩ := exists_eq_funcValBSymbolDist
        (TauCeti.bSymbolWeight (α := F) (n := k) b) b (hmem i) (hmem j)
      rw [← hd_eq] at hd
      rw [← hd]
      have hxne : x₁ ≠ x₂ := fun h ↦ hval_ne (by rw [← hx₁, ← hx₂, h])
      have hge1 : b ≤ TauCeti.bSymbolDist b x₁ x₂ := hdb_ge_b x₁ x₂ hxne
      have ht1 := hwt_tri x₁ x₂
      have ht2 := hwt_tri x₂ x₁
      rw [TauCeti.bSymbolDist_comm b x₂ x₁] at ht2
      rw [hx₁, hx₂, wtVal_pos b k i hipos, wtVal_pos b k j hjpos] at ht1 ht2
      omega
    -- Construct witness pair `(x₁, x₂)` achieving `max b |i - j|`.
    suffices hupper : funcValBSymbolDist (TauCeti.bSymbolWeight (α := F) (n := k) b) b
        (wtVal b k i) (wtVal b k j) ≤ max b (max i.1 j.1 - min i.1 j.1) by
      have hlow := hlower _ rfl
      split_ifs with hlt <;> omega
    -- WLOG `i.1 < j.1` by symmetry of `funcValBSymbolDist`.
    suffices hsym : ∀ u v : Fin (k - b + 2), 0 < u.1 → u.1 < v.1 →
        funcValBSymbolDist (TauCeti.bSymbolWeight (α := F) (n := k) b) b
          (wtVal b k u) (wtVal b k v) ≤ max b (v.1 - u.1) by
      rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with h | h
      · rw [Nat.max_eq_right h.le, Nat.min_eq_left h.le]
        exact hsym i j hipos h
      · have hcomm : funcValBSymbolDist (TauCeti.bSymbolWeight (α := F) (n := k) b) b
            (wtVal b k i) (wtVal b k j) =
          funcValBSymbolDist (TauCeti.bSymbolWeight (α := F) (n := k) b) b
            (wtVal b k j) (wtVal b k i) := by
          refine le_antisymm ?_ ?_
          · obtain ⟨x₁, x₂, h1, h2, hd⟩ := exists_eq_funcValBSymbolDist
              (TauCeti.bSymbolWeight (α := F) (n := k) b) b (hmem j) (hmem i)
            rw [← hd, TauCeti.bSymbolDist_comm, ← h1, ← h2]
            exact funcValBSymbolDist_le _ b
          · obtain ⟨x₁, x₂, h1, h2, hd⟩ := exists_eq_funcValBSymbolDist
              (TauCeti.bSymbolWeight (α := F) (n := k) b) b (hmem i) (hmem j)
            rw [← hd, TauCeti.bSymbolDist_comm, ← h1, ← h2]
            exact funcValBSymbolDist_le _ b
        rw [hcomm, Nat.max_eq_left h.le, Nat.min_eq_right h.le]
        exact hsym j i hjpos h
    intro u v hup huv
    by_cases hgap : v.1 - u.1 < b
    · -- `0 < v - u < b`: adding a single nonzero coordinate at `v - 1` keeps `d_H = 1`,
      -- giving `d_b(x₁, x₂) = b` while increasing the $b$-symbol weight from `b + u - 1`
      -- to `b + v - 1`.
      let x₁ : Fin k → F := wtPrefixWord k a u.1
      let x₂ : Fin k → F := fun pos ↦ if pos.1 < u.1 ∨ pos.1 = v.1 - 1 then a else 0
      have hw1 : TauCeti.bSymbolWeight b x₁ = wtVal b k u := by
        rw [bSymbolWeight_wtPrefixWord hb hbk ha (by have := u.2; omega)]
        simp only [show u.1 ≠ 0 by omega, ↓reduceIte, wtVal_pos b k u hup]
      have hw2 : TauCeti.bSymbolWeight b x₂ = wtVal b k v := by
        have hsupp : (Finset.univ.filter fun idx : Fin k ↦
            TauCeti.bSymbolRead b k x₂ idx ≠ 0) =
            (Finset.univ.filter fun idx : Fin k ↦
              TauCeti.bSymbolRead b k (wtPrefixWord k a v.1) idx ≠ 0) := by
          have : NeZero k := ⟨by omega⟩
          ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
          refine not_congr ⟨fun h2 ↦ funext fun r ↦ ?_, fun hv ↦ funext fun r ↦ ?_⟩
          · rw [TauCeti.bSymbolRead_apply_val, Pi.zero_apply, wtPrefixWord_apply]
            split_ifs with hp
            · exfalso
              have h2r : ∀ r' : Fin b, x₂ ⟨(idx.1 + r'.1) % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
                intro r'
                have h' := congrFun h2 r'
                rwa [TauCeti.bSymbolRead_apply_val, Pi.zero_apply] at h'
              let p := (idx.1 + r.1) % k
              by_cases hpu : p < u.1
              · have := h2r r
                dsimp [x₂] at this
                simp only [show (idx.1 + r.1) % k < u.1 from hpu, true_or, ↓reduceIte] at this
                exact ha this
              · by_cases hleft : p - (u.1 - 1) ≤ r.1
                · let r' : Fin b := ⟨r.1 - (p - (u.1 - 1)), by omega⟩
                  have h' := h2r r'
                  have hmod : (idx.1 + r'.1) % k = u.1 - 1 := by
                    have hpr : (idx.1 + r.1) % k = p := rfl
                    have hp_lt : p < k := by have := v.2; omega
                    have hsum : idx.1 + r'.1 + (p - (u.1 - 1)) = idx.1 + r.1 := by
                      dsimp [r']; omega
                    have hmod1 : ((idx.1 + r'.1) % k + (p - (u.1 - 1))) % k = p := by
                      rw [Nat.mod_add_mod, hsum, hpr]
                    have hlt1 : (idx.1 + r'.1) % k < k := Nat.mod_lt _ (by omega)
                    by_cases hwrap : (idx.1 + r'.1) % k + (p - (u.1 - 1)) < k
                    · rw [Nat.mod_eq_of_lt hwrap] at hmod1; omega
                    · have hsub : ((idx.1 + r'.1) % k + (p - (u.1 - 1))) % k =
                          (idx.1 + r'.1) % k + (p - (u.1 - 1)) - k := by
                        conv_lhs =>
                          rw [show (idx.1 + r'.1) % k + (p - (u.1 - 1)) =
                            k + ((idx.1 + r'.1) % k + (p - (u.1 - 1)) - k) by omega]
                        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                      omega
                  dsimp [x₂] at h'
                  have hlt_u : (idx.1 + r'.1) % k < u.1 := by rw [hmod]; omega
                  simp only [hlt_u, true_or, ↓reduceIte] at h'
                  exact ha h'
                · let r' : Fin b := ⟨r.1 + (v.1 - 1 - p), by omega⟩
                  have h' := h2r r'
                  have hmod : (idx.1 + r'.1) % k = v.1 - 1 := by
                    have hpr : (idx.1 + r.1) % k = p := rfl
                    have hsum : idx.1 + r'.1 = (idx.1 + r.1) + (v.1 - 1 - p) := by
                      dsimp [r']; omega
                    have hp_v : p < v.1 := hp
                    rw [hsum, ← Nat.mod_add_mod, hpr,
                      show p + (v.1 - 1 - p) = v.1 - 1 by omega,
                      Nat.mod_eq_of_lt (by have := v.2; omega)]
                  dsimp [x₂] at h'
                  simp only [hmod, or_true, ↓reduceIte] at h'
                  exact ha h'
            · rfl
          · have hr := congrFun hv r
            rw [TauCeti.bSymbolRead_apply_val, Pi.zero_apply, wtPrefixWord_apply] at hr
            rw [TauCeti.bSymbolRead_apply_val, Pi.zero_apply]
            dsimp [x₂]
            split_ifs with hcond
            · exfalso
              have hltv : (idx.1 + r.1) % k < v.1 := by omega
              simp only [hltv, ↓reduceIte] at hr
              exact ha hr
            · rfl
        have hwt_eq : TauCeti.bSymbolWeight b x₂ =
            TauCeti.bSymbolWeight b (wtPrefixWord k a v.1) := by
          simp only [TauCeti.bSymbolWeight_def, hammingNorm, hsupp]
        rw [hwt_eq, bSymbolWeight_wtPrefixWord hb hbk ha (by have := v.2; omega)]
        simp only [show v.1 ≠ 0 by omega, ↓reduceIte, wtVal_pos b k v (by omega)]
      have hdist_le : TauCeti.bSymbolDist b x₁ x₂ ≤ b := by
        have hham : hammingDist x₁ x₂ ≤ 1 := by
          have hsub : (Finset.univ.filter fun pos : Fin k ↦ x₁ pos ≠ x₂ pos) ⊆
              {⟨v.1 - 1, by have := v.2; omega⟩} := by
            intro pos hpos
            have hne := (Finset.mem_filter.mp hpos).2
            rw [Finset.mem_singleton]
            by_contra hne_pos
            have hv_ne : pos.1 ≠ v.1 - 1 := fun h ↦ hne_pos (Fin.ext h)
            exact hne (by simp [x₁, x₂, hv_ne])
          exact (Finset.card_le_card hsub).trans (by simp)
        rcases eq_or_lt_of_le (Nat.zero_le (hammingDist x₁ x₂)) with h0 | hpos
        · have hxy : x₁ = x₂ := hammingDist_eq_zero.mp h0.symm
          rw [hxy, TauCeti.bSymbolDist_self]; exact Nat.zero_le b
        · have hham1 : hammingDist x₁ x₂ = 1 := by omega
          rcases lemma_2_1 hb hbk x₁ x₂ with ⟨h1, -, -⟩
          have hle_b := (h1 hpos (by omega)).2
          rw [hham1, mul_one] at hle_b
          exact hle_b
      have hle := funcValBSymbolDist_le (TauCeti.bSymbolWeight (α := F) (n := k) b) b
        (x₁ := x₁) (x₂ := x₂)
      rw [hw1, hw2] at hle
      exact hle.trans (hdist_le.trans (le_max_left _ _))
    · -- `v - u ≥ b`: `x₁` supported on `[0, u)` and `x₂` supported on `[0, u) ∪ [u + b - 1, v)`
      -- achieve `wt_b(x₁) = b + u - 1`, `wt_b(x₂) = b + v - 1`, and `d_b(x₁, x₂) ≤ v - u`.
      let x₁ : Fin k → F := wtPrefixWord k a u.1
      let x₂ : Fin k → F := fun pos ↦
        if pos.1 < u.1 ∨ (u.1 + b - 1 ≤ pos.1 ∧ pos.1 < v.1) then a else 0
      have hw1 : TauCeti.bSymbolWeight b x₁ = wtVal b k u := by
        rw [bSymbolWeight_wtPrefixWord hb hbk ha (by have := u.2; omega)]
        simp only [show u.1 ≠ 0 by omega, ↓reduceIte, wtVal_pos b k u hup]
      have hw2 : TauCeti.bSymbolWeight b x₂ = wtVal b k v := by
        have : NeZero k := ⟨by omega⟩
        have hsupp : (Finset.univ.filter fun idx : Fin k ↦
            TauCeti.bSymbolRead b k x₂ idx ≠ 0) =
            (Finset.univ.filter fun idx : Fin k ↦
              TauCeti.bSymbolRead b k (wtPrefixWord k a v.1) idx ≠ 0) := by
          ext idx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
          refine not_congr ⟨fun h2 ↦ funext fun r ↦ ?_, fun hv ↦ funext fun r ↦ ?_⟩
          · rw [TauCeti.bSymbolRead_apply_val, Pi.zero_apply, wtPrefixWord_apply]
            split_ifs with hp
            · exfalso
              have h2r : ∀ r' : Fin b, x₂ ⟨(idx.1 + r'.1) % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
                intro r'
                have h' := congrFun h2 r'
                rwa [TauCeti.bSymbolRead_apply_val, Pi.zero_apply] at h'
              let p := (idx.1 + r.1) % k
              by_cases hcond : p < u.1 ∨ (u.1 + b - 1 ≤ p ∧ p < v.1)
              · have := h2r r
                dsimp [x₂] at this
                simp only [show (idx.1 + r.1) % k < u.1 ∨
                  (u.1 + b - 1 ≤ (idx.1 + r.1) % k ∧ (idx.1 + r.1) % k < v.1) from hcond,
                  ↓reduceIte] at this
                exact ha this
              · -- `u ≤ p < u + b - 1`: either `u - 1` or `u + b - 1` lies in the window.
                have hp_lt_ub : p < u.1 + b - 1 := by
                  have hp_v : p < v.1 := hp
                  push Not at hcond
                  have := hcond.2
                  omega
                by_cases hleft : p - (u.1 - 1) ≤ r.1
                · let r' : Fin b := ⟨r.1 - (p - (u.1 - 1)), by omega⟩
                  have h' := h2r r'
                  have hmod : (idx.1 + r'.1) % k = u.1 - 1 := by
                    have hpr : (idx.1 + r.1) % k = p := rfl
                    have hp_lt : p < k := by have := v.2; omega
                    have hsum : idx.1 + r'.1 + (p - (u.1 - 1)) = idx.1 + r.1 := by
                      dsimp [r']; omega
                    have hmod1 : ((idx.1 + r'.1) % k + (p - (u.1 - 1))) % k = p := by
                      rw [Nat.mod_add_mod, hsum, hpr]
                    have hlt1 : (idx.1 + r'.1) % k < k := Nat.mod_lt _ (by omega)
                    by_cases hwrap : (idx.1 + r'.1) % k + (p - (u.1 - 1)) < k
                    · rw [Nat.mod_eq_of_lt hwrap] at hmod1; omega
                    · have hsub : ((idx.1 + r'.1) % k + (p - (u.1 - 1))) % k =
                          (idx.1 + r'.1) % k + (p - (u.1 - 1)) - k := by
                        conv_lhs =>
                          rw [show (idx.1 + r'.1) % k + (p - (u.1 - 1)) =
                            k + ((idx.1 + r'.1) % k + (p - (u.1 - 1)) - k) by omega]
                        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                      omega
                  dsimp [x₂] at h'
                  have hlt_u : ((idx.1 + r'.1) % k) < u.1 := by rw [hmod]; omega
                  simp only [hlt_u, true_or, ↓reduceIte] at h'
                  exact ha h'
                · let r' : Fin b := ⟨r.1 + (u.1 + b - 1 - p), by omega⟩
                  have h' := h2r r'
                  have hmod : (idx.1 + r'.1) % k = u.1 + b - 1 := by
                    have hpr : (idx.1 + r.1) % k = p := rfl
                    have hsum : idx.1 + r'.1 = (idx.1 + r.1) + (u.1 + b - 1 - p) := by
                      dsimp [r']; omega
                    rw [hsum, ← Nat.mod_add_mod, hpr,
                      show p + (u.1 + b - 1 - p) = u.1 + b - 1 by omega,
                      Nat.mod_eq_of_lt (by have := v.2; omega)]
                  dsimp [x₂] at h'
                  have hcond2 : ((idx.1 + r'.1) % k) < u.1 ∨
                      (u.1 + b - 1 ≤ (idx.1 + r'.1) % k ∧ (idx.1 + r'.1) % k < v.1) :=
                    Or.inr (by rw [hmod]; omega)
                  simp only [hcond2, ↓reduceIte] at h'
                  exact ha h'
            · rfl
          · have hr := congrFun hv r
            rw [TauCeti.bSymbolRead_apply_val, Pi.zero_apply, wtPrefixWord_apply] at hr
            rw [TauCeti.bSymbolRead_apply_val, Pi.zero_apply]
            dsimp [x₂]
            split_ifs with hcond
            · exfalso
              have hltv : (idx.1 + r.1) % k < v.1 := by omega
              simp only [hltv, ↓reduceIte] at hr
              exact ha hr
            · rfl
        have hwt_eq : TauCeti.bSymbolWeight b x₂ =
            TauCeti.bSymbolWeight b (wtPrefixWord k a v.1) := by
          simp only [TauCeti.bSymbolWeight_def, hammingNorm, hsupp]
        rw [hwt_eq, bSymbolWeight_wtPrefixWord hb hbk ha (by have := v.2; omega)]
        simp only [show v.1 ≠ 0 by omega, ↓reduceIte, wtVal_pos b k v (by omega)]
      have hdist_le : TauCeti.bSymbolDist b x₁ x₂ ≤ v.1 - u.1 := by
        have : NeZero k := ⟨by omega⟩
        rw [TauCeti.bSymbolDist_def, hammingDist]
        -- Only windows `idx ∈ [u, v)` can intersect `[u + b - 1, v)`.
        let S : Finset (Fin k) := (Finset.univ : Finset (Fin (v.1 - u.1))).image
          fun s ↦ ⟨u.1 + s.1, by have := v.2; omega⟩
        have hsub : (Finset.univ.filter fun idx : Fin k ↦
            TauCeti.bSymbolRead b k x₁ idx ≠ TauCeti.bSymbolRead b k x₂ idx) ⊆ S := by
          intro idx hidx
          obtain ⟨r, hr⟩ := Function.ne_iff.mp (Finset.mem_filter.mp hidx).2
          rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val] at hr
          let p := (idx.1 + r.1) % k
          have hp_in : u.1 + b - 1 ≤ p ∧ p < v.1 := by
            by_contra hnot
            apply hr
            dsimp only [x₁, x₂, wtPrefixWord]
            change (if p < u.1 then a else 0) =
              if p < u.1 ∨ u.1 + b - 1 ≤ p ∧ p < v.1 then a else 0
            by_cases hpu : p < u.1
            · simp only [hpu, true_or, ↓reduceIte]
            · simp only [hpu, hnot, or_self, ↓reduceIte]
          have hno_wrap : idx.1 + r.1 < k := by
            by_contra hge
            have hmod : (idx.1 + r.1) % k = idx.1 + r.1 - k := by
              conv_lhs => rw [show idx.1 + r.1 = k + (idx.1 + r.1 - k) by omega]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := idx.2; have := r.2; omega)]
            have : p < b - 1 := by have := idx.2; have := r.2; omega
            omega
          have hp_eq : p = idx.1 + r.1 := Nat.mod_eq_of_lt hno_wrap
          have hidx_range : u.1 ≤ idx.1 ∧ idx.1 < v.1 := by have := r.2; omega
          exact Finset.mem_image.mpr ⟨⟨idx.1 - u.1, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp; omega)⟩
        calc (Finset.univ.filter fun idx : Fin k ↦
              TauCeti.bSymbolRead b k x₁ idx ≠ TauCeti.bSymbolRead b k x₂ idx).card
            ≤ S.card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin (v.1 - u.1))).card := Finset.card_image_le
          _ = v.1 - u.1 := by simp
      have hle := funcValBSymbolDist_le (TauCeti.bSymbolWeight (α := F) (n := k) b) b
        (x₁ := x₁) (x₂ := x₂)
      rw [hw1, hw2] at hle
      exact hle.trans (hdist_le.trans (le_max_right _ _))

/-- **Section 6, Lemma 6.1 (`\label{Lemma 6.1}`)**: Upper bound on optimal redundancy of the
$b$-symbol weight function `wt_b` via the function $b$-distance matrix
`B_{wt_b}^{(2)}(t, g_1, ..., g_{k-b+2})`, together with its closed-form entries. -/
theorem lemma_6_1 {F : Type*} [Finite F] [Zero F] [DecidableEq F] (hF : Nontrivial F)
    {b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) (t : ℕ) :
    optimalBSymbolFCCRedundancy (TauCeti.bSymbolWeight (α := F) (n := k) b) b t ≤
      minIrregularBSymbolLength F b
        (funcBSymbolDistMatrix₂ (TauCeti.bSymbolWeight (α := F) (n := k) b) b t (wtVal b k)) ∧
    ∀ i j : Fin (k - b + 2),
      funcBSymbolDistMatrix₂ (TauCeti.bSymbolWeight (α := F) (n := k) b) b t (wtVal b k) i j =
        if i = j then 0
        else if i.1 = 0 ∨ j.1 = 0 then (2 * t + 1) - max i.1 j.1
        else if max i.1 j.1 - min i.1 j.1 < b then 2 * t
        else (2 * t + b) - (max i.1 j.1 - min i.1 j.1) := by
  refine ⟨?_, ?_⟩
  · exact theorem_3_5 hF hb hbk (TauCeti.bSymbolWeight (α := F) (n := k) b) t (wtVal b k)
      (wtVal_injective hb) (range_bSymbolWeight_eq hb hbk hF).subset
  · intro i j
    rw [funcBSymbolDistMatrix₂_apply]
    split_ifs with hij hz hlt
    · rfl
    · rw [funcValBSymbolDist_bSymbolWeight hb hbk hF i j hij]
      simp only [hz, ↓reduceIte]
      have hmax_pos : 1 ≤ max i.1 j.1 := by
        have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        omega
      omega
    · rw [funcValBSymbolDist_bSymbolWeight hb hbk hF i j hij]
      simp only [hz, hlt, ↓reduceIte]
      omega
    · rw [funcValBSymbolDist_bSymbolWeight hb hbk hF i j hij]
      simp only [hz, hlt, ↓reduceIte]

/-- **Section 6, Lemma 6.2 (`\label{Lemma 6.2}`)**: Lower bound on optimal redundancy of `wt_b`
using the `k - b + 2` prefix words `x_i = (a^i 0^{k-i})`, together with the closed-form entries
`[B_{wt_b}^{(1)}(t, x_0, ..., x_{k-b+1})]_{ij} = [2t - 2b + 3 - |i - j|]^+` for `i ≠ j`. -/
theorem lemma_6_2 {F : Type*} [Finite F] [Zero F] [DecidableEq F] (hF : Nontrivial F)
    {b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) (t : ℕ) {a : F} (ha : a ≠ 0) :
    let x : Fin (k - b + 2) → Fin k → F := fun i ↦ wtPrefixWord k a i.1
    minIrregularBSymbolLength F b
        (bSymbolDistMatrix₁ (TauCeti.bSymbolWeight (α := F) (n := k) b) b t x) ≤
      optimalBSymbolFCCRedundancy (TauCeti.bSymbolWeight (α := F) (n := k) b) b t ∧
    ∀ i j : Fin (k - b + 2),
      bSymbolDistMatrix₁ (TauCeti.bSymbolWeight (α := F) (n := k) b) b t x i j =
        if i = j then 0
        else (2 * t + 3) - 2 * b - (max i.1 j.1 - min i.1 j.1) := by
  intro x
  have hwt (i : Fin (k - b + 2)) : TauCeti.bSymbolWeight b (x i) = wtVal b k i :=
    bSymbolWeight_wtPrefixWord hb hbk ha (by have := i.2; omega)
  have hx_inj : Function.Injective x := fun i j h ↦
    wtVal_injective hb (by rw [← hwt i, ← hwt j, h])
  refine ⟨corollary_3_3_part1 hF hb hbk _ t x hx_inj, fun i j ↦ ?_⟩
  rw [bSymbolDistMatrix₁_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne_wt : TauCeti.bSymbolWeight b (x i) ≠ TauCeti.bSymbolWeight b (x j) := by
      rw [hwt i, hwt j]; exact fun h ↦ hij (wtVal_injective hb h)
    simp only [hne_wt, hij, ↓reduceIte]
    have hd : TauCeti.bSymbolDist b (x i) (x j) = (max i.1 j.1 - min i.1 j.1) + b - 1 :=
      bSymbolDist_wtPrefixWord hb hbk ha (by have := i.2; omega) (by have := j.2; omega)
        (fun h ↦ hij (Fin.ext h))
    rw [hd]
    omega

/-- **Section 6, Example 6.1 (Part 1)**: Exact `5 × 5` matrix `B_{wt_3}^{(2)}(3, g_1, ..., g_5)`
for `q = 2, k = 6, b = 3, t = 3`. -/
theorem example_6_1_B2 :
    funcBSymbolDistMatrix₂ (TauCeti.bSymbolWeight (α := ZMod 2) (n := 6) 3) 3 3 (wtVal 3 6) =
      Matrix.of ![![0, 6, 5, 4, 3],
                  ![6, 0, 6, 6, 6],
                  ![5, 6, 0, 6, 6],
                  ![4, 6, 6, 0, 6],
                  ![3, 6, 6, 6, 0]] := by
  have hnt : Nontrivial (ZMod 2) := inferInstance
  have h61 := (lemma_6_1 (F := ZMod 2) hnt (b := 3) (k := 6) (by decide) (by decide) 3).2
  ext i j
  rw [h61 i j]
  fin_cases i <;> fin_cases j <;> decide

/-- **Section 6, Example 6.1 (Part 2)**: Exact `5 × 5` matrix `B_{wt_3}^{(1)}(3, x_0, ..., x_4)`
for `q = 2, k = 6, b = 3, t = 3` (note that the `(0, 4)` and `(4, 0)` entries are
`[2*3 - 2*3 + 3 - 4]^+ = 0`, correcting the printed `1` in `arXiv:2503.12894v1`). -/
theorem example_6_1_B1 :
    bSymbolDistMatrix₁ (TauCeti.bSymbolWeight (α := ZMod 2) (n := 6) 3) 3 3
        (fun i : Fin 5 ↦ wtPrefixWord 6 (1 : ZMod 2) i.1) =
      Matrix.of ![![0, 2, 1, 0, 0],
                  ![2, 0, 2, 1, 0],
                  ![1, 2, 0, 2, 1],
                  ![0, 1, 2, 0, 2],
                  ![0, 0, 1, 2, 0]] := by
  have hnt : Nontrivial (ZMod 2) := inferInstance
  have h62 := (lemma_6_2 (F := ZMod 2) hnt (b := 3) (k := 6) (by decide) (by decide) 3
    (one_ne_zero : (1 : ZMod 2) ≠ 0)).2
  ext i j
  rw [h62 i j]
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit verification of the `(0, 4)` entry discrepancy in Example 6.1:
`[B_{wt_3}^{(1)}(3, x_0, ..., x_4)]_{0, 4} = 0 ≠ 1`. -/
theorem example_6_1_B1_entry_0_4_discrepancy :
    bSymbolDistMatrix₁ (TauCeti.bSymbolWeight (α := ZMod 2) (n := 6) 3) 3 3
        (fun i : Fin 5 ↦ wtPrefixWord 6 (1 : ZMod 2) i.1) 0 4 = 0 := by
  rw [example_6_1_B1]
  decide

end WeightDistanceMatrices

/-! ### 3. Plotkin Lower Bound, Asymptotic Upper Bound, Lemma 6.3 & Construction 6.1 -/

section WeightBoundsAndConstruction

/-- Exact evaluation of the upper-triangular sum of the `(m + 1) × (m + 1)` Toeplitz matrix with
off-diagonal entries `2 * m - 1 - |i - j|` (where `m = t - b + 2`):
`6 * ∑_{i < j} (2 * m - 1 - (j - i)) = 5 * m * (m - 1) * (m + 1)`. -/
private lemma six_mul_toeplitz_sum (m : ℕ) (hm : 1 ≤ m) :
    6 * (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
        (2 * m - 1 - (j.1 - i.1))) =
      5 * m * (m - 1) * (m + 1) := by
  have htri_nat : ∀ r : ℕ, 2 * ∑ j ∈ Finset.range r, (j + 1) = r * (r + 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr => rw [Finset.sum_range_succ, mul_add, ihr]; ring
  have hgen : ∀ n c : ℕ, n ≤ c + 1 →
      6 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (c - (j.1 - i.1))) =
        n * (n - 1) * (3 * c - (n + 1)) := by
    intro n
    induction n with
    | zero => intro c _; simp
    | succ n ih =>
      intro c hnc
      rw [Fin.sum_univ_castSucc]
      have hlast_empty :
          (Finset.univ.filter fun j : Fin (n + 1) ↦ Fin.last n < j) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        exact Fin.le_last j
      rw [hlast_empty, Finset.sum_empty, add_zero]
      have hsplit_inner : ∀ i : Fin n,
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ i.castSucc < j),
              (c - (j.1 - i.castSucc.1)) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (c - (j.1 - i.1))) +
            (c - (n - i.1)) := by
        intro i
        have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦ i.castSucc < j) =
            insert (Fin.last n)
              ((Finset.univ.filter fun j : Fin n ↦ i < j).image Fin.castSucc) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image]
          induction j using Fin.lastCases with
          | last =>
            exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Fin.castSucc_lt_last i⟩
          | cast m =>
            constructor
            · intro hlt
              exact Or.inr ⟨m, Fin.castSucc_lt_castSucc_iff.mp hlt, rfl⟩
            · rintro (h | ⟨m', hm', h⟩)
              · exact absurd h (Fin.castSucc_ne_last m)
              · rw [← Fin.castSucc_inj.mp h]; exact Fin.castSucc_lt_castSucc_iff.mpr hm'
        have hnotmem : Fin.last n ∉
            (Finset.univ.filter fun j : Fin n ↦ i < j).image Fin.castSucc := by
          simp [Fin.castSucc_ne_last]
        rw [hfilt, Finset.sum_insert hnotmem,
          Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h), add_comm]
        simp
      simp_rw [hsplit_inner]
      rw [Finset.sum_add_distrib, mul_add, ih c (by omega)]
      have hsum_col : 2 * (∑ i : Fin n, (c - (n - i.1))) = n * (2 * c - (n + 1)) := by
        cases n with
        | zero => simp
        | succ k =>
          have hcol_le : ∀ i : Fin (k + 1), k + 1 - i.1 ≤ c := fun i ↦ by omega
          have hsum_sub :
              ∑ i : Fin (k + 1), (c - (k + 1 - i.1)) + ∑ i : Fin (k + 1), (k + 1 - i.1) =
                (k + 1) * c := by
            rw [← Finset.sum_add_distrib]
            calc ∑ i : Fin (k + 1), (c - (k + 1 - i.1) + (k + 1 - i.1))
                = ∑ _i : Fin (k + 1), c :=
                    Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hcol_le i)
              _ = (k + 1) * c := by simp
          have hsum_tri : 2 * ∑ i : Fin (k + 1), (k + 1 - i.1) = (k + 1) * (k + 1 + 1) := by
            have hbij : ∑ i : Fin (k + 1), (k + 1 - i.1) =
                ∑ j ∈ Finset.range (k + 1), (j + 1) := by
              rw [Fin.sum_univ_eq_sum_range (fun x ↦ k + 1 - x) (k + 1)]
              refine Finset.sum_bij (fun x _ ↦ k - x) ?_ ?_ ?_ ?_
              · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
              · intro x hx y hy hxy; rw [Finset.mem_range] at hx hy; omega
              · intro y hy; rw [Finset.mem_range] at hy
                exact ⟨k - y, Finset.mem_range.mpr (by omega), by omega⟩
              · intro x hx; rw [Finset.mem_range] at hx; omega
            rw [hbij]
            exact htri_nat (k + 1)
          set A := ∑ i : Fin (k + 1), (c - (k + 1 - i.1))
          set B := ∑ i : Fin (k + 1), (k + 1 - i.1)
          have h1 : (A : ℤ) + (B : ℤ) = ((k + 1 : ℕ) : ℤ) * (c : ℤ) := by exact_mod_cast hsum_sub
          have h2 : 2 * (B : ℤ) = ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) := by
            exact_mod_cast hsum_tri
          have hle_2c : k + 1 + 1 ≤ 2 * c := by omega
          have hgoal : (2 * A : ℤ) = (((k + 1) * (2 * c - (k + 1 + 1)) : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub hle_2c]
            push_cast
            linarith
          exact_mod_cast hgoal
      have h6col : 6 * (∑ i : Fin n, (c - (n - i.1))) = 3 * (n * (2 * c - (n + 1))) := by
        omega
      rw [h6col]
      cases n with
      | zero => simp
      | succ n' =>
        simp only [Nat.add_sub_cancel]
        zify [show n' + 1 + 1 ≤ 3 * c by omega, show n' + 1 + 1 + 1 ≤ 3 * c by omega,
          show n' + 1 + 1 ≤ 2 * c by omega]
        ring
  have h := hgen (m + 1) (2 * m - 1) (by omega)
  rw [h]
  simp only [Nat.add_sub_cancel]
  have h1 : 1 ≤ 2 * m := by omega
  have h2 : m + 1 + 1 ≤ 3 * (2 * m - 1) := by omega
  zify [hm, h1, h2]
  ring

/-- **Section 6, Corollary 6.1**: Plotkin lower bound on `r_b^{wt_b}(k, t)` for `2 ≤ q`,
`1 ≤ b ≤ k`, `b ≤ t + 2` (ensuring positive denominator `t - b + 3 ≥ 1`), and `t < k`:
`5 * q^b * (t - b + 2) * (t - b + 1) / (3 * (q^b - 1) * (t - b + 3)) ≤ r_b^{wt_b}(k, t)`. -/
theorem corollary_6_1 {F : Type*} [Fintype F] [Zero F] [DecidableEq F] {q b k t : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) (hb : 1 ≤ b) (hbk : b ≤ k)
    (hbt : b ≤ t + 2) (htk : t < k) :
    (5 * (q : ℝ) ^ b * ((t : ℝ) - b + 2) * ((t : ℝ) - b + 1)) /
        (3 * ((q : ℝ) ^ b - 1) * ((t : ℝ) - b + 3)) ≤
      (optimalBSymbolFCCRedundancy (TauCeti.bSymbolWeight (α := F) (n := k) b) b t : ℝ) := by
  by_cases hbt1 : b - 1 ≤ t
  · have hF : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, ha⟩ := exists_ne (0 : F)
    let m := t + 2 - b
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hm_le : m + 1 ≤ k - b + 2 := by dsimp [m]; omega
    let x : Fin (m + 1) → Fin k → F := fun i ↦ wtPrefixWord k a i.1
    have hx_inj : Function.Injective x := by
      intro i j h
      have hwi := bSymbolWeight_wtPrefixWord hb hbk ha (i := i.1) (by have := i.2; omega)
      have hwj := bSymbolWeight_wtPrefixWord hb hbk ha (i := j.1) (by have := j.2; omega)
      have heq : TauCeti.bSymbolWeight b (x i) = TauCeti.bSymbolWeight b (x j) := congrArg _ h
      dsimp [x] at heq
      rw [hwi, hwj] at heq
      split_ifs at heq with hi hj hj
      · exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext (by omega)
    let B' := bSymbolDistMatrix₁ (TauCeti.bSymbolWeight (α := F) (n := k) b) b t x
    have hlow_fcc : minIrregularBSymbolLength F b B' ≤
        optimalBSymbolFCCRedundancy (TauCeti.bSymbolWeight (α := F) (n := k) b) b t :=
      corollary_3_3_part1 hF hb hbk _ t x hx_inj
    -- Every upper-triangular entry `B' i j` (`i < j`) equals `2 * m - 1 - (j - i)`.
    have hB'_entry : ∀ i j : Fin (m + 1), i < j → B' i j = 2 * m - 1 - (j.1 - i.1) := by
      intro i j hij
      have hne : i ≠ j := ne_of_lt hij
      have hne_wt : TauCeti.bSymbolWeight b (x i) ≠ TauCeti.bSymbolWeight b (x j) := by
        intro heq
        have hwi := bSymbolWeight_wtPrefixWord hb hbk ha (i := i.1) (by have := i.2; omega)
        have hwj := bSymbolWeight_wtPrefixWord hb hbk ha (i := j.1) (by have := j.2; omega)
        dsimp [x] at heq
        rw [hwi, hwj] at heq
        have hlt : i.1 < j.1 := Fin.lt_def.mp hij
        split_ifs at heq with hi0 hj0 hj0 <;> omega
      dsimp only [B']
      rw [bSymbolDistMatrix₁_apply]
      simp only [hne_wt, ↓reduceIte]
      have hd : TauCeti.bSymbolDist b (x i) (x j) = (max i.1 j.1 - min i.1 j.1) + b - 1 :=
        bSymbolDist_wtPrefixWord hb hbk ha (by have := i.2; omega) (by have := j.2; omega)
          (fun h ↦ hne (Fin.ext h))
      rw [hd, Nat.max_eq_right (le_of_lt (Fin.lt_def.mp hij)),
        Nat.min_eq_left (le_of_lt (Fin.lt_def.mp hij))]
      dsimp [m]; omega
    -- Apply Lemma 4.1 (division-free `ℕ` form) to `B'`, noting `(m + 1) ^ 2 * (q ^ b - 1)` is
    -- an upper bound on `M ^ 2 * (q ^ b - 1) - (M % q ^ b) * (q ^ b - M % q ^ b)`.
    have hplotkin := lemma_4_1_nat hq hq2 hb B'
    have hdenom_le : (m + 1) ^ 2 * (q ^ b - 1) -
        ((m + 1) % q ^ b) * (q ^ b - (m + 1) % q ^ b) ≤ (m + 1) ^ 2 * (q ^ b - 1) :=
      Nat.sub_le _ _
    have hplotkin_weak :
        2 * q ^ b * ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
            B' i j ≤ (m + 1) ^ 2 * (q ^ b - 1) * minIrregularBSymbolLength F b B' :=
      hplotkin.trans (Nat.mul_le_mul_right _ hdenom_le)
    have hsum_eq :
        ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j), B' i j =
        ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
          (2 * m - 1 - (j.1 - i.1)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
        hB'_entry i j (Finset.mem_filter.mp hj).2
    have hmul6 := Nat.mul_le_mul_left 3 hplotkin_weak
    rw [hsum_eq] at hmul6
    have hsum6 := six_mul_toeplitz_sum m hm1
    have hnat_bound : 5 * q ^ b * m * (m - 1) * (m + 1) ≤
        3 * (q ^ b - 1) * (m + 1) ^ 2 * minIrregularBSymbolLength F b B' := by
      have hlhs : 3 * (2 * q ^ b *
          ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
            (2 * m - 1 - (j.1 - i.1))) = 5 * q ^ b * m * (m - 1) * (m + 1) := by
        calc 3 * (2 * q ^ b *
              ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
                (2 * m - 1 - (j.1 - i.1)))
            = q ^ b * (6 * ∑ i : Fin (m + 1),
                ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
                  (2 * m - 1 - (j.1 - i.1))) := by ring
          _ = q ^ b * (5 * m * (m - 1) * (m + 1)) := by rw [hsum6]
          _ = 5 * q ^ b * m * (m - 1) * (m + 1) := by ring
      have hrhs : 3 * ((m + 1) ^ 2 * (q ^ b - 1) * minIrregularBSymbolLength F b B') =
          3 * (q ^ b - 1) * (m + 1) ^ 2 * minIrregularBSymbolLength F b B' := by ring
      omega
    have hnat_cancel : 5 * q ^ b * m * (m - 1) ≤
        3 * (q ^ b - 1) * (m + 1) * minIrregularBSymbolLength F b B' := by
      have hmul_pos : 0 < m + 1 := Nat.succ_pos m
      refine Nat.le_of_mul_le_mul_right ?_ hmul_pos
      calc 5 * q ^ b * m * (m - 1) * (m + 1)
          ≤ 3 * (q ^ b - 1) * (m + 1) ^ 2 * minIrregularBSymbolLength F b B' := hnat_bound
        _ = 3 * (q ^ b - 1) * (m + 1) * minIrregularBSymbolLength F b B' * (m + 1) := by ring
    have hqb1 : 1 ≤ q ^ b := Nat.one_le_pow b q (by omega)
    have hqb2 : 2 ≤ q ^ b := le_trans hq2 (Nat.le_self_pow (by omega : b ≠ 0) q)
    have hm_real : (m : ℝ) = (t : ℝ) - b + 2 := by
      have : m + b = t + 2 := by dsimp [m]; omega
      have hcast : (m : ℝ) + (b : ℝ) = (t : ℝ) + 2 := by exact_mod_cast this
      linarith
    have hm1_real : ((m - 1 : ℕ) : ℝ) = (t : ℝ) - b + 1 := by
      rw [Nat.cast_sub hm1, Nat.cast_one, hm_real]; ring
    have hm2_real : ((m + 1 : ℕ) : ℝ) = (t : ℝ) - b + 3 := by
      rw [Nat.cast_add, Nat.cast_one, hm_real]; ring
    have hden_pos : (0 : ℝ) < 3 * ((q : ℝ) ^ b - 1) * ((t : ℝ) - b + 3) := by
      have h1 : (0 : ℝ) < (q : ℝ) ^ b - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) ^ b := by exact_mod_cast hqb2
        linarith
      have h2 : (0 : ℝ) < (t : ℝ) - b + 3 := by
        rw [← hm2_real]; exact_mod_cast (Nat.succ_pos m)
      positivity
    rw [div_le_iff₀ hden_pos]
    set R := optimalBSymbolFCCRedundancy (TauCeti.bSymbolWeight (α := F) (n := k) b) b t
    have hnat_le : 5 * q ^ b * m * (m - 1) ≤ 3 * (q ^ b - 1) * (m + 1) * R :=
      hnat_cancel.trans (Nat.mul_le_mul_left _ hlow_fcc)
    have hcast : ((5 * q ^ b * m * (m - 1) : ℕ) : ℝ) ≤
        ((3 * (q ^ b - 1) * (m + 1) * R : ℕ) : ℝ) := Nat.cast_le.mpr hnat_le
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hqb1, Nat.cast_one] at hcast
    rw [hm_real, hm1_real, hm2_real] at hcast
    linarith
  · -- When `b ≤ t + 2` and `¬ (b - 1 ≤ t)`, we have `b = t + 2`, so `(t : ℝ) - b + 2 = 0` and
    -- the left-hand side equals `0 ≤ r_b^{wt_b}(k, t)`.
    have hbeq : b = t + 2 := by omega
    have hfactor : (t : ℝ) - b + 2 = 0 := by subst hbeq; push_cast; ring
    rw [hfactor, mul_zero, zero_mul, zero_div]
    exact Nat.cast_nonneg _

/-- **Section 6, Corollary 6.2**: Unconditional asymptotic upper bound on `r_b^{wt_b}(k, t)` when
`2 ≤ q`, `1 ≤ b ≤ k`, `9 + b ≤ 2 * t`, and `k ≤ (2 * t - b + 1) ^ 2`. -/
theorem corollary_6_2 {F : Type*} [Fintype F] [Zero F] [DecidableEq F] {q b k t : ℕ}
    (hq : Fintype.card F = q) (hq2 : 2 ≤ q) (hb : 1 ≤ b) (hbk : b ≤ k)
    (ht : 9 + b ≤ 2 * t) (hk_hi : k ≤ (2 * t - b + 1) ^ 2) :
    (optimalBSymbolFCCRedundancy (TauCeti.bSymbolWeight (α := F) (n := k) b) b t : ℝ) ≤
      (q : ℝ) * (2 * t - b : ℕ) /
        ((q : ℝ) * (1 - Real.sqrt (Real.log (2 * t - b + 1 : ℕ) / (2 * t - b + 1 : ℕ))) - 1) := by
  classical
  have hF : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let M := k - b + 2
  let D_H := 2 * t - b + 1
  have hDH10 : 10 ≤ D_H := by dsimp [D_H]; omega
  have hM_sub : M - 1 ≤ D_H ^ 2 := by dsimp [M, D_H]; omega
  set r := minIrregularHammingLength F (constOffDiagMatrix M D_H)
  have hr_bound : (r : ℝ) ≤
      (q : ℝ) * (2 * t - b : ℕ) /
        ((q : ℝ) * (1 - Real.sqrt (Real.log (2 * t - b + 1 : ℕ) / (2 * t - b + 1 : ℕ))) - 1) := by
    have h48 := lemma_4_8_of_sub_one_le hq hq2 hDH10 hM_sub
    have hsub : D_H - 1 = 2 * t - b := by omega
    simpa only [r, D_H, hsub] using h48
  obtain ⟨p, hp⟩ := exists_isIrregularDistCode_minIrregularHammingLength hF
    (constOffDiagMatrix M D_H)
  have hp' := (isIrregularDistCode_iff (constOffDiagMatrix M D_H) p).mp hp
  have hDH_le_r : D_H ≤ r := by
    let i₀ : Fin M := ⟨0, by dsimp [M]; omega⟩
    let i₁ : Fin M := ⟨1, by dsimp [M]; omega⟩
    have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
    have hd01 : D_H ≤ hammingDist (p i₀) (p i₁) := by
      simpa only [constOffDiagMatrix_apply, h01, ↓reduceIte] using hp' i₀ i₁ h01
    have hle_fin : hammingDist (p i₀) (p i₁) ≤ Fintype.card (Fin r) :=
      hammingDist_le_card_fintype
    rw [Fintype.card_fin] at hle_fin
    exact hd01.trans hle_fin
  have hex_wtIdx : ∀ x : Fin k → F, ∃ i : Fin M, wtVal b k i = TauCeti.bSymbolWeight b x := by
    intro x
    have hmem : TauCeti.bSymbolWeight b x ∈ Set.range (wtVal b k) := by
      rw [← range_bSymbolWeight_eq hb hbk hF]
      exact ⟨x, rfl⟩
    exact hmem
  let wtIdx : (Fin k → F) → Fin M := fun x ↦ Classical.choose (hex_wtIdx x)
  have hwtIdx_spec : ∀ x : Fin k → F, wtVal b k (wtIdx x) = TauCeti.bSymbolWeight b x :=
    fun x ↦ Classical.choose_spec (hex_wtIdx x)
  let enc : (Fin k → F) → (Fin (k + r) → F) :=
    TauCeti.mkSystematicEncoder (fun x ↦ p (wtIdx x))
  have henc_fcc :
      IsBSymbolFCC (TauCeti.bSymbolWeight (α := F) (n := k) b) b t enc := by
    rw [isBSymbolFCC_iff]
    refine ⟨TauCeti.isSystematicEncoder_mkSystematicEncoder _, fun x₁ x₂ hwt_ne ↦ ?_⟩
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hwt_ne (congrArg _ h)
    have hham_x : 1 ≤ hammingDist x₁ x₂ := hammingDist_pos.mpr hx_ne
    have hidx_ne : wtIdx x₁ ≠ wtIdx x₂ := by
      intro hidx
      exact hwt_ne (by rw [← hwtIdx_spec x₁, ← hwtIdx_spec x₂, hidx])
    have hham_p : D_H ≤ hammingDist (p (wtIdx x₁)) (p (wtIdx x₂)) := by
      simpa only [constOffDiagMatrix_apply, hidx_ne, ↓reduceIte] using
        hp' (wtIdx x₁) (wtIdx x₂) hidx_ne
    have hsys := TauCeti.isSystematicEncoder_mkSystematicEncoder (fun x ↦ p (wtIdx x))
    have hs := TauCeti.IsSystematicEncoder.hammingDist_eq hsys x₁ x₂
    rw [TauCeti.redundancyPart_mkSystematicEncoder] at hs
    have hham_enc : D_H + 1 ≤ hammingDist (enc x₁) (enc x₂) := by
      dsimp only [enc]; omega
    have hb_kr : b ≤ k + r := by omega
    have h2t_kr : 2 * t + 1 ≤ k + r := by dsimp [D_H] at hDH_le_r; omega
    rcases lemma_2_1 hb hb_kr (enc x₁) (enc x₂) with ⟨h1, h2, -⟩
    by_cases hle : hammingDist (enc x₁) (enc x₂) ≤ (k + r) - (b - 1)
    · have := (h1 (by omega) hle).1
      dsimp [D_H] at hham_enc; omega
    · have := h2 (by omega); omega
  exact (Nat.cast_le.mpr (optimalBSymbolFCCRedundancy_le henc_fcc)).trans hr_bound

/-- **Section 6, Lemma 6.3**: Improved lower bound `2 * t - b + 1 ≤ r_b^{wt_b}(k, t)` for any
nontrivial alphabet `F` and `1 ≤ b ≤ k`. -/
theorem lemma_6_3 {F : Type*} [Zero F] [DecidableEq F] (hF : Nontrivial F)
    {b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k) (t : ℕ) :
    2 * t + 1 - b ≤
      optimalBSymbolFCCRedundancy (TauCeti.bSymbolWeight (α := F) (n := k) b) b t := by
  obtain ⟨a, ha⟩ := exists_ne (0 : F)
  set r := optimalBSymbolFCCRedundancy (TauCeti.bSymbolWeight (α := F) (n := k) b) b t
  obtain ⟨enc, henc⟩ := exists_isBSymbolFCC_optimalBSymbolFCCRedundancy
    (TauCeti.bSymbolWeight (α := F) (n := k) b) hb t
  let x₀ : Fin k → F := 0
  let x₁ : Fin k → F := fun pos ↦ if pos.1 = k - 1 then a else 0
  have hx0_wt : TauCeti.bSymbolWeight b x₀ = 0 := by
    simp [x₀, TauCeti.bSymbolWeight_def, hammingNorm]
  have hx1_wt : TauCeti.bSymbolWeight b x₁ = b := by
    have hham : hammingDist x₁ 0 = 1 := by
      have hfilt : (Finset.univ.filter fun pos : Fin k ↦ x₁ pos ≠ (0 : Fin k → F) pos) =
          {⟨k - 1, by omega⟩} := by
        ext pos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x₁,
          Pi.zero_apply]
        constructor
        · intro hne
          by_contra hne_p
          have hp_ne : pos.1 ≠ k - 1 := fun h ↦ hne_p (Fin.ext h)
          simp only [hp_ne, ↓reduceIte, ne_eq, not_true_eq_false] at hne
        · rintro rfl; simp [ha]
      rw [hammingDist, hfilt, Finset.card_singleton]
    rcases lemma_2_1 hb hbk x₁ 0 with ⟨h1, -, -⟩
    rw [TauCeti.bSymbolDist_zero_right] at h1
    have hpair := h1 (by omega) (by omega)
    rw [hham, mul_one] at hpair
    omega
  have hwt_ne : TauCeti.bSymbolWeight b x₀ ≠ TauCeti.bSymbolWeight b x₁ := by
    rw [hx0_wt, hx1_wt]; omega
  rcases (isBSymbolFCC_iff _ b t enc).mp henc with ⟨hsys, hdist⟩
  have hd_ge : 2 * t + 1 ≤ TauCeti.bSymbolDist b (enc x₀) (enc x₁) := hdist x₀ x₁ hwt_ne
  -- Directly bound `d_b(enc x₀, enc x₁) ≤ b + r`: since `enc x₀` and `enc x₁` agree on all
  -- coordinates `i < k - 1`, at most `b + r` windows can intersect `{k - 1, k, ..., k + r - 1}`.
  have hd_le : TauCeti.bSymbolDist b (enc x₀) (enc x₁) ≤ b + r := by
    have : NeZero (k + r) := ⟨by omega⟩
    let S : Finset (Fin (k + r)) :=
      (Finset.univ : Finset (Fin (b + r))).image fun s ↦
        ⟨(k - b + s.1) % (k + r), Nat.mod_lt _ (by omega)⟩
    have hsub : (Finset.univ.filter fun idx : Fin (k + r) ↦
        TauCeti.bSymbolRead b (k + r) (enc x₀) idx ≠
          TauCeti.bSymbolRead b (k + r) (enc x₁) idx) ⊆ S := by
      intro idx hidx
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (Finset.mem_filter.mp hidx).2
      rw [TauCeti.bSymbolRead_apply_val, TauCeti.bSymbolRead_apply_val] at hj
      let pos : Fin (k + r) := ⟨(idx.1 + j.1) % (k + r), Nat.mod_lt _ (by omega)⟩
      have hpos_ge : k - 1 ≤ pos.1 := by
        by_contra hlt
        let q : Fin k := ⟨pos.1, by omega⟩
        have hcast : pos = Fin.castAdd r q := Fin.ext rfl
        have h0 : enc x₀ pos = x₀ q :=
          (congrArg (enc x₀) hcast).trans (hsys.apply_castAdd x₀ q)
        have h1 : enc x₁ pos = x₁ q :=
          (congrArg (enc x₁) hcast).trans (hsys.apply_castAdd x₁ q)
        have hx_eq : x₀ q = x₁ q := by
          simp [x₀, x₁, q, show pos.1 ≠ k - 1 by omega]
        exact hj (by rw [h0, h1, hx_eq])
      let s_val := (pos.1 - (k - 1)) + (b - 1 - j.1)
      have hs_lt : s_val < b + r := by have := pos.2; have := j.2; omega
      refine Finset.mem_image.mpr ⟨⟨s_val, hs_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only [s_val]
      have hpos_eq : (idx.1 + j.1) % (k + r) = pos.1 := rfl
      by_cases hwrap : idx.1 + j.1 < k + r
      · have hidx_eq : idx.1 + j.1 = pos.1 := by rwa [Nat.mod_eq_of_lt hwrap] at hpos_eq
        have hsum : k - b + (pos.1 - (k - 1) + (b - 1 - j.1)) = idx.1 := by
          have := j.2; omega
        rw [hsum, Nat.mod_eq_of_lt idx.2]
      · have hmod : (idx.1 + j.1) % (k + r) = idx.1 + j.1 - (k + r) := by
          conv_lhs => rw [show idx.1 + j.1 = (k + r) + (idx.1 + j.1 - (k + r)) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := idx.2; have := j.2; omega)]
        have := idx.2; have := j.2; omega
    rw [TauCeti.bSymbolDist_def, hammingDist]
    calc (Finset.univ.filter fun idx : Fin (k + r) ↦
          TauCeti.bSymbolRead b (k + r) (enc x₀) idx ≠
            TauCeti.bSymbolRead b (k + r) (enc x₁) idx).card
        ≤ S.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (b + r))).card := Finset.card_image_le
      _ = b + r := by simp
  omega

/-- **Boundary counterexamples for Corollary 6.1 when `b = t + 3`**: Over `ZMod 2` (`q = 2`), both
`(b, k, t) = (6, 7, 3)` (`2 < 6 < 7`, `t = 3 > ⌊(6 - 1)/2⌋ = 2`, `k = 7 > 3`) and
`(b, k, t) = (7, 8, 4)` (`2 < 7 < 8`, `t = 4 > ⌊(7 - 1)/2⌋ = 3`, `k = 8 > 4`) satisfy every
standing and stated assumption of Corollary 6.1, yet the numerator `5 q^b (t - b + 2)(t - b + 1)`
is strictly positive (`640` and `1280` respectively) while the denominator factor `t - b + 3 = 0`
vanishes (`3(q^b - 1)(t - b + 3) = 0`), with `1 ≤ r_6^{wt_6}(7, 3)` and `2 ≤ r_7^{wt_7}(8, 4)`. -/
theorem corollary_6_1_denom_vanishes :
    (2 < 6 ∧ 6 < 7 ∧ (6 - 1) / 2 < 3 ∧ 3 < 7 ∧
      (5 * (2 : ℤ) ^ 6 * (3 - 6 + 2) * (3 - 6 + 1) = 640) ∧
      (3 * ((2 : ℤ) ^ 6 - 1) * (3 - 6 + 3) = 0) ∧
      1 ≤ optimalBSymbolFCCRedundancy (TauCeti.bSymbolWeight (α := ZMod 2) (n := 7) 6) 6 3) ∧
    (2 < 7 ∧ 7 < 8 ∧ (7 - 1) / 2 < 4 ∧ 4 < 8 ∧
      (5 * (2 : ℤ) ^ 7 * (4 - 7 + 2) * (4 - 7 + 1) = 1280) ∧
      (3 * ((2 : ℤ) ^ 7 - 1) * (4 - 7 + 3) = 0) ∧
      2 ≤ optimalBSymbolFCCRedundancy (TauCeti.bSymbolWeight (α := ZMod 2) (n := 8) 7) 7 4) :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
      lemma_6_3 (inferInstance : Nontrivial (ZMod 2)) (by decide : 1 ≤ 6) (by decide : 6 ≤ 7) 3⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      lemma_6_3 (inferInstance : Nontrivial (ZMod 2)) (by decide : 1 ≤ 7) (by decide : 7 ≤ 8) 4⟩⟩

/-- **Section 6, Construction 6.1 (Redundancy Map)**: Assigns
`p_{(wt_b(x) + 1) smod (2t + 1)}` from a `(2t + 1)`-codeword family `p : Fin (2 * t + 1) →
Fin r → F`. -/
def weightFuncRedundancy {F : Type*} [Zero F] [DecidableEq F] {k r : ℕ}
    (b t : ℕ) (p : Fin (2 * t + 1) → Fin r → F) (x : Fin k → F) : Fin r → F :=
  p ⟨smod (TauCeti.bSymbolWeight b x + 1) (2 * t + 1) - 1, by
    rw [smod_def, Nat.add_sub_cancel]
    exact Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- **Section 6, Construction 6.1 (Encoder)**: Systematic encoder
`Enc(x) = (x, p_{(wt_b(x) + 1) smod (2t + 1)})`. -/
def weightFuncEncoder {F : Type*} [Zero F] [DecidableEq F] {k r : ℕ}
    (b t : ℕ) (p : Fin (2 * t + 1) → Fin r → F) (x : Fin k → F) : Fin (k + r) → F :=
  TauCeti.mkSystematicEncoder (weightFuncRedundancy b t p) x

/-- **Section 6, Construction 6.1 (Correctness)**: If `p : Fin (2 * t + 1) → Fin r → F` has
pairwise $b$-symbol distance at least `2 * t`, then `weightFuncEncoder b t p` defines a
function-correcting $b$-symbol code for `wt_b` (`1 ≤ b ≤ k`). -/
theorem construction_6_1 {F : Type*} [Zero F] [DecidableEq F] {b k r : ℕ}
    (hb : 1 ≤ b) (hbk : b ≤ k) (t : ℕ) (p : Fin (2 * t + 1) → Fin r → F)
    (hp : ∀ i j : Fin (2 * t + 1), i ≠ j → 2 * t ≤ TauCeti.bSymbolDist b (p i) (p j)) :
    IsBSymbolFCC (TauCeti.bSymbolWeight (α := F) (n := k) b) b t (weightFuncEncoder b t p) := by
  rw [isBSymbolFCC_iff]
  refine ⟨TauCeti.isSystematicEncoder_mkSystematicEncoder _, fun x₁ x₂ hwt_ne ↦ ?_⟩
  by_cases hd_hi : 2 * t + 1 ≤ TauCeti.bSymbolDist b x₁ x₂
  · exact hd_hi.trans (bSymbolDist_mkSystematicEncoder_ge_left hb hbk _ x₁ x₂)
  · have hd_le : TauCeti.bSymbolDist b x₁ x₂ ≤ 2 * t := by omega
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hwt_ne (congrArg _ h)
    have hdb_ge_b : b ≤ TauCeti.bSymbolDist b x₁ x₂ := by
      have hpos : 0 < hammingDist x₁ x₂ := hammingDist_pos.mpr hx_ne
      rcases lemma_2_1 hb hbk x₁ x₂ with ⟨h1, h2, -⟩
      by_cases hle : hammingDist x₁ x₂ ≤ k - (b - 1)
      · have := (h1 hpos hle).1; omega
      · have := h2 (by omega); omega
    have hwt_tri1 : TauCeti.bSymbolWeight b x₁ ≤
        TauCeti.bSymbolWeight b x₂ + TauCeti.bSymbolDist b x₁ x₂ := by
      rw [← TauCeti.bSymbolDist_zero_right b x₁, ← TauCeti.bSymbolDist_zero_right b x₂]
      exact (TauCeti.bSymbolDist_triangle b x₁ x₂ 0).trans (by rw [add_comm])
    have hwt_tri2 : TauCeti.bSymbolWeight b x₂ ≤
        TauCeti.bSymbolWeight b x₁ + TauCeti.bSymbolDist b x₁ x₂ := by
      rw [← TauCeti.bSymbolDist_zero_right b x₁, ← TauCeti.bSymbolDist_zero_right b x₂]
      exact (TauCeti.bSymbolDist_triangle b x₂ x₁ 0).trans
        (by rw [TauCeti.bSymbolDist_comm b x₂ x₁, add_comm])
    have hmod_ne : TauCeti.bSymbolWeight b x₁ % (2 * t + 1) ≠
        TauCeti.bSymbolWeight b x₂ % (2 * t + 1) := by
      intro hmod
      have hdiv1 := Nat.div_add_mod' (TauCeti.bSymbolWeight b x₁) (2 * t + 1)
      have hdiv2 := Nat.div_add_mod' (TauCeti.bSymbolWeight b x₂) (2 * t + 1)
      have hq_ne : TauCeti.bSymbolWeight b x₁ / (2 * t + 1) ≠
          TauCeti.bSymbolWeight b x₂ / (2 * t + 1) := by
        intro hq; rw [hq, hmod] at hdiv1; exact hwt_ne (by omega)
      rcases lt_or_gt_of_ne hq_ne with hlt | hgt
      · have hm := Nat.mul_le_mul_right (2 * t + 1) hlt
        rw [Nat.succ_eq_add_one] at hm
        have he : (TauCeti.bSymbolWeight b x₁ / (2 * t + 1) + 1) * (2 * t + 1) =
            (TauCeti.bSymbolWeight b x₁ / (2 * t + 1)) * (2 * t + 1) + (2 * t + 1) :=
          (Nat.add_mul _ 1 _).trans (by simp)
        omega
      · have hm := Nat.mul_le_mul_right (2 * t + 1) hgt
        rw [Nat.succ_eq_add_one] at hm
        have he : (TauCeti.bSymbolWeight b x₂ / (2 * t + 1) + 1) * (2 * t + 1) =
            (TauCeti.bSymbolWeight b x₂ / (2 * t + 1)) * (2 * t + 1) + (2 * t + 1) :=
          (Nat.add_mul _ 1 _).trans (by simp)
        omega
    have hidx_ne :
        (⟨smod (TauCeti.bSymbolWeight b x₁ + 1) (2 * t + 1) - 1,
            by rw [smod_def, Nat.add_sub_cancel]; exact Nat.mod_lt _ (Nat.succ_pos _)⟩ :
          Fin (2 * t + 1)) ≠
        ⟨smod (TauCeti.bSymbolWeight b x₂ + 1) (2 * t + 1) - 1,
            by rw [smod_def, Nat.add_sub_cancel]; exact Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [smod_def, Nat.add_sub_cancel] at hv
      exact hmod_ne hv
    have hp_ge : 2 * t ≤ TauCeti.bSymbolDist b (weightFuncRedundancy b t p x₁)
        (weightFuncRedundancy b t p x₂) := hp _ _ hidx_ne
    have hsplit := le_isSystematicEncoder_bSymbolDist hb hbk
      (TauCeti.isSystematicEncoder_mkSystematicEncoder (weightFuncRedundancy b t p)) x₁ x₂
    have hr1 : TauCeti.redundancyPart
        (TauCeti.mkSystematicEncoder (weightFuncRedundancy b t p)) x₁ =
        weightFuncRedundancy b t p x₁ := by
      ext j; rw [TauCeti.redundancyPart_apply, TauCeti.mkSystematicEncoder_natAdd]
    have hr2 : TauCeti.redundancyPart
        (TauCeti.mkSystematicEncoder (weightFuncRedundancy b t p)) x₂ =
        weightFuncRedundancy b t p x₂ := by
      ext j; rw [TauCeti.redundancyPart_apply, TauCeti.mkSystematicEncoder_natAdd]
    rw [hr1, hr2] at hsplit
    dsimp only [weightFuncEncoder]
    omega

end WeightBoundsAndConstruction

end Papers.arxiv_2503_12894
