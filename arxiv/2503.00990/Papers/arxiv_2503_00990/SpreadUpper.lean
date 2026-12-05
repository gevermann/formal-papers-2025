module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Maximum Percolation Time on
   the q-ary Hypercube", arXiv:2503.00990, https://arxiv.org/abs/2503.00990. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00990.Defs

/-!
# Upper Bounds on Infection Spread in the q-ary Hypercube

This module formalizes the infection-spread upper bounds (`ST1`, `ST2`, `ST3`) for
`2`-neighbor bootstrap percolation on the `q`-ary hypercube `Q_{n, q}` starting from the union of
two canonical coordinate-block subcubes at Hamming distance `0`, `1`, or `2`:

1. **Distance `0` (`mem_neighborBootstrapSet_prefix_suffix_of_weight_le`)**: starting from
   `[*]^k [0]^l ∪ [0]^k [*]^l`, every vertex of weight at most `t + 1` is infected by time `t`.
2. **Distance `1` (`mem_neighborBootstrapSet_prefix_middleOne`)**: starting from
   `[*]^k [0]^{l+1} ∪ [0]^k [*]^l i` (`i ≠ 0`), `[0]^{k+l}*` and the bounded `weightSuffix`
   families are infected by time `t ≥ 1`.
3. **Distance `2` (`mem_neighborBootstrapSet_prefix_middleTwo`)**: starting from
   `[*]^k [0]^{l+2} ∪ [0]^k [*]^l a b` (`a, b ≠ 0`), partial faces enter at `t = 1` and `t = 2`,
   `[0]^{k+l}**` enters at `t = 3`, and the seven `weightSuffix` families are infected by time
   `t ≥ 2`.

## Source correspondence

Corresponds to `main.tex` (Section 3, Lemmas `lemma:ST1`,
`lemma:ST2`, `lemma:ST3`, lines 386--481).

## Formalization Notes

In `main.tex:430`, the display for Lemma `ST3` at `t ≥ 2` places
`{[0]^{k+l}**}` inside the union for all `t ≥ 2`. As shown in `main.tex:425-426`, at `t = 2`
only the four partial faces `[0]^{k+l}0*`, `[0]^{k+l}a*`, `[0]^{k+l}*0`, `[0]^{k+l}*b` are
infected, while `[0]^{k+l}** ⊆ A_t` holds for `t ≥ 3`. The counterexample
`not_all_lastTwo_mem_two` confirms `![2, 2] ∉ A_2` when `k = 0, l = 0, q = 3, a = 1, b = 1`
(`arXiv:2503.00990`).
-/

namespace Papers.arxiv_2503_00990

public section

open Finset SimpleGraph

section WeightSuffixHelpers

/-- When the last `d` coordinates of `x` match `a`, `weightSuffix` equals the number of
nonzero coordinates among the first `n - d` indices. -/
theorem weightSuffix_eq_card_of_eq {n d q : ℕ} [NeZero q] {hd : d ≤ n}
    {a : Fin d → Fin q} {x : Fin n → Fin q}
    (hx : ∀ j : Fin d, x ⟨n - d + j.1, by omega⟩ = a j) :
    weightSuffix hd a x = #{i : Fin n | i.1 < n - d ∧ x i ≠ 0} := by
  rw [weightSuffix_def]
  simp [hx]

/-- When the last `d` coordinates of `x` fail to match `a`, `weightSuffix` equals `0`. -/
theorem weightSuffix_eq_zero_of_ne {n d q : ℕ} [NeZero q] {hd : d ≤ n}
    {a : Fin d → Fin q} {x : Fin n → Fin q}
    (hx : ¬ ∀ j : Fin d, x ⟨n - d + j.1, by omega⟩ = a j) :
    weightSuffix hd a x = 0 := by
  rw [weightSuffix_def]
  simp [hx]

/-- Characterization of the single-coordinate suffix condition on `Fin (k + l + 1)`. -/
theorem suffix_one_iff {k l q : ℕ} {c : Fin q} {x : Fin (k + l + 1) → Fin q} :
    (∀ j : Fin 1, x ⟨(k + l + 1) - 1 + j.1, by omega⟩ = (fun _ ↦ c) j) ↔
      x (Fin.last (k + l)) = c := by
  rw [Fin.forall_fin_one]
  have hidx : (⟨(k + l + 1) - 1 + (0 : Fin 1).1, by omega⟩ : Fin (k + l + 1)) =
      Fin.last (k + l) :=
    Fin.ext (by simp)
  rw [hidx]

/-- Characterization of the two-coordinate suffix condition on `Fin (k + l + 2)`. -/
theorem suffix_two_iff {k l q : ℕ} {u v : Fin q} {x : Fin (k + l + 2) → Fin q} :
    (∀ j : Fin 2, x ⟨(k + l + 2) - 2 + j.1, by omega⟩ = ![u, v] j) ↔
      x ⟨k + l, by omega⟩ = u ∧ x ⟨k + l + 1, by omega⟩ = v := by
  rw [Fin.forall_fin_two]
  have h0 : (⟨(k + l + 2) - 2 + (0 : Fin 2).1, by omega⟩ : Fin (k + l + 2)) =
      ⟨k + l, by omega⟩ :=
    Fin.ext (by simp)
  have h1 : (⟨(k + l + 2) - 2 + (1 : Fin 2).1, by omega⟩ : Fin (k + l + 2)) =
      ⟨k + l + 1, by omega⟩ :=
    Fin.ext (by simp)
  rw [h0, h1]
  simp

/-- Updating a nonzero prefix coordinate `i` (`i < n - d`) to `0` decreases `weightSuffix`
by `1` when the last `d` coordinates equal `a`. -/
theorem weightSuffix_update_prefix_zero {n d q : ℕ} [NeZero q] {hd : d ≤ n}
    {a : Fin d → Fin q} {x : Fin n → Fin q} {i : Fin n} (hi : i.1 < n - d)
    (hxi : x i ≠ 0) (hsuf : ∀ j : Fin d, x ⟨n - d + j.1, by omega⟩ = a j) :
    weightSuffix hd a (Function.update x i 0) + 1 = weightSuffix hd a x := by
  have hsuf' : ∀ j : Fin d, Function.update x i 0 ⟨n - d + j.1, by omega⟩ = a j := by
    intro j
    have hne : (⟨n - d + j.1, by omega⟩ : Fin n) ≠ i := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne]
    exact hsuf j
  have hfilt :
      (Finset.univ.filter fun m : Fin n ↦ m.1 < n - d ∧ Function.update x i 0 m ≠ 0) =
        (Finset.univ.filter fun m : Fin n ↦ m.1 < n - d ∧ x m ≠ 0).erase i := by
    ext m
    by_cases hm : m = i
    · subst hm; simp
    · simp [hm]
  have hmem : i ∈ Finset.univ.filter fun m : Fin n ↦ m.1 < n - d ∧ x m ≠ 0 := by
    simp [hi, hxi]
  rw [weightSuffix_eq_card_of_eq hsuf', weightSuffix_eq_card_of_eq hsuf, hfilt,
    Finset.card_erase_add_one hmem]

/-- Updating a nonzero prefix coordinate `i` (`i < k + l`) to `0` decreases the `d = 1`
`weightSuffix` by `1`. -/
theorem weightSuffix_one_update_prefix_zero {k l q : ℕ} [NeZero q] {c : Fin q}
    {x : Fin (k + l + 1) → Fin q} {i : Fin (k + l + 1)} (hi : i.1 < k + l)
    (hxi : x i ≠ 0) (hx : x (Fin.last (k + l)) = c) :
    weightSuffix (d := 1) (by omega) (fun _ ↦ c) (Function.update x i 0) + 1 =
      weightSuffix (d := 1) (by omega) (fun _ ↦ c) x :=
  weightSuffix_update_prefix_zero (hd := by omega) (by omega) hxi (suffix_one_iff.mpr hx)

/-- Updating a nonzero prefix coordinate `i` (`i < k + l`) to `0` decreases the `d = 2`
`weightSuffix` by `1`. -/
theorem weightSuffix_two_update_prefix_zero {k l q : ℕ} [NeZero q] {u v : Fin q}
    {x : Fin (k + l + 2) → Fin q} {i : Fin (k + l + 2)} (hi : i.1 < k + l)
    (hxi : x i ≠ 0) (hu : x ⟨k + l, by omega⟩ = u) (hv : x ⟨k + l + 1, by omega⟩ = v) :
    weightSuffix (d := 2) (by omega) ![u, v] (Function.update x i 0) + 1 =
      weightSuffix (d := 2) (by omega) ![u, v] x :=
  weightSuffix_update_prefix_zero (hd := by omega) (by omega) hxi
    (suffix_two_iff.mpr ⟨hu, hv⟩)

/-- Two vertices agreeing on `[0, n - d)` with matching suffixes `a` and `b` have equal
`weightSuffix`. -/
theorem weightSuffix_congr_prefix {n d q : ℕ} [NeZero q] {hd : d ≤ n}
    {a b : Fin d → Fin q} {x y : Fin n → Fin q}
    (hpre : ∀ m : Fin n, m.1 < n - d → x m = y m)
    (hxa : ∀ j : Fin d, x ⟨n - d + j.1, by omega⟩ = a j)
    (hyb : ∀ j : Fin d, y ⟨n - d + j.1, by omega⟩ = b j) :
    weightSuffix hd a x = weightSuffix hd b y := by
  rw [weightSuffix_eq_card_of_eq hxa, weightSuffix_eq_card_of_eq hyb]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hm, hxm⟩ ↦ ⟨hm, hpre m hm ▸ hxm⟩,
    fun ⟨hm, hym⟩ ↦ ⟨hm, (hpre m hm).symm ▸ hym⟩⟩

/-- Updating the last coordinate of `x : Fin (k + l + 1) → Fin q` preserves
`weightSuffix (d := 1)` with the updated suffix value. -/
theorem weightSuffix_one_update_last {k l q : ℕ} [NeZero q] {c c' : Fin q}
    {x : Fin (k + l + 1) → Fin q} (hx : x (Fin.last (k + l)) = c) :
    weightSuffix (d := 1) (by omega) (fun _ ↦ c')
      (Function.update x (Fin.last (k + l)) c') =
      weightSuffix (d := 1) (by omega) (fun _ ↦ c) x := by
  refine (weightSuffix_congr_prefix (fun m hm ↦ ?_) (suffix_one_iff.mpr hx)
    (suffix_one_iff.mpr ?_)).symm
  · have hne : m ≠ Fin.last (k + l) := Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
    rw [Function.update_of_ne hne]
  · rw [Function.update_self]

/-- Updating coordinate `k + l` of `x : Fin (k + l + 2) → Fin q` preserves `weightSuffix`
when the new suffix is `![u', v]`. -/
theorem weightSuffix_two_update_fst {k l q : ℕ} [NeZero q] {u u' v : Fin q}
    {x : Fin (k + l + 2) → Fin q}
    (hu : x ⟨k + l, by omega⟩ = u) (hv : x ⟨k + l + 1, by omega⟩ = v) :
    weightSuffix (d := 2) (by omega) ![u', v]
      (Function.update x ⟨k + l, by omega⟩ u') =
      weightSuffix (d := 2) (by omega) ![u, v] x := by
  have h10_ne : (⟨k + l, by omega⟩ : Fin (k + l + 2)) ≠ ⟨k + l + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  refine (weightSuffix_congr_prefix (fun m hm ↦ ?_) (suffix_two_iff.mpr ⟨hu, hv⟩)
    (suffix_two_iff.mpr ⟨?_, ?_⟩)).symm
  · have hne : m ≠ ⟨k + l, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne]
  · rw [Function.update_self]
  · rw [Function.update_of_ne h10_ne.symm, hv]

/-- Updating coordinate `k + l + 1` of `x : Fin (k + l + 2) → Fin q` preserves
`weightSuffix` when the new suffix is `![u, v']`. -/
theorem weightSuffix_two_update_snd {k l q : ℕ} [NeZero q] {u v v' : Fin q}
    {x : Fin (k + l + 2) → Fin q}
    (hu : x ⟨k + l, by omega⟩ = u) (hv : x ⟨k + l + 1, by omega⟩ = v) :
    weightSuffix (d := 2) (by omega) ![u, v']
      (Function.update x ⟨k + l + 1, by omega⟩ v') =
      weightSuffix (d := 2) (by omega) ![u, v] x := by
  have h10_ne : (⟨k + l, by omega⟩ : Fin (k + l + 2)) ≠ ⟨k + l + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  refine (weightSuffix_congr_prefix (fun m hm ↦ ?_) (suffix_two_iff.mpr ⟨hu, hv⟩)
    (suffix_two_iff.mpr ⟨?_, ?_⟩)).symm
  · have hne : m ≠ ⟨k + l + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Function.update_of_ne hne]
  · rw [Function.update_of_ne h10_ne, hu]
  · rw [Function.update_self]

/-- If `weightSuffix hd a x = 1`, then `x` matches `a` on the last `d` coordinates and has a
unique nonzero coordinate strictly before `n - d`. -/
theorem exists_unique_of_weightSuffix_eq_one {n d q : ℕ} [NeZero q] {hd : d ≤ n}
    {a : Fin d → Fin q} {x : Fin n → Fin q} (hx : weightSuffix hd a x = 1) :
    (∀ j : Fin d, x ⟨n - d + j.1, by omega⟩ = a j) ∧
      ∃ m₀ : Fin n, m₀.1 < n - d ∧ x m₀ ≠ 0 ∧
        ∀ m : Fin n, m.1 < n - d → m ≠ m₀ → x m = 0 := by
  have hpos : 0 < weightSuffix hd a x := by omega
  obtain ⟨hsuf, _⟩ := weightSuffix_pos_iff.mp hpos
  rw [weightSuffix_eq_card_of_eq hsuf, Finset.card_eq_one] at hx
  obtain ⟨m₀, hm₀⟩ := hx
  have hm₀_mem : m₀ ∈ Finset.univ.filter fun m : Fin n ↦ m.1 < n - d ∧ x m ≠ 0 := by
    rw [hm₀]; exact Finset.mem_singleton_self m₀
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₀_mem
  refine ⟨hsuf, m₀, hm₀_mem.1, hm₀_mem.2, fun m hm hne ↦ ?_⟩
  by_contra hxm
  have hmem : m ∈ Finset.univ.filter fun i : Fin n ↦ i.1 < n - d ∧ x i ≠ 0 := by
    simp [hm, hxm]
  rw [hm₀, Finset.mem_singleton] at hmem
  exact hne hmem

end WeightSuffixHelpers

private lemma mem_neighborBootstrapStep_two_of_two_adj {n q : ℕ}
    {B : Finset (Fin n → Fin q)} {x y₁ y₂ : Fin n → Fin q}
    (hne : y₁ ≠ y₂) (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B)
    (h₁ : (uniformHammingGraph n q).Adj x y₁)
    (h₂ : (uniformHammingGraph n q).Adj x y₂) :
    x ∈ (uniformHammingGraph n q).neighborBootstrapStep 2 B := by
  rw [mem_neighborBootstrapStep]
  right
  have hsub : ({y₁, y₂} : Finset (Fin n → Fin q)) ⊆
      B.filter ((uniformHammingGraph n q).Adj x) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hy₁, h₁⟩
    · exact Finset.mem_filter.mpr ⟨hy₂, h₂⟩
  calc
    2 = ({y₁, y₂} : Finset (Fin n → Fin q)).card := (Finset.card_pair hne).symm
    _ ≤ #{w ∈ B | (uniformHammingGraph n q).Adj x w} := Finset.card_le_card hsub

private lemma mem_neighborBootstrapSet_succ_of_weightSuffix_eq {n d q : ℕ} [NeZero q]
    {hd : d ≤ n} {a : Fin d → Fin q} {S : Finset (Fin n → Fin q)} {t w : ℕ}
    (hw : 2 ≤ w)
    (ih : ∀ y : Fin n → Fin q, weightSuffix hd a y = w - 1 →
      y ∈ (uniformHammingGraph n q).neighborBootstrapSet 2 S t)
    {x : Fin n → Fin q} (hx : weightSuffix hd a x = w) :
    x ∈ (uniformHammingGraph n q).neighborBootstrapSet 2 S (t + 1) := by
  have hpos : 0 < weightSuffix hd a x := by omega
  obtain ⟨hsuf, _⟩ := weightSuffix_pos_iff.mp hpos
  have hcard : 1 < #{m : Fin n | m.1 < n - d ∧ x m ≠ 0} := by
    rw [← weightSuffix_eq_card_of_eq (hd := hd) hsuf, hx]; omega
  obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
  let y₁ := Function.update x m₁ 0
  let y₂ := Function.update x m₂ 0
  have hyne : y₁ ≠ y₂ := by
    intro heq
    have hval := congrFun heq m₁
    dsimp [y₁, y₂] at hval
    rw [Function.update_self, Function.update_of_ne hne] at hval
    exact hm₁.2 hval.symm
  have hw₁ : weightSuffix hd a y₁ = w - 1 := by
    have := weightSuffix_update_prefix_zero (hd := hd) hm₁.1 hm₁.2 hsuf
    dsimp [y₁] at *; omega
  have hw₂ : weightSuffix hd a y₂ = w - 1 := by
    have := weightSuffix_update_prefix_zero (hd := hd) hm₂.1 hm₂.2 hsuf
    dsimp [y₂] at *; omega
  rw [neighborBootstrapSet_succ]
  exact mem_neighborBootstrapStep_two_of_two_adj hyne (ih y₁ hw₁) (ih y₂ hw₂)
    (adj_uniformHammingGraph_update x m₁ (Ne.symm hm₁.2))
    (adj_uniformHammingGraph_update x m₂ (Ne.symm hm₂.2))

private lemma mem_neighborBootstrapSet_of_weightSuffix_le {n d q : ℕ} [NeZero q]
    {hd : d ≤ n} {a : Fin d → Fin q} {S : Finset (Fin n → Fin q)} (off : ℕ)
    (hbase : ∀ x : Fin n → Fin q, weightSuffix hd a x = 1 →
      x ∈ (uniformHammingGraph n q).neighborBootstrapSet 2 S (off + 1)) :
    ∀ {t : ℕ} {x : Fin n → Fin q},
      1 ≤ weightSuffix hd a x → weightSuffix hd a x ≤ t - off →
      x ∈ (uniformHammingGraph n q).neighborBootstrapSet 2 S t := by
  intro t
  induction t with
  | zero =>
    intro x h1 h2
    omega
  | succ t ih =>
    intro x h1 h2
    by_cases hle : weightSuffix hd a x ≤ t - off
    · rw [neighborBootstrapSet_succ]
      exact subset_neighborBootstrapStep 2 _ (ih h1 hle)
    · by_cases hteq : t = off
      · subst hteq
        exact hbase x (by omega)
      · have hgt : 2 ≤ weightSuffix hd a x := by omega
        refine mem_neighborBootstrapSet_succ_of_weightSuffix_eq (w := weightSuffix hd a x)
          hgt (fun y hy ↦ ih (by omega) (by omega)) rfl

section ST1

/-- Lemma `ST1` (`main.tex:386`): starting from `[*]^k [0]^l ∪ [0]^k [*]^l`, every vertex of
weight at most `t + 1` is infected within `t` steps. -/
theorem mem_neighborBootstrapSet_prefix_suffix_of_weight_le
    {k l q : ℕ} [NeZero q] {t : ℕ} {x : Fin (k + l) → Fin q}
    (hx : weight x ≤ t + 1) :
    x ∈ (uniformHammingGraph (k + l) q).neighborBootstrapSet 2
      ((prefixStarCube k l q).vertFinset ∪ (suffixStarCube k l q).vertFinset) t := by
  induction t generalizing x with
  | zero =>
    rw [neighborBootstrapSet_zero, Finset.mem_union,
      HammingSubcube.mem_vertFinset_iff, HammingSubcube.mem_vertFinset_iff,
      mem_verts_prefixStarCube, mem_verts_suffixStarCube]
    by_cases h0 : ∀ i : Fin (k + l), x i = 0
    · left; intro i _; exact h0 i
    · push Not at h0
      obtain ⟨i, hi⟩ := h0
      rw [weight_def] at hx
      have hsub : ∀ j : Fin (k + l), x j ≠ 0 → j = i := by
        intro j hj
        exact Finset.card_le_one.mp hx j (by simp [hj]) i (by simp [hi])
      by_cases hik : i.1 < k
      · left; intro j hj
        by_contra hj0
        have hjeq := hsub j hj0
        omega
      · right; intro j hj
        by_contra hj0
        have hjeq := hsub j hj0
        omega
  | succ t ih =>
    rw [neighborBootstrapSet_succ]
    by_cases hle : weight x ≤ t + 1
    · exact subset_neighborBootstrapStep 2 _ (ih hle)
    · have hwt : weight x = t + 2 := by omega
      have hgt : 1 < #{i : Fin (k + l) | x i ≠ 0} := by
        rw [← weight_def, hwt]; omega
      obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hgt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      let y₁ := Function.update x i₁ 0
      let y₂ := Function.update x i₂ 0
      have hyne : y₁ ≠ y₂ := by
        intro heq
        have hval := congrFun heq i₁
        dsimp [y₁, y₂] at hval
        rw [Function.update_self, Function.update_of_ne hne] at hval
        exact hi₁ hval.symm
      have hy₁w : weight y₁ ≤ t + 1 := by
        have := weight_update_zero hi₁
        dsimp [y₁] at *; omega
      have hy₂w : weight y₂ ≤ t + 1 := by
        have := weight_update_zero hi₂
        dsimp [y₂] at *; omega
      exact mem_neighborBootstrapStep_two_of_two_adj hyne (ih hy₁w) (ih hy₂w)
        (adj_uniformHammingGraph_update x i₁ (Ne.symm hi₁))
        (adj_uniformHammingGraph_update x i₂ (Ne.symm hi₂))

end ST1

section ST2

private lemma mem_prefixStarCube_one_union {k l q : ℕ} [NeZero q] (i : Fin q)
    (y : Fin (k + l + 1) → Fin q)
    (hpre : ∀ m : Fin (k + l + 1), k ≤ m.1 → m.1 < k + l → y m = 0)
    (hlast : y (Fin.last (k + l)) = 0) :
    y ∈ (prefixStarCube k (l + 1) q).vertFinset ∪
      (middleStarCubeOne k l q i).vertFinset := by
  rw [Finset.mem_union, HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube]
  left
  intro m hm
  by_cases hmlt : m.1 < k + l
  · exact hpre m hm hmlt
  · have hm_lt : m.1 < k + l + 1 := m.isLt
    have hm_eq : m = Fin.last (k + l) := Fin.ext (by simp; omega)
    rw [hm_eq]; exact hlast

private lemma mem_middleStarCubeOne_union {k l q : ℕ} [NeZero q] (i : Fin q)
    (y : Fin (k + l + 1) → Fin q)
    (hpre : ∀ m : Fin (k + l + 1), m.1 < k → y m = 0)
    (hlast : y (Fin.last (k + l)) = i) :
    y ∈ (prefixStarCube k (l + 1) q).vertFinset ∪
      (middleStarCubeOne k l q i).vertFinset := by
  rw [Finset.mem_union, HammingSubcube.mem_vertFinset_iff, HammingSubcube.mem_vertFinset_iff,
    mem_verts_middleStarCubeOne]
  right
  exact ⟨hpre, hlast⟩

/-- Part (a) of Lemma `ST2` (`main.tex:405`): `[0]^{k+l}* ⊆ A_t` for all `t ≥ 1`. -/
theorem mem_neighborBootstrapSet_prefix_middleOne_of_prefix_zero
    {k l q : ℕ} [NeZero q] {i : Fin q} (hi : i ≠ 0) {t : ℕ} (ht : 1 ≤ t)
    {x : Fin (k + l + 1) → Fin q}
    (hx : ∀ m : Fin (k + l + 1), m.1 < k + l → x m = 0) :
    x ∈ (uniformHammingGraph (k + l + 1) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 1) q).vertFinset ∪
        (middleStarCubeOne k l q i).vertFinset) t := by
  refine neighborBootstrapSet_mono_time 2 _ ht ?_
  rw [neighborBootstrapSet_succ, neighborBootstrapSet_zero]
  set c := x (Fin.last (k + l))
  by_cases hc0 : c = 0
  · exact subset_neighborBootstrapStep 2 _
      (mem_prefixStarCube_one_union i x (fun m _ hmlt ↦ hx m hmlt) hc0)
  · by_cases hci : c = i
    · exact subset_neighborBootstrapStep 2 _
        (mem_middleStarCubeOne_union i x (fun m hm ↦ hx m (by omega)) hci)
    · let y₁ := Function.update x (Fin.last (k + l)) 0
      let y₂ := Function.update x (Fin.last (k + l)) i
      have hyne : y₁ ≠ y₂ := by
        intro heq
        have hval := congrFun heq (Fin.last (k + l))
        dsimp [y₁, y₂] at hval; simp at hval; exact hi hval.symm
      have hy₁ := mem_prefixStarCube_one_union i y₁
        (fun m _ hmlt ↦ by
          have hne : m ≠ Fin.last (k + l) := Fin.ne_of_lt (by simpa [Fin.lt_def] using hmlt)
          dsimp [y₁]; rw [Function.update_of_ne hne]; exact hx m hmlt)
        (by dsimp [y₁]; rw [Function.update_self])
      have hy₂ := mem_middleStarCubeOne_union i y₂
        (fun m hm ↦ by
          have hne : m ≠ Fin.last (k + l) := Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
          dsimp [y₂]; rw [Function.update_of_ne hne]; exact hx m (by omega))
        (by dsimp [y₂]; rw [Function.update_self])
      exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁ hy₂
        (adj_uniformHammingGraph_update x (Fin.last (k + l)) (Ne.symm hc0))
        (adj_uniformHammingGraph_update x (Fin.last (k + l)) (Ne.symm hci))

/-- Part (b) of Lemma `ST2` (`main.tex:405`): for `j ∈ {0, i}`, vertices with
`1 ≤ ‖x‖^j ≤ t` are infected by time `t`. -/
theorem mem_neighborBootstrapSet_prefix_middleOne_of_weightSuffix_mem
    {k l q : ℕ} [NeZero q] {i : Fin q} (hi : i ≠ 0) {t : ℕ} {j : Fin q}
    (hj : j = 0 ∨ j = i) {x : Fin (k + l + 1) → Fin q}
    (h1 : 1 ≤ weightSuffix (d := 1) (by omega) (fun _ ↦ j) x)
    (h2 : weightSuffix (d := 1) (by omega) (fun _ ↦ j) x ≤ t) :
    x ∈ (uniformHammingGraph (k + l + 1) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 1) q).vertFinset ∪
        (middleStarCubeOne k l q i).vertFinset) t := by
  refine mem_neighborBootstrapSet_of_weightSuffix_le (off := 0) (fun y hy ↦ ?_) h1
    (by simpa using h2)
  obtain ⟨hsuf, m₀, hm₀_lt, hm₀_ne, hm₀_uniq⟩ := exists_unique_of_weightSuffix_eq_one hy
  have hylast : y (Fin.last (k + l)) = j := suffix_one_iff.mp hsuf
  have hm₀_lt' : m₀.1 < k + l := by omega
  have hne_last_m₀ : Fin.last (k + l) ≠ m₀ :=
    Fin.ne_of_gt (by simp [Fin.lt_def]; omega)
  rw [neighborBootstrapSet_succ, neighborBootstrapSet_zero]
  rcases hj with hj0 | hji
  · have hylast0 : y (Fin.last (k + l)) = 0 := hylast.trans hj0
    by_cases hm₀k : m₀.1 < k
    · exact subset_neighborBootstrapStep 2 _
        (mem_prefixStarCube_one_union i y
          (fun m hm hmlt ↦ hm₀_uniq m (by omega) (fun h ↦ by subst h; omega)) hylast0)
    · let y₁ := Function.update y m₀ 0
      let y₂ := Function.update y (Fin.last (k + l)) i
      have hyne : y₁ ≠ y₂ := by
        intro heq
        have hval := congrFun heq (Fin.last (k + l))
        dsimp [y₁, y₂] at hval
        rw [Function.update_of_ne hne_last_m₀, hylast0, Function.update_self] at hval
        exact hi hval.symm
      have hy₁ := mem_prefixStarCube_one_union i y₁
        (fun m _ hmlt ↦ by
          by_cases hmm₀ : m = m₀
          · subst hmm₀; dsimp [y₁]; rw [Function.update_self]
          · dsimp [y₁]; rw [Function.update_of_ne hmm₀]; exact hm₀_uniq m (by omega) hmm₀)
        (by dsimp [y₁]; rw [Function.update_of_ne hne_last_m₀, hylast0])
      have hy₂ := mem_middleStarCubeOne_union i y₂
        (fun m hm ↦ by
          have hne_last : m ≠ Fin.last (k + l) := Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
          have hne_m₀ : m ≠ m₀ := fun h ↦ by subst h; omega
          dsimp [y₂]; rw [Function.update_of_ne hne_last]; exact hm₀_uniq m (by omega) hne_m₀)
        (by dsimp [y₂]; rw [Function.update_self])
      exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁ hy₂
        (adj_uniformHammingGraph_update y m₀ (Ne.symm hm₀_ne))
        (adj_uniformHammingGraph_update y (Fin.last (k + l)) (by rw [hylast0]; exact hi))
  · have hylasti : y (Fin.last (k + l)) = i := hylast.trans hji
    by_cases hm₀k : m₀.1 < k
    · let y₁ := Function.update y m₀ 0
      let y₂ := Function.update y (Fin.last (k + l)) 0
      have hyne : y₁ ≠ y₂ := by
        intro heq
        have hval := congrFun heq (Fin.last (k + l))
        dsimp [y₁, y₂] at hval
        rw [Function.update_of_ne hne_last_m₀, hylasti, Function.update_self] at hval
        exact hi hval
      have hy₁ := mem_middleStarCubeOne_union i y₁
        (fun m hm ↦ by
          by_cases hmm₀ : m = m₀
          · subst hmm₀; dsimp [y₁]; rw [Function.update_self]
          · dsimp [y₁]; rw [Function.update_of_ne hmm₀]; exact hm₀_uniq m (by omega) hmm₀)
        (by dsimp [y₁]; rw [Function.update_of_ne hne_last_m₀, hylasti])
      have hy₂ := mem_prefixStarCube_one_union i y₂
        (fun m _ hmlt ↦ by
          have hne_last : m ≠ Fin.last (k + l) := Fin.ne_of_lt (by simp [Fin.lt_def]; omega)
          have hne_m₀ : m ≠ m₀ := fun h ↦ by subst h; omega
          dsimp [y₂]; rw [Function.update_of_ne hne_last]; exact hm₀_uniq m (by omega) hne_m₀)
        (by dsimp [y₂]; rw [Function.update_self])
      exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁ hy₂
        (adj_uniformHammingGraph_update y m₀ (Ne.symm hm₀_ne))
        (adj_uniformHammingGraph_update y (Fin.last (k + l)) (by rw [hylasti]; exact hi.symm))
    · exact subset_neighborBootstrapStep 2 _
        (mem_middleStarCubeOne_union i y
          (fun m hm ↦ hm₀_uniq m (by omega) (fun h ↦ by subst h; omega)) hylasti)

/-- Part (c) of Lemma `ST2` (`main.tex:405`): for `j ∉ {0, i}`, vertices with
`1 ≤ ‖x‖^j ≤ t - 1` are infected by time `t`. -/
theorem mem_neighborBootstrapSet_prefix_middleOne_of_weightSuffix_ne
    {k l q : ℕ} [NeZero q] {i : Fin q} (hi : i ≠ 0) {t : ℕ} {j : Fin q}
    (hj0 : j ≠ 0) (hji : j ≠ i) {x : Fin (k + l + 1) → Fin q}
    (h1 : 1 ≤ weightSuffix (d := 1) (by omega) (fun _ ↦ j) x)
    (h2 : weightSuffix (d := 1) (by omega) (fun _ ↦ j) x ≤ t - 1) :
    x ∈ (uniformHammingGraph (k + l + 1) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 1) q).vertFinset ∪
        (middleStarCubeOne k l q i).vertFinset) t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hpos : 0 < weightSuffix (d := 1) (by omega) (fun _ ↦ j) x := by omega
  obtain ⟨hsuf, _⟩ := weightSuffix_pos_iff.mp hpos
  have hxlast : x (Fin.last (k + l)) = j := suffix_one_iff.mp hsuf
  let y₁ := Function.update x (Fin.last (k + l)) 0
  let y₂ := Function.update x (Fin.last (k + l)) i
  have hyne : y₁ ≠ y₂ := by
    intro heq
    have hval := congrFun heq (Fin.last (k + l))
    dsimp [y₁, y₂] at hval; simp at hval; exact hi hval.symm
  have hw₁ : weightSuffix (d := 1) (by omega) (fun _ ↦ 0) y₁ =
      weightSuffix (d := 1) (by omega) (fun _ ↦ j) x :=
    weightSuffix_one_update_last hxlast
  have hw₂ : weightSuffix (d := 1) (by omega) (fun _ ↦ i) y₂ =
      weightSuffix (d := 1) (by omega) (fun _ ↦ j) x :=
    weightSuffix_one_update_last hxlast
  have hy₁ := mem_neighborBootstrapSet_prefix_middleOne_of_weightSuffix_mem hi (Or.inl rfl)
    (by omega) (by omega : weightSuffix (d := 1) (by omega) (fun _ ↦ 0) y₁ ≤ s)
  have hy₂ := mem_neighborBootstrapSet_prefix_middleOne_of_weightSuffix_mem hi (Or.inr rfl)
    (by omega) (by omega : weightSuffix (d := 1) (by omega) (fun _ ↦ i) y₂ ≤ s)
  rw [neighborBootstrapSet_succ]
  exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁ hy₂
    (adj_uniformHammingGraph_update x (Fin.last (k + l)) (by rw [hxlast]; exact hj0.symm))
    (adj_uniformHammingGraph_update x (Fin.last (k + l)) (by rw [hxlast]; exact hji.symm))

/-- Lemma `ST2` (`main.tex:402`, combined form): starting from
`[*]^k [0]^{l+1} ∪ [0]^k [*]^l i` (`i ≠ 0`), at any time `t ≥ 1` the infected set contains
`[0]^{k+l}*`, `{x : 1 ≤ ‖x‖^j ≤ t}` for `j ∈ {0, i}`, and `{x : 1 ≤ ‖x‖^j ≤ t - 1}` for
`j ∉ {0, i}`. -/
theorem mem_neighborBootstrapSet_prefix_middleOne
    {k l q : ℕ} [NeZero q] {i : Fin q} (hi : i ≠ 0) {t : ℕ} (ht : 1 ≤ t)
    {x : Fin (k + l + 1) → Fin q}
    (hx : (∀ m : Fin (k + l + 1), m.1 < k + l → x m = 0) ∨
      (∃ j : Fin q, (j = 0 ∨ j = i) ∧
        1 ≤ weightSuffix (d := 1) (by omega) (fun _ ↦ j) x ∧
        weightSuffix (d := 1) (by omega) (fun _ ↦ j) x ≤ t) ∨
      (∃ j : Fin q, j ≠ 0 ∧ j ≠ i ∧
        1 ≤ weightSuffix (d := 1) (by omega) (fun _ ↦ j) x ∧
        weightSuffix (d := 1) (by omega) (fun _ ↦ j) x ≤ t - 1)) :
    x ∈ (uniformHammingGraph (k + l + 1) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 1) q).vertFinset ∪
        (middleStarCubeOne k l q i).vertFinset) t := by
  rcases hx with hpre | ⟨j, hj, h1, h2⟩ | ⟨j, hj0, hji, h1, h2⟩
  · exact mem_neighborBootstrapSet_prefix_middleOne_of_prefix_zero hi ht hpre
  · exact mem_neighborBootstrapSet_prefix_middleOne_of_weightSuffix_mem hi hj h1 h2
  · exact mem_neighborBootstrapSet_prefix_middleOne_of_weightSuffix_ne hi hj0 hji h1 h2

end ST2

section ST3

private lemma mem_prefixStarCube_two_union {k l q : ℕ} [NeZero q] (a b : Fin q)
    (y : Fin (k + l + 2) → Fin q)
    (hpre : ∀ m : Fin (k + l + 2), k ≤ m.1 → m.1 < k + l → y m = 0)
    (hu : y ⟨k + l, by omega⟩ = 0) (hv : y ⟨k + l + 1, by omega⟩ = 0) :
    y ∈ (prefixStarCube k (l + 2) q).vertFinset ∪
      (middleStarCubeTwo k l q a b).vertFinset := by
  rw [Finset.mem_union, HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube]
  left
  intro m hm
  by_cases hmlt : m.1 < k + l
  · exact hpre m hm hmlt
  · by_cases hmkl : m.1 = k + l
    · have hm_eq : m = ⟨k + l, by omega⟩ := Fin.ext hmkl
      rw [hm_eq]; exact hu
    · have hm_lt : m.1 < k + l + 2 := m.isLt
      have hm_eq : m = ⟨k + l + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hm_eq]; exact hv

private lemma mem_middleStarCubeTwo_union {k l q : ℕ} [NeZero q] (a b : Fin q)
    (y : Fin (k + l + 2) → Fin q)
    (hpre : ∀ m : Fin (k + l + 2), m.1 < k → y m = 0)
    (hu : y ⟨k + l, by omega⟩ = a) (hv : y ⟨k + l + 1, by omega⟩ = b) :
    y ∈ (prefixStarCube k (l + 2) q).vertFinset ∪
      (middleStarCubeTwo k l q a b).vertFinset := by
  rw [Finset.mem_union, HammingSubcube.mem_vertFinset_iff, HammingSubcube.mem_vertFinset_iff,
    mem_verts_middleStarCubeTwo]
  right
  exact ⟨hpre, hu, hv⟩

private lemma prefix_zero_update_lastTwo {k l q : ℕ} [NeZero q]
    {x : Fin (k + l + 2) → Fin q}
    (hpre : ∀ m : Fin (k + l + 2), m.1 < k + l → x m = 0)
    (i : Fin (k + l + 2)) (hi : k + l ≤ i.1) (c : Fin q) :
    ∀ m : Fin (k + l + 2), m.1 < k + l → Function.update x i c m = 0 := by
  intro m hm
  have hne : m ≠ i := fun h ↦ by subst h; omega
  rw [Function.update_of_ne hne]
  exact hpre m hm

private lemma prefix_zero_update_unique {k l q : ℕ} [NeZero q]
    {y : Fin (k + l + 2) → Fin q} {m₀ : Fin (k + l + 2)}
    (huniq : ∀ m : Fin (k + l + 2), m.1 < (k + l + 2) - 2 → m ≠ m₀ → y m = 0) :
    ∀ m : Fin (k + l + 2), m.1 < k + l → Function.update y m₀ 0 m = 0 := by
  intro m hm
  by_cases hmm₀ : m = m₀
  · subst hmm₀; rw [Function.update_self]
  · rw [Function.update_of_ne hmm₀]; exact huniq m (by omega) hmm₀

/-- Lemma `ST3` at `t = 1` (`main.tex:424`): `[0]^{k+l} 0 0`, `[0]^{k+l} 0 b`, `[0]^{k+l} a 0`,
and `[0]^{k+l} a b` are infected at time `1`. -/
theorem mem_neighborBootstrapSet_prefix_middleTwo_one
    {k l q : ℕ} [NeZero q] {a b : Fin q} (ha : a ≠ 0) (hb : b ≠ 0)
    {x : Fin (k + l + 2) → Fin q}
    (hpre : ∀ m : Fin (k + l + 2), m.1 < k + l → x m = 0)
    (hu : x ⟨k + l, by omega⟩ = 0 ∨ x ⟨k + l, by omega⟩ = a)
    (hv : x ⟨k + l + 1, by omega⟩ = 0 ∨ x ⟨k + l + 1, by omega⟩ = b) :
    x ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) 1 := by
  have h10_ne : (⟨k + l, by omega⟩ : Fin (k + l + 2)) ≠ ⟨k + l + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [neighborBootstrapSet_succ, neighborBootstrapSet_zero]
  rcases hu with hu0 | hua <;> rcases hv with hv0 | hvb
  · exact subset_neighborBootstrapStep 2 _
      (mem_prefixStarCube_two_union a b x (fun m _ hmlt ↦ hpre m hmlt) hu0 hv0)
  · let y₁ := Function.update x ⟨k + l + 1, by omega⟩ 0
    let y₂ := Function.update x ⟨k + l, by omega⟩ a
    have hyne : y₁ ≠ y₂ := by
      intro heq
      have hval := congrFun heq ⟨k + l, by omega⟩
      dsimp [y₁, y₂] at hval
      rw [Function.update_of_ne h10_ne, hu0, Function.update_self] at hval
      exact ha hval.symm
    have hy₁ := mem_prefixStarCube_two_union a b y₁
      (fun m _ hmlt ↦ prefix_zero_update_lastTwo hpre _ (by dsimp; omega) 0 m hmlt)
      (by dsimp [y₁]; rw [Function.update_of_ne h10_ne, hu0])
      (by dsimp [y₁]; rw [Function.update_self])
    have hy₂ := mem_middleStarCubeTwo_union a b y₂
      (fun m hm ↦ prefix_zero_update_lastTwo hpre _ (by dsimp; omega) a m (by omega))
      (by dsimp [y₂]; rw [Function.update_self])
      (by dsimp [y₂]; rw [Function.update_of_ne h10_ne.symm, hvb])
    exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁ hy₂
      (adj_uniformHammingGraph_update x ⟨k + l + 1, by omega⟩ (by rw [hvb]; exact hb.symm))
      (adj_uniformHammingGraph_update x ⟨k + l, by omega⟩ (by rw [hu0]; exact ha))
  · let y₁ := Function.update x ⟨k + l, by omega⟩ 0
    let y₂ := Function.update x ⟨k + l + 1, by omega⟩ b
    have hyne : y₁ ≠ y₂ := by
      intro heq
      have hval := congrFun heq ⟨k + l, by omega⟩
      dsimp [y₁, y₂] at hval
      rw [Function.update_self, Function.update_of_ne h10_ne, hua] at hval
      exact ha hval.symm
    have hy₁ := mem_prefixStarCube_two_union a b y₁
      (fun m _ hmlt ↦ prefix_zero_update_lastTwo hpre _ (by dsimp; omega) 0 m hmlt)
      (by dsimp [y₁]; rw [Function.update_self])
      (by dsimp [y₁]; rw [Function.update_of_ne h10_ne.symm, hv0])
    have hy₂ := mem_middleStarCubeTwo_union a b y₂
      (fun m hm ↦ prefix_zero_update_lastTwo hpre _ (by dsimp; omega) b m (by omega))
      (by dsimp [y₂]; rw [Function.update_of_ne h10_ne, hua])
      (by dsimp [y₂]; rw [Function.update_self])
    exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁ hy₂
      (adj_uniformHammingGraph_update x ⟨k + l, by omega⟩ (by rw [hua]; exact ha.symm))
      (adj_uniformHammingGraph_update x ⟨k + l + 1, by omega⟩ (by rw [hv0]; exact hb))
  · exact subset_neighborBootstrapStep 2 _
      (mem_middleStarCubeTwo_union a b x (fun m hm ↦ hpre m (by omega)) hua hvb)

private lemma fin_add_ne_of_lt {n : ℕ} {m₀ : Fin n} {r : ℕ} (hr : r < n) (hm : m₀.1 < r) :
    (⟨r, hr⟩ : Fin n) ≠ m₀ := by
  intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma fin_lastTwo_ne {k l : ℕ} :
    (⟨k + l, by omega⟩ : Fin (k + l + 2)) ≠ ⟨k + l + 1, by omega⟩ := by
  intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma mem_middleTwo_two_of_fst {k l q : ℕ} [NeZero q] {a b : Fin q}
    (ha : a ≠ 0) (hb : b ≠ 0) {x : Fin (k + l + 2) → Fin q}
    (hpre : ∀ m : Fin (k + l + 2), m.1 < k + l → x m = 0)
    (hu : x ⟨k + l, by omega⟩ = 0 ∨ x ⟨k + l, by omega⟩ = a) :
    x ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) 2 := by
  have h10_ne : (⟨k + l, by omega⟩ : Fin (k + l + 2)) ≠ ⟨k + l + 1, by omega⟩ :=
    fin_lastTwo_ne
  by_cases hv : x ⟨k + l + 1, by omega⟩ = 0 ∨ x ⟨k + l + 1, by omega⟩ = b
  · rw [neighborBootstrapSet_succ]
    exact subset_neighborBootstrapStep 2 _
      (mem_neighborBootstrapSet_prefix_middleTwo_one ha hb hpre hu hv)
  · push Not at hv
    let y₁ := Function.update x ⟨k + l + 1, by omega⟩ 0
    let y₂ := Function.update x ⟨k + l + 1, by omega⟩ b
    have hyne : y₁ ≠ y₂ := by
      intro heq
      have hval := congrFun heq ⟨k + l + 1, by omega⟩
      dsimp [y₁, y₂] at hval; simp at hval; exact hb hval.symm
    have hy₁ := mem_neighborBootstrapSet_prefix_middleTwo_one ha hb (x := y₁)
      (prefix_zero_update_lastTwo hpre ⟨k + l + 1, by omega⟩ (by dsimp; omega) 0)
      (by rcases hu with hu0 | hua
          · exact Or.inl (by dsimp [y₁]; rw [Function.update_of_ne h10_ne, hu0])
          · exact Or.inr (by dsimp [y₁]; rw [Function.update_of_ne h10_ne, hua]))
      (Or.inl (by dsimp [y₁]; rw [Function.update_self]))
    have hy₂ := mem_neighborBootstrapSet_prefix_middleTwo_one ha hb (x := y₂)
      (prefix_zero_update_lastTwo hpre ⟨k + l + 1, by omega⟩ (by dsimp; omega) b)
      (by rcases hu with hu0 | hua
          · exact Or.inl (by dsimp [y₂]; rw [Function.update_of_ne h10_ne, hu0])
          · exact Or.inr (by dsimp [y₂]; rw [Function.update_of_ne h10_ne, hua]))
      (Or.inr (by dsimp [y₂]; rw [Function.update_self]))
    rw [neighborBootstrapSet_succ]
    exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁ hy₂
      (adj_uniformHammingGraph_update x ⟨k + l + 1, by omega⟩ (Ne.symm hv.1))
      (adj_uniformHammingGraph_update x ⟨k + l + 1, by omega⟩ (Ne.symm hv.2))

private lemma mem_middleTwo_two_of_snd {k l q : ℕ} [NeZero q] {a b : Fin q}
    (ha : a ≠ 0) (hb : b ≠ 0) {x : Fin (k + l + 2) → Fin q}
    (hpre : ∀ m : Fin (k + l + 2), m.1 < k + l → x m = 0)
    (hv : x ⟨k + l + 1, by omega⟩ = 0 ∨ x ⟨k + l + 1, by omega⟩ = b) :
    x ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) 2 := by
  have h10_ne : (⟨k + l, by omega⟩ : Fin (k + l + 2)) ≠ ⟨k + l + 1, by omega⟩ :=
    fin_lastTwo_ne
  by_cases hu : x ⟨k + l, by omega⟩ = 0 ∨ x ⟨k + l, by omega⟩ = a
  · rw [neighborBootstrapSet_succ]
    exact subset_neighborBootstrapStep 2 _
      (mem_neighborBootstrapSet_prefix_middleTwo_one ha hb hpre hu hv)
  · push Not at hu
    let y₁ := Function.update x ⟨k + l, by omega⟩ 0
    let y₂ := Function.update x ⟨k + l, by omega⟩ a
    have hyne : y₁ ≠ y₂ := by
      intro heq
      have hval := congrFun heq ⟨k + l, by omega⟩
      dsimp [y₁, y₂] at hval; simp at hval; exact ha hval.symm
    have hy₁ := mem_neighborBootstrapSet_prefix_middleTwo_one ha hb (x := y₁)
      (prefix_zero_update_lastTwo hpre ⟨k + l, by omega⟩ (by dsimp; omega) 0)
      (Or.inl (by dsimp [y₁]; rw [Function.update_self]))
      (by rcases hv with hv0 | hvb
          · exact Or.inl (by dsimp [y₁]; rw [Function.update_of_ne h10_ne.symm, hv0])
          · exact Or.inr (by dsimp [y₁]; rw [Function.update_of_ne h10_ne.symm, hvb]))
    have hy₂ := mem_neighborBootstrapSet_prefix_middleTwo_one ha hb (x := y₂)
      (prefix_zero_update_lastTwo hpre ⟨k + l, by omega⟩ (by dsimp; omega) a)
      (Or.inr (by dsimp [y₂]; rw [Function.update_self]))
      (by rcases hv with hv0 | hvb
          · exact Or.inl (by dsimp [y₂]; rw [Function.update_of_ne h10_ne.symm, hv0])
          · exact Or.inr (by dsimp [y₂]; rw [Function.update_of_ne h10_ne.symm, hvb]))
    rw [neighborBootstrapSet_succ]
    exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁ hy₂
      (adj_uniformHammingGraph_update x ⟨k + l, by omega⟩ (Ne.symm hu.1))
      (adj_uniformHammingGraph_update x ⟨k + l, by omega⟩ (Ne.symm hu.2))

/-- Lemma `ST3` at `t = 2` (`main.tex:425`): the four partial faces `[0]^{k+l} 0 *`,
`[0]^{k+l} a *`, `[0]^{k+l} * 0`, and `[0]^{k+l} * b` are infected at time `2`. -/
theorem mem_neighborBootstrapSet_prefix_middleTwo_two
    {k l q : ℕ} [NeZero q] {a b : Fin q} (ha : a ≠ 0) (hb : b ≠ 0)
    {x : Fin (k + l + 2) → Fin q}
    (hpre : ∀ m : Fin (k + l + 2), m.1 < k + l → x m = 0)
    (hlast : x ⟨k + l, by omega⟩ = 0 ∨ x ⟨k + l, by omega⟩ = a ∨
      x ⟨k + l + 1, by omega⟩ = 0 ∨ x ⟨k + l + 1, by omega⟩ = b) :
    x ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) 2 := by
  rcases hlast with hu0 | hua | hv0 | hvb
  · exact mem_middleTwo_two_of_fst ha hb hpre (Or.inl hu0)
  · exact mem_middleTwo_two_of_fst ha hb hpre (Or.inr hua)
  · exact mem_middleTwo_two_of_snd ha hb hpre (Or.inl hv0)
  · exact mem_middleTwo_two_of_snd ha hb hpre (Or.inr hvb)

/-- Lemma `ST3` for `t ≥ 3` (`main.tex:426`): `[0]^{k+l} * * ⊆ A_t` for all `t ≥ 3`. -/
theorem mem_neighborBootstrapSet_prefix_middleTwo_of_prefix_zero
    {k l q : ℕ} [NeZero q] {a b : Fin q} (ha : a ≠ 0) (hb : b ≠ 0)
    {t : ℕ} (ht : 3 ≤ t) {x : Fin (k + l + 2) → Fin q}
    (hpre : ∀ m : Fin (k + l + 2), m.1 < k + l → x m = 0) :
    x ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) t := by
  refine neighborBootstrapSet_mono_time 2 _ ht ?_
  by_cases hlast : x ⟨k + l, by omega⟩ = 0 ∨ x ⟨k + l, by omega⟩ = a ∨
      x ⟨k + l + 1, by omega⟩ = 0 ∨ x ⟨k + l + 1, by omega⟩ = b
  · rw [neighborBootstrapSet_succ]
    exact subset_neighborBootstrapStep 2 _
      (mem_neighborBootstrapSet_prefix_middleTwo_two ha hb hpre hlast)
  · push Not at hlast
    let y₁ := Function.update x ⟨k + l, by omega⟩ 0
    let y₂ := Function.update x ⟨k + l + 1, by omega⟩ 0
    have hyne : y₁ ≠ y₂ := by
      intro heq
      have hval := congrFun heq ⟨k + l, by omega⟩
      have h10_ne : (⟨k + l, by omega⟩ : Fin (k + l + 2)) ≠ ⟨k + l + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      dsimp [y₁, y₂] at hval
      rw [Function.update_self, Function.update_of_ne h10_ne] at hval
      exact hlast.1 hval.symm
    have hy₁ := mem_neighborBootstrapSet_prefix_middleTwo_two ha hb (x := y₁)
      (prefix_zero_update_lastTwo hpre ⟨k + l, by omega⟩ (by dsimp; omega) 0)
      (Or.inl (by dsimp [y₁]; rw [Function.update_self]))
    have hy₂ := mem_neighborBootstrapSet_prefix_middleTwo_two ha hb (x := y₂)
      (prefix_zero_update_lastTwo hpre ⟨k + l + 1, by omega⟩ (by dsimp; omega) 0)
      (Or.inr (Or.inr (Or.inl (by dsimp [y₂]; rw [Function.update_self]))))
    rw [neighborBootstrapSet_succ]
    exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁ hy₂
      (adj_uniformHammingGraph_update x ⟨k + l, by omega⟩ (Ne.symm hlast.1))
      (adj_uniformHammingGraph_update x ⟨k + l + 1, by omega⟩ (Ne.symm hlast.2.2.1))

/-- Concrete counterexample showing `[0]^{k+l} * * ⊆ A_2` fails at `t = 2` (`main.tex:430`):
for `k = 0`, `l = 0`, `q = 3`, `a = 1`, `b = 1`, the vertex `![2, 2]` is not in `A_2`. -/
theorem not_all_lastTwo_mem_two :
    (![2, 2] : Fin (0 + 0 + 2) → Fin 3) ∉
      (uniformHammingGraph (0 + 0 + 2) 3).neighborBootstrapSet 2
        ((prefixStarCube 0 (0 + 2) 3).vertFinset ∪
          (middleStarCubeTwo 0 0 3 1 1).vertFinset) 2 := by
  let S₀ := (prefixStarCube 0 (0 + 2) 3).vertFinset
  let T₀ := (middleStarCubeTwo 0 0 3 1 1).vertFinset
  have hbase : ∀ w ∈ S₀ ∪ T₀, w 0 = w 1 ∧ w 0 ≠ 2 ∧ w 1 ≠ 2 := by
    intro w hw
    rw [Finset.mem_union, HammingSubcube.mem_vertFinset_iff,
      HammingSubcube.mem_vertFinset_iff, mem_verts_prefixStarCube,
      mem_verts_middleStarCubeTwo] at hw
    rcases hw with hwS | ⟨_, hw1, hw2⟩
    · have h0 := hwS 0 (by decide)
      have h1 := hwS 1 (by decide)
      rw [h0, h1]; decide
    · have h0 : w 0 = 1 := hw1
      have h1 : w 1 = 1 := hw2
      rw [h0, h1]; decide
  have hstep1 : ∀ y ∈ (uniformHammingGraph 2 3).neighborBootstrapSet 2 (S₀ ∪ T₀) 1,
      y 0 ≠ 2 ∧ y 1 ≠ 2 := by
    intro y hy
    rw [neighborBootstrapSet_succ, neighborBootstrapSet_zero, mem_neighborBootstrapStep] at hy
    rcases hy with hy0 | hcard
    · exact (hbase y hy0).2
    · by_contra hbad
      have hex : ∃ j : Fin 2, y j = 2 := by
        by_cases h0 : y 0 = 2
        · exact ⟨0, h0⟩
        · have h1 : y 1 = 2 := by
            by_contra h1ne; exact hbad ⟨h0, h1ne⟩
          exact ⟨1, h1⟩
      obtain ⟨j, hj⟩ := hex
      let k₀ : Fin 2 := if j = 0 then 1 else 0
      have hkj : k₀ ≠ j := by fin_cases j <;> decide
      have hsub : ((S₀ ∪ T₀).filter ((uniformHammingGraph 2 3).Adj y)) ⊆
          {fun _ ↦ y k₀} := by
        intro w hw
        rw [Finset.mem_filter] at hw
        obtain ⟨hwST, hadj⟩ := hw
        have hwprop := hbase w hwST
        rw [uniformHammingGraph_adj] at hadj
        obtain ⟨d, hdy, hagree⟩ := hadj
        have hdj : d = j := by
          by_contra hdne
          have heq := hagree j (Ne.symm hdne)
          fin_cases j
          · exact hwprop.2.1 (heq.symm.trans hj)
          · exact hwprop.2.2 (heq.symm.trans hj)
        have hwk : w k₀ = y k₀ := (hagree k₀ (hdj ▸ hkj)).symm
        rw [Finset.mem_singleton]
        funext i
        fin_cases j <;> fin_cases i
        all_goals first | exact hwk | exact hwprop.1.symm.trans hwk | exact hwprop.1.trans hwk
      have hle1 : #{w ∈ S₀ ∪ T₀ | (uniformHammingGraph 2 3).Adj y w} ≤ 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
      omega
  intro hmem
  change (![2, 2] : Fin 2 → Fin 3) ∈
    (uniformHammingGraph 2 3).neighborBootstrapSet 2 (S₀ ∪ T₀) 2 at hmem
  rw [neighborBootstrapSet_succ, mem_neighborBootstrapStep] at hmem
  rcases hmem with h1 | hcard
  · exact (hstep1 _ h1).1 (by decide)
  · have hne : ((uniformHammingGraph 2 3).neighborBootstrapSet 2 (S₀ ∪ T₀) 1 |>.filter
        ((uniformHammingGraph 2 3).Adj (![2, 2] : Fin 2 → Fin 3))).Nonempty :=
      Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) hcard)
    obtain ⟨y, hy⟩ := hne
    rw [Finset.mem_filter, uniformHammingGraph_adj] at hy
    obtain ⟨hy1, d, _, hagree⟩ := hy
    have hyprop := hstep1 y hy1
    fin_cases d
    · exact hyprop.2 ((hagree 1 (by decide)).symm.trans (by decide))
    · exact hyprop.1 ((hagree 0 (by decide)).symm.trans (by decide))

/-- Equation `(431)` of Lemma `ST3`: `1 ≤ ‖x‖^{0b} ≤ t - 1 → x ∈ A_t`. -/
theorem mem_neighborBootstrapSet_prefix_middleTwo_zero_snd
    {k l q : ℕ} [NeZero q] {a b : Fin q} (ha : a ≠ 0) (hb : b ≠ 0)
    {t : ℕ} {x : Fin (k + l + 2) → Fin q}
    (h1 : 1 ≤ weightSuffix (d := 2) (by omega) ![0, b] x)
    (h2 : weightSuffix (d := 2) (by omega) ![0, b] x ≤ t - 1) :
    x ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) t := by
  refine mem_neighborBootstrapSet_of_weightSuffix_le (off := 1) (fun y hy ↦ ?_) h1 h2
  obtain ⟨hsuf, m₀, hm₀_lt, hm₀_ne, hm₀_uniq⟩ := exists_unique_of_weightSuffix_eq_one hy
  obtain ⟨hyu, hyv⟩ := suffix_two_iff.mp hsuf
  have h10_ne := fin_lastTwo_ne (k := k) (l := l)
  have hne_m₀_1 := fin_add_ne_of_lt (by omega : k + l < k + l + 2) (by omega : m₀.1 < k + l)
  have hne_m₀_2 :=
    fin_add_ne_of_lt (by omega : k + l + 1 < k + l + 2) (by omega : m₀.1 < k + l + 1)
  let y₁ := Function.update y m₀ 0
  have hy₁ := mem_neighborBootstrapSet_prefix_middleTwo_one ha hb (x := y₁)
    (prefix_zero_update_unique hm₀_uniq)
    (Or.inl (by dsimp [y₁]; rw [Function.update_of_ne hne_m₀_1, hyu]))
    (Or.inr (by dsimp [y₁]; rw [Function.update_of_ne hne_m₀_2, hyv]))
  rw [neighborBootstrapSet_succ]
  by_cases hm₀k : m₀.1 < k
  · let y₂ := Function.update y ⟨k + l + 1, by omega⟩ 0
    have hyne : y₁ ≠ y₂ := by
      intro heq
      have hval := congrFun heq ⟨k + l + 1, by omega⟩
      dsimp [y₁, y₂] at hval
      rw [Function.update_of_ne hne_m₀_2, hyv, Function.update_self] at hval
      exact hb hval
    have hy₂0 := mem_prefixStarCube_two_union a b y₂
      (fun m _ hmlt ↦ by
        have hne_last : m ≠ ⟨k + l + 1, by omega⟩ :=
          (fin_add_ne_of_lt (by omega : k + l + 1 < k + l + 2) (by omega : m.1 < k + l + 1)).symm
        have hne_m₀ : m ≠ m₀ := fun h ↦ by subst h; omega
        dsimp [y₂]; rw [Function.update_of_ne hne_last]; exact hm₀_uniq m (by omega) hne_m₀)
      (by dsimp [y₂]; rw [Function.update_of_ne h10_ne, hyu])
      (by dsimp [y₂]; rw [Function.update_self])
    exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁
      (subset_neighborBootstrapSet 2 _ 1 hy₂0)
      (adj_uniformHammingGraph_update y m₀ (Ne.symm hm₀_ne))
      (adj_uniformHammingGraph_update y ⟨k + l + 1, by omega⟩ (by rw [hyv]; exact hb.symm))
  · let y₂ := Function.update y ⟨k + l, by omega⟩ a
    have hyne : y₁ ≠ y₂ := by
      intro heq
      have hval := congrFun heq ⟨k + l, by omega⟩
      dsimp [y₁, y₂] at hval
      rw [Function.update_of_ne hne_m₀_1, hyu, Function.update_self] at hval
      exact ha hval.symm
    have hy₂0 := mem_middleStarCubeTwo_union a b y₂
      (fun m hm ↦ by
        have hne : m ≠ ⟨k + l, by omega⟩ :=
          (fin_add_ne_of_lt (by omega : k + l < k + l + 2) (by omega : m.1 < k + l)).symm
        have hne_m₀ : m ≠ m₀ := fun h ↦ by subst h; omega
        dsimp [y₂]; rw [Function.update_of_ne hne]; exact hm₀_uniq m (by omega) hne_m₀)
      (by dsimp [y₂]; rw [Function.update_self])
      (by dsimp [y₂]; rw [Function.update_of_ne h10_ne.symm, hyv])
    exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁
      (subset_neighborBootstrapSet 2 _ 1 hy₂0)
      (adj_uniformHammingGraph_update y m₀ (Ne.symm hm₀_ne))
      (adj_uniformHammingGraph_update y ⟨k + l, by omega⟩ (by rw [hyu]; exact ha))

/-- Equation `(433)` of Lemma `ST3`: `1 ≤ ‖x‖^{a0} ≤ t - 1 → x ∈ A_t`. -/
theorem mem_neighborBootstrapSet_prefix_middleTwo_fst_zero
    {k l q : ℕ} [NeZero q] {a b : Fin q} (ha : a ≠ 0) (hb : b ≠ 0)
    {t : ℕ} {x : Fin (k + l + 2) → Fin q}
    (h1 : 1 ≤ weightSuffix (d := 2) (by omega) ![a, 0] x)
    (h2 : weightSuffix (d := 2) (by omega) ![a, 0] x ≤ t - 1) :
    x ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) t := by
  refine mem_neighborBootstrapSet_of_weightSuffix_le (off := 1) (fun y hy ↦ ?_) h1 h2
  obtain ⟨hsuf, m₀, hm₀_lt, hm₀_ne, hm₀_uniq⟩ := exists_unique_of_weightSuffix_eq_one hy
  obtain ⟨hyu, hyv⟩ := suffix_two_iff.mp hsuf
  have h10_ne := fin_lastTwo_ne (k := k) (l := l)
  have hne_m₀_1 := fin_add_ne_of_lt (by omega : k + l < k + l + 2) (by omega : m₀.1 < k + l)
  have hne_m₀_2 :=
    fin_add_ne_of_lt (by omega : k + l + 1 < k + l + 2) (by omega : m₀.1 < k + l + 1)
  let y₁ := Function.update y m₀ 0
  have hy₁ := mem_neighborBootstrapSet_prefix_middleTwo_one ha hb (x := y₁)
    (prefix_zero_update_unique hm₀_uniq)
    (Or.inr (by dsimp [y₁]; rw [Function.update_of_ne hne_m₀_1, hyu]))
    (Or.inl (by dsimp [y₁]; rw [Function.update_of_ne hne_m₀_2, hyv]))
  rw [neighborBootstrapSet_succ]
  by_cases hm₀k : m₀.1 < k
  · let y₂ := Function.update y ⟨k + l, by omega⟩ 0
    have hyne : y₁ ≠ y₂ := by
      intro heq
      have hval := congrFun heq ⟨k + l, by omega⟩
      dsimp [y₁, y₂] at hval
      rw [Function.update_of_ne hne_m₀_1, hyu, Function.update_self] at hval
      exact ha hval
    have hy₂0 := mem_prefixStarCube_two_union a b y₂
      (fun m _ hmlt ↦ by
        have hne : m ≠ ⟨k + l, by omega⟩ :=
          (fin_add_ne_of_lt (by omega : k + l < k + l + 2) (by omega : m.1 < k + l)).symm
        have hne_m₀ : m ≠ m₀ := fun h ↦ by subst h; omega
        dsimp [y₂]; rw [Function.update_of_ne hne]; exact hm₀_uniq m (by omega) hne_m₀)
      (by dsimp [y₂]; rw [Function.update_self])
      (by dsimp [y₂]; rw [Function.update_of_ne h10_ne.symm, hyv])
    exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁
      (subset_neighborBootstrapSet 2 _ 1 hy₂0)
      (adj_uniformHammingGraph_update y m₀ (Ne.symm hm₀_ne))
      (adj_uniformHammingGraph_update y ⟨k + l, by omega⟩ (by rw [hyu]; exact ha.symm))
  · let y₂ := Function.update y ⟨k + l + 1, by omega⟩ b
    have hyne : y₁ ≠ y₂ := by
      intro heq
      have hval := congrFun heq ⟨k + l + 1, by omega⟩
      dsimp [y₁, y₂] at hval
      rw [Function.update_of_ne hne_m₀_2, hyv, Function.update_self] at hval
      exact hb hval.symm
    have hy₂0 := mem_middleStarCubeTwo_union a b y₂
      (fun m hm ↦ by
        have hne : m ≠ ⟨k + l + 1, by omega⟩ :=
          (fin_add_ne_of_lt (by omega : k + l + 1 < k + l + 2) (by omega : m.1 < k + l + 1)).symm
        have hne_m₀ : m ≠ m₀ := fun h ↦ by subst h; omega
        dsimp [y₂]; rw [Function.update_of_ne hne]; exact hm₀_uniq m (by omega) hne_m₀)
      (by dsimp [y₂]; rw [Function.update_of_ne h10_ne, hyu])
      (by dsimp [y₂]; rw [Function.update_self])
    exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁
      (subset_neighborBootstrapSet 2 _ 1 hy₂0)
      (adj_uniformHammingGraph_update y m₀ (Ne.symm hm₀_ne))
      (adj_uniformHammingGraph_update y ⟨k + l + 1, by omega⟩ (by rw [hyv]; exact hb))

private lemma middleTwo_succ_of_weightSuffix_one_fst {k l q : ℕ} [NeZero q]
    {a b u u' v : Fin q} (huu' : u ≠ u') {t : ℕ} {y : Fin (k + l + 2) → Fin q}
    (hy : weightSuffix (d := 2) (by omega) ![u, v] y = 1)
    (hy₁_mem : ∀ y₁ : Fin (k + l + 2) → Fin q,
      (∀ m : Fin (k + l + 2), m.1 < k + l → y₁ m = 0) →
      y₁ ⟨k + l, by omega⟩ = u → y₁ ⟨k + l + 1, by omega⟩ = v →
      y₁ ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
        ((prefixStarCube k (l + 2) q).vertFinset ∪
          (middleStarCubeTwo k l q a b).vertFinset) t)
    (hy₂_mem : ∀ y₂ : Fin (k + l + 2) → Fin q,
      weightSuffix (d := 2) (by omega) ![u', v] y₂ = 1 →
      y₂ ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
        ((prefixStarCube k (l + 2) q).vertFinset ∪
          (middleStarCubeTwo k l q a b).vertFinset) t) :
    y ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) (t + 1) := by
  obtain ⟨hsuf, m₀, hm₀_lt, hm₀_ne, hm₀_uniq⟩ := exists_unique_of_weightSuffix_eq_one hy
  obtain ⟨hyu, hyv⟩ := suffix_two_iff.mp hsuf
  have hne_m₀_1 := fin_add_ne_of_lt (by omega : k + l < k + l + 2) (by omega : m₀.1 < k + l)
  have hne_m₀_2 :=
    fin_add_ne_of_lt (by omega : k + l + 1 < k + l + 2) (by omega : m₀.1 < k + l + 1)
  let y₁ := Function.update y m₀ 0
  let y₂ := Function.update y ⟨k + l, by omega⟩ u'
  have hyne : y₁ ≠ y₂ := by
    intro heq
    have hval := congrFun heq ⟨k + l, by omega⟩
    dsimp [y₁, y₂] at hval
    rw [Function.update_of_ne hne_m₀_1, hyu, Function.update_self] at hval
    exact huu' hval
  have hy₁ := hy₁_mem y₁ (prefix_zero_update_unique hm₀_uniq)
    (by dsimp [y₁]; rw [Function.update_of_ne hne_m₀_1, hyu])
    (by dsimp [y₁]; rw [Function.update_of_ne hne_m₀_2, hyv])
  have hy₂w : weightSuffix (d := 2) (by omega) ![u', v] y₂ = 1 := by
    dsimp [y₂]; rw [weightSuffix_two_update_fst hyu hyv, hy]
  rw [neighborBootstrapSet_succ]
  exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁ (hy₂_mem y₂ hy₂w)
    (adj_uniformHammingGraph_update y m₀ (Ne.symm hm₀_ne))
    (adj_uniformHammingGraph_update y ⟨k + l, by omega⟩ (by rw [hyu]; exact huu'.symm))

private lemma middleTwo_succ_of_weightSuffix_one_snd {k l q : ℕ} [NeZero q]
    {a b u v v' : Fin q} (hvv' : v ≠ v') {t : ℕ} {y : Fin (k + l + 2) → Fin q}
    (hy : weightSuffix (d := 2) (by omega) ![u, v] y = 1)
    (hy₁_mem : ∀ y₁ : Fin (k + l + 2) → Fin q,
      (∀ m : Fin (k + l + 2), m.1 < k + l → y₁ m = 0) →
      y₁ ⟨k + l, by omega⟩ = u → y₁ ⟨k + l + 1, by omega⟩ = v →
      y₁ ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
        ((prefixStarCube k (l + 2) q).vertFinset ∪
          (middleStarCubeTwo k l q a b).vertFinset) t)
    (hy₂_mem : ∀ y₂ : Fin (k + l + 2) → Fin q,
      weightSuffix (d := 2) (by omega) ![u, v'] y₂ = 1 →
      y₂ ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
        ((prefixStarCube k (l + 2) q).vertFinset ∪
          (middleStarCubeTwo k l q a b).vertFinset) t) :
    y ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) (t + 1) := by
  obtain ⟨hsuf, m₀, hm₀_lt, hm₀_ne, hm₀_uniq⟩ := exists_unique_of_weightSuffix_eq_one hy
  obtain ⟨hyu, hyv⟩ := suffix_two_iff.mp hsuf
  have hne_m₀_1 := fin_add_ne_of_lt (by omega : k + l < k + l + 2) (by omega : m₀.1 < k + l)
  have hne_m₀_2 :=
    fin_add_ne_of_lt (by omega : k + l + 1 < k + l + 2) (by omega : m₀.1 < k + l + 1)
  let y₁ := Function.update y m₀ 0
  let y₂ := Function.update y ⟨k + l + 1, by omega⟩ v'
  have hyne : y₁ ≠ y₂ := by
    intro heq
    have hval := congrFun heq ⟨k + l + 1, by omega⟩
    dsimp [y₁, y₂] at hval
    rw [Function.update_of_ne hne_m₀_2, hyv, Function.update_self] at hval
    exact hvv' hval
  have hy₁ := hy₁_mem y₁ (prefix_zero_update_unique hm₀_uniq)
    (by dsimp [y₁]; rw [Function.update_of_ne hne_m₀_1, hyu])
    (by dsimp [y₁]; rw [Function.update_of_ne hne_m₀_2, hyv])
  have hy₂w : weightSuffix (d := 2) (by omega) ![u, v'] y₂ = 1 := by
    dsimp [y₂]; rw [weightSuffix_two_update_snd hyu hyv, hy]
  rw [neighborBootstrapSet_succ]
  exact mem_neighborBootstrapStep_two_of_two_adj hyne hy₁ (hy₂_mem y₂ hy₂w)
    (adj_uniformHammingGraph_update y m₀ (Ne.symm hm₀_ne))
    (adj_uniformHammingGraph_update y ⟨k + l + 1, by omega⟩ (by rw [hyv]; exact hvv'.symm))

/-- Equation `(435)` of Lemma `ST3`: for `i ≠ b`, `1 ≤ ‖x‖^{0i} ≤ t - 2 → x ∈ A_t`. -/
theorem mem_neighborBootstrapSet_prefix_middleTwo_zero_ne
    {k l q : ℕ} [NeZero q] {a b i : Fin q} (ha : a ≠ 0) (hb : b ≠ 0) (hib : i ≠ b)
    {t : ℕ} {x : Fin (k + l + 2) → Fin q}
    (h1 : 1 ≤ weightSuffix (d := 2) (by omega) ![0, i] x)
    (h2 : weightSuffix (d := 2) (by omega) ![0, i] x ≤ t - 2) :
    x ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) t := by
  refine mem_neighborBootstrapSet_of_weightSuffix_le (off := 2) (fun y hy ↦ ?_) h1 h2
  refine middleTwo_succ_of_weightSuffix_one_snd hib hy
    (fun y₁ hpre hyu _ ↦
      mem_neighborBootstrapSet_prefix_middleTwo_two ha hb hpre (Or.inl hyu))
    (fun y₂ hy₂w ↦
      mem_neighborBootstrapSet_prefix_middleTwo_zero_snd ha hb
        (by omega) (by omega : weightSuffix (d := 2) (by omega) ![0, b] y₂ ≤ 2 - 1))

/-- Equation `(437)` of Lemma `ST3`: for `j ≠ a`, `1 ≤ ‖x‖^{j0} ≤ t - 2 → x ∈ A_t`. -/
theorem mem_neighborBootstrapSet_prefix_middleTwo_ne_zero
    {k l q : ℕ} [NeZero q] {a b j : Fin q} (ha : a ≠ 0) (hb : b ≠ 0) (hja : j ≠ a)
    {t : ℕ} {x : Fin (k + l + 2) → Fin q}
    (h1 : 1 ≤ weightSuffix (d := 2) (by omega) ![j, 0] x)
    (h2 : weightSuffix (d := 2) (by omega) ![j, 0] x ≤ t - 2) :
    x ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) t := by
  refine mem_neighborBootstrapSet_of_weightSuffix_le (off := 2) (fun y hy ↦ ?_) h1 h2
  refine middleTwo_succ_of_weightSuffix_one_fst hja hy
    (fun y₁ hpre _ hyv ↦
      mem_neighborBootstrapSet_prefix_middleTwo_two ha hb hpre (Or.inr (Or.inr (Or.inl hyv))))
    (fun y₂ hy₂w ↦
      mem_neighborBootstrapSet_prefix_middleTwo_fst_zero ha hb
        (by omega) (by omega : weightSuffix (d := 2) (by omega) ![a, 0] y₂ ≤ 2 - 1))

/-- Equation `(439)` of Lemma `ST3`: for `i ≠ 0`, `1 ≤ ‖x‖^{ai} ≤ t - 2 → x ∈ A_t`. -/
theorem mem_neighborBootstrapSet_prefix_middleTwo_fst_ne_zero
    {k l q : ℕ} [NeZero q] {a b i : Fin q} (ha : a ≠ 0) (hb : b ≠ 0) (hi0 : i ≠ 0)
    {t : ℕ} {x : Fin (k + l + 2) → Fin q}
    (h1 : 1 ≤ weightSuffix (d := 2) (by omega) ![a, i] x)
    (h2 : weightSuffix (d := 2) (by omega) ![a, i] x ≤ t - 2) :
    x ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) t := by
  refine mem_neighborBootstrapSet_of_weightSuffix_le (off := 2) (fun y hy ↦ ?_) h1 h2
  refine middleTwo_succ_of_weightSuffix_one_snd hi0 hy
    (fun y₁ hpre hyu _ ↦
      mem_neighborBootstrapSet_prefix_middleTwo_two ha hb hpre (Or.inr (Or.inl hyu)))
    (fun y₂ hy₂w ↦
      mem_neighborBootstrapSet_prefix_middleTwo_fst_zero ha hb
        (by omega) (by omega : weightSuffix (d := 2) (by omega) ![a, 0] y₂ ≤ 2 - 1))

/-- Equation `(441)` of Lemma `ST3`: for `j ≠ 0`, `1 ≤ ‖x‖^{jb} ≤ t - 2 → x ∈ A_t`. -/
theorem mem_neighborBootstrapSet_prefix_middleTwo_ne_zero_snd
    {k l q : ℕ} [NeZero q] {a b j : Fin q} (ha : a ≠ 0) (hb : b ≠ 0) (hj0 : j ≠ 0)
    {t : ℕ} {x : Fin (k + l + 2) → Fin q}
    (h1 : 1 ≤ weightSuffix (d := 2) (by omega) ![j, b] x)
    (h2 : weightSuffix (d := 2) (by omega) ![j, b] x ≤ t - 2) :
    x ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) t := by
  refine mem_neighborBootstrapSet_of_weightSuffix_le (off := 2) (fun y hy ↦ ?_) h1 h2
  refine middleTwo_succ_of_weightSuffix_one_fst hj0 hy
    (fun y₁ hpre _ hyv ↦
      mem_neighborBootstrapSet_prefix_middleTwo_two ha hb hpre
        (Or.inr (Or.inr (Or.inr hyv))))
    (fun y₂ hy₂w ↦
      mem_neighborBootstrapSet_prefix_middleTwo_zero_snd ha hb
        (by omega) (by omega : weightSuffix (d := 2) (by omega) ![0, b] y₂ ≤ 2 - 1))

/-- Equation `(443)` of Lemma `ST3` (generalized to `c ≠ a` and `d ≠ 0`):
`1 ≤ ‖x‖^{cd} ≤ t - 3 → x ∈ A_t`. -/
theorem mem_neighborBootstrapSet_prefix_middleTwo_ne_ne
    {k l q : ℕ} [NeZero q] {a b c d : Fin q} (ha : a ≠ 0) (hb : b ≠ 0)
    (hca : c ≠ a) (hd0 : d ≠ 0)
    {t : ℕ} {x : Fin (k + l + 2) → Fin q}
    (h1 : 1 ≤ weightSuffix (d := 2) (by omega) ![c, d] x)
    (h2 : weightSuffix (d := 2) (by omega) ![c, d] x ≤ t - 3) :
    x ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) t := by
  refine mem_neighborBootstrapSet_of_weightSuffix_le (off := 3) (fun y hy ↦ ?_) h1 h2
  refine middleTwo_succ_of_weightSuffix_one_snd hd0 hy
    (fun y₁ hpre _ _ ↦
      mem_neighborBootstrapSet_prefix_middleTwo_of_prefix_zero ha hb (le_refl 3) hpre)
    (fun y₂ hy₂w ↦
      mem_neighborBootstrapSet_prefix_middleTwo_ne_zero ha hb hca
        (by omega) (by omega : weightSuffix (d := 2) (by omega) ![c, 0] y₂ ≤ 3 - 2))

/-- Lemma `ST3` (`main.tex:427--443`, combined form for `t ≥ 2`): starting from
`[*]^k [0]^{l+2} ∪ [0]^k [*]^l a b` (`a, b ≠ 0`), at time `t ≥ 2` the infected set contains
the partial faces (at `t = 2`) or full `[0]^{k+l}**` (at `t ≥ 3`) together with the seven
bounded `weightSuffix` families `(431)-(443)`. -/
theorem mem_neighborBootstrapSet_prefix_middleTwo
    {k l q : ℕ} [NeZero q] {a b : Fin q} (ha : a ≠ 0) (hb : b ≠ 0)
    {t : ℕ} (ht : 2 ≤ t) {x : Fin (k + l + 2) → Fin q}
    (hx :
      ((∀ m : Fin (k + l + 2), m.1 < k + l → x m = 0) ∧
        (3 ≤ t ∨ x ⟨k + l, by omega⟩ = 0 ∨ x ⟨k + l, by omega⟩ = a ∨
          x ⟨k + l + 1, by omega⟩ = 0 ∨ x ⟨k + l + 1, by omega⟩ = b)) ∨
      (1 ≤ weightSuffix (d := 2) (by omega) ![0, b] x ∧
        weightSuffix (d := 2) (by omega) ![0, b] x ≤ t - 1) ∨
      (1 ≤ weightSuffix (d := 2) (by omega) ![a, 0] x ∧
        weightSuffix (d := 2) (by omega) ![a, 0] x ≤ t - 1) ∨
      (∃ i : Fin q, i ≠ b ∧
        1 ≤ weightSuffix (d := 2) (by omega) ![0, i] x ∧
        weightSuffix (d := 2) (by omega) ![0, i] x ≤ t - 2) ∨
      (∃ j : Fin q, j ≠ a ∧
        1 ≤ weightSuffix (d := 2) (by omega) ![j, 0] x ∧
        weightSuffix (d := 2) (by omega) ![j, 0] x ≤ t - 2) ∨
      (∃ i : Fin q, i ≠ 0 ∧
        1 ≤ weightSuffix (d := 2) (by omega) ![a, i] x ∧
        weightSuffix (d := 2) (by omega) ![a, i] x ≤ t - 2) ∨
      (∃ j : Fin q, j ≠ 0 ∧
        1 ≤ weightSuffix (d := 2) (by omega) ![j, b] x ∧
        weightSuffix (d := 2) (by omega) ![j, b] x ≤ t - 2) ∨
      (∃ c d : Fin q, c ≠ 0 ∧ c ≠ a ∧ d ≠ 0 ∧ d ≠ b ∧
        1 ≤ weightSuffix (d := 2) (by omega) ![c, d] x ∧
        weightSuffix (d := 2) (by omega) ![c, d] x ≤ t - 3)) :
    x ∈ (uniformHammingGraph (k + l + 2) q).neighborBootstrapSet 2
      ((prefixStarCube k (l + 2) q).vertFinset ∪
        (middleStarCubeTwo k l q a b).vertFinset) t := by
  rcases hx with ⟨hpre, hcond⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, hib, h1, h2⟩ | ⟨j, hja, h1, h2⟩ |
      ⟨i, hi0, h1, h2⟩ | ⟨j, hj0, h1, h2⟩ | ⟨c, d, _, hca, hd0, _, h1, h2⟩
  · rcases hcond with ht3 | hlast
    · exact mem_neighborBootstrapSet_prefix_middleTwo_of_prefix_zero ha hb ht3 hpre
    · exact neighborBootstrapSet_mono_time 2 _ ht
        (mem_neighborBootstrapSet_prefix_middleTwo_two ha hb hpre hlast)
  · exact mem_neighborBootstrapSet_prefix_middleTwo_zero_snd ha hb h1 h2
  · exact mem_neighborBootstrapSet_prefix_middleTwo_fst_zero ha hb h1 h2
  · exact mem_neighborBootstrapSet_prefix_middleTwo_zero_ne ha hb hib h1 h2
  · exact mem_neighborBootstrapSet_prefix_middleTwo_ne_zero ha hb hja h1 h2
  · exact mem_neighborBootstrapSet_prefix_middleTwo_fst_ne_zero ha hb hi0 h1 h2
  · exact mem_neighborBootstrapSet_prefix_middleTwo_ne_zero_snd ha hb hj0 h1 h2
  · exact mem_neighborBootstrapSet_prefix_middleTwo_ne_ne ha hb hca hd0 h1 h2

end ST3

end

end Papers.arxiv_2503_00990
