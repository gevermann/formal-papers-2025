module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, "Permutation
   patterns in streams", arXiv:2507.11291, https://arxiv.org/abs/2507.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11291.Monotone
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Large Monotone Lower Bound, $\Theta(k \log n)$ Characterization, and $\Omega(\log n)$ Bound

This module formalizes Lemma `p:lb-mon-4` (`main.tex:347`), Theorem `p:compl-mon`
(`main.tex:205`), and Theorem `p:lb-easy` (`main.tex:199`) of Benjamin Aram Berendsohn,
*Permutation patterns in streams* (`arXiv:2507.11291`).

## Main results

* `monotone_lb_ge_four`: Lemma `p:lb-mon-4` (`main.tex:347`), proving $n^k \le 2^{16 b}$ for
  monotone patterns of length $k \ge 4$ when $n > k^2$.
* `theorem_compl_mon`, `theorem_compl_mon_real`: Theorem `p:compl-mon` (`main.tex:205`), tight
  $\Theta(k \log n)$ space bounds with universal constants independent of $k$ for every monotone
  pattern of length $k \ge 2$ when $n > k^2$.
* `exists_isOneStepExt_prefix`, `theorem_lb_easy`, `theorem_lb_easy_real`: Theorem `p:lb-easy`
  (`main.tex:199`), proving $n < 2^{k + b}$ (hence $b \ge \frac{1}{2} \log_2 n$ for $n \ge 2^{2k}$)
  for every pattern $\pi$ of length $k \ge 2$.
-/

public section

namespace Papers.arxiv_2507_11291

open Cslib Cslib.Streaming

/-! ### Lower bound for monotone patterns of length $k \ge 4$ (Lemma `p:lb-mon-4`,
  `main.tex:347`) -/

private def evenVal (m : ℕ) (j : Fin m) : Fin (2 * m) :=
  ⟨2 * j.val, by omega⟩

private def oddVal (m : ℕ) (j : Fin m) : Fin (2 * m) :=
  ⟨2 * j.val + 1, by omega⟩

private theorem evenVal_lt_iff {m : ℕ} {a b : Fin m} :
    evenVal m a < evenVal m b ↔ a < b := by
  change 2 * a.val < 2 * b.val ↔ a.val < b.val
  omega

private theorem oddVal_lt_iff {m : ℕ} {a b : Fin m} :
    oddVal m a < oddVal m b ↔ a < b := by
  change 2 * a.val + 1 < 2 * b.val + 1 ↔ a.val < b.val
  omega

/-- Alice's prefix `α(S)` for a subset `S ⊆ Fin m` (containing `0`): all even values `2 * j` for
`j ∉ S` in strictly decreasing order, followed by `2 * j` for `j ∈ S` in strictly increasing
order. -/
private def aliceMon (m : ℕ) (S : Finset (Fin m)) : List (Fin (2 * m)) :=
  ((Finset.univ \ S).sort (· ≤ ·)).reverse.map (evenVal m) ++
    (S.sort (· ≤ ·)).map (evenVal m)

/-- Bob's suffix `β(r, L)` of all odd values `2 * t + 1`: decreasing on `[r + L, m)`, increasing
on `[r, r + L)`, decreasing on `[0, r)`. -/
private def bobMon (m r L : ℕ) : List (Fin (2 * m)) :=
  let hi := ((List.finRange m).filter (fun t ↦ decide (r + L ≤ t.val))).reverse.map (oddVal m)
  let mid := ((List.finRange m).filter (fun t ↦ decide (r ≤ t.val ∧ t.val < r + L))).map (oddVal m)
  let lo := ((List.finRange m).filter (fun t ↦ decide (t.val < r))).reverse.map (oddVal m)
  hi ++ mid ++ lo

private theorem aliceMon_bobMon_isPerm {m r L : ℕ} (S : Finset (Fin m)) :
    IsPermStream (2 * m) (aliceMon m S ++ bobMon m r L) := by
  rw [isPermStream_iff_nodup_length]
  have hev_inj : Function.Injective (evenVal m) := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val h; simp [evenVal] at this; omega)
  have hodd_inj : Function.Injective (oddVal m) := fun a b h ↦
    Fin.ext (by have := congrArg Fin.val h; simp [oddVal] at this; omega)
  have halice_nd : (aliceMon m S).Nodup := by
    rw [aliceMon, List.nodup_append]
    refine ⟨(List.nodup_reverse.mpr ((Finset.univ \ S).sort_nodup _)).map hev_inj,
      (S.sort_nodup _).map hev_inj, ?_⟩
    intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hab : a = b := hev_inj hxy
    subst hab
    have ha' : a ∈ Finset.univ \ S := (Finset.mem_sort _).mp (List.mem_reverse.mp ha)
    have hb' : a ∈ S := (Finset.mem_sort _).mp hb
    exact (Finset.mem_sdiff.mp ha').2 hb'
  have halice_len : (aliceMon m S).length = m := by
    simp only [aliceMon, List.length_append, List.length_map, List.length_reverse,
      Finset.length_sort]
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simpa using h1
  have hbob_nd : (bobMon m r L).Nodup := by
    simp only [bobMon, List.append_assoc]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨(List.nodup_reverse.mpr ((List.nodup_finRange m).filter _)).map hodd_inj,
      ⟨((List.nodup_finRange m).filter _).map hodd_inj,
       (List.nodup_reverse.mpr ((List.nodup_finRange m).filter _)).map hodd_inj, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hab : a = b := hodd_inj hxy
      subst hab
      simp only [List.mem_filter, List.mem_reverse, decide_eq_true_eq] at ha hb
      omega
    · intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases List.mem_append.mp hy with hy1 | hy2
      · rcases List.mem_map.mp hy1 with ⟨b, hb, rfl⟩
        have hab : a = b := hodd_inj hxy
        subst hab
        simp only [List.mem_filter, List.mem_reverse, decide_eq_true_eq] at ha hb
        omega
      · rcases List.mem_map.mp hy2 with ⟨b, hb, rfl⟩
        have hab : a = b := hodd_inj hxy
        subst hab
        simp only [List.mem_filter, List.mem_reverse, decide_eq_true_eq] at ha hb
        omega
  have hbob_len : (bobMon m r L).length = m := by
    have hmem : ∀ t : Fin m, oddVal m t ∈ bobMon m r L := by
      intro t
      simp only [bobMon, List.mem_append, List.mem_map, List.mem_reverse, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq]
      by_cases h1 : r + L ≤ t.val
      · exact Or.inl (Or.inl ⟨t, h1, rfl⟩)
      · by_cases h2 : r ≤ t.val
        · exact Or.inl (Or.inr ⟨t, ⟨h2, by omega⟩, rfl⟩)
        · exact Or.inr ⟨t, by omega, rfl⟩
    have hsub : Finset.univ.image (oddVal m) ⊆ (bobMon m r L).toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, -, rfl⟩
      exact List.mem_toFinset.mpr (hmem t)
    have hsub2 : (bobMon m r L).toFinset ⊆ Finset.univ.image (oddVal m) := by
      intro x hx
      have hx' := List.mem_toFinset.mp hx
      simp only [bobMon, List.mem_append, List.mem_map] at hx'
      rcases hx' with (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨t, -, rfl⟩ <;>
        exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
    have heq := Finset.Subset.antisymm hsub2 hsub
    have hcard := congrArg Finset.card heq
    rw [List.toFinset_card_of_nodup hbob_nd, Finset.card_image_of_injective _ hodd_inj,
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  refine ⟨?_, by rw [List.length_append, halice_len, hbob_len]; omega⟩
  rw [List.nodup_append]
  refine ⟨halice_nd, hbob_nd, ?_⟩
  intro x hx y hy hxy
  have hx_even : x.val % 2 = 0 := by
    simp only [aliceMon, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> simp [evenVal]
  have hy_odd : y.val % 2 = 1 := by
    simp only [bobMon, List.mem_append, List.mem_map] at hy
    rcases hy with (⟨b, -, rfl⟩ | ⟨b, -, rfl⟩) | ⟨b, -, rfl⟩ <;> simp [oddVal]
  rw [hxy] at hx_even
  omega

/-- Strictly increasing getElem on `Finset.sort (· ≤ ·)`. -/
private theorem finset_sort_strictMono {α : Type*} [LinearOrder α] (S : Finset α)
    {i j : ℕ} (hi : i < (S.sort (· ≤ ·)).length) (hj : j < (S.sort (· ≤ ·)).length) (hij : i < j) :
    (S.sort (· ≤ ·))[i] < (S.sort (· ≤ ·))[j] := by
  have hp := List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·)) i j hi hj hij
  have hnd := List.pairwise_iff_getElem.mp (S.sort_nodup (· ≤ ·)) i j hi hj hij
  exact lt_of_le_of_ne hp hnd

/-- Key property of `aliceMon m S` (when `0 ∈ S` and `S.card = d`):
1. Every strictly increasing subsequence of `aliceMon m S` has length `≤ d`.
2. Any strictly increasing subsequence of `aliceMon m S` of length `j` (`1 ≤ j ≤ d`) ends at a
   value `≥ evenVal m ((S.sort (· ≤ ·))[j - 1])`. -/
private theorem aliceMon_is_bound {m d : ℕ} (hm : 0 < m) {S : Finset (Fin m)}
    (h0 : (⟨0, hm⟩ : Fin m) ∈ S) (hcard : S.card = d) {j : ℕ}
    (f : Fin j ↪o Fin (aliceMon m S).length)
    (hst : StrictMono (fun t ↦ (aliceMon m S)[f t])) :
    j ≤ d ∧ ∀ (hj : 1 ≤ j) (hjd : j ≤ d),
      evenVal m ((S.sort (· ≤ ·))[j - 1]'(by simp [hcard]; omega)) ≤
        (aliceMon m S)[f ⟨j - 1, by omega⟩] := by
  let p₁ := ((Finset.univ \ S).sort (· ≤ ·)).reverse.map (evenVal m)
  let p₂ := (S.sort (· ≤ ·)).map (evenVal m)
  have hdef : aliceMon m S = p₁ ++ p₂ := rfl
  have hlen_a : (aliceMon m S).length = p₁.length + p₂.length := by
    rw [hdef, List.length_append]
  have hlen2 : p₂.length = d := by simp [p₂, hcard]
  have get_p1 : ∀ (i : ℕ) (hi : i < p₁.length),
      (aliceMon m S)[i]'(by omega) = p₁[i] := fun i hi ↦ by
    change (p₁ ++ p₂)[i]'(by rw [List.length_append]; omega) = p₁[i]
    exact List.getElem_append_left hi
  have get_p2 : ∀ (i : ℕ) (hi1 : p₁.length ≤ i) (hi2 : i < (aliceMon m S).length),
      (aliceMon m S)[i] = p₂[i - p₁.length]'(by omega) := fun i hi1 hi2 ↦ by
    change (p₁ ++ p₂)[i]'(by rw [List.length_append]; omega) = p₂[i - p₁.length]
    exact List.getElem_append_right hi1
  have hp₁_anti : ∀ a b : ℕ, (ha : a < p₁.length) → (hb : b < p₁.length) → a < b →
      p₁[b] < p₁[a] := by
    intro a b ha hb hab
    have hlen_s : ((Finset.univ \ S).sort (· ≤ ·)).length = p₁.length := by simp [p₁]
    simp only [p₁, List.getElem_map, List.getElem_reverse, evenVal_lt_iff]
    exact finset_sort_strictMono (Finset.univ \ S) (by omega) (by omega) (by omega)
  have hs0 : (S.sort (· ≤ ·))[0]'(by simp [hcard]; have := Finset.card_pos.mpr ⟨_, h0⟩; omega) =
      ⟨0, hm⟩ := by
    have hmem : (⟨0, hm⟩ : Fin m) ∈ S.sort (· ≤ ·) := (Finset.mem_sort _).mpr h0
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hmem
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact hval
    · have hlt := finset_sort_strictMono S (by omega) hidx hpos
      rw [hval] at hlt
      have hlt' : ((S.sort (· ≤ ·))[0]'(by omega)).val < 0 := hlt
      omega
  -- At most one index of `f` can fall in `p₁` (since `p₁` is strictly decreasing).
  have hp₁_at_most_one : ∀ t : Fin j, 1 ≤ t.val → p₁.length ≤ (f t).val := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hf0_lt : (f ⟨0, by omega⟩).val < (f t).val :=
      f.strictMono (by change 0 < t.val; omega)
    have hlt_val := hst (show (⟨0, by omega⟩ : Fin j) < t by change 0 < t.val; omega)
    have h1 : p₁[(f ⟨0, by omega⟩).val]'(by omega) < p₁[(f t).val]'hlt := by
      have h0e := get_p1 (f ⟨0, by omega⟩).val (by omega)
      have hte := get_p1 (f t).val hlt
      change (aliceMon m S)[(f ⟨0, by omega⟩).val] < (aliceMon m S)[(f t).val] at hlt_val
      rwa [h0e, hte] at hlt_val
    exact lt_asymm h1 (hp₁_anti _ _ (by omega) hlt hf0_lt)
  by_cases hj0 : j = 0
  · subst hj0
    exact ⟨Nat.zero_le d, fun h _ ↦ by omega⟩
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    by_cases hf0 : (f ⟨0, hj1⟩).val < p₁.length
    · -- First element is in `p₁`, so it is `> 0 = S.sort[0]`.
      have hp₁_gt0 : evenVal m ⟨0, hm⟩ < (aliceMon m S)[f ⟨0, hj1⟩] := by
        change evenVal m ⟨0, hm⟩ < (aliceMon m S)[(f ⟨0, hj1⟩).val]
        rw [get_p1 _ hf0]
        have hmem_p1 : p₁[(f ⟨0, hj1⟩).val]'hf0 ∈ p₁ := List.getElem_mem hf0
        rcases List.mem_map.mp hmem_p1 with ⟨x, hx, hx_eq⟩
        rw [← hx_eq, evenVal_lt_iff]
        have hx_sdiff : x ∈ Finset.univ \ S :=
          (Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp hx)
        change 0 < x.val
        exact Nat.pos_of_ne_zero fun hz ↦
          (Finset.mem_sdiff.mp hx_sdiff).2 ((show x = ⟨0, hm⟩ from Fin.ext hz) ▸ h0)
      -- Every `t ≥ 1` lands in `p₂` at index `≥ 1`.
      have htail_ge : ∀ t : Fin j, 1 ≤ t.val →
          p₁.length + t.val ≤ (f t).val := by
        intro t ht
        induction hn : t.val generalizing t with
        | zero => omega
        | succ n ih =>
          rcases Nat.eq_zero_or_pos n with rfl | hn1
          · have hge := hp₁_at_most_one t ht
            have hlt_val : evenVal m ⟨0, hm⟩ < (aliceMon m S)[f t] :=
              lt_trans hp₁_gt0
                (hst (show (⟨0, hj1⟩ : Fin j) < t by change 0 < t.val; omega))
            have hidx_ne : (f t).val ≠ p₁.length := by
              intro heq
              have hft := get_p2 (f t).val hge (f t).isLt
              change evenVal m ⟨0, hm⟩ < (aliceMon m S)[(f t).val] at hlt_val
              rw [hft] at hlt_val
              have hsub0 : (f t).val - p₁.length = 0 := by omega
              simp only [p₂, List.getElem_map, hsub0, hs0] at hlt_val
              exact lt_irrefl _ hlt_val
            omega
          · have hprev := ih ⟨n, by omega⟩ hn1 rfl
            have hlt : (f ⟨n, by omega⟩).val < (f t).val :=
              f.strictMono (by change n < t.val; omega)
            omega
      have hjle : j ≤ d := by
        rcases eq_or_lt_of_le hj1 with rfl | hj2
        · have := Finset.card_pos.mpr ⟨_, h0⟩; omega
        · have hlast := htail_ge ⟨j - 1, by omega⟩ (by change 1 ≤ j - 1; omega)
          dsimp only at hlast
          have hlt := (f ⟨j - 1, by omega⟩).isLt
          omega
      refine ⟨hjle, fun _ hjd ↦ ?_⟩
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · simp only [Nat.sub_self, hs0]
        exact le_of_lt hp₁_gt0
      · have hlast := htail_ge ⟨j - 1, by omega⟩ (by change 1 ≤ j - 1; omega)
        dsimp only at hlast
        have hlt := (f ⟨j - 1, by omega⟩).isLt
        change evenVal m _ ≤ (aliceMon m S)[(f ⟨j - 1, by omega⟩).val]
        rw [get_p2 _ (by omega) hlt]
        simp only [p₂, List.getElem_map]
        have hidx_le : j - 1 ≤ (f ⟨j - 1, by omega⟩).val - p₁.length := by omega
        rcases hidx_le.eq_or_lt with heq | hlt'
        · exact le_of_eq (by congr 2)
        · exact le_of_lt (evenVal_lt_iff.mpr
            (finset_sort_strictMono S (by simp [hcard]; omega) (by simp [hcard]; omega) hlt'))
    · -- All elements of `f` land in `p₂`.
      push Not at hf0
      have hall_ge : ∀ t : Fin j, p₁.length + t.val ≤ (f t).val := by
        intro t
        induction hn : t.val generalizing t with
        | zero =>
          have ht0 : t = ⟨0, hj1⟩ := Fin.ext hn
          rw [ht0]; simpa using hf0
        | succ n ih =>
          have hprev := ih ⟨n, by omega⟩ rfl
          have hlt : (f ⟨n, by omega⟩).val < (f t).val :=
            f.strictMono (by change n < t.val; omega)
          omega
      have hlast := hall_ge ⟨j - 1, by omega⟩
      dsimp only at hlast
      have hlt := (f ⟨j - 1, by omega⟩).isLt
      have hjle : j ≤ d := by omega
      refine ⟨hjle, fun _ hjd ↦ ?_⟩
      change evenVal m _ ≤ (aliceMon m S)[(f ⟨j - 1, by omega⟩).val]
      rw [get_p2 _ (by omega) hlt]
      simp only [p₂, List.getElem_map]
      have hidx_le : j - 1 ≤ (f ⟨j - 1, by omega⟩).val - p₁.length := by omega
      rcases hidx_le.eq_or_lt with heq | hlt'
      · exact le_of_eq (by congr 2)
      · exact le_of_lt (evenVal_lt_iff.mpr
          (finset_sort_strictMono S (by simp [hcard]; omega) (by simp [hcard]; omega) hlt'))

/-- The middle increasing segment of `bobMon m r L` equals the mapped `finRange L`. -/
private theorem bobMon_mid_eq {m r L : ℕ} (hrL : r + L ≤ m) :
    ((List.finRange m).filter (fun t ↦ decide (r ≤ t.val ∧ t.val < r + L))).map (oddVal m) =
      (List.finRange L).map (fun i ↦ oddVal m ⟨r + i.val, by omega⟩) := by
  have hfilt_eq : (List.finRange m).filter (fun t ↦ decide (r ≤ t.val ∧ t.val < r + L)) =
      (List.finRange L).map (fun i ↦ ⟨r + i.val, by omega⟩) := by
    have hnd1 := (List.nodup_finRange m).filter (fun t ↦ decide (r ≤ t.val ∧ t.val < r + L))
    have hnd2 := (List.nodup_finRange L).map (f :=
      fun i : Fin L ↦ (⟨r + i.val, by omega⟩ : Fin m))
      (fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    have hp1 : ((List.finRange m).filter (fun t ↦ decide (r ≤ t.val ∧ t.val < r + L))).Pairwise
        (· < ·) := (List.pairwise_lt_finRange m).filter _
    have hp2 : ((List.finRange L).map (fun i : Fin L ↦ (⟨r + i.val, by omega⟩ : Fin m))).Pairwise
        (· < ·) := by
      rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange L).imp fun {a b} hab ↦ by
        change r + a.val < r + b.val
        have : a.val < b.val := hab
        omega
    have hperm : ((List.finRange m).filter (fun t ↦ decide (r ≤ t.val ∧ t.val < r + L))).Perm
        ((List.finRange L).map (fun i : Fin L ↦ (⟨r + i.val, by omega⟩ : Fin m))) := by
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro x
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
      constructor
      · intro hx
        exact ⟨⟨x.val - r, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Nat.le_add_right r i.val, Nat.add_lt_add_left i.isLt r⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl _)) hp1 hp2
  simp only [hfilt_eq, List.map_map, Function.comp_def]

/-- Key property of `bobMon m r L` (when `r + L ≤ m`):
1. Every strictly increasing subsequence of `bobMon m r L` of length `q ≥ 2` has `q ≤ L` and
   starts at a value `≤ oddVal m ⟨r + L - q, _⟩`. -/
private theorem bobMon_is_bound {m r L q : ℕ} (hrL : r + L ≤ m) (hq : 2 ≤ q)
    (f : Fin q ↪o Fin (bobMon m r L).length)
    (hst : StrictMono (fun t ↦ (bobMon m r L)[f t])) :
    q ≤ L ∧ (bobMon m r L)[f ⟨0, by omega⟩].val ≤ 2 * (r + L - q) + 1 := by
  let hi := ((List.finRange m).filter (fun t ↦ decide (r + L ≤ t.val))).reverse.map (oddVal m)
  let mid := ((List.finRange m).filter (fun t ↦ decide (r ≤ t.val ∧ t.val < r + L))).map (oddVal m)
  let lo := ((List.finRange m).filter (fun t ↦ decide (t.val < r))).reverse.map (oddVal m)
  have hdef : bobMon m r L = (hi ++ mid) ++ lo := rfl
  have hlen_b : (bobMon m r L).length = hi.length + mid.length + lo.length := by
    rw [hdef, List.length_append, List.length_append]
  have get_hi : ∀ (i : ℕ) (h : i < hi.length),
      (bobMon m r L)[i]'(by omega) = hi[i] := fun i h ↦ by
    change ((hi ++ mid) ++ lo)[i]'(by rw [List.length_append, List.length_append]; omega) = hi[i]
    rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left h]
  have get_mid : ∀ (i : ℕ) (h1 : hi.length ≤ i) (h2 : i < hi.length + mid.length),
      (bobMon m r L)[i]'(by omega) = mid[i - hi.length]'(by omega) := fun i h1 h2 ↦ by
    change ((hi ++ mid) ++ lo)[i]'(by rw [List.length_append, List.length_append]; omega) =
      mid[i - hi.length]
    rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_right h1]
  have get_lo : ∀ (i : ℕ) (h1 : hi.length + mid.length ≤ i) (h2 : i < (bobMon m r L).length),
      (bobMon m r L)[i] = lo[i - (hi.length + mid.length)]'(by omega) := fun i h1 h2 ↦ by
    change ((hi ++ mid) ++ lo)[i]'(by rw [List.length_append, List.length_append]; omega) =
      lo[i - (hi.length + mid.length)]
    rw [List.getElem_append_right (by rw [List.length_append]; omega)]
    simp only [List.length_append]
  have hhi_anti : ∀ a b : ℕ, (ha : a < hi.length) → (hb : b < hi.length) → a < b →
      hi[b] < hi[a] := by
    intro a b ha hb hab
    have hfilt_inc : (((List.finRange m).filter (fun t ↦ decide (r + L ≤
      t.val)))).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange m).filter _
    have hlen_f : ((List.finRange m).filter (fun t ↦ decide (r + L ≤ t.val))).length =
      hi.length := by
      simp [hi]
    simp only [hi, List.getElem_map, List.getElem_reverse, oddVal_lt_iff]
    exact List.pairwise_iff_getElem.mp hfilt_inc _ _ (by omega) (by omega) (by omega)
  have hlo_anti : ∀ a b : ℕ, (ha : a < lo.length) → (hb : b < lo.length) → a < b →
      lo[b] < lo[a] := by
    intro a b ha hb hab
    have hfilt_inc : (((List.finRange m).filter (fun t ↦ decide (t.val < r)))).Pairwise (· < ·) :=
      (List.pairwise_lt_finRange m).filter _
    have hlen_f : ((List.finRange m).filter (fun t ↦ decide (t.val < r))).length = lo.length := by
      simp [lo]
    simp only [lo, List.getElem_map, List.getElem_reverse, oddVal_lt_iff]
    exact List.pairwise_iff_getElem.mp hfilt_inc _ _ (by omega) (by omega) (by omega)
  have hhi_ge : ∀ x ∈ hi, 2 * (r + L) + 1 ≤ x.val := by
    intro x hx
    simp only [hi, List.mem_map, List.mem_reverse, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hx
    rcases hx with ⟨t, ht, rfl⟩
    simp [oddVal]; omega
  have hmid_bounds : ∀ x ∈ mid, 2 * r + 1 ≤ x.val ∧ x.val < 2 * (r + L) + 1 := by
    intro x hx
    simp only [mid, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hx
    rcases hx with ⟨t, ht, rfl⟩
    simp [oddVal]; omega
  have hlo_lt : ∀ x ∈ lo, x.val < 2 * r + 1 := by
    intro x hx
    simp only [lo, List.mem_map, List.mem_reverse, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hx
    rcases hx with ⟨t, ht, rfl⟩
    simp [oddVal]; omega
  -- `f 0` cannot be in `hi`.
  have hf0_ge : hi.length ≤ (f ⟨0, by omega⟩).val := by
    by_contra hlt
    push Not at hlt
    have h01 : (⟨0, by omega⟩ : Fin q) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by decide)
    have hlt1 := hst h01
    have hmem0 : (bobMon m r L)[(f ⟨0, by omega⟩).val] ∈ hi := by
      rw [get_hi _ hlt]; exact List.getElem_mem _
    have hge0 := hhi_ge _ hmem0
    by_cases h1 : (f ⟨1, by omega⟩).val < hi.length
    · have hlt_idx : (f ⟨0, by omega⟩).val < (f ⟨1, by omega⟩).val := f.strictMono h01
      have hanti := hhi_anti _ _ hlt h1 hlt_idx
      have hlt1' : (bobMon m r L)[(f ⟨0, by omega⟩).val] <
          (bobMon m r L)[(f ⟨1, by omega⟩).val] := hlt1
      rw [get_hi _ hlt, get_hi _ h1] at hlt1'
      exact lt_asymm hlt1' hanti
    · by_cases h1' : (f ⟨1, by omega⟩).val < hi.length + mid.length
      · have hmem1 : (bobMon m r L)[(f ⟨1, by omega⟩).val] ∈ mid := by
          rw [get_mid _ (by omega) h1']; exact List.getElem_mem _
        have hlt1' := (hmid_bounds _ hmem1).2
        have : (bobMon m r L)[(f ⟨0, by omega⟩).val].val <
            (bobMon m r L)[(f ⟨1, by omega⟩).val].val := hlt1
        omega
      · have hmem1 : (bobMon m r L)[(f ⟨1, by omega⟩).val] ∈ lo := by
          rw [get_lo _ (by omega) (f ⟨1, by omega⟩).isLt]; exact List.getElem_mem _
        have hlt1' := hlo_lt _ hmem1
        have : (bobMon m r L)[(f ⟨0, by omega⟩).val].val <
            (bobMon m r L)[(f ⟨1, by omega⟩).val].val := hlt1
        omega
  -- `f (q - 1)` cannot be in `lo`.
  have hflast_lt : (f ⟨q - 1, by omega⟩).val < hi.length + mid.length := by
    by_contra hge
    push Not at hge
    have hlast_lt : (⟨q - 2, by omega⟩ : Fin q) < ⟨q - 1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (by omega)
    have hlt1 := hst hlast_lt
    have hmem_last : (bobMon m r L)[(f ⟨q - 1, by omega⟩).val] ∈ lo := by
      rw [get_lo _ hge (f ⟨q - 1, by omega⟩).isLt]; exact List.getElem_mem _
    have hlt_last := hlo_lt _ hmem_last
    by_cases h2 : (f ⟨q - 2, by omega⟩).val < hi.length + mid.length
    · have hge2 : 2 * r + 1 ≤ (bobMon m r L)[(f ⟨q - 2, by omega⟩).val].val := by
        by_cases h2' : (f ⟨q - 2, by omega⟩).val < hi.length
        · have hmem2 : (bobMon m r L)[(f ⟨q - 2, by omega⟩).val] ∈ hi := by
            rw [get_hi _ h2']; exact List.getElem_mem _
          have := hhi_ge _ hmem2; omega
        · have hmem2 : (bobMon m r L)[(f ⟨q - 2, by omega⟩).val] ∈ mid := by
            rw [get_mid _ (by omega) h2]; exact List.getElem_mem _
          exact (hmid_bounds _ hmem2).1
      have : (bobMon m r L)[(f ⟨q - 2, by omega⟩).val].val <
          (bobMon m r L)[(f ⟨q - 1, by omega⟩).val].val := hlt1
      omega
    · have hlt_idx : (f ⟨q - 2, by omega⟩).val < (f ⟨q - 1, by omega⟩).val :=
        f.strictMono hlast_lt
      have hanti := hlo_anti ((f ⟨q - 2, by omega⟩).val - (hi.length + mid.length))
        ((f ⟨q - 1, by omega⟩).val - (hi.length + mid.length))
        (by have := (f ⟨q - 2, by omega⟩).isLt; omega)
        (by have := (f ⟨q - 1, by omega⟩).isLt; omega) (by omega)
      have hlt1' : (bobMon m r L)[(f ⟨q - 2, by omega⟩).val] <
          (bobMon m r L)[(f ⟨q - 1, by omega⟩).val] := hlt1
      rw [get_lo _ (by omega) (f ⟨q - 2, by omega⟩).isLt,
        get_lo _ hge (f ⟨q - 1, by omega⟩).isLt] at hlt1'
      exact lt_asymm hlt1' hanti
  -- Now all `q` elements of `f` lie in `mid`.
  have hmid_eq : mid = (List.finRange L).map (fun i ↦ oddVal m ⟨r + i.val, by omega⟩) :=
    bobMon_mid_eq hrL
  have hmid_len : mid.length = L := by simp [hmid_eq]
  have hspan : (f ⟨0, by omega⟩).val + (q - 1) ≤ (f ⟨q - 1, by omega⟩).val := by
    have hstep : ∀ t : Fin q, (f ⟨0, by omega⟩).val + t.val ≤ (f t).val := by
      intro t
      induction hn : t.val generalizing t with
      | zero =>
        have ht0 : t = ⟨0, by omega⟩ := Fin.ext hn
        rw [ht0]; simp
      | succ n ih =>
        have hp := ih ⟨n, by omega⟩ rfl
        have hlt : (f ⟨n, by omega⟩).val < (f t).val :=
          f.strictMono (by change n < t.val; omega)
        omega
    exact hstep ⟨q - 1, by omega⟩
  have hqL : q ≤ L := by omega
  refine ⟨hqL, ?_⟩
  have hidx0 : (f ⟨0, by omega⟩).val - hi.length ≤ L - q := by omega
  have h0_lt : (f ⟨0, by omega⟩).val < hi.length + mid.length := by omega
  change ((bobMon m r L)[(f ⟨0, by omega⟩).val]).val ≤ 2 * (r + L - q) + 1
  rw [get_mid _ hf0_ge h0_lt]
  simp only [hmid_eq, List.getElem_map, List.getElem_finRange, oddVal, Fin.val_cast, Fin.val_mk]
  omega

/-- Forward half of Lemma `p:lb-mon-4`: `aliceMon m A ++ bobMon m r L` contains `1 2 ... k`. -/
private theorem aliceMon_bobMon_contains {m k idx : ℕ}
    {A : Finset (Fin m)} (hAcard : A.card = k - 2) (hidx : idx < k - 2)
    (r L : ℕ) (hr_def : r = ((A.sort (· ≤ ·))[idx]'(by simp [hAcard]; omega)).val)
    (hL_def : L = k - (idx + 1)) (hrL : r + L ≤ m) :
    ContainsPattern (1 : Equiv.Perm (Fin k)) (aliceMon m A ++ bobMon m r L) := by
  rw [containsPattern_one_iff]
  let p₁ := ((Finset.univ \ A).sort (· ≤ ·)).reverse.map (evenVal m)
  let p₂ := (A.sort (· ≤ ·)).map (evenVal m)
  let hi := ((List.finRange m).filter (fun t ↦ decide (r + L ≤ t.val))).reverse.map (oddVal m)
  let mid := ((List.finRange m).filter (fun t ↦ decide (r ≤ t.val ∧ t.val < r + L))).map (oddVal m)
  let lo := ((List.finRange m).filter (fun t ↦ decide (t.val < r))).reverse.map (oddVal m)
  have hmid_eq : mid = (List.finRange L).map (fun j ↦ oddVal m ⟨r + j.val, by omega⟩) :=
    bobMon_mid_eq hrL
  have hlen_a : (aliceMon m A).length = p₁.length + p₂.length := List.length_append
  have hlen_p2 : p₂.length = k - 2 := by simp [p₂, hAcard]
  have hlen_mid : mid.length = L := by simp [hmid_eq]
  have hlen_tot : (aliceMon m A ++ bobMon m r L).length =
      (aliceMon m A).length + hi.length + mid.length + lo.length := by
    simp [bobMon, hi, mid, lo, List.length_append]; omega
  let gFun : Fin k → Fin (aliceMon m A ++ bobMon m r L).length := fun t ↦
    if ht : t.val < idx + 1 then ⟨p₁.length + t.val, by omega⟩
    else ⟨(aliceMon m A).length + hi.length + (t.val - (idx + 1)), by omega⟩
  have hg_strict : StrictMono gFun := by
    intro a b hab
    have hab' : a.val < b.val := hab
    by_cases ha : a.val < idx + 1 <;> by_cases hb : b.val < idx + 1
    · simp only [gFun, ha, hb, ↓reduceDIte]
      change p₁.length + a.val < p₁.length + b.val; omega
    · simp only [gFun, ha, hb, ↓reduceDIte]
      change p₁.length + a.val < (aliceMon m A).length + hi.length + (b.val - (idx + 1))
      omega
    · omega
    · simp only [gFun, ha, hb, ↓reduceDIte]
      change (aliceMon m A).length + hi.length + (a.val - (idx + 1)) <
        (aliceMon m A).length + hi.length + (b.val - (idx + 1))
      omega
  let g : Fin k ↪o Fin (aliceMon m A ++ bobMon m r L).length :=
    OrderEmbedding.ofStrictMono gFun hg_strict
  have hg_eq : ∀ t : Fin k, g t = gFun t := fun _ ↦ rfl
  have hval_lt : ∀ (t : Fin k) (ht : t.val < idx + 1),
      (aliceMon m A ++ bobMon m r L)[(g t).val] =
        evenVal m ((A.sort (· ≤ ·))[t.val]'(by simp [hAcard]; omega)) := by
    intro t ht
    have hgt : (g t).val = p₁.length + t.val := by
      rw [hg_eq]; simp only [gFun, ht, ↓reduceDIte]
    have hlt_a : (g t).val < (aliceMon m A).length := by omega
    rw [List.getElem_append_left hlt_a]
    simp only [hgt]
    change (p₁ ++ p₂)[p₁.length + t.val]'(by rw [List.length_append]; omega) = _
    rw [List.getElem_append_right (Nat.le_add_right p₁.length t.val)]
    simp only [p₂, List.getElem_map, Nat.add_sub_cancel_left]
  have hval_ge : ∀ (t : Fin k) (ht : ¬ t.val < idx + 1),
      (aliceMon m A ++ bobMon m r L)[(g t).val] =
        oddVal m ⟨r + (t.val - (idx + 1)), by omega⟩ := by
    intro t ht
    have hgt : (g t).val = (aliceMon m A).length + hi.length + (t.val - (idx + 1)) := by
      rw [hg_eq]; simp only [gFun, ht, ↓reduceDIte]
    have hge_a : (aliceMon m A).length ≤ (g t).val := by omega
    rw [List.getElem_append_right hge_a]
    have hsub : (g t).val - (aliceMon m A).length = hi.length + (t.val - (idx + 1)) := by omega
    simp only [hsub]
    change ((hi ++ mid) ++ lo)[hi.length + (t.val - (idx + 1))]'(by
      rw [List.length_append, List.length_append]; omega) = _
    rw [List.getElem_append_left (by rw [List.length_append]; omega),
      List.getElem_append_right (Nat.le_add_right hi.length _)]
    simp only [hmid_eq, List.getElem_map, List.getElem_finRange, Nat.add_sub_cancel_left,
      Fin.val_cast]
  refine ⟨g, fun a b hab ↦ ?_⟩
  have hab' : a.val < b.val := hab
  by_cases ha : a.val < idx + 1 <;> by_cases hb : b.val < idx + 1
  · simp only [Fin.getElem_fin, hval_lt a ha, hval_lt b hb, evenVal_lt_iff]
    exact finset_sort_strictMono A (by simp [hAcard]; omega) (by simp [hAcard]; omega) hab'
  · simp only [Fin.getElem_fin, hval_lt a ha, hval_ge b hb]
    change 2 * ((A.sort (· ≤ ·))[a.val]'(by simp [hAcard]; omega)).val <
      2 * (r + (b.val - (idx + 1))) + 1
    have hle_r : ((A.sort (· ≤ ·))[a.val]'(by simp [hAcard]; omega)).val ≤ r := by
      rcases eq_or_lt_of_le (show a.val ≤ idx by omega) with heq | hlt'
      · simp [hr_def, heq]
      · rw [hr_def]
        exact le_of_lt (finset_sort_strictMono A (by simp [hAcard]; omega)
          (by simp [hAcard]; omega) hlt')
    omega
  · omega
  · simp only [Fin.getElem_fin, hval_ge a ha, hval_ge b hb, oddVal_lt_iff]
    change r + (a.val - (idx + 1)) < r + (b.val - (idx + 1))
    omega

/-- Backward half of Lemma `p:lb-mon-4`: `aliceMon m B ++ bobMon m r L` avoids `1 2 ... k`. -/
private theorem aliceMon_bobMon_avoids {m k idx : ℕ} (hk : 4 ≤ k) (hmpos : 0 < m)
    {B : Finset (Fin m)} (h0B : (⟨0, hmpos⟩ : Fin m) ∈ B) (hBcard : B.card = k - 2)
    (hidx : idx < k - 2) (r L : ℕ)
    (hr_lt : r < ((B.sort (· ≤ ·))[idx]'(by simp [hBcard]; omega)).val)
    (hL_def : L = k - (idx + 1)) (hrL : r + L ≤ m)
    (hstep_B : ∀ t : ℕ, (ht : t < k - 2) → idx ≤ t →
      ((B.sort (· ≤ ·))[idx]'(by simp [hBcard]; omega)).val + (t - idx) ≤
        ((B.sort (· ≤ ·))[t]'(by simp [hBcard]; omega)).val) :
    ¬ ContainsPattern (1 : Equiv.Perm (Fin k)) (aliceMon m B ++ bobMon m r L) := by
  rw [containsPattern_one_iff]
  rintro ⟨f, hst⟩
  let leftSet := Finset.univ.filter fun t : Fin k ↦ (f t).val < (aliceMon m B).length
  set j := leftSet.card
  have hleft_iff : ∀ t : Fin k, (f t).val < (aliceMon m B).length ↔ t.val < j := by
    have hdown : ∀ a b : Fin k, a ≤ b → b ∈ leftSet → a ∈ leftSet := fun a b hab hb ↦ by
      simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact lt_of_le_of_lt (f.monotone hab) hb
    have heq_set : leftSet = Finset.univ.filter fun t : Fin k ↦ t.val < j := by
      by_contra hne_s
      have hsub : ∃ t : Fin k, (t ∈ leftSet ∧ j ≤ t.val) ∨ (t ∉ leftSet ∧ t.val < j) := by
        by_contra h
        push Not at h
        apply hne_s
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ht ↦ (h t).1 ht, fun ht ↦ by_contra fun hnt ↦ not_le_of_gt ht ((h t).2 hnt)⟩
      rcases hsub with ⟨t, ⟨ht, hge⟩ | ⟨hnt, hlt⟩⟩
      · have hsub1 : (Finset.univ.filter fun u : Fin k ↦ u.val ≤ t.val) ⊆ leftSet := by
          intro u hu
          exact hdown u t (Finset.mem_filter.mp hu).2 ht
        have hc := Finset.card_le_card hsub1
        have hc2 : (Finset.univ.filter fun u : Fin k ↦ u.val ≤ t.val).card = t.val + 1 := by
          have hbi : (Finset.univ.filter fun u : Fin k ↦ u.val ≤ t.val) =
              (Finset.range (t.val + 1)).attach.image fun x ↦ ⟨x.1, by
                have := Finset.mem_range.mp x.2; omega⟩ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun hu ↦ ⟨u.val, by omega, rfl⟩, by rintro ⟨_, hx, rfl⟩; dsimp only; omega⟩
          rw [hbi, Finset.card_image_of_injective _ fun x y h ↦
            Subtype.ext (congrArg Fin.val h), Finset.card_attach, Finset.card_range]
        omega
      · have hsub1 : leftSet ⊆ Finset.univ.filter fun u : Fin k ↦ u.val < t.val := by
          intro u hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          exact hnt (hdown t u (not_lt.mp hge) hu)
        have hc := Finset.card_le_card hsub1
        have hc2 : (Finset.univ.filter fun u : Fin k ↦ u.val < t.val).card = t.val := by
          have hbi : (Finset.univ.filter fun u : Fin k ↦ u.val < t.val) =
              (Finset.range t.val).attach.image fun x ↦ ⟨x.1, by
                have := Finset.mem_range.mp x.2; omega⟩ := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun hu ↦ ⟨u.val, hu, rfl⟩, by rintro ⟨_, hx, rfl⟩; exact hx⟩
          rw [hbi, Finset.card_image_of_injective _ fun x y h ↦
            Subtype.ext (congrArg Fin.val h), Finset.card_attach, Finset.card_range]
        omega
    intro t
    have := Finset.ext_iff.mp heq_set t
    simpa [leftSet] using this
  have hj_le_k : j ≤ k := by
    have := Finset.card_le_univ leftSet
    simpa using this
  -- Restriction of `f` to `aliceMon m B` of length `j`:
  let f₁ : Fin j ↪o Fin (aliceMon m B).length :=
    OrderEmbedding.ofStrictMono (fun t ↦ ⟨(f ⟨t.val, by omega⟩).val,
      (hleft_iff ⟨t.val, by omega⟩).mpr t.isLt⟩) fun a b hab ↦ f.strictMono hab
  have hf₁ : ∀ t : Fin j, (f₁ t).val = (f ⟨t.val, by omega⟩).val := fun _ ↦ rfl
  have hst₁ : StrictMono fun t ↦ (aliceMon m B)[f₁ t] := fun a b hab ↦ by
    have h : ((aliceMon m B ++ bobMon m r L)[(f ⟨a.val, by omega⟩).val]).val <
        ((aliceMon m B ++ bobMon m r L)[(f ⟨b.val, by omega⟩).val]).val :=
      Fin.lt_def.mp (hst (show (⟨a.val, by omega⟩ : Fin k) < ⟨b.val, by omega⟩ from hab))
    rw [List.getElem_append_left ((hleft_iff ⟨a.val, by omega⟩).mpr a.isLt),
      List.getElem_append_left ((hleft_iff ⟨b.val, by omega⟩).mpr b.isLt)] at h
    exact Fin.lt_def.mpr (by simpa only [Fin.getElem_fin, hf₁] using h)
  have hBbound := aliceMon_is_bound hmpos h0B hBcard f₁ hst₁
  have hj_le : j ≤ k - 2 := hBbound.1
  -- Restriction of `f` to `bobMon m r L` of length `q = k - j ≥ 2`:
  set q := k - j
  have hq2 : 2 ≤ q := by omega
  have hlen_ab : (aliceMon m B ++ bobMon m r L).length =
      (aliceMon m B).length + (bobMon m r L).length := List.length_append
  have hge_j : ∀ t : Fin q, (aliceMon m B).length ≤ (f ⟨j + t.val, by omega⟩).val := fun t ↦
    not_lt.mp fun hlt ↦ by
      have := (hleft_iff ⟨j + t.val, by omega⟩).mp hlt
      dsimp only at this
      omega
  let f₂ : Fin q ↪o Fin (bobMon m r L).length :=
    OrderEmbedding.ofStrictMono (fun t ↦ ⟨(f ⟨j + t.val, by omega⟩).val - (aliceMon m B).length,
      by have := (f ⟨j + t.val, by omega⟩).isLt; have := hge_j t; omega⟩)
      fun a b hab ↦ by
        have h1 : (f ⟨j + a.val, by omega⟩).val < (f ⟨j + b.val, by omega⟩).val :=
          f.strictMono (by change j + a.val < j + b.val; have : a.val < b.val := hab; omega)
        have h2 := hge_j a
        change (f ⟨j + a.val, by omega⟩).val - (aliceMon m B).length <
          (f ⟨j + b.val, by omega⟩).val - (aliceMon m B).length
        omega
  have hf₂ : ∀ t : Fin q,
      (f₂ t).val = (f ⟨j + t.val, by omega⟩).val - (aliceMon m B).length := fun _ ↦ rfl
  have hst₂ : StrictMono fun t ↦ (bobMon m r L)[f₂ t] := fun a b hab ↦ by
    have h : ((aliceMon m B ++ bobMon m r L)[(f ⟨j + a.val, by omega⟩).val]).val <
        ((aliceMon m B ++ bobMon m r L)[(f ⟨j + b.val, by omega⟩).val]).val :=
      Fin.lt_def.mp (hst (show (⟨j + a.val, by omega⟩ : Fin k) < ⟨j + b.val, by omega⟩ by
        change j + a.val < j + b.val; exact Nat.add_lt_add_left hab j))
    rw [List.getElem_append_right (hge_j a), List.getElem_append_right (hge_j b)] at h
    exact Fin.lt_def.mpr (by simpa only [Fin.getElem_fin, hf₂] using h)
  have hBob := bobMon_is_bound hrL hq2 f₂ hst₂
  have hj_ge : idx + 1 ≤ j := by omega
  have hlast1 := Fin.le_def.mp (hBbound.2 (by omega) hj_le)
  have hstep1 := hstep_B (j - 1) (by omega) (by omega)
  have hcross : ((aliceMon m B ++ bobMon m r L)[(f ⟨j - 1, by omega⟩).val]).val <
      ((aliceMon m B ++ bobMon m r L)[(f ⟨j + 0, by omega⟩).val]).val :=
    Fin.lt_def.mp (hst (show (⟨j - 1, by omega⟩ : Fin k) < ⟨j + 0, by omega⟩ by
      change j - 1 < j + 0; omega))
  have h1_val : ((aliceMon m B ++ bobMon m r L)[(f ⟨j - 1, by omega⟩).val]).val =
      ((aliceMon m B)[f₁ ⟨j - 1, by omega⟩]).val := by
    rw [List.getElem_append_left ((hleft_iff ⟨j - 1, by omega⟩).mpr (by change j - 1 < j; omega))]
    simp only [Fin.getElem_fin, hf₁]
  have h2_val : ((aliceMon m B ++ bobMon m r L)[(f ⟨j + 0, by omega⟩).val]).val =
      ((bobMon m r L)[f₂ ⟨0, by omega⟩]).val := by
    rw [List.getElem_append_right (hge_j ⟨0, by omega⟩)]
    simp only [Fin.getElem_fin, hf₂]
  have hcross' : ((aliceMon m B)[f₁ ⟨j - 1, by omega⟩]).val <
      ((bobMon m r L)[f₂ ⟨0, by omega⟩]).val := by
    rw [← h1_val, ← h2_val]; exact hcross
  have hlast1' : 2 * ((B.sort (· ≤ ·))[j - 1]'(by simp [hBcard]; omega)).val ≤
      ((aliceMon m B)[f₁ ⟨j - 1, by omega⟩]).val := hlast1
  have hbob2 := hBob.2
  omega

/-- Alice's prefix `α(S)` and Bob's suffix `β(r, L)` distinguish distinct `(k - 2)`-element
subsets `S, T ⊆ Fin m` containing `0` (the core of Lemma `p:lb-mon-4`, `main.tex:347`). -/
private theorem aliceMon_bobMon_distinguish {m k : ℕ} (hk : 4 ≤ k) (hm : k - 2 ≤ m)
    {S T : Finset (Fin m)} (h0S : (⟨0, by omega⟩ : Fin m) ∈ S)
    (h0T : (⟨0, by omega⟩ : Fin m) ∈ T)
    (hScard : S.card = k - 2) (hTcard : T.card = k - 2) (hne : S ≠ T) :
    ∃ r L : ℕ,
      (ContainsPattern (1 : Equiv.Perm (Fin k)) (aliceMon m S ++ bobMon m r L) ∧
        ¬ ContainsPattern (1 : Equiv.Perm (Fin k)) (aliceMon m T ++ bobMon m r L)) ∨
      (ContainsPattern (1 : Equiv.Perm (Fin k)) (aliceMon m T ++ bobMon m r L) ∧
        ¬ ContainsPattern (1 : Equiv.Perm (Fin k)) (aliceMon m S ++ bobMon m r L)) := by
  have hmpos : 0 < m := by omega
  have hsort_ne : S.sort (· ≤ ·) ≠ T.sort (· ≤ ·) := by
    intro h
    apply hne
    ext x
    rw [← Finset.mem_sort (· ≤ ·), h, Finset.mem_sort (· ≤ ·)]
  have hlenS : (S.sort (· ≤ ·)).length = k - 2 := by simp [hScard]
  have hlenT : (T.sort (· ≤ ·)).length = k - 2 := by simp [hTcard]
  have hex_diff : ∃ i : ℕ, ∃ hi : i < k - 2,
      (S.sort (· ≤ ·))[i]'(by omega) ≠ (T.sort (· ≤ ·))[i]'(by omega) := by
    by_contra hall
    push Not at hall
    apply hsort_ne
    exact List.ext_getElem (hlenS.trans hlenT.symm) fun i hi1 hi2 ↦ hall i (by omega)
  obtain ⟨i, hi_lt, hi_ne⟩ := hex_diff
  have hone_dir : ∀ (A B : Finset (Fin m)) (h0A : (⟨0, hmpos⟩ : Fin m) ∈ A)
      (h0B : (⟨0, hmpos⟩ : Fin m) ∈ B) (hAcard : A.card = k - 2) (hBcard : B.card = k - 2)
      (idx : ℕ) (hidx : idx < k - 2),
      (A.sort (· ≤ ·))[idx]'(by simp [hAcard]; omega) <
        (B.sort (· ≤ ·))[idx]'(by simp [hBcard]; omega) →
      ∃ r L : ℕ,
        ContainsPattern (1 : Equiv.Perm (Fin k)) (aliceMon m A ++ bobMon m r L) ∧
        ¬ ContainsPattern (1 : Equiv.Perm (Fin k)) (aliceMon m B ++ bobMon m r L) := by
    intro A B _ h0B hAcard hBcard idx hidx hlt_ab
    set r := ((A.sort (· ≤ ·))[idx]'(by simp [hAcard]; omega)).val with hr_def
    set L := k - (idx + 1) with hL_def
    have hstep_B : ∀ t : ℕ, (ht : t < k - 2) → idx ≤ t →
        ((B.sort (· ≤ ·))[idx]'(by simp [hBcard]; omega)).val + (t - idx) ≤
          ((B.sort (· ≤ ·))[t]'(by simp [hBcard]; omega)).val := by
      intro t ht hle
      induction t with
      | zero =>
        have : idx = 0 := by omega
        subst this; simp
      | succ t ih =>
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · simp
        · have hprev := ih (by omega) (by omega)
          have hst := finset_sort_strictMono B (by simp [hBcard]; omega)
            (by simp [hBcard]; omega) (Nat.lt_succ_self t)
          have hst' : ((B.sort (· ≤ ·))[t]'(by simp [hBcard]; omega)).val <
              ((B.sort (· ≤ ·))[t + 1]'(by simp [hBcard]; omega)).val := hst
          omega
    have hr_lt : r < ((B.sort (· ≤ ·))[idx]'(by simp [hBcard]; omega)).val := hlt_ab
    have hrL : r + L ≤ m := by
      have hlastB := hstep_B (k - 3) (by omega) (by omega)
      have hlast_lt : ((B.sort (· ≤ ·))[k - 3]'(by simp [hBcard]; omega)).val < m :=
        ((B.sort (· ≤ ·))[k - 3]'(by simp [hBcard]; omega)).isLt
      omega
    exact ⟨r, L, aliceMon_bobMon_contains hAcard hidx r L hr_def hL_def hrL,
      aliceMon_bobMon_avoids hk hmpos h0B hBcard hidx r L hr_lt hL_def hrL hstep_B⟩
  rcases lt_or_gt_of_ne hi_ne with hlt | hgt
  · rcases hone_dir S T h0S h0T hScard hTcard i hi_lt hlt with ⟨r, L, h1, h2⟩
    exact ⟨r, L, Or.inl ⟨h1, h2⟩⟩
  · rcases hone_dir T S h0T h0S hTcard hScard i hi_lt hgt with ⟨r, L, h1, h2⟩
    exact ⟨r, L, Or.inr ⟨h1, h2⟩⟩

/-- Elementary binomial lower bound: `b ^ b * a.choose b ≥ a ^ b` (equivalently
`a.choose b ≥ (a / b) ^ b`) for `b ≤ a`. -/
private theorem pow_le_pow_mul_choose {a b : ℕ} (hba : b ≤ a) :
    a ^ b ≤ b ^ b * a.choose b := by
  have hprod : ∀ m : ℕ, m ≤ b →
      a ^ m * b.descFactorial m ≤ b ^ m * a.descFactorial m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      have ih' := ihm (by omega)
      rw [pow_succ, Nat.descFactorial_succ, pow_succ, Nat.descFactorial_succ]
      have hpair : a * (b - m) ≤ b * (a - m) := by
        zify [show m ≤ b by omega, show m ≤ a by omega]
        nlinarith
      calc
        a ^ m * a * ((b - m) * b.descFactorial m)
            = (a * (b - m)) * (a ^ m * b.descFactorial m) := by ring
        _ ≤ (b * (a - m)) * (b ^ m * a.descFactorial m) :=
            Nat.mul_le_mul hpair ih'
        _ = b ^ m * b * ((a - m) * a.descFactorial m) := by ring
  have h1 : a ^ b * b.factorial ≤ b ^ b * a.descFactorial b := by
    simpa [Nat.descFactorial_self] using hprod b le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : a ^ b * b.factorial ≤ (b ^ b * a.choose b) * b.factorial := by
    calc
      a ^ b * b.factorial ≤ b ^ b * (b.factorial * a.choose b) := h1
      _ = (b ^ b * a.choose b) * b.factorial := by ring
  exact Nat.le_of_mul_le_mul_right h2 (Nat.factorial_pos b)

/-- Prepending `Fin.last n` at the start of a stream preserves `1 2 ... k`-containment for
`k ≥ 2`. -/
private theorem containsPattern_one_cons_last {k n : ℕ} (hk : 2 ≤ k) (τ : List (Fin n)) :
    ContainsPattern (1 : Equiv.Perm (Fin k)) (Fin.last n :: τ.map Fin.castSucc) ↔
      ContainsPattern (1 : Equiv.Perm (Fin k)) τ := by
  rw [containsPattern_one_iff, containsPattern_one_iff]
  constructor
  · rintro ⟨f, hst⟩
    have hf0 : 0 < (f ⟨0, by omega⟩).val := by
      by_contra h0
      have h0' : (f ⟨0, by omega⟩).val = 0 := by omega
      have h01 : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by decide)
      have hlt := hst h01
      have hf1 : 0 < (f ⟨1, by omega⟩).val := by
        have : (f ⟨0, by omega⟩).val < (f ⟨1, by omega⟩).val := f.strictMono h01
        omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hf1.ne'
      simp only [Fin.getElem_fin, h0', hj, List.getElem_cons_zero, List.getElem_cons_succ,
        List.getElem_map] at hlt
      exact absurd hlt (not_lt_of_gt (Fin.castSucc_lt_last _))
    have hall : ∀ i : Fin k, 0 < (f i).val := fun i ↦
      lt_of_lt_of_le hf0 (f.monotone (Fin.le_def.mpr (Nat.zero_le _)))
    let g : Fin k ↪o Fin τ.length :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val - 1, by
        have hlt := (f i).isLt
        have hlen : (Fin.last n :: τ.map Fin.castSucc).length = τ.length + 1 := by simp
        have := hall i
        omega⟩) fun a b hab ↦ by
          have := f.strictMono hab; have := hall a
          change (f a).val - 1 < (f b).val - 1; omega
    have hg : ∀ i : Fin k, (g i).val = (f i).val - 1 := fun _ ↦ rfl
    refine ⟨g, fun a b hab ↦ ?_⟩
    have hlt := hst hab
    have ha := hall a
    have hb := hall b
    obtain ⟨ia, hia⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨ib, hib⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    simp only [Fin.getElem_fin, hia, hib, List.getElem_cons_succ, List.getElem_map,
      Fin.castSucc_lt_castSucc_iff] at hlt
    exact Fin.lt_def.mpr (by
      simpa only [Fin.getElem_fin, hg, hia, hib, Nat.succ_sub_one] using Fin.lt_def.mp hlt)
  · rintro ⟨f, hst⟩
    let g : Fin k ↪o Fin (Fin.last n :: τ.map Fin.castSucc).length :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val + 1, by simp⟩) fun a b hab ↦ by
        have := f.strictMono hab
        change (f a).val + 1 < (f b).val + 1; omega
    have hg : ∀ i : Fin k, (g i).val = (f i).val + 1 := fun _ ↦ rfl
    refine ⟨g, fun a b hab ↦ ?_⟩
    simpa only [Fin.getElem_fin, hg, List.getElem_cons_succ, List.getElem_map,
      Fin.castSucc_lt_castSucc_iff] using hst hab

/-- Prepending `Fin.last n` reduces `1-PPM_n` to `1-PPM_{n+1}` with zero extra space for `k ≥ 2`. -/
private theorem solvableInSpace_one_pred {k n b : ℕ} (hk : 2 ≤ k)
    (hsol : SolvableInSpace (ppmProblem (1 : Equiv.Perm (Fin k)) (n + 1)) 1 b) :
    SolvableInSpace (ppmProblem (1 : Equiv.Perm (Fin k)) n) 1 b := by
  rcases solvableInSpace_iff.mp hsol with ⟨m, A, hm, hA⟩
  let B : Algorithm (Fin m) (Fin n) Bool :=
    { init := A.update A.init (Fin.last n)
      update := fun q x ↦ A.update q x.castSucc
      output := A.output }
  have hst : ∀ (q : Fin m) (s : List (Fin n)),
      B.stateFrom q s = A.stateFrom q (s.map Fin.castSucc) := by
    intro q s
    induction s generalizing q with
    | nil => rfl
    | cons a s ih => exact ih (A.update q a.castSucc)
  refine solvableInSpace_iff.mpr ⟨m, B, hm, solvesInPasses_iff.mpr fun τ hτ ↦ ?_⟩
  have hτ' : IsPermStream n τ := mem_ppmProblem_domain.mp hτ
  have hperm' : IsPermStream (n + 1) (Fin.last n :: τ.map Fin.castSucc) := by
    rw [isPermStream_iff_nodup_length]
    refine ⟨List.nodup_cons.mpr ⟨fun hmem ↦ ?_,
      (isSeqStream_iff_nodup.mp hτ'.isSeqStream).map (Fin.castSucc_injective n)⟩,
      by simp [hτ'.length_eq]⟩
    rcases List.mem_map.mp hmem with ⟨u, -, hu⟩
    exact absurd hu (Fin.castSucc_lt_last u).ne
  have hrun : B.run (repeatStream 1 τ) =
      A.run (repeatStream 1 (Fin.last n :: τ.map Fin.castSucc)) := by
    simp only [repeatStream_one, Algorithm.run, Algorithm.state, B, hst,
      Algorithm.stateFrom_cons]
  rw [hrun, solvesInPasses_iff.mp hA _ (mem_ppmProblem_domain.mpr hperm'),
    mem_ppmProblem_yes, mem_ppmProblem_yes]
  simp only [hτ', hperm', true_and, containsPattern_one_cons_last hk]

/-- Lemma `p:lb-mon-4` (`main.tex:347`): if $\pi$ is a monotone permutation of length $k \ge 4$
and $n > k^2$, then any $b$-bit 1-pass streaming algorithm solving $\pi\text{-}\mathrm{PPM}_n$
satisfies $n^k \le 2^{16 b}$ (equivalently $b \ge \frac{1}{16} k \log_2 n$). -/
theorem monotone_lb_ge_four {k n b : ℕ} {π : Equiv.Perm (Fin k)} (hmon : IsMonotone π)
    (hk : 4 ≤ k) (hn : k ^ 2 < n) (hsol : SolvableInSpace (ppmProblem π n) 1 b) :
    n ^ k ≤ 2 ^ (16 * b) := by
  -- Reduce to `π = 1` via complement.
  have hinc : SolvableInSpace (ppmProblem (1 : Equiv.Perm (Fin k)) n) 1 b := by
    rcases isMonotone_eq_iff π |>.mp hmon with rfl | rfl
    · exact hsol
    · rw [show (Fin.revPerm : Equiv.Perm (Fin k)) = permComplement 1 by
        ext i; simp [permComplement_apply]] at hsol
      exact (solvableInSpace_complement_ppm_iff 1).mp hsol
  -- Reduce to even `2 * m` where `m = n / 2` (so `2 * m = n` or `2 * m + 1 = n`).
  set m := n / 2
  have h2m_sol : SolvableInSpace (ppmProblem (1 : Equiv.Perm (Fin k)) (2 * m)) 1 b := by
    have hdiv := Nat.div_add_mod n 2
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hmod with h0 | h1
    · have heq : 2 * m = n := by omega
      rwa [heq]
    · have heq : 2 * m + 1 = n := by omega
      rw [← heq] at hinc
      exact solvableInSpace_one_pred (by omega) hinc
  rcases solvableInSpace_iff.mp h2m_sol with ⟨s, A, hs, hA⟩
  have hA' := solvesInPasses_iff.mp hA
  -- Define the family `ℱ` of `(k - 2)`-element subsets of `Fin m` containing `0`.
  have h17 : 17 ≤ n := by nlinarith
  have hm_ge_k : k ≤ m := by
    have h4k : 4 * k ≤ k ^ 2 := by nlinarith
    omega
  have hmpos : 0 < m := by omega
  have hm_ge : k - 2 ≤ m := by omega
  let fam : Finset (Finset (Fin m)) :=
    (Finset.univ.erase (⟨0, hmpos⟩ : Fin m)).powersetCard (k - 3) |>.image
      (insert ⟨0, hmpos⟩)
  -- `A.state (aliceMon m S)` must be injective on `fam`!
  have hinj : Set.InjOn (fun S ↦ A.state (aliceMon m S)) fam := by
    intro S hS T hT hst_eq
    by_contra hne
    rcases Finset.mem_image.mp hS with ⟨S', hS', rfl⟩
    rcases Finset.mem_image.mp hT with ⟨T', hT', rfl⟩
    have hS'mem := Finset.mem_powersetCard.mp hS'
    have hT'mem := Finset.mem_powersetCard.mp hT'
    have h0_not_S' : (⟨0, hmpos⟩ : Fin m) ∉ S' := fun h ↦
      (Finset.mem_erase.mp (hS'mem.1 h)).1 rfl
    have h0_not_T' : (⟨0, hmpos⟩ : Fin m) ∉ T' := fun h ↦
      (Finset.mem_erase.mp (hT'mem.1 h)).1 rfl
    have hScard : (insert (⟨0, hmpos⟩ : Fin m) S').card = k - 2 := by
      rw [Finset.card_insert_of_notMem h0_not_S', hS'mem.2]; omega
    have hTcard : (insert (⟨0, hmpos⟩ : Fin m) T').card = k - 2 := by
      rw [Finset.card_insert_of_notMem h0_not_T', hT'mem.2]; omega
    obtain ⟨r, L, hdist⟩ := aliceMon_bobMon_distinguish hk hm_ge
      (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _) hScard hTcard hne
    have hrun_eq :
        A.run (repeatStream 1 (aliceMon m (insert ⟨0, hmpos⟩ S') ++ bobMon m r L)) =
        A.run (repeatStream 1 (aliceMon m (insert ⟨0, hmpos⟩ T') ++ bobMon m r L)) := by
      simp only [repeatStream_one, Algorithm.run, Algorithm.state_append, hst_eq]
    have h1 := hA' _ (mem_ppmProblem_domain.mpr
      (aliceMon_bobMon_isPerm (r := r) (L := L) (insert ⟨0, hmpos⟩ S')))
    have h2 := hA' _ (mem_ppmProblem_domain.mpr
      (aliceMon_bobMon_isPerm (r := r) (L := L) (insert ⟨0, hmpos⟩ T')))
    rw [hrun_eq, mem_ppmProblem_yes] at h1
    rw [mem_ppmProblem_yes] at h2
    rcases hdist with ⟨hyes, hno⟩ | ⟨hyes, hno⟩
    · have ht := h1.mpr ⟨aliceMon_bobMon_isPerm _, hyes⟩
      exact hno (h2.mp ht).2
    · have ht := h2.mpr ⟨aliceMon_bobMon_isPerm _, hyes⟩
      exact hno (h1.mp ht).2
  -- Hence `(m - 1).choose (k - 3) = fam.card ≤ s ≤ 2 ^ b`.
  have hfam_card : fam.card = (m - 1).choose (k - 3) := by
    rw [Finset.card_image_of_injOn (fun U hU V hV heq ↦ by
        have h0U : (⟨0, hmpos⟩ : Fin m) ∉ U := fun h ↦
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hU).1 h)).1 rfl
        have h0V : (⟨0, hmpos⟩ : Fin m) ∉ V := fun h ↦
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hV).1 h)).1 rfl
        have := congrArg (fun X ↦ X.erase (⟨0, hmpos⟩ : Fin m)) heq
        simpa [Finset.erase_insert h0U, Finset.erase_insert h0V] using this),
      Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hchoose_le : (m - 1).choose (k - 3) ≤ 2 ^ b := by
    have hc1 : fam.card ≤ (Finset.univ : Finset (Fin s)).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_univ _
    rw [hfam_card, Finset.card_univ, Fintype.card_fin] at hc1
    exact hc1.trans hs
  -- Pure-`ℕ` arithmetic: `n ^ k ≤ ((m - 1).choose (k - 3)) ^ 16 ≤ (2 ^ b) ^ 16 = 2 ^ (16 * b)`.
  have hm1_ge : k - 3 ≤ m - 1 := by omega
  -- Step 1: `n * (k - 3) ^ 4 ≤ (m - 1) ^ 4` for all `k ≥ 4, n > k ^ 2`.
  have hstep1 : n * (k - 3) ^ 4 ≤ (m - 1) ^ 4 := by
    have h2m1 : n - 3 ≤ 2 * (m - 1) := by omega
    have hsq_le : (k - 3) ^ 2 ≤ n - 16 := by
      have h1 : k ^ 2 + 1 ≤ n := hn
      have h2 : (k - 3) ^ 2 + 6 * k = k ^ 2 + 9 := by zify [show 3 ≤ k by omega]; ring
      omega
    have hpow4_le : (k - 3) ^ 4 ≤ (n - 16) ^ 2 := by
      calc
        (k - 3) ^ 4 = ((k - 3) ^ 2) ^ 2 := by ring
        _ ≤ (n - 16) ^ 2 := Nat.pow_le_pow_left hsq_le 2
    have hpoly : 16 * n * (n - 16) ^ 2 ≤ (n - 3) ^ 4 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h17
      have hsub1 : 17 + d - 16 = d + 1 := by omega
      have hsub2 : 17 + d - 3 = d + 14 := by omega
      rw [hsub1, hsub2]
      nlinarith [sq_nonneg d, sq_nonneg (d * d)]
    have h16 : 16 * (n * (k - 3) ^ 4) ≤ 16 * (m - 1) ^ 4 := by
      calc
        16 * (n * (k - 3) ^ 4) = 16 * n * (k - 3) ^ 4 := by ring
        _ ≤ 16 * n * (n - 16) ^ 2 := Nat.mul_le_mul_left _ hpow4_le
        _ ≤ (n - 3) ^ 4 := hpoly
        _ ≤ (2 * (m - 1)) ^ 4 := Nat.pow_le_pow_left h2m1 4
        _ = 16 * (m - 1) ^ 4 := by ring
    exact Nat.le_of_mul_le_mul_left h16 (by decide)
  -- Step 2: `n ^ (k - 3) ≤ ((m - 1).choose (k - 3)) ^ 4`.
  have hstep2 : n ^ (k - 3) ≤ ((m - 1).choose (k - 3)) ^ 4 := by
    have hpos : 0 < (k - 3) ^ (4 * (k - 3)) := Nat.pow_pos (by omega)
    have hbin := pow_le_pow_mul_choose hm1_ge
    have hbin4 := Nat.pow_le_pow_left hbin 4
    have hleft : n ^ (k - 3) * (k - 3) ^ (4 * (k - 3)) ≤
        ((m - 1).choose (k - 3)) ^ 4 * (k - 3) ^ (4 * (k - 3)) := by
      calc
        n ^ (k - 3) * (k - 3) ^ (4 * (k - 3))
            = (n * (k - 3) ^ 4) ^ (k - 3) := by
              rw [mul_pow, ← pow_mul, mul_comm 4 (k - 3)]
        _ ≤ ((m - 1) ^ 4) ^ (k - 3) := Nat.pow_le_pow_left hstep1 (k - 3)
        _ = ((m - 1) ^ (k - 3)) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((k - 3) ^ (k - 3) * (m - 1).choose (k - 3)) ^ 4 := hbin4
        _ = ((m - 1).choose (k - 3)) ^ 4 * (k - 3) ^ (4 * (k - 3)) := by
              rw [mul_pow, ← pow_mul, mul_comm (k - 3) 4, mul_comm]
    exact Nat.le_of_mul_le_mul_right hleft hpos
  -- Step 3: `n ^ k ≤ n ^ (4 * (k - 3)) ≤ ((m - 1).choose (k - 3)) ^ 16 ≤ 2 ^ (16 * b)`.
  calc
    n ^ k ≤ n ^ (4 * (k - 3)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (n ^ (k - 3)) ^ 4 := by rw [← pow_mul, mul_comm]
    _ ≤ (((m - 1).choose (k - 3)) ^ 4) ^ 4 := Nat.pow_le_pow_left hstep2 4
    _ = ((m - 1).choose (k - 3)) ^ 16 := by rw [← pow_mul]
    _ ≤ (2 ^ b) ^ 16 := Nat.pow_le_pow_left hchoose_le 16
    _ = 2 ^ (16 * b) := by rw [← pow_mul, mul_comm]

/-! ### Theorem `p:compl-mon` (`main.tex:205`): tight $\Theta(k \log n)$ space -/

/-- Transfer a streaming algorithm for `seqPpmProblem π n` to `ppmProblem π n`. -/
private theorem solvableInSpace_ppm_of_seqPpm {k n p b : ℕ} {π : Equiv.Perm (Fin k)}
    (h : SolvableInSpace (seqPpmProblem π n) p b) :
    SolvableInSpace (ppmProblem π n) p b :=
  minPassSpace_le_iff.mp (le_trans (minPassSpace_ppm_le_seqPpm π) (minPassSpace_le_iff.mpr h))

/-- Theorem `p:compl-mon` (`main.tex:205`), exact natural-number form: for every monotone pattern
$\pi$ of length $k \ge 2$ and every $n > k^2$, both $\pi\text{-}\mathrm{PPM}_n$ and
$\pi\text{-}\mathrm{SequencePPM}_n$ are 1-pass solvable in $k \lceil \log_2 n \rceil$ bits, and
every 1-pass $b$-bit algorithm for either problem satisfies $n^k \le 2^{16 b}$ (with universal
constant $16$ independent of $k$). -/
theorem theorem_compl_mon {k n : ℕ} {π : Equiv.Perm (Fin k)} (hmon : IsMonotone π)
    (hk : 2 ≤ k) (hn : k ^ 2 < n) :
    SolvableInSpace (ppmProblem π n) 1 (k * Nat.clog 2 n) ∧
      SolvableInSpace (seqPpmProblem π n) 1 (k * Nat.clog 2 n) ∧
      (∀ b : ℕ, SolvableInSpace (ppmProblem π n) 1 b → n ^ k ≤ 2 ^ (16 * b)) ∧
      (∀ b : ℕ, SolvableInSpace (seqPpmProblem π n) 1 b → n ^ k ≤ 2 ^ (16 * b)) := by
  have hlb_ppm : ∀ b : ℕ, SolvableInSpace (ppmProblem π n) 1 b → n ^ k ≤ 2 ^ (16 * b) := by
    intro b hsol
    by_cases hk4 : 4 ≤ k
    · exact monotone_lb_ge_four hmon hk4 hn hsol
    · have hlb := monotone_lb_ge_two hmon hk hsol
      have hn5 : 5 ≤ n := by
        have : k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl <;> omega
      have hb1 : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        rw [hb0] at hlb
        norm_num at hlb
        omega
      have hn_le : n ≤ 2 ^ (3 * b) := by
        have h1 : n ≤ 3 * 2 ^ b := by omega
        have h2 : 3 ≤ 2 ^ (2 * b) := by
          have : 2 ^ 2 ≤ 2 ^ (2 * b) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        calc
          n ≤ 3 * 2 ^ b := h1
          _ ≤ 2 ^ (2 * b) * 2 ^ b := Nat.mul_le_mul_right _ h2
          _ = 2 ^ (3 * b) := by rw [← pow_add]; congr 1; omega
      calc
        n ^ k ≤ (2 ^ (3 * b)) ^ k := Nat.pow_le_pow_left hn_le k
        _ = 2 ^ (3 * b * k) := by rw [← pow_mul]
        _ ≤ 2 ^ (16 * b) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  exact ⟨solvableInSpace_monotone_ppm hmon, solvableInSpace_monotone_seqPpm hmon (by omega),
    hlb_ppm, fun b hsol ↦ hlb_ppm b (solvableInSpace_ppm_of_seqPpm hsol)⟩

/-- Theorem `p:compl-mon` (`main.tex:205`), real-valued $\Theta(k \log n)$ form with universal
constants independent of $k$: for every monotone pattern $\pi$ of length $k \ge 2$ and $n > k^2$,
both $\pi\text{-}\mathrm{PPM}_n$ and $\pi\text{-}\mathrm{SequencePPM}_n$ have
$\mathrm{minSpace} \le k \lceil \log_2 n \rceil$, and every 1-pass $b$-bit algorithm for either
problem uses at least $\frac{1}{16} k \log_2 n$ bits. -/
theorem theorem_compl_mon_real {k n : ℕ} {π : Equiv.Perm (Fin k)} (hmon : IsMonotone π)
    (hk : 2 ≤ k) (hn : k ^ 2 < n) :
    minSpace (ppmProblem π n) ≤ k * Nat.clog 2 n ∧
      minSpace (seqPpmProblem π n) ≤ k * Nat.clog 2 n ∧
      (∀ b : ℕ, SolvableInSpace (ppmProblem π n) 1 b →
        ((k : ℝ) * Real.logb 2 n) / 16 ≤ (b : ℝ)) ∧
      (∀ b : ℕ, SolvableInSpace (seqPpmProblem π n) 1 b →
        ((k : ℝ) * Real.logb 2 n) / 16 ≤ (b : ℝ)) := by
  have hmain := theorem_compl_mon hmon hk hn
  have hlb : ∀ b : ℕ, n ^ k ≤ 2 ^ (16 * b) → ((k : ℝ) * Real.logb 2 n) / 16 ≤ (b : ℝ) := by
    intro b hpow
    have hn_pos : (0 : ℝ) < n := by
      have : 0 < k ^ 2 := by nlinarith
      exact_mod_cast lt_trans this hn
    have hle_real : ((n : ℝ) ^ k) ≤ (2 : ℝ) ^ (16 * b) := by
      exact_mod_cast hpow
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle_real
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    push_cast at hlog
    linarith
  exact ⟨minSpace_le_iff.mpr hmain.1, minSpace_le_iff.mpr hmain.2.1,
    fun b hsol ↦ hlb b (hmain.2.2.1 b hsol),
    fun b hsol ↦ hlb b (hmain.2.2.2 b hsol)⟩

/-! ### Theorem `p:lb-easy` (`main.tex:199`): $\Omega(\log n)$ space for all patterns ($k \ge 2$) -/

/-- Every permutation `π'` of length `k + 1` is a one-step extension of its length-`k` prefix
permutation `π` (order-isomorphic to `π' 0, ..., π' (k - 1)`). -/
theorem exists_isOneStepExt_prefix {k : ℕ} (π' : Equiv.Perm (Fin (k + 1))) :
    ∃ π : Equiv.Perm (Fin k), IsOneStepExt π π' := by
  let p : Fin (k + 1) := π' (Fin.last k)
  let dropP (x : Fin (k + 1)) (hx : x ≠ p) : Fin k :=
    if hlt : x.val < p.val then ⟨x.val, by omega⟩
    else ⟨x.val - 1, by
      have hne : x.val ≠ p.val := fun e ↦ hx (Fin.ext e)
      omega⟩
  have hdrop_lt : ∀ (x y : Fin (k + 1)) (hx : x ≠ p) (hy : y ≠ p),
      dropP x hx < dropP y hy ↔ x < y := by
    intro x y hx hy
    have hnx : x.val ≠ p.val := fun e ↦ hx (Fin.ext e)
    have hny : y.val ≠ p.val := fun e ↦ hy (Fin.ext e)
    by_cases h1 : x.val < p.val <;> by_cases h2 : y.val < p.val
    · simp only [dropP, h1, h2, ↓reduceDIte, Fin.lt_def]
    · simp only [dropP, h1, h2, ↓reduceDIte, Fin.lt_def]; omega
    · simp only [dropP, h1, h2, ↓reduceDIte, Fin.lt_def]; omega
    · simp only [dropP, h1, h2, ↓reduceDIte, Fin.lt_def]; omega
  have hne_p : ∀ i : Fin k, π' i.castSucc ≠ p := fun i h ↦ by
    have := congrArg Fin.val (π'.injective h)
    simp at this; omega
  let f : Fin k → Fin k := fun i ↦ dropP (π' i.castSucc) (hne_p i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hne' : π' i.castSucc ≠ π' j.castSucc := fun e ↦
      hne (Fin.castSucc_injective k (π'.injective e))
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have h1 := (hdrop_lt (π' i.castSucc) (π' j.castSucc) (hne_p i) (hne_p j)).mpr hlt
      exact absurd hij (ne_of_lt h1)
    · have h1 := (hdrop_lt (π' j.castSucc) (π' i.castSucc) (hne_p j) (hne_p i)).mpr hgt
      exact absurd hij (ne_of_gt h1)
  let π : Equiv.Perm (Fin k) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨π, isOneStepExt_iff.mpr (Or.inl fun i j ↦ ?_)⟩
  exact hdrop_lt (π' i.castSucc) (π' j.castSucc) (hne_p i) (hne_p j)

/-- Theorem `p:lb-easy` (`main.tex:199`), exact natural-number form: for every pattern $\pi$ of
length $k \ge 2$ and every $n, b \in \mathbb{N}$, any 1-pass $b$-bit streaming algorithm solving
$\pi\text{-}\mathrm{PPM}_n$ satisfies $n < 2^{k + b}$. -/
theorem theorem_lb_easy {k n b : ℕ} {π : Equiv.Perm (Fin k)} (hk : 2 ≤ k)
    (hsol : SolvableInSpace (ppmProblem π n) 1 b) :
    n < 2 ^ (k + b) := by
  have hred : ∀ d : ℕ, ∀ (m : ℕ) (σ : Equiv.Perm (Fin (d + 2))),
      SolvableInSpace (ppmProblem σ m) 1 b →
      ∃ τ : Equiv.Perm (Fin 2), SolvableInSpace (ppmProblem τ (m / 2 ^ d)) 1 b := by
    intro d
    induction d with
    | zero => intro m σ h; rw [pow_zero, Nat.div_one]; exact ⟨σ, h⟩
    | succ d ih =>
      intro m σ h
      obtain ⟨σ₀, hext⟩ := exists_isOneStepExt_prefix σ
      have hmono := solvableInSpace_onePass_mono_ppm (by omega) (Nat.mul_div_le m 2) h
      have hstep := solvableInSpace_onePass_of_isOneStepExt_ppm (by omega) hext hmono
      obtain ⟨τ, hτ⟩ := ih (m / 2) σ₀ hstep
      refine ⟨τ, ?_⟩
      rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hτ
  obtain ⟨d, hd⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  subst hd
  obtain ⟨τ, hτ⟩ := hred d n π hsol
  have hmon : IsMonotone τ := by
    rw [isMonotone_eq_iff]
    by_cases h0 : τ 0 = 0
    · left
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h0
      · have h1 := τ.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
        rw [h0] at h1
        have hlt := (τ 1).isLt
        have hne : (τ 1).val ≠ 0 := fun e ↦ h1 (Fin.ext e)
        exact Fin.ext (by change (τ 1).val = 1; omega)
    · right
      have h01 : τ 0 = 1 := by
        have hlt := (τ 0).isLt
        have hne : (τ 0).val ≠ 0 := fun e ↦ h0 (Fin.ext e)
        exact Fin.ext (by omega)
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h01
      · have h1 := τ.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
        rw [h01] at h1
        have hlt := (τ 1).isLt
        have hne : (τ 1).val ≠ 1 := fun e ↦ h1 (Fin.ext e)
        exact Fin.ext (by change (τ 1).val = 0; omega)
  have hlb := monotone_lb_ge_two hmon le_rfl hτ
  have hlt_div : n < 2 ^ d * (n / 2 ^ d + 1) := Nat.lt_mul_div_succ n (by positivity)
  have hmul : 2 ^ d * (n / 2 ^ d + 1) ≤ 2 ^ d * (3 * 2 ^ b) :=
    Nat.mul_le_mul_left _ (by omega)
  have hpow : 2 ^ d * (3 * 2 ^ b) ≤ 2 ^ (d + 2 + b) := by
    calc
      2 ^ d * (3 * 2 ^ b) ≤ 2 ^ d * (4 * 2 ^ b) := by gcongr; decide
      _ = 2 ^ d * (2 ^ 2 * 2 ^ b) := by norm_num
      _ = 2 ^ (d + 2 + b) := by rw [← pow_add, ← pow_add, add_assoc]
  exact lt_of_lt_of_le hlt_div (hmul.trans hpow)

/-- Theorem `p:lb-easy` (`main.tex:199`), real-valued $\Omega(\log n)$ form: for every pattern
$\pi$ of length $k \ge 2$ and every $n \ge 2^{2k}$, any 1-pass $b$-bit streaming algorithm solving
$\pi\text{-}\mathrm{PPM}_n$ uses at least $\frac{1}{2} \log_2 n$ bits of space. -/
theorem theorem_lb_easy_real {k n b : ℕ} {π : Equiv.Perm (Fin k)} (hk : 2 ≤ k)
    (hn : 2 ^ (2 * k) ≤ n) (hsol : SolvableInSpace (ppmProblem π n) 1 b) :
    (1 / 2 : ℝ) * Real.logb 2 n ≤ b := by
  have hlt := theorem_lb_easy hk hsol
  have h2k_lt : 2 ^ (2 * k) < 2 ^ (k + b) := lt_of_le_of_lt hn hlt
  have hkb : 2 * k < k + b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2k_lt
  have hn_lt : n < 2 ^ (2 * b) := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < 2 ^ (2 * k) := by positivity
    exact_mod_cast lt_of_lt_of_le this hn
  have hle_real : (n : ℝ) ≤ (2 : ℝ) ^ (2 * b) := by exact_mod_cast hn_lt.le
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hn_pos hle_real
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  push_cast at hlog
  linarith

/-- Theorem `p:lb-easy` (`main.tex:199`) for `SequencePPM`, exact natural-number form: for every
pattern $\pi$ of length $k \ge 2$ and every $n, b \in \mathbb{N}$, any 1-pass $b$-bit streaming
algorithm solving $\pi\text{-}\mathrm{SequencePPM}_n$ satisfies $n < 2^{k + b}$. -/
theorem theorem_lb_easy_seq {k n b : ℕ} {π : Equiv.Perm (Fin k)} (hk : 2 ≤ k)
    (hsol : SolvableInSpace (seqPpmProblem π n) 1 b) :
    n < 2 ^ (k + b) :=
  theorem_lb_easy hk (solvableInSpace_ppm_of_seqPpm hsol)

/-- Theorem `p:lb-easy` (`main.tex:199`) for `SequencePPM`, real-valued $\Omega(\log n)$ form: for
every pattern $\pi$ of length $k \ge 2$ and every $n \ge 2^{2k}$, any 1-pass $b$-bit streaming
algorithm solving $\pi\text{-}\mathrm{SequencePPM}_n$ uses at least $\frac{1}{2} \log_2 n$ bits
of space. -/
theorem theorem_lb_easy_seq_real {k n b : ℕ} {π : Equiv.Perm (Fin k)} (hk : 2 ≤ k)
    (hn : 2 ^ (2 * k) ≤ n) (hsol : SolvableInSpace (seqPpmProblem π n) 1 b) :
    (1 / 2 : ℝ) * Real.logb 2 n ≤ b :=
  theorem_lb_easy_real hk hn (solvableInSpace_ppm_of_seqPpm hsol)

end Papers.arxiv_2507_11291
