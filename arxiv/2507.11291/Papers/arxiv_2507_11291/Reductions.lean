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

public import Papers.arxiv_2507_11291.Prelims
import Mathlib.Tactic.Linarith

/-!
# One-Step Pattern Reductions and Stream Padding

This module formalizes Lemma `p:red` (`main.tex:458`) and its communication-hardness and
stream-length-monotonicity counterparts from Benjamin Aram Berendsohn,
*Permutation patterns in streams* (`arXiv:2507.11291`).

## Main definitions

* `IsOneStepExt π π'`: `π'` (length `k + 1`) is a one-step prefix or suffix extension of `π`
  (length `k`).

## Main results

* `solvableInSpace_onePass_of_isOneStepExt_ppm`,
  `solvableInSpace_onePass_of_isOneStepExt_seqPpm`: zero-overhead 1-pass reductions (`b` bits at
  length `2n` yields `b` bits at length `n`).
* `solvableInSpace_of_isOneStepExt_ppm`, `solvableInSpace_of_isOneStepExt_seqPpm`: multi-pass
  Lemma `p:red` (`b` bits at length `2n` yields `b + ⌈log₂(n + 1)⌉` bits at length `n`).
* `isKHard_of_isOneStepExt_ppm`, `isKHard_of_isOneStepExt_seqPpm`: one-step extensions preserve
  $r$-$Q$-hardness with zero extra rounds.
* `isKHard_mono_ppm`, `isKHard_mono_seqPpm`, `solvableInSpace_onePass_mono_ppm`,
  `solvableInSpace_mono_seqPpm`: stream-length monotonicity by padding.
-/

public section

namespace Papers.arxiv_2507_11291

open Cslib Cslib.Streaming

/-! ### Lemma `p:red`: One-step pattern extension reductions -/

/-- `π' : Equiv.Perm (Fin (k + 1))` is a *one-step extension* of `π : Equiv.Perm (Fin k)`
(`main.tex:459`) if either its length-`k` prefix or its length-`k` suffix is order-isomorphic to
`π`. -/
def IsOneStepExt {k : ℕ} (π : Equiv.Perm (Fin k)) (π' : Equiv.Perm (Fin (k + 1))) : Prop :=
  (∀ i j : Fin k, π i < π j ↔ π' i.castSucc < π' j.castSucc) ∨
    (∀ i j : Fin k, π i < π j ↔ π' i.succ < π' j.succ)

/-- Characterization of `IsOneStepExt`. -/
theorem isOneStepExt_iff {k : ℕ} {π : Equiv.Perm (Fin k)} {π' : Equiv.Perm (Fin (k + 1))} :
    IsOneStepExt π π' ↔
      (∀ i j : Fin k, π i < π j ↔ π' i.castSucc < π' j.castSucc) ∨
        (∀ i j : Fin k, π i < π j ↔ π' i.succ < π' j.succ) :=
  Iff.rfl

/-- Pattern complement preserves one-step extensions. -/
theorem isOneStepExt_complement {k : ℕ} {π : Equiv.Perm (Fin k)}
    {π' : Equiv.Perm (Fin (k + 1))} (h : IsOneStepExt π π') :
    IsOneStepExt (permComplement π) (permComplement π') := by
  rcases h with h | h
  · left
    intro i j
    simp only [permComplement_apply, Fin.rev_lt_rev]
    exact h j i
  · right
    intro i j
    simp only [permComplement_apply, Fin.rev_lt_rev]
    exact h j i

/-- Even-valued embedding `Fin n → Fin (2 * n)` sending `i ↦ 2 * i + 1` (the even numbers in
1-indexed `{1, ..., 2n}`). -/
private def doubleEven (n : ℕ) : Fin n ↪o Fin (2 * n) :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨2 * i.val + 1, by omega⟩) fun a b hab ↦ by
    change 2 * a.val + 1 < 2 * b.val + 1
    have : a.val < b.val := hab
    omega

/-- Odd-valued embedding `Fin n → Fin (2 * n)` sending `i ↦ 2 * i` (the odd numbers in
1-indexed `{1, ..., 2n}`). -/
private def doubleOdd (n : ℕ) : Fin n ↪o Fin (2 * n) :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨2 * i.val, by omega⟩) fun a b hab ↦ by
    change 2 * a.val < 2 * b.val
    have : a.val < b.val := hab
    omega

/-- The increasing list of all `2 * i` (`i : Fin n`) inside `Fin (2 * n)`. -/
private def oddList (n : ℕ) : List (Fin (2 * n)) :=
  (List.finRange n).map (doubleOdd n)

/-- The increasing list of all `2 * i + 1` (`i : Fin n`) inside `Fin (2 * n)`. -/
private def evenList (n : ℕ) : List (Fin (2 * n)) :=
  (List.finRange n).map (doubleEven n)

private theorem isPermStream_append_oddList {n : ℕ} {τ : List (Fin n)}
    (hτ : IsPermStream n τ) : IsPermStream (2 * n) (τ.map (doubleEven n) ++ oddList n) := by
  rw [isPermStream_iff_nodup_length]
  refine ⟨?_, by simp [oddList, hτ.length_eq]; omega⟩
  rw [List.nodup_append]
  refine ⟨(isSeqStream_iff_nodup.mp hτ.isSeqStream).map (doubleEven n).injective,
    (List.nodup_finRange n).map (doubleOdd n).injective, ?_⟩
  intro x hx y hy hxy
  rcases List.mem_map.mp hx with ⟨a, -, rfl⟩
  rcases List.mem_map.mp hy with ⟨b, -, rfl⟩
  have hval : 2 * a.val + 1 = 2 * b.val := congrArg Fin.val hxy
  omega

private theorem isSeqStream_append_oddList {n : ℕ} {τ : List (Fin n)}
    (hτ : IsSeqStream n τ) : IsSeqStream (2 * n) (τ.map (doubleEven n) ++ oddList n) := by
  rw [isSeqStream_iff_nodup, List.nodup_append]
  refine ⟨(isSeqStream_iff_nodup.mp hτ).map (doubleEven n).injective,
    (List.nodup_finRange n).map (doubleOdd n).injective, ?_⟩
  intro x hx y hy hxy
  rcases List.mem_map.mp hx with ⟨a, -, rfl⟩
  rcases List.mem_map.mp hy with ⟨b, -, rfl⟩
  have hval : 2 * a.val + 1 = 2 * b.val := congrArg Fin.val hxy
  omega

private theorem isPermStream_prepend_evenList {n : ℕ} {τ : List (Fin n)}
    (hτ : IsPermStream n τ) : IsPermStream (2 * n) (evenList n ++ τ.map (doubleOdd n)) := by
  rw [isPermStream_iff_nodup_length]
  refine ⟨?_, by simp [evenList, hτ.length_eq]; omega⟩
  rw [List.nodup_append]
  refine ⟨(List.nodup_finRange n).map (doubleEven n).injective,
    (isSeqStream_iff_nodup.mp hτ.isSeqStream).map (doubleOdd n).injective, ?_⟩
  intro x hx y hy hxy
  rcases List.mem_map.mp hx with ⟨a, -, rfl⟩
  rcases List.mem_map.mp hy with ⟨b, -, rfl⟩
  have hval : 2 * a.val + 1 = 2 * b.val := congrArg Fin.val hxy
  omega

private theorem isSeqStream_prepend_evenList {n : ℕ} {τ : List (Fin n)}
    (hτ : IsSeqStream n τ) : IsSeqStream (2 * n) (evenList n ++ τ.map (doubleOdd n)) := by
  rw [isSeqStream_iff_nodup, List.nodup_append]
  refine ⟨(List.nodup_finRange n).map (doubleEven n).injective,
    (isSeqStream_iff_nodup.mp hτ).map (doubleOdd n).injective, ?_⟩
  intro x hx y hy hxy
  rcases List.mem_map.mp hx with ⟨a, -, rfl⟩
  rcases List.mem_map.mp hy with ⟨b, -, rfl⟩
  have hval : 2 * a.val + 1 = 2 * b.val := congrArg Fin.val hxy
  omega

/-- Core combinatorial equivalence for right-extension (`π' = σ x` with `π'(k - 1) > π'(k)`). -/
private theorem containsPattern_append_oddList_iff {k n : ℕ} (hk : 1 ≤ k)
    {π : Equiv.Perm (Fin k)} {π' : Equiv.Perm (Fin (k + 1))}
    (hext : ∀ i j : Fin k, π i < π j ↔ π' i.castSucc < π' j.castSucc)
    (hdrop : π' (Fin.last k) < π' ⟨k - 1, by omega⟩) (τ : List (Fin n)) :
    ContainsPattern π' (τ.map (doubleEven n) ++ oddList n) ↔ ContainsPattern π τ := by
  have hlen : (τ.map (doubleEven n) ++ oddList n).length = τ.length + n := by
    simp [oddList]
  rw [containsPattern_iff, containsPattern_iff]
  constructor
  · rintro ⟨f, hf⟩
    have hfk1 : (f ⟨k - 1, by omega⟩).val < τ.length := by
      by_contra hge
      push Not at hge
      have hfk_gt : τ.length ≤ (f (Fin.last k)).val :=
        hge.trans (f.monotone (show (⟨k - 1, by omega⟩ : Fin (k + 1)) ≤ Fin.last k by
          change k - 1 ≤ k; omega))
      have hlt_idx : (f ⟨k - 1, by omega⟩).val < (f (Fin.last k)).val :=
        f.strictMono (show (⟨k - 1, by omega⟩ : Fin (k + 1)) < Fin.last k by
          change k - 1 < k; omega)
      have hval_lt : (τ.map (doubleEven n) ++ oddList n)[(f (Fin.last k)).val] <
          (τ.map (doubleEven n) ++ oddList n)[(f ⟨k - 1, by omega⟩).val] :=
        (hf (Fin.last k) ⟨k - 1, by omega⟩).mp hdrop
      have hge1 : (τ.map (doubleEven n)).length ≤ (f (Fin.last k)).val := by
        rw [List.length_map]; exact hfk_gt
      have hge2 : (τ.map (doubleEven n)).length ≤ (f ⟨k - 1, by omega⟩).val := by
        rw [List.length_map]; exact hge
      rw [List.getElem_append_right hge1, List.getElem_append_right hge2] at hval_lt
      simp only [List.length_map, oddList, List.getElem_map, List.getElem_finRange] at hval_lt
      have h1 : 2 * ((f (Fin.last k)).val - τ.length) <
          2 * ((f ⟨k - 1, by omega⟩).val - τ.length) := hval_lt
      omega
    have hcast_lt : ∀ i : Fin k, (f i.castSucc).val < τ.length := fun i ↦ by
      have hi : i.castSucc ≤ (⟨k - 1, by omega⟩ : Fin (k + 1)) := by
        change i.val ≤ k - 1; omega
      exact lt_of_le_of_lt (f.monotone hi) hfk1
    let g : Fin k ↪o Fin τ.length :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i.castSucc).val, hcast_lt i⟩) fun a b hab ↦
        f.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hg : ∀ i : Fin k, (g i).val = (f i.castSucc).val := fun _ ↦ rfl
    refine ⟨g, fun i j ↦ ?_⟩
    rw [hext i j, hf i.castSucc j.castSucc]
    have hi_m : (f i.castSucc).val < (τ.map (doubleEven n)).length := by
      rw [List.length_map]; exact hcast_lt i
    have hj_m : (f j.castSucc).val < (τ.map (doubleEven n)).length := by
      rw [List.length_map]; exact hcast_lt j
    simp only [Fin.getElem_fin, hg]
    rw [List.getElem_append_left hi_m, List.getElem_append_left hj_m,
      List.getElem_map, List.getElem_map]
    exact (doubleEven n).lt_iff_lt
  · rintro ⟨f, hf⟩
    have hlast_lt : (π' (Fin.last k)).val < k := by
      have hlt : (π' (Fin.last k)).val < (π' ⟨k - 1, by omega⟩).val := hdrop
      omega
    let nextVal : Fin (k + 1) := ⟨(π' (Fin.last k)).val + 1, by omega⟩
    let j_next : Fin (k + 1) := π'.symm nextVal
    have hj_ne : j_next ≠ Fin.last k := by
      intro heq
      have : π' (Fin.last k) = nextVal := by rw [← heq, π'.apply_symm_apply]
      have hval := congrArg Fin.val this
      simp [nextVal] at hval
    have hj_lt : j_next.val < k := by
      have := j_next.isLt
      have hne : j_next.val ≠ k := fun h ↦ hj_ne (Fin.ext h)
      omega
    let a : Fin n := τ[f ⟨j_next.val, hj_lt⟩]
    let gFun : Fin (k + 1) → Fin (τ.map (doubleEven n) ++ oddList n).length := fun i ↦
      if hi : i.val < k then
        ⟨(f ⟨i.val, hi⟩).val, by rw [hlen]; exact lt_of_lt_of_le (f _).isLt (by omega)⟩
      else ⟨τ.length + a.val, by rw [hlen]; exact Nat.add_lt_add_left a.isLt _⟩
    have hg_strict : StrictMono gFun := by
      intro i j hij
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · simp only [gFun, hi, hj, ↓reduceDIte]
        exact f.strictMono hij
      · simp only [gFun, hi, hj, ↓reduceDIte]
        change (f ⟨i.val, hi⟩).val < τ.length + a.val
        exact lt_of_lt_of_le (f _).isLt (Nat.le_add_right _ _)
      · omega
      · omega
    let g : Fin (k + 1) ↪o Fin (τ.map (doubleEven n) ++ oddList n).length :=
      OrderEmbedding.ofStrictMono gFun hg_strict
    have hget_lt : ∀ (i : Fin (k + 1)) (hi : i.val < k),
        (τ.map (doubleEven n) ++ oddList n)[(g i).val] = doubleEven n (τ[f ⟨i.val, hi⟩]) := by
      intro i hi
      have hgi : (g i).val = (f ⟨i.val, hi⟩).val := by
        change (gFun i).val = _
        simp [gFun, hi]
      have hlt_m : (g i).val < (τ.map (doubleEven n)).length := by
        rw [hgi, List.length_map]; exact (f ⟨i.val, hi⟩).isLt
      rw [List.getElem_append_left hlt_m, List.getElem_map]
      simp only [hgi, Fin.getElem_fin]
    have hget_last : (τ.map (doubleEven n) ++ oddList n)[(g (Fin.last k)).val] = doubleOdd n a := by
      have hgl : (g (Fin.last k)).val = τ.length + a.val := by
        change (gFun (Fin.last k)).val = _
        simp [gFun]
      have hge_m : (τ.map (doubleEven n)).length ≤ (g (Fin.last k)).val := by
        rw [hgl, List.length_map]; exact Nat.le_add_right _ _
      rw [List.getElem_append_right hge_m]
      simp only [List.length_map, oddList, List.getElem_map, List.getElem_finRange]
      congr 1
      exact Fin.ext (by change (g (Fin.last k)).val - τ.length = a.val; omega)
    have hlt_a : ∀ (i : Fin (k + 1)) (hi : i.val < k),
        π' i < π' (Fin.last k) → τ[f ⟨i.val, hi⟩] < a := by
      intro i hi hpi
      have h1 : π' i < π' j_next := by
        rw [π'.apply_symm_apply]
        exact lt_trans hpi (show (π' (Fin.last k)).val < (π' (Fin.last k)).val + 1 by omega)
      have h2 : π ⟨i.val, hi⟩ < π ⟨j_next.val, hj_lt⟩ := (hext _ _).mpr h1
      exact (hf _ _).mp h2
    have hge_a : ∀ (i : Fin (k + 1)) (hi : i.val < k),
        π' (Fin.last k) < π' i → a ≤ τ[f ⟨i.val, hi⟩] := by
      intro i hi hpi
      have h1 : π' j_next ≤ π' i := by
        rw [π'.apply_symm_apply]
        change (π' (Fin.last k)).val + 1 ≤ (π' i).val
        exact hpi
      rcases h1.eq_or_lt with heq | hlt
      · have hjeq : j_next = i := π'.injective heq
        have hkeq : (⟨j_next.val, hj_lt⟩ : Fin k) = ⟨i.val, hi⟩ :=
          Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) hjeq)
        simp [a, hkeq]
      · exact le_of_lt ((hf _ _).mp ((hext _ _).mpr hlt))
    refine ⟨g, fun i j ↦ ?_⟩
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [Fin.getElem_fin, hget_lt i hi, hget_lt j hj, (doubleEven n).lt_iff_lt]
      have h1 := hf ⟨i.val, hi⟩ ⟨j.val, hj⟩
      simp only [Fin.getElem_fin] at h1
      rw [← h1, hext]
      rfl
    · have hj_eq : j = Fin.last k := Fin.ext (by simp; omega)
      subst hj_eq
      simp only [Fin.getElem_fin, hget_lt i hi, hget_last]
      constructor
      · intro hpi
        have hlt := hlt_a i hi hpi
        change 2 * (τ[f ⟨i.val, hi⟩]).val + 1 < 2 * a.val
        have : (τ[f ⟨i.val, hi⟩]).val < a.val := hlt
        omega
      · intro hval
        by_contra hnot
        have hne : i ≠ Fin.last k := fun h ↦ by subst h; omega
        have hgt : π' (Fin.last k) < π' i :=
          lt_of_le_of_ne (not_lt.mp hnot) (fun h ↦ hne (π'.injective h.symm))
        have hge := hge_a i hi hgt
        have hval' : 2 * (τ[f ⟨i.val, hi⟩]).val + 1 < 2 * a.val := hval
        have hge' : a.val ≤ (τ[f ⟨i.val, hi⟩]).val := hge
        omega
    · have hi_eq : i = Fin.last k := Fin.ext (by simp; omega)
      subst hi_eq
      simp only [Fin.getElem_fin, hget_lt j hj, hget_last]
      constructor
      · intro hpi
        have hge := hge_a j hj hpi
        change 2 * a.val < 2 * (τ[f ⟨j.val, hj⟩]).val + 1
        have : a.val ≤ (τ[f ⟨j.val, hj⟩]).val := hge
        omega
      · intro hval
        by_contra hnot
        have hne : j ≠ Fin.last k := fun h ↦ by subst h; omega
        have hlt : π' j < π' (Fin.last k) :=
          lt_of_le_of_ne (not_lt.mp hnot) (fun h ↦ hne (π'.injective h))
        have hlt' := hlt_a j hj hlt
        have hval' : 2 * a.val < 2 * (τ[f ⟨j.val, hj⟩]).val + 1 := hval
        have hlt'' : (τ[f ⟨j.val, hj⟩]).val < a.val := hlt'
        omega
    · have hi_eq : i = Fin.last k := Fin.ext (by simp; omega)
      have hj_eq : j = Fin.last k := Fin.ext (by simp; omega)
      subst hi_eq hj_eq
      simp

/-- Core combinatorial equivalence for left-extension (`π' = x σ` with `π'(0) > π'(1)`). -/
private theorem containsPattern_prepend_evenList_iff {k n : ℕ} (hk : 1 ≤ k)
    {π : Equiv.Perm (Fin k)} {π' : Equiv.Perm (Fin (k + 1))}
    (hext : ∀ i j : Fin k, π i < π j ↔ π' i.succ < π' j.succ)
    (hdrop : π' ⟨1, by omega⟩ < π' 0) (τ : List (Fin n)) :
    ContainsPattern π' (evenList n ++ τ.map (doubleOdd n)) ↔ ContainsPattern π τ := by
  have hlen : (evenList n ++ τ.map (doubleOdd n)).length = n + τ.length := by
    simp [evenList]
  rw [containsPattern_iff, containsPattern_iff]
  constructor
  · rintro ⟨f, hf⟩
    have hf1 : n ≤ (f ⟨1, by omega⟩).val := by
      by_contra hlt
      push Not at hlt
      have h0lt1 : (0 : Fin (k + 1)) < ⟨1, by omega⟩ := by change 0 < 1; omega
      have hf0 : (f 0).val < n := lt_trans (f.strictMono h0lt1) hlt
      have hlt_idx : (f 0).val < (f ⟨1, by omega⟩).val := f.strictMono h0lt1
      have hval_lt : (evenList n ++ τ.map (doubleOdd n))[(f ⟨1, by omega⟩).val] <
          (evenList n ++ τ.map (doubleOdd n))[(f 0).val] :=
        (hf ⟨1, by omega⟩ 0).mp hdrop
      have hlt1 : (f ⟨1, by omega⟩).val < (evenList n).length := by
        simp only [evenList, List.length_map, List.length_finRange]; exact hlt
      have hlt0 : (f 0).val < (evenList n).length := by
        simp only [evenList, List.length_map, List.length_finRange]; exact hf0
      rw [List.getElem_append_left hlt1, List.getElem_append_left hlt0] at hval_lt
      simp only [evenList, List.getElem_map, List.getElem_finRange] at hval_lt
      have h1 : 2 * (f ⟨1, by omega⟩).val + 1 < 2 * (f 0).val + 1 := hval_lt
      omega
    have hsucc_ge : ∀ i : Fin k, n ≤ (f i.succ).val := fun i ↦ by
      have hi : (⟨1, by omega⟩ : Fin (k + 1)) ≤ i.succ := by
        change 1 ≤ i.val + 1; omega
      exact hf1.trans (f.monotone hi)
    have hsub_lt : ∀ i : Fin k, (f i.succ).val - n < τ.length := fun i ↦ by
      have := (f i.succ).isLt
      omega
    let g : Fin k ↪o Fin τ.length :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i.succ).val - n, hsub_lt i⟩) fun a b hab ↦ by
        have hlt : (f a.succ).val < (f b.succ).val := f.strictMono (Fin.succ_lt_succ_iff.mpr hab)
        have ha := hsucc_ge a
        change (f a.succ).val - n < (f b.succ).val - n
        omega
    have hg : ∀ i : Fin k, (g i).val = (f i.succ).val - n := fun _ ↦ rfl
    refine ⟨g, fun i j ↦ ?_⟩
    rw [hext i j, hf i.succ j.succ]
    have hge_i : (evenList n).length ≤ (f i.succ).val := by
      simp only [evenList, List.length_map, List.length_finRange]; exact hsucc_ge i
    have hge_j : (evenList n).length ≤ (f j.succ).val := by
      simp only [evenList, List.length_map, List.length_finRange]; exact hsucc_ge j
    simp only [Fin.getElem_fin, hg]
    rw [List.getElem_append_right hge_i, List.getElem_append_right hge_j]
    simp only [evenList, List.length_map, List.length_finRange, List.getElem_map]
    exact (doubleOdd n).lt_iff_lt
  · rintro ⟨f, hf⟩
    have h0_pos : 0 < (π' 0).val := by
      have hlt : (π' ⟨1, by omega⟩).val < (π' 0).val := hdrop
      omega
    let prevVal : Fin (k + 1) := ⟨(π' 0).val - 1, by omega⟩
    let j_prev : Fin (k + 1) := π'.symm prevVal
    have hj_ne : j_prev ≠ 0 := by
      intro heq
      have : π' 0 = prevVal := by rw [← heq, π'.apply_symm_apply]
      have hval := congrArg Fin.val this
      simp only [prevVal] at hval
      omega
    have hj_pos : 0 < j_prev.val := Nat.pos_of_ne_zero fun h ↦ hj_ne (Fin.ext h)
    let a : Fin n := τ[f ⟨j_prev.val - 1, by omega⟩]
    let gFun : Fin (k + 1) → Fin (evenList n ++ τ.map (doubleOdd n)).length := fun i ↦
      if hi : i.val = 0 then
        ⟨a.val, by rw [hlen]; exact lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩
      else ⟨n + (f ⟨i.val - 1, by omega⟩).val, by rw [hlen]; exact Nat.add_lt_add_left (f _).isLt _⟩
    have hg_strict : StrictMono gFun := by
      intro i j hij
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · omega
      · simp only [gFun, hi, hj, ↓reduceDIte]
        change a.val < n + (f ⟨j.val - 1, by omega⟩).val
        exact lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)
      · omega
      · simp only [gFun, hi, hj, ↓reduceDIte]
        change n + (f ⟨i.val - 1, by omega⟩).val < n + (f ⟨j.val - 1, by omega⟩).val
        have hlt : (⟨i.val - 1, by omega⟩ : Fin k) < ⟨j.val - 1, by omega⟩ := by
          change i.val - 1 < j.val - 1; have : i.val < j.val := hij; omega
        exact Nat.add_lt_add_left (f.strictMono hlt) n
    let g : Fin (k + 1) ↪o Fin (evenList n ++ τ.map (doubleOdd n)).length :=
      OrderEmbedding.ofStrictMono gFun hg_strict
    have hget_pos : ∀ (i : Fin (k + 1)) (hi : i.val ≠ 0),
        (evenList n ++ τ.map (doubleOdd n))[(g i).val] =
          doubleOdd n (τ[f ⟨i.val - 1, by omega⟩]) := by
      intro i hi
      have hgi : (g i).val = n + (f ⟨i.val - 1, by omega⟩).val := by
        change (gFun i).val = _
        simp only [gFun, hi, ↓reduceDIte]
      have hge_e : (evenList n).length ≤ (g i).val := by
        rw [hgi]; simp [evenList]
      rw [List.getElem_append_right hge_e]
      simp only [evenList, List.length_map, List.length_finRange, List.getElem_map, Fin.getElem_fin]
      exact congrArg (doubleOdd n) (by congr 1; omega)
    have hget_zero : (evenList n ++ τ.map (doubleOdd n))[(g 0).val] = doubleEven n a := by
      have hg0 : (g 0).val = a.val := by
        change (gFun 0).val = _
        simp [gFun]
      have hlt_e : (g 0).val < (evenList n).length := by
        rw [hg0]; simp [evenList]
      rw [List.getElem_append_left hlt_e]
      simp only [evenList, List.getElem_map, List.getElem_finRange]
      congr 1
    have hle_a : ∀ (i : Fin (k + 1)) (hi : i.val ≠ 0),
        π' i < π' 0 → τ[f ⟨i.val - 1, by omega⟩] ≤ a := by
      intro i hi hpi
      have h1 : π' i ≤ π' j_prev := by
        rw [π'.apply_symm_apply]
        change (π' i).val ≤ (π' 0).val - 1
        have : (π' i).val < (π' 0).val := hpi
        omega
      rcases h1.eq_or_lt with heq | hlt
      · have : i = j_prev := π'.injective heq
        have : (⟨i.val - 1, by omega⟩ : Fin k) = ⟨j_prev.val - 1, by omega⟩ :=
          Fin.ext (by simp [this])
        simp [a, this]
      · have hi' : (⟨i.val - 1, by omega⟩ : Fin k).succ = i := Fin.ext (by simp; omega)
        have hj' : (⟨j_prev.val - 1, by omega⟩ : Fin k).succ = j_prev := Fin.ext (by simp; omega)
        rw [← hi', ← hj'] at hlt
        exact le_of_lt ((hf _ _).mp ((hext _ _).mpr hlt))
    have hgt_a : ∀ (i : Fin (k + 1)) (hi : i.val ≠ 0),
        π' 0 < π' i → a < τ[f ⟨i.val - 1, by omega⟩] := by
      intro i hi hpi
      have h1 : π' j_prev < π' i := by
        rw [π'.apply_symm_apply]
        exact lt_trans (show (π' 0).val - 1 < (π' 0).val by omega) hpi
      have hi' : (⟨i.val - 1, by omega⟩ : Fin k).succ = i := Fin.ext (by simp; omega)
      have hj' : (⟨j_prev.val - 1, by omega⟩ : Fin k).succ = j_prev := Fin.ext (by simp; omega)
      rw [← hi', ← hj'] at h1
      exact (hf _ _).mp ((hext _ _).mpr h1)
    refine ⟨g, fun i j ↦ ?_⟩
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have hi_eq : i = 0 := Fin.ext hi
      have hj_eq : j = 0 := Fin.ext hj
      subst hi_eq hj_eq
      simp
    · have hi_eq : i = 0 := Fin.ext hi
      subst hi_eq
      simp only [Fin.getElem_fin, hget_zero, hget_pos j hj]
      constructor
      · intro hpi
        have hgt := hgt_a j hj hpi
        change 2 * a.val + 1 < 2 * (τ[f ⟨j.val - 1, by omega⟩]).val
        have : a.val < (τ[f ⟨j.val - 1, by omega⟩]).val := hgt
        omega
      · intro hval
        by_contra hnot
        have hne : j ≠ 0 := fun h ↦ hj (congrArg Fin.val h)
        have hlt : π' j < π' 0 := lt_of_le_of_ne (not_lt.mp hnot) (fun h ↦ hne (π'.injective h))
        have hle := hle_a j hj hlt
        have hval' : 2 * a.val + 1 < 2 * (τ[f ⟨j.val - 1, by omega⟩]).val := hval
        have hle' : (τ[f ⟨j.val - 1, by omega⟩]).val ≤ a.val := hle
        omega
    · have hj_eq : j = 0 := Fin.ext hj
      subst hj_eq
      simp only [Fin.getElem_fin, hget_zero, hget_pos i hi]
      constructor
      · intro hpi
        have hle := hle_a i hi hpi
        change 2 * (τ[f ⟨i.val - 1, by omega⟩]).val < 2 * a.val + 1
        have : (τ[f ⟨i.val - 1, by omega⟩]).val ≤ a.val := hle
        omega
      · intro hval
        by_contra hnot
        have hne : i ≠ 0 := fun h ↦ hi (congrArg Fin.val h)
        have hgt : π' 0 < π' i :=
          lt_of_le_of_ne (not_lt.mp hnot) (fun h ↦ hne (π'.injective h.symm))
        have hgt' := hgt_a i hi hgt
        have hval' : 2 * (τ[f ⟨i.val - 1, by omega⟩]).val < 2 * a.val + 1 := hval
        have hgt'' : a.val < (τ[f ⟨i.val - 1, by omega⟩]).val := hgt'
        omega
    · simp only [Fin.getElem_fin, hget_pos i hi, hget_pos j hj, (doubleOdd n).lt_iff_lt]
      have h1 := hf ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
      simp only [Fin.getElem_fin] at h1
      rw [← h1, hext]
      have hi' : (⟨i.val - 1, by omega⟩ : Fin k).succ = i := Fin.ext (by simp; omega)
      have hj' : (⟨j.val - 1, by omega⟩ : Fin k).succ = j := Fin.ext (by simp; omega)
      rw [hi', hj']

/-- Multi-pass simulation helper using `first : Option (Fin n)` to detect pass boundaries of any
duplicate-free stream `τ : List (Fin n)`: feeds `pad` after each pass (when `appendMode = true`)
or before each pass (when `appendMode = false`). -/
private def padPassAlg {σ : Type*} {n m : ℕ} (A : Algorithm σ (Fin m) Bool)
    (mapSym : Fin n → Fin m) (pad : List (Fin m)) (p : ℕ) (appendMode : Bool) :
    Algorithm (σ × Option (Fin n)) (Fin n) Bool where
  init := (A.init, none)
  update st v :=
    match st.2 with
    | none =>
      if appendMode then (A.update st.1 (mapSym v), some v)
      else (A.update (A.stateFrom st.1 pad) (mapSym v), some v)
    | some v₀ =>
      if v = v₀ then (A.update (A.stateFrom st.1 pad) (mapSym v), some v₀)
      else (A.update st.1 (mapSym v), some v₀)
  output st :=
    match st.2 with
    | none => A.output (A.stateFrom st.1 (repeatStream p pad))
    | some _ =>
      if appendMode then A.output (A.stateFrom st.1 pad) else A.output st.1

private theorem padPassAlg_update_some_ne {σ : Type*} {n m : ℕ} (A : Algorithm σ (Fin m) Bool)
    (mapSym : Fin n → Fin m) (pad : List (Fin m)) (p : ℕ) (appendMode : Bool)
    (q : σ) {v v₀ : Fin n} (hne : v ≠ v₀) :
    (padPassAlg A mapSym pad p appendMode).update (q, some v₀) v =
      (A.update q (mapSym v), some v₀) := by
  simp [padPassAlg, hne]

private theorem padPassAlg_update_some_eq {σ : Type*} {n m : ℕ} (A : Algorithm σ (Fin m) Bool)
    (mapSym : Fin n → Fin m) (pad : List (Fin m)) (p : ℕ) (appendMode : Bool)
    (q : σ) (v₀ : Fin n) :
    (padPassAlg A mapSym pad p appendMode).update (q, some v₀) v₀ =
      (A.update (A.stateFrom q pad) (mapSym v₀), some v₀) := by
  simp [padPassAlg]

private theorem padPassAlg_update_none_true {σ : Type*} {n m : ℕ} (A : Algorithm σ (Fin m) Bool)
    (mapSym : Fin n → Fin m) (pad : List (Fin m)) (p : ℕ) (q : σ) (v : Fin n) :
    (padPassAlg A mapSym pad p true).update (q, none) v =
      (A.update q (mapSym v), some v) := rfl

private theorem padPassAlg_update_none_false {σ : Type*} {n m : ℕ} (A : Algorithm σ (Fin m) Bool)
    (mapSym : Fin n → Fin m) (pad : List (Fin m)) (p : ℕ) (q : σ) (v : Fin n) :
    (padPassAlg A mapSym pad p false).update (q, none) v =
      (A.update (A.stateFrom q pad) (mapSym v), some v) := rfl

private theorem padPassAlg_stateFrom_tail {σ : Type*} {n m : ℕ} (A : Algorithm σ (Fin m) Bool)
    (mapSym : Fin n → Fin m) (pad : List (Fin m)) (p : ℕ) (appendMode : Bool)
    (q : σ) (v₀ : Fin n) (xs : List (Fin n)) (hnot : v₀ ∉ xs) :
    (padPassAlg A mapSym pad p appendMode).stateFrom (q, some v₀) xs =
      (A.stateFrom q (xs.map mapSym), some v₀) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ v₀ := fun h ↦ hnot (by simp [h])
    have hnot' : v₀ ∉ xs := fun h ↦ hnot (by simp [h])
    rw [Algorithm.stateFrom_cons, padPassAlg_update_some_ne A mapSym pad p appendMode q hne,
      List.map_cons, Algorithm.stateFrom_cons]
    exact ih (A.update q (mapSym x)) hnot'

private theorem padPassAlg_run_append {σ : Type*} {n m : ℕ} (A : Algorithm σ (Fin m) Bool)
    (mapSym : Fin n → Fin m) (pad : List (Fin m)) {p : ℕ} (hp : 0 < p)
    {τ : List (Fin n)} (hnd : τ.Nodup) :
    (padPassAlg A mapSym pad p true).run (repeatStream p τ) =
      A.run (repeatStream p (τ.map mapSym ++ pad)) := by
  rcases τ with _ | ⟨v₀, xs⟩
  · simp [Algorithm.run, Algorithm.state, padPassAlg]
  · have hnot : v₀ ∉ xs := (List.nodup_cons.mp hnd).1
    have hstep : ∀ (r : ℕ) (q : σ),
        (padPassAlg A mapSym pad p true).stateFrom (q, some v₀) (repeatStream r (v₀ :: xs)) =
          (A.stateFrom q (repeatStream r (pad ++ (v₀ :: xs).map mapSym)), some v₀) := by
      intro r
      induction r with
      | zero => intro q; simp
      | succ r ih =>
        intro q
        rw [repeatStream_succ, Algorithm.stateFrom_append, Algorithm.stateFrom_cons,
          padPassAlg_update_some_eq, padPassAlg_stateFrom_tail A mapSym pad p true _ v₀ xs hnot,
          ih, repeatStream_succ, Algorithm.stateFrom_append, Algorithm.stateFrom_append,
          List.map_cons, Algorithm.stateFrom_cons]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hmain : (padPassAlg A mapSym pad (r + 1) true).state (repeatStream (r + 1) (v₀ :: xs)) =
        (A.stateFrom (A.stateFrom A.init ((v₀ :: xs).map mapSym))
          (repeatStream r (pad ++ (v₀ :: xs).map mapSym)), some v₀) := by
      rw [Algorithm.state, show (padPassAlg A mapSym pad (r + 1) true).init = (A.init, none) from
        rfl, repeatStream_succ, Algorithm.stateFrom_append, Algorithm.stateFrom_cons,
        padPassAlg_update_none_true, padPassAlg_stateFrom_tail A mapSym pad (r + 1) true _ v₀ xs
        hnot, hstep r]
      rfl
    have hshift : ∀ (r : ℕ) (u v : List (Fin m)),
        u ++ repeatStream r (v ++ u) ++ v = repeatStream (r + 1) (u ++ v) := by
      intro r u v
      induction r with
      | zero => simp
      | succ r ih =>
        rw [repeatStream_succ, repeatStream_succ (r + 1), ← ih]
        simp [List.append_assoc]
    rw [Algorithm.run, hmain]
    change A.output (A.stateFrom (A.stateFrom (A.stateFrom A.init ((v₀ :: xs).map mapSym))
      (repeatStream r (pad ++ (v₀ :: xs).map mapSym))) pad) = _
    rw [← Algorithm.stateFrom_append, ← Algorithm.stateFrom_append, ← List.append_assoc, hshift]
    rfl

private theorem padPassAlg_run_prepend {σ : Type*} {n m : ℕ} (A : Algorithm σ (Fin m) Bool)
    (mapSym : Fin n → Fin m) (pad : List (Fin m)) {p : ℕ} (hp : 0 < p)
    {τ : List (Fin n)} (hnd : τ.Nodup) :
    (padPassAlg A mapSym pad p false).run (repeatStream p τ) =
      A.run (repeatStream p (pad ++ τ.map mapSym)) := by
  rcases τ with _ | ⟨v₀, xs⟩
  · simp [Algorithm.run, Algorithm.state, padPassAlg]
  · have hnot : v₀ ∉ xs := (List.nodup_cons.mp hnd).1
    have hstep : ∀ (r : ℕ) (q : σ),
        (padPassAlg A mapSym pad p false).stateFrom (q, some v₀) (repeatStream r (v₀ :: xs)) =
          (A.stateFrom q (repeatStream r (pad ++ (v₀ :: xs).map mapSym)), some v₀) := by
      intro r
      induction r with
      | zero => intro q; simp
      | succ r ih =>
        intro q
        rw [repeatStream_succ, Algorithm.stateFrom_append, Algorithm.stateFrom_cons,
          padPassAlg_update_some_eq, padPassAlg_stateFrom_tail A mapSym pad p false _ v₀ xs hnot,
          ih, repeatStream_succ, Algorithm.stateFrom_append, Algorithm.stateFrom_append,
          List.map_cons, Algorithm.stateFrom_cons]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hmain : (padPassAlg A mapSym pad (r + 1) false).state (repeatStream (r + 1) (v₀ :: xs)) =
        (A.stateFrom A.init (repeatStream (r + 1) (pad ++ (v₀ :: xs).map mapSym)), some v₀) := by
      rw [Algorithm.state, show (padPassAlg A mapSym pad (r + 1) false).init = (A.init, none) from
        rfl, repeatStream_succ, Algorithm.stateFrom_append, Algorithm.stateFrom_cons,
        padPassAlg_update_none_false, padPassAlg_stateFrom_tail A mapSym pad (r + 1) false _ v₀ xs
        hnot, hstep r, repeatStream_succ, Algorithm.stateFrom_append, Algorithm.stateFrom_append,
        List.map_cons, Algorithm.stateFrom_cons]
    rw [Algorithm.run, hmain]
    rfl

/-- Symmetry dispatch for `IsOneStepExt`: reduces a complement-invariant implication `Q π' → P π`
to the two dropping cases (`σ' (Fin.last k) < σ' (k - 1)` on the right and `σ' 1 < σ' 0` on the
left). -/
private theorem dispatch_isOneStepExt {k : ℕ} (hk : 1 ≤ k)
    {P : Equiv.Perm (Fin k) → Prop} {Q : Equiv.Perm (Fin (k + 1)) → Prop}
    (hcompP : ∀ σ, P (permComplement σ) ↔ P σ)
    (hcompQ : ∀ σ', Q (permComplement σ') ↔ Q σ')
    (hright : ∀ {σ : Equiv.Perm (Fin k)} {σ' : Equiv.Perm (Fin (k + 1))},
      (∀ i j : Fin k, σ i < σ j ↔ σ' i.castSucc < σ' j.castSucc) →
      σ' (Fin.last k) < σ' ⟨k - 1, by omega⟩ → Q σ' → P σ)
    (hleft : ∀ {σ : Equiv.Perm (Fin k)} {σ' : Equiv.Perm (Fin (k + 1))},
      (∀ i j : Fin k, σ i < σ j ↔ σ' i.succ < σ' j.succ) →
      σ' ⟨1, by omega⟩ < σ' 0 → Q σ' → P σ)
    {π : Equiv.Perm (Fin k)} {π' : Equiv.Perm (Fin (k + 1))}
    (hext : IsOneStepExt π π') (hQ : Q π') : P π := by
  rcases hext with hr | hl
  · have hne : π' (Fin.last k) ≠ π' ⟨k - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (π'.injective h)
      simp at this; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hright hr hlt hQ
    · exact (hcompP π).mp (hright (σ := permComplement π) (σ' := permComplement π')
        (fun i j ↦ by simp only [permComplement_apply, Fin.rev_lt_rev]; exact hr j i)
        (by simp only [permComplement_apply, Fin.rev_lt_rev]; exact hgt)
        ((hcompQ π').mpr hQ))
  · have hne : π' ⟨1, by omega⟩ ≠ π' 0 := fun h ↦ by
      have := congrArg Fin.val (π'.injective h)
      simp at this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hleft hl hlt hQ
    · exact (hcompP π).mp (hleft (σ := permComplement π) (σ' := permComplement π')
        (fun i j ↦ by simp only [permComplement_apply, Fin.rev_lt_rev]; exact hl j i)
        (by simp only [permComplement_apply, Fin.rev_lt_rev]; exact hgt)
        ((hcompQ π').mpr hQ))

/-- One-pass Lemma `p:red` (`main.tex:458`) with zero additive space overhead for `PPM`:
if `π'` is a one-step extension of `π` (`k ≥ 1`), then 1-pass solvability of
`π'-PPM_{2n}` in `b` bits implies 1-pass solvability of `π-PPM_n` in `b` bits. -/
theorem solvableInSpace_onePass_of_isOneStepExt_ppm {k n b : ℕ} (hk : 1 ≤ k)
    {π : Equiv.Perm (Fin k)} {π' : Equiv.Perm (Fin (k + 1))} (hext : IsOneStepExt π π')
    (hsol : SolvableInSpace (ppmProblem π' (2 * n)) 1 b) :
    SolvableInSpace (ppmProblem π n) 1 b := by
  refine dispatch_isOneStepExt
    (P := fun σ ↦ SolvableInSpace (ppmProblem σ n) 1 b)
    (Q := fun σ' ↦ SolvableInSpace (ppmProblem σ' (2 * n)) 1 b) hk
    (fun σ ↦ solvableInSpace_complement_ppm_iff σ)
    (fun σ' ↦ solvableInSpace_complement_ppm_iff σ') ?_ ?_ hext hsol
  · intro σ σ' h1 hdrop h
    rcases solvableInSpace_iff.mp h with ⟨m, A, hm, hA⟩
    let B : Algorithm (Fin m) (Fin n) Bool :=
      { init := A.init
        update := fun q v ↦ A.update q (doubleEven n v)
        output := fun q ↦ A.output (A.stateFrom q (oddList n)) }
    have hst : ∀ (q : Fin m) (s : List (Fin n)),
        B.stateFrom q s = A.stateFrom q (s.map (doubleEven n)) := by
      intro q s
      induction s generalizing q with
      | nil => rfl
      | cons a s ih => exact ih (A.update q (doubleEven n a))
    refine solvableInSpace_iff.mpr ⟨m, B, hm, solvesInPasses_iff.mpr fun τ hτ ↦ ?_⟩
    have hτ' : IsPermStream n τ := mem_ppmProblem_domain.mp hτ
    have hrun : B.run (repeatStream 1 τ) =
        A.run (repeatStream 1 (τ.map (doubleEven n) ++ oddList n)) := by
      rw [repeatStream_one, repeatStream_one, Algorithm.run, Algorithm.state, Algorithm.run,
        Algorithm.state, show B.init = A.init from rfl, hst, Algorithm.stateFrom_append]
    rw [hrun, solvesInPasses_iff.mp hA _
        (mem_ppmProblem_domain.mpr (isPermStream_append_oddList hτ')),
      mem_ppmProblem_yes, mem_ppmProblem_yes]
    simp only [hτ', isPermStream_append_oddList hτ', true_and,
      containsPattern_append_oddList_iff hk h1 hdrop]
  · intro σ σ' h1 hdrop h
    rcases solvableInSpace_iff.mp h with ⟨m, A, hm, hA⟩
    let B : Algorithm (Fin m) (Fin n) Bool :=
      { init := A.stateFrom A.init (evenList n)
        update := fun q v ↦ A.update q (doubleOdd n v)
        output := A.output }
    have hst : ∀ (q : Fin m) (s : List (Fin n)),
        B.stateFrom q s = A.stateFrom q (s.map (doubleOdd n)) := by
      intro q s
      induction s generalizing q with
      | nil => rfl
      | cons a s ih => exact ih (A.update q (doubleOdd n a))
    refine solvableInSpace_iff.mpr ⟨m, B, hm, solvesInPasses_iff.mpr fun τ hτ ↦ ?_⟩
    have hτ' : IsPermStream n τ := mem_ppmProblem_domain.mp hτ
    have hrun : B.run (repeatStream 1 τ) =
        A.run (repeatStream 1 (evenList n ++ τ.map (doubleOdd n))) := by
      rw [repeatStream_one, repeatStream_one, Algorithm.run, Algorithm.state, Algorithm.run,
        Algorithm.state, show B.init = A.stateFrom A.init (evenList n) from rfl, hst,
        Algorithm.stateFrom_append]
    rw [hrun, solvesInPasses_iff.mp hA _
        (mem_ppmProblem_domain.mpr (isPermStream_prepend_evenList hτ')),
      mem_ppmProblem_yes, mem_ppmProblem_yes]
    simp only [hτ', isPermStream_prepend_evenList hτ', true_and,
      containsPattern_prepend_evenList_iff hk h1 hdrop]

/-- One-pass Lemma `p:red` (`main.tex:458`) with zero additive space overhead for `SequencePPM`. -/
theorem solvableInSpace_onePass_of_isOneStepExt_seqPpm {k n b : ℕ} (hk : 1 ≤ k)
    {π : Equiv.Perm (Fin k)} {π' : Equiv.Perm (Fin (k + 1))} (hext : IsOneStepExt π π')
    (hsol : SolvableInSpace (seqPpmProblem π' (2 * n)) 1 b) :
    SolvableInSpace (seqPpmProblem π n) 1 b := by
  refine dispatch_isOneStepExt
    (P := fun σ ↦ SolvableInSpace (seqPpmProblem σ n) 1 b)
    (Q := fun σ' ↦ SolvableInSpace (seqPpmProblem σ' (2 * n)) 1 b) hk
    (fun σ ↦ solvableInSpace_complement_seqPpm_iff σ)
    (fun σ' ↦ solvableInSpace_complement_seqPpm_iff σ') ?_ ?_ hext hsol
  · intro σ σ' h1 hdrop h
    rcases solvableInSpace_iff.mp h with ⟨m, A, hm, hA⟩
    let B : Algorithm (Fin m) (Fin n) Bool :=
      { init := A.init
        update := fun q v ↦ A.update q (doubleEven n v)
        output := fun q ↦ A.output (A.stateFrom q (oddList n)) }
    have hst : ∀ (q : Fin m) (s : List (Fin n)),
        B.stateFrom q s = A.stateFrom q (s.map (doubleEven n)) := by
      intro q s
      induction s generalizing q with
      | nil => rfl
      | cons a s ih => exact ih (A.update q (doubleEven n a))
    refine solvableInSpace_iff.mpr ⟨m, B, hm, solvesInPasses_iff.mpr fun τ hτ ↦ ?_⟩
    have hτ' : IsSeqStream n τ := mem_seqPpmProblem_domain.mp hτ
    have hrun : B.run (repeatStream 1 τ) =
        A.run (repeatStream 1 (τ.map (doubleEven n) ++ oddList n)) := by
      rw [repeatStream_one, repeatStream_one, Algorithm.run, Algorithm.state, Algorithm.run,
        Algorithm.state, show B.init = A.init from rfl, hst, Algorithm.stateFrom_append]
    rw [hrun, solvesInPasses_iff.mp hA _
        (mem_seqPpmProblem_domain.mpr (isSeqStream_append_oddList hτ')),
      mem_seqPpmProblem_yes, mem_seqPpmProblem_yes]
    simp only [hτ', isSeqStream_append_oddList hτ', true_and,
      containsPattern_append_oddList_iff hk h1 hdrop]
  · intro σ σ' h1 hdrop h
    rcases solvableInSpace_iff.mp h with ⟨m, A, hm, hA⟩
    let B : Algorithm (Fin m) (Fin n) Bool :=
      { init := A.stateFrom A.init (evenList n)
        update := fun q v ↦ A.update q (doubleOdd n v)
        output := A.output }
    have hst : ∀ (q : Fin m) (s : List (Fin n)),
        B.stateFrom q s = A.stateFrom q (s.map (doubleOdd n)) := by
      intro q s
      induction s generalizing q with
      | nil => rfl
      | cons a s ih => exact ih (A.update q (doubleOdd n a))
    refine solvableInSpace_iff.mpr ⟨m, B, hm, solvesInPasses_iff.mpr fun τ hτ ↦ ?_⟩
    have hτ' : IsSeqStream n τ := mem_seqPpmProblem_domain.mp hτ
    have hrun : B.run (repeatStream 1 τ) =
        A.run (repeatStream 1 (evenList n ++ τ.map (doubleOdd n))) := by
      rw [repeatStream_one, repeatStream_one, Algorithm.run, Algorithm.state, Algorithm.run,
        Algorithm.state, show B.init = A.stateFrom A.init (evenList n) from rfl, hst,
        Algorithm.stateFrom_append]
    rw [hrun, solvesInPasses_iff.mp hA _
        (mem_seqPpmProblem_domain.mpr (isSeqStream_prepend_evenList hτ')),
      mem_seqPpmProblem_yes, mem_seqPpmProblem_yes]
    simp only [hτ', isSeqStream_prepend_evenList hτ', true_and,
      containsPattern_prepend_evenList_iff hk h1 hdrop]

/-- Multi-pass Lemma `p:red` (`main.tex:458`) for `PPM`:
if `π'` is a one-step extension of `π` (`k ≥ 1`), then `p`-pass solvability ($p \ge 1$) of
`π'-PPM_{2n}` in `b` bits implies `p`-pass solvability of `π-PPM_n` in
`b + ⌈log₂(n + 1)⌉` bits. -/
theorem solvableInSpace_of_isOneStepExt_ppm {k n p b : ℕ} (hk : 1 ≤ k) (hp : 0 < p)
    {π : Equiv.Perm (Fin k)} {π' : Equiv.Perm (Fin (k + 1))} (hext : IsOneStepExt π π')
    (hsol : SolvableInSpace (ppmProblem π' (2 * n)) p b) :
    SolvableInSpace (ppmProblem π n) p (b + Nat.clog 2 (n + 1)) := by
  have hcard_bound : ∀ m : ℕ, m ≤ 2 ^ b →
      Fintype.card (Fin m × Option (Fin n)) ≤ 2 ^ (b + Nat.clog 2 (n + 1)) := by
    intro m hm
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin, pow_add]
    exact Nat.mul_le_mul hm (Nat.le_pow_clog (by decide) (n + 1))
  refine dispatch_isOneStepExt
    (P := fun σ ↦ SolvableInSpace (ppmProblem σ n) p (b + Nat.clog 2 (n + 1)))
    (Q := fun σ' ↦ SolvableInSpace (ppmProblem σ' (2 * n)) p b) hk
    (fun σ ↦ solvableInSpace_complement_ppm_iff σ)
    (fun σ' ↦ solvableInSpace_complement_ppm_iff σ') ?_ ?_ hext hsol
  · intro σ σ' h1 hdrop h
    rcases solvableInSpace_iff.mp h with ⟨m, A, hm, hA⟩
    refine solvableInSpace_of_fintype (padPassAlg A (doubleEven n) (oddList n) p true)
      (hcard_bound m hm) (solvesInPasses_iff.mpr fun τ hτ ↦ ?_)
    have hτ' : IsPermStream n τ := mem_ppmProblem_domain.mp hτ
    rw [padPassAlg_run_append A (doubleEven n) (oddList n) hp
      (isSeqStream_iff_nodup.mp hτ'.isSeqStream),
      solvesInPasses_iff.mp hA _ (mem_ppmProblem_domain.mpr (isPermStream_append_oddList hτ')),
      mem_ppmProblem_yes, mem_ppmProblem_yes]
    simp only [hτ', isPermStream_append_oddList hτ', true_and,
      containsPattern_append_oddList_iff hk h1 hdrop]
  · intro σ σ' h1 hdrop h
    rcases solvableInSpace_iff.mp h with ⟨m, A, hm, hA⟩
    refine solvableInSpace_of_fintype (padPassAlg A (doubleOdd n) (evenList n) p false)
      (hcard_bound m hm) (solvesInPasses_iff.mpr fun τ hτ ↦ ?_)
    have hτ' : IsPermStream n τ := mem_ppmProblem_domain.mp hτ
    rw [padPassAlg_run_prepend A (doubleOdd n) (evenList n) hp
      (isSeqStream_iff_nodup.mp hτ'.isSeqStream),
      solvesInPasses_iff.mp hA _ (mem_ppmProblem_domain.mpr (isPermStream_prepend_evenList hτ')),
      mem_ppmProblem_yes, mem_ppmProblem_yes]
    simp only [hτ', isPermStream_prepend_evenList hτ', true_and,
      containsPattern_prepend_evenList_iff hk h1 hdrop]

/-- Multi-pass Lemma `p:red` (`main.tex:458`) for `SequencePPM`:
if `π'` is a one-step extension of `π` (`k ≥ 1`), then `p`-pass solvability ($p \ge 1$) of
`π'-SequencePPM_{2n}` in `b` bits implies `p`-pass solvability of `π-SequencePPM_n` in
`b + ⌈log₂(n + 1)⌉` bits. -/
theorem solvableInSpace_of_isOneStepExt_seqPpm {k n p b : ℕ} (hk : 1 ≤ k) (hp : 0 < p)
    {π : Equiv.Perm (Fin k)} {π' : Equiv.Perm (Fin (k + 1))} (hext : IsOneStepExt π π')
    (hsol : SolvableInSpace (seqPpmProblem π' (2 * n)) p b) :
    SolvableInSpace (seqPpmProblem π n) p (b + Nat.clog 2 (n + 1)) := by
  have hcard_bound : ∀ m : ℕ, m ≤ 2 ^ b →
      Fintype.card (Fin m × Option (Fin n)) ≤ 2 ^ (b + Nat.clog 2 (n + 1)) := by
    intro m hm
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin, pow_add]
    exact Nat.mul_le_mul hm (Nat.le_pow_clog (by decide) (n + 1))
  refine dispatch_isOneStepExt
    (P := fun σ ↦ SolvableInSpace (seqPpmProblem σ n) p (b + Nat.clog 2 (n + 1)))
    (Q := fun σ' ↦ SolvableInSpace (seqPpmProblem σ' (2 * n)) p b) hk
    (fun σ ↦ solvableInSpace_complement_seqPpm_iff σ)
    (fun σ' ↦ solvableInSpace_complement_seqPpm_iff σ') ?_ ?_ hext hsol
  · intro σ σ' h1 hdrop h
    rcases solvableInSpace_iff.mp h with ⟨m, A, hm, hA⟩
    refine solvableInSpace_of_fintype (padPassAlg A (doubleEven n) (oddList n) p true)
      (hcard_bound m hm) (solvesInPasses_iff.mpr fun τ hτ ↦ ?_)
    have hτ' : IsSeqStream n τ := mem_seqPpmProblem_domain.mp hτ
    rw [padPassAlg_run_append A (doubleEven n) (oddList n) hp (isSeqStream_iff_nodup.mp hτ'),
      solvesInPasses_iff.mp hA _ (mem_seqPpmProblem_domain.mpr (isSeqStream_append_oddList hτ')),
      mem_seqPpmProblem_yes, mem_seqPpmProblem_yes]
    simp only [hτ', isSeqStream_append_oddList hτ', true_and,
      containsPattern_append_oddList_iff hk h1 hdrop]
  · intro σ σ' h1 hdrop h
    rcases solvableInSpace_iff.mp h with ⟨m, A, hm, hA⟩
    refine solvableInSpace_of_fintype (padPassAlg A (doubleOdd n) (evenList n) p false)
      (hcard_bound m hm) (solvesInPasses_iff.mpr fun τ hτ ↦ ?_)
    have hτ' : IsSeqStream n τ := mem_seqPpmProblem_domain.mp hτ
    rw [padPassAlg_run_prepend A (doubleOdd n) (evenList n) hp (isSeqStream_iff_nodup.mp hτ'),
      solvesInPasses_iff.mp hA _ (mem_seqPpmProblem_domain.mpr (isSeqStream_prepend_evenList hτ')),
      mem_seqPpmProblem_yes, mem_seqPpmProblem_yes]
    simp only [hτ', isSeqStream_prepend_evenList hτ', true_and,
      containsPattern_prepend_evenList_iff hk h1 hdrop]

/-! ### Lifting $r$-$Q$-hardness under one-step pattern extensions and stream padding -/

/-- One-step pattern extension preserves $r$-$Q$-hardness for `PPM` (doubling the stream size). -/
theorem isKHard_of_isOneStepExt_ppm {k r n : ℕ} {A B : Type*} (hk : 1 ≤ k) (hr : 0 < r)
    {π : Equiv.Perm (Fin k)} {π' : Equiv.Perm (Fin (k + 1))} {Q : A → B → Bool}
    (hext : IsOneStepExt π π') (hhard : IsKHard r (ppmProblem π n) Q) :
    IsKHard r (ppmProblem π' (2 * n)) Q := by
  have hright : ∀ {σ : Equiv.Perm (Fin k)} {σ' : Equiv.Perm (Fin (k + 1))},
      (∀ i j : Fin k, σ i < σ j ↔ σ' i.castSucc < σ' j.castSucc) →
      σ' (Fin.last k) < σ' ⟨k - 1, by omega⟩ →
      IsKHard r (ppmProblem σ n) Q →
      IsKHard r (ppmProblem σ' (2 * n)) Q := by
    intro σ σ' h1 hdrop h
    rcases isKHard_iff.mp h with ⟨f, g, hfg⟩
    refine isKHard_iff.mpr ⟨fun i a ↦ (f i a).map (doubleEven n),
      fun i b ↦ if i.val = r - 1 then (g i b).map (doubleEven n) ++ oddList n
        else (g i b).map (doubleEven n), fun a b ↦ ?_⟩
    rw [interleaveStreams_append_last hr, ← map_interleaveStreams]
    have hdom : IsPermStream n (interleaveStreams f g a b) := mem_ppmProblem_domain.mp (hfg a b).1
    refine ⟨mem_ppmProblem_domain.mpr (isPermStream_append_oddList hdom), ?_⟩
    rw [mem_ppmProblem_yes]
    simp only [isPermStream_append_oddList hdom, true_and,
      containsPattern_append_oddList_iff hk h1 hdrop]
    have h2 := (hfg a b).2
    rw [mem_ppmProblem_yes] at h2
    simpa [hdom] using h2
  have hleft : ∀ {σ : Equiv.Perm (Fin k)} {σ' : Equiv.Perm (Fin (k + 1))},
      (∀ i j : Fin k, σ i < σ j ↔ σ' i.succ < σ' j.succ) →
      σ' ⟨1, by omega⟩ < σ' 0 →
      IsKHard r (ppmProblem σ n) Q →
      IsKHard r (ppmProblem σ' (2 * n)) Q := by
    intro σ σ' h1 hdrop h
    rcases isKHard_iff.mp h with ⟨f, g, hfg⟩
    refine isKHard_iff.mpr ⟨fun i a ↦ if i.val = 0 then evenList n ++ (f i a).map (doubleOdd n)
        else (f i a).map (doubleOdd n),
      fun i b ↦ (g i b).map (doubleOdd n), fun a b ↦ ?_⟩
    rw [interleaveStreams_prepend_first hr, ← map_interleaveStreams]
    have hdom : IsPermStream n (interleaveStreams f g a b) := mem_ppmProblem_domain.mp (hfg a b).1
    refine ⟨mem_ppmProblem_domain.mpr (isPermStream_prepend_evenList hdom), ?_⟩
    rw [mem_ppmProblem_yes]
    simp only [isPermStream_prepend_evenList hdom, true_and,
      containsPattern_prepend_evenList_iff hk h1 hdrop]
    have h2 := (hfg a b).2
    rw [mem_ppmProblem_yes] at h2
    simpa [hdom] using h2
  rcases hext with h1 | h1
  · have hne : π' (Fin.last k) ≠ π' ⟨k - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (π'.injective h)
      simp at this; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hright h1 hlt hhard
    · have hc := isKHard_complement_ppm hhard
      have hres := hright (σ := permComplement π) (σ' := permComplement π') (fun i j ↦ by
          simp only [permComplement_apply, Fin.rev_lt_rev]; exact h1 j i)
        (by simp only [permComplement_apply, Fin.rev_lt_rev]; exact hgt) hc
      simpa [permComplement_complement] using isKHard_complement_ppm hres
  · have hne : π' ⟨1, by omega⟩ ≠ π' 0 := fun h ↦ by
      have := congrArg Fin.val (π'.injective h)
      simp at this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hleft h1 hlt hhard
    · have hc := isKHard_complement_ppm hhard
      have hres := hleft (σ := permComplement π) (σ' := permComplement π') (fun i j ↦ by
          simp only [permComplement_apply, Fin.rev_lt_rev]; exact h1 j i)
        (by simp only [permComplement_apply, Fin.rev_lt_rev]; exact hgt) hc
      simpa [permComplement_complement] using isKHard_complement_ppm hres

/-- One-step pattern extension preserves $r$-$Q$-hardness for `SequencePPM`. -/
theorem isKHard_of_isOneStepExt_seqPpm {k r n : ℕ} {A B : Type*} (hk : 1 ≤ k) (hr : 0 < r)
    {π : Equiv.Perm (Fin k)} {π' : Equiv.Perm (Fin (k + 1))} {Q : A → B → Bool}
    (hext : IsOneStepExt π π') (hhard : IsKHard r (seqPpmProblem π n) Q) :
    IsKHard r (seqPpmProblem π' (2 * n)) Q := by
  have hright : ∀ {σ : Equiv.Perm (Fin k)} {σ' : Equiv.Perm (Fin (k + 1))},
      (∀ i j : Fin k, σ i < σ j ↔ σ' i.castSucc < σ' j.castSucc) →
      σ' (Fin.last k) < σ' ⟨k - 1, by omega⟩ →
      IsKHard r (seqPpmProblem σ n) Q →
      IsKHard r (seqPpmProblem σ' (2 * n)) Q := by
    intro σ σ' h1 hdrop h
    rcases isKHard_iff.mp h with ⟨f, g, hfg⟩
    refine isKHard_iff.mpr ⟨fun i a ↦ (f i a).map (doubleEven n),
      fun i b ↦ if i.val = r - 1 then (g i b).map (doubleEven n) ++ oddList n
        else (g i b).map (doubleEven n), fun a b ↦ ?_⟩
    rw [interleaveStreams_append_last hr, ← map_interleaveStreams]
    have hdom : IsSeqStream n (interleaveStreams f g a b) := mem_seqPpmProblem_domain.mp (hfg a b).1
    refine ⟨mem_seqPpmProblem_domain.mpr (isSeqStream_append_oddList hdom), ?_⟩
    rw [mem_seqPpmProblem_yes]
    simp only [isSeqStream_append_oddList hdom, true_and,
      containsPattern_append_oddList_iff hk h1 hdrop]
    have h2 := (hfg a b).2
    rw [mem_seqPpmProblem_yes] at h2
    simpa [hdom] using h2
  have hleft : ∀ {σ : Equiv.Perm (Fin k)} {σ' : Equiv.Perm (Fin (k + 1))},
      (∀ i j : Fin k, σ i < σ j ↔ σ' i.succ < σ' j.succ) →
      σ' ⟨1, by omega⟩ < σ' 0 →
      IsKHard r (seqPpmProblem σ n) Q →
      IsKHard r (seqPpmProblem σ' (2 * n)) Q := by
    intro σ σ' h1 hdrop h
    rcases isKHard_iff.mp h with ⟨f, g, hfg⟩
    refine isKHard_iff.mpr ⟨fun i a ↦ if i.val = 0 then evenList n ++ (f i a).map (doubleOdd n)
        else (f i a).map (doubleOdd n),
      fun i b ↦ (g i b).map (doubleOdd n), fun a b ↦ ?_⟩
    rw [interleaveStreams_prepend_first hr, ← map_interleaveStreams]
    have hdom : IsSeqStream n (interleaveStreams f g a b) := mem_seqPpmProblem_domain.mp (hfg a b).1
    refine ⟨mem_seqPpmProblem_domain.mpr (isSeqStream_prepend_evenList hdom), ?_⟩
    rw [mem_seqPpmProblem_yes]
    simp only [isSeqStream_prepend_evenList hdom, true_and,
      containsPattern_prepend_evenList_iff hk h1 hdrop]
    have h2 := (hfg a b).2
    rw [mem_seqPpmProblem_yes] at h2
    simpa [hdom] using h2
  rcases hext with h1 | h1
  · have hne : π' (Fin.last k) ≠ π' ⟨k - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (π'.injective h)
      simp at this; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hright h1 hlt hhard
    · have hc := isKHard_complement_seqPpm hhard
      have hres := hright (σ := permComplement π) (σ' := permComplement π') (fun i j ↦ by
          simp only [permComplement_apply, Fin.rev_lt_rev]; exact h1 j i)
        (by simp only [permComplement_apply, Fin.rev_lt_rev]; exact hgt) hc
      simpa [permComplement_complement] using isKHard_complement_seqPpm hres
  · have hne : π' ⟨1, by omega⟩ ≠ π' 0 := fun h ↦ by
      have := congrArg Fin.val (π'.injective h)
      simp at this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hleft h1 hlt hhard
    · have hc := isKHard_complement_seqPpm hhard
      have hres := hleft (σ := permComplement π) (σ' := permComplement π') (fun i j ↦ by
          simp only [permComplement_apply, Fin.rev_lt_rev]; exact h1 j i)
        (by simp only [permComplement_apply, Fin.rev_lt_rev]; exact hgt) hc
      simpa [permComplement_complement] using isKHard_complement_seqPpm hres

/-- Appending a single new maximum element at the end of `τ` does not change containment of `π`
whenever `π`'s last entry is not the maximum `k - 1`. -/
private theorem containsPattern_append_max_iff {k n : ℕ} (hk : 1 ≤ k)
    {π : Equiv.Perm (Fin k)} (hlast : π ⟨k - 1, by omega⟩ ≠ ⟨k - 1, by omega⟩)
    (τ : List (Fin n)) :
    ContainsPattern π (τ.map Fin.castSucc ++ [Fin.last n]) ↔ ContainsPattern π τ := by
  rw [containsPattern_iff, containsPattern_iff]
  constructor
  · rintro ⟨f, hf⟩
    have hflt : (f ⟨k - 1, by omega⟩).val < τ.length := by
      by_contra hge
      push Not at hge
      have hlen : (τ.map Fin.castSucc ++ [Fin.last n]).length = τ.length + 1 := by simp
      have hfeq : (f ⟨k - 1, by omega⟩).val = τ.length := by
        have := (f ⟨k - 1, by omega⟩).isLt
        omega
      have hall : ∀ i : Fin k, i ≠ ⟨k - 1, by omega⟩ → π i < π ⟨k - 1, by omega⟩ := by
        intro i hi
        have hilt : i < ⟨k - 1, by omega⟩ := lt_of_le_of_ne (by change i.val ≤ k - 1; omega) hi
        have hfi_lt : (f i).val < τ.length := hfeq ▸ f.strictMono hilt
        refine (hf i ⟨k - 1, by omega⟩).mpr ?_
        have hi_m : (f i).val < (τ.map Fin.castSucc).length := by rw [List.length_map]; exact hfi_lt
        have hl_m : (τ.map Fin.castSucc).length ≤ (f ⟨k - 1, by omega⟩).val := by
          rw [List.length_map, hfeq]
        simp only [Fin.getElem_fin]
        rw [List.getElem_append_left hi_m, List.getElem_append_right hl_m]
        simp only [List.getElem_map, hfeq, List.length_map, Nat.sub_self, List.getElem_cons_zero]
        exact Fin.castSucc_lt_last _
      have hlt_last : π ⟨k - 1, by omega⟩ < ⟨k - 1, by omega⟩ :=
        lt_of_le_of_ne (by change (π _).val ≤ k - 1; omega) hlast
      let j := π.symm ⟨k - 1, by omega⟩
      have hj_ne : j ≠ ⟨k - 1, by omega⟩ := fun h ↦ by
        have h1 : π ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ :=
          (congrArg π h.symm).trans (π.apply_symm_apply _)
        exact hlast h1
      have hlt_j := hall j hj_ne
      rw [π.apply_symm_apply] at hlt_j
      exact lt_asymm hlt_j hlt_last
    have hall_lt : ∀ i : Fin k, (f i).val < τ.length := fun i ↦
      lt_of_le_of_lt (f.monotone (by change i.val ≤ k - 1; omega)) hflt
    let g : Fin k ↪o Fin τ.length :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val, hall_lt i⟩) fun a b hab ↦ f.strictMono hab
    have hg : ∀ i : Fin k, (g i).val = (f i).val := fun _ ↦ rfl
    refine ⟨g, fun i j ↦ ?_⟩
    rw [hf i j]
    have hi_m : (f i).val < (τ.map Fin.castSucc).length := by rw [List.length_map]; exact hall_lt i
    have hj_m : (f j).val < (τ.map Fin.castSucc).length := by rw [List.length_map]; exact hall_lt j
    simp only [Fin.getElem_fin, hg]
    rw [List.getElem_append_left hi_m, List.getElem_append_left hj_m,
      List.getElem_map, List.getElem_map]
    exact Fin.castSucc_lt_castSucc_iff
  · rintro ⟨f, hf⟩
    let g : Fin k ↪o Fin (τ.map Fin.castSucc ++ [Fin.last n]).length :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨(f i).val, by simp⟩) fun a b hab ↦
        f.strictMono hab
    have hg : ∀ i : Fin k, (g i).val = (f i).val := fun _ ↦ rfl
    refine ⟨g, fun i j ↦ ?_⟩
    rw [hf i j]
    have hi_m : (f i).val < (τ.map Fin.castSucc).length := by rw [List.length_map]; exact (f i).isLt
    have hj_m : (f j).val < (τ.map Fin.castSucc).length := by rw [List.length_map]; exact (f j).isLt
    simp only [Fin.getElem_fin, hg]
    rw [List.getElem_append_left hi_m, List.getElem_append_left hj_m,
      List.getElem_map, List.getElem_map]
    exact Fin.castSucc_lt_castSucc_iff.symm

private theorem isPermStream_append_last {t : ℕ} {τ : List (Fin t)} (hτ : IsPermStream t τ) :
    IsPermStream (t + 1) (τ.map Fin.castSucc ++ [Fin.last t]) := by
  rw [isPermStream_iff_nodup_length]
  refine ⟨List.nodup_append.mpr
    ⟨(isSeqStream_iff_nodup.mp hτ.isSeqStream).map (Fin.castSucc_injective t),
     List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩, by simp [hτ.length_eq]⟩
  rcases List.mem_map.mp hx with ⟨u, -, rfl⟩
  rcases List.mem_singleton.mp hy with rfl
  exact absurd hxy (Fin.castSucc_lt_last u).ne

/-- Monotonicity of `IsKHard` in stream length for `PPM` (`k ≥ 2`, `r ≥ 1`, `m ≤ n`). -/
theorem isKHard_mono_ppm {k r m n : ℕ} {A B : Type*} (hk : 2 ≤ k) (hr : 0 < r)
    {π : Equiv.Perm (Fin k)} {Q : A → B → Bool} (hmn : m ≤ n)
    (hhard : IsKHard r (ppmProblem π m) Q) :
    IsKHard r (ppmProblem π n) Q := by
  have hstep : ∀ (t : ℕ) (σ : Equiv.Perm (Fin k)),
      IsKHard r (ppmProblem σ t) Q → IsKHard r (ppmProblem σ (t + 1)) Q := by
    intro t σ h
    have hstep_ne : ∀ (τ : Equiv.Perm (Fin k)),
        τ ⟨k - 1, by omega⟩ ≠ ⟨k - 1, by omega⟩ →
        IsKHard r (ppmProblem τ t) Q → IsKHard r (ppmProblem τ (t + 1)) Q := by
      intro τ hne h'
      rcases isKHard_iff.mp h' with ⟨f, g, hfg⟩
      refine isKHard_iff.mpr ⟨fun i a ↦ (f i a).map Fin.castSucc,
        fun i b ↦ if i.val = r - 1 then (g i b).map Fin.castSucc ++ [Fin.last t]
          else (g i b).map Fin.castSucc, fun a b ↦ ?_⟩
      rw [interleaveStreams_append_last hr, ← map_interleaveStreams]
      have hdom : IsPermStream t (interleaveStreams f g a b) := mem_ppmProblem_domain.mp (hfg a b).1
      have hperm' := isPermStream_append_last hdom
      refine ⟨mem_ppmProblem_domain.mpr hperm', ?_⟩
      rw [mem_ppmProblem_yes]
      simp only [hperm', true_and, containsPattern_append_max_iff (by omega) hne]
      have h2 := (hfg a b).2
      rw [mem_ppmProblem_yes] at h2
      simpa [hdom] using h2
    by_cases hne : σ ⟨k - 1, by omega⟩ ≠ ⟨k - 1, by omega⟩
    · exact hstep_ne σ hne h
    · push Not at hne
      have hne_c : permComplement σ ⟨k - 1, by omega⟩ ≠ ⟨k - 1, by omega⟩ := by
        rw [permComplement_apply, hne]
        intro heq
        have hv := congrArg Fin.val heq
        simp [Fin.val_rev] at hv
        omega
      have hc := hstep_ne (permComplement σ) hne_c (isKHard_complement_ppm h)
      simpa [permComplement_complement] using isKHard_complement_ppm hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simpa using hhard
  | succ d ih => exact hstep (m + d) π ih

/-- Monotonicity of `IsKHard` in stream length for `SequencePPM` (`m ≤ n`). -/
theorem isKHard_mono_seqPpm {k r m n : ℕ} {A B : Type*} {π : Equiv.Perm (Fin k)}
    {Q : A → B → Bool} (hmn : m ≤ n) (hhard : IsKHard r (seqPpmProblem π m) Q) :
    IsKHard r (seqPpmProblem π n) Q := by
  rcases isKHard_iff.mp hhard with ⟨f, g, hfg⟩
  let emb : Fin m ↪o Fin n := Fin.castLEOrderEmb hmn
  refine isKHard_iff.mpr ⟨fun i a ↦ (f i a).map emb, fun i b ↦ (g i b).map emb, fun a b ↦ ?_⟩
  rw [← map_interleaveStreams]
  have hdom : IsSeqStream m (interleaveStreams f g a b) := mem_seqPpmProblem_domain.mp (hfg a b).1
  have hdom' : IsSeqStream n ((interleaveStreams f g a b).map emb) :=
    isSeqStream_iff_nodup.mpr ((isSeqStream_iff_nodup.mp hdom).map emb.injective)
  refine ⟨mem_seqPpmProblem_domain.mpr hdom', ?_⟩
  rw [mem_seqPpmProblem_yes]
  simp only [hdom', true_and, containsPattern_map_orderEmbedding]
  have h2 := (hfg a b).2
  rw [mem_seqPpmProblem_yes] at h2
  simpa [hdom] using h2

/-- One-pass stream-length monotonicity for `PPM` (`k ≥ 2`, `m ≤ n`) with zero space overhead. -/
theorem solvableInSpace_onePass_mono_ppm {k m n b : ℕ} (hk : 2 ≤ k)
    {π : Equiv.Perm (Fin k)} (hmn : m ≤ n)
    (hsol : SolvableInSpace (ppmProblem π n) 1 b) :
    SolvableInSpace (ppmProblem π m) 1 b := by
  have hstep : ∀ (t : ℕ) (σ : Equiv.Perm (Fin k)),
      SolvableInSpace (ppmProblem σ (t + 1)) 1 b → SolvableInSpace (ppmProblem σ t) 1 b := by
    intro t σ h
    have hstep_ne : ∀ (τ : Equiv.Perm (Fin k)),
        τ ⟨k - 1, by omega⟩ ≠ ⟨k - 1, by omega⟩ →
        SolvableInSpace (ppmProblem τ (t + 1)) 1 b → SolvableInSpace (ppmProblem τ t) 1 b := by
      intro τ hne h'
      rcases solvableInSpace_iff.mp h' with ⟨s, A, hs, hA⟩
      let B : Algorithm (Fin s) (Fin t) Bool :=
        { init := A.init
          update := fun q v ↦ A.update q v.castSucc
          output := fun q ↦ A.output (A.update q (Fin.last t)) }
      have hst : ∀ (q : Fin s) (xs : List (Fin t)),
          B.stateFrom q xs = A.stateFrom q (xs.map Fin.castSucc) := by
        intro q xs
        induction xs generalizing q with
        | nil => rfl
        | cons x xs ih => exact ih (A.update q x.castSucc)
      refine solvableInSpace_iff.mpr ⟨s, B, hs, solvesInPasses_iff.mpr fun w hw ↦ ?_⟩
      have hw' : IsPermStream t w := mem_ppmProblem_domain.mp hw
      have hrun : B.run (repeatStream 1 w) =
          A.run (repeatStream 1 (w.map Fin.castSucc ++ [Fin.last t])) := by
        rw [repeatStream_one, repeatStream_one, Algorithm.run, Algorithm.state, Algorithm.run,
          Algorithm.state, show B.init = A.init from rfl, hst, Algorithm.stateFrom_append,
          Algorithm.stateFrom_cons, Algorithm.stateFrom_nil]
      have hperm' := isPermStream_append_last hw'
      rw [hrun, solvesInPasses_iff.mp hA _ (mem_ppmProblem_domain.mpr hperm'),
        mem_ppmProblem_yes, mem_ppmProblem_yes]
      simp only [hw', hperm', true_and, containsPattern_append_max_iff (by omega) hne]
    by_cases hne : σ ⟨k - 1, by omega⟩ ≠ ⟨k - 1, by omega⟩
    · exact hstep_ne σ hne h
    · push Not at hne
      have hne_c : permComplement σ ⟨k - 1, by omega⟩ ≠ ⟨k - 1, by omega⟩ := by
        rw [permComplement_apply, hne]
        intro heq
        have hv := congrArg Fin.val heq
        simp [Fin.val_rev] at hv
        omega
      have hc := hstep_ne (permComplement σ) hne_c ((solvableInSpace_complement_ppm_iff σ).mpr h)
      exact (solvableInSpace_complement_ppm_iff σ).mp hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simpa using hsol
  | succ d ih => exact ih (hstep (m + d) π hsol)

/-- Multi-pass stream-length monotonicity for `SequencePPM` (`m ≤ n`) with zero space overhead. -/
theorem solvableInSpace_mono_seqPpm {k m n p b : ℕ} {π : Equiv.Perm (Fin k)}
    (hmn : m ≤ n) (hsol : SolvableInSpace (seqPpmProblem π n) p b) :
    SolvableInSpace (seqPpmProblem π m) p b := by
  rcases solvableInSpace_iff.mp hsol with ⟨s, A, hs, hA⟩
  let emb : Fin m ↪o Fin n := Fin.castLEOrderEmb hmn
  let B : Algorithm (Fin s) (Fin m) Bool :=
    { init := A.init
      update := fun q v ↦ A.update q (emb v)
      output := A.output }
  have hst : ∀ (q : Fin s) (xs : List (Fin m)),
      B.stateFrom q xs = A.stateFrom q (xs.map emb) := by
    intro q xs
    induction xs generalizing q with
    | nil => rfl
    | cons x xs ih => exact ih (A.update q (emb x))
  refine solvableInSpace_iff.mpr ⟨s, B, hs, solvesInPasses_iff.mpr fun w hw ↦ ?_⟩
  have hw' : IsSeqStream m w := mem_seqPpmProblem_domain.mp hw
  have hw'' : IsSeqStream n (w.map emb) :=
    isSeqStream_iff_nodup.mpr ((isSeqStream_iff_nodup.mp hw').map emb.injective)
  have hrun : B.run (repeatStream p w) = A.run (repeatStream p (w.map emb)) := by
    rw [Algorithm.run, Algorithm.state, Algorithm.run, Algorithm.state,
      show B.init = A.init from rfl, hst, map_repeatStream]
  rw [hrun, solvesInPasses_iff.mp hA _ (mem_seqPpmProblem_domain.mpr hw''),
    mem_seqPpmProblem_yes, mem_seqPpmProblem_yes]
  simp only [hw', hw'', true_and, containsPattern_map_orderEmbedding]

end Papers.arxiv_2507_11291
