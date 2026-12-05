/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tài Huy Hà, Takayuki Hibi, "Vertex
   connectivity of chordal graphs", arXiv:2502.07320, https://arxiv.org/abs/2502.07320, DOI:
   https://doi.org/10.1016/j.disc.2025.114777. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2502_07320.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.Linarith

/-!
# Minimal Vertex Cover Bounds, Corona-Clique Extremals, and Realization Graphs

This module proves the combinatorial minimal vertex-cover bounds, square-order uniqueness theorem,
and explicit gapfree chordal realization properties cited and used in Hà–Hibi, "Vertex
connectivity of chordal graphs" (`arXiv:2502.07320`):

1. **Ceiling and square-root arithmetic guards (`⌈2√n - 2⌉`)**: nonnegativity, agreement of `ℤ`-
   and `ℕ`-ceilings for `1 ≤ n`, equivalence `⌈2√n - 2⌉₊ ≤ m ↔ 4 * n ≤ (m + 2) ^ 2`, and exact
   values on perfect squares `n = m ^ 2`.
2. **Costa–Haeusler–Laber–Nogueira lower bound (`[CHLN, Theorem 2.2]`)**: for every finite graph
   `H` without isolated vertices, `4 * |V| ≤ (tauMax H + 2) ^ 2`, equivalently
   `⌈2√|V| - 2⌉₊ ≤ tauMax H`.
3. **Extremal uniqueness on perfect squares (`[MAXMIN, Theorem 5.4]`)**: computation of
   `tauMax ((⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin p))) = m - 1 + p`
   (`m - 1 ≤ p`) and uniqueness up to graph isomorphism of
   `(⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin (m - 1)))` among graphs on `m ^ 2`
   vertices (`3 ≤ m`) without isolated vertices satisfying `tauMax H = 2 * m - 2`.
4. **Properties of `gammaGraph` (`[MAXMIN, Theorem 5.5]`)**: for `2 ≤ n` and
   `⌈2√n - 2⌉₊ ≤ j ≤ n - 1`, `gammaGraph n j` is connected, gapfree, chordal, satisfies
   `tauMax (gammaGraph n j) = j`, and `(gammaGraph n j)ᶜ` is chordal$^*$ with vertex connectivity
   `n - 1 - j`.

All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.07320`):
* Introduction (`main.tex:260-269`): `[CHLN, Theorem 2.2]` lower bound on `tauMax`.
* Section 1 (`main.tex:294-302`): `[MAXMIN, Theorem 5.5]` gapfree chordal graphs `Γ_j`.
* Section 2 (`main.tex:382-389`): `[MAXMIN, Theorem 5.4]` extremal uniqueness on perfect squares.
-/

public section

namespace Papers.arxiv_2502_07320

/-! ### 1. Ceiling and square-root arithmetic guards -/

section CeilSqrt

/-- For `1 ≤ n`, the quantity `2 * √n - 2` is nonnegative. -/
theorem two_mul_sqrt_sub_two_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ 2 * Real.sqrt (n : ℝ) - 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  linarith

/-- For `1 ≤ n`, the integer ceiling and natural-number ceiling of `2 * √n - 2` coincide. -/
theorem int_ceil_two_mul_sqrt_sub_two_eq_nat_ceil {n : ℕ} (hn : 1 ≤ n) :
    (⌈2 * Real.sqrt (n : ℝ) - 2⌉ : ℤ) = (⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ : ℤ) :=
  (Int.natCast_ceil_eq_ceil (two_mul_sqrt_sub_two_nonneg hn)).symm

/-- Algebraic characterization of `⌈2 * √n - 2⌉₊ ≤ m` free of square roots and ceilings. -/
theorem nat_ceil_two_mul_sqrt_sub_two_le_iff {n m : ℕ} :
    ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ m ↔ 4 * n ≤ (m + 2) ^ 2 := by
  rw [Nat.ceil_le]
  have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hnn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg (n : ℝ)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 2 := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hreal : (4 * n : ℝ) ≤ (((m + 2) ^ 2 : ℕ) : ℝ) := by
      push_cast; nlinarith [hsq, (by linarith : 2 * Real.sqrt (n : ℝ) ≤ (m : ℝ) + 2)]
    exact_mod_cast hreal
  · have hreal : (4 * n : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by exact_mod_cast h
    have hle : 2 * Real.sqrt (n : ℝ) ≤ (m : ℝ) + 2 := by nlinarith [hsq, hnn, hm_nn]
    linarith

/-- For `1 ≤ n`, `⌈2 * √n - 2⌉₊ ≤ n - 1`. -/
theorem nat_ceil_two_mul_sqrt_sub_two_le_pred {n : ℕ} (hn : 1 ≤ n) :
    ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ n - 1 := by
  rw [nat_ceil_two_mul_sqrt_sub_two_le_iff, show n - 1 + 2 = n + 1 by omega]
  nlinarith

/-- Exact natural-number ceiling on a positive perfect square `m ^ 2`. -/
theorem nat_ceil_two_mul_sqrt_sub_two_sq {m : ℕ} (hm : 1 ≤ m) :
    ⌈2 * Real.sqrt ((m ^ 2 : ℕ) : ℝ) - 2⌉₊ = 2 * m - 2 := by
  have hsqrt : Real.sqrt ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)]
  rw [show 2 * Real.sqrt ((m ^ 2 : ℕ) : ℝ) - 2 = ((2 * m - 2 : ℕ) : ℝ) by
    rw [hsqrt, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat], Nat.ceil_natCast]

/-- Exact integer ceiling on a positive perfect square `m ^ 2`. -/
theorem int_ceil_two_mul_sqrt_sub_two_sq {m : ℕ} (hm : 1 ≤ m) :
    (⌈2 * Real.sqrt ((m ^ 2 : ℕ) : ℝ) - 2⌉ : ℤ) = 2 * (m : ℤ) - 2 := by
  rw [int_ceil_two_mul_sqrt_sub_two_eq_nat_ceil (by nlinarith),
    nat_ceil_two_mul_sqrt_sub_two_sq hm]
  omega

end CeilSqrt

/-! ### 2. Maximum matchings and the CHLN lower bound on `tauMax` -/

section CHLNBound

private def IsMatching {V : Type*} (H : SimpleGraph V) {r : ℕ} (u v : Fin r → V) : Prop :=
  Function.Injective u ∧ Function.Injective v ∧ (∀ i j, u i ≠ v j) ∧ ∀ i, H.Adj (u i) (v i)

private def HasMatchingOfSize {V : Type*} (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ u v : Fin r → V, IsMatching H u v

private lemma IsMatching.update_right {V : Type*} {H : SimpleGraph V} {r : ℕ}
    {u v : Fin r → V} (hm : IsMatching H u v) (i : Fin r) {w : V} (hadj : H.Adj (u i) w)
    (hnu : ∀ k, w ≠ u k) (hnv : ∀ k, k ≠ i → w ≠ v k) :
    IsMatching H u (Function.update v i w) := by
  refine ⟨hm.1, fun a b hab ↦ ?_, fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · rw [Function.update_apply, Function.update_apply] at hab
    split_ifs at hab with ha hb hb
    · rw [ha, hb]
    · exact False.elim (hnv b hb hab)
    · exact False.elim (hnv a ha hab.symm)
    · exact hm.2.1 hab
  · rw [Function.update_apply] at hab
    split_ifs at hab with hb
    · exact hnu a hab.symm
    · exact hm.2.2.1 a b hab
  · rw [Function.update_apply]
    split_ifs with ha
    · exact ha ▸ hadj
    · exact hm.2.2.2 a

private lemma IsMatching.hasMatching_succ {V : Type*} {H : SimpleGraph V} {r : ℕ}
    {u v : Fin r → V} (hm : IsMatching H u v) {a b : V} (hab : H.Adj a b)
    (hau : ∀ k, a ≠ u k) (hav : ∀ k, a ≠ v k) (hbu : ∀ k, b ≠ u k) (hbv : ∀ k, b ≠ v k) :
    HasMatchingOfSize H (r + 1) := by
  refine ⟨Fin.cons a u, Fin.cons b v, ?_, ?_, ?_, ?_⟩
  · intro x y hxy; cases x using Fin.cases <;> cases y using Fin.cases
    exacts [rfl, False.elim (hau _ hxy), False.elim (hau _ hxy.symm), congrArg Fin.succ (hm.1 hxy)]
  · intro x y hxy; cases x using Fin.cases <;> cases y using Fin.cases
    exacts [rfl, False.elim (hbv _ hxy), False.elim (hbv _ hxy.symm),
      congrArg Fin.succ (hm.2.1 hxy)]
  · intro x y hxy; cases x using Fin.cases <;> cases y using Fin.cases
    exacts [hab.ne hxy, hav _ hxy, hbu _ hxy.symm, hm.2.2.1 _ _ hxy]
  · intro x; cases x using Fin.cases; exacts [hab, hm.2.2.2 _]

private lemma card_matching_verts {V : Type*} [DecidableEq V] {H : SimpleGraph V} {r : ℕ}
    {u v : Fin r → V} (hm : IsMatching H u v) :
    (Finset.univ.image u ∪ Finset.univ.image v).card = 2 * r := by
  rcases hm with ⟨hu, hv, huv, _⟩
  have hdisj : Disjoint (Finset.univ.image u) (Finset.univ.image v) :=
    Finset.disjoint_left.mpr fun _ hxu hxv ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxu
      obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hxv
      exact huv i j heq.symm
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hu,
    Finset.card_image_of_injective _ hv, Finset.card_fin]
  omega

private lemma isIndepSet_singleton {V : Type*} (H : SimpleGraph V) (x : V) :
    H.IsIndepSet (({x} : Finset V) : Set V) := by
  intro a ha b hb hab _
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
  exact hab (ha.trans hb.symm)

private lemma isIndepSet_pair {V : Type*} [DecidableEq V] {H : SimpleGraph V} {x y : V}
    (h : ¬ H.Adj x y) : H.IsIndepSet (({x, y} : Finset V) : Set V) := by
  intro a ha b hb hab hadj
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [hab rfl, h hadj, h hadj.symm, hab rfl]

private lemma exists_minVertexCover_disjoint_of_isIndepSet {V : Type*} [Finite V]
    {H : SimpleGraph V} {S : Finset V} (hS : H.IsIndepSet (S : Set V)) :
    ∃ C : Finset V, H.IsMinimalVertexCover (C : Set V) ∧
      (∀ s ∈ S, s ∉ C) ∧ (∀ s ∈ S, ∀ w : V, H.Adj s w → w ∈ C) := by
  classical
  have := Fintype.ofFinite V
  let ℱ : Finset (Finset V) := Finset.univ.filter fun J ↦ S ⊆ J ∧ H.IsIndepSet (J : Set V)
  have hS_mem : S ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ S, Finset.Subset.refl S, hS⟩
  obtain ⟨J, hJmem, hJmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨S, hS_mem⟩
  have hJ_prop : S ⊆ J ∧ H.IsIndepSet (J : Set V) := (Finset.mem_filter.mp hJmem).2
  refine ⟨Finset.univ \ J, isMinimalVertexCover_iff_exists_adj_notMem.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    by_contra hnot; push Not at hnot
    have haJ : a ∈ J := by
      by_contra ha; exact hnot.1 (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩))
    have hbJ : b ∈ J := by
      by_contra hb; exact hnot.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩))
    exact hJ_prop.2 haJ hbJ hab.ne hab
  · intro x hxC
    have hxJ : x ∉ J := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hxC)).2
    by_contra hno; push Not at hno
    have hind' : H.IsIndepSet ((insert x J : Finset V) : Set V) := by
      intro a ha b hb hab hadj
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | haJ <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hbJ
      · exact hab rfl
      · exact hno b (fun hbC ↦ (Finset.mem_sdiff.mp (Finset.mem_coe.mp hbC)).2 hbJ) hadj
      · exact hno a (fun haC ↦ (Finset.mem_sdiff.mp (Finset.mem_coe.mp haC)).2 haJ) hadj.symm
      · exact hJ_prop.2 haJ hbJ hab hadj
    have hmem' : insert x J ∈ ℱ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hJ_prop.1.trans (Finset.subset_insert x J), hind'⟩
    have hle := hJmax (insert x J) hmem'
    rw [Finset.card_insert_of_notMem hxJ] at hle; omega
  · exact fun s hs hsC ↦ (Finset.mem_sdiff.mp hsC).2 (hJ_prop.1 hs)
  · exact fun s hs w hsw ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ w, fun hwJ ↦ hJ_prop.2 (hJ_prop.1 hs) hwJ hsw.ne hsw⟩

private lemma exists_max_matching_decomp {V : Type*} [DecidableEq V] [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hiso : ∀ v : V, ∃ w : V, H.Adj v w) :
    ∃ (ν : ℕ) (u v : Fin ν → V),
      IsMatching H u v ∧ (∀ r : ℕ, HasMatchingOfSize H r → r ≤ ν) ∧
      let U := Finset.univ.image u ∪ Finset.univ.image v
      let I := Finset.univ \ U
      Fintype.card V = 2 * ν + I.card ∧ H.IsIndepSet (I : Set V) ∧
      I = Finset.univ.biUnion (fun i : Fin ν ↦ I.filter (H.Adj (u i))) ∧
      ∀ i : Fin ν, ν + (I.filter (H.Adj (u i))).card ≤ tauMax H := by
  let M : Set ℕ := {r : ℕ | HasMatchingOfSize H r}
  have hM0 : 0 ∈ M := ⟨Fin.elim0, Fin.elim0,
    fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hMbdd : BddAbove M := ⟨Fintype.card V, fun r ⟨u, v, hm⟩ ↦ by
    have := card_matching_verts hm ▸ Finset.card_le_univ (Finset.univ.image u ∪ Finset.univ.image v)
    omega⟩
  set ν := sSup M
  have hν_max : ∀ r : ℕ, HasMatchingOfSize H r → r ≤ ν := fun _ hr ↦ le_csSup hMbdd hr
  obtain ⟨u₀, v₀, hu₀, hv₀, huv₀, hadj₀⟩ := Nat.sSup_mem ⟨0, hM0⟩ hMbdd
  let U₀ : Finset V := Finset.univ.image u₀ ∪ Finset.univ.image v₀
  let I₀ : Finset V := Finset.univ \ U₀
  let sw (i : Fin ν) : Bool :=
    decide ((I₀.filter (H.Adj (u₀ i))).card < (I₀.filter (H.Adj (v₀ i))).card)
  let u : Fin ν → V := fun i ↦ if sw i then v₀ i else u₀ i
  let v : Fin ν → V := fun i ↦ if sw i then u₀ i else v₀ i
  have hm : IsMatching H u v := by
    refine ⟨fun i j h ↦ ?_, fun i j h ↦ ?_, fun i j h ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [u] at h; split_ifs at h <;>
        first | exact hv₀ h | exact hu₀ h | exact False.elim (huv₀ _ _ h) |
          exact False.elim (huv₀ _ _ h.symm)
    · dsimp only [v] at h; split_ifs at h <;>
        first | exact hu₀ h | exact hv₀ h | exact False.elim (huv₀ _ _ h) |
          exact False.elim (huv₀ _ _ h.symm)
    · dsimp only [u, v] at h; split_ifs at h with hi hj hj
      · exact huv₀ j i h.symm
      · by_cases hij : i = j
        · subst hij; exact absurd hi hj
        · exact hv₀.ne hij h
      · by_cases hij : i = j
        · subst hij; exact absurd hj hi
        · exact hu₀.ne hij h
      · exact huv₀ i j h
    · dsimp only [u, v]; split_ifs; exacts [(hadj₀ i).symm, hadj₀ i]
  have hU_eq : Finset.univ.image u ∪ Finset.univ.image v = U₀ := by
    ext x; simp only [U₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> dsimp only [u, v] <;> split_ifs <;>
        first | exact Or.inl ⟨i, rfl⟩ | exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact if hs : sw i = true then Or.inr ⟨i, by simp [v, hs]⟩
          else Or.inl ⟨i, by simp [u, hs]⟩
      · exact if hs : sw i = true then Or.inl ⟨i, by simp [u, hs]⟩
          else Or.inr ⟨i, by simp [v, hs]⟩
  set U := Finset.univ.image u ∪ Finset.univ.image v
  set I := Finset.univ \ U
  have hV_split : Fintype.card V = 2 * ν + I.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    change I.card + U.card = (Finset.univ : Finset V).card at h1
    have h2 : U.card = 2 * ν := card_matching_verts hm
    rw [Finset.card_univ] at h1; omega
  have horient : ∀ i : Fin ν, (I.filter (H.Adj (v i))).card ≤ (I.filter (H.Adj (u i))).card := by
    intro i; simp only [I, U, hU_eq, u, v]
    split_ifs with h
    · exact le_of_lt (decide_eq_true_eq.mp h)
    · simp only [sw, decide_eq_true_eq, not_lt] at h; exact h
  have hnu : ∀ w ∈ I, ∀ i, w ≠ u i := fun w hw i heq ↦ (Finset.mem_sdiff.mp hw).2
    (heq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))
  have hnv : ∀ w ∈ I, ∀ i, w ≠ v i := fun w hw i heq ↦ (Finset.mem_sdiff.mp hw).2
    (heq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i)))
  have hI_indep : H.IsIndepSet (I : Set V) := by
    intro w₁ hw₁ w₂ hw₂ _ hadj
    have haug := hm.hasMatching_succ hadj (hnu w₁ hw₁) (hnv w₁ hw₁) (hnu w₂ hw₂) (hnv w₂ hw₂)
    have := hν_max (ν + 1) haug; omega
  have hsub_uv : ∀ i : Fin ν, I.filter (H.Adj (v i)) ⊆ I.filter (H.Adj (u i)) := by
    intro i₀ w₂ hw₂; by_contra hw₂_not
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le (Finset.card_pos.mpr ⟨w₂, hw₂⟩) (horient i₀))
    obtain ⟨hw₁I, hadj1⟩ := Finset.mem_filter.mp hw₁
    obtain ⟨hw₂I, hadj2⟩ := Finset.mem_filter.mp hw₂
    have hm' := hm.update_right i₀ hadj1 (hnu w₁ hw₁I) (fun k _ ↦ hnv w₁ hw₁I k)
    have haug := hm'.hasMatching_succ hadj2.symm (hnu w₂ hw₂I)
      (fun k ↦ by
        rw [Function.update_apply]; split_ifs
        exacts [fun e ↦ hw₂_not (e ▸ hw₁), hnv w₂ hw₂I k])
      (fun k ↦ (hm.2.2.1 k i₀).symm)
      (fun k ↦ by
        rw [Function.update_apply]; split_ifs with hk
        exacts [(hnv w₁ hw₁I i₀).symm, hm.2.1.ne (Ne.symm hk)])
    have := hν_max (ν + 1) haug; omega
  have hI_biUnion : I = Finset.univ.biUnion (fun i : Fin ν ↦ I.filter (H.Adj (u i))) := by
    refine Finset.Subset.antisymm (fun w hw ↦ ?_)
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
    obtain ⟨z, hwz⟩ := hiso w
    have hzU : z ∈ U := by
      by_contra hzn; exact hI_indep hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzn⟩) hwz.ne hwz
    rcases Finset.mem_union.mp hzU with hzu | hzv
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzu
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hw, hwz.symm⟩⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzv
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        hsub_uv i (Finset.mem_filter.mpr ⟨hw, hwz.symm⟩)⟩
  have htau_bound : ∀ i : Fin ν, ν + (I.filter (H.Adj (u i))).card ≤ tauMax H := by
    intro i
    obtain ⟨C, hCmin, _, hCadj⟩ :=
      exists_minVertexCover_disjoint_of_isIndepSet (isIndepSet_singleton H (u i))
    let E : Fin ν → Finset V := fun j ↦ C ∩ ({u j, v j} : Finset V)
    have hE_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin ν))) E := by
      intro j₁ _ j₂ _ hj; change Disjoint (E j₁) (E j₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := (Finset.mem_inter.mp hx1).2; have h2 := (Finset.mem_inter.mp hx2).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
      exacts [hj (hm.1 heq), hm.2.2.1 j₁ j₂ heq, hm.2.2.1 j₂ j₁ heq.symm, hj (hm.2.1 heq)]
    have hE_sub : Finset.univ.biUnion E ⊆ C ∩ U := Finset.biUnion_subset.mpr fun j _ x hx ↦ by
      obtain ⟨hxC, hxp⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
      refine Finset.mem_inter.mpr ⟨hxC, ?_⟩
      rcases hxp with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ j))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ j))
    have hCU : ν ≤ (C ∩ U).card := by
      have h1 : ∑ _j : Fin ν, 1 ≤ ∑ j : Fin ν, (E j).card :=
        Finset.sum_le_sum fun j _ ↦ by
          rcases hCmin.isVertexCover (hm.2.2.2 j) with huj | hvj
          · exact Finset.card_pos.mpr ⟨u j, Finset.mem_inter.mpr
              ⟨Finset.mem_coe.mp huj, Finset.mem_insert_self _ _⟩⟩
          · exact Finset.card_pos.mpr ⟨v j, Finset.mem_inter.mpr
              ⟨Finset.mem_coe.mp hvj, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at h1
      exact h1.trans (Finset.card_biUnion hE_disj ▸ Finset.card_le_card hE_sub)
    have hCI : (I.filter (H.Adj (u i))).card ≤ (C \ U).card := Finset.card_le_card fun w hw ↦ by
      obtain ⟨hwI, hadjw⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_sdiff.mpr ⟨hCadj (u i) (by simp) w hadjw, (Finset.mem_sdiff.mp hwI).2⟩
    exact (Nat.add_le_add hCU hCI).trans
      ((Finset.card_inter_add_card_sdiff C U).symm ▸ card_le_tauMax hCmin)
  exact ⟨ν, u, v, hm, hν_max, hV_split, hI_indep, hI_biUnion, htau_bound⟩

/-- Costa–Haeusler–Laber–Nogueira quadratic bound: for every finite graph `H` without isolated
vertices, `4 * |V| ≤ (tauMax H + 2) ^ 2`. -/
theorem four_mul_card_le_tauMax_add_two_sq {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hiso : ∀ v : V, ∃ w : V, H.Adj v w) :
    4 * Fintype.card V ≤ (tauMax H + 2) ^ 2 := by
  classical
  obtain ⟨ν, u, v, _, _, hVcard, _, hI_bi, htau_b⟩ := exists_max_matching_decomp hiso
  set I := Finset.univ \ (Finset.univ.image u ∪ Finset.univ.image v)
  have hI_le : I.card ≤ ∑ i : Fin ν, (I.filter (H.Adj (u i))).card :=
    (congrArg Finset.card hI_bi).trans_le Finset.card_biUnion_le
  have hsum_le : ν ^ 2 + ∑ i : Fin ν, (I.filter (H.Adj (u i))).card ≤ ν * tauMax H := by
    have h1 : ∑ i : Fin ν, (ν + (I.filter (H.Adj (u i))).card) ≤ ν * tauMax H := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ htau_b i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, ← sq] at h1
    exact h1
  have hquad : (Fintype.card V : ℤ) + (ν : ℤ) ^ 2 ≤ (ν : ℤ) * ((tauMax H : ℤ) + 2) := by
    exact_mod_cast (by nlinarith : Fintype.card V + ν ^ 2 ≤ ν * (tauMax H + 2))
  have hres : 4 * (Fintype.card V : ℤ) ≤ ((tauMax H : ℤ) + 2) ^ 2 := by
    nlinarith [hquad, sq_nonneg (2 * (ν : ℤ) - ((tauMax H : ℤ) + 2))]
  exact_mod_cast hres

/-- Costa–Haeusler–Laber–Nogueira square-root lower bound: for every finite graph `H` without
isolated vertices, `⌈2 * √|V| - 2⌉₊ ≤ tauMax H`. -/
theorem ceil_two_mul_sqrt_sub_two_le_tauMax {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hiso : ∀ v : V, ∃ w : V, H.Adj v w) :
    ⌈2 * Real.sqrt (Fintype.card V : ℝ) - 2⌉₊ ≤ tauMax H :=
  nat_ceil_two_mul_sqrt_sub_two_le_iff.mpr (four_mul_card_le_tauMax_add_two_sq hiso)

end CHLNBound

/-! ### 3. Corona-clique cover invariant and extremal uniqueness on squares -/

section CoronaExtremal

/-- For `2 ≤ m`, `(⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin p))` has no isolated
vertices. -/
theorem hasNoIsolated_corona_top_bot {m p : ℕ} (hm : 2 ≤ m) :
    ∀ v : Fin m ⊕ (Fin m × Fin p),
      ∃ w, ((⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin p))).Adj v w := by
  rintro (i | ⟨i, _⟩)
  · by_cases hi : i.val = 0
    · refine ⟨.inl ⟨1, by omega⟩, SimpleGraph.corona_adj_inl_inl.mpr ?_⟩
      intro h; have := congrArg Fin.val h; simp only at this; omega
    · refine ⟨.inl ⟨0, by omega⟩, SimpleGraph.corona_adj_inl_inl.mpr ?_⟩
      intro h; have := congrArg Fin.val h; simp only at this; omega
  · exact ⟨.inl i, by simp⟩

private def coronaStarCover (m p : ℕ) (k : Fin m) : Finset (Fin m ⊕ (Fin m × Fin p)) :=
  (Finset.univ.erase k).image Sum.inl ∪
    (Finset.univ : Finset (Fin p)).image fun q ↦ Sum.inr (k, q)

private lemma mem_coronaStarCover_inl {m p : ℕ} {k i : Fin m} :
    Sum.inl i ∈ coronaStarCover m p k ↔ i ≠ k := by
  simp [coronaStarCover]

private lemma mem_coronaStarCover_inr {m p : ℕ} {k i : Fin m} {q : Fin p} :
    Sum.inr (i, q) ∈ coronaStarCover m p k ↔ i = k := by
  simp [coronaStarCover, eq_comm]

private lemma card_coronaStarCover (m p : ℕ) (k : Fin m) :
    (coronaStarCover m p k).card = m - 1 + p := by
  have hdisj : Disjoint ((Finset.univ.erase k).image Sum.inl)
      ((Finset.univ : Finset (Fin p)).image fun q ↦ Sum.inr (k, q)) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
      cases heq
  rw [coronaStarCover, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2),
    Finset.card_fin]

/-- For `1 ≤ m` and `m - 1 ≤ p`,
`tauMax ((⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin p))) = m - 1 + p`. -/
theorem tauMax_corona_top_bot {m p : ℕ} (hm : 1 ≤ m) (hp : m - 1 ≤ p) :
    tauMax ((⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin p))) = m - 1 + p := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hnot₀ : (.inl i₀ : Fin m ⊕ (Fin m × Fin p)) ∉ (coronaStarCover m p i₀ : Set _) := by
    simp [mem_coronaStarCover_inl]
  have hmin₀ : ((⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin p))).IsMinimalVertexCover
      (coronaStarCover m p i₀ : Set _) := by
    rw [isMinimalVertexCover_iff_exists_adj_notMem]
    refine ⟨fun x y hxy ↦ ?_, fun v hv ↦ ⟨.inl i₀, hnot₀, ?_⟩⟩
    · rcases x with i | ⟨i, q₁⟩ <;> rcases y with j | ⟨j, q₂⟩
      · have hij : i ≠ j := SimpleGraph.corona_adj_inl_inl.mp hxy
        exact if hi : i = i₀ then Or.inr (Finset.mem_coe.mpr
          (mem_coronaStarCover_inl.mpr (hi ▸ hij.symm)))
          else Or.inl (Finset.mem_coe.mpr (mem_coronaStarCover_inl.mpr hi))
      · have hij : i = j := SimpleGraph.corona_adj_inl_inr.mp hxy
        exact if hi : i = i₀ then Or.inr (Finset.mem_coe.mpr
          (mem_coronaStarCover_inr.mpr (hij ▸ hi)))
          else Or.inl (Finset.mem_coe.mpr (mem_coronaStarCover_inl.mpr hi))
      · have hij : i = j := SimpleGraph.corona_adj_inr_inl.mp hxy
        exact if hi : i = i₀ then Or.inl (Finset.mem_coe.mpr (mem_coronaStarCover_inr.mpr hi))
          else Or.inr (Finset.mem_coe.mpr (mem_coronaStarCover_inl.mpr (hij ▸ hi)))
      · exact False.elim (SimpleGraph.corona_adj_inr_inr.mp hxy).2
    · rcases v with i | ⟨i, q⟩
      · exact SimpleGraph.corona_adj_inl_inl.mpr (mem_coronaStarCover_inl.mp (Finset.mem_coe.mp hv))
      · exact SimpleGraph.corona_adj_inr_inl.mpr (mem_coronaStarCover_inr.mp (Finset.mem_coe.mp hv))
  refine le_antisymm (tauMax_le_iff.mpr fun C hC ↦ ?_)
    (by rw [← card_coronaStarCover m p i₀]; exact card_le_tauMax hmin₀)
  obtain ⟨hCvc, hCext⟩ := isMinimalVertexCover_iff_exists_adj_notMem.mp hC
  have hleaf : ∀ (i : Fin m) (q : Fin p), Sum.inr (i, q) ∈ C → Sum.inl i ∉ C := by
    intro i q hmem hinl
    obtain ⟨u, huC, hadju⟩ := hCext _ (Finset.mem_coe.mpr hmem)
    rcases u with j | ⟨j, q'⟩
    · have hij : i = j := SimpleGraph.corona_adj_inr_inl.mp hadju
      exact huC (Finset.mem_coe.mpr (hij ▸ hinl))
    · exact (SimpleGraph.corona_adj_inr_inr.mp hadju).2
  by_cases hall : ∀ i : Fin m, Sum.inl i ∈ C
  · have hsub : C ⊆ (Finset.univ : Finset (Fin m)).image Sum.inl := by
      rintro (i | ⟨i, q⟩) hx
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · exact False.elim (hleaf i q hx (hall i))
    have hle : C.card ≤ m := (Finset.card_le_card hsub).trans
      (by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin])
    rcases eq_or_lt_of_le hm with rfl | hm2
    · obtain ⟨u, _, hadju⟩ := hCext (.inl i₀) (Finset.mem_coe.mpr (hall i₀))
      rcases u with j | ⟨j, q⟩
      · exact False.elim (SimpleGraph.corona_adj_inl_inl.mp hadju (Subsingleton.elim i₀ j))
      · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero fun hp0 ↦ by subst hp0; exact q.elim0
        omega
    · exact hle.trans ((by omega : m ≤ m - 1 + (m - 1)).trans (Nat.add_le_add_left hp (m - 1)))
  · push Not at hall
    obtain ⟨k, hk_not⟩ := hall
    have hsub : C ⊆ coronaStarCover m p k := by
      rintro (i | ⟨i, q⟩) hx
      · exact mem_coronaStarCover_inl.mpr fun heq ↦ hk_not (heq ▸ hx)
      · refine mem_coronaStarCover_inr.mpr (by_contra fun hik ↦ ?_)
        rcases hCvc (SimpleGraph.corona_adj_inl_inl.mpr hik) with hi | hk
        · exact hleaf i q hx (Finset.mem_coe.mp hi)
        · exact hk_not (Finset.mem_coe.mp hk)
    exact (Finset.card_le_card hsub).trans (card_coronaStarCover m p k).le

private lemma disjoint_of_card_biUnion_eq_sum {α β : Type*} [DecidableEq β]
    {s : Finset α} {f : α → Finset β} (h : (s.biUnion f).card = ∑ i ∈ s, (f i).card) :
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j) := by
  classical
  intro i hi j hj hij
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hsub : f i ∪ (s.erase i).biUnion f = s.biUnion f := by
    ext y; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase]
    exact ⟨fun hy ↦ hy.elim (fun h ↦ ⟨i, hi, h⟩) (fun ⟨k, ⟨_, hk⟩, h⟩ ↦ ⟨k, hk, h⟩),
      fun ⟨k, hk, hy⟩ ↦ if hki : k = i then Or.inl (hki ▸ hy) else Or.inr ⟨k, ⟨hki, hk⟩, hy⟩⟩
  have hinter : 1 ≤ (f i ∩ (s.erase i).biUnion f).card := Finset.card_pos.mpr
    ⟨x, Finset.mem_inter.mpr ⟨hxi, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hj⟩, hxj⟩⟩⟩
  have hunion := Finset.card_union_add_card_inter (f i) ((s.erase i).biUnion f)
  have herase : ((s.erase i).biUnion f).card ≤ ∑ k ∈ s.erase i, (f k).card :=
    Finset.card_biUnion_le
  have hsum := Finset.add_sum_erase s (fun k ↦ (f k).card) hi
  rw [hsub, h] at hunion; omega

private lemma sum_card_inter_le_card {V : Type*} [DecidableEq V] {m : ℕ}
    {B : Fin m → Finset V} (hB : ∀ i j : Fin m, i ≠ j → Disjoint (B i) (B j)) (C : Finset V) :
    ∑ k : Fin m, (C ∩ B k).card ≤ C.card := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦
    (hB i j hij).mono Finset.inter_subset_right Finset.inter_subset_right)]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)

private lemma le_sum_of_two_ne {m : ℕ} {f : Fin m → ℕ} {i j : Fin m} (hij : i ≠ j)
    {a b : ℕ} (hi : a ≤ f i) (hj : b ≤ f j)
    (hrest : ∀ k : Fin m, k ≠ i → k ≠ j → 1 ≤ f k) :
    a + b + (m - 2) ≤ ∑ k : Fin m, f k := by
  have hj_mem : j ∈ (Finset.univ : Finset (Fin m)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin m)) f (Finset.mem_univ i),
    ← Finset.add_sum_erase ((Finset.univ : Finset (Fin m)).erase i) f hj_mem]
  have hrest_le : m - 2 ≤ ∑ k ∈ ((Finset.univ : Finset (Fin m)).erase i).erase j, f k := by
    have hcard : (((Finset.univ : Finset (Fin m)).erase i).erase j).card = m - 2 := by
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin]
      omega
    have hnsmul := Finset.card_nsmul_le_sum (((Finset.univ : Finset (Fin m)).erase i).erase j)
      f 1 fun k hk ↦ by
        obtain ⟨hkj, hki⟩ := Finset.mem_erase.mp hk
        exact hrest k (Finset.mem_erase.mp hki).1 hkj
    rw [smul_eq_mul, mul_one, hcard] at hnsmul
    exact hnsmul
  omega

/-- Extremal uniqueness on perfect squares: for `3 ≤ m`, every graph `H` on `m ^ 2` vertices
without isolated vertices satisfying `tauMax H = 2 * m - 2` is isomorphic to
`(⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin (m - 1)))`. -/
theorem iso_corona_top_bot_of_tauMax_eq_two_mul_sub_two {V : Type*} [Fintype V]
    {H : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m) (hcard : Fintype.card V = m ^ 2)
    (hiso : ∀ v : V, ∃ w : V, H.Adj v w) (htau : tauMax H = 2 * m - 2) :
    Nonempty (((⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin (m - 1)))) ≃g H) := by
  classical
  obtain ⟨ν, u₀, v₀, hm₀, hν_max, hV_split, _, hI₀_biUnion, htau₀⟩ :=
    exists_max_matching_decomp hiso
  set U₀ := Finset.univ.image u₀ ∪ Finset.univ.image v₀
  set I₀ := Finset.univ \ U₀
  have hI₀_le : I₀.card ≤ ∑ i : Fin ν, (I₀.filter (H.Adj (u₀ i))).card :=
    (congrArg Finset.card hI₀_biUnion).trans_le Finset.card_biUnion_le
  have hsum₀_le : ν ^ 2 + ∑ i : Fin ν, (I₀.filter (H.Adj (u₀ i))).card ≤ ν * (2 * m - 2) := by
    have h1 : ∑ i : Fin ν, (ν + (I₀.filter (H.Adj (u₀ i))).card) ≤ ν * (2 * m - 2) := by
      simpa [htau] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ htau₀ i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, ← sq] at h1
    exact h1
  have hm_eq : m = ν := by
    have h2m : ν * (2 * m - 2) + 2 * ν = ν * (2 * m) := by
      zify [(by omega : 2 ≤ 2 * m)]; ring
    have hquad_nat : m ^ 2 + ν ^ 2 ≤ ν * (2 * m) := by
      rw [hcard] at hV_split; omega
    have hquad_int : (m : ℤ) ^ 2 + (ν : ℤ) ^ 2 ≤ (ν : ℤ) * (2 * (m : ℤ)) := by
      exact_mod_cast hquad_nat
    have heqZ : (m : ℤ) = (ν : ℤ) := by nlinarith [sq_nonneg ((m : ℤ) - (ν : ℤ)), hquad_int]
    exact_mod_cast heqZ
  subst hm_eq
  rw [hcard] at hV_split
  let L : Fin m → Finset V := fun i ↦ I₀.filter (H.Adj (u₀ i))
  have hsum_L_eq : ∑ i : Fin m, (L i).card = m * (m - 2) := by
    have h1 : m * (m - 2) = m ^ 2 - 2 * m := by
      zify [(by omega : 2 ≤ m), (by nlinarith : 2 * m ≤ m ^ 2)]; ring
    have h2 : m * (2 * m - 2) = 2 * m ^ 2 - 2 * m := by
      zify [(by omega : 2 ≤ 2 * m), (by nlinarith : 2 * m ≤ 2 * m ^ 2)]; ring
    change m ^ 2 + ∑ i : Fin m, (L i).card ≤ m * (2 * m - 2) at hsum₀_le
    change I₀.card ≤ ∑ i : Fin m, (L i).card at hI₀_le
    omega
  have hL_card : ∀ i : Fin m, (L i).card = m - 2 := by
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin m)), (L i).card ≤ m - 2 := fun i _ ↦ by
      have := htau₀ i; rw [htau] at this; change m + (L i).card ≤ 2 * m - 2 at this; omega
    have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (hsum_L_eq.trans (by simp))
    exact fun i ↦ heq i (Finset.mem_univ i)
  have hL_disj : ∀ i j : Fin m, i ≠ j → Disjoint (L i) (L j) := by
    have hbi : (Finset.univ.biUnion L).card = ∑ i : Fin m, (L i).card := by
      rw [← hI₀_biUnion, hsum_L_eq]
      have h1 : m * (m - 2) = m ^ 2 - 2 * m := by
        zify [(by omega : 2 ≤ m), (by nlinarith : 2 * m ≤ m ^ 2)]; ring
      omega
    exact fun i j hij ↦ disjoint_of_card_biUnion_eq_sum hbi i (Finset.mem_univ i)
      j (Finset.mem_univ j) hij
  let P : Fin m → Finset V := fun i ↦ insert (v₀ i) (L i)
  let B : Fin m → Finset V := fun i ↦ insert (u₀ i) (P i)
  have hv_not_L : ∀ i j : Fin m, v₀ i ∉ L j := fun i _ h ↦ (Finset.mem_sdiff.mp
    (Finset.mem_filter.mp h).1).2
      (Finset.mem_union_right _ (Finset.mem_image_of_mem v₀ (Finset.mem_univ i)))
  have hu_not_L : ∀ i j : Fin m, u₀ i ∉ L j := fun i _ h ↦ (Finset.mem_sdiff.mp
    (Finset.mem_filter.mp h).1).2
      (Finset.mem_union_left _ (Finset.mem_image_of_mem u₀ (Finset.mem_univ i)))
  have hu_not_P : ∀ i j : Fin m, u₀ i ∉ P j := fun i j h ↦
    (Finset.mem_insert.mp h).elim (hm₀.2.2.1 i j) (hu_not_L i j)
  have hP_card : ∀ i : Fin m, (P i).card = m - 1 := fun i ↦ by
    rw [Finset.card_insert_of_notMem (hv_not_L i i), hL_card i]; omega
  have hP_adj : ∀ i : Fin m, ∀ z ∈ P i, H.Adj (u₀ i) z := fun i _ hz ↦
    (Finset.mem_insert.mp hz).elim (fun e ↦ e ▸ hm₀.2.2.2 i) (fun h ↦ (Finset.mem_filter.mp h).2)
  have hP_disj : ∀ i j : Fin m, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro z hzi hzj
    rcases Finset.mem_insert.mp hzi with rfl | h1 <;>
      rcases Finset.mem_insert.mp hzj with heq | h2
    exacts [hij (hm₀.2.1 heq), hv_not_L i j h2, hv_not_L j i (heq ▸ h1),
      Finset.disjoint_left.mp (hL_disj i j hij) h1 h2]
  have hB_disj : ∀ i j : Fin m, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro z hzi hzj
    rcases Finset.mem_insert.mp hzi with rfl | h1 <;>
      rcases Finset.mem_insert.mp hzj with heq | h2
    exacts [hij (hm₀.1 heq), hu_not_P i j h2, hu_not_P j i (heq ▸ h1),
      Finset.disjoint_left.mp (hP_disj i j hij) h1 h2]
  have hrest_one : ∀ {C : Finset V}, H.IsVertexCover (C : Set V) →
      ∀ k : Fin m, 1 ≤ (C ∩ B k).card := fun hCvc k ↦ by
    rcases hCvc (hm₀.2.2.2 k) with huk | hvk
    · exact Finset.card_pos.mpr ⟨u₀ k, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp huk, by simp [B]⟩⟩
    · exact Finset.card_pos.mpr
        ⟨v₀ k, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hvk, by simp [B, P]⟩⟩
  have stepA : ∀ i j : Fin m, i ≠ j → ∀ z₁ ∈ P i, ∀ z₂ ∈ P j, ¬ H.Adj z₁ z₂ := by
    intro i j hij z₁ hz₁ z₂ hz₂ hadj
    obtain ⟨z₁', hz₁'⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hz₁, hP_card i]; omega : 0 < ((P i).erase z₁).card)
    obtain ⟨z₂', hz₂'⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hz₂, hP_card j]; omega : 0 < ((P j).erase z₂).card)
    obtain ⟨hz₁'_ne, hz₁'P⟩ := Finset.mem_erase.mp hz₁'
    obtain ⟨hz₂'_ne, hz₂'P⟩ := Finset.mem_erase.mp hz₂'
    have hm1 := hm₀.update_right i (hP_adj i z₁' hz₁'P) (fun k e ↦ hu_not_P k i (e ▸ hz₁'P))
      (fun k hk e ↦ Finset.disjoint_left.mp (hP_disj i k hk.symm) hz₁'P
        (e ▸ Finset.mem_insert_self _ _))
    have hm2 := hm1.update_right j (hP_adj j z₂' hz₂'P) (fun k e ↦ hu_not_P k j (e ▸ hz₂'P))
      (fun k hk e ↦ by
        rw [Function.update_apply] at e; split_ifs at e with hki
        · exact Finset.disjoint_left.mp (hP_disj j i hij.symm) hz₂'P (e ▸ hz₁'P)
        · exact Finset.disjoint_left.mp (hP_disj j k hk.symm) hz₂'P
            (e ▸ Finset.mem_insert_self _ _))
    have hmem2 : ∀ k, Function.update (Function.update v₀ i z₁') j z₂' k ∈ P k := fun k ↦ by
      rw [Function.update_apply, Function.update_apply]; split_ifs with hkj hki
      exacts [hkj ▸ hz₂'P, hki ▸ hz₁'P, Finset.mem_insert_self _ _]
    have haug := hm2.hasMatching_succ hadj (fun k e ↦ hu_not_P k i (e ▸ hz₁))
      (fun k e ↦ by
        by_cases hki : k = i
        · subst hki; rw [Function.update_of_ne hij, Function.update_self] at e
          exact hz₁'_ne e.symm
        · exact Finset.disjoint_left.mp (hP_disj i k (Ne.symm hki)) hz₁ (e ▸ hmem2 k))
      (fun k e ↦ hu_not_P k j (e ▸ hz₂))
      (fun k e ↦ by
        by_cases hkj : k = j
        · subst hkj; rw [Function.update_self] at e; exact hz₂'_ne e.symm
        · exact Finset.disjoint_left.mp (hP_disj j k (Ne.symm hkj)) hz₂ (e ▸ hmem2 k))
    have := hν_max (m + 1) haug; omega
  have stepB : ∀ i j : Fin m, i ≠ j → ∀ z ∈ P i, ¬ H.Adj (u₀ j) z := by
    intro i j hij z hz hadj
    obtain ⟨C, hCmin, _, hCadj⟩ :=
      exists_minVertexCover_disjoint_of_isIndepSet (isIndepSet_singleton H (u₀ j))
    have hj_c : m - 1 ≤ (C ∩ B j).card := hP_card j ▸ Finset.card_le_card fun w hw ↦
      Finset.mem_inter.mpr ⟨hCadj (u₀ j) (by simp) w (hP_adj j w hw), Finset.mem_insert_of_mem hw⟩
    obtain ⟨z', hz'⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hz, hP_card i]; omega : 0 < ((P i).erase z).card)
    obtain ⟨hz'_ne, hz'P⟩ := Finset.mem_erase.mp hz'
    have hzC : z ∈ C := hCadj (u₀ j) (by simp) z hadj
    have hi_c : 2 ≤ (C ∩ B i).card := by
      rcases hCmin.isVertexCover (hP_adj i z' hz'P) with hui | hz'C
      · refine (Finset.card_pair (fun e : u₀ i = z ↦ hu_not_P i i (e ▸ hz))).symm ▸
          Finset.card_le_card fun x hx ↦ ?_
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hui, Finset.mem_insert_self _ _⟩
        · exact (Finset.mem_singleton.mp hx1) ▸
            Finset.mem_inter.mpr ⟨hzC, Finset.mem_insert_of_mem hz⟩
      · refine (Finset.card_pair hz'_ne).symm ▸ Finset.card_le_card fun x hx ↦ ?_
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hz'C, Finset.mem_insert_of_mem hz'P⟩
        · exact (Finset.mem_singleton.mp hx1) ▸
            Finset.mem_inter.mpr ⟨hzC, Finset.mem_insert_of_mem hz⟩
    have hlo := le_sum_of_two_ne hij hi_c hj_c fun k _ _ ↦ hrest_one hCmin.isVertexCover k
    have hhi := (sum_card_inter_le_card hB_disj C).trans (htau ▸ card_le_tauMax hCmin)
    omega
  have stepC : ∀ i : Fin m, ∀ z₁ ∈ P i, ∀ z₂ ∈ P i, ¬ H.Adj z₁ z₂ := by
    intro i z₁ hz₁ z₂ hz₂ hadj
    obtain ⟨j, hij⟩ : ∃ j : Fin m, i ≠ j :=
      if hi0 : i.val = 0 then ⟨⟨1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; simp only at this; omega⟩
      else ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h)⟩
    obtain ⟨C, hCmin, _, hCadj⟩ :=
      exists_minVertexCover_disjoint_of_isIndepSet (isIndepSet_pair (stepB i j hij z₁ hz₁))
    have hj_c : m - 1 ≤ (C ∩ B j).card := hP_card j ▸ Finset.card_le_card fun w hw ↦
      Finset.mem_inter.mpr ⟨hCadj (u₀ j) (by simp) w (hP_adj j w hw), Finset.mem_insert_of_mem hw⟩
    have hi_c : 2 ≤ (C ∩ B i).card := by
      refine (Finset.card_pair (fun e : u₀ i = z₂ ↦ hu_not_P i i (e ▸ hz₂))).symm ▸
        Finset.card_le_card fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.mem_inter.mpr ⟨hCadj z₁ (by simp) (u₀ i) (hP_adj i z₁ hz₁).symm,
          Finset.mem_insert_self _ _⟩
      · exact (Finset.mem_singleton.mp hx1) ▸ Finset.mem_inter.mpr
          ⟨hCadj z₁ (by simp) z₂ hadj, Finset.mem_insert_of_mem hz₂⟩
    have hlo := le_sum_of_two_ne hij hi_c hj_c fun k _ _ ↦ hrest_one hCmin.isVertexCover k
    have hhi := (sum_card_inter_le_card hB_disj C).trans (htau ▸ card_le_tauMax hCmin)
    omega
  have stepD : ∀ i j : Fin m, i ≠ j → H.Adj (u₀ i) (u₀ j) := by
    intro i j hij; by_contra hnadj
    obtain ⟨C, hCmin, _, hCadj⟩ :=
      exists_minVertexCover_disjoint_of_isIndepSet (isIndepSet_pair hnadj)
    have hi_c : m - 1 ≤ (C ∩ B i).card := hP_card i ▸ Finset.card_le_card fun w hw ↦
      Finset.mem_inter.mpr ⟨hCadj (u₀ i) (by simp) w (hP_adj i w hw), Finset.mem_insert_of_mem hw⟩
    have hj_c : m - 1 ≤ (C ∩ B j).card := hP_card j ▸ Finset.card_le_card fun w hw ↦
      Finset.mem_inter.mpr ⟨hCadj (u₀ j) (by simp) w (hP_adj j w hw), Finset.mem_insert_of_mem hw⟩
    have hlo := le_sum_of_two_ne hij hi_c hj_c fun k _ _ ↦ hrest_one hCmin.isVertexCover k
    have hhi := (sum_card_inter_le_card hB_disj C).trans (htau ▸ card_le_tauMax hCmin)
    omega
  let eP : ∀ i : Fin m, Fin (m - 1) ≃ P i := fun i ↦
    (Fintype.equivFinOfCardEq (by simp [hP_card i])).symm
  let f : Fin m ⊕ (Fin m × Fin (m - 1)) → V := fun
    | .inl i => u₀ i
    | .inr (i, q) => (eP i q).1
  have hf_inj : Function.Injective f := by
    rintro (i | ⟨i, q₁⟩) (j | ⟨j, q₂⟩) heq
    · exact congrArg Sum.inl (hm₀.1 heq)
    · dsimp only [f] at heq; exact False.elim (hu_not_P i j (heq ▸ (eP j q₂).2))
    · dsimp only [f] at heq; exact False.elim (hu_not_P j i (heq.symm ▸ (eP i q₁).2))
    · dsimp only [f] at heq
      have hij : i = j := by_contra fun hne ↦
        Finset.disjoint_left.mp (hP_disj i j hne) (eP i q₁).2 (heq ▸ (eP j q₂).2)
      subst hij
      rw [(eP i).injective (Subtype.ext heq)]
  have hf_card : Fintype.card (Fin m ⊕ (Fin m × Fin (m - 1))) = Fintype.card V := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard]
    zify [(by omega : 1 ≤ m)]; ring
  refine ⟨{ toEquiv := Equiv.ofBijective f
              ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hf_card⟩)
            map_rel_iff' := fun {x y} ↦ ?_ }⟩
  change H.Adj (f x) (f y) ↔
    ((⊤ : SimpleGraph (Fin m)).corona (⊥ : SimpleGraph (Fin (m - 1)))).Adj x y
  rcases x with i | ⟨i, q₁⟩ <;> rcases y with j | ⟨j, q₂⟩
  · simp only [f, SimpleGraph.corona_adj_inl_inl, SimpleGraph.top_adj]
    exact ⟨fun hadj hij ↦ H.loopless.irrefl _ (hij ▸ hadj), stepD i j⟩
  · simp only [f, SimpleGraph.corona_adj_inl_inr]
    exact ⟨fun hadj ↦ by_contra fun hij ↦ stepB j i (Ne.symm hij) _ (eP j q₂).2 hadj,
      fun h ↦ h ▸ hP_adj j _ (eP j q₂).2⟩
  · simp only [f, SimpleGraph.corona_adj_inr_inl]
    exact ⟨fun hadj ↦ by_contra fun hij ↦ stepB i j hij _ (eP i q₁).2 hadj.symm,
      fun h ↦ h ▸ (hP_adj i _ (eP i q₁).2).symm⟩
  · simp only [f, SimpleGraph.corona_adj_inr_inr, SimpleGraph.bot_adj, and_false, iff_false]
    intro hadj
    by_cases hij : i = j
    · subst hij; exact stepC i _ (eP i q₁).2 _ (eP i q₂).2 hadj
    · exact stepA i j hij _ (eP i q₁).2 _ (eP j q₂).2 hadj

end CoronaExtremal

/-! ### 4. Properties of `gammaGraph` and vertex connectivity of its complement -/

section GammaGraph

private lemma card_filter_val_Ico {n a b : ℕ} (hb : b ≤ n) :
    (Finset.univ.filter fun u : Fin n ↦ a ≤ u.val ∧ u.val < b).card = b - a := by
  let emb : Fin (b - a) ↪ Fin n := ⟨fun q ↦ ⟨a + q.val, by omega⟩,
    fun x y h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
  have heq : (Finset.univ.filter fun u : Fin n ↦ a ≤ u.val ∧ u.val < b) =
      Finset.univ.map emb := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨u.val - a, by omega⟩,
      Fin.ext (by change a + (u.val - a) = u.val; omega)⟩, ?_⟩
    rintro ⟨q, rfl⟩
    change a ≤ a + q.val ∧ a + q.val < b; omega
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma gammaLeafHub_eq (n j u : ℕ) :
    gammaLeafHub n j u =
      if u < 2 * gammaHubCount n j then u - gammaHubCount n j
      else if u < 2 * gammaHubCount n j + (j + 1 - gammaHubCount n j) - 1 then 0
      else 1 + (u - (2 * gammaHubCount n j + (j + 1 - gammaHubCount n j) - 1)) /
        max 1 (j + 1 - gammaHubCount n j - 1) := by
  rw [gammaLeafHub_def]

private lemma gammaHubCount_bounds {n j : ℕ} (hn : 2 ≤ n)
    (hj_lo : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ j) (hj_hi : j ≤ n - 1) :
    1 ≤ gammaHubCount n j ∧ gammaHubCount n j ≤ j ∧ gammaHubCount n j < n ∧
      gammaHubCount n j + j ≤ n := by
  have h4n := nat_ceil_two_mul_sqrt_sub_two_le_iff.mp hj_lo
  have hj1 : 1 ≤ j := by nlinarith
  rw [gammaHubCount_def]; split_ifs with hjeq
  · omega
  · have hj2 : 2 ≤ j := by nlinarith [(by omega : j + 2 ≤ n)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private lemma gammaHubCount_lt_pred_bounds {n j : ℕ}
    (hj_lo : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ j) (hj_lt : j < n - 1) :
    2 ≤ gammaHubCount n j ∧ 2 * gammaHubCount n j ≤ j + 2 ∧ 2 * gammaHubCount n j ≤ n ∧
      n ≤ gammaHubCount n j * (j + 2 - gammaHubCount n j) := by
  have h4n := nat_ceil_two_mul_sqrt_sub_two_le_iff.mp hj_lo
  have hj2 : 2 ≤ j := by nlinarith [(by omega : j + 2 ≤ n)]
  have hr_eq : gammaHubCount n j = min ((j + 2) / 2) (n - j) := by
    rw [gammaHubCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  set r := gammaHubCount n j
  have hr2 : 2 ≤ r := by rw [hr_eq]; omega
  have h2r_j : 2 * r ≤ j + 2 := by rw [hr_eq]; omega
  refine ⟨hr2, h2r_j, by omega, ?_⟩
  by_cases hmin : (j + 2) / 2 ≤ n - j
  · have hr_div : r = (j + 2) / 2 := by rw [hr_eq, min_eq_left hmin]
    rcases Nat.even_or_odd (j + 2) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hrk : r = k := by omega
      rw [hrk, show j + 2 - k = k by omega]; nlinarith
    · have hrk : r = k := by omega
      rw [hrk, show j + 2 - k = k + 1 by omega]
      have hsq : (j + 2) ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
      omega
  · have hr_sub : r = n - j := by rw [hr_eq, min_eq_right (le_of_not_ge hmin)]
    have hprod : r + j + (r - 1) * (j - r) = r * (j + 2 - r) := by
      zify [(by omega : 1 ≤ r), (by omega : r ≤ j), (by omega : r ≤ j + 2)]; ring
    omega

private lemma gammaLeafHub_lt_hubCount {n j u : ℕ} (hn : 2 ≤ n)
    (hj_lo : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ j) (hj_hi : j ≤ n - 1)
    (hu_lo : gammaHubCount n j ≤ u) (hu_hi : u < n) :
    gammaLeafHub n j u < gammaHubCount n j := by
  have h4n := nat_ceil_two_mul_sqrt_sub_two_le_iff.mp hj_lo
  rw [gammaLeafHub_eq]
  by_cases hjeq : j = n - 1
  · have hr1 : gammaHubCount n j = 1 := by simp [gammaHubCount_def, hjeq]
    rw [hr1] at hu_lo ⊢; split_ifs <;> omega
  · obtain ⟨hr2, h2r_j, _, hn_prod⟩ := gammaHubCount_lt_pred_bounds hj_lo (by omega)
    set r := gammaHubCount n j
    split_ifs with h1 h2
    · omega
    · omega
    · have hP2 : 2 ≤ j + 1 - r := by
        by_contra hle; have hj2 : j = 2 := by omega
        subst hj2; nlinarith [(by omega : 2 * r < n)]
      rw [show max 1 (j + 1 - r - 1) = j - r by omega]
      have hdiv : (u - (2 * r + (j + 1 - r) - 1)) / (j - r) < r - 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have hid : 2 * r + (j + 1 - r) - 1 + (r - 1) * (j - r) = r * (j + 2 - r) := by
          zify [(by omega : 1 ≤ r), (by omega : r ≤ j), (by omega : r ≤ j + 1),
            (by omega : r ≤ j + 2), (by omega : 1 ≤ 2 * r + (j + 1 - r))]; ring
        omega
      omega

private def gammaLeaves (n j i : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ gammaHubCount n j ≤ u.val ∧ gammaLeafHub n j u.val = i

private lemma gammaLeaves_zero_card {n j : ℕ} (hn : 2 ≤ n)
    (hj_lo : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ j) (hj_hi : j ≤ n - 1) :
    (gammaLeaves n j 0).card = j + 1 - gammaHubCount n j := by
  obtain ⟨hr1, hrj, hrn, hrjn⟩ := gammaHubCount_bounds hn hj_lo hj_hi
  by_cases hjeq : j = n - 1
  · have hr_one : gammaHubCount n j = 1 := by simp [gammaHubCount_def, hjeq]
    have heq_set : gammaLeaves n j 0 = Finset.univ.erase ⟨0, by omega⟩ := by
      ext u; simp only [gammaLeaves, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        true_and, and_true]
      rw [gammaLeafHub_eq, hr_one]
      have hu_lt := u.2
      refine ⟨fun ⟨h1, _⟩ h0 ↦ by have := congrArg Fin.val h0; dsimp only at this; omega,
        fun hne ↦ ?_⟩
      have hpos : 1 ≤ u.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      split_ifs with h1 h2
      · omega
      · omega
      · omega
    rw [heq_set, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, hr_one, hjeq]
    omega
  · obtain ⟨hr2, h2r_j, h2r_n, _⟩ := gammaHubCount_lt_pred_bounds hj_lo (by omega)
    set r := gammaHubCount n j
    let S₁ : Finset (Fin n) := {⟨r, hrn⟩}
    let S₂ : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ 2 * r ≤ u.val ∧ u.val < r + j
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
      rw [Finset.mem_singleton] at hu1; subst hu1
      have h2 := (Finset.mem_filter.mp hu2).2
      change 2 * r ≤ r ∧ r < r + j at h2; omega
    have heq_set : gammaLeaves n j 0 = S₁ ∪ S₂ := by
      ext u; simp only [gammaLeaves, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_singleton, Fin.ext_iff]
      change (r ≤ u.val ∧ gammaLeafHub n j u.val = 0) ↔ u.val = r ∨ 2 * r ≤ u.val ∧ u.val < r + j
      rw [gammaLeafHub_eq]
      change (r ≤ u.val ∧ (if u.val < 2 * r then u.val - r
        else if u.val < 2 * r + (j + 1 - r) - 1 then 0
        else 1 + (u.val - (2 * r + (j + 1 - r) - 1)) / max 1 (j + 1 - r - 1)) = 0) ↔
        u.val = r ∨ 2 * r ≤ u.val ∧ u.val < r + j
      rw [show 2 * r + (j + 1 - r) - 1 = r + j by omega]
      split_ifs with h1 h2
      · omega
      · omega
      · refine ⟨fun ⟨_, h0⟩ ↦ (nomatch (Nat.add_eq_zero_iff.mp h0).1), fun h ↦ by omega⟩
    rw [heq_set, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
      card_filter_val_Ico hrjn]
    omega

private lemma gammaLeaves_card_le {n j i : ℕ} (hn : 2 ≤ n)
    (hj_lo : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ j) (hj_hi : j ≤ n - 1)
    (hi : i < gammaHubCount n j) :
    (gammaLeaves n j i).card ≤ j + 1 - gammaHubCount n j := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · exact (gammaLeaves_zero_card hn hj_lo hj_hi).le
  · have hjeq : j ≠ n - 1 := fun h ↦ by
      subst h; rw [gammaHubCount_def] at hi; split_ifs at hi <;> omega
    obtain ⟨hr2, h2r_j, h2r_n, _⟩ := gammaHubCount_lt_pred_bounds hj_lo (by omega)
    obtain ⟨_, hrj, _, _⟩ := gammaHubCount_bounds hn hj_lo hj_hi
    set r := gammaHubCount n j
    let w₀ : Fin n := ⟨r + i, by omega⟩
    let S_tail : Finset (Fin n) := (gammaLeaves n j i).erase w₀
    have hcard_er : (gammaLeaves n j i).card ≤ 1 + S_tail.card := by
      by_cases hw : w₀ ∈ gammaLeaves n j i
      · have h1 := Finset.card_erase_add_one hw
        change S_tail.card + 1 = (gammaLeaves n j i).card at h1; omega
      · have h1 : S_tail = gammaLeaves n j i := Finset.erase_eq_of_notMem hw
        rw [h1]; omega
    by_cases h2r_eq : n ≤ 2 * r
    · have htail_empty : S_tail = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
        obtain ⟨hu_ne, hu_mem⟩ := Finset.mem_erase.mp hu
        obtain ⟨hu_lo, hu_hub⟩ := (Finset.mem_filter.mp hu_mem).2
        change r ≤ u.val at hu_lo
        rw [gammaLeafHub_eq] at hu_hub
        change (if u.val < 2 * r then u.val - r else _) = i at hu_hub
        have hlt : u.val < 2 * r := lt_of_lt_of_le u.2 h2r_eq
        split_ifs at hu_hub
        exact hu_ne (Fin.ext (by change u.val = r + i; omega))
      rw [htail_empty, Finset.card_empty] at hcard_er; omega
    · have h4n := nat_ceil_two_mul_sqrt_sub_two_le_iff.mp hj_lo
      have hP2 : 2 ≤ j + 1 - r := by
        by_contra hle; have hj2 : j = 2 := by omega
        subst hj2; nlinarith
      let f_mod : Fin n → Fin (j - r) := fun u ↦
        ⟨(u.val - (r + j)) % (j - r), Nat.mod_lt _ (by omega)⟩
      have htail_char : ∀ u ∈ S_tail,
          r + j ≤ u.val ∧ (u.val - (r + j)) / (j - r) = i - 1 := by
        intro u hu
        obtain ⟨hu_ne, hu_mem⟩ := Finset.mem_erase.mp hu
        obtain ⟨hu_lo, hu_hub⟩ := (Finset.mem_filter.mp hu_mem).2
        change r ≤ u.val at hu_lo
        rw [gammaLeafHub_eq] at hu_hub
        change (if u.val < 2 * r then u.val - r
          else if u.val < 2 * r + (j + 1 - r) - 1 then 0
          else 1 + (u.val - (2 * r + (j + 1 - r) - 1)) / max 1 (j + 1 - r - 1)) = i at hu_hub
        rw [show 2 * r + (j + 1 - r) - 1 = r + j by omega,
          show max 1 (j + 1 - r - 1) = j - r by omega] at hu_hub
        split_ifs at hu_hub with h1 h2
        · exact False.elim (hu_ne (Fin.ext (by change u.val = r + i; omega)))
        · omega
        · omega
      have hinj : Set.InjOn f_mod (S_tail : Set (Fin n)) := by
        intro u₁ hu₁ u₂ hu₂ heq
        obtain ⟨h1_lo, h1_div⟩ := htail_char u₁ (Finset.mem_coe.mp hu₁)
        obtain ⟨h2_lo, h2_div⟩ := htail_char u₂ (Finset.mem_coe.mp hu₂)
        have hmod := congrArg Fin.val heq; dsimp only [f_mod] at hmod
        have hd1 := Nat.div_add_mod (u₁.val - (r + j)) (j - r)
        have hd2 := Nat.div_add_mod (u₂.val - (r + j)) (j - r)
        rw [h1_div, hmod, ← h2_div] at hd1; exact Fin.ext (by omega)
      have htail_le : S_tail.card ≤ j - r :=
        Finset.card_image_of_injOn hinj ▸
          (Finset.card_le_univ (S_tail.image f_mod)).trans (Fintype.card_fin _).le
      omega

/-- For `2 ≤ n` and `⌈2 * √n - 2⌉₊ ≤ j ≤ n - 1`, `gammaGraph n j` is connected. -/
theorem gammaGraph_connected {n j : ℕ} (hn : 2 ≤ n)
    (hj_lo : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ j) (hj_hi : j ≤ n - 1) :
    (gammaGraph n j).Connected := by
  obtain ⟨hr1, _, hrn, _⟩ := gammaHubCount_bounds hn hj_lo hj_hi
  let z₀ : Fin n := ⟨0, by omega⟩
  have hz₀_lt : z₀.val < gammaHubCount n j := hr1
  have hreach : ∀ u : Fin n, (gammaGraph n j).Reachable z₀ u := fun u ↦ by
    by_cases hu0 : u.val = 0
    · exact (Fin.ext hu0 : u = z₀) ▸ SimpleGraph.Reachable.rfl
    · by_cases hur : u.val < gammaHubCount n j
      · exact SimpleGraph.Adj.reachable (gammaGraph_adj.mpr
          (Or.inl ⟨hz₀_lt, hur, fun h ↦ hu0 (congrArg Fin.val h).symm⟩))
      · have hle : gammaHubCount n j ≤ u.val := Nat.le_of_not_lt hur
        have hlt := gammaLeafHub_lt_hubCount hn hj_lo hj_hi hle u.2
        let h : Fin n := ⟨gammaLeafHub n j u.val, lt_trans hlt hrn⟩
        have hadj_hu : (gammaGraph n j).Adj h u :=
          gammaGraph_adj.mpr (Or.inr (Or.inl ⟨hlt, hle, rfl⟩))
        by_cases hh0 : h.val = 0
        · exact (Fin.ext hh0 : h = z₀) ▸ hadj_hu.reachable
        · exact (SimpleGraph.Adj.reachable (gammaGraph_adj.mpr
            (Or.inl ⟨hz₀_lt, hlt, fun e ↦ hh0 (congrArg Fin.val e).symm⟩))).trans hadj_hu.reachable
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨z₀⟩ }

/-- For `2 ≤ n` and `⌈2 * √n - 2⌉₊ ≤ j ≤ n - 1`, `gammaGraph n j` is gapfree. -/
theorem gammaGraph_isGapfree {n j : ℕ} (hn : 2 ≤ n)
    (hj_lo : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ j) (hj_hi : j ≤ n - 1) :
    IsGapfree (gammaGraph n j) := by
  refine isGapfree_iff.mpr ⟨gammaGraph_connected hn hj_lo hj_hi,
    fun u₁ v₁ u₂ v₂ h1 h2 h12 h14 h32 h34 ↦ ?_⟩
  have hex : ∀ {a b : Fin n}, (gammaGraph n j).Adj a b →
      a.val < gammaHubCount n j ∨ b.val < gammaHubCount n j := by
    intro a b h; rcases gammaGraph_adj.mp h with ⟨ha, _, _⟩ | ⟨ha, _, _⟩ | ⟨hb, _, _⟩
    exacts [Or.inl ha, Or.inl ha, Or.inr hb]
  rcases hex h1 with hu1 | hv1 <;> rcases hex h2 with hu2 | hv2
  · exact Or.inl (gammaGraph_adj.mpr (Or.inl ⟨hu1, hu2, h12⟩))
  · exact Or.inr (Or.inl (gammaGraph_adj.mpr (Or.inl ⟨hu1, hv2, h14⟩)))
  · exact Or.inr (Or.inr (Or.inl (gammaGraph_adj.mpr (Or.inl ⟨hv1, hu2, h32⟩))))
  · exact Or.inr (Or.inr (Or.inr (gammaGraph_adj.mpr (Or.inl ⟨hv1, hv2, h34⟩))))

/-- For `2 ≤ n` and `⌈2 * √n - 2⌉₊ ≤ j ≤ n - 1`, `gammaGraph n j` is chordal. -/
theorem gammaGraph_isChordal {n j : ℕ} (hn : 2 ≤ n)
    (hj_lo : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ j) (hj_hi : j ≤ n - 1) :
    (gammaGraph n j).IsChordal := by
  obtain ⟨_, _, hrn, _⟩ := gammaHubCount_bounds hn hj_lo hj_hi
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm; refine ⟨fun f ↦ ?_⟩
  have : NeZero m := ⟨by omega⟩
  have h1val : (1 : Fin m).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hval_lt : ∀ a : Fin m, (f a).val < gammaHubCount n j := by
    intro a; by_contra hge
    have hle : gammaHubCount n j ≤ (f a).val := Nat.le_of_not_lt hge
    let hub : Fin n := ⟨gammaLeafHub n j (f a).val,
      lt_trans (gammaLeafHub_lt_hubCount hn hj_lo hj_hi hle (f a).2) hrn⟩
    have hadj1 : (SimpleGraph.cycleGraph m).Adj a (a + 1) :=
      SimpleGraph.cycleGraph_adj'.mpr (Or.inr (by rw [add_sub_cancel_left]; exact h1val))
    have hadj2 : (SimpleGraph.cycleGraph m).Adj a (a - 1) :=
      SimpleGraph.cycleGraph_adj'.mpr (Or.inl (by rw [sub_sub_cancel]; exact h1val))
    have h1 := gammaGraph_adj.mp (f.map_adj_iff.mpr hadj1)
    have h2 := gammaGraph_adj.mp (f.map_adj_iff.mpr hadj2)
    have heq1 : f (a + 1) = hub := Fin.ext <| by
      rcases h1 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, heq⟩ <;> [omega; omega; exact heq.symm]
    have heq2 : f (a - 1) = hub := Fin.ext <| by
      rcases h2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, heq⟩ <;> [omega; omega; exact heq.symm]
    have h2eq0 : ((1 : Fin m) + 1).val = 0 := by
      have : (a + 1) - (a - 1) = 0 := sub_eq_zero.mpr (f.injective (heq1.trans heq2.symm))
      have hring : (a + 1) - (a - 1) = (1 : Fin m) + 1 := by abel
      exact congrArg Fin.val (hring ▸ this)
    rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)] at h2eq0; omega
  let c₀ : Fin m := ⟨0, by omega⟩
  let c₂ : Fin m := ⟨2, by omega⟩
  have hc_ne : c₀ ≠ c₂ := fun h ↦ by injection h with h'; omega
  have hadj_c := f.map_adj_iff.mp
    (gammaGraph_adj.mpr (Or.inl ⟨hval_lt c₀, hval_lt c₂, f.injective.ne hc_ne⟩))
  rcases SimpleGraph.cycleGraph_adj'.mp hadj_c with h | h
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp [c₀, c₂]; omega))] at h
    dsimp [c₀, c₂] at h; omega
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp [c₀, c₂]; omega))] at h
    dsimp [c₀, c₂] at h; omega

/-- For `2 ≤ n` and `⌈2 * √n - 2⌉₊ ≤ j ≤ n - 1`, `(gammaGraph n j)ᶜ` is chordal$^*$. -/
theorem gammaGraph_compl_isChordalStar {n j : ℕ} (hn : 2 ≤ n)
    (hj_lo : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ j) (hj_hi : j ≤ n - 1) :
    IsChordalStar (gammaGraph n j)ᶜ := by
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by
    injection h with h'; omega⟩
  exact isChordalStar_iff.mpr
    ⟨(gammaGraph_isGapfree hn hj_lo hj_hi).isChordal_compl (gammaGraph_isChordal hn hj_lo hj_hi),
      hasNoUniversalVertex_compl_of_connected (gammaGraph_connected hn hj_lo hj_hi)⟩

/-- For `2 ≤ n` and `⌈2 * √n - 2⌉₊ ≤ j ≤ n - 1`, `tauMax (gammaGraph n j) = j`. -/
theorem gammaGraph_tauMax {n j : ℕ} (hn : 2 ≤ n)
    (hj_lo : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ j) (hj_hi : j ≤ n - 1) :
    tauMax (gammaGraph n j) = j := by
  obtain ⟨hr1, hrj, hrn, _⟩ := gammaHubCount_bounds hn hj_lo hj_hi
  set r := gammaHubCount n j
  let z₀ : Fin n := ⟨0, by omega⟩
  let H_hubs : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ 0 ≤ u.val ∧ u.val < r
  have hH_card : H_hubs.card = r := (card_filter_val_Ico (le_of_lt hrn)).trans (Nat.sub_zero r)
  have hz₀_mem : z₀ ∈ H_hubs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hr1⟩
  let C₀ : Finset (Fin n) := H_hubs.erase z₀ ∪ gammaLeaves n j 0
  have hdisj_h : ∀ h : Fin n, Disjoint (H_hubs.erase h) (gammaLeaves n j h.val) := fun h ↦
    Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
      have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hu1).2).2.2
      have h2 := (Finset.mem_filter.mp hu2).2.1
      change r ≤ u.val at h2; omega
  have hC₀_card : C₀.card = j := by
    rw [Finset.card_union_of_disjoint (hdisj_h z₀), Finset.card_erase_of_mem hz₀_mem, hH_card,
      gammaLeaves_zero_card hn hj_lo hj_hi]
    change r - 1 + (j + 1 - r) = j; omega
  have hz₀_not : z₀ ∉ C₀ := fun hmem ↦ by
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact (Finset.mem_erase.mp h1).1 rfl
    · have hge := (Finset.mem_filter.mp h2).2.1; change r ≤ 0 at hge; omega
  have hC₀_min : (gammaGraph n j).IsMinimalVertexCover (C₀ : Set (Fin n)) := by
    rw [isMinimalVertexCover_iff_exists_adj_notMem]
    refine ⟨fun a b hab ↦ ?_, fun v hv ↦ ⟨z₀, hz₀_not, ?_⟩⟩
    · have mem_hub : ∀ x : Fin n, x.val < r → x ≠ z₀ → (x : Fin n) ∈ (C₀ : Set (Fin n)) :=
        fun x hx hne ↦ Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_erase.mpr
            ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hx⟩⟩))
      rcases gammaGraph_adj.mp hab with ⟨ha, hb, hne⟩ | ⟨ha, hb, hhub⟩ | ⟨hb, ha, hhub⟩
      · exact if ha0 : a = z₀ then Or.inr (mem_hub b hb (ha0 ▸ hne.symm))
          else Or.inl (mem_hub a ha ha0)
      · by_cases ha0 : a = z₀
        · subst ha0
          exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, hhub⟩)))
        · exact Or.inl (mem_hub a ha ha0)
      · by_cases hb0 : b = z₀
        · subst hb0
          exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hhub⟩)))
        · exact Or.inr (mem_hub b hb hb0)
    · rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with h1 | h2
      · obtain ⟨hv_ne, hv_hub⟩ := Finset.mem_erase.mp h1
        exact gammaGraph_adj.mpr (Or.inl ⟨(Finset.mem_filter.mp hv_hub).2.2, hr1, hv_ne⟩)
      · obtain ⟨hv_ge, hv_hub⟩ := (Finset.mem_filter.mp h2).2
        exact gammaGraph_adj.mpr (Or.inr (Or.inr ⟨hr1, hv_ge, hv_hub⟩))
  refine le_antisymm (tauMax_le_iff.mpr fun C hC ↦ ?_)
    (hC₀_card.symm.trans_le (card_le_tauMax hC₀_min))
  obtain ⟨hCvc, hCext⟩ := isMinimalVertexCover_iff_exists_adj_notMem.mp hC
  have hleaf_hub : ∀ u : Fin n, r ≤ u.val → u ∈ C →
      ∃ h ∈ H_hubs, h ∉ C ∧ gammaLeafHub n j u.val = h.val := by
    intro u hu_ge huC
    obtain ⟨w, hwC, hadj⟩ := hCext u (Finset.mem_coe.mpr huC)
    rcases gammaGraph_adj.mp hadj with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨hw_lt, _, hhub⟩
    · change u.val < r at h; omega
    · change u.val < r at h; omega
    · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hw_lt⟩,
        fun h ↦ hwC (Finset.mem_coe.mpr h), hhub⟩
  by_cases hall : ∀ h ∈ H_hubs, h ∈ C
  · have hsub : C ⊆ H_hubs := fun u huC ↦
      if hur : u.val < r then Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hur⟩
      else by
        obtain ⟨h, hh_m, hh_n, _⟩ := hleaf_hub u (Nat.le_of_not_lt hur) huC
        exact False.elim (hh_n (hall h hh_m))
    exact (Finset.card_le_card hsub).trans (hH_card ▸ hrj)
  · push Not at hall
    obtain ⟨h₀, hh₀_mem, hh₀_not⟩ := hall
    have hh₀_lt : h₀.val < r := (Finset.mem_filter.mp hh₀_mem).2.2
    have hsub : C ⊆ H_hubs.erase h₀ ∪ gammaLeaves n j h₀.val := by
      intro u huC
      by_cases hur : u.val < r
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨fun e ↦ hh₀_not (e ▸ huC),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, hur⟩⟩)
      · obtain ⟨h, hh_m, hh_n, hhub⟩ := hleaf_hub u (Nat.le_of_not_lt hur) huC
        have heq : h = h₀ := by_contra fun hne ↦ by
          rcases hCvc (gammaGraph_adj.mpr
            (Or.inl ⟨(Finset.mem_filter.mp hh_m).2.2, hh₀_lt, hne⟩)) with h1 | h2
          · exact hh_n (Finset.mem_coe.mp h1)
          · exact hh₀_not (Finset.mem_coe.mp h2)
        exact heq ▸ Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hur, hhub⟩)
    calc C.card
      _ ≤ (H_hubs.erase h₀ ∪ gammaLeaves n j h₀.val).card := Finset.card_le_card hsub
      _ = r - 1 + (gammaLeaves n j h₀.val).card := by
          rw [Finset.card_union_of_disjoint (hdisj_h h₀), Finset.card_erase_of_mem hh₀_mem,
            hH_card]
      _ ≤ r - 1 + (j + 1 - r) := Nat.add_le_add_left (gammaLeaves_card_le hn hj_lo hj_hi hh₀_lt) _
      _ = j := by omega

/-- For `2 ≤ n` and `⌈2 * √n - 2⌉₊ ≤ j ≤ n - 1`, the complement `(gammaGraph n j)ᶜ` has vertex
connectivity `n - 1 - j`. -/
theorem gammaGraph_compl_vertexConnectivity {n j : ℕ} (hn : 2 ≤ n)
    (hj_lo : ⌈2 * Real.sqrt (n : ℝ) - 2⌉₊ ≤ j) (hj_hi : j ≤ n - 1) :
    ((gammaGraph n j)ᶜ).vertexConnectivity = ((n - 1 - j : ℕ) : ℕ∞) := by
  classical
  obtain ⟨hr1, hrj, hrn, _⟩ := gammaHubCount_bounds hn hj_lo hj_hi
  set G := (gammaGraph n j)ᶜ
  set k := n - 1 - j
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hlo : (k : ℕ∞) ≤ G.vertexConnectivity := by
    rw [← SimpleGraph.isVertexConnected_iff_le_vertexConnectivity,
      SimpleGraph.isVertexConnected_iff]
    refine ⟨by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact_mod_cast (by omega : k + 1 ≤ n), fun s hs ↦ ?_⟩
    have hk_pos : 0 < k := by_contra fun hk0 ↦ not_lt_zero ((show k = 0 by omega) ▸ hs)
    obtain ⟨hr2, h2r_j, _, _⟩ := gammaHubCount_lt_pred_bounds hj_lo (by omega)
    set r := gammaHubCount n j
    let S : Finset (Fin n) := s.toFinset
    have hS_lt : S.card < k := by
      have : (S.card : ℕ∞) < (k : ℕ∞) := by
        rwa [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
      exact_mod_cast this
    let T : Finset (Fin n) := Finset.univ \ S
    have hT_card : j + 2 ≤ T.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      change T.card + S.card = (Finset.univ : Finset (Fin n)).card at h1
      rw [Finset.card_univ, Fintype.card_fin] at h1; omega
    let T_leaves : Finset (Fin n) := T.filter fun u : Fin n ↦ r ≤ u.val
    let T_hubs : Finset (Fin n) := T.filter fun u : Fin n ↦ ¬ r ≤ u.val
    have hT_split : T_leaves.card + T_hubs.card = T.card :=
      Finset.card_filter_add_card_filter_not _
    have hThubs_le : T_hubs.card ≤ r := by
      have hsub : T_hubs ⊆ Finset.univ.filter fun u : Fin n ↦ 0 ≤ u.val ∧ u.val < r :=
        fun u hu ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.zero_le _, Nat.lt_of_not_ge (Finset.mem_filter.mp hu).2⟩
      exact (Finset.card_le_card hsub).trans
        ((card_filter_val_Ico (le_of_lt hrn)).trans (Nat.sub_zero r)).le
    have hTleaves_card : j + 2 - r ≤ T_leaves.card := by omega
    obtain ⟨ℓ₀, hℓ₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < T_leaves.card)
    have hℓ₀_ge : r ≤ ℓ₀.val := (Finset.mem_filter.mp hℓ₀_mem).2
    have hℓ₀_ns : ℓ₀ ∉ s := by simpa [T, S] using (Finset.mem_filter.mp hℓ₀_mem).1
    have hclique : ∀ a b : Fin n, r ≤ a.val → r ≤ b.val → a ≠ b → G.Adj a b :=
      fun a b ha hb hab ↦ (SimpleGraph.compl_adj (gammaGraph n j) a b).mpr ⟨hab, fun hadj ↦ by
        rcases gammaGraph_adj.mp hadj with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;>
          (change _ < r at h; omega)⟩
    have hreach : ∀ x : (sᶜ : Set (Fin n)), (G.induce sᶜ).Reachable x ⟨ℓ₀, hℓ₀_ns⟩ := by
      rintro ⟨x, hxs⟩
      by_cases hxr : r ≤ x.val
      · exact if hxℓ : x = ℓ₀ then by subst hxℓ; exact SimpleGraph.Reachable.rfl
          else SimpleGraph.Adj.reachable (hclique x ℓ₀ hxr hℓ₀_ge hxℓ)
      · have hx_lt : x.val < r := Nat.lt_of_not_ge hxr
        have hnot_sub : ¬ T_leaves ⊆ gammaLeaves n j x.val := fun hsub ↦ by
          have hle := (Finset.card_le_card hsub).trans (gammaLeaves_card_le hn hj_lo hj_hi hx_lt)
          change T_leaves.card ≤ j + 1 - r at hle; omega
        obtain ⟨ℓ₁, hℓ₁_mem, hℓ₁_not⟩ := Finset.not_subset.mp hnot_sub
        have hℓ₁_ge : r ≤ ℓ₁.val := (Finset.mem_filter.mp hℓ₁_mem).2
        have hℓ₁_ns : ℓ₁ ∉ s := by simpa [T, S] using (Finset.mem_filter.mp hℓ₁_mem).1
        have hadj_xℓ₁ : G.Adj x ℓ₁ := (SimpleGraph.compl_adj (gammaGraph n j) x ℓ₁).mpr
          ⟨fun e ↦ by subst e; omega, fun hadj ↦ hℓ₁_not <| by
            rcases gammaGraph_adj.mp hadj with ⟨_, h, _⟩ | ⟨_, _, hhub⟩ | ⟨h, _, _⟩
            · change ℓ₁.val < r at h; omega
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ₁_ge, hhub⟩
            · change ℓ₁.val < r at h; omega⟩
        have hstep : (G.induce sᶜ).Reachable ⟨x, hxs⟩ ⟨ℓ₁, hℓ₁_ns⟩ :=
          SimpleGraph.Adj.reachable hadj_xℓ₁
        exact if h10 : ℓ₁ = ℓ₀ then h10 ▸ hstep
          else hstep.trans (SimpleGraph.Adj.reachable (hclique ℓ₁ ℓ₀ hℓ₁_ge hℓ₀_ge h10))
    exact fun a b ↦ (hreach a).trans (hreach b).symm
  have hhi : G.vertexConnectivity ≤ (k : ℕ∞) := by
    set r := gammaHubCount n j
    obtain ⟨m, hm_eq⟩ := ENat.ne_top_iff_exists.mp
      (SimpleGraph.vertexConnectivity_ne_top (G := G))
    rw [← hm_eq]; suffices m ≤ k by exact_mod_cast this
    by_contra hm_gt
    have hk1_le : ((k + 1 : ℕ) : ℕ∞) ≤ G.vertexConnectivity := by
      rw [← hm_eq]; exact_mod_cast (by omega : k + 1 ≤ m)
    obtain ⟨_, hpre⟩ := SimpleGraph.isVertexConnected_iff.mp
      ((SimpleGraph.isVertexConnected_iff_le_vertexConnectivity (k + 1)).mpr hk1_le)
    let z₀ : Fin n := ⟨0, by omega⟩
    let s₀ : Set (Fin n) := {u : Fin n | G.Adj z₀ u}
    let N_gamma : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ (gammaGraph n j).Adj z₀ u
    let H_pos : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ 1 ≤ u.val ∧ u.val < r
    have hdisj_N : Disjoint H_pos (gammaLeaves n j 0) := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      have hlt := (Finset.mem_filter.mp h1).2.2
      have hge := (Finset.mem_filter.mp h2).2.1
      change r ≤ u.val at hge; omega
    have hN_eq : N_gamma = H_pos ∪ gammaLeaves n j 0 := by
      ext u; simp only [N_gamma, H_pos, gammaLeaves, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, gammaGraph_adj]
      constructor
      · rintro (⟨_, hlt, hne⟩ | ⟨_, hge, hh⟩ | ⟨_, hge, _⟩)
        · exact Or.inl ⟨Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0.symm), hlt⟩
        · exact Or.inr ⟨hge, hh⟩
        · change r ≤ 0 at hge; omega
      · rintro (⟨hpos, hlt⟩ | ⟨hge, hh⟩)
        · refine Or.inl ⟨hr1, hlt, fun e ↦ ?_⟩
          have := congrArg Fin.val e; change 0 = u.val at this; omega
        · exact Or.inr (Or.inl ⟨hr1, hge, hh⟩)
    have hN_card : N_gamma.card = j := by
      rw [hN_eq, Finset.card_union_of_disjoint hdisj_N, card_filter_val_Ico (le_of_lt hrn),
        gammaLeaves_zero_card hn hj_lo hj_hi]
      change r - 1 + (j + 1 - r) = j; omega
    let S₀ : Finset (Fin n) := (Finset.univ.erase z₀) \ N_gamma
    have hs₀_coe : (S₀ : Set (Fin n)) = s₀ := by
      ext u; simp only [S₀, s₀, N_gamma, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro ⟨hne, hnadj⟩
        exact (SimpleGraph.compl_adj (gammaGraph n j) z₀ u).mpr ⟨hne.symm, hnadj⟩
      · intro hadjG
        have hc := (SimpleGraph.compl_adj (gammaGraph n j) z₀ u).mp hadjG
        exact ⟨hc.1.symm, hc.2⟩
    have hN_sub : N_gamma ⊆ Finset.univ.erase z₀ := fun u hu ↦
      Finset.mem_erase.mpr ⟨fun e ↦ (gammaGraph n j).loopless.irrefl z₀
        (e ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
    have hS₀_card : S₀.card = k := by
      rw [Finset.card_sdiff_of_subset hN_sub, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin, hN_card]
    have hs₀_lt : s₀.encard < ((k + 1 : ℕ) : ℕ∞) := by
      rw [← hs₀_coe, Set.encard_coe_eq_coe_finsetCard, hS₀_card]
      exact_mod_cast Nat.lt_succ_self k
    have hz₀_ns : z₀ ∉ s₀ := fun h ↦ G.loopless.irrefl z₀ h
    let w : Fin n := ⟨r, hrn⟩
    have hw_ns : w ∉ s₀ := fun hadjG ↦
        ((SimpleGraph.compl_adj (gammaGraph n j) z₀ w).mp hadjG).2 <| by
      refine gammaGraph_adj.mpr (Or.inr (Or.inl ⟨hr1, le_rfl, ?_⟩))
      rw [gammaLeafHub_eq]
      change (if r < 2 * r then r - r else _) = 0
      split_ifs <;> omega
    obtain ⟨p⟩ := (hpre hs₀_lt) ⟨z₀, hz₀_ns⟩ ⟨w, hw_ns⟩
    generalize ha : (⟨z₀, hz₀_ns⟩ : (s₀ᶜ : Set (Fin n))) = a,
      hb : (⟨w, hw_ns⟩ : (s₀ᶜ : Set (Fin n))) = b at p
    cases p with
    | nil =>
      have hzw : z₀ = w := congrArg Subtype.val (ha.trans hb.symm)
      have hval := congrArg Fin.val hzw; change 0 = r at hval; omega
    | @cons _ y _ hadj _ =>
      have hadj' : G.Adj z₀ y.1 := by subst ha; exact hadj
      exact y.2 hadj'
  exact le_antisymm hhi hlo

end GammaGraph

end Papers.arxiv_2502_07320
