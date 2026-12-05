module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "Diophantine approximation of
   multiple zeta-star values", arXiv:2503.23286, https://arxiv.org/abs/2503.23286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23286.IndexOrder

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Order Isomorphism on Admissible Finite Indices and Limit Formula

This module formalizes, under standard Lean axioms, the tail decomposition of multiple zeta-star
values, the strict order equivalence $\mathbf{k} \succ \mathbf{m} \iff
\zeta^\star(\mathbf{k}) > \zeta^\star(\mathbf{m})$ on $\mathcal{S}$, and the limit identity
$\zeta^\star(k_1, \dots, k_r) = \lim_{s \to +\infty} \zeta^\star(k_1, \dots, k_r + 1, \{1\}^s)$
from Section 2 of Jiangtao Li, *Diophantine approximation of multiple zeta-star values*
(`Diophantine_approximation_of_multiple_zeta-star_values.tex`,
`arXiv:2503.23286`).

## Main declarations

- `Papers.arxiv_2503_23286.multipleZetaStar_append_singleton_sub`: tail difference
  $\zeta^\star(s, k) - \zeta^\star(s) = \sum_{n_1 \ge \cdots \ge n_r \ge n_{r+1} \ge 2}
  \frac{1}{n_1^{s_1} \cdots n_r^{s_r} n_{r+1}^k}$.
- `Papers.arxiv_2503_23286.multipleZetaStar_lt_append_singleton`,
  `Papers.arxiv_2503_23286.multipleZetaStar_le_append`: monotonicity of $\zeta^\star$ under
  suffix extension.
- `Papers.arxiv_2503_23286.multipleZetaStar_gt_of_indexGt`,
  `Papers.arxiv_2503_23286.indexGt_iff_multipleZetaStar_lt`: order equivalence
  $s \succ t \iff \zeta^\star(t) < \zeta^\star(s)$ on $\mathcal{S}$.
- `Papers.arxiv_2503_23286.tendsto_multipleZetaStar_append_succ_replicate_one`,
  `Papers.arxiv_2503_23286.tendsto_multipleZetaStar_singleton_succ_replicate_one`: limit
  identities $\lim_{s \to +\infty} \zeta^\star(k_1, \dots, k_r + 1, \{1\}^s) =
  \zeta^\star(k_1, \dots, k_r)$.

## Source correspondence

Corresponds to Section 2 (`lines 248–256, 316–355`) of
`Diophantine_approximation_of_multiple_zeta-star_values.tex`:
- **Tail identity (`lines 248–256`)**: `multipleZetaStar_append_singleton_sub` and
  `multipleZetaStar_lt_append_singleton`.
- **Order equivalence on $\mathcal{S}$ (`lines 316–344`)**: `multipleZetaStar_gt_of_indexGt` and
  `indexGt_iff_multipleZetaStar_lt`.
- **Limit identity (`lines 352–355`)**: `tendsto_multipleZetaStar_append_succ_replicate_one` and
  `tendsto_multipleZetaStar_singleton_succ_replicate_one`.

## Formalization Notes

None for Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2503_23286

open Filter Finset
open scoped Topology

section FiniteOrderIso

private lemma multipleZetaStar_eq_ofFn {r : ℕ} {s : List ℕ} (hlen : s.length = r) :
    MultipleZeta.multipleZetaStar s =
      ∑' n : {n : Fin r → ℕ // Antitone n},
        ∏ i : Fin r, 1 / ((n.1 i + 1 : ℝ) ^ (s[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm))) := by
  subst hlen
  rfl

private lemma summable_of_multipleZetaStar_length {r : ℕ} {s : List ℕ} (hs : IsAdmissibleIndex s)
    (hlen : s.length = r) :
    Summable (fun n : {n : Fin r → ℕ // Antitone n} ↦
      ∏ i : Fin r, 1 / ((n.1 i + 1 : ℝ) ^ (s[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)))) := by
  subst hlen
  exact MultipleZeta.summable_multipleZetaStar
    (fun c hc ↦ hs.one_le_mem hc) (fun hne ↦ hs.two_le_head hne)

private lemma unsignedZetaStarFrom_eq_ofFn {m r : ℕ} {s : List ℕ} (hlen : s.length = r) :
    MultipleZeta.unsignedZetaStarFrom m s =
      ∑' n : {n : Fin r → ℕ // Antitone n},
        ∏ i : Fin r, 1 / (((n.1 i + m : ℕ) : ℝ) ^ (s[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm))) := by
  subst hlen
  rfl

private def antitoneSnocEquiv (r : ℕ) :
    {n : Fin (r + 1) → ℕ // Antitone n} ≃
      {n : Fin r → ℕ // Antitone n} ⊕ {n : Fin (r + 1) → ℕ // Antitone n} where
  toFun n :=
    if h : n.1 (Fin.last r) = 0 then
      Sum.inl ⟨fun i ↦ n.1 i.castSucc, fun _ _ hij ↦ n.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩
    else
      Sum.inr ⟨fun i ↦ n.1 i - 1, fun _ _ hij ↦ Nat.sub_le_sub_right (n.2 hij) 1⟩
  invFun x :=
    match x with
    | Sum.inl m =>
      ⟨Fin.snoc (α := fun _ ↦ ℕ) m.1 0, by
        intro i j hij
        induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => exact le_rfl
          | cast j' => exact (not_le_of_gt (Fin.castSucc_lt_last j') hij).elim
        | cast i' =>
          induction j using Fin.lastCases with
          | last =>
            rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ), Fin.snoc_last (α := fun _ ↦ ℕ)]
            exact Nat.zero_le _
          | cast j' =>
            rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ), Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
            exact m.2 (Fin.castSucc_le_castSucc_iff.mp hij)⟩
    | Sum.inr m => ⟨fun i ↦ m.1 i + 1, fun _ _ hij ↦ Nat.add_le_add_right (m.2 hij) 1⟩
  left_inv n := by
    dsimp only
    by_cases h : n.1 (Fin.last r) = 0
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      refine Subtype.ext (funext fun i ↦ ?_)
      induction i using Fin.lastCases with
      | last => exact (Fin.snoc_last (α := fun _ ↦ ℕ) 0 _).trans h.symm
      | cast i' => exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) 0 _ i'
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      refine Subtype.ext (funext fun i ↦ ?_)
      have hpos : 1 ≤ n.1 i := by
        have hle : n.1 (Fin.last r) ≤ n.1 i := n.2 (Fin.le_last i)
        omega
      exact Nat.sub_add_cancel hpos
  right_inv x := by
    rcases x with m | m
    · dsimp only
      have h0 : Fin.snoc (α := fun _ ↦ ℕ) m.1 0 (Fin.last r) = 0 :=
        Fin.snoc_last (α := fun _ ↦ ℕ) 0 m.1
      rw [dite_eq_left_of_eq_true (eq_true h0)]
      refine congrArg Sum.inl (Subtype.ext (funext fun i ↦ ?_))
      exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) 0 m.1 i
    · dsimp only
      have hne : m.1 (Fin.last r) + 1 ≠ 0 := Nat.succ_ne_zero _
      rw [dite_eq_right_of_eq_false (eq_false hne)]
      refine congrArg Sum.inr (Subtype.ext (funext fun i ↦ ?_))
      exact Nat.add_sub_cancel _ 1

private lemma antitoneSnocEquiv_symm_inl_apply {r : ℕ} (m : {n : Fin r → ℕ // Antitone n})
    (i : Fin (r + 1)) :
    ((antitoneSnocEquiv r).symm (Sum.inl m)).1 i = Fin.snoc (α := fun _ ↦ ℕ) m.1 0 i := rfl

private lemma antitoneSnocEquiv_symm_inr_apply {r : ℕ} (m : {n : Fin (r + 1) → ℕ // Antitone n})
    (i : Fin (r + 1)) :
    ((antitoneSnocEquiv r).symm (Sum.inr m)).1 i = m.1 i + 1 := rfl

/-- For $s \in \mathcal{S}$ and $k \ge 1$, the tail difference satisfies
$\zeta^\star(s, k) - \zeta^\star(s) = \sum_{n_1 \ge \cdots \ge n_r \ge n_{r+1} \ge 2}
\frac{1}{n_1^{s_1} \cdots n_r^{s_r} n_{r+1}^k}$. -/
theorem multipleZetaStar_append_singleton_sub {s : List ℕ} (hs : IsAdmissibleIndex s) {k : ℕ}
    (hk : 1 ≤ k) :
    MultipleZeta.multipleZetaStar (s ++ [k]) - MultipleZeta.multipleZetaStar s =
      MultipleZeta.unsignedZetaStarFrom 2 (s ++ [k]) := by
  have hsk : IsAdmissibleIndex (s ++ [k]) := hs.append_singleton hk
  have hlen : (s ++ [k]).length = s.length + 1 := List.length_append
  let f : {n : Fin (s.length + 1) → ℕ // Antitone n} → ℝ :=
    fun n ↦ (∏ i : Fin s.length, 1 / ((n.1 i.castSucc + 1 : ℝ) ^ s[i])) *
      (1 / ((n.1 (Fin.last s.length) + 1 : ℝ) ^ k))
  have hf_eq : ∀ n : {n : Fin (s.length + 1) → ℕ // Antitone n},
      (∏ i : Fin (s.length + 1),
          1 / ((n.1 i + 1 : ℝ) ^ ((s ++ [k])[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)))) =
        f n := by
    intro n
    rw [Fin.prod_univ_castSucc]
    dsimp only [f]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hidx : (s ++ [k])[i.1]'(by omega) = s[i.1] := List.getElem_append_left i.2
      simp only [Fin.val_castSucc, hidx, Fin.getElem_fin]
    · have hidx : (s ++ [k])[s.length]'(by omega) = k := by
        rw [List.getElem_append_right le_rfl]
        simp
      simp only [Fin.val_last, hidx]
  have hsum_f : Summable f :=
    (summable_of_multipleZetaStar_length hsk hlen).congr hf_eq
  have hsum_f' : Summable (fun x ↦ f ((antitoneSnocEquiv s.length).symm x)) :=
    (antitoneSnocEquiv s.length).symm.summable_iff.mpr hsum_f
  have hsplit : MultipleZeta.multipleZetaStar (s ++ [k]) =
      (∑' m : {n : Fin s.length → ℕ // Antitone n},
        f ((antitoneSnocEquiv s.length).symm (Sum.inl m))) +
      (∑' m : {n : Fin (s.length + 1) → ℕ // Antitone n},
        f ((antitoneSnocEquiv s.length).symm (Sum.inr m))) := by
    rw [multipleZetaStar_eq_ofFn hlen]
    simp_rw [hf_eq]
    rw [← (antitoneSnocEquiv s.length).symm.tsum_eq]
    exact Summable.tsum_sum (hsum_f'.comp_injective Sum.inl_injective)
      (hsum_f'.comp_injective Sum.inr_injective)
  have hinl : (∑' m : {n : Fin s.length → ℕ // Antitone n},
      f ((antitoneSnocEquiv s.length).symm (Sum.inl m))) =
      MultipleZeta.multipleZetaStar s := by
    rw [MultipleZeta.multipleZetaStar_def]
    refine tsum_congr fun m ↦ ?_
    dsimp only [f]
    simp_rw [antitoneSnocEquiv_symm_inl_apply]
    have hsnoc_last : Fin.snoc (α := fun _ ↦ ℕ) m.1 0 (Fin.last s.length) = 0 :=
      Fin.snoc_last (α := fun _ ↦ ℕ) 0 m.1
    rw [hsnoc_last, Nat.cast_zero, zero_add, one_pow, div_one, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
  have hinr : (∑' m : {n : Fin (s.length + 1) → ℕ // Antitone n},
      f ((antitoneSnocEquiv s.length).symm (Sum.inr m))) =
      MultipleZeta.unsignedZetaStarFrom 2 (s ++ [k]) := by
    rw [unsignedZetaStarFrom_eq_ofFn hlen]
    refine tsum_congr fun m ↦ ?_
    rw [← hf_eq ((antitoneSnocEquiv s.length).symm (Sum.inr m))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [antitoneSnocEquiv_symm_inr_apply]
    have hadd : (m.1 i + 2 : ℕ) = (m.1 i + 1) + 1 := Nat.add_assoc _ 1 1
    congr 2
    · exact_mod_cast hadd.symm
  rw [hsplit, hinl, hinr]
  ring

/-- Appending $k \ge 1$ to an admissible tuple $s \in \mathcal{S}$ strictly increases
$\zeta^\star$: $\zeta^\star(s) < \zeta^\star(s, k)$. -/
theorem multipleZetaStar_lt_append_singleton {s : List ℕ} (hs : IsAdmissibleIndex s) {k : ℕ}
    (hk : 1 ≤ k) :
    MultipleZeta.multipleZetaStar s < MultipleZeta.multipleZetaStar (s ++ [k]) := by
  have hsub := multipleZetaStar_append_singleton_sub hs hk
  have hsk : IsAdmissibleIndex (s ++ [k]) := hs.append_singleton hk
  have hsum := MultipleZeta.summable_unsignedZetaStarFrom (m := 2) (by decide)
    (fun c hc ↦ hsk.one_le_mem hc) (fun hne ↦ hsk.two_le_head hne)
  let z0 : {n : Fin (s ++ [k]).length → ℕ // Antitone n} := ⟨fun _ ↦ 0, antitone_const⟩
  have hpos : 0 < MultipleZeta.unsignedZetaStarFrom 2 (s ++ [k]) := by
    rw [MultipleZeta.unsignedZetaStarFrom_def]
    refine lt_of_lt_of_le ?_ (hsum.le_tsum z0 fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    exact Finset.prod_pos fun _ _ ↦ by positivity
  linarith

/-- Extending by a suffix `suf` with entries $\ge 1$ gives
$\zeta^\star(s) \le \zeta^\star(s ++ \mathrm{suf})$. -/
theorem multipleZetaStar_le_append {s suf : List ℕ} (hs : IsAdmissibleIndex s)
    (hsuf : ∀ x ∈ suf, 1 ≤ x) :
    MultipleZeta.multipleZetaStar s ≤ MultipleZeta.multipleZetaStar (s ++ suf) := by
  induction suf generalizing s with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hsuf a List.mem_cons_self
    have ht : ∀ x ∈ t, 1 ≤ x := fun x hx ↦ hsuf x (List.mem_cons_of_mem a hx)
    have hsa : IsAdmissibleIndex (s ++ [a]) := hs.append_singleton ha
    calc
      MultipleZeta.multipleZetaStar s ≤ MultipleZeta.multipleZetaStar (s ++ [a]) :=
        (multipleZetaStar_lt_append_singleton hs ha).le
      _ ≤ MultipleZeta.multipleZetaStar ((s ++ [a]) ++ t) := ih hsa ht
      _ = MultipleZeta.multipleZetaStar (s ++ a :: t) := by simp

private def antitoneSplitAtToFun (j r : ℕ) (hjr : j < r)
    (n : {n : Fin r → ℕ // Antitone n}) :
    Σ n₀ : {n : Fin (j + 1) → ℕ // Antitone n},
      MultipleZeta.BoundedAntitone (r - (j + 1)) (n₀.1 (Fin.last j)) :=
  ⟨⟨fun i ↦ n.1 ⟨i.1, by omega⟩, fun _ _ hij ↦ n.2 (Fin.mk_le_mk.mpr hij)⟩,
    ⟨fun i ↦ ⟨n.1 ⟨j + 1 + i.1, by omega⟩,
        Nat.lt_succ_of_le (n.2 (Fin.mk_le_mk.mpr (by omega)))⟩,
      fun _ _ hij ↦ Fin.mk_le_mk.mpr (n.2 (Fin.mk_le_mk.mpr (by omega)))⟩⟩

private def antitoneSplitAtInvFun (j r : ℕ) (hjr : j < r)
    (p : Σ n₀ : {n : Fin (j + 1) → ℕ // Antitone n},
      MultipleZeta.BoundedAntitone (r - (j + 1)) (n₀.1 (Fin.last j))) :
    {n : Fin r → ℕ // Antitone n} :=
  ⟨fun i ↦ if hi : i.1 ≤ j then p.1.1 ⟨i.1, Nat.lt_succ_of_le hi⟩
      else (p.2.1 ⟨i.1 - (j + 1), by omega⟩).1,
    by
      intro i₁ i₂ hij
      by_cases h1 : i₁.1 ≤ j
      · by_cases h2 : i₂.1 ≤ j
        · simp only [h1, h2, ↓reduceDIte]
          exact p.1.2 (Fin.mk_le_mk.mpr hij)
        · simp only [h1, h2, ↓reduceDIte]
          have hle1 : p.1.1 (Fin.last j) ≤ p.1.1 ⟨i₁.1, Nat.lt_succ_of_le h1⟩ :=
            p.1.2 (Fin.mk_le_mk.mpr h1)
          have hle2 : (p.2.1 ⟨i₂.1 - (j + 1), by omega⟩).1 ≤ p.1.1 (Fin.last j) :=
            Nat.le_of_lt_succ (p.2.1 ⟨i₂.1 - (j + 1), by omega⟩).2
          exact le_trans hle2 hle1
      · have h2 : ¬ i₂.1 ≤ j := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact p.2.2 (Fin.mk_le_mk.mpr (by omega))⟩

private def antitoneSplitAtEquiv (j r : ℕ) (hjr : j < r) :
    {n : Fin r → ℕ // Antitone n} ≃
      Σ n₀ : {n : Fin (j + 1) → ℕ // Antitone n},
        MultipleZeta.BoundedAntitone (r - (j + 1)) (n₀.1 (Fin.last j)) where
  toFun := antitoneSplitAtToFun j r hjr
  invFun := antitoneSplitAtInvFun j r hjr
  left_inv n := by
    refine Subtype.ext (funext fun i ↦ ?_)
    dsimp only [antitoneSplitAtToFun, antitoneSplitAtInvFun]
    split_ifs with hi
    · rfl
    · exact congrArg n.1 (Fin.ext (by dsimp only; omega))
  right_inv p := by
    rcases p with ⟨n₀, m⟩
    have hf : (antitoneSplitAtToFun j r hjr (antitoneSplitAtInvFun j r hjr ⟨n₀, m⟩)).1 = n₀ := by
      refine Subtype.ext (funext fun i ↦ ?_)
      have hi : i.1 ≤ j := Nat.lt_succ_iff.mp i.2
      dsimp only [antitoneSplitAtToFun, antitoneSplitAtInvFun]
      rw [dite_eq_left_of_eq_true (eq_true hi)]
    suffices ∀ (n₀' : {n : Fin (j + 1) → ℕ // Antitone n})
        (m' : MultipleZeta.BoundedAntitone (r - (j + 1)) (n₀'.1 (Fin.last j))),
        n₀' = n₀ → (∀ i : Fin (r - (j + 1)), (m'.1 i : ℕ) = (m.1 i : ℕ)) →
          (⟨n₀', m'⟩ : Σ x : {n : Fin (j + 1) → ℕ // Antitone n},
            MultipleZeta.BoundedAntitone (r - (j + 1)) (x.1 (Fin.last j))) = ⟨n₀, m⟩ by
      refine this _ (antitoneSplitAtToFun j r hjr (antitoneSplitAtInvFun j r hjr ⟨n₀, m⟩)).2 hf
        fun i ↦ ?_
      have hnot : ¬ (j + 1 + i.1 ≤ j) := by omega
      dsimp only [antitoneSplitAtToFun, antitoneSplitAtInvFun]
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      exact congrArg (fun u ↦ (m.1 u : ℕ)) (Fin.ext (by dsimp only; omega))
    rintro n₀' m' rfl hm
    congr 1
    exact Subtype.ext (funext fun i ↦ Fin.ext (hm i))

private lemma antitoneSplitAtEquiv_symm_le {j r : ℕ} (hjr : j < r)
    (n₀ : {n : Fin (j + 1) → ℕ // Antitone n})
    (m : MultipleZeta.BoundedAntitone (r - (j + 1)) (n₀.1 (Fin.last j)))
    {i : Fin r} (hi : i.1 ≤ j) :
    ((antitoneSplitAtEquiv j r hjr).symm ⟨n₀, m⟩).1 i = n₀.1 ⟨i.1, Nat.lt_succ_of_le hi⟩ := by
  dsimp only [antitoneSplitAtEquiv, Equiv.coe_fn_symm_mk, antitoneSplitAtInvFun]
  rw [dite_eq_left_of_eq_true (eq_true hi)]

private lemma antitoneSplitAtEquiv_symm_gt {j r : ℕ} (hjr : j < r)
    (n₀ : {n : Fin (j + 1) → ℕ // Antitone n})
    (m : MultipleZeta.BoundedAntitone (r - (j + 1)) (n₀.1 (Fin.last j)))
    {i : Fin r} (hi : j < i.1) :
    ((antitoneSplitAtEquiv j r hjr).symm ⟨n₀, m⟩).1 i =
      (m.1 ⟨i.1 - (j + 1), by omega⟩).1 := by
  have hnot : ¬ (i.1 ≤ j) := by omega
  dsimp only [antitoneSplitAtEquiv, Equiv.coe_fn_symm_mk, antitoneSplitAtInvFun]
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

private lemma tsum_sigma_of_nonneg' {α : Type*} {β : α → Type*} {f : (Σ x, β x) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (hβ : ∀ x, Summable (fun y ↦ f ⟨x, y⟩)) :
    (∑' z : Σ x, β x, f z) = ∑' x : α, ∑' y : β x, f ⟨x, y⟩ := by
  by_cases h : Summable f
  · exact h.tsum_sigma' hβ
  · have h' : ¬ Summable (fun x ↦ ∑' y, f ⟨x, y⟩) :=
      fun h₂ ↦ h ((summable_sigma_of_nonneg hf).mpr ⟨hβ, h₂⟩)
    rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable h']

private lemma isAdmissibleIndex_decrementAt {s : List ℕ} (hs : IsAdmissibleIndex s) {j : ℕ}
    (hjs : j < s.length) (h2sj : 2 ≤ s[j]) (hhead : j = 0 → 3 ≤ s[j]) :
    IsAdmissibleIndex (List.ofFn (fun i : Fin (j + 1) ↦
      if i.1 = j then s[j] - 1 else s[i.1]'(by omega))) := by
  rcases j with _ | j
  · have h3 : 3 ≤ s[0] := hhead rfl
    refine ⟨s[0] - 1, [], ?_, by omega, fun _ h ↦ nomatch h⟩
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp only [List.length_ofFn] at h1
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  · refine ⟨s[0]'(by omega), List.ofFn (fun i : Fin (j + 1) ↦
        if i.1 = j then s[j + 1] - 1 else s[i.1 + 1]'(by omega)), ?_, ?_, ?_⟩
    · refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      rcases i with _ | i
      · simp
      · simp only [List.getElem_ofFn, List.getElem_cons_succ]
        split_ifs with h1' h2' <;> omega
    · rcases hs with ⟨c, cs, rfl, hc, _⟩
      exact hc
    · intro x hx
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
      split_ifs with hi
      · omega
      · exact hs.one_le_mem (List.getElem_mem _)

private lemma prod_split_three {r j : ℕ} (hjr : j < r) (u : Fin r → ℝ) :
    (∏ i : Fin r, u i) =
      (∏ i : Fin j, u ⟨i.1, by omega⟩) * u ⟨j, hjr⟩ *
        ∏ i : Fin (r - (j + 1)), u ⟨j + 1 + i.1, by omega⟩ := by
  let eTail : Fin r ≃ Fin (j + 1) ⊕ Fin (r - (j + 1)) :=
    (finCongr (by omega : r = (j + 1) + (r - (j + 1)))).trans finSumFinEquiv.symm
  let eHead : Fin (j + 1) ≃ Fin j ⊕ Fin 1 := finSumFinEquiv.symm
  let eFin : Fin r ≃ (Fin j ⊕ Fin 1) ⊕ Fin (r - (j + 1)) :=
    eTail.trans (Equiv.sumCongr eHead (Equiv.refl _))
  rw [← eFin.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_one]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine Finset.prod_congr rfl fun i _ ↦ congrArg u (Fin.ext ?_)
    rfl
  · refine congrArg u (Fin.ext ?_)
    change j + 0 = j
    omega
  · refine Finset.prod_congr rfl fun i _ ↦ congrArg u (Fin.ext ?_)
    rfl

private lemma sum_boundedAntitone_one (n r : ℕ) :
    (∑ m : MultipleZeta.BoundedAntitone r n,
        ∏ i : Fin r, 1 / (((m.1 i : ℕ) + 1 : ℝ) ^ 1)) =
      MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 1) := by
  rw [MultipleZeta.unsignedHarmonicStar_def]
  let eB : MultipleZeta.BoundedAntitone r n ≃
      {k : Fin (List.replicate r 1).length → Fin (n + 1) // Antitone k} :=
    { toFun := fun m ↦ ⟨fun i ↦ m.1 (i.cast List.length_replicate), fun _ _ hij ↦ m.2 hij⟩
      invFun := fun k ↦ ⟨fun i ↦ k.1 (i.cast List.length_replicate.symm), fun _ _ hij ↦ k.2 hij⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← eB.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← (finCongr List.length_replicate.symm).prod_comp]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [eB]

private lemma multipleZetaStar_tail_bound {s : List ℕ} (hs : IsAdmissibleIndex s) {j : ℕ}
    (hjs : j < s.length) (h2sj : 2 ≤ s[j]) (hhead : j = 0 → 3 ≤ s[j]) :
    MultipleZeta.multipleZetaStar s <
      MultipleZeta.multipleZetaStar (List.ofFn (fun i : Fin (j + 1) ↦
        if i.1 = j then s[j] - 1 else s[i.1]'(by omega))) := by
  have hs_pos : ∀ c ∈ s, 1 ≤ c := fun c hc ↦ hs.one_le_mem hc
  have hsum := MultipleZeta.summable_multipleZetaStar hs_pos (fun hne ↦ hs.two_le_head hne)
  let f : {n : Fin s.length → ℕ // Antitone n} → ℝ :=
    fun n ↦ ∏ i : Fin s.length, 1 / ((n.1 i + 1 : ℝ) ^ s[i])
  let g : {n : Fin s.length → ℕ // Antitone n} → ℝ :=
    fun n ↦ (∏ i : Fin j, 1 / ((n.1 ⟨i.1, by omega⟩ + 1 : ℝ) ^ s[i.1])) *
      (1 / ((n.1 ⟨j, hjs⟩ + 1 : ℝ) ^ s[j])) *
      ∏ i : Fin (s.length - (j + 1)), 1 / ((n.1 ⟨j + 1 + i.1, by omega⟩ + 1 : ℝ) ^ 1)
  have hf_le : ∀ n : {n : Fin s.length → ℕ // Antitone n}, f n ≤ g n := by
    intro n
    dsimp only [f, g]
    rw [prod_split_three hjs (fun i ↦ 1 / ((n.1 i + 1 : ℝ) ^ s[i]))]
    refine mul_le_mul (le_refl _) ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    have hge1 : 1 ≤ s[j + 1 + i.1]'(by omega) := hs_pos _ (List.getElem_mem _)
    have hbase : (1 : ℝ) ≤ (n.1 ⟨j + 1 + i.1, by omega⟩ + 1 : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (n.1 ⟨j + 1 + i.1, by omega⟩)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hbase hge1)
  let lhsTerm : {n : Fin (j + 1) → ℕ // Antitone n} → ℝ :=
    fun n₀ ↦ (∏ i : Fin j, 1 / ((n₀.1 i.castSucc + 1 : ℝ) ^ s[i.1])) *
      (1 / ((n₀.1 (Fin.last j) + 1 : ℝ) ^ s[j])) *
      MultipleZeta.unsignedHarmonicStar (n₀.1 (Fin.last j) + 1)
        (List.replicate (s.length - (j + 1)) 1)
  let rhsTerm : {n : Fin (j + 1) → ℕ // Antitone n} → ℝ :=
    fun n₀ ↦ (∏ i : Fin j, 1 / ((n₀.1 i.castSucc + 1 : ℝ) ^ s[i.1])) *
      (1 / ((n₀.1 (Fin.last j) + 1 : ℝ) ^ (s[j] - 1)))
  have hterm_le : ∀ n₀, lhsTerm n₀ ≤ rhsTerm n₀ := by
    intro n₀
    dsimp only [lhsTerm, rhsTerm]
    have hpow : (n₀.1 (Fin.last j) + 1 : ℝ) ^ s[j] =
        (n₀.1 (Fin.last j) + 1 : ℝ) ^ (s[j] - 1) * (n₀.1 (Fin.last j) + 1 : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ s[j]), pow_succ]
    have hdiv : MultipleZeta.unsignedHarmonicStar (n₀.1 (Fin.last j) + 1)
        (List.replicate (s.length - (j + 1)) 1) / (n₀.1 (Fin.last j) + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast unsignedHarmonicStar_replicate_one_le (n₀.1 (Fin.last j) + 1)
        (s.length - (j + 1)) (Nat.succ_pos _)
    have hsplit_eq : (1 / ((n₀.1 (Fin.last j) + 1 : ℝ) ^ s[j])) *
          MultipleZeta.unsignedHarmonicStar (n₀.1 (Fin.last j) + 1)
            (List.replicate (s.length - (j + 1)) 1) =
        (MultipleZeta.unsignedHarmonicStar (n₀.1 (Fin.last j) + 1)
          (List.replicate (s.length - (j + 1)) 1) / (n₀.1 (Fin.last j) + 1 : ℝ)) *
          (1 / ((n₀.1 (Fin.last j) + 1 : ℝ) ^ (s[j] - 1))) := by
      rw [hpow, one_div, one_div, mul_inv]
      ring
    rw [mul_assoc, hsplit_eq]
    calc
      (∏ i : Fin j, 1 / ((n₀.1 i.castSucc + 1 : ℝ) ^ s[i.1])) *
          ((MultipleZeta.unsignedHarmonicStar (n₀.1 (Fin.last j) + 1)
            (List.replicate (s.length - (j + 1)) 1) / (n₀.1 (Fin.last j) + 1 : ℝ)) *
            (1 / ((n₀.1 (Fin.last j) + 1 : ℝ) ^ (s[j] - 1)))) ≤
          (∏ i : Fin j, 1 / ((n₀.1 i.castSucc + 1 : ℝ) ^ s[i.1])) *
            (1 * (1 / ((n₀.1 (Fin.last j) + 1 : ℝ) ^ (s[j] - 1)))) := by gcongr
      _ = _ := by rw [one_mul]
  let nOne : {n : Fin (j + 1) → ℕ // Antitone n} := ⟨fun _ ↦ 1, antitone_const⟩
  have hterm_lt : lhsTerm nOne < rhsTerm nOne := by
    dsimp only [lhsTerm, rhsTerm, nOne]
    have hprod_pos : (0 : ℝ) <
        ∏ i : Fin j, 1 / (((1 : ℕ) + 1 : ℝ) ^ s[i.1]) :=
      Finset.prod_pos fun _ _ ↦ by positivity
    rw [mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hprod_pos
    by_cases hlen_gt : j + 1 < s.length
    · have hpow : ((1 : ℕ) + 1 : ℝ) ^ s[j] =
          ((1 : ℕ) + 1 : ℝ) ^ (s[j] - 1) * ((1 : ℕ) + 1 : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ s[j]), pow_succ]
      have hdiv_lt : MultipleZeta.unsignedHarmonicStar ((1 : ℕ) + 1)
          (List.replicate (s.length - (j + 1)) 1) / ((1 : ℕ) + 1 : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast unsignedHarmonicStar_replicate_one_lt (m := 2) (r := s.length - (j + 1))
          le_rfl (by omega)
      have hsplit_eq : (1 / (((1 : ℕ) + 1 : ℝ) ^ s[j])) *
            MultipleZeta.unsignedHarmonicStar ((1 : ℕ) + 1)
              (List.replicate (s.length - (j + 1)) 1) =
          (MultipleZeta.unsignedHarmonicStar ((1 : ℕ) + 1)
            (List.replicate (s.length - (j + 1)) 1) / ((1 : ℕ) + 1 : ℝ)) *
            (1 / (((1 : ℕ) + 1 : ℝ) ^ (s[j] - 1))) := by
        rw [hpow, one_div, one_div, mul_inv]
        ring
      have hpow_pos : (0 : ℝ) < 1 / (((1 : ℕ) + 1 : ℝ) ^ (s[j] - 1)) := by positivity
      rw [hsplit_eq]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hdiv_lt hpow_pos
    · have hlen_eq : s.length - (j + 1) = 0 := by omega
      rw [hlen_eq, List.replicate_zero, MultipleZeta.unsignedHarmonicStar_nil, mul_one]
      have hpow_lt : (2 : ℝ) ^ (s[j] - 1) < (2 : ℝ) ^ s[j] :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      have htwo : ((1 : ℕ) + 1 : ℝ) = 2 := by norm_num
      rw [htwo]
      exact one_div_lt_one_div_of_lt (by positivity) hpow_lt
  let prefList : List ℕ := List.ofFn (fun i : Fin (j + 1) ↦
    if i.1 = j then s[j] - 1 else s[i.1]'(by omega))
  have hpref_adm := isAdmissibleIndex_decrementAt hs hjs h2sj hhead
  have hlen_pref : prefList.length = j + 1 := List.length_ofFn
  have hprod_pref : ∀ n₀ : {n : Fin (j + 1) → ℕ // Antitone n},
      (∏ i : Fin (j + 1),
          1 / ((n₀.1 i + 1 : ℝ) ^ (prefList[i.1]'(by rw [hlen_pref]; exact i.2)))) =
        rhsTerm n₀ := by
    intro n₀
    rw [Fin.prod_univ_castSucc]
    dsimp only [rhsTerm]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hidx : prefList[i.1]'(by simp [prefList]) = s[i.1] := by
        simp only [prefList, List.getElem_ofFn, ne_of_lt i.2, ↓reduceIte]
      simp only [Fin.val_castSucc, hidx]
    · have hidx : prefList[j]'(by simp [prefList]) = s[j] - 1 := by
        simp only [prefList, List.getElem_ofFn, ↓reduceIte]
      simp only [Fin.val_last, hidx]
  have hrhs_eq : (∑' n₀, rhsTerm n₀) = MultipleZeta.multipleZetaStar prefList := by
    rw [multipleZetaStar_eq_ofFn hlen_pref]
    exact tsum_congr fun n₀ ↦ (hprod_pref n₀).symm
  have hsum_rhs : Summable rhsTerm :=
    (summable_of_multipleZetaStar_length hpref_adm hlen_pref).congr hprod_pref
  have hlhs_le : MultipleZeta.multipleZetaStar s ≤ ∑' n₀, lhsTerm n₀ := by
    rw [MultipleZeta.multipleZetaStar_def]
    have hg_eq : ∀ n₀ : {n : Fin (j + 1) → ℕ // Antitone n},
        (∑' m : MultipleZeta.BoundedAntitone (s.length - (j + 1)) (n₀.1 (Fin.last j)),
          g ((antitoneSplitAtEquiv j s.length hjs).symm ⟨n₀, m⟩)) = lhsTerm n₀ := by
      intro n₀
      rw [tsum_fintype]
      dsimp only [lhsTerm]
      rw [← sum_boundedAntitone_one (n₀.1 (Fin.last j)) (s.length - (j + 1)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [g]
      have h1 : (∏ i : Fin j, 1 / ((((antitoneSplitAtEquiv j s.length hjs).symm ⟨n₀, m⟩).1
            ⟨i.1, by omega⟩ + 1 : ℝ) ^ s[i.1])) =
          ∏ i : Fin j, 1 / ((n₀.1 i.castSucc + 1 : ℝ) ^ s[i.1]) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [antitoneSplitAtEquiv_symm_le hjs n₀ m (show (⟨i.1, _⟩ : Fin s.length).1 ≤ j from
          le_of_lt i.2)]
        rfl
      have h2 : (1 / ((((antitoneSplitAtEquiv j s.length hjs).symm ⟨n₀, m⟩).1
            ⟨j, hjs⟩ + 1 : ℝ) ^ s[j])) =
          1 / ((n₀.1 (Fin.last j) + 1 : ℝ) ^ s[j]) := by
        rw [antitoneSplitAtEquiv_symm_le hjs n₀ m
          (show (⟨j, hjs⟩ : Fin s.length).1 ≤ j from le_rfl)]
        rfl
      have h3 : (∏ i : Fin (s.length - (j + 1)),
            1 / ((((antitoneSplitAtEquiv j s.length hjs).symm ⟨n₀, m⟩).1
              ⟨j + 1 + i.1, by omega⟩ + 1 : ℝ) ^ 1)) =
          ∏ i : Fin (s.length - (j + 1)), 1 / (((m.1 i : ℕ) + 1 : ℝ) ^ 1) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [antitoneSplitAtEquiv_symm_gt hjs n₀ m
          (show j < (⟨j + 1 + i.1, by omega⟩ : Fin s.length).1 by dsimp only; omega)]
        congr 2
        refine congrArg (fun u ↦ ((m.1 u : ℕ) : ℝ) + 1) (Fin.ext ?_)
        change j + 1 + i.1 - (j + 1) = i.1
        omega
      rw [h1, h2, h3]
    have hg_nonneg : ∀ p, 0 ≤ g ((antitoneSplitAtEquiv j s.length hjs).symm p) := by
      intro p
      dsimp only [g]
      refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity))
        (Finset.prod_nonneg fun _ _ ↦ by positivity)
    have hsum_g : Summable g := by
      rw [← (antitoneSplitAtEquiv j s.length hjs).symm.summable_iff]
      refine (summable_sigma_of_nonneg hg_nonneg).mpr
        ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
      change Summable (fun x : {n : Fin (j + 1) → ℕ // Antitone n} ↦
        ∑' y : MultipleZeta.BoundedAntitone (s.length - (j + 1)) (x.1 (Fin.last j)),
          g ((antitoneSplitAtEquiv j s.length hjs).symm ⟨x, y⟩))
      simp_rw [hg_eq]
      exact hsum_rhs.of_nonneg_of_le
        (fun x ↦ mul_nonneg
          (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity))
          (MultipleZeta.unsignedHarmonicStar_nonneg _ _))
        hterm_le
    calc
      (∑' n : {n : Fin s.length → ℕ // Antitone n}, f n) ≤ ∑' n, g n :=
        hsum.tsum_le_tsum hf_le hsum_g
      _ = ∑' p, g ((antitoneSplitAtEquiv j s.length hjs).symm p) :=
        ((antitoneSplitAtEquiv j s.length hjs).symm.tsum_eq g).symm
      _ = ∑' n₀, ∑' m, g ((antitoneSplitAtEquiv j s.length hjs).symm ⟨n₀, m⟩) :=
        tsum_sigma_of_nonneg' hg_nonneg (fun _ ↦ (hasSum_fintype _).summable)
      _ = _ := tsum_congr hg_eq
  have hsum_lhs : Summable lhsTerm :=
    hsum_rhs.of_nonneg_of_le
      (fun x ↦ mul_nonneg
        (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity))
        (MultipleZeta.unsignedHarmonicStar_nonneg _ _))
      hterm_le
  have hstrict : (∑' n₀, lhsTerm n₀) < ∑' n₀, rhsTerm n₀ :=
    hsum_lhs.tsum_lt_tsum hterm_le hterm_lt hsum_rhs
  exact lt_of_lt_of_le (lt_of_le_of_lt hlhs_le hstrict) hrhs_eq.le

/-- Strict order monotonicity: if $s, t \in \mathcal{S}$ satisfy $s \succ t$,
then $\zeta^\star(t) < \zeta^\star(s)$. -/
theorem multipleZetaStar_gt_of_indexGt {s t : List ℕ} (hs : IsAdmissibleIndex s)
    (ht : IsAdmissibleIndex t) (hgt : IndexGt s t) :
    MultipleZeta.multipleZetaStar t < MultipleZeta.multipleZetaStar s := by
  rcases hgt with ⟨hlen, hpref⟩ | ⟨j, hjs, hjt, heq, hlt⟩
  · have htake : s.take t.length = t := by
      refine List.ext_getElem (by simp [Nat.le_of_lt hlen]) fun i h1 h2 ↦ ?_
      rw [List.getElem_take]
      exact hpref i h2
    have hsplit : s = t ++ s.drop t.length := by
      conv_lhs => rw [← List.take_append_drop t.length s, htake]
    have hdrop_ne : s.drop t.length ≠ [] := by
      intro hemp
      have hlen0 : (s.drop t.length).length = 0 := by simp [hemp]
      rw [List.length_drop] at hlen0
      omega
    rcases List.exists_cons_of_ne_nil hdrop_ne with ⟨a, rest, hdrop_eq⟩
    have ha : 1 ≤ a := hs.one_le_mem (List.mem_of_mem_drop (hdrop_eq ▸ List.mem_cons_self))
    have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦
      hs.one_le_mem (List.mem_of_mem_drop (hdrop_eq ▸ List.mem_cons_of_mem a hx))
    rw [hsplit, hdrop_eq]
    calc
      MultipleZeta.multipleZetaStar t < MultipleZeta.multipleZetaStar (t ++ [a]) :=
        multipleZetaStar_lt_append_singleton ht ha
      _ ≤ MultipleZeta.multipleZetaStar ((t ++ [a]) ++ rest) :=
        multipleZetaStar_le_append (ht.append_singleton ha) hrest
      _ = MultipleZeta.multipleZetaStar (t ++ a :: rest) := by simp
  · have h1sj : 1 ≤ s[j] := hs.one_le_mem (List.getElem_mem _)
    have h2tj : 2 ≤ t[j] := by omega
    have hhead_tj : j = 0 → 3 ≤ t[j] := by
      rintro rfl
      have h2s0 : 2 ≤ s[0] := by
        rw [← List.head_eq_getElem_zero hs.ne_nil]
        exact hs.two_le_head hs.ne_nil
      omega
    have hlt_pred := multipleZetaStar_tail_bound ht hjt h2tj hhead_tj
    let prefList : List ℕ := List.ofFn (fun i : Fin (j + 1) ↦
      if i.1 = j then t[j] - 1 else t[i.1]'(by omega))
    have hpref_adm := isAdmissibleIndex_decrementAt ht hjt h2tj hhead_tj
    have htake_s : s.take (j + 1) = List.ofFn (fun i : Fin (j + 1) ↦
        s[i.1]'(by omega)) := by
      refine List.ext_getElem (by simp [Nat.succ_le_of_lt hjs]) fun i h1 h2 ↦ ?_
      rw [List.getElem_take, List.getElem_ofFn]
    have hdrop_s : ∀ x ∈ s.drop (j + 1), 1 ≤ x :=
      fun x hx ↦ hs.one_le_mem (List.mem_of_mem_drop hx)
    have h_pref_le_take :
        MultipleZeta.multipleZetaStar prefList ≤
          MultipleZeta.multipleZetaStar (s.take (j + 1)) := by
      by_cases h_eq : t[j] - 1 = s[j]
      · have hlist : prefList = s.take (j + 1) := by
          rw [htake_s]
          refine List.ext_getElem (by simp [prefList]) fun i h1 h2 ↦ ?_
          simp only [prefList, List.getElem_ofFn]
          split_ifs with hi
          · subst hi
            exact h_eq
          · exact (heq i (by simp [prefList] at h1; omega)).symm
        rw [hlist]
      · have hlen_pref : prefList.length = j + 1 := List.length_ofFn
        have hlen_take : (s.take (j + 1)).length = j + 1 := by
          simp [Nat.succ_le_of_lt hjs]
        have htake_adm := hs.take (Nat.succ_pos j)
        rw [multipleZetaStar_eq_ofFn hlen_pref, multipleZetaStar_eq_ofFn hlen_take]
        have hsum1 := summable_of_multipleZetaStar_length hpref_adm hlen_pref
        have hsum2 := summable_of_multipleZetaStar_length htake_adm hlen_take
        refine hsum1.tsum_le_tsum (fun n ↦ ?_) hsum2
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
        have hbase : (1 : ℝ) ≤ (n.1 i + 1 : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (n.1 i)]
        have hexp : (s.take (j + 1))[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_take.symm) ≤
            prefList[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_pref.symm) := by
          simp only [List.getElem_take, prefList, List.getElem_ofFn]
          split_ifs with hi
          · have hij : s[i.1] = s[j] := by congr 1
            rw [hij]
            omega
          · exact le_of_eq (heq i.1 (by omega))
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hbase hexp)
    calc
      MultipleZeta.multipleZetaStar t < MultipleZeta.multipleZetaStar prefList := hlt_pred
      _ ≤ MultipleZeta.multipleZetaStar (s.take (j + 1)) := h_pref_le_take
      _ ≤ MultipleZeta.multipleZetaStar (s.take (j + 1) ++ s.drop (j + 1)) :=
        multipleZetaStar_le_append (hs.take (Nat.succ_pos j)) hdrop_s
      _ = MultipleZeta.multipleZetaStar s := by rw [List.take_append_drop]

/-- Order equivalence on $\mathcal{S}$: for $s, t \in \mathcal{S}$,
$s \succ t \iff \zeta^\star(s) > \zeta^\star(t)$. -/
theorem indexGt_iff_multipleZetaStar_lt {s t : List ℕ} (hs : IsAdmissibleIndex s)
    (ht : IsAdmissibleIndex t) :
    IndexGt s t ↔ MultipleZeta.multipleZetaStar t < MultipleZeta.multipleZetaStar s := by
  constructor
  · exact multipleZetaStar_gt_of_indexGt hs ht
  · intro hlt
    rcases indexGt_trichotomy s t with hgt | rfl | hgt'
    · exact hgt
    · exact (lt_irrefl _ hlt).elim
    · exact (lt_asymm hlt (multipleZetaStar_gt_of_indexGt ht hs hgt')).elim

/-- For $s \in \mathcal{S}$ and $k \ge 1$,
$\lim_{r \to +\infty} \zeta^\star(s, k + 1, \{1\}^r) = \zeta^\star(s, k)$. -/
theorem tendsto_multipleZetaStar_append_succ_replicate_one {s : List ℕ}
    (hs : IsAdmissibleIndex s) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun r : ℕ ↦ MultipleZeta.multipleZetaStar (s ++ (k + 1) :: List.replicate r 1))
      atTop (𝓝 (MultipleZeta.multipleZetaStar (s ++ [k]))) := by
  have hsk : IsAdmissibleIndex (s ++ [k]) := hs.append_singleton hk
  let term : ℕ → {n : Fin (s.length + 1) → ℕ // Antitone n} → ℝ :=
    fun r n ↦ (∏ i : Fin s.length, 1 / ((n.1 i.castSucc + 1 : ℝ) ^ s[i])) *
      (1 / ((n.1 (Fin.last s.length) + 1 : ℝ) ^ (k + 1))) *
      MultipleZeta.unsignedHarmonicStar (n.1 (Fin.last s.length) + 1) (List.replicate r 1)
  let limTerm : {n : Fin (s.length + 1) → ℕ // Antitone n} → ℝ :=
    fun n ↦ (∏ i : Fin s.length, 1 / ((n.1 i.castSucc + 1 : ℝ) ^ s[i])) *
      (1 / ((n.1 (Fin.last s.length) + 1 : ℝ) ^ k))
  have hlen : (s ++ [k]).length = s.length + 1 := List.length_append
  have hprod_lim : ∀ n : {n : Fin (s.length + 1) → ℕ // Antitone n},
      (∏ i : Fin (s.length + 1),
          1 / ((n.1 i + 1 : ℝ) ^ ((s ++ [k])[i.1]'(by rw [hlen]; exact i.2)))) =
        limTerm n := by
    intro n
    rw [Fin.prod_univ_castSucc]
    dsimp only [limTerm]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hidx : (s ++ [k])[i.1]'(by omega) = s[i.1] :=
        List.getElem_append_left i.2
      simp only [Fin.val_castSucc, hidx, Fin.getElem_fin]
    · have hidx : (s ++ [k])[s.length]'(by omega) = k := by
        rw [List.getElem_append_right le_rfl]
        simp
      simp only [Fin.val_last, hidx]
  have hsum_bound : Summable limTerm :=
    (summable_of_multipleZetaStar_length hsk hlen).congr hprod_lim
  have hlim_eq : MultipleZeta.multipleZetaStar (s ++ [k]) = ∑' n, limTerm n := by
    rw [multipleZetaStar_eq_ofFn hlen]
    exact tsum_congr hprod_lim
  have hterm_eq : ∀ r : ℕ,
      MultipleZeta.multipleZetaStar (s ++ (k + 1) :: List.replicate r 1) = ∑' n, term r n := by
    intro r
    let L := s ++ (k + 1) :: List.replicate r 1
    have hL_len : L.length = (s.length + 1) + r := by
      simp [L]; omega
    have hs_lt_L : s.length < L.length := by omega
    have hsub_len : L.length - (s.length + 1) = r := by omega
    let eSplit := antitoneSplitAtEquiv s.length L.length hs_lt_L
    have hL_nonneg : ∀ p : Σ n₀ : {n : Fin (s.length + 1) → ℕ // Antitone n},
          MultipleZeta.BoundedAntitone (L.length - (s.length + 1)) (n₀.1 (Fin.last s.length)),
        0 ≤ ∏ i : Fin L.length, 1 / (((eSplit.symm p).1 i + 1 : ℝ) ^ L[i]) := fun _ ↦
      Finset.prod_nonneg fun _ _ ↦ by positivity
    rw [MultipleZeta.multipleZetaStar_def]
    change (∑' n : {n : Fin L.length → ℕ // Antitone n},
      ∏ i : Fin L.length, 1 / ((n.1 i + 1 : ℝ) ^ L[i])) = _
    rw [← eSplit.symm.tsum_eq,
      tsum_sigma_of_nonneg' hL_nonneg (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n₀ ↦ ?_
    rw [tsum_fintype]
    dsimp only [term]
    rw [← sum_boundedAntitone_one (n₀.1 (Fin.last s.length)) r, Finset.mul_sum]
    let eB : MultipleZeta.BoundedAntitone (L.length - (s.length + 1)) (n₀.1 (Fin.last s.length)) ≃
        MultipleZeta.BoundedAntitone r (n₀.1 (Fin.last s.length)) :=
      { toFun := fun m ↦ ⟨fun i ↦ m.1 (i.cast hsub_len.symm), fun _ _ hij ↦ m.2 hij⟩
        invFun := fun m ↦ ⟨fun i ↦ m.1 (i.cast hsub_len), fun _ _ hij ↦ m.2 hij⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← eB.symm.sum_comp]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [prod_split_three hs_lt_L
        (fun i ↦ 1 / (((eSplit.symm ⟨n₀, eB.symm m⟩).1 i + 1 : ℝ) ^ L[i])),
      ← (finCongr hsub_len).prod_comp]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hidx : L[i.1]'(by omega) = s[i.1] := List.getElem_append_left i.2
        rw [antitoneSplitAtEquiv_symm_le hs_lt_L n₀ (eB.symm m)
          (show (⟨i.1, _⟩ : Fin L.length).1 ≤ s.length from le_of_lt i.2)]
        simp only [Fin.getElem_fin, hidx]
        rfl
      · have hidx : L[s.length]'(by omega) = k + 1 := by
          rw [List.getElem_append_right le_rfl]
          simp
        rw [antitoneSplitAtEquiv_symm_le hs_lt_L n₀ (eB.symm m)
          (show (⟨s.length, hs_lt_L⟩ : Fin L.length).1 ≤ s.length from le_rfl)]
        simp only [Fin.getElem_fin, hidx]
        rfl
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi_lt : s.length + 1 + i.1 < L.length := by omega
      have hidx : L[s.length + 1 + i.1]'hi_lt = 1 := by
        rw [List.getElem_append_right (by omega)]
        have hsub : s.length + 1 + i.1 - s.length = i.1 + 1 := by omega
        simp [hsub]
      rw [antitoneSplitAtEquiv_symm_gt hs_lt_L n₀ (eB.symm m)
        (show s.length < (⟨s.length + 1 + i.1, hi_lt⟩ : Fin L.length).1 by dsimp only; omega)]
      simp only [finCongr_apply, Fin.getElem_fin, hidx]
      congr 2
      exact congrArg (fun u ↦ ((m.1 (Fin.cast hsub_len u) : ℕ) : ℝ) + 1)
        (Fin.ext (by dsimp only; omega))
  simp_rw [hterm_eq]
  rw [hlim_eq]
  refine tendsto_tsum_of_dominated_convergence hsum_bound (fun n ↦ ?_) ?_
  · have hpow : (n.1 (Fin.last s.length) + 1 : ℝ) ^ (k + 1) =
        (n.1 (Fin.last s.length) + 1 : ℝ) ^ k * (n.1 (Fin.last s.length) + 1 : ℝ) := pow_succ _ k
    have htend := tendsto_unsignedHarmonicStar_replicate_one (m := n.1 (Fin.last s.length) + 1)
      (Nat.succ_pos _)
    have hmul := Tendsto.const_mul
      ((∏ i : Fin s.length, 1 / ((n.1 i.castSucc + 1 : ℝ) ^ s[i])) *
        (1 / ((n.1 (Fin.last s.length) + 1 : ℝ) ^ (k + 1)))) htend
    have hlim_val :
        ((∏ i : Fin s.length, 1 / ((n.1 i.castSucc + 1 : ℝ) ^ s[i])) *
          (1 / ((n.1 (Fin.last s.length) + 1 : ℝ) ^ (k + 1)))) *
          ((n.1 (Fin.last s.length) + 1 : ℕ) : ℝ) = limTerm n := by
      dsimp only [limTerm]
      rw [hpow]
      have hne : (n.1 (Fin.last s.length) + 1 : ℝ) ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hne]
    rwa [hlim_val] at hmul
  · refine Filter.Eventually.of_forall fun r n ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (MultipleZeta.unsignedHarmonicStar_nonneg _ _))]
    have hpow : (n.1 (Fin.last s.length) + 1 : ℝ) ^ (k + 1) =
        (n.1 (Fin.last s.length) + 1 : ℝ) ^ k * (n.1 (Fin.last s.length) + 1 : ℝ) := pow_succ _ k
    have hdiv : MultipleZeta.unsignedHarmonicStar (n.1 (Fin.last s.length) + 1)
        (List.replicate r 1) / (n.1 (Fin.last s.length) + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast unsignedHarmonicStar_replicate_one_le (n.1 (Fin.last s.length) + 1) r
        (Nat.succ_pos _)
    have hsplit_eq : (1 / ((n.1 (Fin.last s.length) + 1 : ℝ) ^ (k + 1))) *
          MultipleZeta.unsignedHarmonicStar (n.1 (Fin.last s.length) + 1) (List.replicate r 1) =
        (MultipleZeta.unsignedHarmonicStar (n.1 (Fin.last s.length) + 1)
          (List.replicate r 1) / (n.1 (Fin.last s.length) + 1 : ℝ)) *
          (1 / ((n.1 (Fin.last s.length) + 1 : ℝ) ^ k)) := by
      rw [hpow, one_div, one_div, mul_inv]
      ring
    dsimp only [term, limTerm]
    rw [mul_assoc, hsplit_eq]
    calc
      (∏ i : Fin s.length, 1 / ((n.1 i.castSucc + 1 : ℝ) ^ s[i])) *
          ((MultipleZeta.unsignedHarmonicStar (n.1 (Fin.last s.length) + 1)
            (List.replicate r 1) / (n.1 (Fin.last s.length) + 1 : ℝ)) *
            (1 / ((n.1 (Fin.last s.length) + 1 : ℝ) ^ k))) ≤
          (∏ i : Fin s.length, 1 / ((n.1 i.castSucc + 1 : ℝ) ^ s[i])) *
            (1 * (1 / ((n.1 (Fin.last s.length) + 1 : ℝ) ^ k))) := by gcongr
      _ = _ := by rw [one_mul]

/-- For $k \ge 2$, $\lim_{s \to +\infty} \zeta^\star(k + 1, \{1\}^s) = \zeta^\star(k)$. -/
theorem tendsto_multipleZetaStar_singleton_succ_replicate_one {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun s : ℕ ↦ MultipleZeta.multipleZetaStar ((k + 1) :: List.replicate s 1))
      atTop (𝓝 (MultipleZeta.multipleZetaStar [k])) := by
  have hsum_lim : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ k)) := by
    have h := ((Real.summable_nat_pow_inv (p := k)).mpr (by omega)).comp_injective
      (add_left_injective 1)
    simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using h
  have heq_b : ∀ n s : ℕ, MultipleZeta.boundedAntitoneSum n s =
      (1 / (n + 1 : ℝ)) *
        MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate s 1) := by
    intro n s
    rw [MultipleZeta.boundedAntitoneSum_def, MultipleZeta.unsignedHarmonicStar_def]
    congr 1
    let e : MultipleZeta.BoundedAntitone s n ≃
        {u : Fin (List.replicate s 1).length → Fin (n + 1) // Antitone u} :=
      { toFun := fun m ↦ ⟨fun i ↦ m.1 (i.cast List.length_replicate),
          fun _ _ hij ↦ m.2 hij⟩
        invFun := fun u ↦ ⟨fun i ↦ u.1 (i.cast List.length_replicate.symm),
          fun _ _ hij ↦ u.2 hij⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← (finCongr List.length_replicate.symm).prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [e]
  have h_eq : ∀ s : ℕ,
      MultipleZeta.multipleZetaStar ((k + 1) :: List.replicate s 1) =
        ∑' n : ℕ, MultipleZeta.boundedAntitoneSum n s / ((n + 1 : ℝ) ^ k) :=
    MultipleZeta.multipleZetaStar_cons_replicate_eq k
  simp_rw [h_eq, MultipleZeta.multipleZetaStar_singleton]
  refine tendsto_tsum_of_dominated_convergence hsum_lim (fun n ↦ ?_) ?_
  · have hlim_n : Tendsto (fun s : ℕ ↦ MultipleZeta.boundedAntitoneSum n s) atTop (𝓝 1) := by
      simp_rw [heq_b n]
      have ht := Tendsto.const_mul (1 / (n + 1 : ℝ))
        (tendsto_unsignedHarmonicStar_replicate_one (m := n + 1) (Nat.succ_pos _))
      have hne : (n + 1 : ℝ) ≠ 0 := by positivity
      simpa only [Nat.cast_add, Nat.cast_one, one_div_mul_cancel hne] using ht
    simpa only [one_div] using Tendsto.div_const hlim_n ((n + 1 : ℝ) ^ k)
  · refine Filter.Eventually.of_forall fun s n ↦ ?_
    rw [Real.norm_of_nonneg
      (div_nonneg (MultipleZeta.boundedAntitoneSum_nonneg n s) (by positivity))]
    have hle1 : MultipleZeta.boundedAntitoneSum n s ≤ 1 := by
      rw [heq_b n s, one_div, inv_mul_eq_div, div_le_one (by positivity)]
      exact_mod_cast unsignedHarmonicStar_replicate_one_le (n + 1) s (Nat.succ_pos _)
    exact div_le_div_of_nonneg_right hle1 (by positivity)

end FiniteOrderIso

end Papers.arxiv_2503_23286
