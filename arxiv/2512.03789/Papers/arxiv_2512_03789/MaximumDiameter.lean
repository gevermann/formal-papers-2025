module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, Gjergji Zaimi, "Extremal diameters of 3-coloring graphs of trees", arXiv:2512.03789,
   https://arxiv.org/abs/2512.03789. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2512_03789.Basic
public import Papers.arxiv_2512_03789.BalancedLabelings
public import Papers.arxiv_2512_03789.MedianControl

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum 3-Coloring Diameter of Trees

This module formalizes Section 4 (`sec:maximum-3-coloring-diameter`) and Theorem 1.1 part (1)
(`thm:main` (1)) of `arXiv:2512.03789`, proving under standard Lean axioms that for every tree
$T$ on $n \ge 7$ vertices,
$$\mathrm{diam}(\mathcal{C}_3(T)) \le
  \binom{\lceil n/2 \rceil - 1}{2} + \binom{\lfloor n/2 \rfloor + 2}{2},$$
with equality if and only if $T$ is isomorphic to the path graph $P_n$.

## Main declarations

- `Papers.arxiv_2512_03789.extremalInterval`: the contiguous $n$-element integer interval
  $I_n = [2 - \lceil n/2 \rceil, \lfloor n/2 \rfloor + 1] \cap \mathbb{Z}$.
- `Papers.arxiv_2512_03789.maxThreeColoringDiam`: the upper bound
  $\binom{\lceil n/2 \rceil - 1}{2} + \binom{\lfloor n/2 \rfloor + 2}{2}$.
- `Papers.arxiv_2512_03789.sum_abs_extremalInterval`: identity
  $\sum_{x \in I_n} |x| = \binom{\lceil n/2 \rceil - 1}{2} + \binom{\lfloor n/2 \rfloor + 2}{2}$.
- `Papers.arxiv_2512_03789.iso_pathGraph_of_image_eq_extremalInterval`: any $n$-vertex tree
  admitting an integer labeling with image $I_n$ is isomorphic to $P_n$ (`lem:path-unique`).
- `Papers.arxiv_2512_03789.pathExtremalLabeling` and
  `Papers.arxiv_2512_03789.pathGraph_balanced_labeling`: canonical sequential balanced labeling
  of $P_n$ with image $I_n$.
- `Papers.arxiv_2512_03789.diam_threeColoringGraph_pathGraph`,
  `Papers.arxiv_2512_03789.diam_threeColoringGraph_le_maxThreeColoringDiam`, and
  `Papers.arxiv_2512_03789.diam_threeColoringGraph_eq_maxThreeColoringDiam_iff`: exact
  3-coloring diameter of $P_n$ and extremal characterization among $n$-vertex trees (`thm:path`,
  `thm:main` (1)).

## Source correspondence

- Section 1 (`3-coloring-diameter-v2.tex`, lines 79--84): `thm:main` (1).
- Section 4 (`3-coloring-diameter-v2.tex`, lines 406--503): `lem:path-unique` and `thm:path`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_03789

open SimpleGraph Finset

section ExtremalInterval

/-- The contiguous $n$-element integer interval
$I_n = [2 - \lceil n/2 \rceil, \lfloor n/2 \rfloor + 1] \cap \mathbb{Z}$. -/
def extremalInterval (n : ℕ) : Finset ℤ :=
  Finset.Icc (2 - (((n + 1) / 2 : ℕ) : ℤ)) (((n / 2 : ℕ) : ℤ) + 1)

@[simp, grind =]
lemma mem_extremalInterval_iff (n : ℕ) (x : ℤ) :
    x ∈ extremalInterval n ↔
      2 - (((n + 1) / 2 : ℕ) : ℤ) ≤ x ∧ x ≤ ((n / 2 : ℕ) : ℤ) + 1 :=
  Finset.mem_Icc

/-- The extremal interval $I_n$ has cardinality `n`. -/
lemma card_extremalInterval (n : ℕ) : (extremalInterval n).card = n := by
  simp only [extremalInterval, Int.card_Icc]
  omega

/-- The maximum 3-coloring diameter formula
$\binom{\lceil n/2 \rceil - 1}{2} + \binom{\lfloor n/2 \rfloor + 2}{2}$. -/
def maxThreeColoringDiam (n : ℕ) : ℕ :=
  Nat.choose ((n + 1) / 2 - 1) 2 + Nat.choose (n / 2 + 2) 2

lemma maxThreeColoringDiam_def (n : ℕ) :
    maxThreeColoringDiam n =
      Nat.choose ((n + 1) / 2 - 1) 2 + Nat.choose (n / 2 + 2) 2 :=
  rfl

private lemma sum_range_id_eq_choose_two (m : ℕ) :
    ∑ k ∈ Finset.range m, k = Nat.choose m 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- The sum of absolute values over $I_n$ equals
$\binom{\lceil n/2 \rceil - 1}{2} + \binom{\lfloor n/2 \rfloor + 2}{2}$ for all $n \ge 1$. -/
theorem sum_abs_extremalInterval (n : ℕ) (hn : 1 ≤ n) :
    ∑ x ∈ extremalInterval n, x.natAbs = maxThreeColoringDiam n := by
  let a : ℕ := (n + 1) / 2
  let b : ℕ := n / 2
  have ha : 1 ≤ a := by dsimp [a]; omega
  let sNeg : Finset ℤ := (Finset.range (a - 1)).image fun k : ℕ ↦ -(k : ℤ)
  let sPos : Finset ℤ := (Finset.Ico 1 (b + 2)).image fun k : ℕ ↦ (k : ℤ)
  have hdisj : Disjoint sNeg sPos := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [sNeg, sPos, Finset.mem_image, Finset.mem_Ico] at hx1 hx2
    obtain ⟨k₁, _, rfl⟩ := hx1
    obtain ⟨k₂, ⟨hk₂, _⟩, h2⟩ := hx2
    omega
  have hunion : sNeg ∪ sPos = extremalInterval n := by
    ext x
    simp only [sNeg, sPos, extremalInterval, Finset.mem_union, Finset.mem_image,
      Finset.mem_range, Finset.mem_Ico, Finset.mem_Icc]
    dsimp [a, b]
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
    · rintro ⟨hx1, hx2⟩
      rcases le_or_gt x 0 with hx0 | hx0
      · left
        refine ⟨(-x).toNat, by omega, by omega⟩
      · right
        refine ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
  have hsumNeg : ∑ x ∈ sNeg, x.natAbs = Nat.choose (a - 1) 2 := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    exact sum_range_id_eq_choose_two (a - 1)
  have hsumPos : ∑ x ∈ sPos, x.natAbs = Nat.choose (b + 2) 2 := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
    simp only [Int.natAbs_natCast]
    have hins : insert 0 (Finset.Ico 1 (b + 2)) = Finset.range (b + 2) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]
      omega
    have hnotmem : (0 : ℕ) ∉ Finset.Ico 1 (b + 2) := by simp
    have h0 : ∑ k ∈ Finset.range (b + 2), k = ∑ k ∈ Finset.Ico 1 (b + 2), k := by
      rw [← hins, Finset.sum_insert hnotmem, zero_add]
    rw [← h0]
    exact sum_range_id_eq_choose_two (b + 2)
  rw [← hunion, Finset.sum_union hdisj, hsumNeg, hsumPos, maxThreeColoringDiam]

end ExtremalInterval

section PathUniquenessAndRealization

/-- Uniqueness of the path graph (`lem:path-unique`): if a tree $T$ on $n$ vertices admits an
integer labeling $h \colon V(T) \to \mathbb{Z}$ whose image equals $I_n$, then $T \simeq_g P_n$. -/
theorem iso_pathGraph_of_image_eq_extremalInterval {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} (hcard : Fintype.card V = n)
    {h : V → ℤ} (hh : IsLabeling T h) (him : Finset.univ.image h = extremalInterval n) :
    Nonempty (T ≃g SimpleGraph.pathGraph n) := by
  let _ : Nonempty V := hT.connected.nonempty
  have hn : 1 ≤ n := by
    have : 0 < Fintype.card V := Fintype.card_pos
    omega
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let L : ℤ := 2 - (((n + 1) / 2 : ℕ) : ℤ)
  have hmem_I : ∀ v : V, L ≤ h v ∧ h v ≤ L + (n : ℤ) - 1 := by
    intro v
    have hv : h v ∈ extremalInterval n := by
      rw [← him]
      exact Finset.mem_image_of_mem h (Finset.mem_univ v)
    rw [mem_extremalInterval_iff] at hv
    dsimp [L]
    omega
  let f : V → Fin n := fun v ↦ ⟨(h v - L).toNat, by have := hmem_I v; omega⟩
  have hf_surj : Function.Surjective f := by
    intro i
    have hi : L + (i.val : ℤ) ∈ extremalInterval n := by
      rw [mem_extremalInterval_iff]
      dsimp [L]
      omega
    rw [← him, Finset.mem_image] at hi
    obtain ⟨v, _, hv⟩ := hi
    refine ⟨v, Fin.ext ?_⟩
    dsimp [f]
    omega
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨hf_surj, by simp [hcard]⟩
  let e : V ≃ Fin n := Equiv.ofBijective f hf_bij
  have he_val : ∀ v : V, h v = L + ((e v).val : ℤ) := by
    intro v
    have hv := hmem_I v
    change h v = L + (((h v - L).toNat : ℕ) : ℤ)
    omega
  let T' : SimpleGraph (Fin n) := SimpleGraph.comap e.symm T
  let eIso : T ≃g T' := {
    toEquiv := e
    map_rel_iff' := by simp [T']
  }
  have hT'_conn : T'.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p⟩ := hT.connected (e.symm a) (e.symm b)
    exact ⟨(p.map eIso.toHom).copy (by simp [eIso]) (by simp [eIso])⟩
  have hT'_le : T' ≤ SimpleGraph.pathGraph n := by
    intro a b hab
    rw [SimpleGraph.comap_adj] at hab
    have hne_v : e.symm a ≠ e.symm b := T.ne_of_adj hab
    have hne : a.val ≠ b.val := fun hval ↦ hne_v (congrArg e.symm (Fin.ext hval))
    have hadj := hh hab
    have ha := he_val (e.symm a)
    have hb := he_val (e.symm b)
    rw [e.apply_symm_apply] at ha hb
    rw [SimpleGraph.pathGraph_adj]
    rw [abs_le] at hadj
    omega
  have htree_pn : (SimpleGraph.pathGraph n).IsTree :=
    (SimpleGraph.isTree_pathGraph (n := n)).mpr (by omega)
  have hmin := SimpleGraph.isTree_iff_minimal_connected.mp htree_pn
  have heq : T' = SimpleGraph.pathGraph n := hmin.eq_of_le hT'_conn hT'_le
  refine ⟨{
    toEquiv := e
    map_rel_iff' := by
      intro a b
      have h1 : T'.Adj (e a) (e b) ↔ T.Adj a b := by simp [T', SimpleGraph.comap_adj]
      rwa [heq] at h1
  }⟩

/-- The canonical sequential integer labeling of `pathGraph n` with image $I_n$. -/
def pathExtremalLabeling (n : ℕ) (i : Fin n) : ℤ :=
  2 - (((n + 1) / 2 : ℕ) : ℤ) + (i.val : ℤ)

lemma pathExtremalLabeling_apply (n : ℕ) (i : Fin n) :
    pathExtremalLabeling n i = 2 - (((n + 1) / 2 : ℕ) : ℤ) + (i.val : ℤ) :=
  rfl

/-- `pathExtremalLabeling n` is a valid labeling of `pathGraph n`. -/
lemma pathExtremalLabeling_isLabeling (n : ℕ) :
    IsLabeling (SimpleGraph.pathGraph n) (pathExtremalLabeling n) := by
  intro u v huv
  rw [SimpleGraph.pathGraph_adj] at huv
  simp only [pathExtremalLabeling]
  rw [abs_le]
  omega

/-- The image of `pathExtremalLabeling n` is $I_n$. -/
lemma image_pathExtremalLabeling (n : ℕ) :
    Finset.univ.image (pathExtremalLabeling n) = extremalInterval n := by
  ext x
  simp only [pathExtremalLabeling, extremalInterval, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_Icc]
  constructor
  · rintro ⟨i, rfl⟩
    omega
  · rintro ⟨hx1, hx2⟩
    refine ⟨⟨(x - (2 - (((n + 1) / 2 : ℕ) : ℤ))).toNat, by omega⟩, ?_⟩
    dsimp only
    omega

/-- The $L_1$-norm of `pathExtremalLabeling n` is `maxThreeColoringDiam n` for $n \ge 1$. -/
lemma l1Norm_pathExtremalLabeling (n : ℕ) (hn : 1 ≤ n) :
    l1Norm (pathExtremalLabeling n) = maxThreeColoringDiam n := by
  have hinj : Function.Injective (pathExtremalLabeling n) := by
    intro i j hij
    simp only [pathExtremalLabeling] at hij
    exact Fin.ext (by omega)
  rw [l1Norm_def, ← Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
    image_pathExtremalLabeling, sum_abs_extremalInterval n hn]

private lemma countGe_pathExtremalLabeling (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (ht : 1 ≤ t) :
    countGe (pathExtremalLabeling n) t = ((n / 2 : ℕ) + 2 - t.toNat) := by
  classical
  have hinj : Function.Injective (pathExtremalLabeling n) := by
    intro i j hij
    simp only [pathExtremalLabeling] at hij
    exact Fin.ext (by omega)
  rw [countGe_def, ← Finset.card_image_of_injective _ hinj]
  have him : (Finset.univ.filter fun v ↦ t ≤ pathExtremalLabeling n v).image
      (pathExtremalLabeling n) = Finset.Icc t (((n / 2 : ℕ) : ℤ) + 1) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simp only [pathExtremalLabeling] at hi ⊢
      omega
    · rintro ⟨hx1, hx2⟩
      refine ⟨⟨(x - (2 - (((n + 1) / 2 : ℕ) : ℤ))).toNat, by omega⟩, ?_, ?_⟩ <;>
        simp only [pathExtremalLabeling] <;> omega
  rw [him, Int.card_Icc]
  omega

/-- `pathExtremalLabeling n` is a balanced labeling of `pathGraph n` for every $n \ge 1$. -/
theorem pathGraph_balanced_labeling (n : ℕ) (hn : 1 ≤ n) :
    IsBalanced (SimpleGraph.pathGraph n) (pathExtremalLabeling n) := by
  rw [isBalanced_iff_le_sub_three_and_add_three]
  refine ⟨pathExtremalLabeling_isLabeling n, ?_, ?_⟩
  · set h := pathExtremalLabeling n
    have hfd1 := forwardDiff_eq h (-1)
    have hfd2 := forwardDiff_eq h (-2)
    have hfd3 := forwardDiff_eq h (-3)
    simp only [neg_neg, Fintype.card_fin] at hfd1 hfd2 hfd3
    rw [countGe_pathExtremalLabeling n hn 1 (by omega)] at hfd1
    rw [countGe_pathExtremalLabeling n hn 2 (by omega)] at hfd2
    rw [countGe_pathExtremalLabeling n hn 3 (by omega)] at hfd3
    have hsum : (shiftNorm h 0 : ℤ) - (shiftNorm h (-3) : ℤ) =
        forwardDiff h (-1) + forwardDiff h (-2) + forwardDiff h (-3) := by
      simp only [forwardDiff_def]
      norm_num
    rw [shiftNorm_zero] at hsum
    change l1Norm h ≤ shiftNorm h (-3)
    omega
  · set h := pathExtremalLabeling n
    have hfd0 := forwardDiff_eq h 0
    simp only [neg_zero, Fintype.card_fin] at hfd0
    have hge01 : countGe h 1 ≤ countGe h 0 := by
      refine Finset.card_le_card fun v hv ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      omega
    rw [countGe_pathExtremalLabeling n hn 1 (by omega)] at hge01
    have h0 : 0 ≤ forwardDiff h 0 := by omega
    have h1 : 0 ≤ forwardDiff h 1 := h0.trans (forwardDiff_mono h 0 1 (by omega))
    have h2 : 0 ≤ forwardDiff h 2 := h0.trans (forwardDiff_mono h 0 2 (by omega))
    have hsum : (shiftNorm h 3 : ℤ) - (shiftNorm h 0 : ℤ) =
        forwardDiff h 0 + forwardDiff h 1 + forwardDiff h 2 := by
      simp only [forwardDiff_def]
      norm_num
    rw [shiftNorm_zero] at hsum
    change l1Norm h ≤ shiftNorm h 3
    omega

/-- For every $n \ge 1$,
$\mathrm{diam}(\mathcal{C}_3(P_n)) \ge \mathrm{maxThreeColoringDiam}(n)$. -/
theorem maxThreeColoringDiam_le_diam_pathGraph (n : ℕ) (hn : 1 ≤ n) :
    maxThreeColoringDiam n ≤ (threeColoringGraph (SimpleGraph.pathGraph n)).diam := by
  rw [← l1Norm_pathExtremalLabeling n hn]
  exact l1Norm_le_diam_of_isBalanced (SimpleGraph.isTree_pathGraph.mpr (by omega))
    (pathGraph_balanced_labeling n hn)

end PathUniquenessAndRealization

section FlatteningAndMedianCases

private lemma sum_le_sum_Ico_and_image_eq_of_cont {α : Type*}
    (m : ℕ) (S : Finset α) (hm : S.card = m) (g : α → ℕ) (c : ℕ)
    (hge : ∀ v ∈ S, c ≤ g v)
    (hcont : ∀ v ∈ S, ∀ k : ℕ, c ≤ k → k ≤ g v → ∃ u ∈ S, g u = k) :
    ∑ v ∈ S, g v ≤ ∑ i ∈ Finset.Ico c (c + m), i ∧
      (∑ v ∈ S, g v = ∑ i ∈ Finset.Ico c (c + m), i → S.image g = Finset.Ico c (c + m)) := by
  classical
  induction m generalizing S with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hm
    subst hS0
    simp
  | succ m ih =>
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S g hS_ne
    have hsub_ico : Finset.Ico c (g a + 1) ⊆ S.image g := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      obtain ⟨u, hu, rfl⟩ := hcont a ha k hk.1 (by omega)
      exact Finset.mem_image_of_mem g hu
    have hga_le : g a ≤ c + m := by
      have hcard_le := Finset.card_le_card hsub_ico
      have him_le : (S.image g).card ≤ S.card := Finset.card_image_le
      have hca := hge a ha
      simp only [Nat.card_Ico] at hcard_le
      omega
    let S' : Finset α := S.erase a
    have hS'_card : S'.card = m := by
      rw [Finset.card_erase_of_mem ha, hm]
      omega
    have hge' : ∀ v ∈ S', c ≤ g v := fun v hv ↦ hge v (Finset.mem_of_mem_erase hv)
    have hcont' : ∀ v ∈ S', ∀ k : ℕ, c ≤ k → k ≤ g v → ∃ u ∈ S', g u = k := by
      intro v hv k hck hkv
      have hvS : v ∈ S := Finset.mem_of_mem_erase hv
      have hga_v : g v ≤ g a := hmax v hvS
      by_cases hka : k = g a
      · exact ⟨v, hv, by omega⟩
      · obtain ⟨u, huS, huk⟩ := hcont v hvS k hck hkv
        have hua : u ≠ a := fun h ↦ hka (by rw [← huk, h])
        exact ⟨u, Finset.mem_erase.mpr ⟨hua, huS⟩, huk⟩
    obtain ⟨ih_le, ih_eq⟩ := ih S' hS'_card hge' hcont'
    have hsplit_S : ∑ v ∈ S, g v = ∑ v ∈ S', g v + g a := by
      rw [← Finset.add_sum_erase S g ha, add_comm]
    have hsplit_Ico : ∑ i ∈ Finset.Ico c (c + (m + 1)), i =
        (∑ i ∈ Finset.Ico c (c + m), i) + (c + m) := by
      have hins : insert (c + m) (Finset.Ico c (c + m)) = Finset.Ico c (c + (m + 1)) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      have hnotmem : c + m ∉ Finset.Ico c (c + m) := by simp
      rw [← hins, Finset.sum_insert hnotmem, add_comm]
    refine ⟨by omega, fun heq ↦ ?_⟩
    have hga_eq : g a = c + m := by omega
    have hS'_sum_eq : ∑ v ∈ S', g v = ∑ i ∈ Finset.Ico c (c + m), i := by omega
    have him' : S'.image g = Finset.Ico c (c + m) := ih_eq hS'_sum_eq
    have hS_ins : insert a S' = S := Finset.insert_erase ha
    rw [← hS_ins, Finset.image_insert, him', hga_eq]
    ext k
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega

private lemma sum_Icc_natAbs_nonpos (q : ℕ) :
    ∑ i ∈ Finset.Icc (1 - (q : ℤ)) 0, i.natAbs = ∑ i ∈ Finset.Ico 0 q, i := by
  let s : Finset ℤ := (Finset.Ico 0 q).image fun k : ℕ ↦ -(k : ℤ)
  have hs_eq : s = Finset.Icc (1 - (q : ℤ)) 0 := by
    ext x
    simp only [s, Finset.mem_image, Finset.mem_Ico, zero_le, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · rintro ⟨hx1, hx2⟩; exact ⟨(-x).toNat, by omega, by omega⟩
  rw [← hs_eq, Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
  simp only [Int.natAbs_neg, Int.natAbs_natCast]

private lemma image_filter_le_zero_eq_Icc {V : Type*} [Fintype V]
    (h : V → ℤ) (q : ℕ)
    (him : (Finset.univ.filter fun v ↦ h v ≤ 0).image (fun v ↦ (h v).natAbs) = Finset.Ico 0 q) :
    (Finset.univ.filter fun v ↦ h v ≤ 0).image h = Finset.Icc (1 - (q : ℤ)) 0 := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hmem : (h v).natAbs ∈ Finset.Ico 0 q := by
      rw [← him]
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩
    rw [Finset.mem_Ico] at hmem
    omega
  · rintro ⟨hx1, hx2⟩
    have hmem : x.natAbs ∈ Finset.Ico 0 q := by
      rw [Finset.mem_Ico]
      omega
    rw [← him, Finset.mem_image] at hmem
    obtain ⟨v, hv, hhv⟩ := hmem
    rw [Finset.mem_filter] at hv
    exact ⟨v, hv.2, by omega⟩

private lemma image_filter_ge_two_eq_Icc {V : Type*} [Fintype V]
    (h : V → ℤ) (p : ℕ)
    (him : (Finset.univ.filter fun v ↦ 2 ≤ h v).image (fun v ↦ (h v).natAbs) =
      Finset.Ico 2 (2 + p)) :
    (Finset.univ.filter fun v ↦ 2 ≤ h v).image h = Finset.Icc (2 : ℤ) ((p : ℤ) + 1) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hmem : (h v).natAbs ∈ Finset.Ico 2 (2 + p) := by
      rw [← him]
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩
    rw [Finset.mem_Ico] at hmem
    omega
  · rintro ⟨hx1, hx2⟩
    have hmem : x.natAbs ∈ Finset.Ico 2 (2 + p) := by
      rw [Finset.mem_Ico]
      omega
    rw [← him, Finset.mem_image] at hmem
    obtain ⟨v, hv, hhv⟩ := hmem
    rw [Finset.mem_filter] at hv
    exact ⟨v, hv.2, by omega⟩

private lemma l1Norm_split_one {V : Type*} [Fintype V] (h : V → ℤ) :
    (l1Norm h : ℤ) =
      (∑ v ∈ Finset.univ.filter fun v ↦ h v ≤ 0, ((h v).natAbs : ℤ)) +
      (labelMultiplicity h 1 : ℤ) +
      (∑ v ∈ Finset.univ.filter fun v ↦ 2 ≤ h v, ((h v).natAbs : ℤ)) := by
  classical
  have hpt : ∀ v : V, ((h v).natAbs : ℤ) =
      (if h v ≤ 0 then ((h v).natAbs : ℤ) else 0) +
      (if h v = 1 then 1 else 0) +
      (if 2 ≤ h v then ((h v).natAbs : ℤ) else 0) := by
    intro v
    split_ifs <;> omega
  rw [l1Norm_def, Nat.cast_sum, Finset.sum_congr rfl fun v _ ↦ hpt v]
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one, labelMultiplicity_def]

private lemma l1Norm_split_two {V : Type*} [Fintype V] (h : V → ℤ) :
    (l1Norm h : ℤ) =
      (∑ v ∈ Finset.univ.filter fun v ↦ h v ≤ 1, ((h v).natAbs : ℤ)) +
      2 * (labelMultiplicity h 2 : ℤ) +
      (∑ v ∈ Finset.univ.filter fun v ↦ 3 ≤ h v, ((h v).natAbs : ℤ)) := by
  classical
  have hpt : ∀ v : V, ((h v).natAbs : ℤ) =
      (if h v ≤ 1 then ((h v).natAbs : ℤ) else 0) +
      (if h v = 2 then 2 else 0) +
      (if 3 ≤ h v then ((h v).natAbs : ℤ) else 0) := by
    intro v
    split_ifs <;> omega
  rw [l1Norm_def, Nat.cast_sum, Finset.sum_congr rfl fun v _ ↦ hpt v]
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    labelMultiplicity_def]
  ring

private lemma extremalInterval_split_one (n p q : ℕ) (hn : 1 ≤ n)
    (hp : p ≤ n / 2) (hq : q ≤ (n + 1) / 2 - 1) :
    (maxThreeColoringDiam n : ℤ) =
      (∑ i ∈ Finset.Icc (2 - (((n + 1) / 2 : ℕ) : ℤ)) (-(q : ℤ)), ((i.natAbs : ℤ) - 1)) +
      (∑ i ∈ Finset.Icc (1 - (q : ℤ)) 0, (i.natAbs : ℤ)) +
      ((n : ℤ) - (p : ℤ) - (q : ℤ)) +
      (∑ i ∈ Finset.Icc (2 : ℤ) ((p : ℤ) + 1), (i.natAbs : ℤ)) +
      (∑ i ∈ Finset.Icc ((p : ℤ) + 2) (((n / 2 : ℕ) : ℤ) + 1), ((i.natAbs : ℤ) - 1)) := by
  let L : ℤ := 2 - (((n + 1) / 2 : ℕ) : ℤ)
  let R : ℤ := ((n / 2 : ℕ) : ℤ) + 1
  have hsum : (maxThreeColoringDiam n : ℤ) = ∑ x ∈ Finset.Icc L R, (x.natAbs : ℤ) := by
    rw [← sum_abs_extremalInterval n hn, extremalInterval, Nat.cast_sum]
  have hpt : ∀ x ∈ Finset.Icc L R, (x.natAbs : ℤ) =
      (if L ≤ x ∧ x ≤ -(q : ℤ) then (x.natAbs : ℤ) else 0) +
      (if 1 - (q : ℤ) ≤ x ∧ x ≤ 0 then (x.natAbs : ℤ) else 0) +
      (if x = 1 then 1 else 0) +
      (if (2 : ℤ) ≤ x ∧ x ≤ (p : ℤ) + 1 then (x.natAbs : ℤ) else 0) +
      (if (p : ℤ) + 2 ≤ x ∧ x ≤ R then (x.natAbs : ℤ) else 0) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    dsimp [L, R] at hx ⊢
    split_ifs <;> omega
  have hf1 : (Finset.Icc L R).filter (fun x ↦ L ≤ x ∧ x ≤ -(q : ℤ)) = Finset.Icc L (-(q : ℤ)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; dsimp [L, R]; omega
  have hf2 : (Finset.Icc L R).filter (fun x ↦ 1 - (q : ℤ) ≤ x ∧ x ≤ 0) =
      Finset.Icc (1 - (q : ℤ)) 0 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; dsimp [L, R]; omega
  have hf3 : (Finset.Icc L R).filter (fun x ↦ x = 1) = {1} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; dsimp [L, R]; omega
  have hf4 : (Finset.Icc L R).filter (fun x ↦ (2 : ℤ) ≤ x ∧ x ≤ (p : ℤ) + 1) =
      Finset.Icc (2 : ℤ) ((p : ℤ) + 1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; dsimp [L, R]; omega
  have hf5 : (Finset.Icc L R).filter (fun x ↦ (p : ℤ) + 2 ≤ x ∧ x ≤ R) =
      Finset.Icc ((p : ℤ) + 2) R := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; dsimp [L, R]; omega
  rw [hsum, Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, hf1, hf2, hf3, hf4, hf5,
    Finset.sum_singleton]
  have hs1 : ∑ i ∈ Finset.Icc L (-(q : ℤ)), ((i.natAbs : ℤ) - 1) =
      (∑ i ∈ Finset.Icc L (-(q : ℤ)), (i.natAbs : ℤ)) - ((Finset.Icc L (-(q : ℤ))).card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hs5 : ∑ i ∈ Finset.Icc ((p : ℤ) + 2) R, ((i.natAbs : ℤ) - 1) =
      (∑ i ∈ Finset.Icc ((p : ℤ) + 2) R, (i.natAbs : ℤ)) -
        ((Finset.Icc ((p : ℤ) + 2) R).card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc1 : ((Finset.Icc L (-(q : ℤ))).card : ℤ) = (((n + 1) / 2 : ℕ) : ℤ) - 1 - (q : ℤ) := by
    rw [Int.card_Icc]; dsimp [L]; omega
  have hc5 : ((Finset.Icc ((p : ℤ) + 2) R).card : ℤ) = ((n / 2 : ℕ) : ℤ) - (p : ℤ) := by
    rw [Int.card_Icc]; dsimp [R]; omega
  rw [hs1, hs5, hc1, hc5]
  dsimp [L, R]
  omega

private lemma extremalInterval_split_two (n p q : ℕ) (hn : 1 ≤ n)
    (hp : p + 1 ≤ n / 2) (hq1 : 2 ≤ q) (hq2 : q ≤ n / 2) :
    (maxThreeColoringDiam n : ℤ) =
      (∑ i ∈ Finset.Icc (2 - (((n + 1) / 2 : ℕ) : ℤ)) (1 - (q : ℤ)), ((i.natAbs : ℤ) - 2)) +
      (∑ i ∈ Finset.Icc (2 - (q : ℤ)) 1, (i.natAbs : ℤ)) +
      2 * ((n : ℤ) - (p : ℤ) - (q : ℤ)) +
      (∑ i ∈ Finset.Icc (3 : ℤ) ((p : ℤ) + 2), (i.natAbs : ℤ)) +
      (∑ i ∈ Finset.Icc ((p : ℤ) + 3) (((n / 2 : ℕ) : ℤ) + 1), ((i.natAbs : ℤ) - 2)) := by
  let L : ℤ := 2 - (((n + 1) / 2 : ℕ) : ℤ)
  let R : ℤ := ((n / 2 : ℕ) : ℤ) + 1
  have hsum : (maxThreeColoringDiam n : ℤ) = ∑ x ∈ Finset.Icc L R, (x.natAbs : ℤ) := by
    rw [← sum_abs_extremalInterval n hn, extremalInterval, Nat.cast_sum]
  have hpt : ∀ x ∈ Finset.Icc L R, (x.natAbs : ℤ) =
      (if L ≤ x ∧ x ≤ 1 - (q : ℤ) then (x.natAbs : ℤ) else 0) +
      (if 2 - (q : ℤ) ≤ x ∧ x ≤ 1 then (x.natAbs : ℤ) else 0) +
      (if x = 2 then 2 else 0) +
      (if (3 : ℤ) ≤ x ∧ x ≤ (p : ℤ) + 2 then (x.natAbs : ℤ) else 0) +
      (if (p : ℤ) + 3 ≤ x ∧ x ≤ R then (x.natAbs : ℤ) else 0) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    dsimp [L, R] at hx ⊢
    split_ifs <;> omega
  have hf1 : (Finset.Icc L R).filter (fun x ↦ L ≤ x ∧ x ≤ 1 - (q : ℤ)) =
      Finset.Icc L (1 - (q : ℤ)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; dsimp [L, R]; omega
  have hf2 : (Finset.Icc L R).filter (fun x ↦ 2 - (q : ℤ) ≤ x ∧ x ≤ 1) =
      Finset.Icc (2 - (q : ℤ)) 1 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; dsimp [L, R]; omega
  have hf3 : (Finset.Icc L R).filter (fun x ↦ x = 2) = {2} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; dsimp [L, R]; omega
  have hf4 : (Finset.Icc L R).filter (fun x ↦ (3 : ℤ) ≤ x ∧ x ≤ (p : ℤ) + 2) =
      Finset.Icc (3 : ℤ) ((p : ℤ) + 2) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; dsimp [L, R]; omega
  have hf5 : (Finset.Icc L R).filter (fun x ↦ (p : ℤ) + 3 ≤ x ∧ x ≤ R) =
      Finset.Icc ((p : ℤ) + 3) R := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; dsimp [L, R]; omega
  rw [hsum, Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, hf1, hf2, hf3, hf4, hf5,
    Finset.sum_singleton]
  have hs1 : ∑ i ∈ Finset.Icc L (1 - (q : ℤ)), ((i.natAbs : ℤ) - 2) =
      (∑ i ∈ Finset.Icc L (1 - (q : ℤ)), (i.natAbs : ℤ)) -
        2 * ((Finset.Icc L (1 - (q : ℤ))).card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hs5 : ∑ i ∈ Finset.Icc ((p : ℤ) + 3) R, ((i.natAbs : ℤ) - 2) =
      (∑ i ∈ Finset.Icc ((p : ℤ) + 3) R, (i.natAbs : ℤ)) -
        2 * ((Finset.Icc ((p : ℤ) + 3) R).card : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hc1 : ((Finset.Icc L (1 - (q : ℤ))).card : ℤ) = (((n + 1) / 2 : ℕ) : ℤ) - (q : ℤ) := by
    rw [Int.card_Icc]; dsimp [L]; omega
  have hc5 : ((Finset.Icc ((p : ℤ) + 3) R).card : ℤ) = ((n / 2 : ℕ) : ℤ) - 1 - (p : ℤ) := by
    rw [Int.card_Icc]; dsimp [R]; omega
  rw [hs1, hs5, hc1, hc5]
  dsimp [L, R]
  omega

private lemma l1Norm_sub_shiftNorm_neg_three_le_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} {h : V → ℤ} (hb : IsBalanced G h) :
    (labelMultiplicity h 2 : ℤ) + 3 * (countGe h 3 : ℤ) ≤
      (labelMultiplicity h 1 : ℤ) + 3 * (countLe h 0 : ℤ) := by
  classical
  have hle : (l1Norm h : ℤ) ≤ (shiftNorm h (-3) : ℤ) := by
    have h1 := hb.2 (-1)
    have h2 : l1Norm (fun v ↦ h v + 3 * (-1)) = shiftNorm h (-3) := by
      simp [shiftNorm_def, mul_comm]
    rw [h2] at h1
    exact Int.ofNat_le.mpr h1
  have hpt : ∀ v : V, ((h v).natAbs : ℤ) - ((h v + -3).natAbs : ℤ) =
      -3 * (if h v ≤ 0 then (1 : ℤ) else 0) -
      (if h v = 1 then (1 : ℤ) else 0) +
      (if h v = 2 then (1 : ℤ) else 0) +
      3 * (if 3 ≤ h v then (1 : ℤ) else 0) := by
    intro v; split_ifs <;> omega
  have hsub : (l1Norm h : ℤ) - (shiftNorm h (-3) : ℤ) =
      ∑ v : V, (((h v).natAbs : ℤ) - ((h v + -3).natAbs : ℤ)) := by
    simp only [l1Norm_def, shiftNorm_def, Nat.cast_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun v _ ↦ hpt v] at hsub
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, ← countLe_def, ← labelMultiplicity_def, ← countGe_def] at hsub
  omega

private lemma sub_le_countGe_of_le_sortedLabels {V : Type*} [Fintype V] (h : V → ℤ)
    (t : ℤ) {i : ℕ} (hi : i < (sortedLabels h).length)
    (ht : t ≤ (sortedLabels h)[i]) :
    Fintype.card V - i ≤ countGe h t := by
  have hcount : countGe h t = (sortedLabels h).countP (fun x ↦ decide (t ≤ x)) := by
    have h1 : (Finset.univ.filter fun v ↦ t ≤ h v).card =
        Multiset.card ((Finset.univ.val.map h).filter fun x ↦ t ≤ x) := by
      simp only [Finset.card_def, Finset.filter_val, Multiset.filter_map, Multiset.card_map]
      rfl
    rw [countGe_def, h1, ← Multiset.countP_eq_card_filter,
      ← Multiset.sort_eq (Finset.univ.val.map h) (· ≤ ·), Multiset.coe_countP]
    rfl
  have hle_cnt : ∀ (l : List ℤ), l.Pairwise (· ≤ ·) → ∀ {j : ℕ} (hj : j < l.length),
      t ≤ l[j] → l.length - j ≤ l.countP (fun x ↦ decide (t ≤ x)) := by
    intro l hp
    induction l with
    | nil => intro j hj; simp at hj
    | cons x l ihl =>
      rw [List.pairwise_cons] at hp
      intro j hj hxj
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hxj
        simp only [List.length_cons, Nat.sub_zero, List.countP_cons,
          decide_eq_true hxj, ↓reduceIte]
        have hall : l.countP (fun x ↦ decide (t ≤ x)) = l.length := by
          rw [List.countP_eq_length]
          intro y hy; exact decide_eq_true (hxj.trans (hp.1 y hy))
        omega
      | succ j =>
        simp only [List.length_cons, Nat.add_sub_add_right, List.countP_cons,
          decide_eq_true_eq]
        have := ihl hp.2 (Nat.lt_of_succ_lt_succ hj) hxj
        split_ifs <;> omega
  rw [hcount, ← sortedLabels_length h]
  exact hle_cnt (sortedLabels h) (sortedLabels_pairwise h) hi ht

private lemma bounds_of_labelMedian_eq_one_or_three_halves {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {h : V → ℤ} (hh : IsLabeling T h)
    (hM : labelMedian h = 1 ∨
      labelMedian h = 3 / 2) :
    countGe h 2 ≤ Fintype.card V / 2 ∧
      countLe h 0 ≤ (Fintype.card V + 1) / 2 - 1 ∧
      1 ≤ labelMultiplicity h 1 := by
  let _ := hT.connected.nonempty
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hlen : (sortedLabels h).length = Fintype.card V := sortedLabels_length h
  have h1_mem : (1 : ℤ) ∈ sortedLabels h := by
    simp only [labelMedian_def] at hM
    split_ifs at hM with hodd
    · have hm : Fintype.card V / 2 < Fintype.card V := Nat.div_lt_self hn (by decide)
      rw [getElem!_pos (sortedLabels h) (Fintype.card V / 2) (by omega)] at hM
      rcases hM with hM1 | hM32
      · have heq : (sortedLabels h)[Fintype.card V / 2]'(by omega) = 1 := by exact_mod_cast hM1
        exact heq ▸ List.getElem_mem _
      · exfalso
        have : 2 * ((sortedLabels h)[Fintype.card V / 2]'(by omega) : ℚ) = 3 := by linarith
        have hz : 2 * (sortedLabels h)[Fintype.card V / 2]'(by omega) = 3 := by exact_mod_cast this
        omega
    · have hm1 : Fintype.card V / 2 - 1 < Fintype.card V := by omega
      have hm2 : Fintype.card V / 2 < Fintype.card V := Nat.div_lt_self hn (by decide)
      rw [getElem!_pos (sortedLabels h) (Fintype.card V / 2 - 1) (by omega),
        getElem!_pos (sortedLabels h) (Fintype.card V / 2) (by omega)] at hM
      set a := (sortedLabels h)[Fintype.card V / 2 - 1]'(by omega)
      set b := (sortedLabels h)[Fintype.card V / 2]'(by omega)
      have hab : a ≤ b := (sortedLabels_pairwise h).rel_get_of_le (Nat.sub_le _ _)
      have hba : b ≤ a + 1 := by
        have hidx : Fintype.card V / 2 - 1 + 1 = Fintype.card V / 2 := by omega
        have hs := sortedLabels_getElem_succ_le hT.connected hh (i := Fintype.card V / 2 - 1)
          (by omega)
        simpa only [hidx] using hs
      rcases hM with hM1 | hM32
      · have hsum2 : (a : ℚ) + (b : ℚ) = 2 := by linarith
        have hsumz : a + b = 2 := by exact_mod_cast hsum2
        have ha1 : a = 1 := by omega
        exact ha1 ▸ List.getElem_mem _
      · have hsum3 : (a : ℚ) + (b : ℚ) = 3 := by linarith
        have hsumz : a + b = 3 := by exact_mod_cast hsum3
        have ha1 : a = 1 := by omega
        exact ha1 ▸ List.getElem_mem _
  obtain ⟨v₁, hv₁⟩ := (mem_sortedLabels_iff h 1).mp h1_mem
  have ha1_pos : 1 ≤ labelMultiplicity h 1 :=
    Finset.card_pos.mpr ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, hv₁⟩⟩
  have hle1 : labelMedian h - 1 / 2 ≤ -((-1 : ℤ) : ℚ) := by
    simp only [Int.cast_neg, Int.cast_one, neg_neg]
    rcases hM with hM1 | hM32
    · rw [hM1]; norm_num
    · rw [hM32]; norm_num
  have hge1 : -((-1 : ℤ) : ℚ) ≤ labelMedian h + 1 / 2 := by
    simp only [Int.cast_neg, Int.cast_one, neg_neg]
    rcases hM with hM1 | hM32
    · rw [hM1]; norm_num
    · rw [hM32]; norm_num
  have hmin := (isGlobalMinShiftNorm_iff hT hh (-1)).mpr ⟨hle1, hge1⟩
  have hd_m2 : forwardDiff h (-2) ≤ 0 := by
    have h1 := Int.ofNat_le.mpr (hmin (-2))
    rw [forwardDiff_def, show (-2 : ℤ) + 1 = -1 by ring]
    omega
  have hd_m1 : 0 ≤ forwardDiff h (-1) := by
    have h1 := Int.ofNat_le.mpr (hmin 0)
    rw [forwardDiff_def, show (-1 : ℤ) + 1 = 0 by ring]
    omega
  rw [forwardDiff_eq] at hd_m2 hd_m1
  have heq1 : -(-2 : ℤ) = 2 := by ring
  have heq2 : -(-1 : ℤ) = 1 := by ring
  rw [heq1] at hd_m2
  rw [heq2] at hd_m1
  have hcnt1 := countGe_add_countLe_sub_one h 1
  simp only [sub_self] at hcnt1
  have hge12 := countGe_eq_labelMultiplicity_add_countGe_succ h 1
  norm_num at hge12
  have hp_le : countGe h 2 ≤ Fintype.card V / 2 := by omega
  have hq_le : countLe h 0 ≤ (Fintype.card V + 1) / 2 - 1 := by
    by_cases hodd : Fintype.card V % 2 = 1
    · omega
    · simp only [labelMedian_def, hodd, ↓reduceIte] at hM
      have hm1 : Fintype.card V / 2 - 1 < Fintype.card V := by omega
      have hm2 : Fintype.card V / 2 < Fintype.card V := Nat.div_lt_self hn (by decide)
      rw [getElem!_pos (sortedLabels h) (Fintype.card V / 2 - 1) (by omega),
        getElem!_pos (sortedLabels h) (Fintype.card V / 2) (by omega)] at hM
      set a := (sortedLabels h)[Fintype.card V / 2 - 1]'(by omega)
      set b := (sortedLabels h)[Fintype.card V / 2]'(by omega)
      have hab : a ≤ b := (sortedLabels_pairwise h).rel_get_of_le (Nat.sub_le _ _)
      have hba : b ≤ a + 1 := by
        have hidx : Fintype.card V / 2 - 1 + 1 = Fintype.card V / 2 := by omega
        have hs := sortedLabels_getElem_succ_le hT.connected hh (i := Fintype.card V / 2 - 1)
          (by omega)
        simpa only [hidx] using hs
      have ha1 : a = 1 := by
        rcases hM with hM1 | hM32
        · have : (a : ℚ) + (b : ℚ) = 2 := by linarith
          have : a + b = 2 := by exact_mod_cast this
          omega
        · have : (a : ℚ) + (b : ℚ) = 3 := by linarith
          have : a + b = 3 := by exact_mod_cast this
          omega
      have hge1_even := sub_le_countGe_of_le_sortedLabels h 1 (i := Fintype.card V / 2 - 1)
        (by omega) ha1.ge
      omega
  exact ⟨hp_le, hq_le, ha1_pos⟩

private lemma bounds_of_labelMedian_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {h : V → ℤ} (hb : IsBalanced T h)
    (hM : labelMedian h = 2) :
    countGe h 3 + 1 ≤ Fintype.card V / 2 ∧
      2 ≤ countLe h 1 ∧
      countLe h 1 ≤ Fintype.card V / 2 ∧
      1 ≤ labelMultiplicity h 1 ∧
      2 ≤ labelMultiplicity h 2 := by
  let _ := hT.connected.nonempty
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hlen : (sortedLabels h).length = Fintype.card V := sortedLabels_length h
  have hge2_strict : Fintype.card V / 2 + 1 ≤ countGe h 2 := by
    have hM' := hM
    simp only [labelMedian_def] at hM'
    split_ifs at hM' with hodd
    · have hm : Fintype.card V / 2 < Fintype.card V := Nat.div_lt_self hn (by decide)
      rw [getElem!_pos (sortedLabels h) (Fintype.card V / 2) (by omega)] at hM'
      have heq : (sortedLabels h)[Fintype.card V / 2]'(by omega) = 2 := by exact_mod_cast hM'
      have hge := sub_le_countGe_of_le_sortedLabels h 2 (i := Fintype.card V / 2)
        (by omega) heq.ge
      omega
    · have hm1 : Fintype.card V / 2 - 1 < Fintype.card V := by omega
      have hm2 : Fintype.card V / 2 < Fintype.card V := Nat.div_lt_self hn (by decide)
      rw [getElem!_pos (sortedLabels h) (Fintype.card V / 2 - 1) (by omega),
        getElem!_pos (sortedLabels h) (Fintype.card V / 2) (by omega)] at hM'
      set a := (sortedLabels h)[Fintype.card V / 2 - 1]'(by omega)
      set b := (sortedLabels h)[Fintype.card V / 2]'(by omega)
      have hab : a ≤ b := (sortedLabels_pairwise h).rel_get_of_le (Nat.sub_le _ _)
      have hba : b ≤ a + 1 := by
        have hidx : Fintype.card V / 2 - 1 + 1 = Fintype.card V / 2 := by omega
        have hs := sortedLabels_getElem_succ_le hT.connected hb.isLabeling
          (i := Fintype.card V / 2 - 1) (by omega)
        simpa only [hidx] using hs
      have hsum4 : (a : ℚ) + (b : ℚ) = 4 := by linarith
      have hsumz : a + b = 4 := by exact_mod_cast hsum4
      have ha2 : a = 2 := by omega
      have hge := sub_le_countGe_of_le_sortedLabels h 2 (i := Fintype.card V / 2 - 1)
        (by omega) ha2.ge
      omega
  have hle2 : labelMedian h - 1 / 2 ≤ -((-2 : ℤ) : ℚ) := by
    rw [hM]; norm_num
  have hge2 : -((-2 : ℤ) : ℚ) ≤ labelMedian h + 1 / 2 := by
    rw [hM]; norm_num
  have hmin := (isGlobalMinShiftNorm_iff hT hb.isLabeling (-2)).mpr ⟨hle2, hge2⟩
  have hd_m3 : forwardDiff h (-3) ≤ 0 := by
    have h1 := Int.ofNat_le.mpr (hmin (-3))
    rw [forwardDiff_def, show (-3 : ℤ) + 1 = -2 by ring]
    omega
  rw [forwardDiff_eq] at hd_m3
  have heq1 : -(-3 : ℤ) = 3 := by ring
  rw [heq1] at hd_m3
  have hbal := l1Norm_sub_shiftNorm_neg_three_le_zero hb
  have hcnt1 := countGe_add_countLe_sub_one h 1
  simp only [sub_self] at hcnt1
  have hcnt2 := countGe_add_countLe_sub_one h 2
  have hge12 := countGe_eq_labelMultiplicity_add_countGe_succ h 1
  have hge23 := countGe_eq_labelMultiplicity_add_countGe_succ h 2
  norm_num at hcnt2 hge12 hge23
  have ha1_pos : 1 ≤ labelMultiplicity h 1 := by
    by_contra ha1_0
    have ha1_eq0 : labelMultiplicity h 1 = 0 := by omega
    have hge1_eq : countGe h 1 = countGe h 2 := by omega
    have hle0_eq : countLe h 0 = countLe h 1 := by omega
    have h0_pos : 1 ≤ countLe h 0 := by omega
    have h2_pos : 1 ≤ countGe h 2 := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp h0_pos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp h2_pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    obtain ⟨v1, hv1⟩ := mem_Icc_min_max_of_isLabeling hT.connected hb.isLabeling
      (show h u ≤ 1 by omega) (show (1 : ℤ) ≤ h w by omega)
    have h1_ge : 1 ≤ labelMultiplicity h 1 :=
      Finset.card_pos.mpr ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ v1, hv1⟩⟩
    omega
  exact ⟨by omega, by omega, by omega, ha1_pos, by omega⟩

private lemma case_one_le_and_eq_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 7 ≤ Fintype.card V)
    {h : V → ℤ} (hb : IsBalanced T h)
    (hM : labelMedian h = 1 ∨
      labelMedian h = 3 / 2) :
    l1Norm h ≤ maxThreeColoringDiam (Fintype.card V) ∧
      (l1Norm h = maxThreeColoringDiam (Fintype.card V) →
        Finset.univ.image h = extremalInterval (Fintype.card V)) := by
  classical
  set n := Fintype.card V
  set p := countGe h 2
  set q := countLe h 0
  obtain ⟨hp_le, hq_le, ha1_pos⟩ := bounds_of_labelMedian_eq_one_or_three_halves hT hb.isLabeling hM
  have hcnt1 := countGe_add_countLe_sub_one h 1
  simp only [sub_self] at hcnt1
  have hge12 := countGe_eq_labelMultiplicity_add_countGe_succ h 1
  norm_num at hge12
  have ha1_eq : (labelMultiplicity h 1 : ℤ) = (n : ℤ) - (p : ℤ) - (q : ℤ) := by omega
  let S_hi : Finset V := Finset.univ.filter fun v ↦ 2 ≤ h v
  let S_lo : Finset V := Finset.univ.filter fun v ↦ h v ≤ 0
  have hcont_hi : ∀ v ∈ S_hi, ∀ k : ℕ, 2 ≤ k → k ≤ (h v).natAbs → ∃ u ∈ S_hi, (h u).natAbs = k := by
    intro v hv k hk2 hkv
    simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hnot_all : ¬ ∀ u : V, 2 ≤ h u := by
      intro hall
      have huniv : S_hi = Finset.univ := by ext u; simp [S_hi, hall u]
      have : p = n := by
        change S_hi.card = Fintype.card V
        rw [huniv, Finset.card_univ]
      omega
    push Not at hnot_all
    obtain ⟨u₀, hu₀⟩ := hnot_all
    obtain ⟨u, hu⟩ := mem_Icc_min_max_of_isLabeling hT.connected hb.isLabeling
      (show h u₀ ≤ (k : ℤ) by omega) (show (k : ℤ) ≤ h v by omega)
    exact ⟨u, by omega, by omega⟩
  have hcont_lo : ∀ v ∈ S_lo, ∀ k : ℕ, 0 ≤ k → k ≤ (h v).natAbs → ∃ u ∈ S_lo, (h u).natAbs = k := by
    intro v hv k _ hkv
    simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hnot_all : ¬ ∀ u : V, h u ≤ 0 := by
      intro hall
      have huniv : S_lo = Finset.univ := by ext u; simp [S_lo, hall u]
      have : q = n := by
        change S_lo.card = Fintype.card V
        rw [huniv, Finset.card_univ]
      omega
    push Not at hnot_all
    obtain ⟨u₀, hu₀⟩ := hnot_all
    obtain ⟨u, hu⟩ := mem_Icc_min_max_of_isLabeling hT.connected hb.isLabeling
      (show h v ≤ -(k : ℤ) by omega) (show -(k : ℤ) ≤ h u₀ by omega)
    exact ⟨u, by omega, by omega⟩
  obtain ⟨hflat_hi_le, hflat_hi_eq⟩ := sum_le_sum_Ico_and_image_eq_of_cont p S_hi rfl
    (fun v ↦ (h v).natAbs) 2 (fun v hv ↦ by simp only [S_hi, Finset.mem_filter] at hv; omega)
    hcont_hi
  obtain ⟨hflat_lo_le, hflat_lo_eq⟩ := sum_le_sum_Ico_and_image_eq_of_cont q S_lo rfl
    (fun v ↦ (h v).natAbs) 0 (fun _ _ ↦ Nat.zero_le _) hcont_lo
  have hico2 : ∑ i ∈ Finset.Ico 2 (2 + p), i =
      ∑ i ∈ Finset.Icc (2 : ℤ) ((p : ℤ) + 1), i.natAbs := by
    let s : Finset ℤ := (Finset.Ico 2 (2 + p)).image fun k : ℕ ↦ (k : ℤ)
    have hs_eq : s = Finset.Icc (2 : ℤ) ((p : ℤ) + 1) := by
      ext x
      simp only [s, Finset.mem_image, Finset.mem_Ico, Finset.mem_Icc]
      constructor
      · rintro ⟨k, hk, rfl⟩; omega
      · rintro ⟨hx1, hx2⟩; exact ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
    rw [← hs_eq, Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
    simp only [Int.natAbs_natCast]
  rw [hico2] at hflat_hi_le hflat_hi_eq
  simp only [Nat.zero_add] at hflat_lo_le hflat_lo_eq
  rw [← sum_Icc_natAbs_nonpos q] at hflat_lo_le hflat_lo_eq
  let L : ℤ := 2 - (((n + 1) / 2 : ℕ) : ℤ)
  let R : ℤ := ((n / 2 : ℕ) : ℤ) + 1
  have hL_le : L ≤ -2 := by dsimp [L]; omega
  have hT3_lo_nonneg : 0 ≤ ∑ i ∈ Finset.Icc L (-(q : ℤ)), ((i.natAbs : ℤ) - 1) := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.cast_zero, neg_zero]
      have hsub3 : {-2, -1, 0} ⊆ Finset.Icc L 0 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
        omega
      rw [← Finset.sum_sdiff hsub3]
      have h3 : ∑ i ∈ ({-2, -1, 0} : Finset ℤ), ((i.natAbs : ℤ) - 1) = 0 := by decide
      have hrest : 0 ≤ ∑ i ∈ Finset.Icc L 0 \ {-2, -1, 0}, ((i.natAbs : ℤ) - 1) := by
        refine Finset.sum_nonneg fun i hi ↦ ?_
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hi
        omega
      omega
    · refine Finset.sum_nonneg fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      omega
  have hT3_hi_nonneg : 0 ≤ ∑ i ∈ Finset.Icc ((p : ℤ) + 2) R, ((i.natAbs : ℤ) - 1) := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    omega
  have hdiff : (maxThreeColoringDiam n : ℤ) - (l1Norm h : ℤ) =
      ((∑ i ∈ Finset.Icc (2 : ℤ) ((p : ℤ) + 1), (i.natAbs : ℤ)) -
        (∑ v ∈ S_hi, ((h v).natAbs : ℤ))) +
      ((∑ i ∈ Finset.Icc (1 - (q : ℤ)) 0, (i.natAbs : ℤ)) -
        (∑ v ∈ S_lo, ((h v).natAbs : ℤ))) +
      (∑ i ∈ Finset.Icc L (-(q : ℤ)), ((i.natAbs : ℤ) - 1)) +
      (∑ i ∈ Finset.Icc ((p : ℤ) + 2) R, ((i.natAbs : ℤ) - 1)) := by
    rw [extremalInterval_split_one n p q (by omega) hp_le hq_le, l1Norm_split_one h, ha1_eq]
    dsimp [S_hi, S_lo, L, R]
    ring
  have hhi_z : (∑ v ∈ S_hi, ((h v).natAbs : ℤ)) ≤
      ∑ i ∈ Finset.Icc (2 : ℤ) ((p : ℤ) + 1), (i.natAbs : ℤ) := by exact_mod_cast hflat_hi_le
  have hlo_z : (∑ v ∈ S_lo, ((h v).natAbs : ℤ)) ≤
      ∑ i ∈ Finset.Icc (1 - (q : ℤ)) 0, (i.natAbs : ℤ) := by exact_mod_cast hflat_lo_le
  change l1Norm h ≤ maxThreeColoringDiam n ∧
    (l1Norm h = maxThreeColoringDiam n → Finset.univ.image h = extremalInterval n)
  refine ⟨by omega, fun heq_diam ↦ ?_⟩
  have heq_z : (maxThreeColoringDiam n : ℤ) = (l1Norm h : ℤ) := by exact_mod_cast heq_diam.symm
  have hhi_eq_z : ∑ v ∈ S_hi, ((h v).natAbs : ℤ) =
      ∑ i ∈ Finset.Icc (2 : ℤ) ((p : ℤ) + 1), (i.natAbs : ℤ) := by omega
  have hlo_eq_z : ∑ v ∈ S_lo, ((h v).natAbs : ℤ) =
      ∑ i ∈ Finset.Icc (1 - (q : ℤ)) 0, (i.natAbs : ℤ) := by omega
  have hT3_lo_eq : ∑ i ∈ Finset.Icc L (-(q : ℤ)), ((i.natAbs : ℤ) - 1) = 0 := by omega
  have hT3_hi_eq : ∑ i ∈ Finset.Icc ((p : ℤ) + 2) R, ((i.natAbs : ℤ) - 1) = 0 := by omega
  have hp_eq : p = n / 2 := by
    by_contra hp_ne
    have hmem : (p : ℤ) + 2 ∈ Finset.Icc ((p : ℤ) + 2) R := by
      rw [Finset.mem_Icc]; dsimp [R]; omega
    have hpos_term : 1 ≤ ∑ i ∈ Finset.Icc ((p : ℤ) + 2) R, ((i.natAbs : ℤ) - 1) := by
      calc (1 : ℤ) ≤ (((p : ℤ) + 2).natAbs : ℤ) - 1 := by omega
        _ ≤ ∑ i ∈ Finset.Icc ((p : ℤ) + 2) R, ((i.natAbs : ℤ) - 1) :=
          Finset.single_le_sum (f := fun i : ℤ ↦ (i.natAbs : ℤ) - 1)
            (fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega) hmem
    omega
  have him_hi : S_hi.image h = Finset.Icc 2 R := by
    have heq_nat : ∑ v ∈ S_hi, (h v).natAbs = ∑ i ∈ Finset.Icc (2 : ℤ) ((p : ℤ) + 1), i.natAbs := by
      exact_mod_cast hhi_eq_z
    have h1 := image_filter_ge_two_eq_Icc h p (hflat_hi_eq heq_nat)
    have hpR : (p : ℤ) + 1 = R := by dsimp [R]; omega
    rwa [hpR] at h1
  have hq_ne0 : q ≠ 0 := by
    intro hq0
    have hbal := l1Norm_sub_shiftNorm_neg_three_le_zero hb
    have ha2_eq : labelMultiplicity h 2 = 1 := by
      have h2_mem : (2 : ℤ) ∈ Finset.Icc 2 R := by rw [Finset.mem_Icc]; dsimp [R]; omega
      rw [← him_hi, Finset.mem_image] at h2_mem
      obtain ⟨v2, _, hv2⟩ := h2_mem
      have ha2_ge : 1 ≤ labelMultiplicity h 2 :=
        Finset.card_pos.mpr ⟨v2, Finset.mem_filter.mpr ⟨Finset.mem_univ v2, hv2⟩⟩
      have hsub_hi : Finset.univ.filter (fun v ↦ h v = 2) ⊆ S_hi := by
        intro v hv
        simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        omega
      have ha2_le : labelMultiplicity h 2 ≤ p := by
        calc labelMultiplicity h 2 ≤ S_hi.card := Finset.card_le_card hsub_hi
          _ = p := rfl
      have hge23 := countGe_eq_labelMultiplicity_add_countGe_succ h 2
      norm_num at hge23
      have hge3_ge : p - 1 ≤ countGe h 3 := by
        have hsub3 : (Finset.Icc 3 R).card ≤ (Finset.univ.filter fun v ↦ 3 ≤ h v).card := by
          have him3 : Finset.Icc 3 R ⊆ (Finset.univ.filter fun v ↦ 3 ≤ h v).image h := by
            intro x hx
            rw [Finset.mem_Icc] at hx
            have hx2 : x ∈ Finset.Icc 2 R := by rw [Finset.mem_Icc]; omega
            rw [← him_hi, Finset.mem_image] at hx2
            obtain ⟨v, _, hv⟩ := hx2
            exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩, hv⟩
          exact (Finset.card_le_card him3).trans Finset.card_image_le
        rw [Int.card_Icc] at hsub3
        simp only [countGe_def] at hsub3 ⊢
        dsimp [R] at hsub3 ⊢
        omega
      omega
    have hge23 := countGe_eq_labelMultiplicity_add_countGe_succ h 2
    norm_num at hge23
    omega
  have hq_eq : q = (n + 1) / 2 - 1 := by
    by_contra hq_ne
    have hn7 : 7 ≤ n := hn
    have hq_lt : q < (n + 1) / 2 - 1 := Nat.lt_of_le_of_ne hq_le hq_ne
    have hmem : L ∈ Finset.Icc L (-(q : ℤ)) := by
      rw [Finset.mem_Icc]; dsimp [L]; omega
    have hpos_term : 1 ≤ ∑ i ∈ Finset.Icc L (-(q : ℤ)), ((i.natAbs : ℤ) - 1) := by
      calc (1 : ℤ) ≤ (L.natAbs : ℤ) - 1 := by dsimp [L]; omega
        _ ≤ ∑ i ∈ Finset.Icc L (-(q : ℤ)), ((i.natAbs : ℤ) - 1) :=
          Finset.single_le_sum (f := fun i : ℤ ↦ (i.natAbs : ℤ) - 1)
            (fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega) hmem
    have hpos_hi : 0 ≤ ∑ i ∈ Finset.Icc ((p : ℤ) + 2) R, ((i.natAbs : ℤ) - 1) := by
      refine Finset.sum_nonneg fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi; omega
    linarith
  have him_lo : S_lo.image h = Finset.Icc L 0 := by
    have heq_nat : ∑ v ∈ S_lo, (h v).natAbs = ∑ i ∈ Finset.Icc (1 - (q : ℤ)) 0, i.natAbs := by
      exact_mod_cast hlo_eq_z
    have h1 := image_filter_le_zero_eq_Icc h q (hflat_lo_eq heq_nat)
    have hqL : 1 - (q : ℤ) = L := by dsimp [L]; omega
    rwa [hqL] at h1
  obtain ⟨v1, hv1⟩ := Finset.card_pos.mp ha1_pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, extremalInterval, Finset.mem_Icc]
  constructor
  · rintro ⟨v, rfl⟩
    by_cases hv_le0 : h v ≤ 0
    · have : h v ∈ Finset.Icc L 0 := by
        rw [← him_lo]
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_le0⟩, rfl⟩
      rw [Finset.mem_Icc] at this; dsimp [L] at this; omega
    · by_cases hv_ge2 : 2 ≤ h v
      · have : h v ∈ Finset.Icc 2 R := by
          rw [← him_hi]
          exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_ge2⟩, rfl⟩
        rw [Finset.mem_Icc] at this; dsimp [R] at this; omega
      · omega
  · rintro ⟨hx1, hx2⟩
    rcases le_or_gt x 0 with hx0 | hx0
    · have hmem : x ∈ S_lo.image h := by rw [him_lo, Finset.mem_Icc]; dsimp [L]; omega
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
      exact ⟨v, hv⟩
    · by_cases hx1_eq : x = 1
      · exact ⟨v1, hv1.trans hx1_eq.symm⟩
      · have hmem : x ∈ S_hi.image h := by rw [him_hi, Finset.mem_Icc]; dsimp [R]; omega
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
        exact ⟨v, hv⟩

private lemma case_two_lt {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 7 ≤ Fintype.card V)
    {h : V → ℤ} (hb : IsBalanced T h)
    (hM : labelMedian h = 2) :
    l1Norm h < maxThreeColoringDiam (Fintype.card V) := by
  classical
  set n := Fintype.card V
  set p := countGe h 3
  set q := countLe h 1
  set q₀ := countLe h 0
  set a₁ := labelMultiplicity h 1
  obtain ⟨hp_le, hq_ge2, hq_le, ha1_pos, ha2_ge2⟩ := bounds_of_labelMedian_eq_two hT hb hM
  change p + 1 ≤ n / 2 at hp_le
  change 2 ≤ q at hq_ge2
  change q ≤ n / 2 at hq_le
  have hcnt1 := countGe_add_countLe_sub_one h 1
  simp only [sub_self] at hcnt1
  have hcnt2 := countGe_add_countLe_sub_one h 2
  have hge12 := countGe_eq_labelMultiplicity_add_countGe_succ h 1
  have hge23 := countGe_eq_labelMultiplicity_add_countGe_succ h 2
  norm_num at hcnt2 hge12 hge23
  have hq_split : q = q₀ + a₁ := by omega
  have ha2_eq : (labelMultiplicity h 2 : ℤ) = (n : ℤ) - (p : ℤ) - (q : ℤ) := by omega
  let S_hi : Finset V := Finset.univ.filter fun v ↦ 3 ≤ h v
  let S_lo0 : Finset V := Finset.univ.filter fun v ↦ h v ≤ 0
  have hcont_hi : ∀ v ∈ S_hi, ∀ k : ℕ, 3 ≤ k → k ≤ (h v).natAbs → ∃ u ∈ S_hi, (h u).natAbs = k := by
    intro v hv k hk3 hkv
    simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp ha1_pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁
    obtain ⟨u, hu⟩ := mem_Icc_min_max_of_isLabeling hT.connected hb.isLabeling
      (show h u₁ ≤ (k : ℤ) by omega) (show (k : ℤ) ≤ h v by omega)
    exact ⟨u, by omega, by omega⟩
  have hcont_lo0 : ∀ v ∈ S_lo0, ∀ k : ℕ, 0 ≤ k → k ≤ (h v).natAbs →
      ∃ u ∈ S_lo0, (h u).natAbs = k := by
    intro v hv k _ hkv
    simp only [S_lo0, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp ha1_pos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁
    obtain ⟨u, hu⟩ := mem_Icc_min_max_of_isLabeling hT.connected hb.isLabeling
      (show h v ≤ -(k : ℤ) by omega) (show -(k : ℤ) ≤ h u₁ by omega)
    exact ⟨u, by omega, by omega⟩
  obtain ⟨hflat_hi_le, _⟩ := sum_le_sum_Ico_and_image_eq_of_cont p S_hi rfl
    (fun v ↦ (h v).natAbs) 3 (fun v hv ↦ by simp only [S_hi, Finset.mem_filter] at hv; omega)
    hcont_hi
  obtain ⟨hflat_lo0_le, _⟩ := sum_le_sum_Ico_and_image_eq_of_cont q₀ S_lo0 rfl
    (fun v ↦ (h v).natAbs) 0 (fun _ _ ↦ Nat.zero_le _) hcont_lo0
  have hico3 : ∑ i ∈ Finset.Ico 3 (3 + p), i =
      ∑ i ∈ Finset.Icc (3 : ℤ) ((p : ℤ) + 2), i.natAbs := by
    let s : Finset ℤ := (Finset.Ico 3 (3 + p)).image fun k : ℕ ↦ (k : ℤ)
    have hs_eq : s = Finset.Icc (3 : ℤ) ((p : ℤ) + 2) := by
      ext x
      simp only [s, Finset.mem_image, Finset.mem_Ico, Finset.mem_Icc]
      constructor
      · rintro ⟨k, hk, rfl⟩; omega
      · rintro ⟨hx1, hx2⟩; exact ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
    rw [← hs_eq, Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
    simp only [Int.natAbs_natCast]
  rw [hico3] at hflat_hi_le
  simp only [Nat.zero_add] at hflat_lo0_le
  rw [← sum_Icc_natAbs_nonpos q₀] at hflat_lo0_le
  have hsum_lo1 : (∑ v ∈ Finset.univ.filter fun v ↦ h v ≤ 1, ((h v).natAbs : ℤ)) =
      (∑ v ∈ S_lo0, ((h v).natAbs : ℤ)) + (a₁ : ℤ) := by
    have hpt : ∀ v : V, (if h v ≤ 1 then ((h v).natAbs : ℤ) else 0) =
        (if h v ≤ 0 then ((h v).natAbs : ℤ) else 0) + (if h v = 1 then 1 else 0) := by
      intro v; split_ifs <;> omega
    rw [Finset.sum_filter, Finset.sum_congr rfl fun v _ ↦ hpt v]
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one, S_lo0, a₁, labelMultiplicity_def]
  have hico_lo_ge : (∑ i ∈ Finset.Icc (1 - (q₀ : ℤ)) 0, (i.natAbs : ℤ)) + (a₁ : ℤ) ≤
      (∑ i ∈ Finset.Icc (2 - (q : ℤ)) 1, (i.natAbs : ℤ)) + (if q₀ = 0 then 1 else 0) := by
    by_cases hq0 : q₀ = 0
    · have hemp : Finset.Icc (1 - (q₀ : ℤ)) 0 = ∅ := by rw [Finset.Icc_eq_empty_iff]; omega
      rw [hemp, Finset.sum_empty, zero_add]
      have hpt : ∀ i ∈ Finset.Icc (2 - (q : ℤ)) 1, (i.natAbs : ℤ) =
          (if 2 - (q : ℤ) ≤ i ∧ i ≤ -1 then (i.natAbs : ℤ) else 0) +
          (if i = 1 then 1 else 0) := by
        intro i hi; rw [Finset.mem_Icc] at hi; split_ifs <;> omega
      have hf1 : (Finset.Icc (2 - (q : ℤ)) 1).filter (fun i ↦ 2 - (q : ℤ) ≤ i ∧ i ≤ -1) =
          Finset.Icc (2 - (q : ℤ)) (-1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hf2 : (Finset.Icc (2 - (q : ℤ)) 1).filter (fun i ↦ i = 1) = {1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib,
        ← Finset.sum_filter (s := Finset.Icc (2 - (q : ℤ)) 1),
        ← Finset.sum_filter (s := Finset.Icc (2 - (q : ℤ)) 1),
        hf1, hf2, Finset.sum_singleton]
      have hrest : (a₁ : ℤ) - 2 ≤ ∑ i ∈ Finset.Icc (2 - (q : ℤ)) (-1), (i.natAbs : ℤ) := by
        calc (a₁ : ℤ) - 2 = ∑ _ ∈ Finset.Icc (2 - (q : ℤ)) (-1), (1 : ℤ) := by
              rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]; omega
          _ ≤ ∑ i ∈ Finset.Icc (2 - (q : ℤ)) (-1), (i.natAbs : ℤ) :=
              Finset.sum_le_sum fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega
      simp only [hq0, ↓reduceIte]
      omega
    · have hpt : ∀ i ∈ Finset.Icc (2 - (q : ℤ)) 1, (i.natAbs : ℤ) =
          (if 2 - (q : ℤ) ≤ i ∧ i ≤ -(q₀ : ℤ) then (i.natAbs : ℤ) else 0) +
          (if 1 - (q₀ : ℤ) ≤ i ∧ i ≤ 0 then (i.natAbs : ℤ) else 0) +
          (if i = 1 then 1 else 0) := by
        intro i hi; rw [Finset.mem_Icc] at hi; split_ifs <;> omega
      have hf1 : (Finset.Icc (2 - (q : ℤ)) 1).filter (fun i ↦ 2 - (q : ℤ) ≤ i ∧ i ≤ -(q₀ : ℤ)) =
          Finset.Icc (2 - (q : ℤ)) (-(q₀ : ℤ)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hf2 : (Finset.Icc (2 - (q : ℤ)) 1).filter (fun i ↦ 1 - (q₀ : ℤ) ≤ i ∧ i ≤ 0) =
          Finset.Icc (1 - (q₀ : ℤ)) 0 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hf3 : (Finset.Icc (2 - (q : ℤ)) 1).filter (fun i ↦ i = 1) = {1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_filter (s := Finset.Icc (2 - (q : ℤ)) 1),
        ← Finset.sum_filter (s := Finset.Icc (2 - (q : ℤ)) 1),
        ← Finset.sum_filter (s := Finset.Icc (2 - (q : ℤ)) 1),
        hf1, hf2, hf3, Finset.sum_singleton]
      have hrest : (a₁ : ℤ) - 1 ≤ ∑ i ∈ Finset.Icc (2 - (q : ℤ)) (-(q₀ : ℤ)), (i.natAbs : ℤ) := by
        calc (a₁ : ℤ) - 1 = ∑ _ ∈ Finset.Icc (2 - (q : ℤ)) (-(q₀ : ℤ)), (1 : ℤ) := by
              rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]; omega
          _ ≤ ∑ i ∈ Finset.Icc (2 - (q : ℤ)) (-(q₀ : ℤ)), (i.natAbs : ℤ) :=
              Finset.sum_le_sum fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega
      simp only [hq0, ↓reduceIte]
      omega
  let L : ℤ := 2 - (((n + 1) / 2 : ℕ) : ℤ)
  let R : ℤ := ((n / 2 : ℕ) : ℤ) + 1
  have hR_ge : 4 ≤ R := by dsimp [R]; omega
  have hbal := l1Norm_sub_shiftNorm_neg_three_le_zero hb
  have hT3_pos : 1 + (if q₀ = 0 then (1 : ℤ) else 0) ≤
      (∑ i ∈ Finset.Icc L (1 - (q : ℤ)), ((i.natAbs : ℤ) - 2)) +
      (∑ i ∈ Finset.Icc ((p : ℤ) + 3) R, ((i.natAbs : ℤ) - 2)) := by
    have hhi_ge1 : 1 ≤ ∑ i ∈ Finset.Icc ((p : ℤ) + 3) R, ((i.natAbs : ℤ) - 2) := by
      have hmem : (p : ℤ) + 3 ∈ Finset.Icc ((p : ℤ) + 3) R := by
        rw [Finset.mem_Icc]; dsimp [R]; omega
      calc (1 : ℤ) ≤ (((p : ℤ) + 3).natAbs : ℤ) - 2 := by omega
        _ ≤ ∑ i ∈ Finset.Icc ((p : ℤ) + 3) R, ((i.natAbs : ℤ) - 2) :=
          Finset.single_le_sum (f := fun i : ℤ ↦ (i.natAbs : ℤ) - 2)
            (fun i hi ↦ by rw [Finset.mem_Icc] at hi; omega) hmem
    by_cases hq2_or_q0 : q = 2 ∨ q₀ = 0
    · have hp0 : p = 0 := by omega
      have hmem3 : (3 : ℤ) ∈ Finset.Icc ((p : ℤ) + 3) R := by rw [Finset.mem_Icc]; dsimp [R]; omega
      have hmem4 : (4 : ℤ) ∈ Finset.Icc ((p : ℤ) + 3) R := by rw [Finset.mem_Icc]; dsimp [R]; omega
      have hsub34 : ({3, 4} : Finset ℤ) ⊆ Finset.Icc ((p : ℤ) + 3) R := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hhi_ge3 : 3 ≤ ∑ i ∈ Finset.Icc ((p : ℤ) + 3) R, ((i.natAbs : ℤ) - 2) := by
        rw [← Finset.sum_sdiff hsub34]
        have h34 : ∑ i ∈ ({3, 4} : Finset ℤ), ((i.natAbs : ℤ) - 2) = 3 := by decide
        have hrest : 0 ≤ ∑ i ∈ Finset.Icc ((p : ℤ) + 3) R \ {3, 4}, ((i.natAbs : ℤ) - 2) := by
          refine Finset.sum_nonneg fun i hi ↦ ?_
          simp only [Finset.mem_sdiff, Finset.mem_Icc] at hi; omega
        omega
      have hlo_ge_m1 : -1 ≤ ∑ i ∈ Finset.Icc L (1 - (q : ℤ)), ((i.natAbs : ℤ) - 2) := by
        by_cases hmem_m1 : (-1 : ℤ) ∈ Finset.Icc L (1 - (q : ℤ))
        · rw [← Finset.add_sum_erase _ _ hmem_m1]
          have hrest : 0 ≤ ∑ i ∈ (Finset.Icc L (1 - (q : ℤ))).erase (-1), ((i.natAbs : ℤ) - 2) := by
            refine Finset.sum_nonneg fun i hi ↦ ?_
            simp only [Finset.mem_erase, Finset.mem_Icc] at hi; omega
          have hm1_val : ((-1 : ℤ).natAbs : ℤ) - 2 = -1 := by norm_num
          omega
        · have hnonneg : 0 ≤ ∑ i ∈ Finset.Icc L (1 - (q : ℤ)), ((i.natAbs : ℤ) - 2) := by
            refine Finset.sum_nonneg fun i hi ↦ ?_
            rw [Finset.mem_Icc] at hi hmem_m1; omega
          omega
      split_ifs <;> omega
    · have hlo_nonneg : 0 ≤ ∑ i ∈ Finset.Icc L (1 - (q : ℤ)), ((i.natAbs : ℤ) - 2) := by
        refine Finset.sum_nonneg fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi; omega
      split_ifs <;> omega
  have hdiff : (maxThreeColoringDiam n : ℤ) - (l1Norm h : ℤ) =
      ((∑ i ∈ Finset.Icc (3 : ℤ) ((p : ℤ) + 2), (i.natAbs : ℤ)) -
        (∑ v ∈ S_hi, ((h v).natAbs : ℤ))) +
      ((∑ i ∈ Finset.Icc (2 - (q : ℤ)) 1, (i.natAbs : ℤ)) -
        ((∑ v ∈ S_lo0, ((h v).natAbs : ℤ)) + (a₁ : ℤ))) +
      ((∑ i ∈ Finset.Icc L (1 - (q : ℤ)), ((i.natAbs : ℤ) - 2)) +
        (∑ i ∈ Finset.Icc ((p : ℤ) + 3) R, ((i.natAbs : ℤ) - 2))) := by
    rw [extremalInterval_split_two n p q (by omega) hp_le hq_ge2 hq_le, l1Norm_split_two h,
      hsum_lo1, ha2_eq]
    dsimp [L, R]
    ring
  have hhi_z : (∑ v ∈ S_hi, ((h v).natAbs : ℤ)) ≤
      ∑ i ∈ Finset.Icc (3 : ℤ) ((p : ℤ) + 2), (i.natAbs : ℤ) := by exact_mod_cast hflat_hi_le
  have hlo0_z : (∑ v ∈ S_lo0, ((h v).natAbs : ℤ)) ≤
      ∑ i ∈ Finset.Icc (1 - (q₀ : ℤ)) 0, (i.natAbs : ℤ) := by exact_mod_cast hflat_lo0_le
  change l1Norm h < maxThreeColoringDiam n
  omega

private lemma l1Norm_le_and_eq_iff_of_isMaxBalanced {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 7 ≤ Fintype.card V)
    {h : V → ℤ} (hh : IsMaxBalanced T h)
    (hM : labelMedian h ∈ ({1, 3 / 2, 2} : Set ℚ)) :
    l1Norm h ≤ maxThreeColoringDiam (Fintype.card V) ∧
      (l1Norm h = maxThreeColoringDiam (Fintype.card V) →
        Finset.univ.image h = extremalInterval (Fintype.card V)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rcases hM with h1 | h32 | h2
  · exact case_one_le_and_eq_iff hT hn hh.isBalanced (Or.inl h1)
  · exact case_one_le_and_eq_iff hT hn hh.isBalanced (Or.inr h32)
  · have hlt := case_two_lt hT hn hh.isBalanced h2
    exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩

end FlatteningAndMedianCases

section MainTheorem

/-- Upper bound in Theorem 1.1 (1) / Theorem 4.2 (`thm:path`): for every tree $T$ on $n \ge 7$
vertices, $\mathrm{diam}(\mathcal{C}_3(T)) \le
\binom{\lceil n/2 \rceil - 1}{2} + \binom{\lfloor n/2 \rfloor + 2}{2}$. -/
theorem diam_threeColoringGraph_le_maxThreeColoringDiam {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 7 ≤ Fintype.card V) :
    (threeColoringGraph T).diam ≤ maxThreeColoringDiam (Fintype.card V) := by
  let _ : Nonempty V := hT.connected.nonempty
  obtain ⟨h, hb, hdiam⟩ := exists_isBalanced_l1Norm_eq_diam hT
  have hmax : IsMaxBalanced T h :=
    ⟨hb, fun h' hb' ↦ hdiam ▸ l1Norm_le_diam_of_isBalanced hT hb'⟩
  rcases le_total 0 (labelMedian h) with hM_nonneg | hM_nonpos
  · have hM_mem := labelMedian_mem_of_nonneg_of_isMaxBalanced hT hmax hM_nonneg
    rw [← hdiam]
    exact (l1Norm_le_and_eq_iff_of_isMaxBalanced hT hn hmax hM_mem).1
  · have hM_neg_nonneg : 0 ≤ labelMedian (-h) := by
      rw [labelMedian_neg]
      linarith
    have hM_mem := labelMedian_mem_of_nonneg_of_isMaxBalanced hT hmax.neg hM_neg_nonneg
    rw [← hdiam, ← l1Norm_neg]
    exact (l1Norm_le_and_eq_iff_of_isMaxBalanced hT hn hmax.neg hM_mem).1

/-- Exact 3-coloring diameter of the path graph $P_n$ for $n \ge 7$:
$\mathrm{diam}(\mathcal{C}_3(P_n)) =
\binom{\lceil n/2 \rceil - 1}{2} + \binom{\lfloor n/2 \rfloor + 2}{2}$. -/
theorem diam_threeColoringGraph_pathGraph (n : ℕ) (hn : 7 ≤ n) :
    (threeColoringGraph (SimpleGraph.pathGraph n)).diam = maxThreeColoringDiam n := by
  refine le_antisymm ?_ (maxThreeColoringDiam_le_diam_pathGraph n (by omega))
  simpa only [Fintype.card_fin] using
    diam_threeColoringGraph_le_maxThreeColoringDiam
      (SimpleGraph.isTree_pathGraph.mpr (by omega)) (by simpa using hn)

/-- Extremal characterization of the path graph (`thm:path`, `thm:main` (1)): for every tree $T$
on $n \ge 7$ vertices, $\mathrm{diam}(\mathcal{C}_3(T)) =
\binom{\lceil n/2 \rceil - 1}{2} + \binom{\lfloor n/2 \rfloor + 2}{2}$ if and only if
$T \simeq_g P_n$. -/
theorem diam_threeColoringGraph_eq_maxThreeColoringDiam_iff {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 7 ≤ Fintype.card V) :
    (threeColoringGraph T).diam = maxThreeColoringDiam (Fintype.card V) ↔
      Nonempty (T ≃g SimpleGraph.pathGraph (Fintype.card V)) := by
  constructor
  · intro hdiam_eq
    let _ : Nonempty V := hT.connected.nonempty
    obtain ⟨h, hb, hdiam⟩ := exists_isBalanced_l1Norm_eq_diam hT
    have hmax : IsMaxBalanced T h :=
      ⟨hb, fun h' hb' ↦ hdiam ▸ l1Norm_le_diam_of_isBalanced hT hb'⟩
    rcases le_total 0 (labelMedian h) with hM_nonneg | hM_nonpos
    · have hM_mem := labelMedian_mem_of_nonneg_of_isMaxBalanced hT hmax hM_nonneg
      have him := (l1Norm_le_and_eq_iff_of_isMaxBalanced hT hn hmax hM_mem).2
        (hdiam.trans hdiam_eq)
      exact iso_pathGraph_of_image_eq_extremalInterval hT rfl hb.isLabeling him
    · have hM_neg_nonneg : 0 ≤ labelMedian (-h) := by
        rw [labelMedian_neg]
        linarith
      have hM_mem := labelMedian_mem_of_nonneg_of_isMaxBalanced hT hmax.neg hM_neg_nonneg
      have him := (l1Norm_le_and_eq_iff_of_isMaxBalanced hT hn hmax.neg hM_mem).2
        ((l1Norm_neg h).trans (hdiam.trans hdiam_eq))
      exact iso_pathGraph_of_image_eq_extremalInterval hT rfl hb.isLabeling.neg him
  · rintro ⟨e⟩
    rw [diam_threeColoringGraph_congr e]
    exact diam_threeColoringGraph_pathGraph (Fintype.card V) hn

end MainTheorem

end Papers.arxiv_2512_03789
