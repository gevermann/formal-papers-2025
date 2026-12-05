module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Shailesh Trivedi, "Wold-type
   decomposition for left-invertible weighted shifts on a rootless directed tree",
   arXiv:2501.01296, https://arxiv.org/abs/2501.01296, DOI:
   https://doi.org/10.4064/sm250201-5-12. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01296.Defs

/-!
# Graph-Theoretic Properties of Rootless Directed Trees

This module develops the graph-theoretic machinery for rootless directed trees and the
generation-invariance of the finiteness of $\alpha_{\boldsymbol{\lambda}}(v)$, proved under
standard Lean axioms.

## Main declarations

* Basic generation, bilateral path, and descendant API on `RootlessDirectedTree`:
  `RootlessDirectedTree.sameGen_refl`, `RootlessDirectedTree.sameGen_symm`,
  `RootlessDirectedTree.sameGen_trans`, `RootlessDirectedTree.sameGen_par_iff`,
  `RootlessDirectedTree.sameGen_of_par_eq`, `RootlessDirectedTree.parIter_bilateralPath`,
  `RootlessDirectedTree.exists_bilateralPath`, `RootlessDirectedTree.chiIter_parIter_mono`,
  `RootlessDirectedTree.parIter_mem_chiIter_parIter`,
  `RootlessDirectedTree.univ_eq_iUnion_chi`, `RootlessDirectedTree.pairwise_disjoint_chi`,
  `RootlessDirectedTree.univ_eq_iUnion_chiIter`,
  `RootlessDirectedTree.pairwise_disjoint_chiIter`, `RootlessDirectedTree.chiIter_succ`,
  `RootlessDirectedTree.chiIter_succ'`, `RootlessDirectedTree.one_le_alpha`.
* Decomposition of generations and annuli:
  `RootlessDirectedTree.generation_eq_iUnion_annulus`,
  `RootlessDirectedTree.pairwise_disjoint_annulus`,
  `RootlessDirectedTree.univ_eq_iUnion_generation_bilateralPath`,
  `RootlessDirectedTree.pairwise_disjoint_generation_bilateralPath`,
  `RootlessDirectedTree.chi_annulus_par`,
  `RootlessDirectedTree.chi_par_eq_annulus_zero_union_one`,
  `RootlessDirectedTree.disjoint_annulus_zero_one`,
  `RootlessDirectedTree.par_image_annulus_of_two_le`,
  `RootlessDirectedTree.par_image_annulus_one_subset`,
  `RootlessDirectedTree.par_image_annulus_one_eq_iff`,
  `RootlessDirectedTree.annulus_subset_of_mem_annulus_lt`,
  `RootlessDirectedTree.annulus_subset_of_mem_annulus_zero`,
  `RootlessDirectedTree.chiIter_parIter_eq_biUnion_annulus`,
  `RootlessDirectedTree.annulus_subset_chiIter_of_mem_annulus`.
* Finiteness and generation-invariance of $\alpha_{\boldsymbol{\lambda}}$:
  `alpha_lt_top_of_finite_generation`, `alpha_lt_top_iff_of_sameGen`.
* Concrete trees: `intTree` ($\mathbb{Z}$) and `treeKInfty` ($\mathcal{T}_{k, \infty}$) with
  `treeKInfty_generation_finite` and `treeKInfty_alpha_lt_top`.
* Counterexamples to the unsharpened boundary cases:
  `lemma_preparatory_iv_counterexample`, `lemma_preparatory_v_counterexample`.

## Source correspondence

Corresponds to Section 2 (`Graph theoretic necessities`: Lemma 2.1, Remark 2.2, Example 2.3, and
Proposition 2.4) of Sameer Chavan and Shailesh Trivedi, *Wold-type decomposition for
left-invertible weighted shifts on a rootless directed tree*, `arXiv:2501.01296`.

## Formalization Notes

* For `n = 1`, `T.par '' T.annulus v 1 = T.annulus (T.par v) 0` fails whenever `T.annulus v 1 = ∅`
  (witnessed by `lemma_preparatory_iv_counterexample` on `intTree`); the sharp statement is
  `RootlessDirectedTree.par_image_annulus_of_two_le` together with
  `RootlessDirectedTree.par_image_annulus_one_eq_iff`.
* For `j = n ≥ 1` and `w ∈ T.annulus v n`, `T.annulus w n ⊆ T.annulus v n` fails because
  `v ∈ T.annulus w n` while `v ∉ T.annulus v n` (witnessed by
  `lemma_preparatory_v_counterexample` on `treeKInfty 2`); the sharp statements are
  `RootlessDirectedTree.annulus_subset_of_mem_annulus_lt`,
  `RootlessDirectedTree.annulus_subset_of_mem_annulus_zero`, and
  `RootlessDirectedTree.annulus_subset_chiIter_of_mem_annulus`.
-/

public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2501_01296

/-! ### Basic API for `RootlessDirectedTree` -/

namespace RootlessDirectedTree

variable {V : Type*} (T : RootlessDirectedTree V)

/-- Every vertex belongs to its own generation. -/
theorem sameGen_refl (v : V) : T.sameGen v v := by
  rw [sameGen_iff]
  exact ⟨0, rfl⟩

/-- The same-generation relation is symmetric. -/
theorem sameGen_symm {u v : V} (h : T.sameGen u v) : T.sameGen v u := by
  rw [sameGen_iff] at h ⊢
  rcases h with ⟨n, hn⟩
  exact ⟨n, hn.symm⟩

/-- The same-generation relation is transitive. -/
theorem sameGen_trans {u v w : V} (huv : T.sameGen u v) (hvw : T.sameGen v w) :
    T.sameGen u w := by
  rw [sameGen_iff] at huv hvw ⊢
  rcases huv with ⟨m, hm⟩
  rcases hvw with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  calc
    T.parIter (m + n) u = T.parIter n (T.parIter m u) := by
      rw [Nat.add_comm, T.parIter_add]
    _ = T.parIter n (T.parIter m v) := by rw [hm]
    _ = T.parIter m (T.parIter n v) := by rw [← T.parIter_add, Nat.add_comm, T.parIter_add]
    _ = T.parIter m (T.parIter n w) := by rw [hn]
    _ = T.parIter (m + n) w := by rw [← T.parIter_add]

/-- Two vertices lie in the same generation if and only if their parents do. -/
theorem sameGen_par_iff {u v : V} :
    T.sameGen (T.par u) (T.par v) ↔ T.sameGen u v := by
  rw [sameGen_iff, sameGen_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by simpa only [parIter_succ] using hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : T.par (T.parIter n u) = T.par (T.parIter n v) := congrArg T.par hn
    rwa [← T.parIter_succ', ← T.parIter_succ', T.parIter_succ, T.parIter_succ] at h1

/-- Vertices with the same parent lie in the same generation. -/
theorem sameGen_of_par_eq {u v : V} (h : T.par u = T.par v) : T.sameGen u v := by
  rw [sameGen_iff]
  exact ⟨1, by simpa only [parIter_one] using h⟩

/-- Iterated parents along a bilateral path shift the index downward. -/
theorem parIter_bilateralPath {v : ℤ → V} (hv : T.IsBilateralPath v) (n : ℕ) (m : ℤ) :
    T.parIter n (v m) = v (m - n) := by
  rw [isBilateralPath_iff] at hv
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hstep : T.par (v m) = v (m - 1) := by
      have h := hv (m - 1)
      rwa [sub_add_cancel] at h
    rw [parIter_succ, hstep, ih (m - 1)]
    congr 1
    omega

/-- Every vertex lies on a bilateral path passing through it at index `0`. -/
theorem exists_bilateralPath (v₀ : V) :
    ∃ v : ℤ → V, T.IsBilateralPath v ∧ v 0 = v₀ := by
  let child : V → V := fun u ↦ (T.leafless u).choose
  have hchild : ∀ u : V, T.par (child u) = u := fun u ↦ (T.leafless u).choose_spec
  let v : ℤ → V := fun m ↦
    if 0 ≤ m then child^[m.toNat] v₀ else T.parIter (-m).toNat v₀
  refine ⟨v, ?_, ?_⟩
  · rw [isBilateralPath_iff]
    intro m
    by_cases hm : 0 ≤ m
    · have hm1 : 0 ≤ m + 1 := by omega
      have hto : (m + 1).toNat = m.toNat + 1 := by omega
      simp only [v, hm, hm1, ↓reduceIte, hto, Function.iterate_succ_apply', hchild]
    · by_cases hm1 : 0 ≤ m + 1
      · have hmeq : m = -1 := by omega
        subst hmeq
        simp [v]
      · have hto : (-m).toNat = (-(m + 1)).toNat + 1 := by omega
        simp only [v, hm, hm1, ↓reduceIte, hto, T.parIter_succ']
  · simp [v]

/-- The nested descendant sets
$\mathrm{Chi}^{\langle k \rangle}(\mathrm{par}^{\langle k \rangle} v)$ increase monotonically
with `k`. -/
theorem chiIter_parIter_mono (v : V) {k l : ℕ} (hkl : k ≤ l) :
    T.chiIter k (T.parIter k v) ⊆ T.chiIter l (T.parIter l v) := by
  intro w hw
  rw [mem_chiIter_iff] at hw ⊢
  have hl : l = (l - k) + k := by omega
  rw [hl, T.parIter_add, T.parIter_add, hw]

/-- Every vertex belongs to
$\mathrm{Chi}^{\langle n \rangle}(\mathrm{par}^{\langle n \rangle} v)$. -/
theorem parIter_mem_chiIter_parIter (v : V) (n : ℕ) :
    v ∈ T.chiIter n (T.parIter n v) := by
  simp

/-- The child sets $\mathrm{Chi}(v)$ cover the vertex set. -/
theorem univ_eq_iUnion_chi :
    (Set.univ : Set V) = ⋃ v : V, T.chi v := by
  ext w
  simp only [Set.mem_univ, Set.mem_iUnion, mem_chi_iff, true_iff]
  exact ⟨T.par w, rfl⟩

/-- Distinct vertices have disjoint child sets. -/
theorem pairwise_disjoint_chi :
    Pairwise fun u v : V ↦ Disjoint (T.chi u) (T.chi v) := by
  intro u v huv
  rw [Set.disjoint_left]
  intro w hwu hwv
  rw [mem_chi_iff] at hwu hwv
  exact huv (hwu.symm.trans hwv)

/-- For every `n`, the $n$-th generation descendant sets cover the vertex set. -/
theorem univ_eq_iUnion_chiIter (n : ℕ) :
    (Set.univ : Set V) = ⋃ v : V, T.chiIter n v := by
  ext w
  simp only [Set.mem_univ, Set.mem_iUnion, mem_chiIter_iff, true_iff]
  exact ⟨T.parIter n w, rfl⟩

/-- For every `n`, distinct vertices have disjoint $n$-th generation descendant sets. -/
theorem pairwise_disjoint_chiIter (n : ℕ) :
    Pairwise fun u v : V ↦ Disjoint (T.chiIter n u) (T.chiIter n v) := by
  intro u v huv
  rw [Set.disjoint_left]
  intro w hwu hwv
  rw [mem_chiIter_iff] at hwu hwv
  exact huv (hwu.symm.trans hwv)

/-- Descendants of depth `n + 1` are the `n`-th descendants of the children of `v`. -/
theorem chiIter_succ (n : ℕ) (v : V) :
    T.chiIter (n + 1) v = ⋃ w ∈ T.chi v, T.chiIter n w := by
  ext x
  simp only [mem_chiIter_iff, Set.mem_iUnion, mem_chi_iff, exists_prop]
  constructor
  · intro hx
    exact ⟨T.parIter n x, by rwa [← T.parIter_succ'], rfl⟩
  · rintro ⟨w, hwu, rfl⟩
    rwa [T.parIter_succ']

/-- Descendants of depth `n + 1` are the children of the `n`-th descendants of `v`. -/
theorem chiIter_succ' (n : ℕ) (v : V) :
    T.chiIter (n + 1) v = ⋃ w ∈ T.chiIter n v, T.chi w := by
  ext x
  simp only [mem_chiIter_iff, Set.mem_iUnion, mem_chi_iff, exists_prop]
  constructor
  · intro hx
    exact ⟨T.par x, by rwa [← T.parIter_succ], rfl⟩
  · rintro ⟨w, hwu, rfl⟩
    rwa [T.parIter_succ]

/-- The series $\alpha_{\boldsymbol{\lambda}}(v)$ is bounded below by `1`
(from the `n = 0` term). -/
theorem one_le_alpha (lam : V → ℝ) (v : V) :
    1 ≤ alpha T lam v := by
  rw [alpha_def]
  let g : ℕ → ℝ≥0∞ := fun n ↦
    ∑' u : T.annulus v n, ENNReal.ofReal ((weightProd T lam n u.1 / weightProd T lam n v) ^ 2)
  have h0 : g 0 ≤ ∑' n : ℕ, g n := le_tsum g 0
  have hv0 : v ∈ T.annulus v 0 := by simp
  have h1 :
      ENNReal.ofReal ((weightProd T lam 0 v / weightProd T lam 0 v) ^ 2) ≤ g 0 :=
    le_tsum
      (fun u : T.annulus v 0 ↦
        ENNReal.ofReal ((weightProd T lam 0 u.1 / weightProd T lam 0 v) ^ 2))
      ⟨v, hv0⟩
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal ((weightProd T lam 0 v / weightProd T lam 0 v) ^ 2) := by simp
    _ ≤ g 0 := h1
    _ ≤ ∑' n : ℕ, g n := h0

/-! ### Decomposition of generations and annuli -/

private theorem annulus_subset_chiIter (v : V) (n : ℕ) :
    T.annulus v n ⊆ T.chiIter n (T.parIter n v) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [annulus_succ]
    exact Set.sdiff_subset

/-- The descendant set $\mathrm{Chi}^{\langle n \rangle}(\mathrm{par}^{\langle n \rangle} v)$ is
the union of the annuli $A(v, i)$ for `i ≤ n`. -/
theorem chiIter_parIter_eq_biUnion_annulus (v : V) (n : ℕ) :
    T.chiIter n (T.parIter n v) = ⋃ i ≤ n, T.annulus v i := by
  induction n with
  | zero =>
    ext u
    simp
  | succ n ih =>
    have hsub : T.chiIter n (T.parIter n v) ⊆ T.chiIter (n + 1) (T.parIter (n + 1) v) :=
      T.chiIter_parIter_mono v (Nat.le_succ n)
    ext u
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hu
      by_cases hprev : u ∈ T.chiIter n (T.parIter n v)
      · rw [ih] at hprev
        simp only [Set.mem_iUnion, exists_prop] at hprev
        rcases hprev with ⟨i, hi, hui⟩
        exact ⟨i, Nat.le_succ_of_le hi, hui⟩
      · exact ⟨n + 1, le_rfl, by rw [annulus_succ]; exact ⟨hu, hprev⟩⟩
    · rintro ⟨i, hi, hui⟩
      rcases Nat.lt_or_eq_of_le hi with hlt | rfl
      · have hle : i ≤ n := Nat.lt_succ_iff.mp hlt
        apply hsub
        rw [ih]
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨i, hle, hui⟩
      · exact T.annulus_subset_chiIter v (n + 1) hui

/-- The generation of a vertex is the union of its annuli. -/
theorem generation_eq_iUnion_annulus (v : V) :
    T.generation v = ⋃ n : ℕ, T.annulus v n := by
  ext u
  simp only [mem_generation_iff, sameGen_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    have hu : u ∈ T.chiIter n (T.parIter n v) := by rwa [mem_chiIter_iff]
    rw [T.chiIter_parIter_eq_biUnion_annulus v n] at hu
    simp only [Set.mem_iUnion, exists_prop] at hu
    rcases hu with ⟨i, -, hui⟩
    exact ⟨i, hui⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (mem_chiIter_iff T).mp (T.annulus_subset_chiIter v n hn)⟩

/-- Distinct annuli around the same vertex are disjoint. -/
theorem pairwise_disjoint_annulus (v : V) :
    Pairwise fun m n : ℕ ↦ Disjoint (T.annulus v m) (T.annulus v n) := by
  have hlt : ∀ {m n : ℕ}, m < n → Disjoint (T.annulus v m) (T.annulus v n) := by
    intro m n hmn
    cases n with
    | zero => omega
    | succ k =>
      rw [Set.disjoint_left]
      intro u hum huk
      have hmk : m ≤ k := Nat.lt_succ_iff.mp hmn
      have huk' : u ∈ T.chiIter k (T.parIter k v) :=
        T.chiIter_parIter_mono v hmk (T.annulus_subset_chiIter v m hum)
      rw [annulus_succ] at huk
      exact huk.2 huk'
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- The generations along any bilateral path cover the vertex set. -/
theorem univ_eq_iUnion_generation_bilateralPath {v : ℤ → V} (hv : T.IsBilateralPath v) :
    (Set.univ : Set V) = ⋃ m : ℤ, T.generation (v m) := by
  ext u
  simp only [Set.mem_univ, Set.mem_iUnion, mem_generation_iff, sameGen_iff, true_iff]
  rcases T.connected u (v 0) with ⟨p, q, hpq⟩
  refine ⟨(p : ℤ) - (q : ℤ), p, ?_⟩
  rw [T.parIter_bilateralPath hv p ((p : ℤ) - (q : ℤ))]
  have h0 : T.parIter q (v 0) = v (-(q : ℤ)) := by
    simpa using T.parIter_bilateralPath hv q 0
  have hsub : ((p : ℤ) - (q : ℤ)) - (p : ℤ) = -(q : ℤ) := by omega
  rw [hsub, ← h0, parIter_def, parIter_def]
  exact hpq

/-- Generations at distinct indices of a bilateral path are disjoint. -/
theorem pairwise_disjoint_generation_bilateralPath {v : ℤ → V} (hv : T.IsBilateralPath v) :
    Pairwise fun m k : ℤ ↦ Disjoint (T.generation (v m)) (T.generation (v k)) := by
  have hlt : ∀ {m k : ℤ}, m < k → Disjoint (T.generation (v m)) (T.generation (v k)) := by
    intro m k hmk
    rw [Set.disjoint_left]
    intro u hum huk
    rw [mem_generation_iff] at hum huk
    have hsg : T.sameGen (v m) (v k) := T.sameGen_trans (T.sameGen_symm hum) huk
    rw [sameGen_iff] at hsg
    rcases hsg with ⟨n, hn⟩
    rw [T.parIter_bilateralPath hv n m, T.parIter_bilateralPath hv n k] at hn
    let d : ℕ := (k - m).toNat
    have hdpos : 0 < d := by omega
    have hdeq : (k - n) - (d : ℤ) = m - n := by omega
    have hcyc : T.par^[d] (v (k - n)) = v (k - n) := by
      rw [← parIter_def, T.parIter_bilateralPath hv d (k - n), hdeq, hn]
    exact T.acyclic (v (k - n)) d hdpos hcyc
  intro m k hmk
  rcases lt_or_gt_of_ne hmk with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- For `n ≥ 1`, the children of the annulus $A(\mathrm{par}(v), n)$ form $A(v, n + 1)$. -/
theorem chi_annulus_par (v : V) {n : ℕ} (hn : 1 ≤ n) :
    (⋃ w ∈ T.annulus (T.par v) n, T.chi w) = T.annulus v (n + 1) := by
  cases n with
  | zero => omega
  | succ k =>
    ext x
    simp only [Set.mem_iUnion, mem_chi_iff, exists_prop, annulus_succ, Set.mem_sdiff,
      mem_chiIter_iff]
    constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa only [parIter_succ] using h1, by simpa only [parIter_succ] using h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨T.par x, ⟨by simpa only [parIter_succ] using h1,
        by simpa only [parIter_succ] using h2⟩, rfl⟩

/-- The children of $\mathrm{par}(v)$ decompose as $A(v, 0) \cup A(v, 1)$. -/
theorem chi_par_eq_annulus_zero_union_one (v : V) :
    T.chi (T.par v) = T.annulus v 0 ∪ T.annulus v 1 := by
  ext x
  simp only [mem_chi_iff, Set.mem_union, annulus_zero, Set.mem_singleton_iff, annulus_succ,
    Set.mem_sdiff, mem_chiIter_iff, parIter_zero]
  by_cases h : x = v
  · subst h; simp
  · simp [h]

/-- The zeroth and first annuli around a vertex are disjoint. -/
theorem disjoint_annulus_zero_one (v : V) :
    Disjoint (T.annulus v 0) (T.annulus v 1) :=
  T.pairwise_disjoint_annulus v (by omega)

/-- For `n ≥ 2`, the parent image of $A(v, n)$ is $A(\mathrm{par}(v), n - 1)$. -/
theorem par_image_annulus_of_two_le (v : V) {n : ℕ} (hn : 2 ≤ n) :
    T.par '' T.annulus v n = T.annulus (T.par v) (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub]
  ext y
  simp only [Set.mem_image, annulus_succ, Set.mem_sdiff, mem_chiIter_iff]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨by simpa only [parIter_succ] using h1, by simpa only [parIter_succ] using h2⟩
  · rintro ⟨h1, h2⟩
    rcases T.leafless y with ⟨x, rfl⟩
    exact ⟨x, ⟨by simpa only [parIter_succ] using h1,
      by simpa only [parIter_succ] using h2⟩, rfl⟩

/-- The parent image of $A(v, 1)$ is contained in $A(\mathrm{par}(v), 0)$. -/
theorem par_image_annulus_one_subset (v : V) :
    T.par '' T.annulus v 1 ⊆ T.annulus (T.par v) 0 := by
  rintro y ⟨x, hx, rfl⟩
  rw [annulus_succ] at hx
  simp only [annulus_zero, Set.mem_singleton_iff]
  simpa using hx.1

/-- The parent image of $A(v, 1)$ equals $A(\mathrm{par}(v), 0)$ if and only if $A(v, 1)$ is
nonempty. -/
theorem par_image_annulus_one_eq_iff (v : V) :
    T.par '' T.annulus v 1 = T.annulus (T.par v) 0 ↔ (T.annulus v 1).Nonempty := by
  constructor
  · intro h
    have hmem : T.par v ∈ T.par '' T.annulus v 1 := by
      rw [h, annulus_zero]
      rfl
    rcases hmem with ⟨x, hx, -⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    apply Set.Subset.antisymm (T.par_image_annulus_one_subset v)
    intro y hy
    rw [annulus_zero, Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨x, hx, ?_⟩
    rw [annulus_succ] at hx
    simpa using hx.1

/-- If `w ∈ A(v, n)` and `j < n`, then $A(w, j) \subseteq A(v, n)$. -/
theorem annulus_subset_of_mem_annulus_lt {v w : V} {n j : ℕ}
    (hw : w ∈ T.annulus v n) (hjn : j < n) :
    T.annulus w j ⊆ T.annulus v n := by
  cases n with
  | zero => omega
  | succ k =>
    have hjk : j ≤ k := Nat.lt_succ_iff.mp hjn
    rw [annulus_succ] at hw
    have hw1 : T.parIter (k + 1) w = T.parIter (k + 1) v := (mem_chiIter_iff T).mp hw.1
    have hw2 : T.parIter k w ≠ T.parIter k v := by
      simpa [mem_chiIter_iff] using hw.2
    intro u hu
    have huj : u ∈ T.chiIter j (T.parIter j w) := T.annulus_subset_chiIter w j hu
    have huk : T.parIter k u = T.parIter k w :=
      (mem_chiIter_iff T).mp (T.chiIter_parIter_mono w hjk huj)
    rw [annulus_succ]
    refine ⟨?_, ?_⟩
    · rw [mem_chiIter_iff, T.parIter_succ', huk, ← T.parIter_succ', hw1]
    · rw [mem_chiIter_iff, huk]
      exact hw2

/-- If `w ∈ A(v, 0)`, then $A(w, 0) \subseteq A(v, 0)$. -/
theorem annulus_subset_of_mem_annulus_zero {v w : V} (hw : w ∈ T.annulus v 0) :
    T.annulus w 0 ⊆ T.annulus v 0 := by
  rw [annulus_zero, Set.mem_singleton_iff] at hw
  subst hw
  exact Set.Subset.rfl

/-- If `w ∈ A(v, n)`, then $A(w, n) \subseteq \mathrm{Chi}^{\langle n \rangle}
(\mathrm{par}^{\langle n \rangle} v)$. -/
theorem annulus_subset_chiIter_of_mem_annulus {v w : V} {n : ℕ} (hw : w ∈ T.annulus v n) :
    T.annulus w n ⊆ T.chiIter n (T.parIter n v) := by
  have hwn : T.parIter n w = T.parIter n v :=
    (mem_chiIter_iff T).mp (T.annulus_subset_chiIter v n hw)
  intro u hu
  have hun : T.parIter n u = T.parIter n w :=
    (mem_chiIter_iff T).mp (T.annulus_subset_chiIter w n hu)
  rw [mem_chiIter_iff, hun, hwn]

end RootlessDirectedTree

/-! ### Finite generations and finiteness of $\alpha_{\boldsymbol{\lambda}}$ -/

/-- If a generation $\mathscr{G}_v$ is finite, then $A(v, n)$ is eventually empty, every annulus
$A(v, n)$ is finite, and $\alpha_{\boldsymbol{\lambda}}(v) < \infty$. -/
theorem alpha_lt_top_of_finite_generation {V : Type*} {T : RootlessDirectedTree V}
    {lam : V → ℝ} {v : V} (hfin : (T.generation v).Finite) :
    (∃ n₀ : ℕ, ∀ n ≥ n₀, T.annulus v n = ∅) ∧
      (∀ n : ℕ, (T.annulus v n).Finite) ∧
      alpha T lam v < ⊤ := by
  have hann_sub : ∀ n : ℕ, T.annulus v n ⊆ T.generation v := by
    intro n
    rw [T.generation_eq_iUnion_annulus v]
    exact Set.subset_iUnion (fun k ↦ T.annulus v k) n
  have hann_fin : ∀ n : ℕ, (T.annulus v n).Finite := fun n ↦ hfin.subset (hann_sub n)
  let S : Set ℕ := {n : ℕ | (T.annulus v n).Nonempty}
  have hSfin : S.Finite := by
    classical
    let f : ℕ → V := fun n ↦ if h : (T.annulus v n).Nonempty then h.choose else v
    have hf_mem : ∀ n ∈ S, f n ∈ T.annulus v n := by
      intro n hn
      have hn' : (T.annulus v n).Nonempty := hn
      simp only [f, hn', ↓reduceDIte]
      exact hn'.choose_spec
    have hf_inj : Set.InjOn f S := by
      intro m hm n hn hmn
      by_contra hne
      have hdisj := T.pairwise_disjoint_annulus v hne
      exact Set.disjoint_left.mp hdisj (hf_mem m hm) (hmn ▸ hf_mem n hn)
    have hf_maps : Set.MapsTo f S (T.generation v) :=
      fun n hn ↦ hann_sub n (hf_mem n hn)
    exact Set.Finite.of_finite_image (hfin.subset (Set.image_subset_iff.mpr hf_maps)) hf_inj
  have hev : ∃ n₀ : ℕ, ∀ n ≥ n₀, T.annulus v n = ∅ := by
    refine ⟨hSfin.toFinset.sup id + 1, ?_⟩
    intro n hn
    by_contra hne
    have hmem : n ∈ S := Set.nonempty_iff_ne_empty.mpr hne
    have hle : n ≤ hSfin.toFinset.sup id :=
      Finset.le_sup (f := id) (hSfin.mem_toFinset.mpr hmem)
    omega
  rcases hev with ⟨n₀, hn₀⟩
  refine ⟨⟨n₀, hn₀⟩, hann_fin, ?_⟩
  rw [alpha_def]
  have houter :
      (∑' n : ℕ, ∑' u : T.annulus v n,
        ENNReal.ofReal ((weightProd T lam n u.1 / weightProd T lam n v) ^ 2)) =
      ∑ n ∈ Finset.range n₀, ∑' u : T.annulus v n,
        ENNReal.ofReal ((weightProd T lam n u.1 / weightProd T lam n v) ^ 2) := by
    refine tsum_eq_sum fun n hn ↦ ?_
    have hge : n ≥ n₀ := by simpa [Finset.mem_range] using hn
    have hemp : IsEmpty (T.annulus v n) := by
      rw [hn₀ n hge]
      infer_instance
    exact tsum_empty
  rw [houter]
  refine ENNReal.sum_lt_top.mpr fun n _ ↦ ?_
  have : Finite (T.annulus v n) := (hann_fin n).to_subtype
  have : Fintype (T.annulus v n) := Fintype.ofFinite (T.annulus v n)
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun u _ ↦ ENNReal.ofReal_lt_top

/-! ### Concrete trees: $\mathbb{Z}$ and $\mathcal{T}_{k, \infty}$ -/

private theorem int_sub_one_iterate (n : ℕ) (m : ℤ) :
    (fun x : ℤ ↦ x - 1)^[n] m = m - n := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    omega

/-- The standard rootless directed tree on `ℤ` with parent function `m ↦ m - 1` and directed
edges `(m, m + 1)`. -/
def intTree : RootlessDirectedTree ℤ where
  par m := m - 1
  nonempty := ⟨0⟩
  acyclic m n hn := by
    rw [int_sub_one_iterate]
    omega
  connected u v := by
    refine ⟨(u - v).toNat, (v - u).toNat, ?_⟩
    rw [int_sub_one_iterate, int_sub_one_iterate]
    omega
  leafless v := ⟨v + 1, by dsimp; omega⟩

@[simp]
theorem intTree_par (m : ℤ) : intTree.par m = m - 1 := by
  rfl

@[simp]
theorem intTree_parIter (n : ℕ) (m : ℤ) : intTree.parIter n m = m - n := by
  rw [RootlessDirectedTree.parIter_def]
  exact int_sub_one_iterate n m

@[simp]
theorem intTree_chi (m : ℤ) : intTree.chi m = {m + 1} := by
  ext x
  simp only [RootlessDirectedTree.mem_chi_iff, intTree_par, Set.mem_singleton_iff]
  omega

/-- Every positive-index annulus in `intTree` is empty. -/
theorem intTree_annulus_succ (m : ℤ) (n : ℕ) : intTree.annulus m (n + 1) = ∅ := by
  ext x
  simp only [RootlessDirectedTree.annulus_succ, Set.mem_sdiff,
    RootlessDirectedTree.mem_chiIter_iff, intTree_parIter, Set.mem_empty_iff_false, iff_false,
    not_and, not_not]
  omega

/-- The vertex set of the rootless directed tree $\mathcal{T}_{k, \infty}$:
$\{(0, 0), (m, n) : m \ge 1, 1 \le n \le k\} \cup \{(-m, 0) : m \ge 1\}$. -/
abbrev TreeKInftyVertex (k : ℕ) : Type :=
  {p : ℤ × ℕ // (p.1 ≤ 0 ∧ p.2 = 0) ∨ (1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ k)}

private def treeKInftyPar (k : ℕ) (v : TreeKInftyVertex k) : TreeKInftyVertex k :=
  if h : 1 < v.1.1 then
    ⟨(v.1.1 - 1, v.1.2), Or.inr ⟨by omega, by
      rcases v.2 with ⟨h0, _⟩ | ⟨_, h1, h2⟩
      · omega
      · exact ⟨h1, h2⟩⟩⟩
  else
    ⟨(v.1.1 - 1, 0), Or.inl ⟨by omega, rfl⟩⟩

private theorem treeKInftyPar_fst (k : ℕ) (v : TreeKInftyVertex k) :
    (treeKInftyPar k v).1.1 = v.1.1 - 1 := by
  unfold treeKInftyPar
  split_ifs <;> rfl

private theorem treeKInftyPar_iterate_fst (k : ℕ) (n : ℕ) (v : TreeKInftyVertex k) :
    ((treeKInftyPar k)^[n] v).1.1 = v.1.1 - n := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, treeKInftyPar_fst]
    omega

/-- The rootless directed tree $\mathcal{T}_{k, \infty}$ with `k ≥ 1` forward branches attached
to a single backward ray. -/
def treeKInfty (k : ℕ) (hk : 1 ≤ k) : RootlessDirectedTree (TreeKInftyVertex k) where
  par := treeKInftyPar k
  nonempty := ⟨⟨(0, 0), Or.inl ⟨le_rfl, rfl⟩⟩⟩
  acyclic v n hn := by
    intro h
    have hfst := congrArg (fun x : TreeKInftyVertex k ↦ x.1.1) h
    rw [treeKInftyPar_iterate_fst] at hfst
    omega
  connected u v := by
    let c : ℤ := min (min u.1.1 v.1.1) 0
    refine ⟨(u.1.1 - c).toNat, (v.1.1 - c).toNat, ?_⟩
    have hu1 : ((treeKInftyPar k)^[(u.1.1 - c).toNat] u).1.1 = c := by
      rw [treeKInftyPar_iterate_fst]
      omega
    have hv1 : ((treeKInftyPar k)^[(v.1.1 - c).toNat] v).1.1 = c := by
      rw [treeKInftyPar_iterate_fst]
      omega
    have hc : c ≤ 0 := min_le_right _ _
    have hu2 : ((treeKInftyPar k)^[(u.1.1 - c).toNat] u).1.2 = 0 := by
      rcases ((treeKInftyPar k)^[(u.1.1 - c).toNat] u).2 with ⟨_, h0⟩ | ⟨h1, _⟩
      · exact h0
      · omega
    have hv2 : ((treeKInftyPar k)^[(v.1.1 - c).toNat] v).1.2 = 0 := by
      rcases ((treeKInftyPar k)^[(v.1.1 - c).toNat] v).2 with ⟨_, h0⟩ | ⟨h1, _⟩
      · exact h0
      · omega
    apply Subtype.ext
    exact Prod.ext (hu1.trans hv1.symm) (hu2.trans hv2.symm)
  leafless v := by
    by_cases hneg : v.1.1 < 0
    · refine ⟨⟨(v.1.1 + 1, 0), Or.inl ⟨by omega, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      have hv2 : v.1.2 = 0 := by
        rcases v.2 with ⟨_, h0⟩ | ⟨h1, _⟩
        · exact h0
        · omega
      have hnot : ¬ (1 : ℤ) < v.1.1 + 1 := by omega
      unfold treeKInftyPar
      simp only [hnot, ↓reduceDIte]
      exact Prod.ext (by omega) hv2.symm
    · by_cases hzero : v.1.1 = 0
      · refine ⟨⟨(1, 1), Or.inr ⟨le_rfl, le_rfl, hk⟩⟩, ?_⟩
        apply Subtype.ext
        have hv2 : v.1.2 = 0 := by
          rcases v.2 with ⟨_, h0⟩ | ⟨h1, _⟩
          · exact h0
          · omega
        unfold treeKInftyPar
        simp only [lt_irrefl, ↓reduceDIte]
        exact Prod.ext (by omega) hv2.symm
      · have hpos : 1 ≤ v.1.1 := by omega
        have hv2 : 1 ≤ v.1.2 ∧ v.1.2 ≤ k := by
          rcases v.2 with ⟨h0, _⟩ | ⟨_, h1, h2⟩
          · omega
          · exact ⟨h1, h2⟩
        refine ⟨⟨(v.1.1 + 1, v.1.2), Or.inr ⟨by omega, hv2.1, hv2.2⟩⟩, ?_⟩
        apply Subtype.ext
        have hgt : (1 : ℤ) < v.1.1 + 1 := by omega
        unfold treeKInftyPar
        simp only [hgt, ↓reduceDIte]
        exact Prod.ext (by omega) rfl

@[simp]
theorem treeKInfty_par_fst (k : ℕ) (hk : 1 ≤ k) (v : TreeKInftyVertex k) :
    ((treeKInfty k hk).par v).1.1 = v.1.1 - 1 :=
  treeKInftyPar_fst k v

/-- The parent formula in `treeKInfty` on the forward branches (`1 < v.1.1`). -/
theorem treeKInfty_par_of_one_lt (k : ℕ) (hk : 1 ≤ k) {v : TreeKInftyVertex k}
    (h : 1 < v.1.1) :
    ((treeKInfty k hk).par v).1 = (v.1.1 - 1, v.1.2) := by
  change (treeKInftyPar k v).1 = (v.1.1 - 1, v.1.2)
  unfold treeKInftyPar
  simp [h]

/-- The parent formula in `treeKInfty` for vertices with first coordinate `≤ 1`. -/
theorem treeKInfty_par_of_le_one (k : ℕ) (hk : 1 ≤ k) {v : TreeKInftyVertex k}
    (h : v.1.1 ≤ 1) :
    ((treeKInfty k hk).par v).1 = (v.1.1 - 1, 0) := by
  change (treeKInftyPar k v).1 = (v.1.1 - 1, 0)
  have hnot : ¬ 1 < v.1.1 := by omega
  unfold treeKInftyPar
  simp [hnot]

/-- Every generation in $\mathcal{T}_{k, \infty}$ is finite. -/
theorem treeKInfty_generation_finite (k : ℕ) (hk : 1 ≤ k) (v : TreeKInftyVertex k) :
    ((treeKInfty k hk).generation v).Finite := by
  have hfst_eq : ∀ u ∈ (treeKInfty k hk).generation v, u.1.1 = v.1.1 := by
    intro u hu
    rw [RootlessDirectedTree.mem_generation_iff, RootlessDirectedTree.sameGen_iff] at hu
    rcases hu with ⟨n, hn⟩
    rw [RootlessDirectedTree.parIter_def, RootlessDirectedTree.parIter_def] at hn
    have h1 := congrArg (fun x : TreeKInftyVertex k ↦ x.1.1) hn
    change ((treeKInftyPar k)^[n] u).1.1 = ((treeKInftyPar k)^[n] v).1.1 at h1
    rw [treeKInftyPar_iterate_fst, treeKInftyPar_iterate_fst] at h1
    omega
  have hinj : Set.InjOn (fun u : TreeKInftyVertex k ↦ u.1.2)
      ((treeKInfty k hk).generation v) := by
    intro u₁ hu₁ u₂ hu₂ h2
    apply Subtype.ext
    exact Prod.ext ((hfst_eq u₁ hu₁).trans (hfst_eq u₂ hu₂).symm) h2
  have hmaps : Set.MapsTo (fun u : TreeKInftyVertex k ↦ u.1.2)
      ((treeKInfty k hk).generation v) (Set.Iic k) := by
    intro u _
    rcases u.2 with ⟨_, h0⟩ | ⟨_, _, hle⟩
    · simp [h0]
    · exact hle
  exact Set.Finite.of_finite_image
    ((Set.finite_Iic k).subset (Set.image_subset_iff.mpr hmaps)) hinj

/-- On $\mathcal{T}_{k, \infty}$, $\alpha_{\boldsymbol{\lambda}}(v) < \infty$ at every vertex. -/
theorem treeKInfty_alpha_lt_top (k : ℕ) (hk : 1 ≤ k)
    (lam : TreeKInftyVertex k → ℝ) (v : TreeKInftyVertex k) :
    alpha (treeKInfty k hk) lam v < ⊤ :=
  (alpha_lt_top_of_finite_generation (lam := lam) (treeKInfty_generation_finite k hk v)).2.2

/-! ### Generation-invariance of finiteness of $\alpha_{\boldsymbol{\lambda}}$ -/

private theorem parIter_eq_of_le {V : Type*} (T : RootlessDirectedTree V) {v w : V}
    {n₀ n : ℕ} (h : T.parIter n₀ v = T.parIter n₀ w) (hle : n₀ ≤ n) :
    T.parIter n v = T.parIter n w := by
  have hn : n = (n - n₀) + n₀ := by omega
  rw [hn, T.parIter_add, T.parIter_add, h]

private theorem weightProd_ratio_eq_of_parIter_eq {V : Type*} (T : RootlessDirectedTree V)
    {lam : V → ℝ} (hpos : ∀ u : V, 0 < lam u) {u x : V} {j n : ℕ}
    (hjn : j ≤ n) (hpar : T.parIter j u = T.parIter j x) :
    weightProd T lam n u / weightProd T lam n x =
      weightProd T lam j u / weightProd T lam j x := by
  have hn : n = j + (n - j) := by omega
  rw [hn, weightProd_add, weightProd_add, hpar]
  have hne : weightProd T lam (n - j) (T.parIter j x) ≠ 0 :=
    ne_of_gt (weightProd_pos hpos (n - j) (T.parIter j x))
  exact mul_div_mul_right _ _ hne

private theorem tsum_subtype_le_of_subset {α : Type*} {A B : Set α} (hAB : A ⊆ B)
    (f : α → ℝ≥0∞) :
    (∑' u : A, f u.1) ≤ ∑' u : B, f u.1 := by
  rw [tsum_subtype A f, tsum_subtype B f]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hAB hx)]
  · simp [Set.indicator_of_notMem hx]

private theorem tsum_biUnion_finset_le {α ι : Type*} (S : Finset ι) (A : ι → Set α)
    (f : α → ℝ≥0∞) :
    (∑' u : (⋃ i ∈ S, A i), f u.1) ≤ ∑ i ∈ S, ∑' u : A i, f u.1 := by
  rw [tsum_subtype (⋃ i ∈ S, A i) f]
  have hpt : ∀ x : α, (⋃ i ∈ S, A i).indicator f x ≤ ∑ i ∈ S, (A i).indicator f x := by
    intro x
    by_cases hx : x ∈ ⋃ i ∈ S, A i
    · rw [Set.indicator_of_mem hx]
      simp only [Set.mem_iUnion, exists_prop] at hx
      rcases hx with ⟨i, hi, hxi⟩
      calc
        f x = (A i).indicator f x := (Set.indicator_of_mem hxi f).symm
        _ ≤ ∑ j ∈ S, (A j).indicator f x :=
          Finset.single_le_sum (f := fun j ↦ (A j).indicator f x) (fun _ _ ↦ zero_le) hi
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  calc
    (∑' x : α, (⋃ i ∈ S, A i).indicator f x)
      ≤ ∑' x : α, ∑ i ∈ S, (A i).indicator f x := tsum_le_tsum hpt
    _ = ∑ i ∈ S, ∑' x : α, (A i).indicator f x :=
      Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)
    _ = ∑ i ∈ S, ∑' u : A i, f u.1 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tsum_subtype (A i) f]

private theorem alpha_lt_top_of_sameGen {V : Type*} {T : RootlessDirectedTree V}
    {lam : V → ℝ} (hpos : ∀ u : V, 0 < lam u) {v w : V}
    (h : T.sameGen v w) (hv : alpha T lam v < ⊤) :
    alpha T lam w < ⊤ := by
  rw [RootlessDirectedTree.sameGen_iff] at h
  rcases h with ⟨n₀, hn₀⟩
  let term : V → ℕ → ℝ≥0∞ := fun x n ↦
    ∑' u : T.annulus x n, ENNReal.ofReal ((weightProd T lam n u.1 / weightProd T lam n x) ^ 2)
  have halpha_eq : ∀ x : V, alpha T lam x =
      (∑ n ∈ Finset.range (n₀ + 1), term x n) + ∑' k : ℕ, term x (k + (n₀ + 1)) := by
    intro x
    rw [alpha_def]
    exact (Summable.sum_add_tsum_nat_add' (f := term x) (k := n₀ + 1)
      CompleteLattice.summable).symm
  -- Step 1: Control the tail `n ≥ n₀ + 1`.
  have hann_eq : ∀ k : ℕ, T.annulus v (k + (n₀ + 1)) = T.annulus w (k + (n₀ + 1)) := by
    intro k
    have hk : k + (n₀ + 1) = (k + n₀) + 1 := by omega
    rw [hk, RootlessDirectedTree.annulus_succ, RootlessDirectedTree.annulus_succ]
    rw [parIter_eq_of_le T hn₀ (by omega : n₀ ≤ k + n₀ + 1),
      parIter_eq_of_le T hn₀ (by omega : n₀ ≤ k + n₀)]
  let cTail : ℝ≥0∞ :=
    ENNReal.ofReal ((weightProd T lam n₀ w / weightProd T lam n₀ v) ^ 2)
  have hcTail_ne : cTail ≠ 0 := by
    have hpos_r : 0 < (weightProd T lam n₀ w / weightProd T lam n₀ v) ^ 2 :=
      sq_pos_of_pos (div_pos (weightProd_pos hpos n₀ w) (weightProd_pos hpos n₀ v))
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hpos_r)
  have hterm_tail : ∀ k : ℕ, term v (k + (n₀ + 1)) = cTail * term w (k + (n₀ + 1)) := by
    intro k
    let n : ℕ := k + (n₀ + 1)
    have hratio : ∀ u : V,
        (weightProd T lam n u / weightProd T lam n v) ^ 2 =
          (weightProd T lam n₀ w / weightProd T lam n₀ v) ^ 2 *
            (weightProd T lam n u / weightProd T lam n w) ^ 2 := by
      intro u
      have hvw : weightProd T lam n w / weightProd T lam n v =
          weightProd T lam n₀ w / weightProd T lam n₀ v :=
        weightProd_ratio_eq_of_parIter_eq T hpos (by omega : n₀ ≤ n) hn₀.symm
      have hwn_ne : weightProd T lam n w ≠ 0 := ne_of_gt (weightProd_pos hpos n w)
      have hvn_ne : weightProd T lam n v ≠ 0 := ne_of_gt (weightProd_pos hpos n v)
      have hlin : weightProd T lam n u / weightProd T lam n v =
          (weightProd T lam n₀ w / weightProd T lam n₀ v) *
            (weightProd T lam n u / weightProd T lam n w) := by
        rw [← hvw]
        field_simp [hwn_ne, hvn_ne]
      rw [hlin, mul_pow]
    change (∑' u : T.annulus v n,
        ENNReal.ofReal ((weightProd T lam n u.1 / weightProd T lam n v) ^ 2)) =
      cTail * ∑' u : T.annulus w n,
        ENNReal.ofReal ((weightProd T lam n u.1 / weightProd T lam n w) ^ 2)
    rw [hann_eq k, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u ↦ ?_
    rw [hratio u.1, ENNReal.ofReal_mul (sq_nonneg _)]
  have htail_v_lt : (∑' k : ℕ, term v (k + (n₀ + 1))) < ⊤ := by
    have hle : (∑' k : ℕ, term v (k + (n₀ + 1))) ≤ alpha T lam v := by
      rw [halpha_eq v]
      exact le_add_self
    exact lt_of_le_of_lt hle hv
  have htail_w_lt : (∑' k : ℕ, term w (k + (n₀ + 1))) < ⊤ := by
    have hmul : cTail * (∑' k : ℕ, term w (k + (n₀ + 1))) < ⊤ := by
      rw [← ENNReal.tsum_mul_left]
      simpa only [hterm_tail] using htail_v_lt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hcTail_ne] at hmul
    exact lt_irrefl ⊤ hmul
  -- Step 2: Control the finite head `j ≤ n₀`.
  have hhead_v_lt : (∑ i ∈ Finset.range (n₀ + 1), term v i) < ⊤ := by
    have hle : (∑ i ∈ Finset.range (n₀ + 1), term v i) ≤ alpha T lam v := by
      rw [halpha_eq v]
      exact le_self_add
    exact lt_of_le_of_lt hle hv
  let f : V → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal ((weightProd T lam n₀ u / weightProd T lam n₀ v) ^ 2)
  have hchi_lt : (∑' u : T.chiIter n₀ (T.parIter n₀ v), f u.1) < ⊤ := by
    have hunion : T.chiIter n₀ (T.parIter n₀ v) =
        ⋃ i ∈ Finset.range (n₀ + 1), T.annulus v i := by
      rw [T.chiIter_parIter_eq_biUnion_annulus v n₀]
      ext u
      simp
    have hle1 : (∑' u : T.chiIter n₀ (T.parIter n₀ v), f u.1) ≤
        ∑ i ∈ Finset.range (n₀ + 1), ∑' u : T.annulus v i, f u.1 := by
      rw [hunion]
      exact tsum_biUnion_finset_le (Finset.range (n₀ + 1)) (fun i ↦ T.annulus v i) f
    have hsum_eq : (∑ i ∈ Finset.range (n₀ + 1), ∑' u : T.annulus v i, f u.1) =
        ∑ i ∈ Finset.range (n₀ + 1), term v i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine tsum_congr fun u ↦ ?_
      have hpar : T.parIter i u.1 = T.parIter i v :=
        (RootlessDirectedTree.mem_chiIter_iff T).mp (T.annulus_subset_chiIter v i u.2)
      simp only [f]
      rw [weightProd_ratio_eq_of_parIter_eq T hpos hi_le hpar]
    exact lt_of_le_of_lt (hle1.trans_eq hsum_eq) hhead_v_lt
  have hhead_w_lt : (∑ j ∈ Finset.range (n₀ + 1), term w j) < ⊤ := by
    refine ENNReal.sum_lt_top.mpr fun j hj ↦ ?_
    have hj_le : j ≤ n₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    let cHead : ℝ≥0∞ :=
      ENNReal.ofReal ((weightProd T lam n₀ v / weightProd T lam n₀ w) ^ 2)
    have hterm_eq : term w j = cHead * ∑' u : T.annulus w j, f u.1 := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun u ↦ ?_
      have hpar : T.parIter j u.1 = T.parIter j w :=
        (RootlessDirectedTree.mem_chiIter_iff T).mp (T.annulus_subset_chiIter w j u.2)
      have hrat := weightProd_ratio_eq_of_parIter_eq T hpos hj_le hpar
      have hvn_ne : weightProd T lam n₀ v ≠ 0 := ne_of_gt (weightProd_pos hpos n₀ v)
      have hwn_ne : weightProd T lam n₀ w ≠ 0 := ne_of_gt (weightProd_pos hpos n₀ w)
      have hlin : weightProd T lam j u.1 / weightProd T lam j w =
          (weightProd T lam n₀ v / weightProd T lam n₀ w) *
            (weightProd T lam n₀ u.1 / weightProd T lam n₀ v) := by
        rw [← hrat]
        field_simp [hvn_ne, hwn_ne]
      simp only [f]
      rw [hlin, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    have hsub_ann : T.annulus w j ⊆ T.chiIter n₀ (T.parIter n₀ v) := by
      intro u hu
      have hmono := T.chiIter_parIter_mono w hj_le (T.annulus_subset_chiIter w j hu)
      rwa [hn₀]
    rw [hterm_eq]
    have hle := tsum_subtype_le_of_subset hsub_ann f
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hle hchi_lt)
  rw [halpha_eq w]
  exact ENNReal.add_lt_top.mpr ⟨hhead_w_lt, htail_w_lt⟩

/-- Finiteness of $\alpha_{\boldsymbol{\lambda}}$ is invariant across vertices in the same
generation. -/
theorem alpha_lt_top_iff_of_sameGen {V : Type*} {T : RootlessDirectedTree V}
    {lam : V → ℝ} (hpos : ∀ u : V, 0 < lam u) {v w : V} (h : T.sameGen v w) :
    alpha T lam v < ⊤ ↔ alpha T lam w < ⊤ :=
  ⟨alpha_lt_top_of_sameGen hpos h, alpha_lt_top_of_sameGen hpos (T.sameGen_symm h)⟩

/-! ### Errata counterexamples -/

/-- Counterexample showing that `T.par '' T.annulus v 1 = T.annulus (T.par v) 0` fails on
`intTree` because `intTree.annulus 0 1 = ∅`. -/
theorem lemma_preparatory_iv_counterexample :
    intTree.par '' intTree.annulus 0 1 ≠ intTree.annulus (intTree.par 0) 0 := by
  rw [intTree_annulus_succ 0 0, Set.image_empty, RootlessDirectedTree.annulus_zero]
  exact (Set.singleton_ne_empty _).symm

/-- Counterexample showing that for `w ∈ A(v, 1)`, the inclusion `A(w, 1) ⊆ A(v, 1)` fails on
`treeKInfty 2` because `v ∈ A(w, 1) \ A(v, 1)`. -/
theorem lemma_preparatory_v_counterexample :
    ∃ (v w : TreeKInftyVertex 2),
      w ∈ (treeKInfty 2 (by omega)).annulus v 1 ∧
        ¬ (treeKInfty 2 (by omega)).annulus w 1 ⊆ (treeKInfty 2 (by omega)).annulus v 1 := by
  let T := treeKInfty 2 (by omega)
  let v : TreeKInftyVertex 2 := ⟨(1, 1), Or.inr ⟨le_rfl, le_rfl, by omega⟩⟩
  let w : TreeKInftyVertex 2 := ⟨(1, 2), Or.inr ⟨le_rfl, by omega, le_rfl⟩⟩
  have hpar : T.par w = T.par v := by
    apply Subtype.ext
    rw [treeKInfty_par_of_le_one 2 (by omega) (show w.1.1 ≤ 1 from le_rfl),
      treeKInfty_par_of_le_one 2 (by omega) (show v.1.1 ≤ 1 from le_rfl)]
  have hne : w ≠ v := by
    intro h
    have h2 := congrArg (fun x : TreeKInftyVertex 2 ↦ x.1.2) h
    simp [v, w] at h2
  refine ⟨v, w, ?_, ?_⟩
  · simp only [RootlessDirectedTree.annulus_succ, Set.mem_sdiff,
      RootlessDirectedTree.mem_chiIter_iff, RootlessDirectedTree.parIter_succ,
      RootlessDirectedTree.parIter_zero]
    exact ⟨hpar, hne⟩
  · intro hsub
    have hv_mem : v ∈ T.annulus w 1 := by
      simp only [RootlessDirectedTree.annulus_succ, Set.mem_sdiff,
        RootlessDirectedTree.mem_chiIter_iff, RootlessDirectedTree.parIter_succ,
        RootlessDirectedTree.parIter_zero]
      exact ⟨hpar.symm, hne.symm⟩
    have hv_in : v ∈ T.annulus v 1 := hsub hv_mem
    simp only [RootlessDirectedTree.annulus_succ, Set.mem_sdiff,
      RootlessDirectedTree.mem_chiIter_iff, RootlessDirectedTree.parIter_zero] at hv_in
    exact hv_in.2 trivial

end Papers.arxiv_2501_01296
