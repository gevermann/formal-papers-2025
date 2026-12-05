module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadmir Kudin, Enes Pasalic, Alexandr
   Polujan, Fengrong Zhang, Haixia Zhao, "Almost Maiorana-McFarland Bent Functions",
   arXiv:2508.14265, https://arxiv.org/abs/2508.14265, DOI:
   https://doi.org/10.1109/tit.2025.3614379. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_14265.AlmostBentCharacterization
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Non-Proper, Trivial, and Proper Two-Flat Partitions of $\mathbb{F}_2^{m+1}$

This module formalizes Example 3.7 and Remark 3.8 of Subsection 3.1 together with Subsections 4.1
and 4.2 of Kudin,
Pasalic, Polujan, Zhang, and Zhao, *"Almost Maiorana-McFarland bent functions"*
(`arXiv:2508.14265`), under standard Lean axioms:

1. **Sufficient shift criterion for $\mathcal{M}^\#$, trivial partitions, and multiple
   $\mathcal{M}$-subspaces**: any bent function $f(x, y) = x \cdot \phi(y) + h(y)$ in
   $\mathcal{GMM}_{m+1}$ whose partition $\phi$ is non-proper (admits a nonzero common fiber
   translation $v \in \mathbb{F}_2^{m+1}$) belongs to $\mathcal{M}^\#$; every trivial $2$-flat
   partition is a non-proper $2$-flat partition and yields at least three distinct $m$-dimensional
   $\mathcal{M}$-subspaces of $f$.
2. **General maximal $\mathcal{M}$-subspace uniqueness criterion**: whenever
   $\phi : \mathbb{F}_2^{m+k} \to \mathbb{F}_2^{m-k}$ has non-degenerate mixed directional
   derivatives $D_{b_2} \phi$ against nonzero $a_1 \in \mathbb{F}_2^{m-k}$ and every
   $\mathcal{M}$-subspace of $\phi$ has dimension strictly less than $m - k$, the canonical
   subspace $\mathbb{F}_2^{m-k} \times \{0_{m+k}\}$ is the unique $(m - k)$-dimensional
   $\mathcal{M}$-subspace of $x \cdot \phi(y) + h(y)$ for every Boolean function $h$, and no
   larger $\mathcal{M}$-subspace exists.
3. **Proper $2$-flat partition on $\mathbb{F}_2^5$ with $h$-independent exclusion from
   $\mathcal{M}^\#$**: the degree-$3$ map `ex37Phi` induces a proper $2$-flat partition of
   $\mathbb{F}_2^5$ for which every $h : \mathbb{F}_2^5 \to \mathbb{F}_2$ yields unique maximal
   $\mathcal{M}$-subspace $\mathbb{F}_2^3 \times \{0_5\}$ of dimension $3$, so all $2^{24}$ bent
   choices of $h$ (including the explicit quadratic witness `ex37H`) lie in
   $\mathcal{GMM}_5 \setminus \mathcal{M}^\#$.
4. **Non-necessity of the shift criterion**: the $10$-variable witness `(ex45Phi, ex45H)` induces
   a proper $2$-flat partition of $\mathbb{F}_2^6$ yet is linear-equivalent via an explicit
   coordinate involution to a strict Maiorana–McFarland function `equalMMForm ex45PhiPrime 0`, so
   it belongs to $\mathcal{M}^\#$.
5. **Product constructions from $1$-flat partitions**: combining a trivial $1$-flat partition on
   $\mathbb{F}_2^k$ with a non-trivial $1$-flat partition on $\mathbb{F}_2^t$ produces a
   non-proper, non-trivial $2$-flat partition of $\mathbb{F}_2^{m+1}$ (illustrated on
   $\mathbb{F}_2^4$ by `ex47Phi`), whereas combining two non-trivial $1$-flat partitions produces
   a proper $2$-flat partition.
6. **Disjointness-graph cliques, greedy $3$-point flats, and $(P_1^*)$ proper witness**: cliques
   of cardinality $2^{n-2}$ in the $2$-flat disjointness graph partition $\mathbb{F}_2^n$, any
   three distinct vectors $a, b, c$ determine the $2$-flat $\{a, b, c, a + b + c\}$, and the
   polynomial witness `(ex48Phi, ex48H)` satisfies both `IsProperTwoFlatPartition` and
   `HasPropP1Star`, lying in $\mathcal{GMM}_5 \setminus \mathcal{M}^\#$ for every bent choice of
   $h$.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2508_14265`:

- `almostMMForm_mem_mmCompletedClass_of_exists_shift`,
  `almostMMForm_mem_mmCompletedClass_of_isNonProperTwoFlatPartition`,
  `isTwoFlatPartition_of_isTrivialTwoFlatPartition`,
  `isNonProperTwoFlatPartition_of_isTrivialTwoFlatPartition`,
  `exists_three_mSubspaces_of_isTrivialTwoFlatPartition`.
- `unique_canonicalEvenMSubspace_of_mSubspace_finrank_lt`.
- `ex37Phi`, `ex37H`, `isProperTwoFlatPartition_ex37Phi`, `not_isBentZMod2_ex37Phi_zero`,
  `unique_mSubspace_ex37Phi`, `not_mem_mmCompletedClass_ex37Phi`, `isBentZMod2_ex37`,
  `ex37_mem_gmmClass_diff_mmCompletedClass`.
- `ex45Phi`, `ex45H`, `ex45PhiPrime`, `ex45PermEquiv`, `isProperTwoFlatPartition_ex45Phi`,
  `isBentZMod2_ex45`, `almostMMForm_ex45_comp_permEquiv`, `ex45_mem_mmCompletedClass`.
- `IsOneDimAffineFlat`, `isOneDimAffineFlat_coe_finset_iff`, `IsOneFlatPartition`,
  `IsTrivialOneFlatPartition`, `prodOneFlatPartition`,
  `isNonProper_and_not_isTrivial_prodOneFlatPartition`,
  `isProperTwoFlatPartition_prodOneFlatPartition`, `ex47Phi`,
  `isNonProper_and_not_isTrivial_ex47Phi`, `ex47_mem_mmCompletedClass_of_isBentZMod2`.
- `twoFlatDisjointGraph`, `biUnion_eq_univ_of_isNClique_twoFlatDisjointGraph`,
  `exists_isTwoFlatPartition_of_isNClique_twoFlatDisjointGraph`,
  `isTwoDimAffineFlat_insert_sum`, `ex48Phi`, `ex48H`, `isProperTwoFlatPartition_ex48Phi`,
  `hasPropP1Star_ex48Phi`, `isBentZMod2_ex48`, `not_mem_mmCompletedClass_ex48Phi`,
  `ex48_bent_mem_gmmClass_diff_mmCompletedClass`.

## Source correspondence

Compiled source `Proper_GMMclass_REVISION_V6_no_color.tex`
(`arXiv:2508.14265`):

- Example 3.7 (`\label{ex:different_h}`, L562–589), Remark 3.8 (`\label{rem:nodependency-on-h}`,
  L591–594), and Example 4.3 (`\label{ex:notsatisfyingMMcond}`, L808–810): `ex37Phi`, `ex37H`,
  `isProperTwoFlatPartition_ex37Phi`, `not_isBentZMod2_ex37Phi_zero`, `unique_mSubspace_ex37Phi`,
  `not_mem_mmCompletedClass_ex37Phi`, `isBentZMod2_ex37`,
  `ex37_mem_gmmClass_diff_mmCompletedClass`.
- Proposition 4.1 (`\label{prop: trivialpartition}`, L786–804) and Definition 4.2
  (`\label{def: properdec}`, L805–807): `almostMMForm_mem_mmCompletedClass_of_exists_shift`,
  `almostMMForm_mem_mmCompletedClass_of_isNonProperTwoFlatPartition`.
- Corollary 4.4 (`\label{cor:insideMM}`, L812–824):
  `isTwoFlatPartition_of_isTrivialTwoFlatPartition`,
  `exists_three_mSubspaces_of_isTrivialTwoFlatPartition`.
- Example 4.5 (`\label{ex:necessity}`, L828–861): `ex45Phi`, `ex45H`, `ex45PhiPrime`,
  `ex45PermEquiv`, `isProperTwoFlatPartition_ex45Phi`, `isBentZMod2_ex45`,
  `almostMMForm_ex45_comp_permEquiv`, `ex45_mem_mmCompletedClass`.
- Remark 4.6 (`\label{rem:nontrivialpart}`, L870–876) and Example 4.7
  (`\label{ex:nontrivialpart}`, L880–893):
  `isNonProperTwoFlatPartition_of_isTrivialTwoFlatPartition`, `IsOneDimAffineFlat`,
  `isOneDimAffineFlat_coe_finset_iff`, `IsOneFlatPartition`, `IsTrivialOneFlatPartition`,
  `prodOneFlatPartition`, `isNonProper_and_not_isTrivial_prodOneFlatPartition`,
  `isProperTwoFlatPartition_prodOneFlatPartition`, `ex47Phi`,
  `isNonProper_and_not_isTrivial_ex47Phi`, `ex47_mem_mmCompletedClass_of_isBentZMod2`.
- Subsection 4.2 (`\label{subsec:outsideMM}`, L898–924, together with `\label{eq: the first phi}`,
  L746–754): `twoFlatDisjointGraph`, `biUnion_eq_univ_of_isNClique_twoFlatDisjointGraph`,
  `exists_isTwoFlatPartition_of_isNClique_twoFlatDisjointGraph`, `isTwoDimAffineFlat_insert_sum`,
  `ex48Phi`, `ex48H`, `isProperTwoFlatPartition_ex48Phi`, `hasPropP1Star_ex48Phi`,
  `isBentZMod2_ex48`, `not_mem_mmCompletedClass_ex48Phi`,
  `ex48_bent_mem_gmmClass_diff_mmCompletedClass`.

## Formalization Notes

- **Example 3.7 (L577, `arXiv:2508.14265`)**: Line 577 informally writes *"It can be verified
  that $f(x, y) = x \cdot \phi(y)$ ... is a bent function with a unique $\mathcal{M}$-subspace of
  dimension $3$ ... Define now $f_h(x, y) = x \cdot \phi(y) + h(y)$"*. With $h = 0$, the fiber
  weights of $h$ vanish ($\mathrm{wt}(0) = 0 < 2^3$), so $x \cdot \phi(y)$ itself is not bent
  (`not_isBentZMod2_ex37Phi_zero`), although its unique $3$-dimensional $\mathcal{M}$-subspace
  property holds for *every* $h$ including $h = 0$ (`unique_mSubspace_ex37Phi`), and every one of
  the $2^{24}$ odd-fiber-weight functions $h$ (such as `ex37H`) makes $f_h$ bent and outside
  $\mathcal{M}^\#$ (`ex37_mem_gmmClass_diff_mmCompletedClass`).
-/

public section

namespace Papers.arxiv_2508_14265

open BooleanFunction Finset

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma add_self_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  simpa [add_smul] using (by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] :
    ((1 : ZMod 2) + 1) • x = 0)

private lemma sub_eq_add_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x y : G) :
    x - y = x + y := by
  have hy : -y = y := (eq_neg_of_add_eq_zero_left (add_self_zmod2 y)).symm
  rw [sub_eq_add_neg, hy]

private lemma eq_of_add_eq_zero_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] {x y : G}
    (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [add_self_zmod2, add_zero]
    _ = (x + y) + y := by abel
    _ = y := by rw [h, zero_add]

/-! ### Non-Proper and Trivial Two-Flat Partitions (Subsection 4.1) -/

private def periodMSubspace {m : ℕ} (hm : 1 ≤ m) (v : Fin (m + 1) → ZMod 2) :
    Submodule (ZMod 2) (Fin (2 * m) → ZMod 2) :=
  (Submodule.prod (⊤ : Submodule (ZMod 2) (Fin (m - 1) → ZMod 2))
    (Submodule.span (ZMod 2) {v})).map (evenBlockEquiv m 1 hm).toLinearMap

private lemma mem_span_singleton_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v z : V} : z ∈ Submodule.span (ZMod 2) ({v} : Set V) ↔ z = 0 ∨ z = v := by
  constructor
  · intro hz
    rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span rfl

private lemma evenBlockEquiv_mem_periodMSubspace_iff {m : ℕ} (hm : 1 ≤ m)
    (v : Fin (m + 1) → ZMod 2) (x : Fin (m - 1) → ZMod 2) (y : Fin (m + 1) → ZMod 2) :
    evenBlockEquiv m 1 hm (x, y) ∈ periodMSubspace hm v ↔ y = 0 ∨ y = v := by
  dsimp [periodMSubspace]
  constructor
  · rintro ⟨⟨x', y'⟩, ⟨_, hy'⟩, heq⟩
    have hxy := (evenBlockEquiv m 1 hm).injective heq
    have hy_eq : y' = y := congrArg Prod.snd hxy
    rw [← hy_eq]
    exact mem_span_singleton_zmod2.mp hy'
  · intro hy
    exact ⟨(x, y), ⟨ trivial, mem_span_singleton_zmod2.mpr hy ⟩, rfl⟩

private lemma finrank_periodMSubspace {m : ℕ} (hm : 1 ≤ m) {v : Fin (m + 1) → ZMod 2}
    (hv : v ≠ 0) :
    Module.finrank (ZMod 2) (periodMSubspace hm v) = m := by
  let S := Submodule.span (ZMod 2) ({v} : Set (Fin (m + 1) → ZMod 2))
  let W := Submodule.prod (⊤ : Submodule (ZMod 2) (Fin (m - 1) → ZMod 2)) S
  let eProd : W ≃ₗ[ZMod 2] ((Fin (m - 1) → ZMod 2) × S) :=
    { toFun := fun w ↦ (w.1.1, ⟨w.1.2, w.2.2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun xs ↦ ⟨(xs.1, xs.2.1), ⟨trivial, xs.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmap : Module.finrank (ZMod 2) (W.map (evenBlockEquiv m 1 hm).toLinearMap) =
      Module.finrank (ZMod 2) W :=
    LinearEquiv.finrank_map_eq (evenBlockEquiv m 1 hm) W
  change Module.finrank (ZMod 2) (W.map (evenBlockEquiv m 1 hm).toLinearMap) = m
  rw [hmap, eProd.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun,
    finrank_span_singleton hv]
  omega

private lemma isMSubspace_periodMSubspace {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (h : (Fin (m + 1) → ZMod 2) → ZMod 2)
    {v : Fin (m + 1) → ZMod 2}
    (hper : ∀ y : Fin (m + 1) → ZMod 2, φ (y + v) = φ y) :
    IsMSubspace (almostMMForm hm φ h) (periodMSubspace hm v) := by
  have hfd : ∀ y : Fin (m + 1) → ZMod 2, firstDeriv v φ y = 0 := fun y ↦ by
    rw [firstDeriv_apply, hper y, add_self_zmod2]
  rw [isMSubspace_iff_apply]
  intro u hu u' hu' z
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (evenBlockEquiv m 1 hm).surjective u
  obtain ⟨⟨b₁, b₂⟩, rfl⟩ := (evenBlockEquiv m 1 hm).surjective u'
  obtain ⟨⟨x, y⟩, rfl⟩ := (evenBlockEquiv m 1 hm).surjective z
  have ha₂ := (evenBlockEquiv_mem_periodMSubspace_iff hm v a₁ a₂).mp hu
  have hb₂ := (evenBlockEquiv_mem_periodMSubspace_iff hm v b₁ b₂).mp hu'
  rw [secondDeriv_almostMMForm]
  rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl
  · simp [firstDeriv_zero]
  · simp [secondDeriv_zero_left, firstDeriv_zero, hfd]
  · simp [secondDeriv_zero_right, firstDeriv_zero, hfd]
  · simp [secondDeriv_self, hfd]

/-- If a bent function $f(x, y) = x \cdot \phi(y) + h(y)$ in $\mathcal{GMM}_{m+1}$ ($m \ge 1$)
admits a nonzero vector $v \in \mathbb{F}_2^{m+1}$ such that every fiber $\phi^{-1}(z)$ contains
some $w_z$ with $v \in w_z + \phi^{-1}(z)$, then $f$ belongs to the completed Maiorana–McFarland
class $\mathcal{M}^\#$. -/
theorem almostMMForm_mem_mmCompletedClass_of_isNonProperTwoFlatPartition {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hbent : IsBentZMod2 (almostMMForm hm φ h))
    (hnp : IsNonProperTwoFlatPartition φ) :
    almostMMForm hm φ h ∈ mmCompletedClass m := by
  rcases (isNonProperTwoFlatPartition_iff_exists_period.mp hnp).2 with ⟨v, hv, hper⟩
  rw [dillon_mem_mmCompletedClass_iff hbent]
  exact ⟨periodMSubspace hm v, finrank_periodMSubspace hm hv,
    isMSubspace_periodMSubspace hm h hper⟩

/-- Shift-form sufficient condition for membership of a bent almost Maiorana–McFarland function
$f(x, y) = x \cdot \phi(y) + h(y)$ in $\mathcal{M}^\#$ ($m \ge 1$). -/
theorem almostMMForm_mem_mmCompletedClass_of_exists_shift {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {h : (Fin (m + 1) → ZMod 2) → ZMod 2}
    (hbent : IsBentZMod2 (almostMMForm hm φ h))
    (hshift : ∃ v : Fin (m + 1) → ZMod 2, v ≠ 0 ∧
      ∀ z : Fin (m - 1) → ZMod 2,
        ∃ w ∈ {y : Fin (m + 1) → ZMod 2 | φ y = z},
          v ∈ (w + ·) '' {y : Fin (m + 1) → ZMod 2 | φ y = z}) :
    almostMMForm hm φ h ∈ mmCompletedClass m := by
  have hφ : IsTwoFlatPartition φ := ((isBentZMod2_almostMMForm_iff hm φ h).mp hbent).1
  have hnp : IsNonProperTwoFlatPartition φ := by
    rw [isNonProperTwoFlatPartition_def]
    exact ⟨hφ, hshift⟩
  exact almostMMForm_mem_mmCompletedClass_of_isNonProperTwoFlatPartition hm hbent hnp

/-- Every trivial $2$-flat partition of $\mathbb{F}_2^{m+1}$ (whose fibers are the cosets of a
single $2$-dimensional subspace $W \le \mathbb{F}_2^{m+1}$) is a $2$-flat partition. -/
theorem isTwoFlatPartition_of_isTrivialTwoFlatPartition {m : ℕ}
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (htriv : IsTrivialTwoFlatPartition φ) :
    IsTwoFlatPartition φ := by
  rw [isTrivialTwoFlatPartition_def] at htriv
  rcases htriv with ⟨W, hdim, hrange⟩
  rw [isTwoFlatPartition_iff]
  intro a
  have hmem : {y : Fin (m + 1) → ZMod 2 | φ y = a} ∈
      Set.range (fun c : Fin (m + 1) → ZMod 2 ↦ (c + ·) '' (W : Set (Fin (m + 1) → ZMod 2))) := by
    rw [← hrange]
    exact ⟨a, rfl⟩
  rcases hmem with ⟨c, hc_eq⟩
  let A : AffineSubspace (ZMod 2) (Fin (m + 1) → ZMod 2) := AffineSubspace.mk' c W
  rw [isTwoDimAffineFlat_iff]
  refine ⟨A, ?_, ⟨c, AffineSubspace.self_mem_mk' c W⟩, ?_⟩
  · rw [← hc_eq]
    ext z
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_add_zmod2]
    constructor
    · intro hz
      refine ⟨z + c, hz, ?_⟩
      dsimp
      calc c + (z + c) = (c + c) + z := by abel
        _ = z := by rw [add_self_zmod2, zero_add]
    · rintro ⟨w, hw, rfl⟩
      dsimp
      have hcw : (c + w) + c = w := by
        calc (c + w) + c = (c + c) + w := by abel
          _ = w := by rw [add_self_zmod2, zero_add]
      rwa [hcw]
  · dsimp [A]
    rw [AffineSubspace.direction_mk']
    exact hdim

private lemma apply_add_eq_of_mem_trivial_subspace {m : ℕ}
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    {W : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2)}
    (hrange :
      Set.range (fun a : Fin (m - 1) → ZMod 2 ↦ {y : Fin (m + 1) → ZMod 2 | φ y = a}) =
        Set.range (fun c : Fin (m + 1) → ZMod 2 ↦
          (c + ·) '' (W : Set (Fin (m + 1) → ZMod 2))))
    {v : Fin (m + 1) → ZMod 2} (hvW : v ∈ W) (y : Fin (m + 1) → ZMod 2) :
    φ (y + v) = φ y := by
  have hmem : {z : Fin (m + 1) → ZMod 2 | φ z = φ y} ∈
      Set.range (fun c : Fin (m + 1) → ZMod 2 ↦ (c + ·) '' (W : Set (Fin (m + 1) → ZMod 2))) := by
    rw [← hrange]
    exact ⟨φ y, rfl⟩
  rcases hmem with ⟨c, hc_eq⟩
  dsimp only at hc_eq
  have hy_in : y ∈ (c + ·) '' (W : Set (Fin (m + 1) → ZMod 2)) := by
    rw [hc_eq]
    rfl
  rcases hy_in with ⟨w, hwW, rfl⟩
  have hyv_in : (c + w) + v ∈ (c + ·) '' (W : Set (Fin (m + 1) → ZMod 2)) :=
    ⟨w + v, W.add_mem hwW hvW, by dsimp; abel⟩
  rw [hc_eq] at hyv_in
  exact hyv_in

/-- Every trivial $2$-flat partition of $\mathbb{F}_2^{m+1}$ is non-proper. -/
theorem isNonProperTwoFlatPartition_of_isTrivialTwoFlatPartition {m : ℕ}
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (htriv : IsTrivialTwoFlatPartition φ) :
    IsNonProperTwoFlatPartition φ := by
  have hpart := isTwoFlatPartition_of_isTrivialTwoFlatPartition htriv
  rw [isTrivialTwoFlatPartition_def φ] at htriv
  rcases htriv with ⟨W, hdim, hrange⟩
  have hfinW : Module.Finite (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq (ZMod 2) W hdim
  have hb0 : (b 0 : Fin (m + 1) → ZMod 2) ≠ 0 :=
    fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
  exact isNonProperTwoFlatPartition_iff_exists_period.mpr
    ⟨hpart, (b 0).1, hb0, apply_add_eq_of_mem_trivial_subspace hrange (b 0).2⟩

/-- When $\phi : \mathbb{F}_2^{m+1} \to \mathbb{F}_2^{m-1}$ ($m \ge 1$) is a trivial $2$-flat
partition associated with a $2$-dimensional linear subspace $W \le \mathbb{F}_2^{m+1}$, its three
nonzero vectors induce three distinct $m$-dimensional $\mathcal{M}$-subspaces of
$f(x, y) = x \cdot \phi(y) + h(y)$ for every $h : \mathbb{F}_2^{m+1} \to \mathbb{F}_2$. -/
theorem exists_three_mSubspaces_of_isTrivialTwoFlatPartition {m : ℕ} (hm : 1 ≤ m)
    {φ : (Fin (m + 1) → ZMod 2) → (Fin (m - 1) → ZMod 2)}
    (h : (Fin (m + 1) → ZMod 2) → ZMod 2)
    (htriv : IsTrivialTwoFlatPartition φ) :
    ∃ U₁ U₂ U₃ : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      U₁ ≠ U₂ ∧ U₁ ≠ U₃ ∧ U₂ ≠ U₃ ∧
        Module.finrank (ZMod 2) U₁ = m ∧
        Module.finrank (ZMod 2) U₂ = m ∧
        Module.finrank (ZMod 2) U₃ = m ∧
        IsMSubspace (almostMMForm hm φ h) U₁ ∧
        IsMSubspace (almostMMForm hm φ h) U₂ ∧
        IsMSubspace (almostMMForm hm φ h) U₃ := by
  rw [isTrivialTwoFlatPartition_def φ] at htriv
  rcases htriv with ⟨W, hdim, hrange⟩
  have hfinW : Module.Finite (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq (ZMod 2) W hdim
  let v₁ : Fin (m + 1) → ZMod 2 := (b 0).1
  let v₂ : Fin (m + 1) → ZMod 2 := (b 1).1
  let v₃ : Fin (m + 1) → ZMod 2 := v₁ + v₂
  have hv₁ : v₁ ≠ 0 := fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
  have hv₂ : v₂ ≠ 0 := fun h0 ↦ b.ne_zero 1 (Subtype.ext h0)
  have hv₁₂ : v₁ ≠ v₂ := fun heq ↦ Fin.zero_ne_one (b.injective (Subtype.ext heq))
  have hv₃ : v₃ ≠ 0 := fun h0 ↦ hv₁₂ (eq_of_add_eq_zero_zmod2 h0)
  have hv₁₃ : v₁ ≠ v₃ := fun heq ↦ hv₂ (by
    have h1 : v₁ + v₂ = v₁ + 0 := by rw [add_zero]; exact heq.symm
    exact add_left_cancel h1)
  have hv₂₃ : v₂ ≠ v₃ := fun heq ↦ hv₁ (by
    have h1 : v₁ + v₂ = 0 + v₂ := by rw [zero_add]; exact heq.symm
    exact add_right_cancel h1)
  have hne_sub : ∀ {u w : Fin (m + 1) → ZMod 2}, u ≠ 0 → u ≠ w →
      periodMSubspace hm u ≠ periodMSubspace hm w := by
    intro u w hu0 huw heq
    have hmem : evenBlockEquiv m 1 hm (0, u) ∈ periodMSubspace hm w := by
      rw [← heq, evenBlockEquiv_mem_periodMSubspace_iff]
      exact Or.inr rfl
    rw [evenBlockEquiv_mem_periodMSubspace_iff] at hmem
    exact hmem.elim hu0 huw
  refine ⟨periodMSubspace hm v₁, periodMSubspace hm v₂, periodMSubspace hm v₃,
    hne_sub hv₁ hv₁₂, hne_sub hv₁ hv₁₃, hne_sub hv₂ hv₂₃,
    finrank_periodMSubspace hm hv₁, finrank_periodMSubspace hm hv₂,
    finrank_periodMSubspace hm hv₃,
    isMSubspace_periodMSubspace hm h (apply_add_eq_of_mem_trivial_subspace hrange (b 0).2),
    isMSubspace_periodMSubspace hm h (apply_add_eq_of_mem_trivial_subspace hrange (b 1).2),
    isMSubspace_periodMSubspace hm h
      (apply_add_eq_of_mem_trivial_subspace hrange (W.add_mem (b 0).2 (b 1).2))⟩

/-! ### General Maximal $\mathcal{M}$-Subspace Uniqueness Criterion -/

/-- General dimension bound and uniqueness of the canonical $(m - k)$-dimensional
$\mathcal{M}$-subspace $\mathbb{F}_2^{m-k} \times \{0_{m+k}\}$ for
$f(x, y) = x \cdot \phi(y) + h(y)$ ($k \le m$): if for every nonzero $a_1 \in \mathbb{F}_2^{m-k}$
and nonzero $b_2 \in \mathbb{F}_2^{m+k}$ the component $a_1 \cdot D_{b_2}\phi$ is not identically
zero, and every $\mathcal{M}$-subspace of $\phi$ has dimension strictly below $m - k$, then for
every Boolean function $h$ all $\mathcal{M}$-subspaces of $f$ have dimension at most $m - k$, with
equality exclusively for `canonicalEvenMSubspace m k hk`. -/
theorem unique_canonicalEvenMSubspace_of_mSubspace_finrank_lt {m k : ℕ} (hk : k ≤ m)
    {φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)}
    (hcomp : ∀ (a₁ : Fin (m - k) → ZMod 2), a₁ ≠ 0 →
      ∀ (b₂ : Fin (m + k) → ZMod 2), b₂ ≠ 0 →
        ∃ y : Fin (m + k) → ZMod 2, dotProduct a₁ (firstDeriv b₂ φ y) ≠ 0)
    (hφ_dim : ∀ W : Submodule (ZMod 2) (Fin (m + k) → ZMod 2),
      IsMSubspace φ W → Module.finrank (ZMod 2) W < m - k)
    (h : (Fin (m + k) → ZMod 2) → ZMod 2) :
    (∀ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      IsMSubspace (evenMMForm hk φ h) V → Module.finrank (ZMod 2) V ≤ m - k) ∧
    (∀ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      Module.finrank (ZMod 2) V = m - k →
        (IsMSubspace (evenMMForm hk φ h) V ↔ V = canonicalEvenMSubspace m k hk)) := by
  let π_y : (Fin (2 * m) → ZMod 2) →ₗ[ZMod 2] (Fin (m + k) → ZMod 2) :=
    (LinearMap.snd (ZMod 2) (Fin (m - k) → ZMod 2) (Fin (m + k) → ZMod 2)).comp
      (evenBlockEquiv m k hk).symm.toLinearMap
  have hker : LinearMap.ker π_y = canonicalEvenMSubspace m k hk := by
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := (evenBlockEquiv m k hk).surjective z
    rw [evenBlockEquiv_mem_canonicalEvenMSubspace_iff]
    simp [π_y]
  have hcore : ∀ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      IsMSubspace (evenMMForm hk φ h) V →
        V ≤ canonicalEvenMSubspace m k hk ∨ Module.finrank (ZMod 2) V < m - k := by
    intro V hV
    have hmapM : IsMSubspace φ (V.map π_y) := by
      rw [isMSubspace_iff_apply]
      rintro a₂ ⟨u, huV, rfl⟩ b₂ ⟨v, hvV, rfl⟩ y
      ext i
      obtain ⟨⟨a₁, a₂'⟩, hu_eq⟩ := (evenBlockEquiv m k hk).surjective u
      obtain ⟨⟨b₁, b₂'⟩, hv_eq⟩ := (evenBlockEquiv m k hk).surjective v
      subst hu_eq hv_eq
      have h0 := isMSubspace_iff_apply.mp hV _ huV _ hvV (evenBlockEquiv m k hk (0, y))
      have hi := isMSubspace_iff_apply.mp hV _ huV _ hvV
        (evenBlockEquiv m k hk (Pi.single i 1, y))
      rw [secondDeriv_evenMMForm, zero_dotProduct, zero_add, add_assoc] at h0
      rw [secondDeriv_evenMMForm, add_assoc, add_assoc, h0, add_zero] at hi
      have hdot : dotProduct (Pi.single i (1 : ZMod 2)) (secondDeriv a₂' b₂' φ y) =
          secondDeriv a₂' b₂' φ y i := by
        simp [dotProduct, Pi.single_apply]
      rw [hdot] at hi
      simpa [π_y] using hi
    have hdim_lt : Module.finrank (ZMod 2) (V.map π_y) < m - k := hφ_dim (V.map π_y) hmapM
    by_cases hbot : V.map π_y = ⊥
    · left
      rw [← hker]
      intro z hz
      have hz0 : π_y z ∈ (⊥ : Submodule (ZMod 2) (Fin (m + k) → ZMod 2)) :=
        hbot ▸ ⟨z, hz, rfl⟩
      exact (Submodule.mem_bot (ZMod 2)).mp hz0
    · right
      obtain ⟨b₂, ⟨v, hvV, hv_eq⟩, hb₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨⟨b₁, b₂'⟩, hv_blk⟩ := (evenBlockEquiv m k hk).surjective v
      subst hv_blk
      have hb₂'_eq : b₂' = b₂ := by simpa [π_y] using hv_eq
      subst hb₂'_eq
      let f := π_y.domRestrict V
      have hrng : LinearMap.range f = V.map π_y := by
        ext y
        simp [f]
      have hker_f : LinearMap.ker f = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro ⟨u, huV⟩ hu_ker
        obtain ⟨⟨a₁, a₂⟩, hu_blk⟩ := (evenBlockEquiv m k hk).surjective u
        subst hu_blk
        have ha₂ : a₂ = 0 := by simpa [f, π_y] using hu_ker
        subst ha₂
        suffices ha₁ : a₁ = 0 by
          subst ha₁
          apply Subtype.ext
          change evenBlockEquiv m k hk (0 : (Fin (m - k) → ZMod 2) × (Fin (m + k) → ZMod 2)) = 0
          exact map_zero (evenBlockEquiv m k hk)
        by_contra ha₁_ne
        rcases hcomp a₁ ha₁_ne b₂' hb₂_ne with ⟨y, hy_ne⟩
        have hval := isMSubspace_iff_apply.mp hV _ huV _ hvV (evenBlockEquiv m k hk (0, y))
        rw [secondDeriv_evenMMForm] at hval
        exact hy_ne (by simpa [firstDeriv_zero, secondDeriv_zero_left] using hval)
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [hrng, hker_f, finrank_bot, add_zero] at hrn
      omega
  refine ⟨fun V hV ↦ ?_, fun V hdimV ↦ ⟨fun hV ↦ ?_, fun hEq ↦ ?_⟩⟩
  · rcases hcore V hV with hle | hlt
    · exact (Submodule.finrank_mono hle).trans (by rw [finrank_canonicalEvenMSubspace])
    · omega
  · rcases hcore V hV with hle | hlt
    · exact Submodule.eq_of_le_of_finrank_eq hle
        (hdimV.trans (finrank_canonicalEvenMSubspace m k hk).symm)
    · omega
  · subst hEq
    exact isMSubspace_canonicalEvenMSubspace_evenMMForm hk φ h

/-! ### Proper Two-Flat Partition on $\mathbb{F}_2^5$ with $h$-Independent Bounds -/

/-- Degree-$3$ vectorial mapping $\phi : \mathbb{F}_2^5 \to \mathbb{F}_2^3$ inducing an
$8$-directional proper partition of $\mathbb{F}_2^5$ into $2$-dimensional affine subspaces. -/
def ex37Phi (y : Fin 5 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![y 1 + y 2 + y 0 * y 2 + y 0 * y 3 + y 0 * y 1 * y 3 + y 2 * y 3 + y 0 * y 2 * y 3 +
      y 1 * y 2 * y 3 + y 0 * y 1 * y 4 + y 2 * y 4,
    y 0 + y 0 * y 2 + y 1 * y 2 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3 + y 1 * y 2 * y 3 +
      y 1 * y 4 + y 0 * y 1 * y 4 + y 0 * y 2 * y 4,
    y 0 * y 1 + y 2 + y 0 * y 3 + y 1 * y 3 + y 0 * y 1 * y 3 + y 1 * y 2 * y 3 +
      y 0 * y 4 + y 0 * y 2 * y 4 + y 1 * y 2 * y 4]

lemma ex37Phi_def (y : Fin 5 → ZMod 2) :
    ex37Phi y =
      ![y 1 + y 2 + y 0 * y 2 + y 0 * y 3 + y 0 * y 1 * y 3 + y 2 * y 3 + y 0 * y 2 * y 3 +
          y 1 * y 2 * y 3 + y 0 * y 1 * y 4 + y 2 * y 4,
        y 0 + y 0 * y 2 + y 1 * y 2 + y 0 * y 3 + y 1 * y 3 + y 2 * y 3 + y 1 * y 2 * y 3 +
          y 1 * y 4 + y 0 * y 1 * y 4 + y 0 * y 2 * y 4,
        y 0 * y 1 + y 2 + y 0 * y 3 + y 1 * y 3 + y 0 * y 1 * y 3 + y 1 * y 2 * y 3 +
          y 0 * y 4 + y 0 * y 2 * y 4 + y 1 * y 2 * y 4] := by rfl

/-- Explicit quadratic affine-free Boolean function $h(y) = y_4 y_5$ on $\mathbb{F}_2^5$ having
weight $1$ on every fiber of `ex37Phi`. -/
def ex37H (y : Fin 5 → ZMod 2) : ZMod 2 :=
  y 3 * y 4

lemma ex37H_def (y : Fin 5 → ZMod 2) : ex37H y = y 3 * y 4 := by rfl

@[simp, grind =] lemma ex37H_apply (y : Fin 5 → ZMod 2) : ex37H y = y 3 * y 4 := by rfl

/-- The mapping `ex37Phi` induces a $2$-flat partition of $\mathbb{F}_2^5$. -/
theorem isTwoFlatPartition_ex37Phi : IsTwoFlatPartition ex37Phi := by
  rw [isTwoFlatPartition_iff_card_four_and_sum_zero]
  simp_rw [fiberFinset_def]
  decide

/-- The $2$-flat partition of $\mathbb{F}_2^5$ induced by `ex37Phi` is proper. -/
theorem isProperTwoFlatPartition_ex37Phi : IsProperTwoFlatPartition ex37Phi := by
  rw [isProperTwoFlatPartition_iff_forall_ne_zero]
  refine ⟨isTwoFlatPartition_ex37Phi, ?_⟩
  decide

/-- With $h = 0$, the zero-perturbed form $x \cdot \mathrm{ex37Phi}(y)$ is not bent on
$\mathbb{F}_2^8$ since $\mathrm{wt}(0) = 0 < 2^3$. -/
theorem not_isBentZMod2_ex37Phi_zero :
    ¬ IsBentZMod2 (almostMMForm (by decide : 1 ≤ 4) ex37Phi 0) := by
  intro hbent
  have hle := (hammingNorm_bounds_of_isBentZMod2_almostMMForm (by decide : 1 ≤ 4) hbent).1
  rw [hammingNorm_zero] at hle
  omega

/-- There are $2^{24}$ Boolean functions $h : \mathbb{F}_2^5 \to \mathbb{F}_2$ making
`almostMMForm _ ex37Phi h` bent on $\mathbb{F}_2^8$. -/
theorem card_bent_ex37Phi :
    (Finset.univ.filter (fun h : (Fin 5 → ZMod 2) → ZMod 2 ↦
      IsBentZMod2 (almostMMForm (by decide : 1 ≤ 4) ex37Phi h))).card = 2 ^ 24 := by
  simpa using card_bent_almostMMForm_eq (by decide : 1 ≤ 4) isTwoFlatPartition_ex37Phi

private lemma ex37Phi_firstDeriv_nondeg :
    ∀ (a₁ : Fin 3 → ZMod 2), a₁ ≠ 0 →
      ∀ (b₂ : Fin 5 → ZMod 2), b₂ ≠ 0 →
        ∃ y : Fin 5 → ZMod 2, dotProduct a₁ (firstDeriv b₂ ex37Phi y) ≠ 0 := by
  decide

private lemma ex37Phi_secondDeriv_outside_last_two :
    ∀ a : Fin 5 → ZMod 2, (a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0) →
      ∀ b : Fin 5 → ZMod 2, b ≠ 0 → b ≠ a →
        secondDeriv a b ex37Phi 0 ≠ 0 ∨
          ∃ j : Fin 5, secondDeriv a b ex37Phi (Pi.single j 1) ≠ 0 := by
  decide

private lemma mSubspace_finrank_lt_three_ex37Phi
    (W : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hW : IsMSubspace ex37Phi W) :
    Module.finrank (ZMod 2) W < 3 := by
  by_cases hall : ∀ a ∈ W, a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0
  · let π₃ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
      { toFun := fun y i ↦ y (Fin.castAdd 2 i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hle_ker : W ≤ LinearMap.ker π₃ := by
      intro a ha
      rcases hall a ha with ⟨h0, h1, h2⟩
      ext i
      fin_cases i <;> assumption
    have hsurj : Function.Surjective π₃ := fun x ↦
      ⟨blockSplitEquiv 3 2 (x, 0), by ext i; exact blockSplitEquiv_castAdd 3 2 (x, 0) i⟩
    have hrng : LinearMap.range π₃ = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hrn := LinearMap.finrank_range_add_finrank_ker π₃
    rw [hrng, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    have hW_le := Submodule.finrank_mono hle_ker
    omega
  · push Not at hall
    rcases hall with ⟨a, haW, ha_nz⟩
    have ha123 : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by tauto
    have ha0 : a ≠ 0 := by
      intro h0
      subst h0
      simp at ha123
    have hW_sub : W ≤ Submodule.span (ZMod 2) {a} := by
      intro b hbW
      rw [mem_span_singleton_zmod2]
      by_contra! hne
      have hsd_zero := isMSubspace_iff_apply.mp hW a haW b hbW
      rcases ex37Phi_secondDeriv_outside_last_two a ha123 b hne.1 hne.2 with h0 | ⟨j, hj⟩
      · exact h0 (hsd_zero 0)
      · exact hj (hsd_zero (Pi.single j 1))
    have hW_le := (Submodule.finrank_mono hW_sub).trans (le_of_eq (finrank_span_singleton ha0))
    omega

/-- For every Boolean function $h : \mathbb{F}_2^5 \to \mathbb{F}_2$, every $\mathcal{M}$-subspace
of `almostMMForm _ ex37Phi h` has dimension at most $3$, and `canonicalEvenMSubspace 4 1 _` is its
unique $3$-dimensional $\mathcal{M}$-subspace. -/
theorem unique_mSubspace_ex37Phi (h : (Fin 5 → ZMod 2) → ZMod 2) :
    (∀ V : Submodule (ZMod 2) (Fin 8 → ZMod 2),
      IsMSubspace (almostMMForm (by decide : 1 ≤ 4) ex37Phi h) V →
        Module.finrank (ZMod 2) V ≤ 3) ∧
    (∀ V : Submodule (ZMod 2) (Fin 8 → ZMod 2),
      Module.finrank (ZMod 2) V = 3 →
        (IsMSubspace (almostMMForm (by decide : 1 ≤ 4) ex37Phi h) V ↔
          V = canonicalEvenMSubspace 4 1 (by decide))) := by
  simpa [almostMMForm_def] using
    unique_canonicalEvenMSubspace_of_mSubspace_finrank_lt (m := 4) (k := 1) (by decide)
      ex37Phi_firstDeriv_nondeg mSubspace_finrank_lt_three_ex37Phi h

/-- For *every* Boolean function $h : \mathbb{F}_2^5 \to \mathbb{F}_2$, the function
`almostMMForm _ ex37Phi h` lies outside $\mathcal{M}^\#$. -/
theorem not_mem_mmCompletedClass_ex37Phi (h : (Fin 5 → ZMod 2) → ZMod 2) :
    almostMMForm (by decide : 1 ≤ 4) ex37Phi h ∉ mmCompletedClass 4 := by
  intro hmem
  rcases (mem_mmCompletedClass_iff.mp hmem).2 with ⟨U, hUdim, hUM⟩
  have hle := (unique_mSubspace_ex37Phi h).1 U hUM
  rw [hUdim] at hle
  omega

/-- Every Boolean function $h : \mathbb{F}_2^5 \to \mathbb{F}_2$ places
`almostMMForm _ ex37Phi h` in $\mathcal{GMM}_5 \setminus \mathcal{M}^\#$, and whenever it is bent
it yields a bent function in $\mathcal{GMM}_5 \setminus \mathcal{M}^\#$. -/
theorem mem_gmmClass_diff_mmCompletedClass_of_isBentZMod2_ex37Phi
    {h : (Fin 5 → ZMod 2) → ZMod 2}
    (hbent : IsBentZMod2 (almostMMForm (by decide : 1 ≤ 4) ex37Phi h)) :
    IsBentZMod2 (almostMMForm (by decide : 1 ≤ 4) ex37Phi h) ∧
      almostMMForm (by decide : 1 ≤ 4) ex37Phi h ∈ gmmClass 4 1 \ mmCompletedClass 4 :=
  ⟨hbent, almostMMForm_mem_gmmClass (by decide : 1 ≤ 4) ex37Phi h,
    not_mem_mmCompletedClass_ex37Phi h⟩

/-- The explicit function `almostMMForm _ ex37Phi ex37H` is bent on $\mathbb{F}_2^8$. -/
theorem isBentZMod2_ex37 : IsBentZMod2 (almostMMForm (by decide : 1 ≤ 4) ex37Phi ex37H) := by
  rw [isBentZMod2_almostMMForm_iff]
  refine ⟨isTwoFlatPartition_ex37Phi, hasOddFiberWeights_iff_sum_eq_one.mpr ?_⟩
  simp_rw [fiberFinset_def]
  decide

/-- The explicit bent witness `almostMMForm _ ex37Phi ex37H` lies in
$\mathcal{GMM}_5 \setminus \mathcal{M}^\#$. -/
theorem ex37_mem_gmmClass_diff_mmCompletedClass :
    almostMMForm (by decide : 1 ≤ 4) ex37Phi ex37H ∈ gmmClass 4 1 \ mmCompletedClass 4 :=
  (mem_gmmClass_diff_mmCompletedClass_of_isBentZMod2_ex37Phi isBentZMod2_ex37).2

/-! ### Non-Necessity of the Non-Proper Condition for Membership in $\mathcal{M}^\#$ -/

/-- Proper $2$-flat partition mapping $\phi : \mathbb{F}_2^6 \to \mathbb{F}_2^4$ whose associated
bent function in $\mathcal{GMM}_6$ nevertheless lies inside $\mathcal{M}^\#$. -/
def ex45Phi (y : Fin 6 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![y 1,
    y 1 * y 3 + y 0 * y 2 + y 4 + y 1 * y 4,
    y 0 * y 1 + y 1 * y 5 + y 5,
    y 0 + y 1 * y 4 + y 0 * y 1]

lemma ex45Phi_def (y : Fin 6 → ZMod 2) :
    ex45Phi y =
      ![y 1,
        y 1 * y 3 + y 0 * y 2 + y 4 + y 1 * y 4,
        y 0 * y 1 + y 1 * y 5 + y 5,
        y 0 + y 1 * y 4 + y 0 * y 1] := by rfl

/-- Degree-$3$ Boolean function $h(y) = y_3 y_4 + y_2 y_3 y_4 + y_2 y_3 y_6$ on $\mathbb{F}_2^6$
having odd weight on every fiber of `ex45Phi`. -/
def ex45H (y : Fin 6 → ZMod 2) : ZMod 2 :=
  y 2 * y 3 + y 1 * y 2 * y 3 + y 1 * y 2 * y 5

lemma ex45H_def (y : Fin 6 → ZMod 2) :
    ex45H y = y 2 * y 3 + y 1 * y 2 * y 3 + y 1 * y 2 * y 5 := by rfl

/-- Permutation $\phi' : \mathbb{F}_2^5 \to \mathbb{F}_2^5$ arising after permuting coordinates
of `(ex45Phi, ex45H)` on $\mathbb{F}_2^{10}$. -/
def ex45PhiPrime (y' : Fin 5 → ZMod 2) : Fin 5 → ZMod 2 :=
  ![y' 0,
    y' 1 + y' 0 * y' 1 + y' 0 * y' 2,
    y' 2 + y' 0 * y' 2 + y' 0 * y' 4,
    y' 0 * y' 1 + y' 3 + y' 0 * y' 3,
    y' 0 * y' 3 + y' 4 + y' 0 * y' 4 + y' 1 * y' 2]

lemma ex45PhiPrime_def (y' : Fin 5 → ZMod 2) :
    ex45PhiPrime y' =
      ![y' 0,
        y' 1 + y' 0 * y' 1 + y' 0 * y' 2,
        y' 2 + y' 0 * y' 2 + y' 0 * y' 4,
        y' 0 * y' 1 + y' 3 + y' 0 * y' 3,
        y' 0 * y' 3 + y' 4 + y' 0 * y' 4 + y' 1 * y' 2] := by rfl

/-- Involutive coordinate-permutation $\mathbb{F}_2$-linear equivalence on $\mathbb{F}_2^{10}$
carrying `almostMMForm _ ex45Phi ex45H` to the strict Maiorana–McFarland form
`equalMMForm ex45PhiPrime 0`. -/
def ex45PermEquiv : (Fin 10 → ZMod 2) ≃ₗ[ZMod 2] (Fin 10 → ZMod 2) where
  toFun z' := ![z' 0, z' 7, z' 8, z' 9, z' 4, z' 5, z' 6, z' 1, z' 2, z' 3]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun z := ![z 0, z 7, z 8, z 9, z 4, z 5, z 6, z 1, z 2, z 3]
  left_inv _ := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

lemma ex45PermEquiv_apply (z' : Fin 10 → ZMod 2) :
    ex45PermEquiv z' = ![z' 0, z' 7, z' 8, z' 9, z' 4, z' 5, z' 6, z' 1, z' 2, z' 3] := by rfl

@[simp] lemma ex45PermEquiv_symm : ex45PermEquiv.symm = ex45PermEquiv := by rfl

/-- The mapping `ex45Phi` induces a $2$-flat partition of $\mathbb{F}_2^6$. -/
theorem isTwoFlatPartition_ex45Phi : IsTwoFlatPartition ex45Phi := by
  rw [isTwoFlatPartition_iff_card_four_and_sum_zero]
  simp_rw [fiberFinset_def]
  decide

/-- The $2$-flat partition of $\mathbb{F}_2^6$ induced by `ex45Phi` is proper. -/
theorem isProperTwoFlatPartition_ex45Phi : IsProperTwoFlatPartition ex45Phi := by
  rw [isProperTwoFlatPartition_iff_forall_ne_zero]
  refine ⟨isTwoFlatPartition_ex45Phi, ?_⟩
  decide

/-- The $10$-variable function `almostMMForm _ ex45Phi ex45H` is bent. -/
theorem isBentZMod2_ex45 : IsBentZMod2 (almostMMForm (by decide : 1 ≤ 5) ex45Phi ex45H) := by
  rw [isBentZMod2_almostMMForm_iff]
  refine ⟨isTwoFlatPartition_ex45Phi, hasOddFiberWeights_iff_sum_eq_one.mpr ?_⟩
  simp_rw [fiberFinset_def]
  decide

/-- The mapping `ex45PhiPrime` permutes $\mathbb{F}_2^5$. -/
theorem bijective_ex45PhiPrime : Function.Bijective ex45PhiPrime :=
  Finite.injective_iff_bijective.mp (by decide)

/-- Exact polynomial identity showing that permuting coordinates of `almostMMForm _ ex45Phi ex45H`
via `ex45PermEquiv` yields `equalMMForm ex45PhiPrime 0`. -/
theorem almostMMForm_ex45_comp_permEquiv (z' : Fin 10 → ZMod 2) :
    almostMMForm (by decide : 1 ≤ 5) ex45Phi ex45H (ex45PermEquiv z') =
      equalMMForm ex45PhiPrime 0 z' := by
  let x : Fin 4 → ZMod 2 := ![z' 0, z' 7, z' 8, z' 9]
  let y : Fin 6 → ZMod 2 := ![z' 4, z' 5, z' 6, z' 1, z' 2, z' 3]
  let x' : Fin 5 → ZMod 2 := ![z' 0, z' 1, z' 2, z' 3, z' 4]
  let y' : Fin 5 → ZMod 2 := ![z' 5, z' 6, z' 7, z' 8, z' 9]
  have h1 : ex45PermEquiv z' = evenBlockEquiv 5 1 (by decide) (x, y) := by
    ext i
    fin_cases i <;> rfl
  have h2 : z' = equalBlockEquiv 5 (x', y') := by
    ext i
    fin_cases i <;> rfl
  rw [h1, almostMMForm_evenBlockEquiv]
  conv_rhs => rw [h2]
  rw [equalMMForm_equalBlockEquiv]
  have hdot4 : dotProduct x (ex45Phi y) =
      x 0 * ex45Phi y 0 + x 1 * ex45Phi y 1 + x 2 * ex45Phi y 2 + x 3 * ex45Phi y 3 := by
    simp only [dotProduct, Fin.sum_univ_four]
  have hdot5 : dotProduct x' (ex45PhiPrime y') =
      x' 0 * ex45PhiPrime y' 0 + x' 1 * ex45PhiPrime y' 1 + x' 2 * ex45PhiPrime y' 2 +
        x' 3 * ex45PhiPrime y' 3 + x' 4 * ex45PhiPrime y' 4 := by
    simp only [dotProduct, Fin.sum_univ_five]
  rw [hdot4, hdot5]
  simp only [ex45Phi_def, ex45H_def, ex45PhiPrime_def, Pi.zero_apply, x, y, x', y']
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Despite `ex45Phi` being a proper $2$-flat partition, `almostMMForm _ ex45Phi ex45H` belongs to
the completed Maiorana–McFarland class $\mathcal{M}^\#$, proving that non-properness is not
necessary for membership in $\mathcal{M}^\#$. -/
theorem ex45_mem_mmCompletedClass :
    almostMMForm (by decide : 1 ≤ 5) ex45Phi ex45H ∈ mmCompletedClass 5 := by
  rw [mem_mmCompletedClass_iff_exists_isEAEquivalent]
  refine ⟨equalMMForm ex45PhiPrime 0, equalMMForm_mem_mmClass bijective_ex45PhiPrime 0, ?_⟩
  rw [isEAEquivalent_iff]
  refine ⟨ex45PermEquiv, 0, 0, 0, fun z ↦ ?_⟩
  have hz := almostMMForm_ex45_comp_permEquiv (ex45PermEquiv z)
  have hinv : ex45PermEquiv (ex45PermEquiv z) = z := ex45PermEquiv.right_inv z
  rw [hinv] at hz
  simp [hz]

/-! ### Product Constructions from One-Dimensional Affine Flat Partitions -/

/-- A subset $S \subseteq V$ of an $\mathbb{F}_2$-vector space $V$ is a $1$-dimensional affine
subspace (a $1$-flat) if $S$ is the carrier of a nonempty `AffineSubspace (ZMod 2) V` whose
direction submodule has $\mathbb{F}_2$-dimension $1$. -/
def IsOneDimAffineFlat {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (S : Set V) : Prop :=
  ∃ A : AffineSubspace (ZMod 2) V,
    (A : Set V) = S ∧ (A : Set V).Nonempty ∧ Module.finrank (ZMod 2) A.direction = 1

lemma isOneDimAffineFlat_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (S : Set V) :
    IsOneDimAffineFlat S = ∃ A : AffineSubspace (ZMod 2) V,
      (A : Set V) = S ∧ (A : Set V).Nonempty ∧ Module.finrank (ZMod 2) A.direction = 1 := by rfl

@[simp, grind =] lemma isOneDimAffineFlat_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {S : Set V} :
    IsOneDimAffineFlat S ↔ ∃ A : AffineSubspace (ZMod 2) V,
      (A : Set V) = S ∧ (A : Set V).Nonempty ∧ Module.finrank (ZMod 2) A.direction = 1 := by rfl

/-- Over $\mathbb{F}_2$, a finite subset $F \subseteq V$ of an $\mathbb{F}_2$-vector space is a
$1$-dimensional affine subspace if and only if $|F| = 2$. -/
theorem isOneDimAffineFlat_coe_finset_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (F : Finset V) :
    IsOneDimAffineFlat (F : Set V) ↔ F.card = 2 := by
  classical
  constructor
  · rintro ⟨A, hAeq, ⟨p, hpA⟩, hdim⟩
    let W : Submodule (ZMod 2) V := A.direction
    have hfinW : Module.Finite (ZMod 2) W := Module.finite_of_finrank_pos (by dsimp [W]; omega)
    let b := Module.finBasisOfFinrankEq (ZMod 2) W hdim
    let u : V := (b 0 : W)
    have hu0 : u ≠ 0 := fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
    have hp_ne : p ≠ p + u := fun heq ↦ hu0 (by
      have h1 : p + u = p + 0 := by rw [add_zero]; exact heq.symm
      exact add_left_cancel h1)
    have hF_eq : F = {p, p + u} := by
      ext z
      have hz_iff : z ∈ F ↔ z ∈ (A : Set V) := by rw [← Finset.mem_coe, hAeq]
      rw [hz_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hzA
        have hzW : z - p ∈ W := by simpa [W, vsub_eq_sub] using A.vsub_mem_direction hzA hpA
        rw [sub_eq_add_zmod2] at hzW
        let c := b.repr ⟨z + p, hzW⟩
        have hrepr : z + p = c 0 • u := by
          have hb_sum := (b.sum_repr ⟨z + p, hzW⟩).symm
          rw [Fin.sum_univ_one] at hb_sum
          exact congrArg Subtype.val hb_sum
        rcases zmod2_eq_zero_or_one (c 0) with hc | hc
        · left
          rw [hc, zero_smul] at hrepr
          exact eq_of_add_eq_zero_zmod2 hrepr
        · right
          rw [hc, one_smul] at hrepr
          calc z = (z + p) + p := by rw [add_assoc, add_self_zmod2, add_zero]
            _ = p + u := by rw [hrepr, add_comm]
      · rintro (rfl | rfl)
        · exact hpA
        · simpa [vadd_eq_add, add_comm] using
            AffineSubspace.vadd_mem_of_mem_direction (b 0).2 hpA
    rw [hF_eq, Finset.card_pair hp_ne]
  · intro hcard
    rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
    let u : V := y + x
    have hu0 : u ≠ 0 := fun h0 ↦ hxy (eq_of_add_eq_zero_zmod2 h0).symm
    let W : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {u}
    let A : AffineSubspace (ZMod 2) V := AffineSubspace.mk' x W
    rw [isOneDimAffineFlat_iff]
    refine ⟨A, ?_, ⟨x, AffineSubspace.self_mem_mk' x W⟩, ?_⟩
    · ext z
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_add_zmod2,
        mem_span_singleton_zmod2]
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro (h0 | hu)
        · left; exact eq_of_add_eq_zero_zmod2 h0
        · right
          calc z = (z + x) + x := by rw [add_assoc, add_self_zmod2, add_zero]
            _ = y := by rw [hu]; dsimp [u]; rw [add_assoc, add_self_zmod2, add_zero]
      · rintro (rfl | rfl)
        · left; exact add_self_zmod2 _
        · right; rfl
    · dsimp [A]
      rw [AffineSubspace.direction_mk', finrank_span_singleton hu0]

/-- A mapping $\psi : \mathbb{F}_2^p \to \mathbb{F}_2^{p-1}$ induces a partition into
$1$-dimensional affine subspaces if it is $2$-to-$1$ (every fiber is a $2$-element set, hence a
$1$-flat over $\mathbb{F}_2$). -/
def IsOneFlatPartition {p : ℕ} (ψ : (Fin p → ZMod 2) → (Fin (p - 1) → ZMod 2)) : Prop :=
  IsRegularFiber 2 ψ

lemma isOneFlatPartition_def {p : ℕ} (ψ : (Fin p → ZMod 2) → (Fin (p - 1) → ZMod 2)) :
    IsOneFlatPartition ψ = IsRegularFiber 2 ψ := by rfl

@[simp, grind =] lemma isOneFlatPartition_iff {p : ℕ}
    {ψ : (Fin p → ZMod 2) → (Fin (p - 1) → ZMod 2)} :
    IsOneFlatPartition ψ ↔ IsRegularFiber 2 ψ := by rfl

/-- Equivalence between `IsOneFlatPartition` and every fiber being a $1$-dimensional affine
subspace over $\mathbb{F}_2$. -/
theorem isOneFlatPartition_iff_forall_isOneDimAffineFlat {p : ℕ}
    {ψ : (Fin p → ZMod 2) → (Fin (p - 1) → ZMod 2)} :
    IsOneFlatPartition ψ ↔
      ∀ a : Fin (p - 1) → ZMod 2, IsOneDimAffineFlat {y : Fin p → ZMod 2 | ψ y = a} := by
  simp_rw [isOneFlatPartition_iff, isRegularFiber_iff_card_fiberFinset, ← coe_fiberFinset ψ,
    isOneDimAffineFlat_coe_finset_iff]

/-- A $1$-flat fiber partition $\psi : \mathbb{F}_2^p \to \mathbb{F}_2^{p-1}$ is *trivial* if
there exists a nonzero period vector $v \in \mathbb{F}_2^p$ such that $\psi(y + v) = \psi(y)$ for
all $y \in \mathbb{F}_2^p$ (equivalently, its fibers are the cosets of $\mathrm{span}\{v\}$). -/
def IsTrivialOneFlatPartition {p : ℕ}
    (ψ : (Fin p → ZMod 2) → (Fin (p - 1) → ZMod 2)) : Prop :=
  IsOneFlatPartition ψ ∧
    ∃ v : Fin p → ZMod 2, v ≠ 0 ∧ ∀ y : Fin p → ZMod 2, ψ (y + v) = ψ y

lemma isTrivialOneFlatPartition_def {p : ℕ}
    (ψ : (Fin p → ZMod 2) → (Fin (p - 1) → ZMod 2)) :
    IsTrivialOneFlatPartition ψ =
      (IsOneFlatPartition ψ ∧
        ∃ v : Fin p → ZMod 2, v ≠ 0 ∧ ∀ y : Fin p → ZMod 2, ψ (y + v) = ψ y) := by rfl

@[simp, grind =] lemma isTrivialOneFlatPartition_iff {p : ℕ}
    {ψ : (Fin p → ZMod 2) → (Fin (p - 1) → ZMod 2)} :
    IsTrivialOneFlatPartition ψ ↔
      IsOneFlatPartition ψ ∧
        ∃ v : Fin p → ZMod 2, v ≠ 0 ∧ ∀ y : Fin p → ZMod 2, ψ (y + v) = ψ y := by rfl

/-- Product partition $\phi : \mathbb{F}_2^{m+1} \to \mathbb{F}_2^{m-1}$ formed from mappings
$\psi_1 : \mathbb{F}_2^k \to \mathbb{F}_2^{k-1}$ and
$\psi_2 : \mathbb{F}_2^t \to \mathbb{F}_2^{t-1}$ ($k, t \ge 1$, $k + t = m + 1$). -/
def prodOneFlatPartition {k t m : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hkt : k + t = m + 1)
    (ψ₁ : (Fin k → ZMod 2) → (Fin (k - 1) → ZMod 2))
    (ψ₂ : (Fin t → ZMod 2) → (Fin (t - 1) → ZMod 2))
    (y : Fin (m + 1) → ZMod 2) : Fin (m - 1) → ZMod 2 :=
  let y₁₂ := (blockSplitEquiv k t).symm ((finCastLinearEquiv hkt).symm y)
  finCastLinearEquiv (by omega : (k - 1) + (t - 1) = m - 1)
    (blockSplitEquiv (k - 1) (t - 1) (ψ₁ y₁₂.1, ψ₂ y₁₂.2))

lemma prodOneFlatPartition_def {k t m : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (hkt : k + t = m + 1)
    (ψ₁ : (Fin k → ZMod 2) → (Fin (k - 1) → ZMod 2))
    (ψ₂ : (Fin t → ZMod 2) → (Fin (t - 1) → ZMod 2))
    (y : Fin (m + 1) → ZMod 2) :
    prodOneFlatPartition hk ht hkt ψ₁ ψ₂ y =
      finCastLinearEquiv (by omega : (k - 1) + (t - 1) = m - 1)
        (blockSplitEquiv (k - 1) (t - 1)
          (ψ₁ ((blockSplitEquiv k t).symm ((finCastLinearEquiv hkt).symm y)).1,
           ψ₂ ((blockSplitEquiv k t).symm ((finCastLinearEquiv hkt).symm y)).2)) := by rfl

private lemma prodOneFlatPartition_apply_dom {k t m : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hkt : k + t = m + 1)
    (ψ₁ : (Fin k → ZMod 2) → (Fin (k - 1) → ZMod 2))
    (ψ₂ : (Fin t → ZMod 2) → (Fin (t - 1) → ZMod 2))
    (p : (Fin k → ZMod 2) × (Fin t → ZMod 2)) :
    prodOneFlatPartition hk ht hkt ψ₁ ψ₂ (finCastLinearEquiv hkt (blockSplitEquiv k t p)) =
      finCastLinearEquiv (by omega : (k - 1) + (t - 1) = m - 1)
        (blockSplitEquiv (k - 1) (t - 1) (ψ₁ p.1, ψ₂ p.2)) := by
  rw [prodOneFlatPartition_def]
  have h1 : (finCastLinearEquiv hkt).symm (finCastLinearEquiv hkt (blockSplitEquiv k t p)) =
      blockSplitEquiv k t p := (finCastLinearEquiv hkt).symm_apply_apply _
  rw [h1, (blockSplitEquiv k t).symm_apply_apply]

private lemma isTwoFlatPartition_prodOneFlatPartition {k t m : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hkt : k + t = m + 1)
    {ψ₁ : (Fin k → ZMod 2) → (Fin (k - 1) → ZMod 2)}
    {ψ₂ : (Fin t → ZMod 2) → (Fin (t - 1) → ZMod 2)}
    (hψ₁ : IsOneFlatPartition ψ₁) (hψ₂ : IsOneFlatPartition ψ₂) :
    IsTwoFlatPartition (prodOneFlatPartition hk ht hkt ψ₁ ψ₂) := by
  let E_dom := (blockSplitEquiv k t).trans (finCastLinearEquiv hkt)
  let E_cod := (blockSplitEquiv (k - 1) (t - 1)).trans
    (finCastLinearEquiv (by omega : (k - 1) + (t - 1) = m - 1))
  have happly : ∀ p : (Fin k → ZMod 2) × (Fin t → ZMod 2),
      prodOneFlatPartition hk ht hkt ψ₁ ψ₂ (E_dom p) = E_cod (ψ₁ p.1, ψ₂ p.2) :=
    fun p ↦ prodOneFlatPartition_apply_dom hk ht hkt ψ₁ ψ₂ p
  rw [isTwoFlatPartition_iff_card_four_and_sum_zero]
  intro a
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ := E_cod.surjective a
  have hfib : fiberFinset (prodOneFlatPartition hk ht hkt ψ₁ ψ₂) (E_cod (a₁, a₂)) =
      (fiberFinset ψ₁ a₁ ×ˢ fiberFinset ψ₂ a₂).map E_dom.toEquiv.toEmbedding := by
    ext y
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := E_dom.surjective y
    have hsymm : E_dom.toEquiv.symm (E_dom (y₁, y₂)) = (y₁, y₂) := E_dom.symm_apply_apply (y₁, y₂)
    simp only [mem_fiberFinset_iff, Finset.mem_map_equiv, hsymm, Finset.mem_product, happly,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  have hc₁ : (fiberFinset ψ₁ a₁).card = 2 :=
    card_fiberFinset_of_isRegularFiber (isOneFlatPartition_iff.mp hψ₁) a₁
  have hc₂ : (fiberFinset ψ₂ a₂).card = 2 :=
    card_fiberFinset_of_isRegularFiber (isOneFlatPartition_iff.mp hψ₂) a₂
  rw [hfib, Finset.card_map, Finset.card_product, hc₁, hc₂, Finset.sum_map]
  refine ⟨rfl, ?_⟩
  have hlin : (∑ p ∈ fiberFinset ψ₁ a₁ ×ˢ fiberFinset ψ₂ a₂, E_dom.toEquiv.toEmbedding p) =
      E_dom (∑ p ∈ fiberFinset ψ₁ a₁ ×ˢ fiberFinset ψ₂ a₂, p) :=
    (map_sum E_dom id _).symm
  rw [hlin]
  suffices hzero : (∑ p ∈ fiberFinset ψ₁ a₁ ×ˢ fiberFinset ψ₂ a₂, p) = 0 by
    rw [hzero, map_zero]
  apply Prod.ext
  · rw [Prod.fst_sum, Finset.sum_product]
    have hinner : ∀ x ∈ fiberFinset ψ₁ a₁, (∑ _y ∈ fiberFinset ψ₂ a₂, x) = 0 := by
      intro x _
      rw [Finset.sum_const, hc₂, two_smul, add_self_zmod2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const_zero]
    rfl
  · rw [Prod.snd_sum, Finset.sum_product_right]
    have hinner : ∀ y ∈ fiberFinset ψ₂ a₂, (∑ _x ∈ fiberFinset ψ₁ a₁, y) = 0 := by
      intro y _
      rw [Finset.sum_const, hc₁, two_smul, add_self_zmod2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const_zero]
    rfl

private lemma period_prodOneFlatPartition_iff {k t m : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hkt : k + t = m + 1)
    {ψ₁ : (Fin k → ZMod 2) → (Fin (k - 1) → ZMod 2)}
    {ψ₂ : (Fin t → ZMod 2) → (Fin (t - 1) → ZMod 2)}
    (v₁ : Fin k → ZMod 2) (v₂ : Fin t → ZMod 2) :
    (∀ y : Fin (m + 1) → ZMod 2,
      prodOneFlatPartition hk ht hkt ψ₁ ψ₂
        (y + finCastLinearEquiv hkt (blockSplitEquiv k t (v₁, v₂))) =
        prodOneFlatPartition hk ht hkt ψ₁ ψ₂ y) ↔
      (∀ y₁ : Fin k → ZMod 2, ψ₁ (y₁ + v₁) = ψ₁ y₁) ∧
        (∀ y₂ : Fin t → ZMod 2, ψ₂ (y₂ + v₂) = ψ₂ y₂) := by
  let E_dom := (blockSplitEquiv k t).trans (finCastLinearEquiv hkt)
  let E_cod := (blockSplitEquiv (k - 1) (t - 1)).trans
    (finCastLinearEquiv (by omega : (k - 1) + (t - 1) = m - 1))
  have happly : ∀ p : (Fin k → ZMod 2) × (Fin t → ZMod 2),
      prodOneFlatPartition hk ht hkt ψ₁ ψ₂ (E_dom p) = E_cod (ψ₁ p.1, ψ₂ p.2) :=
    fun p ↦ prodOneFlatPartition_apply_dom hk ht hkt ψ₁ ψ₂ p
  constructor
  · intro hall
    refine ⟨fun y₁ ↦ ?_, fun y₂ ↦ ?_⟩
    · have hy := hall (E_dom (y₁, 0))
      change prodOneFlatPartition hk ht hkt ψ₁ ψ₂ (E_dom (y₁, 0) + E_dom (v₁, v₂)) =
        prodOneFlatPartition hk ht hkt ψ₁ ψ₂ (E_dom (y₁, 0)) at hy
      rw [← map_add, happly, happly] at hy
      exact congrArg Prod.fst (E_cod.injective hy)
    · have hy := hall (E_dom (0, y₂))
      change prodOneFlatPartition hk ht hkt ψ₁ ψ₂ (E_dom (0, y₂) + E_dom (v₁, v₂)) =
        prodOneFlatPartition hk ht hkt ψ₁ ψ₂ (E_dom (0, y₂)) at hy
      rw [← map_add, happly, happly] at hy
      exact congrArg Prod.snd (E_cod.injective hy)
  · rintro ⟨h₁, h₂⟩ y
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := E_dom.surjective y
    change prodOneFlatPartition hk ht hkt ψ₁ ψ₂ (E_dom (y₁, y₂) + E_dom (v₁, v₂)) =
      prodOneFlatPartition hk ht hkt ψ₁ ψ₂ (E_dom (y₁, y₂))
    rw [← map_add, happly, happly]
    change E_cod (ψ₁ (y₁ + v₁), ψ₂ (y₂ + v₂)) = E_cod (ψ₁ y₁, ψ₂ y₂)
    rw [h₁ y₁, h₂ y₂]

/-- Taking the product of a trivial $1$-flat partition $\psi_1$ on $\mathbb{F}_2^k$ and a
non-trivial $1$-flat partition $\psi_2$ on $\mathbb{F}_2^t$ ($k, t \ge 1$, $k + t = m + 1$) yields
a $2$-flat partition of $\mathbb{F}_2^{m+1}$ that is non-proper yet non-trivial. -/
theorem isNonProper_and_not_isTrivial_prodOneFlatPartition {k t m : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hkt : k + t = m + 1)
    {ψ₁ : (Fin k → ZMod 2) → (Fin (k - 1) → ZMod 2)}
    {ψ₂ : (Fin t → ZMod 2) → (Fin (t - 1) → ZMod 2)}
    (hψ₁ : IsTrivialOneFlatPartition ψ₁)
    (hψ₂ : IsOneFlatPartition ψ₂) (hnot_triv₂ : ¬ IsTrivialOneFlatPartition ψ₂) :
    IsNonProperTwoFlatPartition (prodOneFlatPartition hk ht hkt ψ₁ ψ₂) ∧
      ¬ IsTrivialTwoFlatPartition (prodOneFlatPartition hk ht hkt ψ₁ ψ₂) := by
  classical
  rcases isTrivialOneFlatPartition_iff.mp hψ₁ with ⟨h1_part, v₁, hv₁, hper₁⟩
  have h2flat := isTwoFlatPartition_prodOneFlatPartition hk ht hkt h1_part hψ₂
  let E_dom := (blockSplitEquiv k t).trans (finCastLinearEquiv hkt)
  refine ⟨?_, ?_⟩
  · rw [isNonProperTwoFlatPartition_iff_exists_period]
    refine ⟨h2flat, E_dom (v₁, 0), ?_, ?_⟩
    · intro h0
      have hv0 : ((v₁, (0 : Fin t → ZMod 2)) : (Fin k → ZMod 2) × (Fin t → ZMod 2)) = 0 :=
        E_dom.injective (h0.trans (map_zero E_dom).symm)
      exact hv₁ (congrArg Prod.fst hv0)
    · exact (period_prodOneFlatPartition_iff hk ht hkt v₁ 0).mpr ⟨hper₁, fun y₂ ↦ by simp⟩
  · intro htriv
    rw [isTrivialTwoFlatPartition_def (prodOneFlatPartition hk ht hkt ψ₁ ψ₂)] at htriv
    rcases htriv with ⟨W, hdimW, hrange⟩
    have hfinW : Module.Finite (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
    have hw_prop : ∀ w ∈ W,
        (E_dom.symm w).1 ∈ fiberFinset ψ₁ (ψ₁ 0) ∧ (E_dom.symm w).2 = 0 := by
      intro w hwW
      have hper_w := apply_add_eq_of_mem_trivial_subspace hrange hwW
      let w₁₂ := E_dom.symm w
      have hw_eq : w = finCastLinearEquiv hkt (blockSplitEquiv k t (w₁₂.1, w₁₂.2)) := by
        simpa [E_dom, w₁₂] using (E_dom.apply_symm_apply w).symm
      rw [hw_eq] at hper_w
      rcases (period_prodOneFlatPartition_iff hk ht hkt w₁₂.1 w₁₂.2).mp hper_w with ⟨hp₁, hp₂⟩
      have hw₂_zero : w₁₂.2 = 0 := by
        by_contra hw₂_ne
        exact hnot_triv₂ (isTrivialOneFlatPartition_iff.mpr ⟨hψ₂, w₁₂.2, hw₂_ne, hp₂⟩)
      have hw₁_mem : w₁₂.1 ∈ fiberFinset ψ₁ (ψ₁ 0) := by
        rw [mem_fiberFinset_iff]
        simpa using hp₁ 0
      exact ⟨hw₁_mem, hw₂_zero⟩
    let b := Module.finBasisOfFinrankEq (ZMod 2) W hdimW
    let g : (Fin 2 → ZMod 2) → Fin k → ZMod 2 :=
      fun c ↦ (E_dom.symm ((b.equivFun.symm c : W).1)).1
    have hg_inj : Function.Injective g := by
      intro c₁ c₂ hEq
      have hu2 := (hw_prop (b.equivFun.symm c₁).1 (b.equivFun.symm c₁).2).2
      have hv2 := (hw_prop (b.equivFun.symm c₂).1 (b.equivFun.symm c₂).2).2
      have hsymm : E_dom.symm (b.equivFun.symm c₁).1 = E_dom.symm (b.equivFun.symm c₂).1 :=
        Prod.ext hEq (hu2.trans hv2.symm)
      exact b.equivFun.symm.injective (Subtype.ext (E_dom.symm.injective hsymm))
    have hsub :
        (Finset.univ : Finset (Fin 2 → ZMod 2)).map ⟨g, hg_inj⟩ ⊆ fiberFinset ψ₁ (ψ₁ 0) := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨c, _, rfl⟩
      exact (hw_prop (b.equivFun.symm c).1 (b.equivFun.symm c).2).1
    have hcard_le := Finset.card_le_card hsub
    have hc₁ : (fiberFinset ψ₁ (ψ₁ 0)).card = 2 :=
      card_fiberFinset_of_isRegularFiber (isOneFlatPartition_iff.mp h1_part) (ψ₁ 0)
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      hc₁] at hcard_le
    omega

/-- Taking the product of two non-trivial $1$-flat partitions $\psi_1$ on $\mathbb{F}_2^k$ and
$\psi_2$ on $\mathbb{F}_2^t$ ($k, t \ge 1$, $k + t = m + 1$) yields a proper $2$-flat partition of
$\mathbb{F}_2^{m+1}$. -/
theorem isProperTwoFlatPartition_prodOneFlatPartition {k t m : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hkt : k + t = m + 1)
    {ψ₁ : (Fin k → ZMod 2) → (Fin (k - 1) → ZMod 2)}
    {ψ₂ : (Fin t → ZMod 2) → (Fin (t - 1) → ZMod 2)}
    (hψ₁ : IsOneFlatPartition ψ₁) (hnot_triv₁ : ¬ IsTrivialOneFlatPartition ψ₁)
    (hψ₂ : IsOneFlatPartition ψ₂) (hnot_triv₂ : ¬ IsTrivialOneFlatPartition ψ₂) :
    IsProperTwoFlatPartition (prodOneFlatPartition hk ht hkt ψ₁ ψ₂) := by
  have h2flat := isTwoFlatPartition_prodOneFlatPartition hk ht hkt hψ₁ hψ₂
  rw [isProperTwoFlatPartition_iff, isNonProperTwoFlatPartition_iff_exists_period]
  refine ⟨h2flat, ?_⟩
  rintro ⟨_, v, hv0, hper⟩
  let E_dom := (blockSplitEquiv k t).trans (finCastLinearEquiv hkt)
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := E_dom.surjective v
  rcases (period_prodOneFlatPartition_iff hk ht hkt v₁ v₂).mp hper with ⟨hp₁, hp₂⟩
  by_cases hv₁ : v₁ = 0
  · subst hv₁
    have hv₂ : v₂ ≠ 0 := fun hv₂ ↦ hv0 (by subst hv₂; exact map_zero E_dom)
    exact hnot_triv₂ (isTrivialOneFlatPartition_iff.mpr ⟨hψ₂, v₂, hv₂, hp₂⟩)
  · exact hnot_triv₁ (isTrivialOneFlatPartition_iff.mpr ⟨hψ₁, v₁, hv₁, hp₁⟩)

/-- Explicit non-proper, non-trivial $2$-flat partition $\phi : \mathbb{F}_2^4 \to \mathbb{F}_2^2$
constructed as the product of the trivial $1$-flat partition $\{0, 1\}$ of $\mathbb{F}_2$ and a
non-trivial $1$-flat partition of $\mathbb{F}_2^3$. -/
def ex47Phi (y : Fin 4 → ZMod 2) : Fin 2 → ZMod 2 :=
  ![y 2, y 3 + y 2 * y 3 + y 1 * y 2]

lemma ex47Phi_def (y : Fin 4 → ZMod 2) :
    ex47Phi y = ![y 2, y 3 + y 2 * y 3 + y 1 * y 2] := by rfl

/-- The mapping `ex47Phi` is a non-proper yet non-trivial $2$-flat partition of
$\mathbb{F}_2^4$. -/
theorem isNonProper_and_not_isTrivial_ex47Phi :
    IsNonProperTwoFlatPartition ex47Phi ∧ ¬ IsTrivialTwoFlatPartition ex47Phi := by
  let ψ₁ : (Fin 1 → ZMod 2) → (Fin 0 → ZMod 2) := fun _ ↦ 0
  let ψ₂ : (Fin 3 → ZMod 2) → (Fin 2 → ZMod 2) :=
    fun z ↦ ![z 1, z 2 + z 1 * z 2 + z 0 * z 1]
  have hψ₁ : IsTrivialOneFlatPartition ψ₁ := by
    rw [isTrivialOneFlatPartition_iff, isOneFlatPartition_iff, isRegularFiber_iff]
    refine ⟨by decide, ![1], by decide, fun _ ↦ rfl⟩
  have hψ₂_one : IsOneFlatPartition ψ₂ := by
    rw [isOneFlatPartition_iff, isRegularFiber_iff]
    decide
  have hψ₂_nt : ¬ IsTrivialOneFlatPartition ψ₂ := by
    rw [isTrivialOneFlatPartition_iff]
    rintro ⟨_, v, hv0, hper⟩
    have hcontra : ∀ w : Fin 3 → ZMod 2, w ≠ 0 → ∃ y : Fin 3 → ZMod 2, ψ₂ (y + w) ≠ ψ₂ y := by
      decide
    rcases hcontra v hv0 with ⟨y, hne⟩
    exact hne (hper y)
  have heq : ex47Phi =
      prodOneFlatPartition (by decide : 1 ≤ 1) (by decide : 1 ≤ 3) (rfl : 1 + 3 = 3 + 1)
        ψ₁ ψ₂ := by
    ext y i
    fin_cases i <;> rfl
  rw [heq]
  exact isNonProper_and_not_isTrivial_prodOneFlatPartition
    (by decide : 1 ≤ 1) (by decide : 1 ≤ 3) rfl hψ₁ hψ₂_one hψ₂_nt

/-- Every bent function of the form `almostMMForm _ ex47Phi h` on $\mathbb{F}_2^6$ belongs to
$\mathcal{M}^\#$. -/
theorem ex47_mem_mmCompletedClass_of_isBentZMod2 {h : (Fin 4 → ZMod 2) → ZMod 2}
    (hbent : IsBentZMod2 (almostMMForm (by decide : 1 ≤ 3) ex47Phi h)) :
    almostMMForm (by decide : 1 ≤ 3) ex47Phi h ∈ mmCompletedClass 3 :=
  almostMMForm_mem_mmCompletedClass_of_isNonProperTwoFlatPartition (by decide : 1 ≤ 3) hbent
    isNonProper_and_not_isTrivial_ex47Phi.1

/-! ### Disjointness-Graph Cliques, Greedy Flats, and $(P_1^*)$ Witness -/

/-- Simple graph on the set of $2$-dimensional affine flats of $\mathbb{F}_2^n$ in which two
$2$-flats are adjacent if and only if they are disjoint. -/
def twoFlatDisjointGraph (n : ℕ) :
    SimpleGraph
      {S : Finset (Fin n → ZMod 2) // IsTwoDimAffineFlat (S : Set (Fin n → ZMod 2))} where
  Adj S₁ S₂ := Disjoint S₁.1 S₂.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun S hdisj ↦ by
    have hcard : S.1.card = 4 := ((isTwoDimAffineFlat_coe_finset_iff S.1).mp S.2).1
    have hempty : S.1 = ∅ := Disjoint.eq_bot_of_self hdisj
    rw [hempty, Finset.card_empty] at hcard
    omega⟩

/-- For $n \ge 2$, any clique $C$ of size $2^{n-2}$ in `twoFlatDisjointGraph n` partitions
$\mathbb{F}_2^n$ into pairwise disjoint $2$-dimensional affine subspaces. -/
theorem biUnion_eq_univ_of_isNClique_twoFlatDisjointGraph {n : ℕ} (hn : 2 ≤ n)
    {C : Finset {S : Finset (Fin n → ZMod 2) // IsTwoDimAffineFlat (S : Set (Fin n → ZMod 2))}}
    (hC : (twoFlatDisjointGraph n).IsNClique (2 ^ (n - 2)) C) :
    C.biUnion Subtype.val = Finset.univ := by
  apply Finset.eq_univ_of_card
  have hdisj : (C : Set {S : Finset (Fin n → ZMod 2) //
      IsTwoDimAffineFlat (S : Set (Fin n → ZMod 2))}).PairwiseDisjoint Subtype.val := by
    intro S₁ hS₁ S₂ hS₂ hne
    exact hC.isClique hS₁ hS₂ hne
  have hsum : (∑ S ∈ C, S.1.card) = ∑ _S ∈ C, 4 :=
    Finset.sum_congr rfl fun S _ ↦ ((isTwoDimAffineFlat_coe_finset_iff S.1).mp S.2).1
  rw [Finset.card_biUnion hdisj, hsum, Finset.sum_const, hC.card_eq,
    smul_eq_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    show 2 ^ (n - 2) * 4 = 2 ^ (n - 2) * 2 ^ 2 by norm_num, ← pow_add]
  congr 1
  omega

/-- Every $(2^{n-2})$-clique $C$ in `twoFlatDisjointGraph n` ($n \ge 2$) induces a $2$-flat
partition mapping $\phi : \mathbb{F}_2^n \to \mathbb{F}_2^{n-2}$ whose fibers are precisely the
$2$-flats in $C$. -/
theorem exists_isTwoFlatPartition_of_isNClique_twoFlatDisjointGraph {n : ℕ} (hn : 2 ≤ n)
    {C : Finset {S : Finset (Fin n → ZMod 2) // IsTwoDimAffineFlat (S : Set (Fin n → ZMod 2))}}
    (hC : (twoFlatDisjointGraph n).IsNClique (2 ^ (n - 2)) C) :
    ∃ φ : (Fin n → ZMod 2) → (Fin (n - 2) → ZMod 2),
      IsTwoFlatPartition φ ∧
        Set.range (fiberFinset φ) =
          Subtype.val '' (C : Set {S : Finset (Fin n → ZMod 2) //
            IsTwoDimAffineFlat (S : Set (Fin n → ZMod 2))}) := by
  classical
  have huniv := biUnion_eq_univ_of_isNClique_twoFlatDisjointGraph hn hC
  have hcardC : Fintype.card (Fin (n - 2) → ZMod 2) = Fintype.card C := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_coe, hC.card_eq]
  let e : (Fin (n - 2) → ZMod 2) ≃ C := Fintype.equivOfCardEq hcardC
  have hex : ∀ y : Fin n → ZMod 2, ∃ S : C, y ∈ S.1.1 := by
    intro y
    have hy : y ∈ C.biUnion Subtype.val := by rw [huniv]; exact Finset.mem_univ y
    rcases Finset.mem_biUnion.mp hy with ⟨S, hSC, hyS⟩
    exact ⟨⟨S, hSC⟩, hyS⟩
  let φ : (Fin n → ZMod 2) → (Fin (n - 2) → ZMod 2) :=
    fun y ↦ e.symm (Classical.choose (hex y))
  have hfib_eq : ∀ a : Fin (n - 2) → ZMod 2, fiberFinset φ a = (e a).1.1 := by
    intro a
    ext y
    rw [mem_fiberFinset_iff]
    constructor
    · intro hφy
      have hch : Classical.choose (hex y) = e a := by
        simpa [φ] using congrArg e hφy
      rw [← hch]
      exact Classical.choose_spec (hex y)
    · intro hy_ea
      have hy_ch : y ∈ (Classical.choose (hex y)).1.1 := Classical.choose_spec (hex y)
      have hS_eq : Classical.choose (hex y) = e a := by
        by_contra hne
        have hne_val : (Classical.choose (hex y)).1 ≠ (e a).1 :=
          fun heq ↦ hne (Subtype.ext heq)
        have hdisj : Disjoint (Classical.choose (hex y)).1.1 (e a).1.1 :=
          hC.isClique (Classical.choose (hex y)).2 (e a).2 hne_val
        exact Finset.disjoint_left.mp hdisj hy_ch hy_ea
      simp [φ, hS_eq]
  refine ⟨φ, isTwoFlatPartition_iff.mpr fun a ↦ ?_, ?_⟩
  · rw [← coe_fiberFinset φ a, hfib_eq a]
    exact (e a).1.2
  · ext F
    constructor
    · rintro ⟨a, rfl⟩
      rw [hfib_eq a]
      exact ⟨(e a).1, (e a).2, rfl⟩
    · rintro ⟨S, hSC, rfl⟩
      exact ⟨e.symm ⟨S, hSC⟩, by simp [hfib_eq]⟩

/-- Greedy $3$-point affine flat step: for any three pairwise distinct vectors $a, b, c \in V$
in an $\mathbb{F}_2$-vector space $V$, the four-element set $\{a, b, c, a + b + c\}$ is a
$2$-dimensional affine subspace of $V$. -/
theorem isTwoDimAffineFlat_insert_sum {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsTwoDimAffineFlat ({a, b, c, a + b + c} : Set V) := by
  classical
  let F : Finset V := {a, b, c, a + b + c}
  have hcoe : (F : Set V) = {a, b, c, a + b + c} := by
    simp [F]
  rw [← hcoe, isTwoDimAffineFlat_coe_finset_iff]
  have ha_sum : a ≠ a + b + c := by
    intro heq
    have h0 : b + c = 0 := add_left_cancel (a := a) (by
      calc a + (b + c) = a + b + c := by abel
        _ = a := heq.symm
        _ = a + 0 := (add_zero a).symm)
    exact hbc (eq_of_add_eq_zero_zmod2 h0)
  have hb_sum : b ≠ a + b + c := by
    intro heq
    have h0 : a + c = 0 := add_left_cancel (a := b) (by
      calc b + (a + c) = a + b + c := by abel
        _ = b := heq.symm
        _ = b + 0 := (add_zero b).symm)
    exact hac (eq_of_add_eq_zero_zmod2 h0)
  have hc_sum : c ≠ a + b + c := by
    intro heq
    have h0 : a + b = 0 := add_left_cancel (a := c) (by
      calc c + (a + b) = a + b + c := by abel
        _ = c := heq.symm
        _ = c + 0 := (add_zero c).symm)
    exact hab (eq_of_add_eq_zero_zmod2 h0)
  have hnot1 : a ∉ ({b, c, a + b + c} : Finset V) := by
    simp [hab, hac, ha_sum]
  have hnot2 : b ∉ ({c, a + b + c} : Finset V) := by
    simp [hbc, hb_sum]
  refine ⟨?_, ?_⟩
  · dsimp [F]
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_pair hc_sum]
  · dsimp [F]
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_pair hc_sum]
    calc a + (b + (c + (a + b + c)))
        = (a + a) + (b + b) + (c + c) := by abel
      _ = 0 := by simp [add_self_zmod2]

/-- Degree-$3$ mapping $\phi : \mathbb{F}_2^5 \to \mathbb{F}_2^3$ from the greedy $2$-flat
construction, inducing a proper $2$-flat partition that also satisfies property $(P_1^*)$. -/
def ex48Phi (y : Fin 5 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![y 0 + y 0 * y 1 * y 2 + y 0 * y 3 + y 1 * y 3 + y 0 * y 1 * y 3 + y 2 * y 3 +
      y 1 * y 2 * y 3 + y 0 * y 4 + y 1 * y 4 + y 2 * y 4 + y 1 * y 2 * y 4 +
      y 0 * y 3 * y 4 + y 1 * y 3 * y 4,
    y 2 + y 0 * y 2 + y 0 * y 1 * y 2 + y 1 * y 3 + y 1 * y 2 * y 3 + y 0 * y 4 +
      y 1 * y 4 + y 0 * y 2 * y 4 + y 2 * y 3 * y 4,
    y 1 + y 0 * y 2 + y 1 * y 2 + y 0 * y 3 + y 0 * y 1 * y 3 + y 2 * y 3 +
      y 0 * y 2 * y 3 + y 1 * y 2 * y 3 + y 0 * y 4 + y 0 * y 1 * y 4 + y 2 * y 4 +
      y 1 * y 2 * y 4 + y 1 * y 3 * y 4 + y 2 * y 3 * y 4]

lemma ex48Phi_def (y : Fin 5 → ZMod 2) :
    ex48Phi y =
      ![y 0 + y 0 * y 1 * y 2 + y 0 * y 3 + y 1 * y 3 + y 0 * y 1 * y 3 + y 2 * y 3 +
          y 1 * y 2 * y 3 + y 0 * y 4 + y 1 * y 4 + y 2 * y 4 + y 1 * y 2 * y 4 +
          y 0 * y 3 * y 4 + y 1 * y 3 * y 4,
        y 2 + y 0 * y 2 + y 0 * y 1 * y 2 + y 1 * y 3 + y 1 * y 2 * y 3 + y 0 * y 4 +
          y 1 * y 4 + y 0 * y 2 * y 4 + y 2 * y 3 * y 4,
        y 1 + y 0 * y 2 + y 1 * y 2 + y 0 * y 3 + y 0 * y 1 * y 3 + y 2 * y 3 +
          y 0 * y 2 * y 3 + y 1 * y 2 * y 3 + y 0 * y 4 + y 0 * y 1 * y 4 + y 2 * y 4 +
          y 1 * y 2 * y 4 + y 1 * y 3 * y 4 + y 2 * y 3 * y 4] := by rfl

/-- Degree-$4$ Boolean function $h : \mathbb{F}_2^5 \to \mathbb{F}_2$ paired with `ex48Phi` to
form an explicit $8$-variable bent function in $\mathcal{GMM}_5 \setminus \mathcal{M}^\#$. -/
def ex48H (y : Fin 5 → ZMod 2) : ZMod 2 :=
  y 0 * y 1 + y 1 * y 2 + y 0 * y 1 * y 2 + y 0 * y 3 + y 1 * y 3 + y 0 * y 2 * y 3 +
    y 0 * y 1 * y 2 * y 3 + y 0 * y 4 + y 1 * y 4 + y 2 * y 4 + y 0 * y 2 * y 4 +
    y 1 * y 2 * y 4 + y 0 * y 1 * y 2 * y 4 + y 3 * y 4 + y 0 * y 3 * y 4 +
    y 0 * y 1 * y 3 * y 4 + y 2 * y 3 * y 4

lemma ex48H_def (y : Fin 5 → ZMod 2) :
    ex48H y =
      y 0 * y 1 + y 1 * y 2 + y 0 * y 1 * y 2 + y 0 * y 3 + y 1 * y 3 + y 0 * y 2 * y 3 +
        y 0 * y 1 * y 2 * y 3 + y 0 * y 4 + y 1 * y 4 + y 2 * y 4 + y 0 * y 2 * y 4 +
        y 1 * y 2 * y 4 + y 0 * y 1 * y 2 * y 4 + y 3 * y 4 + y 0 * y 3 * y 4 +
        y 0 * y 1 * y 3 * y 4 + y 2 * y 3 * y 4 := by rfl

/-- The mapping `ex48Phi` induces a $2$-flat partition of $\mathbb{F}_2^5$. -/
theorem isTwoFlatPartition_ex48Phi : IsTwoFlatPartition ex48Phi := by
  rw [isTwoFlatPartition_iff_card_four_and_sum_zero]
  simp_rw [fiberFinset_def]
  decide

/-- The $2$-flat partition of $\mathbb{F}_2^5$ induced by `ex48Phi` is proper. -/
theorem isProperTwoFlatPartition_ex48Phi : IsProperTwoFlatPartition ex48Phi := by
  rw [isProperTwoFlatPartition_iff_forall_ne_zero]
  refine ⟨isTwoFlatPartition_ex48Phi, ?_⟩
  decide

private lemma ex48Phi_secondDeriv_basis_witness :
    ∀ v : Fin 5 → ZMod 2, v ≠ 0 →
      ∀ w : Fin 5 → ZMod 2, w ≠ 0 → v ≠ w →
        secondDeriv v w ex48Phi 0 ≠ 0 ∨
          ∃ j : Fin 5, secondDeriv v w ex48Phi (Pi.single j 1) ≠ 0 := by
  decide

/-- The mapping `ex48Phi` satisfies property $(P_1^*)$: $D_v D_w \phi \ne 0$ for every linearly
independent pair $(v, w)$ in $\mathbb{F}_2^5$. -/
theorem hasPropP1Star_ex48Phi : HasPropP1Star ex48Phi := by
  rw [hasPropP1Star_iff_forall_ne]
  intro v w hv hw hvw hzero
  rcases ex48Phi_secondDeriv_basis_witness v hv w hw hvw with h0 | ⟨j, hj⟩
  · exact h0 (congrFun hzero 0)
  · exact hj (congrFun hzero (Pi.single j 1))

/-- For every nonzero $a_1 \in \mathbb{F}_2^3$ and nonzero $b_2 \in \mathbb{F}_2^5$, the component
$a_1 \cdot D_{b_2} \mathrm{ex48Phi}$ is not identically zero. -/
theorem exists_dotProduct_firstDeriv_ex48Phi_ne_zero :
    ∀ (a₁ : Fin 3 → ZMod 2), a₁ ≠ 0 →
      ∀ (b₂ : Fin 5 → ZMod 2), b₂ ≠ 0 →
        ∃ y : Fin 5 → ZMod 2, dotProduct a₁ (firstDeriv b₂ ex48Phi y) ≠ 0 := by
  decide

/-- The explicit $8$-variable polynomial `almostMMForm _ ex48Phi ex48H` is bent. -/
theorem isBentZMod2_ex48 : IsBentZMod2 (almostMMForm (by decide : 1 ≤ 4) ex48Phi ex48H) := by
  rw [isBentZMod2_almostMMForm_iff]
  refine ⟨isTwoFlatPartition_ex48Phi, hasOddFiberWeights_iff_sum_eq_one.mpr ?_⟩
  simp_rw [fiberFinset_def]
  decide

/-- For *every* Boolean function $h : \mathbb{F}_2^5 \to \mathbb{F}_2$, the function
`almostMMForm _ ex48Phi h` lies outside $\mathcal{M}^\#$. -/
theorem not_mem_mmCompletedClass_ex48Phi (h : (Fin 5 → ZMod 2) → ZMod 2) :
    almostMMForm (by decide : 1 ≤ 4) ex48Phi h ∉ mmCompletedClass 4 := by
  intro hmem
  rcases (mem_mmCompletedClass_iff.mp hmem).2 with ⟨U, hUdim, hUM⟩
  rw [almostMMForm_def] at hUM
  have hle := finrank_le_of_hasPropP1Star_of_isMSubspace_evenMMForm
    (m := 4) (k := 1) (by decide) (by decide) hasPropP1Star_ex48Phi h hUM
  exact absurd hUdim (by omega)

/-- Every bent function of the form `almostMMForm _ ex48Phi h` is a bent function in
$\mathcal{GMM}_5 \setminus \mathcal{M}^\#$. -/
theorem ex48_bent_mem_gmmClass_diff_mmCompletedClass {h : (Fin 5 → ZMod 2) → ZMod 2}
    (hbent : IsBentZMod2 (almostMMForm (by decide : 1 ≤ 4) ex48Phi h)) :
    IsBentZMod2 (almostMMForm (by decide : 1 ≤ 4) ex48Phi h) ∧
      almostMMForm (by decide : 1 ≤ 4) ex48Phi h ∈ gmmClass 4 1 \ mmCompletedClass 4 :=
  ⟨hbent, almostMMForm_mem_gmmClass (by decide : 1 ≤ 4) ex48Phi h,
    not_mem_mmCompletedClass_ex48Phi h⟩

/-- The explicit bent polynomial `almostMMForm _ ex48Phi ex48H` lies in
$\mathcal{GMM}_5 \setminus \mathcal{M}^\#$. -/
theorem ex48_mem_gmmClass_diff_mmCompletedClass :
    almostMMForm (by decide : 1 ≤ 4) ex48Phi ex48H ∈ gmmClass 4 1 \ mmCompletedClass 4 :=
  (ex48_bent_mem_gmmClass_diff_mmCompletedClass isBentZMod2_ex48).2

end Papers.arxiv_2508_14265
