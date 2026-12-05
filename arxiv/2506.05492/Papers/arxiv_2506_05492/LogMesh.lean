module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martínez-Finkelshtein, Rafael
   Morales, Daniel Perales, "Zeros of orthogonal little 𝑞-Jacobi polynomials: Interlacing and
   monotonicity", arXiv:2506.05492, https://arxiv.org/abs/2506.05492, DOI:
   https://doi.org/10.1090/proc/17603. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interlacing.Obreschkoff
public import PaperLib.Analysis.QCalculus.HypergeomPoly

/-!
# Zero Interlacing and Logarithmic Mesh

Formalization of Section 2.1 (Notation 2.1, Definition 2.2, Remark 2.3, Definition 2.4, and
Eq. (5)) of Martínez-Finkelshtein, Morales, and Perales (`arXiv:2506.05492`):

1. **Polynomial classes and ascending zeros (Section 2.1, Eq. (1))**: real-rooted polynomials
   of exact degree `n` (`IsRealRootedDeg`, `IsMonicRealRootedDeg`, `HasAllRootsIn`), the
   ascending root list `sortedRootsAsc`, and bridges to `Polynomial.sortedRootsDesc`.
2. **Root partial order and interlacing (Notation 2.1, Definition 2.2, Remark 2.3)**: the root
   partial order `RootLe` ($p \ll r$), strict root order `StrictRootLt`, weak and strict
   interlacing `WeakInterlaces` ($p \preccurlyeq r$) and `StrictInterlaces` ($p \prec r$), bridges
   to `Polynomial.HasInterlacingRoots` and `Polynomial.BrandenInterlaces`, and common-interlacer
   criteria (`Remark 2.3`).
3. **Logarithmic mesh (Definition 2.4, Eq. (5))**: `logMeshPos`, `logMesh`, the classes
   `InLogMeshClass` ($\mathbb{P}_n^q(K)$) and `InClosedLogMeshClass`
   ($\overline{\mathbb{P}_n^q}(K)$), characterization
   $p \in \mathbb{P}_n^q(\mathbb{R}_{>0}) \iff p(x) \prec p(q x)$, and dilation, negation, and
   reciprocal-reflection invariance.

## Source correspondence

- `little_q-jacobi.tex`, Section 2.1:
  Notation 2.1 (`RootLe`), Definition 2.2 (`WeakInterlaces`, `StrictInterlaces`), Remark 2.3
  (`StrictInterlaces.rootLe`, `strictInterlaces_of_common_interlacer_right`,
  `strictInterlaces_of_common_interlacer_left`), Definition 2.4 (`logMeshPos`, `logMesh`,
  `InLogMeshClass`, `InClosedLogMeshClass`), Eq. (5) (`lmeshRplus`,
  `inLogMeshClass_Ioi_iff_strictInterlaces_comp_q`).
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2506_05492

/-! ### Polynomial classes and ascending real roots -/

section AscendingRoots

/-- Nonzero real-rooted polynomials of exact degree `n`. -/
def IsRealRootedDeg (n : ℕ) (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ p.Splits ∧ p.natDegree = n

/-- Monic real-rooted polynomials of exact degree `n`, corresponding to
$\mathbb{P}_n^*(\mathbb{R})$. -/
def IsMonicRealRootedDeg (n : ℕ) (p : ℝ[X]) : Prop :=
  p.Monic ∧ p.Splits ∧ p.natDegree = n

/-- Nonzero real-rooted polynomials of exact degree `n` with all roots in `K`, corresponding to
$\mathbb{P}_n(K)$. -/
def HasAllRootsIn (K : Set ℝ) (n : ℕ) (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ p.Splits ∧ p.natDegree = n ∧ ∀ r ∈ p.roots, r ∈ K

lemma IsRealRootedDeg.ne_zero {n : ℕ} {p : ℝ[X]} (hp : IsRealRootedDeg n p) : p ≠ 0 := hp.1
lemma IsRealRootedDeg.splits {n : ℕ} {p : ℝ[X]} (hp : IsRealRootedDeg n p) : p.Splits := hp.2.1
lemma IsRealRootedDeg.natDegree_eq {n : ℕ} {p : ℝ[X]} (hp : IsRealRootedDeg n p) :
    p.natDegree = n := hp.2.2

lemma IsMonicRealRootedDeg.isRealRootedDeg {n : ℕ} {p : ℝ[X]}
    (hp : IsMonicRealRootedDeg n p) : IsRealRootedDeg n p :=
  ⟨hp.1.ne_zero, hp.2.1, hp.2.2⟩

lemma HasAllRootsIn.ne_zero {K : Set ℝ} {n : ℕ} {p : ℝ[X]} (hp : HasAllRootsIn K n p) : p ≠ 0 :=
  hp.1
lemma HasAllRootsIn.splits {K : Set ℝ} {n : ℕ} {p : ℝ[X]} (hp : HasAllRootsIn K n p) : p.Splits :=
  hp.2.1
lemma HasAllRootsIn.natDegree_eq {K : Set ℝ} {n : ℕ} {p : ℝ[X]} (hp : HasAllRootsIn K n p) :
    p.natDegree = n := hp.2.2.1
lemma HasAllRootsIn.root_mem {K : Set ℝ} {n : ℕ} {p : ℝ[X]} (hp : HasAllRootsIn K n p) {r : ℝ}
    (hr : r ∈ p.roots) : r ∈ K := hp.2.2.2 r hr
lemma HasAllRootsIn.isRealRootedDeg {K : Set ℝ} {n : ℕ} {p : ℝ[X]}
    (hp : HasAllRootsIn K n p) : IsRealRootedDeg n p :=
  ⟨hp.1, hp.2.1, hp.2.2.1⟩

lemma HasAllRootsIn.mono {K₁ K₂ : Set ℝ} (hsub : K₁ ⊆ K₂) {n : ℕ} {p : ℝ[X]}
    (hp : HasAllRootsIn K₁ n p) : HasAllRootsIn K₂ n p :=
  ⟨hp.1, hp.2.1, hp.2.2.1, fun r hr ↦ hsub (hp.2.2.2 r hr)⟩

private lemma splits_C_mul_iff {c : ℝ} (hc : c ≠ 0) {p : ℝ[X]} :
    (Polynomial.C c * p).Splits ↔ p.Splits :=
  ⟨fun h ↦ by
    have h1 := (Polynomial.Splits.C c⁻¹).mul h
    rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1, one_mul] at h1,
   fun h ↦ (Polynomial.Splits.C c).mul h⟩

lemma hasAllRootsIn_C_mul {K : Set ℝ} {n : ℕ} {p : ℝ[X]} {c : ℝ} (hc : c ≠ 0) :
    HasAllRootsIn K n (Polynomial.C c * p) ↔ HasAllRootsIn K n p := by
  simp [HasAllRootsIn, hc, splits_C_mul_iff hc, Polynomial.natDegree_C_mul hc,
    Polynomial.roots_C_mul p hc]

/-- The real roots of `p` sorted in nondecreasing (ascending) order $\lambda_1(p) \le \dots \le
\lambda_n(p)$, counted with multiplicity. -/
noncomputable def sortedRootsAsc (p : ℝ[X]) : List ℝ :=
  p.roots.sort (· ≤ ·)

@[simp]
lemma length_sortedRootsAsc (p : ℝ[X]) :
    (sortedRootsAsc p).length = p.roots.card :=
  Multiset.length_sort _

lemma length_sortedRootsAsc_of_splits {p : ℝ[X]} (hp : p.Splits) :
    (sortedRootsAsc p).length = p.natDegree := by
  rw [length_sortedRootsAsc, hp.natDegree_eq_card_roots]

lemma coe_sortedRootsAsc (p : ℝ[X]) :
    ((sortedRootsAsc p : Multiset ℝ)) = p.roots :=
  Multiset.sort_eq p.roots (· ≤ ·)

@[simp]
lemma mem_sortedRootsAsc {p : ℝ[X]} {r : ℝ} :
    r ∈ sortedRootsAsc p ↔ r ∈ p.roots :=
  Multiset.mem_sort _

@[simp]
lemma sortedRootsAsc_C_mul {c : ℝ} (hc : c ≠ 0) (p : ℝ[X]) :
    sortedRootsAsc (Polynomial.C c * p) = sortedRootsAsc p := by
  simp [sortedRootsAsc, Polynomial.roots_C_mul p hc]

lemma pairwise_le_sortedRootsAsc (p : ℝ[X]) :
    (sortedRootsAsc p).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort p.roots (· ≤ ·)

lemma sortedRootsAsc_monotone {p : ℝ[X]} {i j : ℕ}
    (hi : i < (sortedRootsAsc p).length) (hj : j < (sortedRootsAsc p).length) (hij : i ≤ j) :
    (sortedRootsAsc p)[i] ≤ (sortedRootsAsc p)[j] :=
  (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl)
    (List.pairwise_iff_getElem.mp (pairwise_le_sortedRootsAsc p) i j hi hj)

lemma nodup_sortedRootsAsc_iff (p : ℝ[X]) :
    (sortedRootsAsc p).Nodup ↔ p.roots.Nodup := by
  rw [← Multiset.coe_nodup, coe_sortedRootsAsc]

lemma sortedRootsAsc_strictMono_of_nodup {p : ℝ[X]} (hnd : p.roots.Nodup) {i j : ℕ}
    (hi : i < (sortedRootsAsc p).length) (hj : j < (sortedRootsAsc p).length) (hij : i < j) :
    (sortedRootsAsc p)[i] < (sortedRootsAsc p)[j] := by
  refine lt_of_le_of_ne (sortedRootsAsc_monotone hi hj hij.le) fun heq ↦ ?_
  have := (List.Nodup.getElem_inj_iff ((nodup_sortedRootsAsc_iff p).mpr hnd)).mp heq
  omega

/-- Reversing `sortedRootsAsc p` yields `p.sortedRootsDesc`. -/
lemma sortedRootsAsc_reverse_eq_sortedRootsDesc (p : ℝ[X]) :
    (sortedRootsAsc p).reverse = p.sortedRootsDesc := by
  have hperm : (sortedRootsAsc p).reverse.Perm p.sortedRootsDesc := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_reverse, coe_sortedRootsAsc,
      Polynomial.coe_sortedRootsDesc]
  have hp1 : (sortedRootsAsc p).reverse.Pairwise (· ≥ ·) :=
    List.pairwise_reverse.mpr ((pairwise_le_sortedRootsAsc p).imp fun h ↦ h)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) hp1
    (Polynomial.pairwise_ge_sortedRootsDesc p)

lemma sortedRootsDesc_getElem_eq_sortedRootsAsc (p : ℝ[X]) {k : ℕ}
    (hk : k < p.sortedRootsDesc.length) :
    p.sortedRootsDesc[k] =
      (sortedRootsAsc p)[(sortedRootsAsc p).length - 1 - k]'(by
        rw [Polynomial.length_sortedRootsDesc] at hk; rw [length_sortedRootsAsc]; omega) := by
  have hrev := sortedRootsAsc_reverse_eq_sortedRootsDesc p
  simp only [← hrev, List.getElem_reverse]

lemma sortedRootsAsc_getElem_eq_sortedRootsDesc (p : ℝ[X]) {k : ℕ}
    (hk : k < (sortedRootsAsc p).length) :
    (sortedRootsAsc p)[k] =
      p.sortedRootsDesc[p.sortedRootsDesc.length - 1 - k]'(by
        rw [length_sortedRootsAsc] at hk; rw [Polynomial.length_sortedRootsDesc]; omega) := by
  have hlen : p.sortedRootsDesc.length = (sortedRootsAsc p).length := by
    rw [Polynomial.length_sortedRootsDesc, length_sortedRootsAsc]
  have hk' : p.sortedRootsDesc.length - 1 - k < p.sortedRootsDesc.length := by omega
  rw [sortedRootsDesc_getElem_eq_sortedRootsAsc p hk']
  congr 1; omega

/-- If `l` is a nondecreasing list of real numbers whose multiset coercion equals `p.roots`,
then `sortedRootsAsc p = l`. -/
lemma sortedRootsAsc_eq_of_pairwise_le {p : ℝ[X]} {l : List ℝ}
    (hle : l.Pairwise (· ≤ ·)) (hcoe : (l : Multiset ℝ) = p.roots) :
    sortedRootsAsc p = l := by
  have hperm : (sortedRootsAsc p).Perm l := by
    rw [← Multiset.coe_eq_coe, coe_sortedRootsAsc, hcoe]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (pairwise_le_sortedRootsAsc p) hle

private lemma prod_X_sub_C_monic (l : List ℝ) :
    (l.map fun r ↦ Polynomial.X - Polynomial.C r).prod.Monic := by
  induction l with
  | nil => simp [Polynomial.monic_one]
  | cons r rs ih =>
    rw [List.map_cons, List.prod_cons]
    exact (Polynomial.monic_X_sub_C r).mul ih

private lemma prod_X_sub_C_splits (l : List ℝ) :
    (l.map fun r ↦ Polynomial.X - Polynomial.C r).prod.Splits := by
  induction l with
  | nil => simp [Polynomial.Splits.one]
  | cons r rs ih =>
    rw [List.map_cons, List.prod_cons]
    exact (Polynomial.Splits.X_sub_C r).mul ih

private lemma roots_prod_X_sub_C (l : List ℝ) :
    (l.map fun r ↦ Polynomial.X - Polynomial.C r).prod.roots = (l : Multiset ℝ) := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Polynomial.roots_multiset_prod_X_sub_C]

private lemma natDegree_prod_X_sub_C (l : List ℝ) :
    (l.map fun r ↦ Polynomial.X - Polynomial.C r).prod.natDegree = l.length := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.prod_cons,
      Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero (prod_X_sub_C_monic rs).ne_zero,
      Polynomial.natDegree_X_sub_C, ih, List.length_cons, Nat.add_comm]

private lemma prod_X_sub_C_comp_C_mul (l : List ℝ) (c : ℝ) (hc : c ≠ 0) :
    (l.map fun r ↦ Polynomial.X - Polynomial.C r).prod.comp (Polynomial.C c * Polynomial.X) =
      Polynomial.C (c ^ l.length) *
        ((l.map fun r ↦ c⁻¹ * r).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons, Polynomial.mul_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, ih, List.length_cons, pow_succ']
    have hlin : Polynomial.C c * Polynomial.X - Polynomial.C r =
        Polynomial.C c * (Polynomial.X - Polynomial.C (c⁻¹ * r)) := by
      rw [mul_sub, ← Polynomial.C_mul, mul_inv_cancel_left₀ hc]
    rw [hlin]
    simp only [Polynomial.C_mul]
    ring

private lemma comp_C_mul_X_splits {p : ℝ[X]} (hp : p.Splits) {c : ℝ} (hc : c ≠ 0) :
    (p.comp (Polynomial.C c * Polynomial.X)).Splits := by
  have hp_prod : p = Polynomial.C p.leadingCoeff *
      ((sortedRootsAsc p).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, coe_sortedRootsAsc]
    exact hp.eq_prod_roots
  rw [hp_prod, Polynomial.mul_comp, Polynomial.C_comp, prod_X_sub_C_comp_C_mul _ c hc]
  exact (Polynomial.Splits.C _).mul ((Polynomial.Splits.C _).mul (prod_X_sub_C_splits _))

private lemma comp_C_mul_X_ne_zero {p : ℝ[X]} (hp : p ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    p.comp (Polynomial.C c * Polynomial.X) ≠ 0 :=
  fun h0 ↦ hp ((Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hc)).mp h0)

/-- Scaling the variable by `c > 0` scales all sorted roots of a splitting polynomial by `c⁻¹`. -/
lemma sortedRootsAsc_comp_C_mul_pos {p : ℝ[X]} (hp : p.Splits) {c : ℝ} (hc : 0 < c) :
    sortedRootsAsc (p.comp (Polynomial.C c * Polynomial.X)) =
      (sortedRootsAsc p).map (fun r ↦ c⁻¹ * r) := by
  by_cases hp0 : p = 0
  · subst hp0; simp [sortedRootsAsc]
  · set q := p.comp (Polynomial.C c * Polynomial.X)
    have hq_eq : q = Polynomial.C (p.leadingCoeff * c ^ p.natDegree) *
        (((sortedRootsAsc p).map fun r ↦ c⁻¹ * r).map
          fun r ↦ Polynomial.X - Polynomial.C r).prod := by
      have hp_prod : p = Polynomial.C p.leadingCoeff *
          ((sortedRootsAsc p).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, coe_sortedRootsAsc]
        exact hp.eq_prod_roots
      calc
        q = (Polynomial.C p.leadingCoeff *
              ((sortedRootsAsc p).map fun r ↦ Polynomial.X - Polynomial.C r).prod).comp
                (Polynomial.C c * Polynomial.X) := by rw [← hp_prod]
        _ = Polynomial.C (p.leadingCoeff * c ^ p.natDegree) *
              (((sortedRootsAsc p).map fun r ↦ c⁻¹ * r).map
                fun r ↦ Polynomial.X - Polynomial.C r).prod := by
              rw [Polynomial.mul_comp, Polynomial.C_comp, prod_X_sub_C_comp_C_mul _ c hc.ne',
                length_sortedRootsAsc_of_splits hp, ← mul_assoc, ← Polynomial.C_mul]
    have hlc : p.leadingCoeff * c ^ p.natDegree ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) (pow_ne_zero _ hc.ne')
    have hq_roots : q.roots = ((sortedRootsAsc p).map (fun r ↦ c⁻¹ * r) : Multiset ℝ) := by
      rw [hq_eq, Polynomial.roots_C_mul _ hlc, roots_prod_X_sub_C]
    refine sortedRootsAsc_eq_of_pairwise_le ?_ hq_roots.symm
    exact List.pairwise_map.mpr ((pairwise_le_sortedRootsAsc p).imp fun h ↦
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc.le))

/-- Negating the variable `p(x) ↦ p(-x)` reverses and negates the ascending root list. -/
lemma sortedRootsAsc_comp_neg {p : ℝ[X]} (hp : p.Splits) :
    sortedRootsAsc (p.comp (-Polynomial.X)) = (sortedRootsAsc p).reverse.map Neg.neg := by
  by_cases hp0 : p = 0
  · subst hp0; simp [sortedRootsAsc]
  · set q := p.comp (-Polynomial.X)
    have hneg : (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
    have hq_eq : q = Polynomial.C (p.leadingCoeff * (-1 : ℝ) ^ p.natDegree) *
        (((sortedRootsAsc p).map Neg.neg).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
      have hp_prod : p = Polynomial.C p.leadingCoeff *
          ((sortedRootsAsc p).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, coe_sortedRootsAsc]
        exact hp.eq_prod_roots
      calc
        q = (Polynomial.C p.leadingCoeff *
              ((sortedRootsAsc p).map fun r ↦ Polynomial.X - Polynomial.C r).prod).comp
                (Polynomial.C (-1 : ℝ) * Polynomial.X) := by rw [← hneg, ← hp_prod]
        _ = Polynomial.C (p.leadingCoeff * (-1 : ℝ) ^ p.natDegree) *
              (((sortedRootsAsc p).map Neg.neg).map
                fun r ↦ Polynomial.X - Polynomial.C r).prod := by
              rw [Polynomial.mul_comp, Polynomial.C_comp,
                prod_X_sub_C_comp_C_mul _ (-1) (by norm_num),
                length_sortedRootsAsc_of_splits hp, ← mul_assoc, ← Polynomial.C_mul]
              congr 2; ext r; simp
    have hlc : p.leadingCoeff * (-1 : ℝ) ^ p.natDegree ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) (pow_ne_zero _ (by norm_num))
    have hq_roots : q.roots = (((sortedRootsAsc p).reverse.map Neg.neg) : Multiset ℝ) := by
      rw [hq_eq, Polynomial.roots_C_mul _ hlc, roots_prod_X_sub_C,
        ← Multiset.map_coe, ← Multiset.map_coe, Multiset.coe_reverse]
    refine sortedRootsAsc_eq_of_pairwise_le ?_ hq_roots.symm
    refine List.pairwise_map.mpr ?_
    exact (List.pairwise_reverse.mpr ((pairwise_le_sortedRootsAsc p).imp fun h ↦ h)).imp
      (fun h ↦ neg_le_neg h)

private lemma reflect_prod_X_sub_C (l : List ℝ) (hl : ∀ r ∈ l, r ≠ 0) :
    (l.map fun r ↦ Polynomial.X - Polynomial.C r).prod.reflect l.length =
      Polynomial.C ((l.map fun r ↦ -r).prod) *
        ((l.map Inv.inv).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    have hr : r ≠ 0 := hl r List.mem_cons_self
    have hrs : ∀ s ∈ rs, s ≠ 0 := fun s hs ↦ hl s (List.mem_cons_of_mem r hs)
    have hdeg1 : (Polynomial.X - Polynomial.C r : ℝ[X]).natDegree ≤ 1 := by simp
    have hdeg2 : (rs.map fun s ↦ Polynomial.X - Polynomial.C s).prod.natDegree ≤ rs.length :=
      (natDegree_prod_X_sub_C rs).le
    have hlin : (Polynomial.X - Polynomial.C r : ℝ[X]).reflect 1 =
        Polynomial.C (-r) * (Polynomial.X - Polynomial.C r⁻¹) := by
      have h1 : (Polynomial.X - Polynomial.C r : ℝ[X]).reflect 1 =
          Polynomial.C (-r) * Polynomial.X + 1 := by
        rw [Polynomial.reflect_sub, Polynomial.reflect_C, pow_one,
          show (Polynomial.X : ℝ[X]) = Polynomial.X ^ 1 by simp, Polynomial.reflect_monomial]
        simp [Polynomial.revAt_le]
        ring
      rw [h1, mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hr]
      simp [sub_eq_add_neg]
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm rs.length 1,
      Polynomial.reflect_mul _ _ hdeg1 hdeg2, hlin, ih hrs, List.map_cons, List.prod_cons,
      List.map_cons, List.map_cons, List.prod_cons, Polynomial.C_mul]
    ring

/-- Polynomial reflection `p.reflect n` on a nonzero splitting polynomial of degree `n` with all
roots of strict positive sign splits of degree `n` with ascending roots
`(sortedRootsAsc p).reverse.map Inv.inv`. -/
lemma splits_and_sortedRootsAsc_reflect_of_pos {p : ℝ[X]} (hp0 : p ≠ 0) (hp : p.Splits)
    {n : ℕ} (hdeg : p.natDegree = n) (hpos : ∀ r ∈ p.roots, 0 < r) :
    (p.reflect n) ≠ 0 ∧ (p.reflect n).Splits ∧ (p.reflect n).natDegree = n ∧
      sortedRootsAsc (p.reflect n) = (sortedRootsAsc p).reverse.map Inv.inv := by
  have hp_prod : p = Polynomial.C p.leadingCoeff *
      ((sortedRootsAsc p).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, coe_sortedRootsAsc]
    exact hp.eq_prod_roots
  have hlen : (sortedRootsAsc p).length = n := by
    rw [length_sortedRootsAsc_of_splits hp, hdeg]
  have hnz : ∀ r ∈ sortedRootsAsc p, r ≠ 0 := fun r hr ↦
    (hpos r (mem_sortedRootsAsc.mp hr)).ne'
  set c : ℝ := p.leadingCoeff * ((sortedRootsAsc p).map fun r ↦ -r).prod
  have hc : c ≠ 0 := by
    refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) ?_
    exact List.prod_ne_zero (fun hmem ↦ by
      rcases List.mem_map.mp hmem with ⟨r, hr, hnr⟩
      exact hnz r hr (neg_eq_zero.mp hnr))
  have href : p.reflect n = Polynomial.C c *
      (((sortedRootsAsc p).map Inv.inv).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    have hdeg_c : (Polynomial.C p.leadingCoeff : ℝ[X]).natDegree ≤ 0 := by simp
    have hdeg_p : ((sortedRootsAsc p).map fun r ↦ Polynomial.X - Polynomial.C r).prod.natDegree ≤
        (sortedRootsAsc p).length :=
      (natDegree_prod_X_sub_C (sortedRootsAsc p)).le
    have h0n : 0 + (sortedRootsAsc p).length = n := by omega
    conv_lhs => rw [hp_prod, ← h0n]
    rw [Polynomial.reflect_mul _ _ hdeg_c hdeg_p, Polynomial.reflect_C, pow_zero,
      mul_one, reflect_prod_X_sub_C _ hnz, ← mul_assoc, ← Polynomial.C_mul]
  have hprod_monic := prod_X_sub_C_monic ((sortedRootsAsc p).map Inv.inv)
  have hdeg_ref : (p.reflect n).natDegree = n := by
    rw [href, Polynomial.natDegree_C_mul hc, natDegree_prod_X_sub_C, List.length_map, hlen]
  have hsplits_ref : (p.reflect n).Splits := by
    rw [href]
    exact (Polynomial.Splits.C c).mul (prod_X_sub_C_splits _)
  have hroots_ref :
      (p.reflect n).roots = (((sortedRootsAsc p).reverse.map Inv.inv) : Multiset ℝ) := by
    rw [href, Polynomial.roots_C_mul _ hc, roots_prod_X_sub_C,
      ← Multiset.map_coe, ← Multiset.map_coe, Multiset.coe_reverse]
  refine ⟨fun h0 ↦ mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hprod_monic.ne_zero
    (href.symm.trans h0), hsplits_ref, hdeg_ref,
    sortedRootsAsc_eq_of_pairwise_le ?_ hroots_ref.symm⟩
  refine List.pairwise_map.mpr ?_
  have hrev_pw : (sortedRootsAsc p).reverse.Pairwise (· ≥ ·) :=
    List.pairwise_reverse.mpr ((pairwise_le_sortedRootsAsc p).imp fun h ↦ h)
  have hrev_pos : ∀ r ∈ (sortedRootsAsc p).reverse, 0 < r := fun r hr ↦
    hpos r (mem_sortedRootsAsc.mp (List.mem_reverse.mp hr))
  exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
    inv_anti₀ (hrev_pos _ (List.getElem_mem hj))
      (List.pairwise_iff_getElem.mp hrev_pw i j hi hj hij))

end AscendingRoots

/-! ### Partial order and interlacing relations (Notation 2.1, Definition 2.2, Remark 2.3) -/

section Interlacing

/-- The root partial order $p \ll r$ on $\mathbb{P}_n(\mathbb{R})$ (`Notation 2.1`): `p` and `r`
split over `ℝ` of the same degree and $\lambda_k(p) \le \lambda_k(r)$ for all $k$. -/
def RootLe (p r : ℝ[X]) : Prop :=
  p ≠ 0 ∧ r ≠ 0 ∧ p.Splits ∧ r.Splits ∧ p.natDegree = r.natDegree ∧
    ∀ (k : ℕ) (hp : k < (sortedRootsAsc p).length) (hr : k < (sortedRootsAsc r).length),
      (sortedRootsAsc p)[k] ≤ (sortedRootsAsc r)[k]

/-- Strict root order $p \ll_{\mathrm{strict}} r$: `p` and `r` split over `ℝ` of the same degree
and $\lambda_k(p) < \lambda_k(r)$ for all $k$. -/
def StrictRootLt (p r : ℝ[X]) : Prop :=
  p ≠ 0 ∧ r ≠ 0 ∧ p.Splits ∧ r.Splits ∧ p.natDegree = r.natDegree ∧
    ∀ (k : ℕ) (hp : k < (sortedRootsAsc p).length) (hr : k < (sortedRootsAsc r).length),
      (sortedRootsAsc p)[k] < (sortedRootsAsc r)[k]

lemma StrictRootLt.rootLe {p r : ℝ[X]} (h : StrictRootLt p r) : RootLe p r :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun k hp hr ↦ (h.2.2.2.2.2 k hp hr).le⟩

lemma rootLe_refl {p : ℝ[X]} (hp0 : p ≠ 0) (hp : p.Splits) : RootLe p p :=
  ⟨hp0, hp0, hp, hp, rfl, fun _ _ _ ↦ le_rfl⟩

private lemma length_sortedRootsAsc_eq_of_eq_deg {p q : ℝ[X]} (hp : p.Splits) (hq : q.Splits)
    (hdeg : p.natDegree = q.natDegree) :
    (sortedRootsAsc p).length = (sortedRootsAsc q).length := by
  rw [length_sortedRootsAsc_of_splits hp, length_sortedRootsAsc_of_splits hq, hdeg]

lemma RootLe.trans {p q r : ℝ[X]} (hpq : RootLe p q) (hqr : RootLe q r) : RootLe p r :=
  ⟨hpq.1, hqr.2.1, hpq.2.2.1, hqr.2.2.2.1, hpq.2.2.2.2.1.trans hqr.2.2.2.2.1, fun k hp hr ↦ by
    have hq : k < (sortedRootsAsc q).length :=
      length_sortedRootsAsc_eq_of_eq_deg hpq.2.2.1 hpq.2.2.2.1 hpq.2.2.2.2.1 ▸ hp
    exact (hpq.2.2.2.2.2 k hp hq).trans (hqr.2.2.2.2.2 k hq hr)⟩

lemma StrictRootLt.trans_rootLe {p q r : ℝ[X]} (hpq : StrictRootLt p q) (hqr : RootLe q r) :
    StrictRootLt p r :=
  ⟨hpq.1, hqr.2.1, hpq.2.2.1, hqr.2.2.2.1, hpq.2.2.2.2.1.trans hqr.2.2.2.2.1, fun k hp hr ↦ by
    have hq : k < (sortedRootsAsc q).length :=
      length_sortedRootsAsc_eq_of_eq_deg hpq.2.2.1 hpq.2.2.2.1 hpq.2.2.2.2.1 ▸ hp
    exact lt_of_lt_of_le (hpq.2.2.2.2.2 k hp hq) (hqr.2.2.2.2.2 k hq hr)⟩

lemma RootLe.trans_strictRootLt {p q r : ℝ[X]} (hpq : RootLe p q) (hqr : StrictRootLt q r) :
    StrictRootLt p r :=
  ⟨hpq.1, hqr.2.1, hpq.2.2.1, hqr.2.2.2.1, hpq.2.2.2.2.1.trans hqr.2.2.2.2.1, fun k hp hr ↦ by
    have hq : k < (sortedRootsAsc q).length :=
      length_sortedRootsAsc_eq_of_eq_deg hpq.2.2.1 hpq.2.2.2.1 hpq.2.2.2.2.1 ▸ hp
    exact lt_of_le_of_lt (hpq.2.2.2.2.2 k hp hq) (hqr.2.2.2.2.2 k hq hr)⟩

lemma rootLe_C_mul_left {c : ℝ} (hc : 0 < c) {p r : ℝ[X]} :
    RootLe (Polynomial.C c * p) r ↔ RootLe p r := by
  simp [RootLe, hc.ne', splits_C_mul_iff hc.ne', Polynomial.natDegree_C_mul hc.ne',
    sortedRootsAsc_C_mul hc.ne']

lemma rootLe_C_mul_right {c : ℝ} (hc : 0 < c) {p r : ℝ[X]} :
    RootLe p (Polynomial.C c * r) ↔ RootLe p r := by
  simp [RootLe, hc.ne', splits_C_mul_iff hc.ne', Polynomial.natDegree_C_mul hc.ne',
    sortedRootsAsc_C_mul hc.ne']

/-- Weak interlacing $p \preccurlyeq r$ (`Definition 2.2`, Eq. (2)--(3)): `p` and `r` split over
`ℝ`, $\deg r \in \{\deg p, \deg p - 1\}$, and $\lambda_k(p) \le \lambda_k(r) \le
\lambda_{k+1}(p)$. -/
def WeakInterlaces (p r : ℝ[X]) : Prop :=
  p ≠ 0 ∧ r ≠ 0 ∧ p.Splits ∧ r.Splits ∧
    (r.natDegree = p.natDegree ∨ r.natDegree + 1 = p.natDegree) ∧
    (∀ (k : ℕ) (hp : k < (sortedRootsAsc p).length) (hr : k < (sortedRootsAsc r).length),
      (sortedRootsAsc p)[k] ≤ (sortedRootsAsc r)[k]) ∧
    (∀ (k : ℕ) (hr : k < (sortedRootsAsc r).length) (hp : k + 1 < (sortedRootsAsc p).length),
      (sortedRootsAsc r)[k] ≤ (sortedRootsAsc p)[k + 1])

/-- Strict interlacing $p \prec r$ (`Definition 2.2`): `p` and `r` split over `ℝ`,
$\deg r \in \{\deg p, \deg p - 1\}$, and $\lambda_k(p) < \lambda_k(r) < \lambda_{k+1}(p)$. -/
def StrictInterlaces (p r : ℝ[X]) : Prop :=
  p ≠ 0 ∧ r ≠ 0 ∧ p.Splits ∧ r.Splits ∧
    (r.natDegree = p.natDegree ∨ r.natDegree + 1 = p.natDegree) ∧
    (∀ (k : ℕ) (hp : k < (sortedRootsAsc p).length) (hr : k < (sortedRootsAsc r).length),
      (sortedRootsAsc p)[k] < (sortedRootsAsc r)[k]) ∧
    (∀ (k : ℕ) (hr : k < (sortedRootsAsc r).length) (hp : k + 1 < (sortedRootsAsc p).length),
      (sortedRootsAsc r)[k] < (sortedRootsAsc p)[k + 1])

lemma StrictInterlaces.weakInterlaces {p r : ℝ[X]} (h : StrictInterlaces p r) :
    WeakInterlaces p r :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun k hp hr ↦ (h.2.2.2.2.2.1 k hp hr).le,
    fun k hr hp ↦ (h.2.2.2.2.2.2 k hr hp).le⟩

lemma StrictInterlaces.ne_zero_left {p r : ℝ[X]} (h : StrictInterlaces p r) : p ≠ 0 := h.1
lemma StrictInterlaces.ne_zero_right {p r : ℝ[X]} (h : StrictInterlaces p r) : r ≠ 0 := h.2.1
lemma StrictInterlaces.splits_left {p r : ℝ[X]} (h : StrictInterlaces p r) : p.Splits := h.2.2.1
lemma StrictInterlaces.splits_right {p r : ℝ[X]} (h : StrictInterlaces p r) : r.Splits := h.2.2.2.1

lemma StrictInterlaces.C_mul_left {c : ℝ} (hc : c ≠ 0) {p r : ℝ[X]}
    (h : StrictInterlaces p r) : StrictInterlaces (Polynomial.C c * p) r := by
  rcases h with ⟨hp0, hr0, hp, hr, hdeg, h1, h2⟩
  refine ⟨mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hp0, hr0,
    (splits_C_mul_iff hc).mpr hp, hr, ?_, ?_, ?_⟩
  · rwa [Polynomial.natDegree_C_mul hc]
  · intro k hkp hkr; simp only [sortedRootsAsc_C_mul hc] at hkp ⊢; exact h1 k hkp hkr
  · intro k hkr hkp; simp only [sortedRootsAsc_C_mul hc] at hkp ⊢; exact h2 k hkr hkp

lemma StrictInterlaces.C_mul_right {c : ℝ} (hc : c ≠ 0) {p r : ℝ[X]}
    (h : StrictInterlaces p r) : StrictInterlaces p (Polynomial.C c * r) := by
  rcases h with ⟨hp0, hr0, hp, hr, hdeg, h1, h2⟩
  refine ⟨hp0, mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hr0, hp,
    (splits_C_mul_iff hc).mpr hr, ?_, ?_, ?_⟩
  · rwa [Polynomial.natDegree_C_mul hc]
  · intro k hkp hkr; simp only [sortedRootsAsc_C_mul hc] at hkr ⊢; exact h1 k hkp hkr
  · intro k hkr hkp; simp only [sortedRootsAsc_C_mul hc] at hkr ⊢; exact h2 k hkr hkp

lemma WeakInterlaces.C_mul_left {c : ℝ} (hc : c ≠ 0) {p r : ℝ[X]}
    (h : WeakInterlaces p r) : WeakInterlaces (Polynomial.C c * p) r := by
  rcases h with ⟨hp0, hr0, hp, hr, hdeg, h1, h2⟩
  refine ⟨mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hp0, hr0,
    (splits_C_mul_iff hc).mpr hp, hr, ?_, ?_, ?_⟩
  · rwa [Polynomial.natDegree_C_mul hc]
  · intro k hkp hkr; simp only [sortedRootsAsc_C_mul hc] at hkp ⊢; exact h1 k hkp hkr
  · intro k hkr hkp; simp only [sortedRootsAsc_C_mul hc] at hkp ⊢; exact h2 k hkr hkp

lemma WeakInterlaces.C_mul_right {c : ℝ} (hc : c ≠ 0) {p r : ℝ[X]}
    (h : WeakInterlaces p r) : WeakInterlaces p (Polynomial.C c * r) := by
  rcases h with ⟨hp0, hr0, hp, hr, hdeg, h1, h2⟩
  refine ⟨hp0, mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hr0, hp,
    (splits_C_mul_iff hc).mpr hr, ?_, ?_, ?_⟩
  · rwa [Polynomial.natDegree_C_mul hc]
  · intro k hkp hkr; simp only [sortedRootsAsc_C_mul hc] at hkr ⊢; exact h1 k hkp hkr
  · intro k hkr hkp; simp only [sortedRootsAsc_C_mul hc] at hkr ⊢; exact h2 k hkr hkp

/-- Strict interlacing implies simple roots on both sides. -/
lemma StrictInterlaces.nodup_left {p r : ℝ[X]} (h : StrictInterlaces p r) : p.roots.Nodup := by
  rw [← nodup_sortedRootsAsc_iff]
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
  have hlen_p := length_sortedRootsAsc_of_splits h.splits_left
  have hlen_r := length_sortedRootsAsc_of_splits h.splits_right
  have hr_i : i < (sortedRootsAsc r).length := by rcases h.2.2.2.2.1 with hd | hd <;> omega
  have hp_i1 : i + 1 < (sortedRootsAsc p).length := by omega
  have hlt1 : (sortedRootsAsc p)[i] < (sortedRootsAsc p)[i + 1] :=
    (h.2.2.2.2.2.1 i hi hr_i).trans (h.2.2.2.2.2.2 i hr_i hp_i1)
  exact (lt_of_lt_of_le hlt1 (sortedRootsAsc_monotone hp_i1 hj (by omega))).ne

lemma StrictInterlaces.nodup_right {p r : ℝ[X]} (h : StrictInterlaces p r) : r.roots.Nodup := by
  rw [← nodup_sortedRootsAsc_iff]
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
  have hlen_p := length_sortedRootsAsc_of_splits h.splits_left
  have hlen_r := length_sortedRootsAsc_of_splits h.splits_right
  have hp_i1 : i + 1 < (sortedRootsAsc p).length := by rcases h.2.2.2.2.1 with hd | hd <;> omega
  have hr_i1 : i + 1 < (sortedRootsAsc r).length := by omega
  have hlt1 : (sortedRootsAsc r)[i] < (sortedRootsAsc r)[i + 1] :=
    (h.2.2.2.2.2.2 i hi hp_i1).trans (h.2.2.2.2.2.1 (i + 1) hp_i1 hr_i1)
  exact (lt_of_lt_of_le hlt1 (sortedRootsAsc_monotone hr_i1 hj (by omega))).ne

/-- Bridge from `Polynomial.BrandenInterlaces` (with strict sign alternation) to `StrictInterlaces`
in the equal-degree case `r.natDegree = p.natDegree`. -/
lemma strictInterlaces_of_brandenInterlaces_eq {p r : ℝ[X]} (hp0 : p ≠ 0) (hr0 : r ≠ 0)
    (hbr : p.BrandenInterlaces r) (hdeg : r.natDegree = p.natDegree)
    (hcop : IsCoprime p r) : StrictInterlaces p r := by
  rcases hbr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hp, hr, hint⟩
  · exact (hp0 rfl).elim
  · exact (hr0 rfl).elim
  · have hstr := hint.strict_lt_of_isCoprime hp0 hr0 hcop
    have hlp := length_sortedRootsAsc_of_splits hp.splits
    have hlr := length_sortedRootsAsc_of_splits hr.splits
    have hdp := Polynomial.length_sortedRootsDesc_of_splits hp.splits
    have hdr := Polynomial.length_sortedRootsDesc_of_splits hr.splits
    refine ⟨hp0, hr0, hp.splits, hr.splits, Or.inl hdeg, fun k hkp hkr ↦ ?_, fun k hkr hkp ↦ ?_⟩
    · rw [sortedRootsAsc_getElem_eq_sortedRootsDesc p hkp,
        sortedRootsAsc_getElem_eq_sortedRootsDesc r hkr]
      have hidx : p.sortedRootsDesc.length - 1 - k = r.sortedRootsDesc.length - 1 - k := by omega
      simp only [hidx]
      exact hstr.1 _ (by omega) (by omega)
    · rw [sortedRootsAsc_getElem_eq_sortedRootsDesc r hkr,
        sortedRootsAsc_getElem_eq_sortedRootsDesc p hkp]
      set i := r.sortedRootsDesc.length - 1 - k - 1
      have h1 : r.sortedRootsDesc[r.sortedRootsDesc.length - 1 - k]'(by omega) =
          r.sortedRootsDesc[i + 1]'(by omega) := by congr 1; omega
      have h2 : p.sortedRootsDesc[p.sortedRootsDesc.length - 1 - (k + 1)]'(by omega) =
          p.sortedRootsDesc[i]'(by omega) := by congr 1; omega
      rw [h1, h2]
      exact hstr.2 i (by omega) (by omega)

/-- Bridge from `Polynomial.BrandenInterlaces` (with strict sign alternation) to `StrictInterlaces`
in the degree-drop case `r.natDegree + 1 = p.natDegree`. -/
lemma strictInterlaces_of_brandenInterlaces_succ {p r : ℝ[X]} (hp0 : p ≠ 0) (hr0 : r ≠ 0)
    (hbr : r.BrandenInterlaces p) (hdeg : r.natDegree + 1 = p.natDegree)
    (hcop : IsCoprime r p) : StrictInterlaces p r := by
  rcases hbr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hr, hp, hint⟩
  · exact (hr0 rfl).elim
  · exact (hp0 rfl).elim
  · have hstr := hint.strict_lt_of_isCoprime hr0 hp0 hcop
    have hlp := length_sortedRootsAsc_of_splits hp.splits
    have hlr := length_sortedRootsAsc_of_splits hr.splits
    have hdp := Polynomial.length_sortedRootsDesc_of_splits hp.splits
    have hdr := Polynomial.length_sortedRootsDesc_of_splits hr.splits
    refine ⟨hp0, hr0, hp.splits, hr.splits, Or.inr hdeg, fun k hkp hkr ↦ ?_, fun k hkr hkp ↦ ?_⟩
    · rw [sortedRootsAsc_getElem_eq_sortedRootsDesc p hkp,
        sortedRootsAsc_getElem_eq_sortedRootsDesc r hkr]
      have hidx : p.sortedRootsDesc.length - 1 - k =
          (r.sortedRootsDesc.length - 1 - k) + 1 := by omega
      simp only [hidx]
      exact hstr.2 _ (by omega) (by omega)
    · rw [sortedRootsAsc_getElem_eq_sortedRootsDesc r hkr,
        sortedRootsAsc_getElem_eq_sortedRootsDesc p hkp]
      have hidx : p.sortedRootsDesc.length - 1 - (k + 1) = r.sortedRootsDesc.length - 1 - k := by
        omega
      simp only [hidx]
      exact hstr.1 _ (by omega) (by omega)

/-- Equal-degree strict interlacing implies `RootLe` (`Remark 2.3`, Eq. (4)). -/
lemma StrictInterlaces.rootLe {p r : ℝ[X]} (h : StrictInterlaces p r)
    (hdeg : r.natDegree = p.natDegree) : RootLe p r :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hdeg.symm, fun k hp hr ↦ (h.2.2.2.2.2.1 k hp hr).le⟩

/-- Equal-degree strict interlacing implies `StrictRootLt`. -/
lemma StrictInterlaces.strictRootLt {p r : ℝ[X]} (h : StrictInterlaces p r)
    (hdeg : r.natDegree = p.natDegree) : StrictRootLt p r :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hdeg.symm, h.2.2.2.2.2.1⟩

/-- Equal-degree weak interlacing implies `RootLe`. -/
lemma WeakInterlaces.rootLe {p r : ℝ[X]} (h : WeakInterlaces p r)
    (hdeg : r.natDegree = p.natDegree) : RootLe p r :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hdeg.symm, h.2.2.2.2.2.1⟩

/-- **Remark 2.3 (common interlacer on the right)**: if `p, r` have the same degree, satisfy
$p \ll_{\mathrm{strict}} r$, and share a common interlacer $s$ with $p \prec s$ and $r \prec s$,
then $p \prec r$. -/
lemma strictInterlaces_of_common_interlacer_right {p r s : ℝ[X]}
    (hlt : StrictRootLt p r) (hps : StrictInterlaces p s) (hrs : StrictInterlaces r s) :
    StrictInterlaces p r := by
  refine ⟨hlt.1, hlt.2.1, hlt.2.2.1, hlt.2.2.2.1, Or.inl hlt.2.2.2.2.1.symm,
    hlt.2.2.2.2.2, fun k hkr hkp ↦ ?_⟩
  have hlen_p := length_sortedRootsAsc_of_splits hlt.2.2.1
  have hlen_r := length_sortedRootsAsc_of_splits hlt.2.2.2.1
  have hlen_s := length_sortedRootsAsc_of_splits hps.splits_right
  have hks : k < (sortedRootsAsc s).length := by rcases hps.2.2.2.2.1 with hd | hd <;> omega
  exact (hrs.2.2.2.2.2.1 k hkr hks).trans (hps.2.2.2.2.2.2 k hks hkp)

/-- **Remark 2.3 (common interlacer on the left)**: if `p, r` have the same degree, satisfy
$p \ll_{\mathrm{strict}} r$, and share a common interlacer $s$ with $s \prec p$ and $s \prec r$,
then $p \prec r$. -/
lemma strictInterlaces_of_common_interlacer_left {p r s : ℝ[X]}
    (hlt : StrictRootLt p r) (hsp : StrictInterlaces s p) (hsr : StrictInterlaces s r) :
    StrictInterlaces p r := by
  refine ⟨hlt.1, hlt.2.1, hlt.2.2.1, hlt.2.2.2.1, Or.inl hlt.2.2.2.2.1.symm,
    hlt.2.2.2.2.2, fun k hkr hkp ↦ ?_⟩
  have hlen_p := length_sortedRootsAsc_of_splits hlt.2.2.1
  have hlen_r := length_sortedRootsAsc_of_splits hlt.2.2.2.1
  have hlen_s := length_sortedRootsAsc_of_splits hsp.splits_left
  have hk1_s : k + 1 < (sortedRootsAsc s).length := by rcases hsp.2.2.2.2.1 with hd | hd <;> omega
  exact (hsr.2.2.2.2.2.2 k hkr hk1_s).trans (hsp.2.2.2.2.2.1 (k + 1) hk1_s hkp)

/-- Weak common-interlacer criterion on the right. -/
lemma weakInterlaces_of_common_interlacer_right {p r s : ℝ[X]}
    (hle : RootLe p r) (hps : WeakInterlaces p s) (hrs : WeakInterlaces r s) :
    WeakInterlaces p r := by
  refine ⟨hle.1, hle.2.1, hle.2.2.1, hle.2.2.2.1, Or.inl hle.2.2.2.2.1.symm,
    hle.2.2.2.2.2, fun k hkr hkp ↦ ?_⟩
  have hlen_p := length_sortedRootsAsc_of_splits hle.2.2.1
  have hlen_r := length_sortedRootsAsc_of_splits hle.2.2.2.1
  have hlen_s := length_sortedRootsAsc_of_splits hps.2.2.2.1
  have hks : k < (sortedRootsAsc s).length := by rcases hps.2.2.2.2.1 with hd | hd <;> omega
  exact (hrs.2.2.2.2.2.1 k hkr hks).trans (hps.2.2.2.2.2.2 k hks hkp)

/-- Weak common-interlacer criterion on the left. -/
lemma weakInterlaces_of_common_interlacer_left {p r s : ℝ[X]}
    (hle : RootLe p r) (hsp : WeakInterlaces s p) (hsr : WeakInterlaces s r) :
    WeakInterlaces p r := by
  refine ⟨hle.1, hle.2.1, hle.2.2.1, hle.2.2.2.1, Or.inl hle.2.2.2.2.1.symm,
    hle.2.2.2.2.2, fun k hkr hkp ↦ ?_⟩
  have hlen_p := length_sortedRootsAsc_of_splits hle.2.2.1
  have hlen_r := length_sortedRootsAsc_of_splits hle.2.2.2.1
  have hlen_s := length_sortedRootsAsc_of_splits hsp.2.2.1
  have hk1_s : k + 1 < (sortedRootsAsc s).length := by rcases hsp.2.2.2.2.1 with hd | hd <;> omega
  exact (hsr.2.2.2.2.2.2 k hkr hk1_s).trans (hsp.2.2.2.2.2.1 (k + 1) hk1_s hkp)

/-- Scaling the variable by `c > 0` preserves strict interlacing. -/
lemma strictInterlaces_comp_C_mul_pos {p r : ℝ[X]} (h : StrictInterlaces p r)
    {c : ℝ} (hc : 0 < c) :
    StrictInterlaces (p.comp (Polynomial.C c * Polynomial.X))
      (r.comp (Polynomial.C c * Polynomial.X)) := by
  have hp_c := comp_C_mul_X_ne_zero h.1 hc.ne'
  have hr_c := comp_C_mul_X_ne_zero h.2.1 hc.ne'
  have hp_sp := comp_C_mul_X_splits h.splits_left hc.ne'
  have hr_sp := comp_C_mul_X_splits h.splits_right hc.ne'
  have hsp_sort := sortedRootsAsc_comp_C_mul_pos h.splits_left hc
  have hsr_sort := sortedRootsAsc_comp_C_mul_pos h.splits_right hc
  have hdeg_p : (p.comp (Polynomial.C c * Polynomial.X)).natDegree = p.natDegree := by
    rw [← length_sortedRootsAsc_of_splits hp_sp, hsp_sort, List.length_map,
      length_sortedRootsAsc_of_splits h.splits_left]
  have hdeg_r : (r.comp (Polynomial.C c * Polynomial.X)).natDegree = r.natDegree := by
    rw [← length_sortedRootsAsc_of_splits hr_sp, hsr_sort, List.length_map,
      length_sortedRootsAsc_of_splits h.splits_right]
  refine ⟨hp_c, hr_c, hp_sp, hr_sp, by rw [hdeg_p, hdeg_r]; exact h.2.2.2.2.1, ?_, ?_⟩
  · intro k hkp hkr
    simp only [hsp_sort, hsr_sort, List.getElem_map]
    simp only [hsp_sort, hsr_sort, List.length_map] at hkp hkr
    exact mul_lt_mul_of_pos_left (h.2.2.2.2.2.1 k hkp hkr) (inv_pos.mpr hc)
  · intro k hkr hkp
    simp only [hsp_sort, hsr_sort, List.getElem_map]
    simp only [hsp_sort, hsr_sort, List.length_map] at hkp hkr
    exact mul_lt_mul_of_pos_left (h.2.2.2.2.2.2 k hkr hkp) (inv_pos.mpr hc)

/-- Equal-degree strict interlacing on positive-rooted polynomials reverses under reflection
`p ↦ p.reflect n` (and likewise for weak interlacing). -/
lemma strictInterlaces_reflect_of_pos {p r : ℝ[X]} {n : ℕ}
    (hp_deg : p.natDegree = n) (hr_deg : r.natDegree = n)
    (hp_pos : ∀ z ∈ p.roots, 0 < z) (hr_pos : ∀ z ∈ r.roots, 0 < z)
    (h : StrictInterlaces p r) :
    StrictInterlaces (r.reflect n) (p.reflect n) := by
  have hp_ref := splits_and_sortedRootsAsc_reflect_of_pos h.1 h.splits_left hp_deg hp_pos
  have hr_ref := splits_and_sortedRootsAsc_reflect_of_pos h.2.1 h.splits_right hr_deg hr_pos
  have hlp : (sortedRootsAsc p).length = n := by
    rw [length_sortedRootsAsc_of_splits h.splits_left, hp_deg]
  have hlr : (sortedRootsAsc r).length = n := by
    rw [length_sortedRootsAsc_of_splits h.splits_right, hr_deg]
  refine ⟨hr_ref.1, hp_ref.1, hr_ref.2.1, hp_ref.2.1, Or.inl (by omega), fun k hkr hkp ↦ ?_,
    fun k hkp hkr ↦ ?_⟩
  · simp only [hr_ref.2.2.2, hp_ref.2.2.2, List.getElem_map, List.getElem_reverse]
    simp only [hr_ref.2.2.2, hp_ref.2.2.2, List.length_map, List.length_reverse] at hkr hkp
    have hlt := h.2.2.2.2.2.1 (n - 1 - k) (by omega) (by omega)
    have h1 : (sortedRootsAsc p)[(sortedRootsAsc p).length - 1 - k]'(by omega) =
        (sortedRootsAsc p)[n - 1 - k]'(by omega) := by congr 1; omega
    have h2 : (sortedRootsAsc r)[(sortedRootsAsc r).length - 1 - k]'(by omega) =
        (sortedRootsAsc r)[n - 1 - k]'(by omega) := by congr 1; omega
    rw [h1, h2]
    exact inv_strictAnti₀ (hp_pos _ (mem_sortedRootsAsc.mp (List.getElem_mem _))) hlt
  · simp only [hp_ref.2.2.2, hr_ref.2.2.2, List.getElem_map, List.getElem_reverse]
    simp only [hp_ref.2.2.2, hr_ref.2.2.2, List.length_map, List.length_reverse] at hkp hkr
    have hlt := h.2.2.2.2.2.2 (n - 2 - k) (by omega) (by omega)
    have h1 : (sortedRootsAsc r)[(sortedRootsAsc r).length - 1 - (k + 1)]'(by omega) =
        (sortedRootsAsc r)[n - 2 - k]'(by omega) := by congr 1; omega
    have h2 : (sortedRootsAsc p)[(sortedRootsAsc p).length - 1 - k]'(by omega) =
        (sortedRootsAsc p)[n - 2 - k + 1]'(by omega) := by congr 1; omega
    rw [h1, h2]
    exact inv_strictAnti₀ (hr_pos _ (mem_sortedRootsAsc.mp (List.getElem_mem _))) hlt

end Interlacing

/-! ### Logarithmic mesh and polynomial classes $\mathbb{P}_n^q(K)$, $\overline{\mathbb{P}_n^q}(K)$
(Definition 2.4, Eq. (5)) -/

section LogMeshDef

/-- Auxiliary logarithmic mesh on a positive-rooted polynomial:
$\max_{0 \le j \le n - 2} \lambda_j(p) / \lambda_{j+1}(p)$ (returning `0` when $\deg p \le 1$). -/
noncomputable def logMeshPos (p : ℝ[X]) : ℝ :=
  ((List.range ((sortedRootsAsc p).length - 1)).map
    fun j ↦ (sortedRootsAsc p).getD j 0 / (sortedRootsAsc p).getD (j + 1) 1).foldr max 0

/-- The **logarithmic mesh** $\mathrm{lmesh} p$ of a polynomial `p` (`Definition 2.4`):
for positive-rooted polynomials, $\max_{1 \le j \le n - 1} \lambda_j(p) / \lambda_{j+1}(p)$; for
negative-rooted polynomials, $\mathrm{lmesh}(p(-X))$. -/
noncomputable def logMesh (p : ℝ[X]) : ℝ :=
  if ∀ r ∈ p.roots, 0 < r then logMeshPos p else logMeshPos (p.comp (-Polynomial.X))

/-- The open logarithmic-mesh class
$\mathbb{P}_n^q(K) = \{p \in \mathbb{P}_n(K) : \mathrm{lmesh} p < q\}$ (`Definition 2.4`). -/
def InLogMeshClass (q : ℝ) (K : Set ℝ) (n : ℕ) (p : ℝ[X]) : Prop :=
  HasAllRootsIn K n p ∧ logMesh p < q

/-- The closed logarithmic-mesh class
$\overline{\mathbb{P}_n^q}(K) = \{p \in \mathbb{P}_n(K) : \mathrm{lmesh} p \le q\}$
(`Definition 2.4`). -/
def InClosedLogMeshClass (q : ℝ) (K : Set ℝ) (n : ℕ) (p : ℝ[X]) : Prop :=
  HasAllRootsIn K n p ∧ logMesh p ≤ q

private lemma foldr_max_lt_iff {l : List ℝ} {b : ℝ} (hb : 0 < b) :
    l.foldr max 0 < b ↔ ∀ x ∈ l, x < b := by
  induction l with
  | nil => simp [hb]
  | cons a as ih =>
    simp only [List.foldr_cons, max_lt_iff, List.mem_cons, forall_eq_or_imp, ih]

private lemma foldr_max_le_iff {l : List ℝ} {b : ℝ} (hb : 0 ≤ b) :
    l.foldr max 0 ≤ b ↔ ∀ x ∈ l, x ≤ b := by
  induction l with
  | nil => simp [hb]
  | cons a as ih =>
    simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

lemma logMesh_eq_logMeshPos_of_pos {p : ℝ[X]} (hpos : ∀ r ∈ p.roots, 0 < r) :
    logMesh p = logMeshPos p :=
  ite_eq_left_iff.mpr fun h ↦ (h hpos).elim

lemma logMesh_eq_logMeshPos_neg_of_neg {p : ℝ[X]} (hdeg : 1 ≤ p.natDegree) (hp : p.Splits)
    (hneg : ∀ r ∈ p.roots, r < 0) :
    logMesh p = logMeshPos (p.comp (-Polynomial.X)) := by
  refine ite_eq_right_iff.mpr fun hpos ↦ ?_
  have hcard : 0 < p.roots.card := by rw [← hp.natDegree_eq_card_roots]; omega
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  linarith [hpos r hr, hneg r hr]

/-- Characterization of $\mathbb{P}_n^q(K)$ for $K \subseteq (0, \infty)$ and $0 < q$:
`p` has all `n` roots in `K` and $\lambda_j(p) < q \lambda_{j+1}(p)$ for all $j + 1 < n$. -/
theorem inLogMeshClass_Ioi_iff_pairwise {q : ℝ} (hq : 0 < q) {K : Set ℝ}
    (hK : K ⊆ Set.Ioi 0) {n : ℕ} {p : ℝ[X]} :
    InLogMeshClass q K n p ↔
      HasAllRootsIn K n p ∧
        ∀ (j : ℕ) (hj : j + 1 < (sortedRootsAsc p).length),
          (sortedRootsAsc p)[j] < q * (sortedRootsAsc p)[j + 1] := by
  refine ⟨fun ⟨hp, hmesh⟩ ↦ ⟨hp, fun j hj ↦ ?_⟩, fun ⟨hp, hpair⟩ ↦ ⟨hp, ?_⟩⟩
  · have hpos : ∀ r ∈ p.roots, 0 < r := fun r hr ↦ hK (hp.root_mem hr)
    rw [logMesh_eq_logMeshPos_of_pos hpos, logMeshPos, foldr_max_lt_iff hq] at hmesh
    have hj0 : j < (sortedRootsAsc p).length := by omega
    have hmem : (sortedRootsAsc p).getD j 0 / (sortedRootsAsc p).getD (j + 1) 1 ∈
        (List.range ((sortedRootsAsc p).length - 1)).map
          (fun i ↦ (sortedRootsAsc p).getD i 0 / (sortedRootsAsc p).getD (i + 1) 1) :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
    have hdiv := hmesh _ hmem
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hdiv
    have hr1 : 0 < (sortedRootsAsc p)[j + 1] :=
      hpos _ (mem_sortedRootsAsc.mp (List.getElem_mem hj))
    exact (div_lt_iff₀ hr1).mp hdiv
  · have hpos : ∀ r ∈ p.roots, 0 < r := fun r hr ↦ hK (hp.root_mem hr)
    rw [logMesh_eq_logMeshPos_of_pos hpos, logMeshPos, foldr_max_lt_iff hq]
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hj' : j + 1 < (sortedRootsAsc p).length := by
      have := List.mem_range.mp hj; omega
    have hj0 : j < (sortedRootsAsc p).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    have hr1 : 0 < (sortedRootsAsc p)[j + 1] :=
      hpos _ (mem_sortedRootsAsc.mp (List.getElem_mem hj'))
    exact (div_lt_iff₀ hr1).mpr (hpair j hj')

/-- Characterization of $\overline{\mathbb{P}_n^q}(K)$ for $K \subseteq (0, \infty)$ and $0 \le q$:
`p` has all `n` roots in `K` and $\lambda_j(p) \le q \lambda_{j+1}(p)$ for all $j + 1 < n$. -/
theorem inClosedLogMeshClass_Ioi_iff_pairwise {q : ℝ} (hq : 0 ≤ q) {K : Set ℝ}
    (hK : K ⊆ Set.Ioi 0) {n : ℕ} {p : ℝ[X]} :
    InClosedLogMeshClass q K n p ↔
      HasAllRootsIn K n p ∧
        ∀ (j : ℕ) (hj : j + 1 < (sortedRootsAsc p).length),
          (sortedRootsAsc p)[j] ≤ q * (sortedRootsAsc p)[j + 1] := by
  refine ⟨fun ⟨hp, hmesh⟩ ↦ ⟨hp, fun j hj ↦ ?_⟩, fun ⟨hp, hpair⟩ ↦ ⟨hp, ?_⟩⟩
  · have hpos : ∀ r ∈ p.roots, 0 < r := fun r hr ↦ hK (hp.root_mem hr)
    rw [logMesh_eq_logMeshPos_of_pos hpos, logMeshPos, foldr_max_le_iff hq] at hmesh
    have hj0 : j < (sortedRootsAsc p).length := by omega
    have hmem : (sortedRootsAsc p).getD j 0 / (sortedRootsAsc p).getD (j + 1) 1 ∈
        (List.range ((sortedRootsAsc p).length - 1)).map
          (fun i ↦ (sortedRootsAsc p).getD i 0 / (sortedRootsAsc p).getD (i + 1) 1) :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
    have hdiv := hmesh _ hmem
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hdiv
    have hr1 : 0 < (sortedRootsAsc p)[j + 1] :=
      hpos _ (mem_sortedRootsAsc.mp (List.getElem_mem hj))
    exact (div_le_iff₀ hr1).mp hdiv
  · have hpos : ∀ r ∈ p.roots, 0 < r := fun r hr ↦ hK (hp.root_mem hr)
    rw [logMesh_eq_logMeshPos_of_pos hpos, logMeshPos, foldr_max_le_iff hq]
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hj' : j + 1 < (sortedRootsAsc p).length := by
      have := List.mem_range.mp hj; omega
    have hj0 : j < (sortedRootsAsc p).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    have hr1 : 0 < (sortedRootsAsc p)[j + 1] :=
      hpos _ (mem_sortedRootsAsc.mp (List.getElem_mem hj'))
    exact (div_le_iff₀ hr1).mpr (hpair j hj')

lemma InLogMeshClass.inClosedLogMeshClass {q : ℝ} {K : Set ℝ} {n : ℕ} {p : ℝ[X]}
    (hp : InLogMeshClass q K n p) : InClosedLogMeshClass q K n p :=
  ⟨hp.1, hp.2.le⟩

lemma InLogMeshClass.mono_q {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) {K : Set ℝ} {n : ℕ} {p : ℝ[X]}
    (hp : InLogMeshClass q₁ K n p) : InLogMeshClass q₂ K n p :=
  ⟨hp.1, lt_of_lt_of_le hp.2 hq⟩

lemma InClosedLogMeshClass.mono_q {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) {K : Set ℝ} {n : ℕ} {p : ℝ[X]}
    (hp : InClosedLogMeshClass q₁ K n p) : InClosedLogMeshClass q₂ K n p :=
  ⟨hp.1, hp.2.trans hq⟩

lemma InLogMeshClass.mono_set {q : ℝ} {K₁ K₂ : Set ℝ} (hsub : K₁ ⊆ K₂) {n : ℕ} {p : ℝ[X]}
    (hp : InLogMeshClass q K₁ n p) : InLogMeshClass q K₂ n p :=
  ⟨hp.1.mono hsub, hp.2⟩

lemma InClosedLogMeshClass.mono_set {q : ℝ} {K₁ K₂ : Set ℝ} (hsub : K₁ ⊆ K₂) {n : ℕ} {p : ℝ[X]}
    (hp : InClosedLogMeshClass q K₁ n p) : InClosedLogMeshClass q K₂ n p :=
  ⟨hp.1.mono hsub, hp.2⟩

lemma logMesh_C_mul {c : ℝ} (hc : c ≠ 0) (p : ℝ[X]) :
    logMesh (Polynomial.C c * p) = logMesh p := by
  have hcomp : (Polynomial.C c * p).comp (-Polynomial.X) =
      Polynomial.C c * p.comp (-Polynomial.X) := by
    rw [Polynomial.mul_comp, Polynomial.C_comp]
  simp only [logMesh, logMeshPos, hcomp, Polynomial.roots_C_mul _ hc, sortedRootsAsc_C_mul hc]

lemma inLogMeshClass_C_mul {q : ℝ} {K : Set ℝ} {n : ℕ} {p : ℝ[X]} {c : ℝ} (hc : c ≠ 0) :
    InLogMeshClass q K n (Polynomial.C c * p) ↔ InLogMeshClass q K n p := by
  rw [InLogMeshClass, InLogMeshClass, hasAllRootsIn_C_mul hc, logMesh_C_mul hc]

lemma inClosedLogMeshClass_C_mul {q : ℝ} {K : Set ℝ} {n : ℕ} {p : ℝ[X]} {c : ℝ} (hc : c ≠ 0) :
    InClosedLogMeshClass q K n (Polynomial.C c * p) ↔ InClosedLogMeshClass q K n p := by
  rw [InClosedLogMeshClass, InClosedLogMeshClass, hasAllRootsIn_C_mul hc, logMesh_C_mul hc]

/-- Every polynomial in $\mathbb{P}_n^q(K)$ ($K \subseteq \mathbb{R}_{>0}$, $0 < q < 1$) has
simple roots. -/
lemma InLogMeshClass.nodup_of_Ioi {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {K : Set ℝ}
    (hK : K ⊆ Set.Ioi 0) {n : ℕ} {p : ℝ[X]} (hp : InLogMeshClass q K n p) : p.roots.Nodup := by
  rw [← nodup_sortedRootsAsc_iff]
  have hpair := ((inLogMeshClass_Ioi_iff_pairwise hq₀ hK).mp hp).2
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
  have hlt1 : (sortedRootsAsc p)[i] < (sortedRootsAsc p)[i + 1] := by
    have hr1 : 0 < (sortedRootsAsc p)[i + 1] :=
      hK (hp.1.root_mem (mem_sortedRootsAsc.mp (List.getElem_mem (by omega))))
    exact (hpair i (by omega)).trans (mul_lt_of_lt_one_left hr1 hq₁)
  exact (lt_of_lt_of_le hlt1 (sortedRootsAsc_monotone (by omega) hj (by omega))).ne

/-- **Equation (5) (`lmeshRplus`)**: for $0 < q < 1$ and $p \in \mathbb{P}_n(\mathbb{R}_{>0})$,
$p \in \mathbb{P}_n^q(\mathbb{R}_{>0}) \iff p(x) \prec p(q x)$. -/
theorem inLogMeshClass_Ioi_iff_strictInterlaces_comp_q {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n : ℕ} {p : ℝ[X]} (hp : HasAllRootsIn (Set.Ioi 0) n p) :
    InLogMeshClass q (Set.Ioi 0) n p ↔
      StrictInterlaces p (p.comp (Polynomial.C q * Polynomial.X)) := by
  have hp_c := comp_C_mul_X_ne_zero hp.ne_zero hq₀.ne'
  have hsort_c := sortedRootsAsc_comp_C_mul_pos hp.splits hq₀
  have hp_c_splits := comp_C_mul_X_splits hp.splits hq₀.ne'
  have hdeg_c : (p.comp (Polynomial.C q * Polynomial.X)).natDegree = p.natDegree := by
    rw [← length_sortedRootsAsc_of_splits hp_c_splits, hsort_c, List.length_map,
      length_sortedRootsAsc_of_splits hp.splits]
  rw [inLogMeshClass_Ioi_iff_pairwise hq₀ Set.Subset.rfl]
  refine ⟨fun ⟨_, hpair⟩ ↦ ⟨hp.ne_zero, hp_c, hp.splits, hp_c_splits, Or.inl hdeg_c, ?_, ?_⟩,
    fun hint ↦ ⟨hp, ?_⟩⟩
  · intro k hkp hkc
    simp only [hsort_c, List.getElem_map]
    simp only [hsort_c, List.length_map] at hkc
    have hrk : 0 < (sortedRootsAsc p)[k] :=
      hp.root_mem (mem_sortedRootsAsc.mp (List.getElem_mem hkp))
    exact lt_inv_mul_iff₀ hq₀ |>.mpr (by nlinarith)
  · intro k hkc hkp
    simp only [hsort_c, List.getElem_map]
    simp only [hsort_c, List.length_map] at hkc
    exact (inv_mul_lt_iff₀ hq₀).mpr (hpair k hkp)
  · intro j hj
    have hkc : j < (sortedRootsAsc (p.comp (Polynomial.C q * Polynomial.X))).length := by
      rw [hsort_c, List.length_map]; omega
    have hlt := hint.2.2.2.2.2.2 j hkc hj
    simp only [hsort_c, List.getElem_map] at hlt
    exact (inv_mul_lt_iff₀ hq₀).mp hlt

/-- Closed version of Equation (5): for $0 < q < 1$ and $p \in \mathbb{P}_n(\mathbb{R}_{>0})$,
$p \in \overline{\mathbb{P}_n^q}(\mathbb{R}_{>0}) \iff p(x) \preccurlyeq p(q x)$. -/
theorem inClosedLogMeshClass_Ioi_iff_weakInterlaces_comp_q {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n : ℕ} {p : ℝ[X]} (hp : HasAllRootsIn (Set.Ioi 0) n p) :
    InClosedLogMeshClass q (Set.Ioi 0) n p ↔
      WeakInterlaces p (p.comp (Polynomial.C q * Polynomial.X)) := by
  have hp_c := comp_C_mul_X_ne_zero hp.ne_zero hq₀.ne'
  have hsort_c := sortedRootsAsc_comp_C_mul_pos hp.splits hq₀
  have hp_c_splits := comp_C_mul_X_splits hp.splits hq₀.ne'
  have hdeg_c : (p.comp (Polynomial.C q * Polynomial.X)).natDegree = p.natDegree := by
    rw [← length_sortedRootsAsc_of_splits hp_c_splits, hsort_c, List.length_map,
      length_sortedRootsAsc_of_splits hp.splits]
  rw [inClosedLogMeshClass_Ioi_iff_pairwise hq₀.le Set.Subset.rfl]
  refine ⟨fun ⟨_, hpair⟩ ↦ ⟨hp.ne_zero, hp_c, hp.splits, hp_c_splits, Or.inl hdeg_c, ?_, ?_⟩,
    fun hint ↦ ⟨hp, ?_⟩⟩
  · intro k hkp hkc
    simp only [hsort_c, List.getElem_map]
    simp only [hsort_c, List.length_map] at hkc
    have hrk : 0 < (sortedRootsAsc p)[k] :=
      hp.root_mem (mem_sortedRootsAsc.mp (List.getElem_mem hkp))
    exact (le_inv_mul_iff₀ hq₀).mpr (by nlinarith)
  · intro k hkc hkp
    simp only [hsort_c, List.getElem_map]
    simp only [hsort_c, List.length_map] at hkc
    exact (inv_mul_le_iff₀ hq₀).mpr (hpair k hkp)
  · intro j hj
    have hkc : j < (sortedRootsAsc (p.comp (Polynomial.C q * Polynomial.X))).length := by
      rw [hsort_c, List.length_map]; omega
    have hle := hint.2.2.2.2.2.2 j hkc hj
    simp only [hsort_c, List.getElem_map] at hle
    exact (inv_mul_le_iff₀ hq₀).mp hle

lemma logMeshPos_eq_zero_of_card_eq_zero {p : ℝ[X]} (hcard : p.roots.card = 0) :
    logMeshPos p = 0 := by
  simp [logMeshPos, hcard]

private lemma comp_neg_X_comp_neg_X (p : ℝ[X]) :
    (p.comp (-Polynomial.X)).comp (-Polynomial.X) = p := by
  rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]

/-- Negating the variable `p(x) ↦ p(-x)` maps $\mathbb{P}_n^q((0, \infty))$ to
$\mathbb{P}_n^q((-\infty, 0))$ (and similarly for $\overline{\mathbb{P}_n^q}$). -/
lemma inLogMeshClass_neg_of_Ioi {q : ℝ} {n : ℕ} {p : ℝ[X]}
    (hp : InLogMeshClass q (Set.Ioi 0) n p) :
    InLogMeshClass q (Set.Iio 0) n (p.comp (-Polynomial.X)) := by
  have hneg_eq : (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
  have hq0 : p.comp (-Polynomial.X) ≠ 0 := by
    rw [hneg_eq]; exact comp_C_mul_X_ne_zero hp.1.ne_zero (by norm_num)
  have hq_sp : (p.comp (-Polynomial.X)).Splits := by
    rw [hneg_eq]; exact comp_C_mul_X_splits hp.1.splits (by norm_num)
  have hsort := sortedRootsAsc_comp_neg hp.1.splits
  have hdeg : (p.comp (-Polynomial.X)).natDegree = n := by
    rw [← length_sortedRootsAsc_of_splits hq_sp, hsort, List.length_map, List.length_reverse,
      length_sortedRootsAsc_of_splits hp.1.splits, hp.1.natDegree_eq]
  have hroots_neg : ∀ r ∈ (p.comp (-Polynomial.X)).roots, r < 0 := by
    intro r hr
    rcases List.mem_map.mp (mem_sortedRootsAsc.mpr hr |> fun h ↦ hsort ▸ h) with ⟨s, hs, rfl⟩
    exact neg_lt_zero.mpr (hp.1.root_mem (mem_sortedRootsAsc.mp (List.mem_reverse.mp hs)))
  refine ⟨⟨hq0, hq_sp, hdeg, fun r hr ↦ hroots_neg r hr⟩, ?_⟩
  have hpos : ∀ r ∈ p.roots, 0 < r := fun r hr ↦ hp.1.root_mem hr
  have hcomp_neg := comp_neg_X_comp_neg_X p
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcard_p : p.roots.card = 0 := by
      rw [← hp.1.splits.natDegree_eq_card_roots, hp.1.natDegree_eq]
    have hcard_q : (p.comp (-Polynomial.X)).roots.card = 0 := by
      rw [← hq_sp.natDegree_eq_card_roots, hdeg]
    have h0lt : 0 < q := by
      have h2 := hp.2
      rwa [logMesh_eq_logMeshPos_of_pos hpos, logMeshPos_eq_zero_of_card_eq_zero hcard_p] at h2
    rw [logMesh, hcomp_neg]
    split_ifs
    · rwa [logMeshPos_eq_zero_of_card_eq_zero hcard_q]
    · rwa [logMeshPos_eq_zero_of_card_eq_zero hcard_p]
  · rw [logMesh_eq_logMeshPos_neg_of_neg (by omega) hq_sp hroots_neg, hcomp_neg]
    have h2 := hp.2
    rwa [logMesh_eq_logMeshPos_of_pos hpos] at h2

lemma inClosedLogMeshClass_neg_of_Ioi {q : ℝ} {n : ℕ} {p : ℝ[X]}
    (hp : InClosedLogMeshClass q (Set.Ioi 0) n p) :
    InClosedLogMeshClass q (Set.Iio 0) n (p.comp (-Polynomial.X)) := by
  have hneg_eq : (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
  have hq0 : p.comp (-Polynomial.X) ≠ 0 := by
    rw [hneg_eq]; exact comp_C_mul_X_ne_zero hp.1.ne_zero (by norm_num)
  have hq_sp : (p.comp (-Polynomial.X)).Splits := by
    rw [hneg_eq]; exact comp_C_mul_X_splits hp.1.splits (by norm_num)
  have hsort := sortedRootsAsc_comp_neg hp.1.splits
  have hdeg : (p.comp (-Polynomial.X)).natDegree = n := by
    rw [← length_sortedRootsAsc_of_splits hq_sp, hsort, List.length_map, List.length_reverse,
      length_sortedRootsAsc_of_splits hp.1.splits, hp.1.natDegree_eq]
  have hroots_neg : ∀ r ∈ (p.comp (-Polynomial.X)).roots, r < 0 := by
    intro r hr
    rcases List.mem_map.mp (mem_sortedRootsAsc.mpr hr |> fun h ↦ hsort ▸ h) with ⟨s, hs, rfl⟩
    exact neg_lt_zero.mpr (hp.1.root_mem (mem_sortedRootsAsc.mp (List.mem_reverse.mp hs)))
  refine ⟨⟨hq0, hq_sp, hdeg, fun r hr ↦ hroots_neg r hr⟩, ?_⟩
  have hpos : ∀ r ∈ p.roots, 0 < r := fun r hr ↦ hp.1.root_mem hr
  have hcomp_neg := comp_neg_X_comp_neg_X p
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcard_p : p.roots.card = 0 := by
      rw [← hp.1.splits.natDegree_eq_card_roots, hp.1.natDegree_eq]
    have hcard_q : (p.comp (-Polynomial.X)).roots.card = 0 := by
      rw [← hq_sp.natDegree_eq_card_roots, hdeg]
    have h0le : 0 ≤ q := by
      have h2 := hp.2
      rwa [logMesh_eq_logMeshPos_of_pos hpos, logMeshPos_eq_zero_of_card_eq_zero hcard_p] at h2
    rw [logMesh, hcomp_neg]
    split_ifs
    · rwa [logMeshPos_eq_zero_of_card_eq_zero hcard_q]
    · rwa [logMeshPos_eq_zero_of_card_eq_zero hcard_p]
  · rw [logMesh_eq_logMeshPos_neg_of_neg (by omega) hq_sp hroots_neg, hcomp_neg]
    have h2 := hp.2
    rwa [logMesh_eq_logMeshPos_of_pos hpos] at h2

/-- Positive dilation `p(x) ↦ p(c x)` (`c > 0`) scales roots by `c⁻¹` and preserves
$\mathbb{P}_n^q$. -/
lemma inLogMeshClass_comp_C_mul_pos {q c : ℝ} (hq : 0 < q) (hc : 0 < c) {K₁ K₂ : Set ℝ}
    (hK₁ : K₁ ⊆ Set.Ioi 0) (hK₂ : K₂ ⊆ Set.Ioi 0) (hmap : ∀ r ∈ K₁, c⁻¹ * r ∈ K₂)
    {n : ℕ} {p : ℝ[X]} (hp : InLogMeshClass q K₁ n p) :
    InLogMeshClass q K₂ n (p.comp (Polynomial.C c * Polynomial.X)) := by
  have hp_c := comp_C_mul_X_ne_zero hp.1.ne_zero hc.ne'
  have hsort_c := sortedRootsAsc_comp_C_mul_pos hp.1.splits hc
  have hp_c_sp := comp_C_mul_X_splits hp.1.splits hc.ne'
  have hdeg_c : (p.comp (Polynomial.C c * Polynomial.X)).natDegree = n := by
    rw [← length_sortedRootsAsc_of_splits hp_c_sp, hsort_c, List.length_map,
      length_sortedRootsAsc_of_splits hp.1.splits, hp.1.natDegree_eq]
  have hroots_c : ∀ r ∈ (p.comp (Polynomial.C c * Polynomial.X)).roots, r ∈ K₂ := by
    intro r hr
    rcases List.mem_map.mp (hsort_c ▸ mem_sortedRootsAsc.mpr hr) with ⟨s, hs, rfl⟩
    exact hmap s (hp.1.root_mem (mem_sortedRootsAsc.mp hs))
  rw [inLogMeshClass_Ioi_iff_pairwise hq hK₂]
  have hpair := ((inLogMeshClass_Ioi_iff_pairwise hq hK₁).mp hp).2
  refine ⟨⟨hp_c, hp_c_sp, hdeg_c, hroots_c⟩, fun j hj ↦ ?_⟩
  simp only [hsort_c, List.getElem_map]
  simp only [hsort_c, List.length_map] at hj
  have hlt := hpair j hj
  have hpos_inv : 0 < c⁻¹ := inv_pos.mpr hc
  nlinarith

/-- Positive dilation `p(x) ↦ p(c x)` (`c > 0`) scales roots by `c⁻¹` and preserves
$\overline{\mathbb{P}_n^q}$. -/
lemma inClosedLogMeshClass_comp_C_mul_pos {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) {K₁ K₂ : Set ℝ}
    (hK₁ : K₁ ⊆ Set.Ioi 0) (hK₂ : K₂ ⊆ Set.Ioi 0) (hmap : ∀ r ∈ K₁, c⁻¹ * r ∈ K₂)
    {n : ℕ} {p : ℝ[X]} (hp : InClosedLogMeshClass q K₁ n p) :
    InClosedLogMeshClass q K₂ n (p.comp (Polynomial.C c * Polynomial.X)) := by
  have hp_c := comp_C_mul_X_ne_zero hp.1.ne_zero hc.ne'
  have hsort_c := sortedRootsAsc_comp_C_mul_pos hp.1.splits hc
  have hp_c_sp := comp_C_mul_X_splits hp.1.splits hc.ne'
  have hdeg_c : (p.comp (Polynomial.C c * Polynomial.X)).natDegree = n := by
    rw [← length_sortedRootsAsc_of_splits hp_c_sp, hsort_c, List.length_map,
      length_sortedRootsAsc_of_splits hp.1.splits, hp.1.natDegree_eq]
  have hroots_c : ∀ r ∈ (p.comp (Polynomial.C c * Polynomial.X)).roots, r ∈ K₂ := by
    intro r hr
    rcases List.mem_map.mp (hsort_c ▸ mem_sortedRootsAsc.mpr hr) with ⟨s, hs, rfl⟩
    exact hmap s (hp.1.root_mem (mem_sortedRootsAsc.mp hs))
  rw [inClosedLogMeshClass_Ioi_iff_pairwise hq hK₂]
  have hpair := ((inClosedLogMeshClass_Ioi_iff_pairwise hq hK₁).mp hp).2
  refine ⟨⟨hp_c, hp_c_sp, hdeg_c, hroots_c⟩, fun j hj ↦ ?_⟩
  simp only [hsort_c, List.getElem_map]
  simp only [hsort_c, List.length_map] at hj
  have hle := hpair j hj
  have hpos_inv : 0 < c⁻¹ := inv_pos.mpr hc
  nlinarith

/-- Reflection `p ↦ p.reflect n` on positive-rooted polynomials inverts roots and preserves
$\mathbb{P}_n^q$. -/
lemma inLogMeshClass_reflect_Ioi {q : ℝ} (hq : 0 < q) {K₁ K₂ : Set ℝ}
    (hK₁ : K₁ ⊆ Set.Ioi 0) (hK₂ : K₂ ⊆ Set.Ioi 0) (hmap : ∀ r ∈ K₁, r⁻¹ ∈ K₂)
    {n : ℕ} {p : ℝ[X]} (hp : InLogMeshClass q K₁ n p) :
    InLogMeshClass q K₂ n (p.reflect n) := by
  have hpos : ∀ r ∈ p.roots, 0 < r := fun r hr ↦ hK₁ (hp.1.root_mem hr)
  have href := splits_and_sortedRootsAsc_reflect_of_pos hp.1.ne_zero hp.1.splits
    hp.1.natDegree_eq hpos
  have hroots_ref : ∀ r ∈ (p.reflect n).roots, r ∈ K₂ := by
    intro r hr
    rcases List.mem_map.mp (href.2.2.2 ▸ mem_sortedRootsAsc.mpr hr) with ⟨s, hs, rfl⟩
    exact hmap s (hp.1.root_mem (mem_sortedRootsAsc.mp (List.mem_reverse.mp hs)))
  rw [inLogMeshClass_Ioi_iff_pairwise hq hK₂]
  have hpair := ((inLogMeshClass_Ioi_iff_pairwise hq hK₁).mp hp).2
  refine ⟨⟨href.1, href.2.1, href.2.2.1, hroots_ref⟩, fun j hj ↦ ?_⟩
  simp only [href.2.2.2, List.getElem_map, List.getElem_reverse]
  simp only [href.2.2.2, List.length_map, List.length_reverse] at hj
  have hlt := hpair ((sortedRootsAsc p).length - 2 - j) (by omega)
  have h1 : (sortedRootsAsc p)[(sortedRootsAsc p).length - 1 - j]'(by omega) =
      (sortedRootsAsc p)[(sortedRootsAsc p).length - 2 - j + 1]'(by omega) := by congr 1; omega
  have h2 : (sortedRootsAsc p)[(sortedRootsAsc p).length - 1 - (j + 1)]'(by omega) =
      (sortedRootsAsc p)[(sortedRootsAsc p).length - 2 - j]'(by omega) := by congr 1; omega
  rw [h1, h2]
  set x := (sortedRootsAsc p)[(sortedRootsAsc p).length - 2 - j]'(by omega)
  set y := (sortedRootsAsc p)[(sortedRootsAsc p).length - 2 - j + 1]'(by omega)
  have hx : 0 < x := hpos x (mem_sortedRootsAsc.mp (List.getElem_mem _))
  have hy : 0 < y := hpos y (mem_sortedRootsAsc.mp (List.getElem_mem _))
  rw [inv_lt_comm₀ hy (mul_pos hq (inv_pos.mpr hx))]
  calc
    (q * x⁻¹)⁻¹ = q⁻¹ * x := by field_simp [hq.ne', hx.ne']
    _ < q⁻¹ * (q * y) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hq)
    _ = y := inv_mul_cancel_left₀ hq.ne' y

end LogMeshDef

end Papers.arxiv_2506_05492

