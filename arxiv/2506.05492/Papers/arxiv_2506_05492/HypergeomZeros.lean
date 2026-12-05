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

public import Papers.arxiv_2506_05492.LittleQJacobiZeros
public import Papers.arxiv_2506_05492.QLaguerreZeros

/-!
# Zeros of ${}_1\phi_1$, ${}_2\phi_1$, and ${}_2\phi_0$ $q$-Hypergeometric Polynomials

Formalization of Section 3.2 (Eqs. (31)--(39) and Table 1, Rows 1--10) of Martínez-Finkelshtein,
Morales, and Perales (`arXiv:2506.05492`):

1. **Section 3.2.1 (${}_1\phi_1$ polynomials, Eqs. (34)--(36), Table 1 Rows 8--10)**:
   - Logarithmic-mesh localization on $\mathbb{R}_{<0}$ for $b \in (0, 1)$
     ($\mathrm{lmesh} < q^2$), $b = 0$ ($\mathrm{lmesh} \le q^2 < q$), and $b < 0$
     ($\mathrm{lmesh} < q$): `table_1_row_8_phi11Poly`, `table_1_row_9_phi11Poly`,
     `table_1_row_10_phi11Poly`, `phi11Poly_inLogMeshClass_of_lt_one`.
   - Weak interlacing ${}_1\phi_1(q^{-n}; t b; q, x) \preccurlyeq {}_1\phi_1(q^{-n}; b; q, x)$
     for $0 \le b < 1$ and $q^2 \le t < 1$ (`phi11Poly_weakInterlaces_nonneg_b`, Eq. (35)),
     and ${}_1\phi_1(q^{-n}; b; q, x) \preccurlyeq {}_1\phi_1(q^{-n}; t^{-1} b; q, t^{-1} x)$
     for $b < 0$ and $q^2 \le t < 1$ (`phi11Poly_weakInterlaces_neg_b`, Eq. (36)).
2. **Section 3.2.2 (${}_2\phi_1$ polynomials, Eqs. (37)--(39), Table 1 Rows 1--6)**:
   - Zero localization and logarithmic-mesh bounds for all six ${}_2\phi_1$ rows of Table 1
     (`table_1_row_1_phi21Poly` through `table_1_row_6_phi21Poly`, with the sharp domain
     $(0, q]$ in Row 2 and both the sharp bound $a < b q^{n-1}$ and the paper's bound
     $a < b q^{n+1}$ in Row 4).
   - Continuous-parameter interlacing Eqs. (38)--(39) (`phi21Poly_strictInterlaces_nonneg_a`,
     `phi21Poly_weakInterlaces_nonneg_a`, `phi21Poly_strictInterlaces_neg_a`,
     `phi21Poly_weakInterlaces_neg_a`).
3. **Section 3.2.3 (${}_2\phi_0$ polynomials, Table 1 Row 7)**:
   - Zero localization in $\mathbb{R}_{>0}$ with $\mathrm{lmesh} < q$
     (`table_1_row_7_phi20Poly`) and strict interlacing
     ${}_2\phi_0(q^{-n}, t^{-1} a; -; q, t x) \prec {}_2\phi_0(q^{-n}, a; -; q, x)$ for
     $a > q^{1-n}$ and $q^2 \le t < 1$ (`phi20Poly_strictInterlaces`).

## Source correspondence

- `little_q-jacobi.tex`, Section 3.2:
  - Eqs. (31)--(33) (`qlaguerrereciprocal`, `littleqjacobireciprocal1`,
    `littleqjacobireciprocal2`): `QCalculus.eval_phi11Poly_eq_phi21Poly`,
    `QCalculus.eval_phi21Poly_eq_phi21Poly`, `QCalculus.eval_phi20Poly_eq_phi21Poly`.
  - Section 3.2.1 (Eqs. (34)--(36), Table 1 Rows 8--10): `table_1_row_8_phi11Poly`,
    `table_1_row_9_phi11Poly`, `table_1_row_10_phi11Poly`, `phi11Poly_weakInterlaces_nonneg_b`,
    `phi11Poly_weakInterlaces_neg_b`.
  - Section 3.2.2 (Eqs. (37)--(39), Table 1 Rows 1--6): `table_1_row_1_phi21Poly` through
    `table_1_row_6_phi21Poly`, `phi21Poly_strictInterlaces_nonneg_a`,
    `phi21Poly_weakInterlaces_nonneg_a`, `phi21Poly_strictInterlaces_neg_a`,
    `phi21Poly_weakInterlaces_neg_a`.
  - Section 3.2.3 (Table 1 Row 7): `table_1_row_7_phi20Poly`, `phi20Poly_strictInterlaces`.
-/

@[expose] public section

open Filter Topology
open scoped Polynomial

namespace Papers.arxiv_2506_05492

/-! ### Private polynomial transformation, reflection, and interlacing helpers -/

section Helpers

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (p : R[X]) (c : R) (i : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff i = p.coeff i * c ^ i := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, h₁, h₂, add_mul]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · rw [zero_mul]

private lemma comp_C_mul_X_comp_inv {K : Type*} [Field K] (p : K[X]) {c : K} (hc : c ≠ 0) :
    (p.comp (Polynomial.C c * Polynomial.X)).comp (Polynomial.C c⁻¹ * Polynomial.X) = p := by
  rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
    ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, one_mul,
    Polynomial.comp_X]

private lemma comp_C_mul_X_ne_zero {p : ℝ[X]} (hp : p ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    p.comp (Polynomial.C c * Polynomial.X) ≠ 0 :=
  fun h0 ↦ hp ((Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hc)).mp h0)

private lemma comp_C_mul_X_splits {p : ℝ[X]} (hp : p.Splits) {c : ℝ} (hc : c ≠ 0) :
    (p.comp (Polynomial.C c * Polynomial.X)).Splits := by
  rw [hp.eq_prod_roots, Polynomial.mul_comp, Polynomial.C_comp]
  refine (Polynomial.Splits.C _).mul ?_
  induction p.roots using Multiset.induction_on with
  | empty => simp [Polynomial.Splits.one]
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp]
    have hlin : (Polynomial.X - Polynomial.C r).comp (Polynomial.C c * Polynomial.X) =
        Polynomial.C c * (Polynomial.X - Polynomial.C (c⁻¹ * r)) := by
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← Polynomial.C_mul,
        mul_inv_cancel_left₀ hc]
    rw [hlin]
    exact ((Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)).mul ih

private lemma zpow_sub_one_mul {q : ℝ} (hq : q ≠ 0) (n : ℕ) :
    q ^ ((n : ℤ) - 1) * q = q ^ n := by
  calc
    q ^ ((n : ℤ) - 1) * q = q ^ ((n : ℤ) - 1) * q ^ (1 : ℤ) := by rw [zpow_one]
    _ = q ^ ((n : ℤ) - 1 + 1) := (zpow_add₀ hq _ _).symm
    _ = q ^ (n : ℤ) := by rw [sub_add_cancel]
    _ = q ^ n := zpow_natCast q n

private lemma comp_neg_X_comp_neg_X (p : ℝ[X]) :
    (p.comp (-Polynomial.X)).comp (-Polynomial.X) = p := by
  rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]

private lemma revAt_revAt (n j : ℕ) : Polynomial.revAt n (Polynomial.revAt n j) = j := by
  by_cases hj : j ≤ n
  · rw [Polynomial.revAt_le hj, Polynomial.revAt_le (Nat.sub_le n j), Nat.sub_sub_self hj]
  · change (if (if j ≤ n then n - j else j) ≤ n then n - (if j ≤ n then n - j else j) else
      if j ≤ n then n - j else j) = j
    simp [hj]

private lemma reflect_reflect_self {R : Type*} [Semiring R] (p : R[X]) (n : ℕ) :
    (p.reflect n).reflect n = p := by
  ext j
  rw [Polynomial.coeff_reflect, Polynomial.coeff_reflect, revAt_revAt]

private lemma reflect_comp_C_mul_X {K : Type*} [Field K] {p : K[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) {c : K} (hc : c ≠ 0) :
    (p.comp (Polynomial.C c * Polynomial.X)).reflect n =
      Polynomial.C (c ^ n) * (p.reflect n).comp (Polynomial.C c⁻¹ * Polynomial.X) := by
  ext j
  rw [Polynomial.coeff_reflect, Polynomial.coeff_C_mul, coeff_comp_C_mul_X, coeff_comp_C_mul_X,
    Polynomial.coeff_reflect]
  by_cases hj : j ≤ n
  · rw [Polynomial.revAt_le hj, inv_pow,
      show c ^ n = c ^ (n - j) * c ^ j by rw [← pow_add, Nat.sub_add_cancel hj]]
    field_simp [pow_ne_zero j hc]
  · have hrev : Polynomial.revAt n j = j := by
      change (if j ≤ n then n - j else j) = j; simp [hj]
    rw [hrev, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; ring

private lemma reflect_comp_neg_X {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (p.comp (-Polynomial.X)).reflect n =
      Polynomial.C ((-1 : ℝ) ^ n) * (p.reflect n).comp (-Polynomial.X) := by
  have h1 : (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
  have hinv : (-1 : ℝ)⁻¹ = -1 := by norm_num
  rw [h1, reflect_comp_C_mul_X hp (by norm_num : (-1 : ℝ) ≠ 0), hinv]

private lemma neg_one_pow_cancel_C (n : ℕ) (p : ℝ[X]) :
    Polynomial.C ((-1 : ℝ) ^ n) * (Polynomial.C ((-1 : ℝ) ^ n) * p) = p := by
  rw [← mul_assoc, ← Polynomial.C_mul, ← pow_add, ← two_mul, pow_mul]; norm_num

private lemma inLogMeshClass_neg_of_Iio {q : ℝ} {n : ℕ} {p : ℝ[X]}
    (hp : InLogMeshClass q (Set.Iio 0) n p) :
    InLogMeshClass q (Set.Ioi 0) n (p.comp (-Polynomial.X)) := by
  have hneg_eq : (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
  have hq0 : p.comp (-Polynomial.X) ≠ 0 := by
    rw [hneg_eq]; exact comp_C_mul_X_ne_zero hp.1.ne_zero (by norm_num)
  have hq_sp : (p.comp (-Polynomial.X)).Splits := by
    rw [hneg_eq]; exact comp_C_mul_X_splits hp.1.splits (by norm_num)
  have hsort := sortedRootsAsc_comp_neg hp.1.splits
  have hdeg : (p.comp (-Polynomial.X)).natDegree = n := by
    rw [← length_sortedRootsAsc_of_splits hq_sp, hsort, List.length_map, List.length_reverse,
      length_sortedRootsAsc_of_splits hp.1.splits, hp.1.natDegree_eq]
  have hroots_pos : ∀ r ∈ (p.comp (-Polynomial.X)).roots, 0 < r := fun r hr ↦ by
    rcases List.mem_map.mp (hsort ▸ mem_sortedRootsAsc.mpr hr) with ⟨s, hs, rfl⟩
    exact neg_pos.mpr (hp.1.root_mem (mem_sortedRootsAsc.mp (List.mem_reverse.mp hs)))
  refine ⟨⟨hq0, hq_sp, hdeg, hroots_pos⟩, ?_⟩
  rw [logMesh_eq_logMeshPos_of_pos hroots_pos]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcard_q : (p.comp (-Polynomial.X)).roots.card = 0 := by
      rw [← hq_sp.natDegree_eq_card_roots, hdeg]
    have hcard_p : p.roots.card = 0 := by
      rw [← hp.1.splits.natDegree_eq_card_roots, hp.1.natDegree_eq]
    have hpos_p : ∀ r ∈ p.roots, 0 < r := fun r hr ↦ by
      rw [Multiset.card_eq_zero.mp hcard_p] at hr; exact (Multiset.notMem_zero r hr).elim
    have h2 := hp.2
    rw [logMesh_eq_logMeshPos_of_pos hpos_p, logMeshPos_eq_zero_of_card_eq_zero hcard_p] at h2
    rwa [logMeshPos_eq_zero_of_card_eq_zero hcard_q]
  · have h2 := hp.2
    rwa [logMesh_eq_logMeshPos_neg_of_neg (by rw [hp.1.natDegree_eq]; omega) hp.1.splits
      (fun r hr ↦ hp.1.root_mem hr)] at h2

private lemma inLogMeshClass_comp_C_mul_neg {q c : ℝ} (hq : 0 < q) (hc : c < 0) {n : ℕ}
    {p : ℝ[X]} (hp : InLogMeshClass q (Set.Ioi 0) n p) :
    InLogMeshClass q (Set.Iio 0) n (p.comp (Polynomial.C c * Polynomial.X)) := by
  have hrew : p.comp (Polynomial.C c * Polynomial.X) =
      (p.comp (Polynomial.C (-c) * Polynomial.X)).comp (-Polynomial.X) := by
    rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      mul_neg, ← neg_mul, ← Polynomial.C_neg, neg_neg]
  rw [hrew]
  exact inLogMeshClass_neg_of_Ioi (inLogMeshClass_comp_C_mul_pos hq (neg_pos.mpr hc)
    Set.Subset.rfl Set.Subset.rfl (fun r hr ↦ mul_pos (inv_pos.mpr (neg_pos.mpr hc)) hr) hp)

private lemma inClosedLogMeshClass_comp_C_mul_neg {q c : ℝ} (hq : 0 ≤ q) (hc : c < 0) {n : ℕ}
    {p : ℝ[X]} (hp : InClosedLogMeshClass q (Set.Ioi 0) n p) :
    InClosedLogMeshClass q (Set.Iio 0) n (p.comp (Polynomial.C c * Polynomial.X)) := by
  have hrew : p.comp (Polynomial.C c * Polynomial.X) =
      (p.comp (Polynomial.C (-c) * Polynomial.X)).comp (-Polynomial.X) := by
    rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      mul_neg, ← neg_mul, ← Polynomial.C_neg, neg_neg]
  rw [hrew]
  exact inClosedLogMeshClass_neg_of_Ioi (inClosedLogMeshClass_comp_C_mul_pos hq (neg_pos.mpr hc)
    Set.Subset.rfl Set.Subset.rfl (fun r hr ↦ mul_pos (inv_pos.mpr (neg_pos.mpr hc)) hr) hp)

private lemma inLogMeshClass_comp_C_mul_pos_Iio {q c : ℝ} (hq : 0 < q) (hc : 0 < c) {n : ℕ}
    {p : ℝ[X]} (hp : InLogMeshClass q (Set.Iio 0) n p) :
    InLogMeshClass q (Set.Iio 0) n (p.comp (Polynomial.C c * Polynomial.X)) := by
  have hrew : p.comp (Polynomial.C c * Polynomial.X) =
      ((p.comp (-Polynomial.X)).comp (Polynomial.C c * Polynomial.X)).comp (-Polynomial.X) := by
    simp [Polynomial.comp_assoc]
  rw [hrew]
  exact inLogMeshClass_neg_of_Ioi (inLogMeshClass_comp_C_mul_pos hq hc Set.Subset.rfl
    Set.Subset.rfl (fun r hr ↦ mul_pos (inv_pos.mpr hc) hr) (inLogMeshClass_neg_of_Iio hp))

private lemma inLogMeshClass_reflect_Iio {q : ℝ} (hq : 0 < q) {n : ℕ} {p : ℝ[X]}
    (hp : InLogMeshClass q (Set.Iio 0) n p) :
    InLogMeshClass q (Set.Iio 0) n (p.reflect n) := by
  have hpos := inLogMeshClass_reflect_Ioi hq Set.Subset.rfl Set.Subset.rfl
    (fun _ hr ↦ inv_pos.mpr hr) (inLogMeshClass_neg_of_Iio hp)
  have hsn : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [reflect_comp_neg_X hp.1.natDegree_eq.le, inLogMeshClass_C_mul hsn] at hpos
  simpa only [comp_neg_X_comp_neg_X] using inLogMeshClass_neg_of_Ioi hpos

private lemma weakInterlaces_comp_C_mul_pos {p r : ℝ[X]} (h : WeakInterlaces p r)
    {c : ℝ} (hc : 0 < c) :
    WeakInterlaces (p.comp (Polynomial.C c * Polynomial.X))
      (r.comp (Polynomial.C c * Polynomial.X)) := by
  have hp_c := comp_C_mul_X_ne_zero h.1 hc.ne'
  have hr_c := comp_C_mul_X_ne_zero h.2.1 hc.ne'
  have hp_sp := comp_C_mul_X_splits h.2.2.1 hc.ne'
  have hr_sp := comp_C_mul_X_splits h.2.2.2.1 hc.ne'
  have hsp_sort := sortedRootsAsc_comp_C_mul_pos h.2.2.1 hc
  have hsr_sort := sortedRootsAsc_comp_C_mul_pos h.2.2.2.1 hc
  have hdeg_p : (p.comp (Polynomial.C c * Polynomial.X)).natDegree = p.natDegree := by
    rw [← length_sortedRootsAsc_of_splits hp_sp, hsp_sort, List.length_map,
      length_sortedRootsAsc_of_splits h.2.2.1]
  have hdeg_r : (r.comp (Polynomial.C c * Polynomial.X)).natDegree = r.natDegree := by
    rw [← length_sortedRootsAsc_of_splits hr_sp, hsr_sort, List.length_map,
      length_sortedRootsAsc_of_splits h.2.2.2.1]
  refine ⟨hp_c, hr_c, hp_sp, hr_sp, by rw [hdeg_p, hdeg_r]; exact h.2.2.2.2.1, ?_, ?_⟩
  · intro k hkp hkr
    simp only [hsp_sort, hsr_sort, List.getElem_map]
    simp only [hsp_sort, hsr_sort, List.length_map] at hkp hkr
    exact mul_le_mul_of_nonneg_left (h.2.2.2.2.2.1 k hkp hkr) (inv_pos.mpr hc).le
  · intro k hkr hkp
    simp only [hsp_sort, hsr_sort, List.getElem_map]
    simp only [hsp_sort, hsr_sort, List.length_map] at hkp hkr
    exact mul_le_mul_of_nonneg_left (h.2.2.2.2.2.2 k hkr hkp) (inv_pos.mpr hc).le

private lemma strictInterlaces_comp_neg {p r : ℝ[X]} (hdeg : p.natDegree = r.natDegree)
    (h : StrictInterlaces p r) :
    StrictInterlaces (r.comp (-Polynomial.X)) (p.comp (-Polynomial.X)) := by
  have hneg_eq : (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
  have hp_c : p.comp (-Polynomial.X) ≠ 0 := by
    rw [hneg_eq]; exact comp_C_mul_X_ne_zero h.1 (by norm_num)
  have hr_c : r.comp (-Polynomial.X) ≠ 0 := by
    rw [hneg_eq]; exact comp_C_mul_X_ne_zero h.2.1 (by norm_num)
  have hp_sp : (p.comp (-Polynomial.X)).Splits := by
    rw [hneg_eq]; exact comp_C_mul_X_splits h.splits_left (by norm_num)
  have hr_sp : (r.comp (-Polynomial.X)).Splits := by
    rw [hneg_eq]; exact comp_C_mul_X_splits h.splits_right (by norm_num)
  have hsp := sortedRootsAsc_comp_neg h.splits_left
  have hsr := sortedRootsAsc_comp_neg h.splits_right
  have hlp := length_sortedRootsAsc_of_splits h.splits_left
  have hlr := length_sortedRootsAsc_of_splits h.splits_right
  have hdeg_p : (p.comp (-Polynomial.X)).natDegree = p.natDegree := by
    rw [← length_sortedRootsAsc_of_splits hp_sp, hsp, List.length_map, List.length_reverse, hlp]
  have hdeg_r : (r.comp (-Polynomial.X)).natDegree = r.natDegree := by
    rw [← length_sortedRootsAsc_of_splits hr_sp, hsr, List.length_map, List.length_reverse, hlr]
  refine ⟨hr_c, hp_c, hr_sp, hp_sp, Or.inl (by omega), fun k hkr hkp ↦ ?_, fun k hkp hkr ↦ ?_⟩
  · simp only [hsr, hsp, List.getElem_map, List.getElem_reverse]
    simp only [hsr, hsp, List.length_map, List.length_reverse] at hkr hkp
    have hidx : (sortedRootsAsc r).length - 1 - k = (sortedRootsAsc p).length - 1 - k := by omega
    simp only [hidx]
    exact neg_lt_neg (h.2.2.2.2.2.1 _ (by omega) (by omega))
  · simp only [hsp, hsr, List.getElem_map, List.getElem_reverse]
    simp only [hsp, hsr, List.length_map, List.length_reverse] at hkp hkr
    have h1 : (sortedRootsAsc p).length - 1 - k = ((sortedRootsAsc r).length - 1 - (k + 1)) + 1 :=
      by omega
    simp only [h1]
    exact neg_lt_neg (h.2.2.2.2.2.2 _ (by omega) (by omega))

private lemma weakInterlaces_comp_neg {p r : ℝ[X]} (hdeg : p.natDegree = r.natDegree)
    (h : WeakInterlaces p r) :
    WeakInterlaces (r.comp (-Polynomial.X)) (p.comp (-Polynomial.X)) := by
  have hneg_eq : (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
  have hp_c : p.comp (-Polynomial.X) ≠ 0 := by
    rw [hneg_eq]; exact comp_C_mul_X_ne_zero h.1 (by norm_num)
  have hr_c : r.comp (-Polynomial.X) ≠ 0 := by
    rw [hneg_eq]; exact comp_C_mul_X_ne_zero h.2.1 (by norm_num)
  have hp_sp : (p.comp (-Polynomial.X)).Splits := by
    rw [hneg_eq]; exact comp_C_mul_X_splits h.2.2.1 (by norm_num)
  have hr_sp : (r.comp (-Polynomial.X)).Splits := by
    rw [hneg_eq]; exact comp_C_mul_X_splits h.2.2.2.1 (by norm_num)
  have hsp := sortedRootsAsc_comp_neg h.2.2.1
  have hsr := sortedRootsAsc_comp_neg h.2.2.2.1
  have hlp := length_sortedRootsAsc_of_splits h.2.2.1
  have hlr := length_sortedRootsAsc_of_splits h.2.2.2.1
  have hdeg_p : (p.comp (-Polynomial.X)).natDegree = p.natDegree := by
    rw [← length_sortedRootsAsc_of_splits hp_sp, hsp, List.length_map, List.length_reverse, hlp]
  have hdeg_r : (r.comp (-Polynomial.X)).natDegree = r.natDegree := by
    rw [← length_sortedRootsAsc_of_splits hr_sp, hsr, List.length_map, List.length_reverse, hlr]
  refine ⟨hr_c, hp_c, hr_sp, hp_sp, Or.inl (by omega), fun k hkr hkp ↦ ?_, fun k hkp hkr ↦ ?_⟩
  · simp only [hsr, hsp, List.getElem_map, List.getElem_reverse]
    simp only [hsr, hsp, List.length_map, List.length_reverse] at hkr hkp
    have hidx : (sortedRootsAsc r).length - 1 - k = (sortedRootsAsc p).length - 1 - k := by omega
    simp only [hidx]
    exact neg_le_neg (h.2.2.2.2.2.1 _ (by omega) (by omega))
  · simp only [hsp, hsr, List.getElem_map, List.getElem_reverse]
    simp only [hsp, hsr, List.length_map, List.length_reverse] at hkp hkr
    have h1 : (sortedRootsAsc p).length - 1 - k = ((sortedRootsAsc r).length - 1 - (k + 1)) + 1 :=
      by omega
    simp only [h1]
    exact neg_le_neg (h.2.2.2.2.2.2 _ (by omega) (by omega))

private lemma strictInterlaces_comp_C_mul_neg {p r : ℝ[X]} (hdeg : p.natDegree = r.natDegree)
    (h : StrictInterlaces p r) {c : ℝ} (hc : c < 0) :
    StrictInterlaces (r.comp (Polynomial.C c * Polynomial.X))
      (p.comp (Polynomial.C c * Polynomial.X)) := by
  have hrew : ∀ f : ℝ[X], f.comp (Polynomial.C c * Polynomial.X) =
      (f.comp (Polynomial.C (-c) * Polynomial.X)).comp (-Polynomial.X) := fun f ↦ by
    rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      mul_neg, ← neg_mul, ← Polynomial.C_neg, neg_neg]
  rw [hrew r, hrew p]
  have hpos := strictInterlaces_comp_C_mul_pos h (neg_pos.mpr hc)
  have hdeg' : (p.comp (Polynomial.C (-c) * Polynomial.X)).natDegree =
      (r.comp (Polynomial.C (-c) * Polynomial.X)).natDegree := by
    rw [← length_sortedRootsAsc_of_splits hpos.splits_left,
      ← length_sortedRootsAsc_of_splits hpos.splits_right,
      sortedRootsAsc_comp_C_mul_pos h.splits_left (neg_pos.mpr hc),
      sortedRootsAsc_comp_C_mul_pos h.splits_right (neg_pos.mpr hc),
      List.length_map, List.length_map, length_sortedRootsAsc_of_splits h.splits_left,
      length_sortedRootsAsc_of_splits h.splits_right, hdeg]
  exact strictInterlaces_comp_neg hdeg' hpos

private lemma weakInterlaces_comp_C_mul_neg {p r : ℝ[X]} (hdeg : p.natDegree = r.natDegree)
    (h : WeakInterlaces p r) {c : ℝ} (hc : c < 0) :
    WeakInterlaces (r.comp (Polynomial.C c * Polynomial.X))
      (p.comp (Polynomial.C c * Polynomial.X)) := by
  have hrew : ∀ f : ℝ[X], f.comp (Polynomial.C c * Polynomial.X) =
      (f.comp (Polynomial.C (-c) * Polynomial.X)).comp (-Polynomial.X) := fun f ↦ by
    rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      mul_neg, ← neg_mul, ← Polynomial.C_neg, neg_neg]
  rw [hrew r, hrew p]
  have hpos := weakInterlaces_comp_C_mul_pos h (neg_pos.mpr hc)
  have hdeg' : (p.comp (Polynomial.C (-c) * Polynomial.X)).natDegree =
      (r.comp (Polynomial.C (-c) * Polynomial.X)).natDegree := by
    rw [← length_sortedRootsAsc_of_splits hpos.2.2.1,
      ← length_sortedRootsAsc_of_splits hpos.2.2.2.1,
      sortedRootsAsc_comp_C_mul_pos h.2.2.1 (neg_pos.mpr hc),
      sortedRootsAsc_comp_C_mul_pos h.2.2.2.1 (neg_pos.mpr hc),
      List.length_map, List.length_map, length_sortedRootsAsc_of_splits h.2.2.1,
      length_sortedRootsAsc_of_splits h.2.2.2.1, hdeg]
  exact weakInterlaces_comp_neg hdeg' hpos

private lemma weakInterlaces_reflect_of_pos {p r : ℝ[X]} {n : ℕ}
    (hp_deg : p.natDegree = n) (hr_deg : r.natDegree = n)
    (hp_pos : ∀ z ∈ p.roots, 0 < z) (hr_pos : ∀ z ∈ r.roots, 0 < z)
    (h : WeakInterlaces p r) :
    WeakInterlaces (r.reflect n) (p.reflect n) := by
  have hp_ref := splits_and_sortedRootsAsc_reflect_of_pos h.1 h.2.2.1 hp_deg hp_pos
  have hr_ref := splits_and_sortedRootsAsc_reflect_of_pos h.2.1 h.2.2.2.1 hr_deg hr_pos
  have hlp : (sortedRootsAsc p).length = n := by
    rw [length_sortedRootsAsc_of_splits h.2.2.1, hp_deg]
  have hlr : (sortedRootsAsc r).length = n := by
    rw [length_sortedRootsAsc_of_splits h.2.2.2.1, hr_deg]
  refine ⟨hr_ref.1, hp_ref.1, hr_ref.2.1, hp_ref.2.1, Or.inl (by omega), fun k hkr hkp ↦ ?_,
    fun k hkp hkr ↦ ?_⟩
  · simp only [hr_ref.2.2.2, hp_ref.2.2.2, List.getElem_map, List.getElem_reverse]
    simp only [hr_ref.2.2.2, hp_ref.2.2.2, List.length_map, List.length_reverse] at hkr hkp
    have hle := h.2.2.2.2.2.1 (n - 1 - k) (by omega) (by omega)
    have h1 : (sortedRootsAsc p)[(sortedRootsAsc p).length - 1 - k]'(by omega) =
        (sortedRootsAsc p)[n - 1 - k]'(by omega) := by congr 1; omega
    have h2 : (sortedRootsAsc r)[(sortedRootsAsc r).length - 1 - k]'(by omega) =
        (sortedRootsAsc r)[n - 1 - k]'(by omega) := by congr 1; omega
    rw [h1, h2]
    exact inv_anti₀ (hp_pos _ (mem_sortedRootsAsc.mp (List.getElem_mem _))) hle
  · simp only [hp_ref.2.2.2, hr_ref.2.2.2, List.getElem_map, List.getElem_reverse]
    simp only [hp_ref.2.2.2, hr_ref.2.2.2, List.length_map, List.length_reverse] at hkp hkr
    have hle := h.2.2.2.2.2.2 (n - 2 - k) (by omega) (by omega)
    have h1 : (sortedRootsAsc r)[(sortedRootsAsc r).length - 1 - (k + 1)]'(by omega) =
        (sortedRootsAsc r)[n - 2 - k]'(by omega) := by congr 1; omega
    have h2 : (sortedRootsAsc p)[(sortedRootsAsc p).length - 1 - k]'(by omega) =
        (sortedRootsAsc p)[n - 2 - k + 1]'(by omega) := by congr 1; omega
    rw [h1, h2]
    exact inv_anti₀ (hr_pos _ (mem_sortedRootsAsc.mp (List.getElem_mem _))) hle

private lemma weakInterlaces_reflect_of_neg {p r : ℝ[X]} {n : ℕ}
    (hp_deg : p.natDegree = n) (hr_deg : r.natDegree = n)
    (hp_neg : ∀ z ∈ p.roots, z < 0) (hr_neg : ∀ z ∈ r.roots, z < 0)
    (h : WeakInterlaces p r) :
    WeakInterlaces (r.reflect n) (p.reflect n) := by
  have hneg_w := weakInterlaces_comp_neg (by omega) h
  have hsp := sortedRootsAsc_comp_neg h.2.2.1
  have hsr := sortedRootsAsc_comp_neg h.2.2.2.1
  have hp_deg' : (p.comp (-Polynomial.X)).natDegree = n := by
    rw [← length_sortedRootsAsc_of_splits hneg_w.2.2.2.1, hsp, List.length_map,
      List.length_reverse, length_sortedRootsAsc_of_splits h.2.2.1, hp_deg]
  have hr_deg' : (r.comp (-Polynomial.X)).natDegree = n := by
    rw [← length_sortedRootsAsc_of_splits hneg_w.2.2.1, hsr, List.length_map,
      List.length_reverse, length_sortedRootsAsc_of_splits h.2.2.2.1, hr_deg]
  have hp_pos' : ∀ z ∈ (p.comp (-Polynomial.X)).roots, 0 < z := fun z hz ↦ by
    rcases List.mem_map.mp (hsp ▸ mem_sortedRootsAsc.mpr hz) with ⟨s, hs, rfl⟩
    exact neg_pos.mpr (hp_neg s (mem_sortedRootsAsc.mp (List.mem_reverse.mp hs)))
  have hr_pos' : ∀ z ∈ (r.comp (-Polynomial.X)).roots, 0 < z := fun z hz ↦ by
    rcases List.mem_map.mp (hsr ▸ mem_sortedRootsAsc.mpr hz) with ⟨s, hs, rfl⟩
    exact neg_pos.mpr (hr_neg s (mem_sortedRootsAsc.mp (List.mem_reverse.mp hs)))
  have href := weakInterlaces_reflect_of_pos hr_deg' hp_deg' hr_pos' hp_pos' hneg_w
  have hsn : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [reflect_comp_neg_X hp_deg.le, reflect_comp_neg_X hr_deg.le] at href
  have h1 := (href.C_mul_left hsn).C_mul_right hsn
  rw [neg_one_pow_cancel_C, neg_one_pow_cancel_C] at h1
  have href_p_deg : (p.reflect n).natDegree = n := by
    have hr' := splits_and_sortedRootsAsc_reflect_of_pos hneg_w.2.1 hneg_w.2.2.2.1 hp_deg' hp_pos'
    have hdeg1 := hr'.2.2.1
    rw [reflect_comp_neg_X hp_deg.le, Polynomial.natDegree_C_mul hsn,
      ← length_sortedRootsAsc_of_splits h1.2.2.1, sortedRootsAsc_comp_neg
        (by
          have := comp_C_mul_X_splits h1.2.2.1 (by norm_num : (-1 : ℝ) ≠ 0)
          rwa [show Polynomial.C (-1 : ℝ) * Polynomial.X = -Polynomial.X by simp,
            comp_neg_X_comp_neg_X] at this),
      List.length_map, List.length_reverse] at hdeg1
    have hp_sp_ref : (p.reflect n).Splits := by
      have := comp_C_mul_X_splits h1.2.2.1 (by norm_num : (-1 : ℝ) ≠ 0)
      rwa [show Polynomial.C (-1 : ℝ) * Polynomial.X = -Polynomial.X by simp,
        comp_neg_X_comp_neg_X] at this
    rwa [length_sortedRootsAsc_of_splits hp_sp_ref] at hdeg1
  have href_r_deg : (r.reflect n).natDegree = n := by
    have hr' := splits_and_sortedRootsAsc_reflect_of_pos hneg_w.1 hneg_w.2.2.1 hr_deg' hr_pos'
    have hdeg1 := hr'.2.2.1
    have hr_sp_ref : (r.reflect n).Splits := by
      have := comp_C_mul_X_splits h1.2.2.2.1 (by norm_num : (-1 : ℝ) ≠ 0)
      rwa [show Polynomial.C (-1 : ℝ) * Polynomial.X = -Polynomial.X by simp,
        comp_neg_X_comp_neg_X] at this
    rw [reflect_comp_neg_X hr_deg.le, Polynomial.natDegree_C_mul hsn,
      ← length_sortedRootsAsc_of_splits h1.2.2.2.1, sortedRootsAsc_comp_neg hr_sp_ref,
      List.length_map, List.length_reverse, length_sortedRootsAsc_of_splits hr_sp_ref] at hdeg1
    exact hdeg1
  have hdeg_eq : ((p.reflect n).comp (-Polynomial.X)).natDegree =
      ((r.reflect n).comp (-Polynomial.X)).natDegree := by
    have hneg_eq : (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
    have h1' := splits_and_sortedRootsAsc_reflect_of_pos hneg_w.2.1 hneg_w.2.2.2.1 hp_deg' hp_pos'
    have h2' := splits_and_sortedRootsAsc_reflect_of_pos hneg_w.1 hneg_w.2.2.1 hr_deg' hr_pos'
    have hd1 := h1'.2.2.1; have hd2 := h2'.2.2.1
    rw [reflect_comp_neg_X hp_deg.le, Polynomial.natDegree_C_mul hsn] at hd1
    rw [reflect_comp_neg_X hr_deg.le, Polynomial.natDegree_C_mul hsn] at hd2
    omega
  simpa only [comp_neg_X_comp_neg_X] using weakInterlaces_comp_neg hdeg_eq h1

private lemma qPochhammer_ne_zero_of_gt_zpow {q a : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {n : ℕ}
    (ha : q ^ (1 - (n : ℤ)) < a) : TauCeti.qPochhammer a q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j hj
  have hge1 : (1 : ℝ) ≤ q ^ (1 - (n : ℤ)) * q ^ j := by
    rw [← zpow_natCast q j, ← zpow_add₀ hq₀.ne']
    have hexp : 1 - (n : ℤ) + (j : ℤ) ≤ 0 := by omega
    calc
      (1 : ℝ) = q ^ (0 : ℤ) := (zpow_zero q).symm
      _ ≤ q ^ (1 - (n : ℤ) + (j : ℤ)) :=
        zpow_le_zpow_right_of_le_one₀ hq₀ hq₁.le hexp
  have hgt : 1 < a * q ^ j := hge1.trans_lt (mul_lt_mul_of_pos_right ha (pow_pos hq₀ j))
  exact hgt.ne'

private lemma inLogMeshClass_zero_one {q : ℝ} (hq₀ : 0 < q) (K : Set ℝ) :
    InLogMeshClass q K 0 (1 : ℝ[X]) := by
  have hpos : ∀ r ∈ (1 : ℝ[X]).roots, 0 < r := fun r hr ↦ by simp at hr
  refine ⟨⟨one_ne_zero, Polynomial.Splits.one, Polynomial.natDegree_one, fun r hr ↦ by simp at hr⟩,
    ?_⟩
  rw [logMesh_eq_logMeshPos_of_pos hpos,
    logMeshPos_eq_zero_of_card_eq_zero (by simp)]
  exact hq₀

private lemma littleQJacobiPoly_eq_phi21Poly_comp {K : Type*} [Field K] {q b : K} (hq : q ≠ 0)
    (hb : b ≠ 0) (n : ℕ) (a : K) :
    QCalculus.littleQJacobiPoly n (b / q) (a / (b * q ^ n)) q =
      (QCalculus.phi21Poly n a b q).comp (Polynomial.C q * Polynomial.X) := by
  rw [QCalculus.littleQJacobiPoly_def]
  congr 2
  · rw [pow_succ]; field_simp [hq, hb, pow_ne_zero n hq]
  · exact div_mul_cancel₀ b hq

private lemma qBesselPoly_eq_phi21Poly_comp {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (n : ℕ) (a : K) :
    QCalculus.qBesselPoly n (a / q ^ n) q =
      (QCalculus.phi21Poly n a 0 q).comp (Polynomial.C q * Polynomial.X) := by
  rw [QCalculus.qBesselPoly_def, div_mul_cancel₀ a (pow_ne_zero n hq)]

private lemma prod_pow_range_eq_choose_two {R : Type*} [CommMonoid R] (q : R) (j : ℕ) :
    ∏ i ∈ Finset.range j, q ^ i = q ^ j.choose 2 := by
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, Nat.choose_two_right]

end Helpers

/-! ### Section 3.2.2: Zeros and interlacing of ${}_2\phi_1$ polynomials (Table 1 Rows 1--5,
Eqs. (38)--(39)) -/

section Phi21Basic

/-- **Table 1, Row 1 (`tab:2Q1`)**: for $0 < q < 1$, $0 < b < 1$, and $a < b q^{n - 1}$,
${}_2\phi_1(q^{-n}, a; b; q, x) \in \mathbb{P}_n^q((0, q))$. -/
theorem table_1_row_1_phi21Poly {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (n : ℕ) (ha : a < b * q ^ ((n : ℤ) - 1)) :
    InLogMeshClass q (Set.Ioo 0 q) n (QCalculus.phi21Poly n a b q) := by
  have hA₀ : 0 < b / q := div_pos hb₀ hq₀
  have hA₁ : (b / q) * q < 1 := by rwa [div_mul_cancel₀ b hq₀.ne']
  have hB₁ : (a / (b * q ^ n)) * q < 1 := by
    have hden : 0 < b * q ^ n := mul_pos hb₀ (pow_pos hq₀ n)
    rw [div_mul_eq_mul_div, div_lt_one hden]
    have hmul := mul_lt_mul_of_pos_right ha hq₀
    rwa [mul_assoc, zpow_sub_one_mul hq₀.ne' n] at hmul
  have hLJ := thm_3_2_inLogMeshClass hq₀ hq₁ hA₀ hA₁ hB₁ n
  rw [littleQJacobiPoly_eq_phi21Poly_comp hq₀.ne' hb₀.ne' n a] at hLJ
  have hscaled := inLogMeshClass_comp_C_mul_pos hq₀ (inv_pos.mpr hq₀)
    (K₁ := Set.Ioo 0 1) (K₂ := Set.Ioo 0 q)
    Set.Ioo_subset_Ioi_self Set.Ioo_subset_Ioi_self
    (fun r hr ↦ by rw [inv_inv]; exact ⟨mul_pos hq₀ hr.1, by nlinarith [hr.2]⟩) hLJ
  rwa [comp_C_mul_X_comp_inv _ hq₀.ne'] at hscaled

/-- **Table 1, Row 2 (`tab:2Q1`, sharp repaired domain $(0, q]$)**: for $0 < q < 1$,
$0 < b < 1$, and $a = b q^j$ with $0 \le j < n$ (i.e. $a \in \{b, b q, \dots, b q^{n - 1}\}$),
${}_2\phi_1(q^{-n}, a; b; q, x) \in \overline{\mathbb{P}_n^q}((0, q])$. -/
theorem table_1_row_2_phi21Poly {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) {n j : ℕ} (hjn : j < n) :
    InClosedLogMeshClass q (Set.Ioc 0 q) n (QCalculus.phi21Poly n (b * q ^ j) b q) := by
  set k := n - j
  have hk₁ : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hA₀ : 0 < b / q := div_pos hb₀ hq₀
  have hA₁ : (b / q) * q < 1 := by rwa [div_mul_cancel₀ b hq₀.ne']
  have hLJ := prop_3_4_inClosedLogMeshClass hq₀ hq₁ hA₀ hA₁ hk₁ hkn
  have heq : QCalculus.littleQJacobiPoly n (b / q) (q ^ (-(k : ℤ))) q =
      (QCalculus.phi21Poly n (b * q ^ j) b q).comp (Polynomial.C q * Polynomial.X) := by
    rw [QCalculus.littleQJacobiPoly_def]
    congr 2
    · rw [div_eq_mul_inv, mul_assoc, mul_assoc, ← zpow_neg_one q, ← zpow_natCast q (n + 1),
        ← zpow_add₀ hq₀.ne', ← zpow_add₀ hq₀.ne',
        show (-1 : ℤ) + (-(k : ℤ) + ((n + 1 : ℕ) : ℤ)) = (j : ℤ) by omega, zpow_natCast]
    · exact div_mul_cancel₀ b hq₀.ne'
  rw [heq] at hLJ
  have hscaled := inClosedLogMeshClass_comp_C_mul_pos hq₀.le (inv_pos.mpr hq₀)
    (K₁ := Set.Ioc 0 1) (K₂ := Set.Ioc 0 q)
    Set.Ioc_subset_Ioi_self Set.Ioc_subset_Ioi_self
    (fun r hr ↦ by rw [inv_inv]; exact ⟨mul_pos hq₀ hr.1, by nlinarith [hr.2]⟩) hLJ
  rwa [comp_C_mul_X_comp_inv _ hq₀.ne'] at hscaled

/-- **Table 1, Row 3 (`tab:2Q1`)**: for $0 < q < 1$, $a > q^{1 - n}$, and $b < 0$,
${}_2\phi_1(q^{-n}, a; b; q, x) \in \mathbb{P}_n^q(\mathbb{R}_{<0})$. -/
theorem table_1_row_3_phi21Poly {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n : ℕ} (ha : q ^ (1 - (n : ℤ)) < a) (hb : b < 0) :
    InLogMeshClass q (Set.Iio 0) n (QCalculus.phi21Poly n a b q) := by
  have ha₀ : 0 < a := (zpow_pos hq₀ _).trans ha
  have hb'₀ : 0 < a⁻¹ * q ^ (1 - (n : ℤ)) := mul_pos (inv_pos.mpr ha₀) (zpow_pos hq₀ _)
  have hb'₁ : a⁻¹ * q ^ (1 - (n : ℤ)) < 1 := by
    rw [inv_mul_lt_iff₀ ha₀, mul_one]; exact ha
  have ha' : b⁻¹ * q ^ (1 - (n : ℤ)) < (a⁻¹ * q ^ (1 - (n : ℤ))) * q ^ ((n : ℤ) - 1) := by
    have hneg : b⁻¹ * q ^ (1 - (n : ℤ)) < 0 :=
      mul_neg_of_neg_of_pos (inv_neg''.mpr hb) (zpow_pos hq₀ _)
    exact hneg.trans (mul_pos hb'₀ (zpow_pos hq₀ _))
  have hrow1 := (table_1_row_1_phi21Poly hq₀ hq₁ hb'₀ hb'₁ n ha').mono_set Set.Ioo_subset_Ioi_self
  have hc_neg : b * q ^ (n + 1) / a < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hb (pow_pos hq₀ (n + 1))) ha₀
  have hcomp := inLogMeshClass_comp_C_mul_neg hq₀ hc_neg hrow1
  have href := QCalculus.phi21Poly_reflect_eq_phi21Poly hq₀.ne' ha₀.ne' hb.ne
    (qPochhammer_ne_zero_of_gt_zpow hq₀ hq₁ ha)
    (TauCeti.qPochhammer_pos (hb.trans zero_lt_one) hq₀.le hq₁.le n).ne'
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  have hscal_ne : (TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n) *
      (q ^ (n + n.choose 2))⁻¹ * (-1 : ℝ) ^ n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (qPochhammer_ne_zero_of_gt_zpow hq₀ hq₁ ha)
      (TauCeti.qPochhammer_pos (hb.trans zero_lt_one) hq₀.le hq₁.le n).ne')
      (inv_ne_zero (pow_ne_zero _ hq₀.ne'))) (pow_ne_zero n (by norm_num))
  have href_mesh : InLogMeshClass q (Set.Iio 0) n ((QCalculus.phi21Poly n a b q).reflect n) := by
    rw [href, inLogMeshClass_C_mul hscal_ne]; exact hcomp
  simpa only [reflect_reflect_self] using inLogMeshClass_reflect_Iio hq₀ href_mesh

/-- **Table 1, Row 4 (`tab:2Q1`, sharp wider parameter range)**: for $0 < q < 1$,
$q^{1 - n} < a < b q^{n - 1}$, and $b > q^{2 - 2 n}$,
${}_2\phi_1(q^{-n}, a; b; q, x) \in \mathbb{P}_n^q(\mathbb{R}_{>0})$. -/
theorem table_1_row_4_phi21Poly_general {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n : ℕ} (ha_lo : q ^ (1 - (n : ℤ)) < a) (ha_hi : a < b * q ^ ((n : ℤ) - 1)) :
    InLogMeshClass q (Set.Ioi 0) n (QCalculus.phi21Poly n a b q) := by
  cases n with
  | zero =>
    rw [QCalculus.phi21Poly_def, QCalculus.qHypergeomPoly_zero]
    exact inLogMeshClass_zero_one hq₀ (Set.Ioi 0)
  | succ m =>
    set n := m + 1
    have ha₀ : 0 < a := (zpow_pos hq₀ _).trans ha_lo
    have hb_gt_2 : q ^ (2 - 2 * (n : ℤ)) < b := by
      have h1 : q ^ (1 - (n : ℤ)) < b * q ^ ((n : ℤ) - 1) := ha_lo.trans ha_hi
      have hmul := mul_lt_mul_of_pos_right h1 (zpow_pos hq₀ (1 - (n : ℤ)))
      rw [← zpow_add₀ hq₀.ne', mul_assoc, ← zpow_add₀ hq₀.ne',
        show ((n : ℤ) - 1) + (1 - (n : ℤ)) = 0 by omega, zpow_zero, mul_one,
        show (1 - (n : ℤ)) + (1 - (n : ℤ)) = 2 - 2 * (n : ℤ) by omega] at hmul
      exact hmul
    have hb_gt : q ^ (1 - (n : ℤ)) < b :=
      (zpow_le_zpow_right_of_le_one₀ hq₀ hq₁.le (by omega : 2 - 2 * (n : ℤ) ≤ 1 - (n : ℤ))).trans_lt
        hb_gt_2
    have hb₀ : 0 < b := (zpow_pos hq₀ _).trans hb_gt
    have hb'₀ : 0 < a⁻¹ * q ^ (1 - (n : ℤ)) := mul_pos (inv_pos.mpr ha₀) (zpow_pos hq₀ _)
    have hb'₁ : a⁻¹ * q ^ (1 - (n : ℤ)) < 1 := by
      rw [inv_mul_lt_iff₀ ha₀, mul_one]; exact ha_lo
    have ha' : b⁻¹ * q ^ (1 - (n : ℤ)) < (a⁻¹ * q ^ (1 - (n : ℤ))) * q ^ ((n : ℤ) - 1) := by
      rw [mul_assoc, ← zpow_add₀ hq₀.ne', show (1 - (n : ℤ)) + ((n : ℤ) - 1) = 0 by omega,
        zpow_zero, mul_one, inv_mul_lt_iff₀ hb₀]
      have hmul := mul_lt_mul_of_pos_right ha_hi (zpow_pos hq₀ (1 - (n : ℤ)))
      rw [mul_assoc, ← zpow_add₀ hq₀.ne', show ((n : ℤ) - 1) + (1 - (n : ℤ)) = 0 by omega,
        zpow_zero, mul_one] at hmul
      have h2 := mul_lt_mul_of_pos_left hmul (inv_pos.mpr ha₀)
      rwa [← mul_assoc, inv_mul_cancel₀ ha₀.ne', one_mul, mul_comm a⁻¹ b] at h2
    have hrow1 := (table_1_row_1_phi21Poly hq₀ hq₁ hb'₀ hb'₁ n ha').mono_set Set.Ioo_subset_Ioi_self
    have hc_pos : 0 < b * q ^ (n + 1) / a :=
      div_pos (mul_pos hb₀ (pow_pos hq₀ (n + 1))) ha₀
    have hcomp := inLogMeshClass_comp_C_mul_pos hq₀ hc_pos Set.Subset.rfl Set.Subset.rfl
      (fun r hr ↦ mul_pos (inv_pos.mpr hc_pos) hr) hrow1
    have ha_poch := qPochhammer_ne_zero_of_gt_zpow hq₀ hq₁ ha_lo
    have hb_poch := qPochhammer_ne_zero_of_gt_zpow hq₀ hq₁ hb_gt
    have href := QCalculus.phi21Poly_reflect_eq_phi21Poly hq₀.ne' ha₀.ne' hb₀.ne' ha_poch hb_poch
      (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
    have hscal_ne : (TauCeti.qPochhammer a q n / TauCeti.qPochhammer b q n) *
        (q ^ (n + n.choose 2))⁻¹ * (-1 : ℝ) ^ n ≠ 0 :=
      mul_ne_zero (mul_ne_zero (div_ne_zero ha_poch hb_poch)
        (inv_ne_zero (pow_ne_zero _ hq₀.ne'))) (pow_ne_zero n (by norm_num))
    have href_mesh : InLogMeshClass q (Set.Ioi 0) n ((QCalculus.phi21Poly n a b q).reflect n) := by
      rw [href, inLogMeshClass_C_mul hscal_ne]; exact hcomp
    simpa only [reflect_reflect_self] using inLogMeshClass_reflect_Ioi hq₀ Set.Subset.rfl
      Set.Subset.rfl (fun _ hr ↦ inv_pos.mpr hr) href_mesh

/-- **Table 1, Row 4 (`tab:2Q1`, exact paper parameter box)**: for $0 < q < 1$,
$q^{1 - n} < a < b q^{n + 1}$, and $b > q^{-2 n + 2}$,
${}_2\phi_1(q^{-n}, a; b; q, x) \in \mathbb{P}_n^q(\mathbb{R}_{>0})$. -/
theorem table_1_row_4_phi21Poly {a b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n : ℕ} (hb : q ^ (2 - 2 * (n : ℤ)) < b) (ha_lo : q ^ (1 - (n : ℤ)) < a)
    (ha_hi : a < b * q ^ (n + 1)) :
    InLogMeshClass q (Set.Ioi 0) n (QCalculus.phi21Poly n a b q) := by
  have hb₀ : 0 < b := (zpow_pos hq₀ _).trans hb
  refine table_1_row_4_phi21Poly_general hq₀ hq₁ ha_lo (ha_hi.trans ?_)
  rw [← zpow_natCast q (n + 1)]
  exact mul_lt_mul_of_pos_left
    (zpow_lt_zpow_right_of_lt_one₀ hq₀ hq₁ (by omega : (n : ℤ) - 1 < ((n + 1 : ℕ) : ℤ))) hb₀

/-- **Table 1, Row 5 (`tab:2Q1`)**: for $0 < q < 1$ and $a < 0$,
${}_2\phi_1(q^{-n}, a; 0; q, x) \in \mathbb{P}_n^q((0, q))$. -/
theorem table_1_row_5_phi21Poly {a q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (ha : a < 0) (n : ℕ) :
    InLogMeshClass q (Set.Ioo 0 q) n (QCalculus.phi21Poly n a 0 q) := by
  have hB := thm_3_6_qBessel_inLogMeshClass hq₀ hq₁ (div_neg_of_neg_of_pos ha (pow_pos hq₀ n)) n
  rw [qBesselPoly_eq_phi21Poly_comp hq₀.ne' n a] at hB
  have hscaled := inLogMeshClass_comp_C_mul_pos hq₀ (inv_pos.mpr hq₀)
    (K₁ := Set.Ioo 0 1) (K₂ := Set.Ioo 0 q)
    Set.Ioo_subset_Ioi_self Set.Ioo_subset_Ioi_self
    (fun r hr ↦ by rw [inv_inv]; exact ⟨mul_pos hq₀ hr.1, by nlinarith [hr.2]⟩) hB
  rwa [comp_C_mul_X_comp_inv _ hq₀.ne'] at hscaled

/-- **Section 3.2.2, Eq. (38) (`2phi1interlacing1`, sharp strict form)**: for $0 < q < 1$,
$0 < b < 1$, $0 \le a < b q^{n - 1}$, $q^2 \le t_1, t_2 \le 1$, $t_1 t_2 \ne 1$, and
$a > 0 \lor t_2 < 1$,
${}_2\phi_1(q^{-n}, t_1 a; b; q, x) \prec {}_2\phi_1(q^{-n}, t_2 a; t_2 b; q, x)$. -/
theorem phi21Poly_strictInterlaces_nonneg_a {a b q t₁ t₂ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (n : ℕ) (ha₀ : 0 ≤ a) (ha₁ : a < b * q ^ ((n : ℤ) - 1))
    (ht₁_lo : q ^ 2 ≤ t₁) (ht₁_hi : t₁ ≤ 1) (ht₂_lo : q ^ 2 ≤ t₂) (ht₂_hi : t₂ ≤ 1)
    (ht₁₂ : t₁ * t₂ ≠ 1) (hndeg : 0 < a ∨ t₂ < 1) :
    StrictInterlaces (QCalculus.phi21Poly n (t₁ * a) b q)
      (QCalculus.phi21Poly n (t₂ * a) (t₂ * b) q) := by
  have hA₀ : 0 < b / q := div_pos hb₀ hq₀
  have hA₁ : (b / q) * q < 1 := by rwa [div_mul_cancel₀ b hq₀.ne']
  have hden : 0 < b * q ^ n := mul_pos hb₀ (pow_pos hq₀ n)
  have hB₀ : 0 ≤ a / (b * q ^ n) := div_nonneg ha₀ hden.le
  have hB₁ : (a / (b * q ^ n)) * q < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hden]
    have hmul := mul_lt_mul_of_pos_right ha₁ hq₀
    rwa [mul_assoc, zpow_sub_one_mul hq₀.ne' n] at hmul
  have hndeg' : 0 < a / (b * q ^ n) ∨ t₂ < 1 :=
    hndeg.imp (fun h ↦ div_pos h hden) id
  have hcor := cor_3_3_i hq₀ hq₁ hA₀ hA₁ hB₀ hB₁ ht₁_lo ht₁_hi ht₂_lo ht₂_hi ht₁₂ hndeg' n
  have h1 : QCalculus.littleQJacobiPoly n (b / q) (t₁ * (a / (b * q ^ n))) q =
      (QCalculus.phi21Poly n (t₁ * a) b q).comp (Polynomial.C q * Polynomial.X) := by
    rw [← mul_div_assoc]; exact littleQJacobiPoly_eq_phi21Poly_comp hq₀.ne' hb₀.ne' n (t₁ * a)
  have ht₂₀ : 0 < t₂ := (pow_pos hq₀ 2).trans_le ht₂_lo
  have h2 : QCalculus.littleQJacobiPoly n (t₂ * (b / q)) (a / (b * q ^ n)) q =
      (QCalculus.phi21Poly n (t₂ * a) (t₂ * b) q).comp (Polynomial.C q * Polynomial.X) := by
    rw [← mul_div_assoc, show a / (b * q ^ n) = (t₂ * a) / ((t₂ * b) * q ^ n) by
      field_simp [ht₂₀.ne', hb₀.ne', pow_ne_zero n hq₀.ne']]
    exact littleQJacobiPoly_eq_phi21Poly_comp hq₀.ne' (mul_pos ht₂₀ hb₀).ne' n (t₂ * a)
  rw [h1, h2] at hcor
  have hsc := strictInterlaces_comp_C_mul_pos hcor (inv_pos.mpr hq₀)
  rwa [comp_C_mul_X_comp_inv _ hq₀.ne', comp_C_mul_X_comp_inv _ hq₀.ne'] at hsc

/-- **Section 3.2.2, Eq. (38) (`2phi1interlacing1`, weak form)**: for $0 < q < 1$,
$0 < b < 1$, $0 \le a < b q^{n - 1}$, and $q^2 \le t_1, t_2 \le 1$,
${}_2\phi_1(q^{-n}, t_1 a; b; q, x) \preccurlyeq {}_2\phi_1(q^{-n}, t_2 a; t_2 b; q, x)$. -/
theorem phi21Poly_weakInterlaces_nonneg_a {a b q t₁ t₂ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (n : ℕ) (ha₀ : 0 ≤ a) (ha₁ : a < b * q ^ ((n : ℤ) - 1))
    (ht₁_lo : q ^ 2 ≤ t₁) (ht₁_hi : t₁ ≤ 1) (ht₂_lo : q ^ 2 ≤ t₂) (ht₂_hi : t₂ ≤ 1) :
    WeakInterlaces (QCalculus.phi21Poly n (t₁ * a) b q)
      (QCalculus.phi21Poly n (t₂ * a) (t₂ * b) q) := by
  have hA₀ : 0 < b / q := div_pos hb₀ hq₀
  have hA₁ : (b / q) * q < 1 := by rwa [div_mul_cancel₀ b hq₀.ne']
  have hden : 0 < b * q ^ n := mul_pos hb₀ (pow_pos hq₀ n)
  have hB₀ : 0 ≤ a / (b * q ^ n) := div_nonneg ha₀ hden.le
  have hB₁ : (a / (b * q ^ n)) * q < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hden]
    have hmul := mul_lt_mul_of_pos_right ha₁ hq₀
    rwa [mul_assoc, zpow_sub_one_mul hq₀.ne' n] at hmul
  have hcor := cor_3_3_i_weak hq₀ hq₁ hA₀ hA₁ hB₀ hB₁ ht₁_lo ht₁_hi ht₂_lo ht₂_hi n
  have ht₂₀ : 0 < t₂ := (pow_pos hq₀ 2).trans_le ht₂_lo
  have h1 : QCalculus.littleQJacobiPoly n (b / q) (t₁ * (a / (b * q ^ n))) q =
      (QCalculus.phi21Poly n (t₁ * a) b q).comp (Polynomial.C q * Polynomial.X) := by
    rw [← mul_div_assoc]; exact littleQJacobiPoly_eq_phi21Poly_comp hq₀.ne' hb₀.ne' n (t₁ * a)
  have h2 : QCalculus.littleQJacobiPoly n (t₂ * (b / q)) (a / (b * q ^ n)) q =
      (QCalculus.phi21Poly n (t₂ * a) (t₂ * b) q).comp (Polynomial.C q * Polynomial.X) := by
    rw [← mul_div_assoc, show a / (b * q ^ n) = (t₂ * a) / ((t₂ * b) * q ^ n) by
      field_simp [ht₂₀.ne', hb₀.ne', pow_ne_zero n hq₀.ne']]
    exact littleQJacobiPoly_eq_phi21Poly_comp hq₀.ne' (mul_pos ht₂₀ hb₀).ne' n (t₂ * a)
  rw [h1, h2] at hcor
  have hsc := weakInterlaces_comp_C_mul_pos hcor (inv_pos.mpr hq₀)
  rwa [comp_C_mul_X_comp_inv _ hq₀.ne', comp_C_mul_X_comp_inv _ hq₀.ne'] at hsc

/-- **Section 3.2.2, Eq. (39) (`2phi1interlacing2`, sharp strict form)**: for $0 < q < 1$,
$0 < b < 1$, $a < 0$, and $q^2 \le t_1 < 1$,
${}_2\phi_1(q^{-n}, a; b; q, x) \prec {}_2\phi_1(q^{-n}, t_1 a; b; q, x)$. -/
theorem phi21Poly_strictInterlaces_neg_a {a b q t₁ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (ha : a < 0) (ht₁_lo : q ^ 2 ≤ t₁) (ht₁_lt : t₁ < 1) (n : ℕ) :
    StrictInterlaces (QCalculus.phi21Poly n a b q) (QCalculus.phi21Poly n (t₁ * a) b q) := by
  have hA₀ : 0 < b / q := div_pos hb₀ hq₀
  have hA₁ : (b / q) * q < 1 := by rwa [div_mul_cancel₀ b hq₀.ne']
  have hden : 0 < b * q ^ n := mul_pos hb₀ (pow_pos hq₀ n)
  have hcor := cor_3_3_ii hq₀ hq₁ hA₀ hA₁ (div_neg_of_neg_of_pos ha hden) ht₁_lo ht₁_lt n
  have h1 := littleQJacobiPoly_eq_phi21Poly_comp hq₀.ne' hb₀.ne' n a
  have h2 : QCalculus.littleQJacobiPoly n (b / q) (t₁ * (a / (b * q ^ n))) q =
      (QCalculus.phi21Poly n (t₁ * a) b q).comp (Polynomial.C q * Polynomial.X) := by
    rw [← mul_div_assoc]; exact littleQJacobiPoly_eq_phi21Poly_comp hq₀.ne' hb₀.ne' n (t₁ * a)
  rw [h1, h2] at hcor
  have hsc := strictInterlaces_comp_C_mul_pos hcor (inv_pos.mpr hq₀)
  rwa [comp_C_mul_X_comp_inv _ hq₀.ne', comp_C_mul_X_comp_inv _ hq₀.ne'] at hsc

/-- **Section 3.2.2, Eq. (39) (`2phi1interlacing2`, weak form)**: for $0 < q < 1$,
$0 < b < 1$, $a < 0$, and $q^2 \le t_1 \le 1$,
${}_2\phi_1(q^{-n}, a; b; q, x) \preccurlyeq {}_2\phi_1(q^{-n}, t_1 a; b; q, x)$. -/
theorem phi21Poly_weakInterlaces_neg_a {a b q t₁ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (ha : a < 0) (ht₁_lo : q ^ 2 ≤ t₁) (ht₁_hi : t₁ ≤ 1) (n : ℕ) :
    WeakInterlaces (QCalculus.phi21Poly n a b q) (QCalculus.phi21Poly n (t₁ * a) b q) := by
  have hA₀ : 0 < b / q := div_pos hb₀ hq₀
  have hA₁ : (b / q) * q < 1 := by rwa [div_mul_cancel₀ b hq₀.ne']
  have hden : 0 < b * q ^ n := mul_pos hb₀ (pow_pos hq₀ n)
  have hcor := cor_3_3_ii_weak hq₀ hq₁ hA₀ hA₁ (div_neg_of_neg_of_pos ha hden) ht₁_lo ht₁_hi n
  have h1 := littleQJacobiPoly_eq_phi21Poly_comp hq₀.ne' hb₀.ne' n a
  have h2 : QCalculus.littleQJacobiPoly n (b / q) (t₁ * (a / (b * q ^ n))) q =
      (QCalculus.phi21Poly n (t₁ * a) b q).comp (Polynomial.C q * Polynomial.X) := by
    rw [← mul_div_assoc]; exact littleQJacobiPoly_eq_phi21Poly_comp hq₀.ne' hb₀.ne' n (t₁ * a)
  rw [h1, h2] at hcor
  have hsc := weakInterlaces_comp_C_mul_pos hcor (inv_pos.mpr hq₀)
  rwa [comp_C_mul_X_comp_inv _ hq₀.ne', comp_C_mul_X_comp_inv _ hq₀.ne'] at hsc

end Phi21Basic

/-! ### Section 3.2.1: Zeros and interlacing of ${}_1\phi_1$ polynomials (Eqs. (34)--(36),
Table 1 Rows 6, 8--10) -/

section Phi11Zeros

/-- **Table 1, Row 8 (`tab:2Q1`) and Section 3.2.1 Eq. (34) (branch $0 < b < 1$)**:
for $0 < q < 1$ and $0 < b < 1$,
${}_1\phi_1(q^{-n}; b; q, x) \in \mathbb{P}_n^{q^2}(\mathbb{R}_{<0}) \subset
\mathbb{P}_n^q(\mathbb{R}_{<0})$. -/
theorem table_1_row_8_phi11Poly {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (n : ℕ) :
    InLogMeshClass (q ^ 2) (Set.Iio 0) n (QCalculus.phi11Poly n b q) := by
  have hL := qLaguerrePoly_inLogMeshClass_qSq hq₀ hq₁ hb₀ hb₁ n
  have hc_ne : TauCeti.qPochhammer b q n / TauCeti.qPochhammer q q n ≠ 0 :=
    div_ne_zero (TauCeti.qPochhammer_pos hb₁ hq₀.le hq₁.le n).ne'
      (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  rw [qLaguerrePoly_def, inLogMeshClass_C_mul hc_ne] at hL
  have hsc_neg : (-q ^ n * b) < 0 := by nlinarith [pow_pos hq₀ n]
  have hinv_neg : (-q ^ n * b)⁻¹ < 0 := inv_neg''.mpr hsc_neg
  have hcomp := inLogMeshClass_comp_C_mul_neg (sq_pos_of_pos hq₀) hinv_neg hL
  rwa [comp_C_mul_X_comp_inv _ hsc_neg.ne] at hcomp

/-- **Table 1, Row 9 (`tab:2Q1`) and Section 3.2.1 Eq. (34) (branch $b = 0$)**:
for $0 < q < 1$,
${}_1\phi_1(q^{-n}; 0; q, x) \in \overline{\mathbb{P}_n^{q^2}}(\mathbb{R}_{<0}) \subset
\mathbb{P}_n^q(\mathbb{R}_{<0})$. -/
theorem table_1_row_9_phi11Poly {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ) :
    InClosedLogMeshClass (q ^ 2) (Set.Iio 0) n (QCalculus.phi11Poly n 0 q) := by
  have hS := stieltjesWigertPoly_inClosedLogMeshClass_qSq hq₀ hq₁ n
  have hc_ne : (TauCeti.qPochhammer q q n)⁻¹ ≠ 0 :=
    inv_ne_zero (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  rw [stieltjesWigertPoly_def, inClosedLogMeshClass_C_mul hc_ne] at hS
  have hsc_neg : -(q ^ (n + 1)) < 0 := neg_lt_zero.mpr (pow_pos hq₀ (n + 1))
  have hinv_neg : (-(q ^ (n + 1)))⁻¹ < 0 := inv_neg''.mpr hsc_neg
  have hcomp := inClosedLogMeshClass_comp_C_mul_neg (sq_nonneg q) hinv_neg hS
  rwa [comp_C_mul_X_comp_inv _ hsc_neg.ne] at hcomp

/-- **Table 1, Row 10 (`tab:2Q1`) and Section 3.2.1 Eq. (34) (branch $b < 0$)**:
for $0 < q < 1$ and $b < 0$,
${}_1\phi_1(q^{-n}; b; q, x) \in \mathbb{P}_n^q(\mathbb{R}_{<0})$. -/
theorem table_1_row_10_phi11Poly {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hb : b < 0) (n : ℕ) :
    InLogMeshClass q (Set.Iio 0) n (QCalculus.phi11Poly n b q) := by
  have hB_neg : b⁻¹ * q ^ (1 - 2 * (n : ℤ)) < 0 :=
    mul_neg_of_neg_of_pos (inv_neg''.mpr hb) (zpow_pos hq₀ _)
  have hB := (thm_3_6_qBessel_inLogMeshClass hq₀ hq₁ hB_neg n).mono_set Set.Ioo_subset_Ioi_self
  have hbq_neg : b * q ^ n < 0 := mul_neg_of_neg_of_pos hb (pow_pos hq₀ n)
  have hcomp := inLogMeshClass_comp_C_mul_neg hq₀ hbq_neg hB
  have hbridge : (QCalculus.qBesselPoly n (b⁻¹ * q ^ (1 - 2 * (n : ℤ))) q).comp
      (Polynomial.C (b * q ^ n) * Polynomial.X) =
      (QCalculus.phi21Poly n (b⁻¹ * q ^ (1 - (n : ℤ))) 0 q).comp
        (Polynomial.C (b * q ^ (n + 1)) * Polynomial.X) := by
    rw [QCalculus.qBesselPoly_def, Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    · rw [mul_assoc, ← zpow_natCast q n, ← zpow_add₀ hq₀.ne',
        show 1 - 2 * (n : ℤ) + (n : ℤ) = 1 - (n : ℤ) by omega]
    · rw [show q * (b * q ^ n) = b * q ^ (n + 1) by rw [pow_succ]; ring]
  rw [hbridge] at hcomp
  have hb_poch := (TauCeti.qPochhammer_pos (hb.trans zero_lt_one) hq₀.le hq₁.le n).ne'
  have href := QCalculus.phi11Poly_reflect_eq_phi21Poly hq₀.ne' hb.ne hb_poch
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  have hscal_ne : (TauCeti.qPochhammer b q n * q ^ n)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero hb_poch (pow_ne_zero n hq₀.ne'))
  have href_mesh : InLogMeshClass q (Set.Iio 0) n ((QCalculus.phi11Poly n b q).reflect n) := by
    rw [href, inLogMeshClass_C_mul hscal_ne]; exact hcomp
  simpa only [reflect_reflect_self] using inLogMeshClass_reflect_Iio hq₀ href_mesh

/-- Combined Section 3.2.1 Eq. (34) bound: for $0 < q < 1$ and $b < 1$,
${}_1\phi_1(q^{-n}; b; q, x) \in \mathbb{P}_n^q(\mathbb{R}_{<0})$. -/
theorem phi11Poly_inLogMeshClass_of_lt_one {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb : b < 1) (n : ℕ) :
    InLogMeshClass q (Set.Iio 0) n (QCalculus.phi11Poly n b q) := by
  rcases lt_trichotomy b 0 with hneg | rfl | hpos
  · exact table_1_row_10_phi11Poly hq₀ hq₁ hneg n
  · have h := table_1_row_9_phi11Poly hq₀ hq₁ n
    exact ⟨h.1, h.2.trans_lt (by nlinarith)⟩
  · exact (table_1_row_8_phi11Poly hq₀ hq₁ hpos hb n).mono_q (by nlinarith)

/-- **Table 1, Row 6 (`tab:2Q1`)**: for $0 < q < 1$ and $a > q^{1 - n}$,
${}_2\phi_1(q^{-n}, a; 0; q, x) \in \mathbb{P}_n^{q^2}(\mathbb{R}_{<0}) \subset
\mathbb{P}_n^q(\mathbb{R}_{<0})$. -/
theorem table_1_row_6_phi21Poly_qSq {a q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n : ℕ} (ha : q ^ (1 - (n : ℤ)) < a) :
    InLogMeshClass (q ^ 2) (Set.Iio 0) n (QCalculus.phi21Poly n a 0 q) := by
  have ha₀ : 0 < a := (zpow_pos hq₀ _).trans ha
  set b := a⁻¹ * q ^ (1 - (n : ℤ))
  have hb₀ : 0 < b := mul_pos (inv_pos.mpr ha₀) (zpow_pos hq₀ _)
  have hb₁ : b < 1 := by
    rw [show b = a⁻¹ * q ^ (1 - (n : ℤ)) from rfl, inv_mul_lt_iff₀ ha₀, mul_one]; exact ha
  have hrow8 := table_1_row_8_phi11Poly hq₀ hq₁ hb₀ hb₁ n
  have href_mesh := inLogMeshClass_reflect_Iio (sq_pos_of_pos hq₀) hrow8
  have hb_poch := (TauCeti.qPochhammer_pos hb₁ hq₀.le hq₁.le n).ne'
  have href := QCalculus.phi11Poly_reflect_eq_phi21Poly hq₀.ne' hb₀.ne' hb_poch
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  have hb_inv : b⁻¹ * q ^ (1 - (n : ℤ)) = a := by
    simp only [b, mul_inv, inv_inv]; field_simp [zpow_ne_zero _ hq₀.ne']
  rw [hb_inv] at href
  have hscal_ne : (TauCeti.qPochhammer b q n * q ^ n)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero hb_poch (pow_ne_zero n hq₀.ne'))
  rw [href, inLogMeshClass_C_mul hscal_ne] at href_mesh
  have hpos_sc : 0 < b * q ^ (n + 1) := mul_pos hb₀ (pow_pos hq₀ (n + 1))
  have hback := inLogMeshClass_comp_C_mul_pos_Iio (sq_pos_of_pos hq₀) (inv_pos.mpr hpos_sc)
    href_mesh
  rwa [comp_C_mul_X_comp_inv _ hpos_sc.ne'] at hback

/-- **Table 1, Row 6 (`tab:2Q1`)**: for $0 < q < 1$ and $a > q^{1 - n}$,
${}_2\phi_1(q^{-n}, a; 0; q, x) \in \mathbb{P}_n^q(\mathbb{R}_{<0})$. -/
theorem table_1_row_6_phi21Poly {a q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n : ℕ} (ha : q ^ (1 - (n : ℤ)) < a) :
    InLogMeshClass q (Set.Iio 0) n (QCalculus.phi21Poly n a 0 q) :=
  (table_1_row_6_phi21Poly_qSq hq₀ hq₁ ha).mono_q (by nlinarith)

private lemma phi21Poly_strictRootLt_b_fixed_neg_a {b₁ b₂ q u : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₁₀ : 0 < b₁) (hb₁₂ : b₁ < b₂) (hb₂₁ : b₂ < 1) (hu : 0 < u) (n : ℕ) :
    StrictRootLt ((QCalculus.phi21Poly n (-u⁻¹) b₂ q).comp (Polynomial.C q * Polynomial.X))
      ((QCalculus.phi21Poly n (-u⁻¹) b₁ q).comp (Polynomial.C q * Polynomial.X)) := by
  have hb₂₀ : 0 < b₂ := hb₁₀.trans hb₁₂
  have hb₁₁ : b₁ < 1 := hb₁₂.trans hb₂₁
  set a₁ := b₁ / q; set a₂ := b₂ / q
  set c₁ := (-u⁻¹) / (b₁ * q ^ n); set c₂ := (-u⁻¹) / (b₂ * q ^ n)
  have ha₁₀ : 0 < a₁ := div_pos hb₁₀ hq₀
  have ha₂₀ : 0 < a₂ := div_pos hb₂₀ hq₀
  have ha₁₁ : a₁ * q < 1 := by simp only [a₁, div_mul_cancel₀ _ hq₀.ne']; exact hb₁₁
  have ha₂₁ : a₂ * q < 1 := by simp only [a₂, div_mul_cancel₀ _ hq₀.ne']; exact hb₂₁
  have hc₁ : c₁ * q < 1 :=
    (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hu))
      (mul_pos hb₁₀ (pow_pos hq₀ n))) hq₀).trans zero_lt_one
  have hc₂ : c₂ * q < 1 :=
    (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hu))
      (mul_pos hb₂₀ (pow_pos hq₀ n))) hq₀).trans zero_lt_one
  have hrew₁ := littleQJacobiPoly_eq_phi21Poly_comp hq₀.ne' hb₁₀.ne' n (-u⁻¹)
  have hrew₂ := littleQJacobiPoly_eq_phi21Poly_comp hq₀.ne' hb₂₀.ne' n (-u⁻¹)
  rw [← hrew₁, ← hrew₂]
  have hp₁ := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₁₀ ha₁₁ hc₁ n
  have hp₂ := littleQJacobiPoly_hasAllRootsIn_Ioo hq₀ hq₁ ha₂₀ ha₂₁ hc₂ n
  have hprod_w : ∀ (b : ℝ), 0 < b → ∀ m : ℕ,
      TauCeti.qPochhammer (((-u⁻¹) / (b * q ^ n)) * q) q m * b ^ m =
        ∏ j ∈ Finset.range m, (b + u⁻¹ * q ^ ((j + 1 : ℤ) - n)) := fun b hb m ↦ by
    have hbm : b ^ m = ∏ _j ∈ Finset.range m, b := by simp
    rw [TauCeti.qPochhammer_def, hbm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [zpow_sub₀ hq₀.ne', zpow_natCast q n,
      show ((j + 1 : ℤ)) = ((j + 1 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ']
    field_simp [hb.ne', pow_ne_zero n hq₀.ne']; ring
  have hratio_eq : ∀ m : ℕ,
      QCalculus.littleQJacobiWeight a₂ c₂ q m / QCalculus.littleQJacobiWeight a₁ c₁ q m =
        ∏ j ∈ Finset.range m,
          ((b₂ + u⁻¹ * q ^ ((j + 1 : ℤ) - n)) / (b₁ + u⁻¹ * q ^ ((j + 1 : ℤ) - n))) := fun m ↦ by
    simp only [QCalculus.littleQJacobiWeight_def, a₁, a₂, c₁, c₂, div_mul_cancel₀ _ hq₀.ne']
    have hqq := (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le m).ne'
    calc
      TauCeti.qPochhammer (-u⁻¹ / (b₂ * q ^ n) * q) q m / TauCeti.qPochhammer q q m * b₂ ^ m /
          (TauCeti.qPochhammer (-u⁻¹ / (b₁ * q ^ n) * q) q m / TauCeti.qPochhammer q q m * b₁ ^ m)
          = (TauCeti.qPochhammer (-u⁻¹ / (b₂ * q ^ n) * q) q m * b₂ ^ m) /
              (TauCeti.qPochhammer (-u⁻¹ / (b₁ * q ^ n) * q) q m * b₁ ^ m) := by
            field_simp [hqq]
      _ = (∏ j ∈ Finset.range m, (b₂ + u⁻¹ * q ^ ((j + 1 : ℤ) - n))) /
            (∏ j ∈ Finset.range m, (b₁ + u⁻¹ * q ^ ((j + 1 : ℤ) - n))) := by
          rw [hprod_w b₂ hb₂₀ m, hprod_w b₁ hb₁₀ m]
      _ = ∏ j ∈ Finset.range m,
            ((b₂ + u⁻¹ * q ^ ((j + 1 : ℤ) - n)) / (b₁ + u⁻¹ * q ^ ((j + 1 : ℤ) - n))) :=
          (Finset.prod_div_distrib _ _).symm
  have hmono : StrictMono (fun m : ℕ ↦
      ∏ j ∈ Finset.range m,
        ((b₂ + u⁻¹ * q ^ ((j + 1 : ℤ) - n)) / (b₁ + u⁻¹ * q ^ ((j + 1 : ℤ) - n)))) :=
    strictMono_nat_of_lt_succ fun m ↦ by
      rw [Finset.prod_range_succ]
      have hpos_prod : 0 < ∏ j ∈ Finset.range m,
          ((b₂ + u⁻¹ * q ^ ((j + 1 : ℤ) - n)) / (b₁ + u⁻¹ * q ^ ((j + 1 : ℤ) - n))) :=
        Finset.prod_pos fun j _ ↦ div_pos (add_pos hb₂₀ (mul_pos (inv_pos.mpr hu) (zpow_pos hq₀ _)))
          (add_pos hb₁₀ (mul_pos (inv_pos.mpr hu) (zpow_pos hq₀ _)))
      have hfac : 1 < (b₂ + u⁻¹ * q ^ ((m + 1 : ℤ) - n)) / (b₁ + u⁻¹ * q ^ ((m + 1 : ℤ) - n)) :=
        (one_lt_div (add_pos hb₁₀ (mul_pos (inv_pos.mpr hu) (zpow_pos hq₀ _)))).mpr (by linarith)
      exact lt_mul_of_one_lt_right hpos_prod hfac
  refine ⟨hp₂.ne_zero, hp₁.ne_zero, hp₂.splits, hp₁.splits,
    hp₂.natDegree_eq.trans hp₁.natDegree_eq.symm, fun i hi₂ hi₁ ↦ ?_⟩
  exact Polynomial.discrete_markov_root_strictAnti (pow_right_strictAnti₀ hq₀ hq₁).injective
    (hasDiscreteMoments_littleQJacobi hq₀ hq₁ ha₁₀ ha₁₁ hc₁)
    (hasDiscreteMoments_littleQJacobi hq₀ hq₁ ha₂₀ ha₂₁ hc₂)
    (fun j k hjk ↦ by
      rw [hratio_eq k, hratio_eq j]
      exact hmono ((pow_right_strictAnti₀ hq₀ hq₁).lt_iff_gt.mp hjk))
    hp₁.natDegree_eq hp₂.natDegree_eq
    (discretePolyFunctional_littleQJacobi_orthog hq₀ hq₁ ha₁₀ ha₁₁ hc₁ n)
    (discretePolyFunctional_littleQJacobi_orthog hq₀ hq₁ ha₂₀ ha₂₁ hc₂ n) hi₁ hi₂

private lemma tendsto_coeff_phi21Poly_comp_neg_phi11Poly {b q : ℝ} (n : ℕ)
    {j : ℕ} (hjn : j ≤ n) :
    Tendsto (fun u : ℝ ↦
        ((QCalculus.phi21Poly n (-u⁻¹) b q).comp (Polynomial.C (-u) * Polynomial.X)).coeff j)
      (𝓝[>] (0 : ℝ)) (𝓝 ((QCalculus.phi11Poly n b q).coeff j)) := by
  have hprod_eq : ∀ u : ℝ, 0 < u →
      TauCeti.qPochhammer (-u⁻¹) q j * (-u) ^ j =
        (-1 : ℝ) ^ j * ∏ i ∈ Finset.range j, (u + q ^ i) := fun u hu ↦ by
    have huj : u ^ j = ∏ _i ∈ Finset.range j, u := by simp
    rw [show (-u : ℝ) = (-1) * u by ring, mul_pow, mul_left_comm, TauCeti.qPochhammer_def,
      huj, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    field_simp [hu.ne']; ring
  let c : ℝ := TauCeti.qPochhammer ((q ^ n)⁻¹) q j /
    (TauCeti.qPochhammer b q j * TauCeti.qPochhammer q q j) * (-1 : ℝ) ^ j
  have hcont : Continuous (fun u : ℝ ↦ c * ∏ i ∈ Finset.range j, (u + q ^ i)) := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h0 : c * ∏ i ∈ Finset.range j, ((0 : ℝ) + q ^ i) = (QCalculus.phi11Poly n b q).coeff j := by
    simp only [zero_add, prod_pow_range_eq_choose_two, QCalculus.coeff_phi11Poly, hjn, ↓reduceIte,
      c]
    ring
  rw [h0] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [coeff_comp_C_mul_X, QCalculus.coeff_phi21Poly]
  simp only [hjn, ↓reduceIte]
  have hp := hprod_eq u (Set.mem_Ioi.mp hu)
  dsimp only [c]
  calc
    TauCeti.qPochhammer ((q ^ n)⁻¹) q j /
        (TauCeti.qPochhammer b q j * TauCeti.qPochhammer q q j) *
        (-1 : ℝ) ^ j * ∏ i ∈ Finset.range j, (u + q ^ i)
        = TauCeti.qPochhammer ((q ^ n)⁻¹) q j /
            (TauCeti.qPochhammer b q j * TauCeti.qPochhammer q q j) *
            (TauCeti.qPochhammer (-u⁻¹) q j * (-u) ^ j) := by rw [mul_assoc, ← hp]
    _ = _ := by ring

/-- **Section 3.2.1, Eq. (35) (repaired domain $0 \le b < 1$)**: for $0 < q < 1$, $0 \le b < 1$,
and $q^2 \le t < 1$,
${}_1\phi_1(q^{-n}; t b; q, x) \preccurlyeq {}_1\phi_1(q^{-n}; b; q, x)$. -/
theorem phi11Poly_weakInterlaces_nonneg_b {b q t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 ≤ b) (hb₁ : b < 1) (ht₀ : q ^ 2 ≤ t) (ht₁ : t < 1) (n : ℕ) :
    WeakInterlaces (QCalculus.phi11Poly n (t * b) q) (QCalculus.phi11Poly n b q) := by
  rcases eq_or_lt_of_le hb₀ with rfl | hb_pos
  · simp only [mul_zero]
    have h0 := (table_1_row_9_phi11Poly hq₀ hq₁ n).1
    exact ⟨h0.ne_zero, h0.ne_zero, h0.splits, h0.splits, Or.inl rfl, fun _ _ _ ↦ le_rfl,
      fun k hk hk1 ↦ sortedRootsAsc_monotone hk hk1 (Nat.le_succ k)⟩
  · have ht_pos : 0 < t := (sq_pos_of_pos hq₀).trans_le ht₀
    have htb₀ : 0 < t * b := mul_pos ht_pos hb_pos
    have htb_lt : t * b < b := mul_lt_of_lt_one_left hb_pos ht₁
    have htb₁ : t * b < 1 := htb_lt.trans hb₁
    have hq2b₀ : 0 < q ^ 2 * b := mul_pos (sq_pos_of_pos hq₀) hb_pos
    have hq2b_le : q ^ 2 * b ≤ t * b := mul_le_mul_of_nonneg_right ht₀ hb_pos.le
    have hP₀ := (table_1_row_8_phi11Poly hq₀ hq₁ htb₀ htb₁ n).1
    have hQ₀ := (table_1_row_8_phi11Poly hq₀ hq₁ hb_pos hb₁ n).1
    refine tendsto_nhdsWithin_weakInterlaces_both
      (P := fun u ↦ (QCalculus.phi21Poly n (-u⁻¹) (t * b) q).comp
        (Polynomial.C (-u) * Polynomial.X))
      (Q := fun u ↦ (QCalculus.phi21Poly n (-u⁻¹) b q).comp (Polynomial.C (-u) * Polynomial.X))
      ?_ ?_ ?_ hP₀.ne_zero hP₀.natDegree_eq hQ₀.ne_zero hQ₀.natDegree_eq
      (fun j hjn ↦ tendsto_coeff_phi21Poly_comp_neg_phi11Poly n hjn)
      (fun j hjn ↦ tendsto_coeff_phi21Poly_comp_neg_phi11Poly n hjn)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : 0 < u := Set.mem_Ioi.mp hu
      have hrow := (table_1_row_1_phi21Poly hq₀ hq₁ htb₀ htb₁ n
        ((neg_neg_of_pos (inv_pos.mpr hu')).trans (mul_pos htb₀ (zpow_pos hq₀ _)))).1
      rw [← length_sortedRootsAsc_of_splits
          (comp_C_mul_X_splits hrow.splits (neg_ne_zero.mpr hu'.ne')),
        show Polynomial.C (-u) * Polynomial.X =
          (Polynomial.C u * Polynomial.X).comp (-Polynomial.X) by simp [Polynomial.mul_comp],
        ← Polynomial.comp_assoc, sortedRootsAsc_comp_neg (comp_C_mul_X_splits hrow.splits hu'.ne'),
        List.length_map, List.length_reverse, sortedRootsAsc_comp_C_mul_pos hrow.splits hu',
        List.length_map, length_sortedRootsAsc_of_splits hrow.splits, hrow.natDegree_eq]
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : 0 < u := Set.mem_Ioi.mp hu
      have hrow := (table_1_row_1_phi21Poly hq₀ hq₁ hb_pos hb₁ n
        ((neg_neg_of_pos (inv_pos.mpr hu')).trans (mul_pos hb_pos (zpow_pos hq₀ _)))).1
      rw [← length_sortedRootsAsc_of_splits
          (comp_C_mul_X_splits hrow.splits (neg_ne_zero.mpr hu'.ne')),
        show Polynomial.C (-u) * Polynomial.X =
          (Polynomial.C u * Polynomial.X).comp (-Polynomial.X) by simp [Polynomial.mul_comp],
        ← Polynomial.comp_assoc, sortedRootsAsc_comp_neg (comp_C_mul_X_splits hrow.splits hu'.ne'),
        List.length_map, List.length_reverse, sortedRootsAsc_comp_C_mul_pos hrow.splits hu',
        List.length_map, length_sortedRootsAsc_of_splits hrow.splits, hrow.natDegree_eq]
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : 0 < u := Set.mem_Ioi.mp hu
      have hPR := phi21Poly_strictRootLt_b_fixed_neg_a hq₀ hq₁ htb₀ htb_lt hb₁ hu' n
      have hRβ : RootLe
          ((QCalculus.phi21Poly n (-u⁻¹) (t * b) q).comp (Polynomial.C q * Polynomial.X))
          ((QCalculus.phi21Poly n (-u⁻¹) (q ^ 2 * b) q).comp (Polynomial.C q * Polynomial.X)) := by
        rcases eq_or_lt_of_le hq2b_le with heq | hlt
        · rw [heq]; exact rootLe_refl hPR.2.1 hPR.2.2.2.1
        · exact (phi21Poly_strictRootLt_b_fixed_neg_a hq₀ hq₁ hq2b₀ hlt htb₁ hu' n).rootLe
      have hαβ : StrictInterlaces
          ((QCalculus.phi21Poly n (-u⁻¹) b q).comp (Polynomial.C q * Polynomial.X))
          ((QCalculus.phi21Poly n (-u⁻¹) (q ^ 2 * b) q).comp (Polynomial.C q * Polynomial.X)) := by
        set c₀ := (-u⁻¹) / (q ^ 2 * b * q ^ n)
        have hA₀ : 0 < b / q := div_pos hb_pos hq₀
        have hA₁ : (b / q) * q < 1 := by rwa [div_mul_cancel₀ b hq₀.ne']
        have hc₀ : c₀ * q < 1 :=
          (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hu'))
            (mul_pos hq2b₀ (pow_pos hq₀ n))) hq₀).trans zero_lt_one
        have h32 := thm_3_2_ii hq₀ hq₁ hA₀ hA₁ hc₀ n
        have hL : QCalculus.littleQJacobiPoly n (b / q) (q ^ 2 * c₀) q =
            (QCalculus.phi21Poly n (-u⁻¹) b q).comp (Polynomial.C q * Polynomial.X) := by
          rw [show q ^ 2 * c₀ = (-u⁻¹) / (b * q ^ n) by
            simp only [c₀]; field_simp [hq₀.ne', hb_pos.ne', pow_ne_zero n hq₀.ne']]
          exact littleQJacobiPoly_eq_phi21Poly_comp hq₀.ne' hb_pos.ne' n (-u⁻¹)
        have hR : QCalculus.littleQJacobiPoly n (q ^ 2 * (b / q)) c₀ q =
            (QCalculus.phi21Poly n (-u⁻¹) (q ^ 2 * b) q).comp (Polynomial.C q * Polynomial.X) := by
          rw [← mul_div_assoc]
          exact littleQJacobiPoly_eq_phi21Poly_comp hq₀.ne' hq2b₀.ne' n (-u⁻¹)
        rwa [hL, hR] at h32
      have hdeg_eq : ((QCalculus.phi21Poly n (-u⁻¹) (q ^ 2 * b) q).comp
          (Polynomial.C q * Polynomial.X)).natDegree =
          ((QCalculus.phi21Poly n (-u⁻¹) b q).comp (Polynomial.C q * Polynomial.X)).natDegree :=
        (hPR.2.2.2.2.1.trans hRβ.2.2.2.2.1).symm
      have hint := strictInterlaces_of_sandwich (rootLe_refl hPR.1 hPR.2.2.1) hPR hRβ hαβ hdeg_eq
      have hneg := strictInterlaces_comp_C_mul_neg hPR.2.2.2.2.1 hint
        (div_neg_of_neg_of_pos (neg_neg_of_pos hu') hq₀)
      have hcomp_eq : ∀ f : ℝ[X],
          (f.comp (Polynomial.C q * Polynomial.X)).comp (Polynomial.C (-u / q) * Polynomial.X) =
            f.comp (Polynomial.C (-u) * Polynomial.X) := fun f ↦ by
        rw [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          ← mul_assoc, ← Polynomial.C_mul, mul_div_cancel₀ (-u) hq₀.ne']
      rwa [hcomp_eq, hcomp_eq] at hneg

/-- **Section 3.2.1, Eq. (36)**: for $0 < q < 1$, $b < 0$, and $q^2 \le t < 1$,
${}_1\phi_1(q^{-n}; b; q, x) \preccurlyeq {}_1\phi_1(q^{-n}; t^{-1} b; q, t^{-1} x)$. -/
theorem phi11Poly_weakInterlaces_neg_b {b q t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb : b < 0) (ht₀ : q ^ 2 ≤ t) (ht₁ : t < 1) (n : ℕ) :
    WeakInterlaces (QCalculus.phi11Poly n b q)
      ((QCalculus.phi11Poly n (t⁻¹ * b) q).comp (Polynomial.C t⁻¹ * Polynomial.X)) := by
  have ht_pos : 0 < t := (sq_pos_of_pos hq₀).trans_le ht₀
  have hB_neg : b⁻¹ * q ^ (1 - 2 * (n : ℤ)) < 0 :=
    mul_neg_of_neg_of_pos (inv_neg''.mpr hb) (zpow_pos hq₀ _)
  have hB_int := thm_3_6_qBessel_weakInterlaces hq₀ hq₁ hB_neg ht₀ ht₁ n
  have hB_deg1 := QCalculus.natDegree_qBesselPoly_real hq₀ hq₁ hB_neg n
  have hB_deg2 := QCalculus.natDegree_qBesselPoly_real hq₀ hq₁
    (mul_neg_of_pos_of_neg ht_pos hB_neg) n
  have hbq_neg : b * q ^ n < 0 := mul_neg_of_neg_of_pos hb (pow_pos hq₀ n)
  have hneg_int := weakInterlaces_comp_C_mul_neg (by rw [hB_deg1, hB_deg2]) hB_int hbq_neg
  have hbridge1 : (QCalculus.qBesselPoly n (b⁻¹ * q ^ (1 - 2 * (n : ℤ))) q).comp
      (Polynomial.C (b * q ^ n) * Polynomial.X) =
      Polynomial.C (TauCeti.qPochhammer b q n * q ^ n) * (QCalculus.phi11Poly n b q).reflect n := by
    have hb_poch := (TauCeti.qPochhammer_pos (hb.trans zero_lt_one) hq₀.le hq₁.le n).ne'
    have href := QCalculus.phi11Poly_reflect_eq_phi21Poly hq₀.ne' hb.ne hb_poch
      (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
    rw [href, ← mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ (mul_ne_zero hb_poch (pow_ne_zero n hq₀.ne')), Polynomial.C_1, one_mul,
      QCalculus.qBesselPoly_def, Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    · rw [mul_assoc, ← zpow_natCast q n, ← zpow_add₀ hq₀.ne',
        show 1 - 2 * (n : ℤ) + (n : ℤ) = 1 - (n : ℤ) by omega]
    · rw [show q * (b * q ^ n) = b * q ^ (n + 1) by rw [pow_succ]; ring]
  have htb_neg : t⁻¹ * b < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr ht_pos) hb
  have hbridge2 : (QCalculus.qBesselPoly n (t * (b⁻¹ * q ^ (1 - 2 * (n : ℤ)))) q).comp
      (Polynomial.C (b * q ^ n) * Polynomial.X) =
      Polynomial.C (TauCeti.qPochhammer (t⁻¹ * b) q n * q ^ n * t ^ n) *
        ((QCalculus.phi11Poly n (t⁻¹ * b) q).comp (Polynomial.C t⁻¹ * Polynomial.X)).reflect n := by
    have htb_poch := (TauCeti.qPochhammer_pos (htb_neg.trans zero_lt_one) hq₀.le hq₁.le n).ne'
    have hdeg_tb : (QCalculus.phi11Poly n (t⁻¹ * b) q).natDegree ≤ n := by
      rw [QCalculus.phi11Poly_def]; exact QCalculus.natDegree_qHypergeomPoly_le n _ _ _
    have href := QCalculus.phi11Poly_reflect_eq_phi21Poly hq₀.ne' htb_neg.ne htb_poch
      (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
    rw [reflect_comp_C_mul_X hdeg_tb (inv_ne_zero ht_pos.ne'), inv_inv, href,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.comp_assoc, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp]
    simp only [← mul_assoc, ← Polynomial.C_mul]
    have hsc1 : TauCeti.qPochhammer (t⁻¹ * b) q n * q ^ n * t ^ n * (t⁻¹) ^ n *
        (TauCeti.qPochhammer (t⁻¹ * b) q n * q ^ n)⁻¹ = 1 := by
      set P := TauCeti.qPochhammer (t⁻¹ * b) q n
      have hP : P ≠ 0 := htb_poch
      rw [inv_pow]; field_simp [hP, pow_ne_zero n hq₀.ne', pow_ne_zero n ht_pos.ne']
    rw [hsc1, Polynomial.C_1, one_mul, QCalculus.qBesselPoly_def, Polynomial.comp_assoc,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    · rw [mul_assoc, mul_assoc, ← zpow_natCast q n, ← zpow_add₀ hq₀.ne',
        show 1 - 2 * (n : ℤ) + (n : ℤ) = 1 - (n : ℤ) by omega, mul_inv, inv_inv, mul_assoc]
    · rw [show q * (b * q ^ n) = t⁻¹ * b * q ^ (n + 1) * t by
        rw [pow_succ]; field_simp [ht_pos.ne']]
  rw [hbridge1, hbridge2] at hneg_int
  have hsc1_ne : TauCeti.qPochhammer b q n * q ^ n ≠ 0 :=
    mul_ne_zero (TauCeti.qPochhammer_pos (hb.trans zero_lt_one) hq₀.le hq₁.le n).ne'
      (pow_ne_zero n hq₀.ne')
  have hsc2_ne : TauCeti.qPochhammer (t⁻¹ * b) q n * q ^ n * t ^ n ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (TauCeti.qPochhammer_pos (htb_neg.trans zero_lt_one) hq₀.le hq₁.le n).ne'
      (pow_ne_zero n hq₀.ne')) (pow_ne_zero n ht_pos.ne')
  have href_int := (hneg_int.C_mul_left (inv_ne_zero hsc2_ne)).C_mul_right (inv_ne_zero hsc1_ne)
  rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hsc2_ne, Polynomial.C_1, one_mul,
    ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hsc1_ne, Polynomial.C_1, one_mul] at href_int
  have hrow10_b := table_1_row_10_phi11Poly hq₀ hq₁ hb n
  have hrow10_tb := inLogMeshClass_comp_C_mul_pos_Iio hq₀ (inv_pos.mpr ht_pos)
    (table_1_row_10_phi11Poly hq₀ hq₁ htb_neg n)
  have href_b := inLogMeshClass_reflect_Iio hq₀ hrow10_b
  have href_tb := inLogMeshClass_reflect_Iio hq₀ hrow10_tb
  have hfin := weakInterlaces_reflect_of_neg href_tb.1.natDegree_eq href_b.1.natDegree_eq
    (fun z hz ↦ href_tb.1.root_mem hz) (fun z hz ↦ href_b.1.root_mem hz) href_int
  simpa only [reflect_reflect_self] using hfin

end Phi11Zeros

/-! ### Section 3.2.3: Zeros and interlacing of ${}_2\phi_0$ polynomials (Table 1 Row 7) -/

section Phi20Zeros

/-- **Table 1, Row 7 (`tab:2Q1`)**: for $0 < q < 1$ and $a > q^{1 - n}$,
${}_2\phi_0(q^{-n}, a; -; q, x) \in \mathbb{P}_n^q(\mathbb{R}_{>0})$. -/
theorem table_1_row_7_phi20Poly {a q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n : ℕ} (ha : q ^ (1 - (n : ℤ)) < a) :
    InLogMeshClass q (Set.Ioi 0) n (QCalculus.phi20Poly n a q) := by
  have ha₀ : 0 < a := (zpow_pos hq₀ _).trans ha
  set b' := a⁻¹ * q ^ (1 - (n : ℤ))
  have hb'₀ : 0 < b' := mul_pos (inv_pos.mpr ha₀) (zpow_pos hq₀ _)
  have hb'₁ : b' < 1 := by
    rw [show b' = a⁻¹ * q ^ (1 - (n : ℤ)) from rfl, inv_mul_lt_iff₀ ha₀, mul_one]; exact ha
  have hrow1 := (table_1_row_1_phi21Poly hq₀ hq₁ hb'₀ hb'₁ n
    (mul_pos hb'₀ (zpow_pos hq₀ _))).mono_set Set.Ioo_subset_Ioi_self
  have hc_pos : 0 < q ^ (n + 1) / a := div_pos (pow_pos hq₀ (n + 1)) ha₀
  have hcomp := inLogMeshClass_comp_C_mul_pos hq₀ hc_pos Set.Subset.rfl Set.Subset.rfl
    (fun r hr ↦ mul_pos (inv_pos.mpr hc_pos) hr) hrow1
  have ha_poch := qPochhammer_ne_zero_of_gt_zpow hq₀ hq₁ ha
  have href := QCalculus.phi20Poly_reflect_eq_phi21Poly hq₀.ne' ha₀.ne' ha_poch
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  have hscal_ne : (q ^ (n ^ 2))⁻¹ * TauCeti.qPochhammer a q n ≠ 0 :=
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ hq₀.ne')) ha_poch
  have href_mesh : InLogMeshClass q (Set.Ioi 0) n ((QCalculus.phi20Poly n a q).reflect n) := by
    rw [href, inLogMeshClass_C_mul hscal_ne]; exact hcomp
  simpa only [reflect_reflect_self] using inLogMeshClass_reflect_Ioi hq₀ Set.Subset.rfl
    Set.Subset.rfl (fun _ hr ↦ inv_pos.mpr hr) href_mesh

/-- **Section 3.2.3 interlacing**: for $0 < q < 1$, $a > q^{1 - n}$, and $q^2 \le t < 1$,
${}_2\phi_0(q^{-n}, t^{-1} a; -; q, t x) \prec {}_2\phi_0(q^{-n}, a; -; q, x)$. -/
theorem phi20Poly_strictInterlaces {a q t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n : ℕ} (ha : q ^ (1 - (n : ℤ)) < a) (ht₀ : q ^ 2 ≤ t) (ht₁ : t < 1) :
    StrictInterlaces ((QCalculus.phi20Poly n (t⁻¹ * a) q).comp (Polynomial.C t * Polynomial.X))
      (QCalculus.phi20Poly n a q) := by
  have ha₀ : 0 < a := (zpow_pos hq₀ _).trans ha
  have ht_pos : 0 < t := (sq_pos_of_pos hq₀).trans_le ht₀
  have ha_t : q ^ (1 - (n : ℤ)) < t⁻¹ * a :=
    ha.trans (lt_inv_mul_iff₀ ht_pos |>.mpr (mul_lt_of_lt_one_left ha₀ ht₁))
  have ha_t₀ : 0 < t⁻¹ * a := mul_pos (inv_pos.mpr ht_pos) ha₀
  set b' := a⁻¹ * q ^ (1 - (n : ℤ))
  have hb'₀ : 0 < b' := mul_pos (inv_pos.mpr ha₀) (zpow_pos hq₀ _)
  have hb'₁ : b' < 1 := by
    rw [show b' = a⁻¹ * q ^ (1 - (n : ℤ)) from rfl, inv_mul_lt_iff₀ ha₀, mul_one]; exact ha
  have h21 := phi21Poly_strictInterlaces_nonneg_a hq₀ hq₁ hb'₀ hb'₁ n le_rfl
    (mul_pos hb'₀ (zpow_pos hq₀ _)) (by nlinarith) le_rfl ht₀ ht₁.le
    (by rw [one_mul]; exact ht₁.ne) (Or.inr ht₁)
  simp only [mul_zero] at h21
  have hc_pos : 0 < q ^ (n + 1) / a := div_pos (pow_pos hq₀ (n + 1)) ha₀
  have h21_sc := strictInterlaces_comp_C_mul_pos h21 hc_pos
  have ha_poch := qPochhammer_ne_zero_of_gt_zpow hq₀ hq₁ ha
  have hat_poch := qPochhammer_ne_zero_of_gt_zpow hq₀ hq₁ ha_t
  have hqn_poch := (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  have href1 := QCalculus.phi20Poly_reflect_eq_phi21Poly hq₀.ne' ha₀.ne' ha_poch hqn_poch
  have href2 := QCalculus.phi20Poly_reflect_eq_phi21Poly hq₀.ne' ha_t₀.ne' hat_poch hqn_poch
  have hL : (QCalculus.phi21Poly n 0 b' q).comp (Polynomial.C (q ^ (n + 1) / a) * Polynomial.X) =
      Polynomial.C (q ^ (n ^ 2) * (TauCeti.qPochhammer a q n)⁻¹) *
        (QCalculus.phi20Poly n a q).reflect n := by
    rw [href1, ← mul_assoc, ← Polynomial.C_mul]
    have h1 : q ^ (n ^ 2) * (TauCeti.qPochhammer a q n)⁻¹ *
        ((q ^ (n ^ 2))⁻¹ * TauCeti.qPochhammer a q n) = 1 := by
      field_simp [pow_ne_zero _ hq₀.ne', ha_poch]
    rw [h1, Polynomial.C_1, one_mul]
  have hR : (QCalculus.phi21Poly n 0 (t * b') q).comp
        (Polynomial.C (q ^ (n + 1) / a) * Polynomial.X) =
      Polynomial.C (q ^ (n ^ 2) * (TauCeti.qPochhammer (t⁻¹ * a) q n)⁻¹ * (t ^ n)⁻¹) *
        ((QCalculus.phi20Poly n (t⁻¹ * a) q).comp (Polynomial.C t * Polynomial.X)).reflect n := by
    have hdeg_t : (QCalculus.phi20Poly n (t⁻¹ * a) q).natDegree ≤ n := by
      rw [QCalculus.phi20Poly_def]; exact QCalculus.natDegree_qHypergeomPoly_le n _ _ _
    rw [reflect_comp_C_mul_X hdeg_t ht_pos.ne', href2, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    simp only [← mul_assoc, ← Polynomial.C_mul]
    have h1 : q ^ (n ^ 2) * (TauCeti.qPochhammer (t⁻¹ * a) q n)⁻¹ * (t ^ n)⁻¹ * t ^ n *
        (q ^ (n ^ 2))⁻¹ * TauCeti.qPochhammer (t⁻¹ * a) q n = 1 := by
      set P := TauCeti.qPochhammer (t⁻¹ * a) q n
      have hP : P ≠ 0 := hat_poch
      field_simp [pow_ne_zero _ hq₀.ne', hP, pow_ne_zero n ht_pos.ne']
    rw [h1, Polynomial.C_1, one_mul]
    congr 2
    · simp only [b', mul_inv, inv_inv, mul_assoc]
    · rw [show q ^ (n + 1) / a = q ^ (n + 1) / (t⁻¹ * a) * t⁻¹ by
        field_simp [ht_pos.ne', ha₀.ne']]
  rw [hL, hR] at h21_sc
  have hsc1 : q ^ (n ^ 2) * (TauCeti.qPochhammer a q n)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq₀.ne') (inv_ne_zero ha_poch)
  have hsc2 : q ^ (n ^ 2) * (TauCeti.qPochhammer (t⁻¹ * a) q n)⁻¹ * (t ^ n)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq₀.ne') (inv_ne_zero hat_poch))
      (inv_ne_zero (pow_ne_zero n ht_pos.ne'))
  have href_int := (h21_sc.C_mul_left (inv_ne_zero hsc1)).C_mul_right (inv_ne_zero hsc2)
  rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hsc1, Polynomial.C_1, one_mul,
    ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hsc2, Polynomial.C_1, one_mul] at href_int
  have hm1 := inLogMeshClass_reflect_Ioi hq₀ Set.Subset.rfl Set.Subset.rfl
    (fun _ hr ↦ inv_pos.mpr hr) (table_1_row_7_phi20Poly hq₀ hq₁ ha)
  have hm2 := inLogMeshClass_reflect_Ioi hq₀ Set.Subset.rfl Set.Subset.rfl
    (fun _ hr ↦ inv_pos.mpr hr) (inLogMeshClass_comp_C_mul_pos hq₀ ht_pos Set.Subset.rfl
      Set.Subset.rfl (fun r hr ↦ mul_pos (inv_pos.mpr ht_pos) hr)
      (table_1_row_7_phi20Poly hq₀ hq₁ ha_t))
  have hfin := strictInterlaces_reflect_of_pos hm1.1.natDegree_eq hm2.1.natDegree_eq
    (fun z hz ↦ hm1.1.root_mem hz) (fun z hz ↦ hm2.1.root_mem hz) href_int
  simpa only [reflect_reflect_self] using hfin

end Phi20Zeros

end Papers.arxiv_2506_05492
