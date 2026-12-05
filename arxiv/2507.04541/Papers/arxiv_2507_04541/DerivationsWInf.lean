module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, Iryna Kashuba,
   "Derivations of Lie Algebras of Vector Fields in Infinitely Many Variables",
   arXiv:2507.04541, https://arxiv.org/abs/2507.04541. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Derivation.Basic
public import Papers.arxiv_2507_04541.Defs
public import Papers.arxiv_2507_04541.SlInfModules
public import Papers.arxiv_2507_04541.DerivationsWX

/-!
# Sections 3–4 and Main Theorems: Derivations of W_∞(F), W_fin(F), and W_X(F)

This module formalizes Sections 3 and 4 together with the main theorems on derivations of the
Lie algebras of vector fields $W_\infty(\mathbb{F})$, $W_{\mathrm{fin}}(\mathbb{F})$, and
$W_X(\mathbb{F})$ over a field `F` of characteristic zero (`[Field F] [CharZero F]`):

1. Characterization of elements of $\widetilde{W}$ mapped into $\widetilde{W}_X$ by
   $\mathfrak{sl}_\infty(\mathbb{F})$ (`lemma7_slInf_maps_into_wtildeX`).
2. The subalgebra $L = \sum_i \mathbb{F} \partial_i + \mathfrak{gl}_\infty(\mathbb{F})$
   (`LSub`) and vanishing of $H^1(L, \widetilde{W}_X)$ (`lemma8_firstCohomology_lSub_eq_zero`).
3. Mapping into $\widetilde{W}_{\mathrm{fin}}$ (`lemma9_slInf_maps_into_wtildeFin`) and extension
   of derivations from $L$ to $W_\infty(\mathbb{F})$ (`lemma10_eq_zero_of_restrict_lSub_eq_zero`).
4. Main derivation theorems for $W_\infty(\mathbb{F})$, $W_{\mathrm{fin}}(\mathbb{F})$, and
   $W_X(\mathbb{F})$ (`wInf_deriv_to_wX_inner`, `theo1_derivations_wInf`,
   `lemma11_centralizer_wInf_in_wtilde`, `theo2_derivations_wFin`, `theo3_derivations_wX`).

All definitions and results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_04541.lemma7_slInf_maps_into_wtildeX`
- `Papers.arxiv_2507_04541.LSub`, `Papers.arxiv_2507_04541.lSub_eq_lieSpan`,
  `Papers.arxiv_2507_04541.partialOpWInf_mem_lSub`,
  `Papers.arxiv_2507_04541.elemVecWInf_mem_lSub`,
  `Papers.arxiv_2507_04541.glInf_le_lSub`, `Papers.arxiv_2507_04541.slInf_le_lSub`,
  `Papers.arxiv_2507_04541.lSub_induction`
- `Papers.arxiv_2507_04541.lemma8_firstCohomology_lSub_eq_zero`
- `Papers.arxiv_2507_04541.lemma9_slInf_maps_into_wtildeFin`
- `Papers.arxiv_2507_04541.lemma10_eq_zero_of_restrict_lSub_eq_zero`
- `Papers.arxiv_2507_04541.wInf_deriv_to_wX_inner`
- `Papers.arxiv_2507_04541.theo1_derivations_wInf`
- `Papers.arxiv_2507_04541.lemma11_centralizer_wInf_in_wtilde`
- `Papers.arxiv_2507_04541.theo2_derivations_wFin`
- `Papers.arxiv_2507_04541.theo3_derivations_wX`

## Source correspondence

Formalizes `\label{Lemma7}`, and `\label{Theo3}` (Sections 3–4 and
lines 76–82, 279–612) of `new_paper1-3.tex` (`arXiv:2507.04541`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04541

open scoped BigOperators Papers.arxiv_2507_04541

/-! ### Private Polynomial, Formal Power Series, and Operator Helpers -/

private lemma coeff_X_mul_series {F : Type*} [CommRing F] (j : ℕ) (f : SeriesX F) (m : ℕ →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.X j * f) =
      if 1 ≤ m j then MvPowerSeries.coeff (m - Finsupp.single j 1) f else 0 := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
  simp [Finsupp.single_le_iff]

private lemma coeff_pderiv_series {F : Type*} [CommRing F] (i : ℕ) (f : SeriesX F) (m : ℕ →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.pderiv i f) =
      MvPowerSeries.coeff (m + Finsupp.single i 1) f * ((m i + 1 : ℕ) : F) := by
  rw [MvPowerSeries.coeff_pderiv]; simp

private lemma isPoly_iff_finite_support {F : Type*} [CommRing F] (f : SeriesX F) :
    (∃ p : PolyX F, (p : SeriesX F) = f) ↔
      {m : ℕ →₀ ℕ | MvPowerSeries.coeff m f ≠ 0}.Finite := by
  classical
  constructor
  · rintro ⟨p, rfl⟩
    refine p.support.finite_toSet.subset fun m hm ↦ ?_
    simpa [MvPolynomial.coeff_coe] using hm
  · intro hfin
    refine ⟨∑ m ∈ hfin.toFinset, MvPolynomial.monomial m (MvPowerSeries.coeff m f), ?_⟩
    ext m
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : MvPowerSeries.coeff m f = 0
    · rw [hm]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hbm
      · subst hbm; exact hm
      · rfl
    · refine (Finset.sum_eq_single m (fun b _ hbm ↦ ?_) (fun h ↦ ?_)).trans (by simp)
      · exact ite_eq_right_iff.mpr fun h ↦ (hbm h).elim
      · exact (h (hfin.mem_toFinset.mpr hm)).elim

private lemma isPoly_of_subset {F : Type*} [CommRing F] {f g : SeriesX F}
    (hf : ∃ p : PolyX F, (p : SeriesX F) = f)
    (hsub : ∀ m, MvPowerSeries.coeff m g ≠ 0 → MvPowerSeries.coeff m f ≠ 0) :
    ∃ p : PolyX F, (p : SeriesX F) = g :=
  (isPoly_iff_finite_support g).mpr (((isPoly_iff_finite_support f).mp hf).subset hsub)

private lemma isPoly_of_X_mul {F : Type*} [CommRing F] {j : ℕ} {g : SeriesX F}
    (h : ∃ p : PolyX F, (p : SeriesX F) = MvPowerSeries.X j * g) :
    ∃ p : PolyX F, (p : SeriesX F) = g := by
  rw [isPoly_iff_finite_support] at h ⊢
  refine Set.Finite.of_finite_image (f := fun m : ℕ →₀ ℕ ↦ m + Finsupp.single j 1)
    (h.subset ?_) (fun _ _ _ _ heq ↦ add_right_cancel heq)
  rintro _ ⟨m, hm, rfl⟩
  change MvPowerSeries.coeff (m + Finsupp.single j 1) (MvPowerSeries.X j * g) ≠ 0
  rw [coeff_X_mul_series]
  have hj : 1 ≤ ((m + Finsupp.single j 1 : ℕ →₀ ℕ) j) := by simp
  rwa [ite_eq_left_iff.mpr (fun hc ↦ (hc hj).elim), add_tsub_cancel_right]

private lemma isPoly_zero {F : Type*} [CommRing F] : ∃ p : PolyX F, (p : SeriesX F) = 0 :=
  ⟨0, MvPolynomial.coe_zero⟩

private lemma isPoly_add {F : Type*} [CommRing F] {f g : SeriesX F}
    (hf : ∃ p : PolyX F, (p : SeriesX F) = f) (hg : ∃ p : PolyX F, (p : SeriesX F) = g) :
    ∃ p : PolyX F, (p : SeriesX F) = f + g := by
  obtain ⟨pf, rfl⟩ := hf; obtain ⟨pg, rfl⟩ := hg; exact ⟨pf + pg, MvPolynomial.coe_add pf pg⟩

private lemma isPoly_neg {F : Type*} [CommRing F] {f : SeriesX F}
    (hf : ∃ p : PolyX F, (p : SeriesX F) = f) : ∃ p : PolyX F, (p : SeriesX F) = -f := by
  obtain ⟨pf, rfl⟩ := hf
  exact ⟨-pf, by rw [← neg_one_smul F pf, MvPolynomial.coe_smul, neg_one_smul]⟩

private lemma isPoly_sub {F : Type*} [CommRing F] {f g : SeriesX F}
    (hf : ∃ p : PolyX F, (p : SeriesX F) = f) (hg : ∃ p : PolyX F, (p : SeriesX F) = g) :
    ∃ p : PolyX F, (p : SeriesX F) = f - g := by
  rw [sub_eq_add_neg]; exact isPoly_add hf (isPoly_neg hg)

private lemma isPoly_mul {F : Type*} [CommRing F] {f g : SeriesX F}
    (hf : ∃ p : PolyX F, (p : SeriesX F) = f) (hg : ∃ p : PolyX F, (p : SeriesX F) = g) :
    ∃ p : PolyX F, (p : SeriesX F) = f * g := by
  obtain ⟨pf, rfl⟩ := hf; obtain ⟨pg, rfl⟩ := hg; exact ⟨pf * pg, MvPolynomial.coe_mul pf pg⟩

private lemma isPoly_X {F : Type*} [CommRing F] (j : ℕ) :
    ∃ p : PolyX F, (p : SeriesX F) = MvPowerSeries.X j :=
  ⟨MvPolynomial.X j, MvPolynomial.coe_X j⟩

private lemma isPoly_pderiv {F : Type*} [CommRing F] (i : ℕ) {f : SeriesX F}
    (hf : ∃ p : PolyX F, (p : SeriesX F) = f) :
    ∃ p : PolyX F, (p : SeriesX F) = MvPowerSeries.pderiv i f := by
  obtain ⟨pf, rfl⟩ := hf; exact ⟨MvPolynomial.pderiv i pf, (MvPowerSeries.pderiv_coe pf).symm⟩

private lemma wtildeX_component_isPoly {F : Type*} [Field F] {w : Wtilde F}
    (hw : w ∈ WtildeX F) (i : ℕ) : ∃ p : PolyX F, (p : SeriesX F) = w i := by
  obtain ⟨D, rfl⟩ := (mem_wtildeX_iff w).mp hw
  exact ⟨D (MvPolynomial.X i), (toWtilde_apply D i).symm⟩

private lemma isPoly_components_mem_wtildeX {F : Type*} [Field F] {w : Wtilde F}
    (hw : ∀ i : ℕ, ∃ p : PolyX F, (p : SeriesX F) = w i) : w ∈ WtildeX F := by
  choose p hp using hw
  refine (mem_wtildeX_iff w).mpr ⟨mkWX p, wtilde_ext fun i ↦ ?_⟩
  rw [toWtilde_apply, mkWX_X, hp i]

private lemma seriesX_X_mul_cancel {F : Type*} [CommRing F] {j : ℕ} {f g : SeriesX F}
    (h : MvPowerSeries.X j * f = MvPowerSeries.X j * g) : f = g := by
  ext m
  have hm := congrArg (MvPowerSeries.coeff (m + Finsupp.single j 1)) h
  rw [coeff_X_mul_series, coeff_X_mul_series] at hm
  simpa using hm

private lemma pderiv_series_eq_zero_iff_coeff_zero {F : Type*} [Field F] [CharZero F]
    (i : ℕ) (f : SeriesX F) :
    MvPowerSeries.pderiv i f = 0 ↔ ∀ m : ℕ →₀ ℕ, m i ≠ 0 → MvPowerSeries.coeff m f = 0 := by
  constructor
  · intro hf m hm
    have hc := congrArg (MvPowerSeries.coeff (m - Finsupp.single i 1)) hf
    rw [MvPowerSeries.coeff_zero, coeff_pderiv_series, Finsupp.sub_add_single_one_cancel hm] at hc
    exact (mul_eq_zero.mp hc).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  · intro h
    ext m
    rw [MvPowerSeries.coeff_zero, coeff_pderiv_series,
      h _ (by simp : ((m + Finsupp.single i 1 : ℕ →₀ ℕ) i) ≠ 0), zero_mul]

private lemma seriesX_eq_C_of_forall_pderiv_eq_zero {F : Type*} [Field F] [CharZero F]
    {f : SeriesX F} (hf : ∀ i : ℕ, MvPowerSeries.pderiv i f = 0) :
    f = MvPowerSeries.C (MvPowerSeries.coeff 0 f) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp [MvPowerSeries.coeff_C]
  · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm
    rw [(pderiv_series_eq_zero_iff_coeff_zero i f).mp (hf i) m hi]
    simp [MvPowerSeries.coeff_C, hm]

private lemma pderiv_poly_eq_zero_iff_notMem_vars {F : Type*} [Field F] [CharZero F]
    {i : ℕ} {p : PolyX F} :
    MvPolynomial.pderiv i p = 0 ↔ i ∉ p.vars := by
  refine ⟨fun hp hi ↦ ?_, MvPolynomial.pderiv_eq_zero_of_notMem_vars⟩
  obtain ⟨d, hd, hdi⟩ := (MvPolynomial.mem_vars_iff_mem_support i).mp hi
  let m : ℕ →₀ ℕ := d - Finsupp.single i 1
  have hdm : m + Finsupp.single i 1 = d :=
    Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hdi)
  have hcoeff : (MvPolynomial.pderiv i p).coeff m = 0 := by simp [hp]
  rw [MvPolynomial.coeff_pderiv, hdm, ← Nat.cast_succ] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hd)
    ((mul_eq_zero.mp hcoeff).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))

private lemma poly_eq_C_of_vars_empty {F : Type*} [CommRing F] {p : PolyX F}
    (hp : p.vars = ∅) : p = MvPolynomial.C (p.coeff 0) := by
  classical
  conv_lhs => rw [p.as_sum]
  have hsub : p.support ⊆ {0} := fun m hm ↦ Finset.mem_singleton.mpr <| Finsupp.ext fun i ↦ by
    by_contra hi
    have hmem : i ∈ p.vars :=
      (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩
    rw [hp] at hmem
    exact Finset.notMem_empty i hmem
  rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [MvPolynomial.notMem_support_iff.mp hm])]
  simp

private lemma poly_eq_C_of_forall_pderiv_eq_zero {F : Type*} [Field F] [CharZero F]
    {p : PolyX F} (hp : ∀ i : ℕ, MvPolynomial.pderiv i p = 0) :
    p = MvPolynomial.C (p.coeff 0) :=
  poly_eq_C_of_vars_empty (Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
    (pderiv_poly_eq_zero_iff_notMem_vars.mp (hp i)) hi)

private lemma mkWX_single_apply {F : Type*} [CommRing F] (i : ℕ) (g p : PolyX F) :
    mkWX (Pi.single i g) p = g * MvPolynomial.pderiv i p := by
  classical
  rw [wx_apply]
  by_cases hi : i ∈ p.vars
  · refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ (h hi).elim)).trans ?_
    · simp [Pi.single_eq_of_ne hj]
    · simp [mul_comm]
  · rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [Pi.single_eq_of_ne hji]

private lemma partialOp_apply {F : Type*} [CommRing F] (i : ℕ) (p : PolyX F) :
    partialOp (F := F) i p = MvPolynomial.pderiv i p := by
  classical
  rw [wx_apply]
  by_cases hi : i ∈ p.vars
  · refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun h ↦ (h hi).elim)).trans ?_
    · simp [partialOp_X, Ne.symm hj]
    · simp [partialOp_X]
  · rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hi]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
    simp [partialOp_X, hji]

private lemma elemVec_apply {F : Type*} [CommRing F] (i j : ℕ) (p : PolyX F) :
    elemVec (F := F) i j p = MvPolynomial.X i * MvPolynomial.pderiv j p := by
  have h : elemVec (F := F) i j = mkWX (Pi.single j (MvPolynomial.X i)) :=
    wx_ext fun k ↦ by rw [elemVec_X, mkWX_X, Pi.single_apply]
  rw [h, mkWX_single_apply]

private lemma monomVec_apply {F : Type*} [CommRing F] (m : ℕ →₀ ℕ) (i : ℕ) (p : PolyX F) :
    monomVec (F := F) m i p = MvPolynomial.monomial m 1 * MvPolynomial.pderiv i p := by
  have h : monomVec (F := F) m i = mkWX (Pi.single i (MvPolynomial.monomial m 1)) :=
    wx_ext fun k ↦ by rw [monomVec_X, mkWX_X, Pi.single_apply]
  rw [h, mkWX_single_apply]

private lemma X_mul_monomial_one {F : Type*} [CommRing F] (n : ℕ) (s : ℕ →₀ ℕ) :
    MvPolynomial.X n * MvPolynomial.monomial s (1 : F) =
      MvPolynomial.monomial (Finsupp.single n 1 + s) 1 := by
  rw [← pow_one (MvPolynomial.X n), ← MvPolynomial.monomial_single_add]

private lemma lie_partialOpWInf_wtilde_apply {F : Type*} [Field F] (i : ℕ) (w : Wtilde F)
    (l : ℕ) : ⁅partialOpWInf F i, w⁆ l = MvPowerSeries.pderiv i (w l) := by
  rw [show partialOpWInf F i = ⟨partialOp i, partialOp_mem_wInf i⟩ from
    Subtype.ext (partialOpWInf_coe F i), lie_partialOp_wtilde_apply]

private lemma lie_elemVecWInf_wtilde_apply {F : Type*} [Field F] (j i : ℕ) (w : Wtilde F)
    (l : ℕ) : ⁅elemVecWInf F j i, w⁆ l =
      MvPowerSeries.X j * MvPowerSeries.pderiv i (w l) - (if l = i then w j else 0) := by
  rw [show elemVecWInf F j i = ⟨elemVec j i, elemVec_mem_wInf j i⟩ from
    Subtype.ext (elemVecWInf_coe F j i), lie_elemVec_wtilde_apply]

private lemma neg_lie_elemVecWInf_wtilde_apply_self {F : Type*} [Field F] (j i : ℕ)
    (w : Wtilde F) :
    (-⁅elemVecWInf F j i, w⁆) i = w j - MvPowerSeries.X j * MvPowerSeries.pderiv i (w i) := by
  rw [show elemVecWInf F j i = ⟨elemVec j i, elemVec_mem_wInf j i⟩ from
    Subtype.ext (elemVecWInf_coe F j i), neg_lie_elemVec_wtilde_apply_self]

private lemma neg_lie_cartanVecWInf_wtilde_apply {F : Type*} [Field F] (i j : ℕ)
    (w : Wtilde F) (l : ℕ) :
    (-⁅cartanVecWInf F i j, w⁆) l =
      (if l = i then w i else 0) - (if l = j then w j else 0) +
        (MvPowerSeries.X j * MvPowerSeries.pderiv j (w l) -
          MvPowerSeries.X i * MvPowerSeries.pderiv i (w l)) := by
  rw [show cartanVecWInf F i j = ⟨cartanVec i j, cartanVec_mem_wInf i j⟩ from
    Subtype.ext (cartanVecWInf_coe F i j), neg_lie_cartanVec_wtilde_apply]

/-! ### Section 3: Lemma 7 -/

/-- If `slInf F` maps `w : Wtilde F` into `WtildeX F`, then `w` differs from `a • eulerVec F`
by an element of `WtildeX F`, for some `a : SeriesX F` all of whose partial derivatives are
polynomials. -/
theorem lemma7_slInf_maps_into_wtildeX {F : Type*} [Field F] [CharZero F] (w : Wtilde F)
    (hw : ∀ x : slInf F, ⁅x, w⁆ ∈ WtildeX F) :
    ∃ (a : SeriesX F) (w' : Wtilde F),
      w' ∈ WtildeX F ∧ w = a • eulerVec F + w' ∧
        ∀ i : ℕ, ∃ p : PolyX F, MvPowerSeries.pderiv i a = (p : SeriesX F) := by
  have hpderiv_ne : ∀ i k : ℕ, i ≠ k →
      ∃ p : PolyX F, (p : SeriesX F) = MvPowerSeries.pderiv i (w k) := by
    intro i k hik
    let j : ℕ := i + 1
    let x : slInf F := ⟨elemVecWInf F j i, elemVecWInf_mem_slInf (Nat.succ_ne_self i)⟩
    have hcomp := wtildeX_component_isPoly (hw x) k
    rw [lie_slInf_wtilde_eq, lie_elemVecWInf_wtilde_apply,
      ite_eq_right_iff.mpr (fun h ↦ (hik h.symm).elim), sub_zero] at hcomp
    exact isPoly_of_X_mul hcomp
  have hwi_sub : ∀ i : ℕ,
      ∃ p : PolyX F, (p : SeriesX F) = w i - MvPowerSeries.X i * MvPowerSeries.pderiv i (w i) := by
    intro i
    let j : ℕ := i + 1
    let x : slInf F := ⟨cartanVecWInf F i j, cartanVecWInf_mem_slInf i j⟩
    have hcomp := wtildeX_component_isPoly ((WtildeX F).neg_mem (hw x)) i
    rw [wtilde_neg_apply, lie_slInf_wtilde_eq, ← wtilde_neg_apply,
      neg_lie_cartanVecWInf_wtilde_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_self i h.symm).elim), sub_zero] at hcomp
    have hx : w i + (MvPowerSeries.X j * MvPowerSeries.pderiv j (w i) -
        MvPowerSeries.X i * MvPowerSeries.pderiv i (w i)) =
        (w i - MvPowerSeries.X i * MvPowerSeries.pderiv i (w i)) +
          MvPowerSeries.X j * MvPowerSeries.pderiv j (w i) := by ring
    rw [hx] at hcomp
    have ht2 := isPoly_mul (isPoly_X j) (hpderiv_ne j i (Nat.succ_ne_self i))
    simpa only [add_sub_cancel_right] using isPoly_sub hcomp ht2
  have hsplit_i : ∀ i : ℕ, ∃ (g p : SeriesX F),
      MvPowerSeries.pderiv i g = 0 ∧ (∃ q : PolyX F, (q : SeriesX F) = p) ∧
        w i = MvPowerSeries.X i * g + p := by
    intro i
    let fbar : SeriesX F := fun m ↦ if m i = 0 then MvPowerSeries.coeff m (w i) else 0
    let hi : SeriesX F := fun m ↦ MvPowerSeries.coeff (m + Finsupp.single i 1) (w i)
    have hfbar_c (m : ℕ →₀ ℕ) : MvPowerSeries.coeff m fbar =
        if m i = 0 then MvPowerSeries.coeff m (w i) else 0 := rfl
    have hwi_eq : w i = MvPowerSeries.X i * hi + fbar := by
      ext m
      rw [map_add, coeff_X_mul_series, hfbar_c]
      by_cases hmi : 1 ≤ m i
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hmi).elim),
          ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
        change MvPowerSeries.coeff m (w i) =
          MvPowerSeries.coeff ((m - Finsupp.single i 1) + Finsupp.single i 1) (w i)
        rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmi)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hmi h).elim), zero_add,
          ite_eq_left_iff.mpr (fun h ↦ by omega)]
    have hpfbar : MvPowerSeries.pderiv i fbar = 0 :=
      (pderiv_series_eq_zero_iff_coeff_zero i fbar).mpr fun m hm ↦ by
        rw [hfbar_c, ite_eq_right_iff.mpr (fun h ↦ (hm h).elim)]
    have hsub_eq : w i - MvPowerSeries.X i * MvPowerSeries.pderiv i (w i) =
        fbar - MvPowerSeries.X i * (MvPowerSeries.X i * MvPowerSeries.pderiv i hi) := by
      conv_lhs => rw [hwi_eq]
      rw [map_add, (MvPowerSeries.pderiv i).leibniz, MvPowerSeries.pderiv_X_self,
        hpfbar, add_zero, smul_eq_mul, smul_eq_mul]
      ring
    have hdiff_poly := hwi_sub i
    rw [hsub_eq] at hdiff_poly
    have hdisj : ∀ m, MvPowerSeries.coeff m fbar ≠ 0 →
        MvPowerSeries.coeff m (MvPowerSeries.X i *
          (MvPowerSeries.X i * MvPowerSeries.pderiv i hi)) = 0 := fun m hm ↦ by
      have hm0 : m i = 0 := by
        by_contra hne
        exact hm (by rw [hfbar_c, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)])
      rw [coeff_X_mul_series]
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    have hfbar_poly : ∃ q : PolyX F, (q : SeriesX F) = fbar :=
      isPoly_of_subset hdiff_poly fun m hm ↦ by rwa [map_sub, hdisj m hm, sub_zero]
    have hpderiv_hi_poly : ∃ q : PolyX F, (q : SeriesX F) = MvPowerSeries.pderiv i hi :=
      isPoly_of_X_mul <| isPoly_of_X_mul <| by
        simpa only [sub_sub_cancel_left, neg_neg] using
          isPoly_neg (isPoly_sub hdiff_poly hfbar_poly)
    let gi : SeriesX F := fun m ↦ if m i = 0 then MvPowerSeries.coeff m hi else 0
    let hi' : SeriesX F := fun m ↦ if m i = 0 then 0 else MvPowerSeries.coeff m hi
    have hgi_c (m : ℕ →₀ ℕ) : MvPowerSeries.coeff m gi =
        if m i = 0 then MvPowerSeries.coeff m hi else 0 := rfl
    have hhi'_c (m : ℕ →₀ ℕ) : MvPowerSeries.coeff m hi' =
        if m i = 0 then 0 else MvPowerSeries.coeff m hi := rfl
    have hhi_eq : hi = hi' + gi := by
      ext m; rw [map_add, hhi'_c, hgi_c]; split_ifs <;> simp
    have hpgi : MvPowerSeries.pderiv i gi = 0 :=
      (pderiv_series_eq_zero_iff_coeff_zero i gi).mpr fun m hm ↦ by
        rw [hgi_c, ite_eq_right_iff.mpr (fun h ↦ (hm h).elim)]
    have hhi'_poly : ∃ q : PolyX F, (q : SeriesX F) = hi' := by
      have hnz_mi : ∀ {m}, MvPowerSeries.coeff m hi' ≠ 0 → 1 ≤ m i := fun {m} hm ↦
        Nat.pos_of_ne_zero fun h ↦
          hm (by rw [hhi'_c, ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim)])
      rw [isPoly_iff_finite_support] at hpderiv_hi_poly ⊢
      refine Set.Finite.of_finite_image (f := fun m : ℕ →₀ ℕ ↦ m - Finsupp.single i 1)
        (hpderiv_hi_poly.subset ?_) fun m₁ hm₁ m₂ hm₂ heq ↦ ?_
      · rintro _ ⟨m, hm, rfl⟩
        have hnz : MvPowerSeries.coeff m hi ≠ 0 := fun hc ↦ hm (by rw [hhi'_c, hc, ite_self])
        change MvPowerSeries.coeff (m - Finsupp.single i 1) (MvPowerSeries.pderiv i hi) ≠ 0
        rw [coeff_pderiv_series, Finsupp.sub_add_single_one_cancel (Nat.ne_of_gt (hnz_mi hm))]
        exact mul_ne_zero hnz (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      · have heq' := congrArg (· + Finsupp.single i 1) heq
        rwa [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (hnz_mi hm₁)),
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (hnz_mi hm₂))] at heq'
    refine ⟨gi, MvPowerSeries.X i * hi' + fbar, hpgi,
      isPoly_add (isPoly_mul (isPoly_X i) hhi'_poly) hfbar_poly, ?_⟩
    rw [hwi_eq, hhi_eq, mul_add]; ring
  choose g p hpg hp_poly hw_split using hsplit_i
  let w'' : Wtilde F := fun i ↦ MvPowerSeries.X i * g i
  have hw_sub_w'' : w - w'' ∈ WtildeX F := isPoly_components_mem_wtildeX fun i ↦ by
    obtain ⟨q, hq⟩ := hp_poly i
    exact ⟨q, by rw [wtilde_sub_apply, hw_split i]; dsimp only [w'']; rw [hq]; ring⟩
  have hw''_slInf : ∀ x : slInf F, ⁅x, w''⁆ ∈ WtildeX F := fun x ↦ by
    rw [show w'' = w - (w - w'') from (sub_sub_cancel w w'').symm, lie_sub]
    refine (WtildeX F).sub_mem (hw x) ?_
    rw [lie_slInf_wtilde_eq]
    exact (mem_wtildeXLieSubmodule_iff _).mp
      ((WtildeXLieSubmodule F).lie_mem ((mem_wtildeXLieSubmodule_iff _).mpr hw_sub_w''))
  have hdiff_poly : ∀ j i : ℕ, ∃ q : PolyX F, (q : SeriesX F) = g j - g i := fun j i ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [sub_self] using isPoly_zero
    · let x : slInf F := ⟨elemVecWInf F j i, elemVecWInf_mem_slInf hji⟩
      have hcomp := wtildeX_component_isPoly ((WtildeX F).neg_mem (hw''_slInf x)) i
      rw [wtilde_neg_apply, lie_slInf_wtilde_eq, ← wtilde_neg_apply,
        neg_lie_elemVecWInf_wtilde_apply_self] at hcomp
      have hx : w'' j - MvPowerSeries.X j * MvPowerSeries.pderiv i (w'' i) =
          MvPowerSeries.X j * (g j - g i) := by
        dsimp only [w'']
        rw [(MvPowerSeries.pderiv i).leibniz, MvPowerSeries.pderiv_X_self, hpg i,
          smul_eq_mul, smul_eq_mul]
        ring
      rw [hx] at hcomp
      exact isPoly_of_X_mul hcomp
  let a : SeriesX F := g 0
  let w' : Wtilde F := w - a • eulerVec F
  have hw'_mem : w' ∈ WtildeX F := by
    have hw''_sub : w'' - a • eulerVec F ∈ WtildeX F := isPoly_components_mem_wtildeX fun i ↦ by
      rw [wtilde_sub_apply, Pi.smul_apply, eulerVec_apply, smul_eq_mul]
      dsimp only [w'']
      rw [show MvPowerSeries.X i * g i - a * MvPowerSeries.X i =
        MvPowerSeries.X i * (g i - a) by ring]
      exact isPoly_mul (isPoly_X i) (hdiff_poly i 0)
    rw [show w' = (w - w'') + (w'' - a • eulerVec F) by dsimp only [w']; abel]
    exact (WtildeX F).add_mem hw_sub_w'' hw''_sub
  refine ⟨a, w', hw'_mem, (add_sub_cancel (a • eulerVec F) w).symm, fun i ↦ ?_⟩
  let j : ℕ := i + 1
  let x : slInf F := ⟨elemVecWInf F j i, elemVecWInf_mem_slInf (Nat.succ_ne_self i)⟩
  have hlie_a : ⁅x, a • eulerVec F⁆ ∈ WtildeX F := by
    rw [show a • eulerVec F = w - w' by dsimp only [w']; abel, lie_sub]
    refine (WtildeX F).sub_mem (hw x) ?_
    rw [lie_slInf_wtilde_eq]
    exact (mem_wtildeXLieSubmodule_iff _).mp
      ((WtildeXLieSubmodule F).lie_mem ((mem_wtildeXLieSubmodule_iff _).mpr hw'_mem))
  have hcomp := wtildeX_component_isPoly hlie_a j
  rw [lie_slInf_wtilde_eq, lie_elemVecWInf_wtilde_apply,
    ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_self i h).elim), sub_zero, Pi.smul_apply,
    eulerVec_apply, smul_eq_mul, (MvPowerSeries.pderiv i).leibniz,
    MvPowerSeries.pderiv_X_of_ne (Nat.succ_ne_self i), smul_zero, zero_add, smul_eq_mul] at hcomp
  obtain ⟨p, hp⟩ := isPoly_of_X_mul (isPoly_of_X_mul hcomp)
  exact ⟨p, hp.symm⟩

/-! ### Section 3: Subalgebra `LSub` and Lemma 8 -/

/-- The Lie subalgebra
$L = \sum_{i=1}^\infty \mathbb{F} \frac{\partial}{\partial x_i} + \mathfrak{gl}_\infty(\mathbb{F})$
inside $W_\infty(\mathbb{F})$. -/
noncomputable def LSub (F : Type*) [Field F] : LieSubalgebra F (WInf F) :=
  LieSubalgebra.lieSpan F (WInf F)
    (Set.range (partialOpWInf F) ∪ Set.range (fun p : ℕ × ℕ ↦ elemVecWInf F p.1 p.2))

theorem lSub_eq_lieSpan (F : Type*) [Field F] :
    LSub F = LieSubalgebra.lieSpan F (WInf F)
      (Set.range (partialOpWInf F) ∪ Set.range (fun p : ℕ × ℕ ↦ elemVecWInf F p.1 p.2)) := by
  rw [LSub]

theorem partialOpWInf_mem_lSub (F : Type*) [Field F] (i : ℕ) :
    partialOpWInf F i ∈ LSub F :=
  LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)

theorem elemVecWInf_mem_lSub (F : Type*) [Field F] (i j : ℕ) :
    elemVecWInf F i j ∈ LSub F :=
  LieSubalgebra.subset_lieSpan (Or.inr ⟨(i, j), rfl⟩)

theorem glInf_le_lSub (F : Type*) [Field F] : glInf F ≤ LSub F := by
  rw [glInf_eq_lieSpan, LieSubalgebra.lieSpan_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact elemVecWInf_mem_lSub F i j

theorem slInf_le_lSub (F : Type*) [Field F] : slInf F ≤ LSub F :=
  (slInf_le_glInf F).trans (glInf_le_lSub F)

theorem lSub_induction {F : Type*} [Field F] {p : WInf F → Prop}
    (h_partial : ∀ i : ℕ, p (partialOpWInf F i))
    (h_elem : ∀ i j : ℕ, p (elemVecWInf F i j))
    (h_zero : p 0) (h_add : ∀ x y, p x → p y → p (x + y))
    (h_smul : ∀ (c : F) x, p x → p (c • x))
    (h_lie : ∀ x y, p x → p y → p ⁅x, y⁆)
    {x : WInf F} (hx : x ∈ LSub F) : p x := by
  rw [lSub_eq_lieSpan] at hx
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · exact h_partial i
    · exact h_elem i j
  | zero => exact h_zero
  | add x y _ _ hpx hpy => exact h_add x y hpx hpy
  | smul c x _ hpx => exact h_smul c x hpx
  | lie x y _ _ hpx hpy => exact h_lie x y hpx hpy

private lemma lie_partialOp_elemVec {F : Type*} [Field F] (i p q : ℕ) :
    ⁅partialOp (F := F) i, elemVec (F := F) p q⁆ =
      if i = p then partialOp (F := F) q else 0 := by
  refine wx_ext fun k ↦ ?_
  rw [lie_wx_X, elemVec_X, partialOp_X]
  have h1 : partialOp (F := F) i (if k = q then MvPolynomial.X p else 0) =
      if k = q then (if i = p then 1 else 0) else 0 := by
    by_cases hkq : k = q <;> simp [hkq, partialOp_X]
  have h2 : elemVec (F := F) p q (if i = k then (1 : PolyX F) else 0) = 0 := by
    split_ifs <;> simp [Derivation.map_one_eq_zero]
  rw [h1, h2, sub_zero]
  by_cases hip : i = p <;> by_cases hkq : k = q <;> simp [hip, hkq, Ne.symm]

private lemma lie_partialOp_partialOp {F : Type*} [Field F] (i j : ℕ) :
    ⁅partialOp (F := F) i, partialOp (F := F) j⁆ = 0 := by
  refine wx_ext fun k ↦ ?_
  rw [lie_wx_X, partialOp_X, partialOp_X]
  split_ifs <;> simp

private lemma lie_lSub_wtildeX_coe {F : Type*} [Field F] (x : LSub F)
    (w : WtildeXLieSubmodule F) :
    ((⁅x, w⁆ : WtildeXLieSubmodule F) : Wtilde F) = ⁅(x : WInf F), (w : Wtilde F)⁆ := by
  rw [LieSubalgebra.coe_bracket_of_module (L' := LSub F) x w, LieSubmodule.coe_bracket]

private lemma lSub_deriv_lie_val {F : Type*} [Field F]
    (d : LieDerivation F (LSub F) (WtildeXLieSubmodule F))
    {a b : WInf F} (ha : a ∈ LSub F) (hb : b ∈ LSub F) :
    (d ⟨⁅a, b⁆, (LSub F).lie_mem ha hb⟩).1 =
      ⁅a, (d ⟨b, hb⟩).1⁆ - ⁅b, (d ⟨a, ha⟩).1⁆ := by
  have h : (⟨⁅a, b⁆, (LSub F).lie_mem ha hb⟩ : LSub F) = ⁅(⟨a, ha⟩ : LSub F), ⟨b, hb⟩⁆ := rfl
  rw [h, d.apply_lie_eq_sub]
  change (⁅(⟨a, ha⟩ : LSub F), d ⟨b, hb⟩⁆ : WtildeXLieSubmodule F).1 -
    (⁅(⟨b, hb⟩ : LSub F), d ⟨a, ha⟩⁆ : WtildeXLieSubmodule F).1 = _
  rw [lie_lSub_wtildeX_coe, lie_lSub_wtildeX_coe]

private lemma lSub_deriv_comm_eq_zero {F : Type*} [Field F]
    (d : LieDerivation F (LSub F) (WtildeXLieSubmodule F))
    {a b : WInf F} (ha : a ∈ LSub F) (hb : b ∈ LSub F)
    (hcomm : ⁅a, b⁆ = 0) (hdb : d ⟨b, hb⟩ = 0) :
    ⁅b, (d ⟨a, ha⟩).1⁆ = 0 := by
  have hv := lSub_deriv_lie_val d ha hb
  have h0 : (⟨⁅a, b⁆, (LSub F).lie_mem ha hb⟩ : LSub F) = 0 := Subtype.ext hcomm
  rw [h0, map_zero, show (0 : WtildeXLieSubmodule F).1 = 0 from rfl, hdb,
    show (0 : WtildeXLieSubmodule F).1 = 0 from rfl, lie_zero, zero_sub] at hv
  exact neg_eq_zero.mp hv.symm

private lemma lSub_deriv_eq_zero_of_generators {F : Type*} [Field F]
    (d : LieDerivation F (LSub F) (WtildeXLieSubmodule F))
    (h_partial : ∀ i : ℕ, d ⟨partialOpWInf F i, partialOpWInf_mem_lSub F i⟩ = 0)
    (h_elem : ∀ i j : ℕ, d ⟨elemVecWInf F i j, elemVecWInf_mem_lSub F i j⟩ = 0) :
    d = 0 := by
  refine LieDerivation.ext fun x ↦
    (lSub_induction (p := fun z ↦ ∃ hz : z ∈ LSub F, d ⟨z, hz⟩ = 0)
      (fun i ↦ ⟨partialOpWInf_mem_lSub F i, h_partial i⟩)
      (fun i j ↦ ⟨elemVecWInf_mem_lSub F i j, h_elem i j⟩)
      ⟨(LSub F).zero_mem, map_zero d⟩
      (fun a b ⟨ha_m, ha⟩ ⟨hb_m, hb⟩ ↦ ⟨(LSub F).add_mem ha_m hb_m, by
        change d (⟨a, ha_m⟩ + ⟨b, hb_m⟩) = 0; rw [map_add, ha, hb, add_zero]⟩)
      (fun c a ⟨ha_m, ha⟩ ↦ ⟨(LSub F).smul_mem c ha_m, by
        change d (c • ⟨a, ha_m⟩) = 0; rw [map_smul, ha, smul_zero]⟩)
      (fun a b ⟨ha_m, ha⟩ ⟨hb_m, hb⟩ ↦ ⟨(LSub F).lie_mem ha_m hb_m, by
        change d ⁅(⟨a, ha_m⟩ : LSub F), ⟨b, hb_m⟩⁆ = 0
        rw [d.apply_lie_eq_sub, ha, hb, lie_zero, lie_zero, sub_self]⟩) x.2).2

private lemma lie_partialOp_eulerVec {F : Type*} [Field F] (i : ℕ) :
    ⁅partialOpWInf F i, eulerVec F⁆ = toWtilde F (partialOp i) := by
  refine wtilde_ext fun l ↦ ?_
  rw [lie_partialOpWInf_wtilde_apply, eulerVec_apply, toWtilde_apply, partialOp_X]
  by_cases hil : i = l <;> simp [hil, Ne.symm]

private lemma lemma8_a_isPoly {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (LSub F) (WtildeXLieSubmodule F))
    {w₀ : Wtilde F} (hw₀ : ∀ x : slInf F, ⁅x, w₀⁆ = (d ⟨x.1, slInf_le_lSub F x.2⟩).1)
    {a : SeriesX F} {w' : Wtilde F} (hw' : w' ∈ WtildeX F) (hw_eq : w₀ = a • eulerVec F + w')
    (ha_pderiv : ∀ i : ℕ, ∃ p : PolyX F, MvPowerSeries.pderiv i a = (p : SeriesX F)) :
    ∃ p : PolyX F, (p : SeriesX F) = a := by
  let z : Wtilde F :=
    (d ⟨partialOpWInf F 0, partialOpWInf_mem_lSub F 0⟩).1 - ⁅partialOpWInf F 0, w₀⁆
  have hz_lie : ∀ p q : ℕ, p ≠ 0 → q ≠ p → ⁅elemVecWInf F p q, z⁆ = 0 := by
    intro p q hp0 hqp
    have hcomm : ⁅partialOpWInf F 0, elemVecWInf F p q⁆ = 0 := Subtype.ext <| by
      rw [LieSubalgebra.coe_bracket, partialOpWInf_coe, elemVecWInf_coe, lie_partialOp_elemVec,
        ite_eq_right_iff.mpr (fun h ↦ (hp0 h.symm).elim), ZeroMemClass.coe_zero]
    have hv := lSub_deriv_lie_val d (partialOpWInf_mem_lSub F 0) (elemVecWInf_mem_lSub F p q)
    rw [show (⟨⁅partialOpWInf F 0, elemVecWInf F p q⁆, _⟩ : LSub F) = 0 from Subtype.ext hcomm,
      map_zero, show (0 : WtildeXLieSubmodule F).1 = 0 from rfl,
      ← hw₀ ⟨elemVecWInf F p q, elemVecWInf_mem_slInf hqp.symm⟩, lie_slInf_wtilde_eq,
      leibniz_lie, hcomm, zero_lie, zero_add] at hv
    dsimp only [z]; rw [lie_sub, sub_eq_zero]; exact (sub_eq_zero.mp hv.symm).symm
  have hz0_eq : ∃ P : PolyX F, z 0 = (P : SeriesX F) - a := by
    have hdp := wtildeX_component_isPoly ((mem_wtildeXLieSubmodule_iff _).mp
      (d ⟨partialOpWInf F 0, partialOpWInf_mem_lSub F 0⟩).2) 0
    have hwp := wtildeX_component_isPoly ((mem_wtildeXLieSubmodule_iff _).mp
      ((WtildeXLieSubmodule F).lie_mem (x := partialOpWInf F 0)
        ((mem_wtildeXLieSubmodule_iff _).mpr hw'))) 0
    obtain ⟨pa0, hpa0⟩ := ha_pderiv 0
    have ha_br : ⁅partialOpWInf F 0, a • eulerVec F⁆ 0 =
        MvPowerSeries.X 0 * MvPowerSeries.pderiv 0 a + a := by
      rw [lie_partialOpWInf_wtilde_apply, Pi.smul_apply, eulerVec_apply, smul_eq_mul,
        (MvPowerSeries.pderiv 0).leibniz, MvPowerSeries.pderiv_X_self, smul_eq_mul, smul_eq_mul]
      ring
    obtain ⟨P, hP⟩ := isPoly_sub hdp (isPoly_add (isPoly_mul (isPoly_X 0) ⟨pa0, hpa0.symm⟩) hwp)
    refine ⟨P, ?_⟩
    dsimp only [z]; rw [wtilde_sub_apply, hw_eq, lie_add, wtilde_add_apply, ha_br, hP]; ring
  obtain ⟨P, hPz0⟩ := hz0_eq
  have hpderiv0_z0 : ∃ Q : PolyX F, (Q : SeriesX F) = MvPowerSeries.pderiv 0 (z 0) := by
    obtain ⟨pa0, hpa0⟩ := ha_pderiv 0
    rw [hPz0, map_sub]
    exact isPoly_sub (isPoly_pderiv 0 ⟨P, rfl⟩) ⟨pa0, hpa0.symm⟩
  by_contra ha_not_poly
  have hz0_not_poly : ¬ (∃ p : PolyX F, (p : SeriesX F) = z 0) := by
    rintro ⟨p, hp⟩
    apply ha_not_poly
    rw [show a = (P : SeriesX F) - z 0 by rw [hPz0]; ring]
    exact isPoly_sub ⟨P, rfl⟩ ⟨p, hp⟩
  have hq_exists : ∃ q : ℕ, q ≠ 0 ∧ MvPowerSeries.pderiv q (z 0) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hz0_not_poly
    rw [isPoly_iff_finite_support]
    obtain ⟨Q, hQ⟩ := hpderiv0_z0
    have hfinQ := (isPoly_iff_finite_support _).mp ⟨Q, hQ⟩
    refine ((hfinQ.image (fun m : ℕ →₀ ℕ ↦ m + Finsupp.single 0 1)).insert 0).subset fun m hm ↦ ?_
    by_cases hm0 : m = 0
    · exact Or.inl hm0
    · right
      have hm_oth : ∀ q : ℕ, q ≠ 0 → m q = 0 := fun q hq ↦ by
        by_contra hmq
        exact hm ((pderiv_series_eq_zero_iff_coeff_zero q (z 0)).mp (hnone q hq) m hmq)
      have hm0_pos : 1 ≤ m 0 := Nat.pos_of_ne_zero fun h00 ↦ hm0 <| Finsupp.ext fun r ↦ by
        by_cases hr : r = 0
        · subst hr; exact h00
        · exact hm_oth r hr
      refine ⟨m - Finsupp.single 0 1, ?_,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hm0_pos)⟩
      change MvPowerSeries.coeff (m - Finsupp.single 0 1) (MvPowerSeries.pderiv 0 (z 0)) ≠ 0
      rw [coeff_pderiv_series, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hm0_pos)]
      exact mul_ne_zero hm (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  obtain ⟨q, hq0, hpd_nz⟩ := hq_exists
  have h0 := congrArg (fun u : Wtilde F ↦ u 0)
    (hz_lie (q + 1) q (Nat.succ_ne_zero q) (Nat.ne_of_lt (Nat.lt_succ_self q)))
  rw [wtilde_zero_apply, lie_elemVecWInf_wtilde_apply,
    ite_eq_right_iff.mpr (fun h ↦ (hq0 h.symm).elim), sub_zero] at h0
  exact hpd_nz (seriesX_X_mul_cancel (h0.trans (mul_zero _).symm))

private lemma lemma8_vanishes_slInf_partial_form {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (LSub F) (WtildeXLieSubmodule F))
    (hd_sl : ∀ x : slInf F, d ⟨x.1, slInf_le_lSub F x.2⟩ = 0) :
    ∃ α : F, ∀ i : ℕ,
      (d ⟨partialOpWInf F i, partialOpWInf_mem_lSub F i⟩).1 = α • toWtilde F (partialOp i) := by
  have hi_form : ∀ i : ℕ, ∃ αi βi : F,
      (d ⟨partialOpWInf F i, partialOpWInf_mem_lSub F i⟩).1 =
        αi • toWtilde F (partialOp i) + βi • eulerVec F := by
    intro i
    obtain ⟨D, hD⟩ := (mem_wtildeX_iff _).mp ((mem_wtildeXLieSubmodule_iff _).mp
      (d ⟨partialOpWInf F i, partialOpWInf_mem_lSub F i⟩).2)
    have heq_poly : ∀ p q l : ℕ, p ≠ i → q ≠ p →
        MvPolynomial.X p * MvPolynomial.pderiv q (D (MvPolynomial.X l)) =
          if l = q then D (MvPolynomial.X p) else 0 := fun p q l hpi hqp ↦ by
      have hcomm : ⁅partialOpWInf F i, elemVecWInf F p q⁆ = 0 := Subtype.ext <| by
        rw [LieSubalgebra.coe_bracket, partialOpWInf_coe, elemVecWInf_coe, lie_partialOp_elemVec,
          ite_eq_right_iff.mpr (fun h ↦ (hpi h.symm).elim), ZeroMemClass.coe_zero]
      have hzero := lSub_deriv_comm_eq_zero d (partialOpWInf_mem_lSub F i)
        (elemVecWInf_mem_lSub F p q) hcomm
        (hd_sl ⟨elemVecWInf F p q, elemVecWInf_mem_slInf hqp.symm⟩)
      have hc := congrArg (fun u : Wtilde F ↦ u l) hzero
      rw [wtilde_zero_apply, ← hD, lie_elemVecWInf_wtilde_apply, toWtilde_apply, toWtilde_apply,
        MvPowerSeries.pderiv_coe, ← MvPolynomial.coe_X, ← MvPolynomial.coe_mul] at hc
      exact MvPolynomial.coe_inj.mp (by
        split_ifs with hlq
        · simpa [hlq] using sub_eq_zero.mp hc
        · simpa [hlq] using hc)
    have hvars_sub : ∀ j : ℕ, (D (MvPolynomial.X j)).vars ⊆ {j} := fun j v hv ↦ by
      rw [Finset.mem_singleton]
      by_contra hvj
      let p : ℕ := max i (max v j) + 1
      have h0 := heq_poly p v j (by omega) (by omega)
      rw [ite_eq_right_iff.mpr (fun h ↦ (hvj h.symm).elim)] at h0
      have h0s : MvPowerSeries.X p * (MvPolynomial.pderiv v (D (MvPolynomial.X j)) : SeriesX F) =
          0 := by rw [← MvPolynomial.coe_X, ← MvPolynomial.coe_mul, h0, MvPolynomial.coe_zero]
      exact (pderiv_poly_eq_zero_iff_notMem_vars.mp
        (MvPolynomial.coe_inj.mp (seriesX_X_mul_cancel (h0s.trans (mul_zero _).symm)))) hv
    have hpderiv_C : ∀ q : ℕ,
        MvPolynomial.pderiv q (D (MvPolynomial.X q)) =
          MvPolynomial.C ((MvPolynomial.pderiv q (D (MvPolynomial.X q))).coeff 0) ∧
        ∀ p : ℕ, p ≠ i → p ≠ q →
          D (MvPolynomial.X p) =
            ((MvPolynomial.pderiv q (D (MvPolynomial.X q))).coeff 0) • MvPolynomial.X p := by
      intro q
      let r₀ : ℕ := max i q + 1
      have hC : MvPolynomial.pderiv q (D (MvPolynomial.X q)) =
          MvPolynomial.C ((MvPolynomial.pderiv q (D (MvPolynomial.X q))).coeff 0) := by
        refine poly_eq_C_of_vars_empty (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_)
        have hv_sub : v ∈ (D (MvPolynomial.X q)).vars := by
          by_contra hnv
          have hcomm_pd : MvPolynomial.pderiv v (MvPolynomial.pderiv q (D (MvPolynomial.X q))) =
              0 := by
            rw [MvPolynomial.pderiv_comm, pderiv_poly_eq_zero_iff_notMem_vars.mpr hnv, map_zero]
          exact (pderiv_poly_eq_zero_iff_notMem_vars.mp hcomm_pd) hv
        have hvq : v = q := Finset.mem_singleton.mp (hvars_sub q hv_sub)
        subst hvq
        obtain ⟨m, hm, hmv⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp hv
        have heq := heq_poly r₀ v v (by omega) (by omega)
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at heq
        have hc : (D (MvPolynomial.X r₀)).coeff (m + Finsupp.single r₀ 1) ≠ 0 := by
          rw [← heq, MvPolynomial.coeff_X_mul', ite_eq_left_iff.mpr
            (fun h ↦ (h (Finsupp.mem_support_iff.mpr (by simp))).elim), add_tsub_cancel_right]
          exact MvPolynomial.mem_support_iff.mp hm
        have hmem_r : v ∈ (D (MvPolynomial.X r₀)).vars :=
          (MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨m + Finsupp.single r₀ 1,
            MvPolynomial.mem_support_iff.mpr hc, Finsupp.mem_support_iff.mpr <| by
              have hmv0 : m v ≠ 0 := Finsupp.mem_support_iff.mp hmv
              rw [Finsupp.add_apply]; omega⟩
        have hv_r0 : v = r₀ := Finset.mem_singleton.mp (hvars_sub r₀ hmem_r)
        omega
      refine ⟨hC, fun p hpi hpq ↦ ?_⟩
      have heq := heq_poly p q q hpi hpq.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hC] at heq
      rw [← heq, mul_comm, MvPolynomial.smul_eq_C_mul]
    let βi : F := (MvPolynomial.pderiv 0 (D (MvPolynomial.X 0))).coeff 0
    have hbeta_eq : ∀ q : ℕ,
        (MvPolynomial.pderiv q (D (MvPolynomial.X q))).coeff 0 = βi := fun q ↦ by
      let p : ℕ := max i q + 1
      have hc := congrArg (fun f : PolyX F ↦ f.coeff (Finsupp.single p 1))
        (((hpderiv_C q).2 p (by omega) (by omega)).symm.trans
          ((hpderiv_C 0).2 p (by omega) (by omega)))
      simpa using hc
    have hDq_ne : ∀ q : ℕ, q ≠ i → D (MvPolynomial.X q) = βi • MvPolynomial.X q := fun q hqi ↦ by
      let r : ℕ := max i q + 1
      have h := (hpderiv_C r).2 q hqi (by omega)
      rwa [hbeta_eq r] at h
    let αi : F := (D (MvPolynomial.X i)).coeff 0
    have hDi : D (MvPolynomial.X i) = MvPolynomial.C αi + βi • MvPolynomial.X i := by
      let rem : PolyX F := D (MvPolynomial.X i) - (MvPolynomial.C αi + βi • MvPolynomial.X i)
      have hrem_pderiv : ∀ k : ℕ, MvPolynomial.pderiv k rem = 0 := fun k ↦ by
        dsimp only [rem]
        by_cases hki : k = i
        · subst hki
          rw [map_sub, (hpderiv_C k).1, hbeta_eq k, map_add, MvPolynomial.pderiv_C, zero_add,
            Derivation.map_smul, MvPolynomial.pderiv_X_self, Algebra.smul_def, mul_one,
            ← MvPolynomial.C_eq_algebraMap, sub_self]
        · have hpd_D : MvPolynomial.pderiv k (D (MvPolynomial.X i)) = 0 :=
            pderiv_poly_eq_zero_iff_notMem_vars.mpr fun hm ↦
              hki (Finset.mem_singleton.mp (hvars_sub i hm))
          rw [map_sub, hpd_D, map_add, MvPolynomial.pderiv_C, zero_add, Derivation.map_smul,
            MvPolynomial.pderiv_X_of_ne (Ne.symm hki), smul_zero, sub_self]
      have hrem_C := poly_eq_C_of_forall_pderiv_eq_zero hrem_pderiv
      have hcoeff : rem.coeff 0 = 0 := by dsimp only [rem]; simp [αi]
      rw [hcoeff, map_zero] at hrem_C
      exact sub_eq_zero.mp hrem_C
    refine ⟨αi, βi, ?_⟩
    rw [← hD]
    refine wtilde_ext fun l ↦ ?_
    rw [wtilde_add_apply, wtilde_smul_apply, wtilde_smul_apply, toWtilde_apply, toWtilde_apply,
      eulerVec_apply, partialOp_X]
    by_cases hli : l = i
    · subst hli
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), MvPolynomial.coe_one, hDi,
        MvPolynomial.coe_add, MvPolynomial.coe_C, MvPolynomial.coe_smul, MvPolynomial.coe_X,
        MvPowerSeries.smul_eq_C_mul (1 : SeriesX F) αi, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hli h.symm).elim), MvPolynomial.coe_zero, smul_zero,
        zero_add, hDq_ne l hli, MvPolynomial.coe_smul, MvPolynomial.coe_X]
  choose α β hform using hi_form
  have hbeta_zero : ∀ i : ℕ, β i = 0 := fun i ↦ by
    let j : ℕ := i + 1
    have hij : i ≠ j := (Nat.succ_ne_self i).symm
    have hcomm : ⁅partialOpWInf F i, partialOpWInf F j⁆ = 0 := Subtype.ext <| by
      rw [LieSubalgebra.coe_bracket, partialOpWInf_coe, partialOpWInf_coe, lie_partialOp_partialOp,
        ZeroMemClass.coe_zero]
    have hv := lSub_deriv_lie_val d (partialOpWInf_mem_lSub F i) (partialOpWInf_mem_lSub F j)
    rw [show (⟨⁅partialOpWInf F i, partialOpWInf F j⁆, _⟩ : LSub F) = 0 from Subtype.ext hcomm,
      map_zero, show (0 : WtildeXLieSubmodule F).1 = 0 from rfl] at hv
    have hpp (a b : ℕ) : ⁅partialOpWInf F a, toWtilde F (partialOp b)⁆ = 0 := by
      rw [← toWtilde_lie, partialOpWInf_coe, lie_partialOp_partialOp, map_zero]
    have hc_j := congrArg (fun u : Wtilde F ↦ u j) hv.symm
    rw [wtilde_zero_apply, wtilde_sub_apply, hform j, hform i, lie_add, lie_add, lie_smul, lie_smul,
      lie_smul, lie_smul, lie_partialOp_eulerVec, lie_partialOp_eulerVec, hpp i j, hpp j i,
      smul_zero, smul_zero, zero_add, zero_add, wtilde_smul_apply, wtilde_smul_apply,
      toWtilde_apply, toWtilde_apply, partialOp_X, partialOp_X,
      ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      MvPolynomial.coe_zero, MvPolynomial.coe_one, smul_zero, zero_sub, neg_eq_zero] at hc_j
    simpa [MvPowerSeries.coeff_one] using congrArg (MvPowerSeries.coeff 0) hc_j
  have halpha_eq : ∀ i : ℕ, α i = α 0 := fun i ↦ by
    by_cases hi0 : i = 0
    · subst hi0; rfl
    · have hcomm : ⁅partialOpWInf F 0, elemVecWInf F 0 i⁆ = partialOpWInf F i := Subtype.ext <| by
        rw [LieSubalgebra.coe_bracket, partialOpWInf_coe, elemVecWInf_coe, lie_partialOp_elemVec,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), partialOpWInf_coe]
      have hv := lSub_deriv_lie_val d (partialOpWInf_mem_lSub F 0) (elemVecWInf_mem_lSub F 0 i)
      rw [show (⟨⁅partialOpWInf F 0, elemVecWInf F 0 i⁆, _⟩ : LSub F) =
          ⟨partialOpWInf F i, partialOpWInf_mem_lSub F i⟩ from Subtype.ext hcomm,
        hd_sl ⟨elemVecWInf F 0 i, elemVecWInf_mem_slInf (Ne.symm hi0)⟩,
        show (0 : WtildeXLieSubmodule F).1 = 0 from rfl, lie_zero, zero_sub] at hv
      have hc := congrArg (fun u : Wtilde F ↦ u i) hv.symm
      rw [wtilde_neg_apply, hform 0, hform i] at hc
      simp only [hbeta_zero, zero_smul, add_zero] at hc
      rw [lie_smul, ← toWtilde_lie, elemVecWInf_coe, ← lie_skew, lie_partialOp_elemVec,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), map_neg, smul_neg, wtilde_neg_apply,
        neg_neg, wtilde_smul_apply, wtilde_smul_apply] at hc
      have hci : α 0 = α i := by
        simpa [toWtilde_apply, partialOp_X, MvPowerSeries.coeff_one] using
          congrArg (MvPowerSeries.coeff 0) hc
      exact hci.symm
  exact ⟨α 0, fun i ↦ by rw [hform i, hbeta_zero i, zero_smul, add_zero, halpha_eq i]⟩

private lemma lemma8_vanishes_elem_diag {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (LSub F) (WtildeXLieSubmodule F))
    (hd_sl : ∀ x : slInf F, d ⟨x.1, slInf_le_lSub F x.2⟩ = 0)
    (hd_partial : ∀ i : ℕ, d ⟨partialOpWInf F i, partialOpWInf_mem_lSub F i⟩ = 0) :
    ∀ i : ℕ, d ⟨elemVecWInf F i i, elemVecWInf_mem_lSub F i i⟩ = 0 := by
  have hconst : ∀ i k : ℕ, ∃ c : F,
      (d ⟨elemVecWInf F i i, elemVecWInf_mem_lSub F i i⟩).1 k = MvPowerSeries.C c := fun i k ↦ by
    refine ⟨_, seriesX_eq_C_of_forall_pderiv_eq_zero fun p ↦ ?_⟩
    have hcomm : ⁅partialOpWInf F p, elemVecWInf F i i⁆ =
        if p = i then partialOpWInf F i else 0 := Subtype.ext <| by
      rw [LieSubalgebra.coe_bracket, partialOpWInf_coe, elemVecWInf_coe, lie_partialOp_elemVec]
      split_ifs <;> simp [partialOpWInf_coe]
    have hv := lSub_deriv_lie_val d (partialOpWInf_mem_lSub F p) (elemVecWInf_mem_lSub F i i)
    have hdl : d ⟨⁅partialOpWInf F p, elemVecWInf F i i⁆,
        (LSub F).lie_mem (partialOpWInf_mem_lSub F p) (elemVecWInf_mem_lSub F i i)⟩ = 0 := by
      by_cases hpi : p = i
      · rw [show (⟨⁅partialOpWInf F p, elemVecWInf F i i⁆, _⟩ : LSub F) =
            ⟨partialOpWInf F i, partialOpWInf_mem_lSub F i⟩ from Subtype.ext (by
          change ⁅partialOpWInf F p, elemVecWInf F i i⁆ = _
          rw [hcomm, ite_eq_left_iff.mpr fun h ↦ (h hpi).elim])]
        exact hd_partial i
      · rw [show (⟨⁅partialOpWInf F p, elemVecWInf F i i⁆, _⟩ : LSub F) = 0 from Subtype.ext (by
          change ⁅partialOpWInf F p, elemVecWInf F i i⁆ = _
          rw [hcomm, ite_eq_right_iff.mpr fun h ↦ (hpi h).elim]; rfl), map_zero]
    rw [hdl, show (0 : WtildeXLieSubmodule F).1 = 0 from rfl, hd_partial p,
      show (0 : WtildeXLieSubmodule F).1 = 0 from rfl, lie_zero, sub_zero] at hv
    have hc := congrArg (fun u : Wtilde F ↦ u k) hv.symm
    rwa [wtilde_zero_apply, lie_partialOpWInf_wtilde_apply] at hc
  have hindep : ∀ i j : ℕ,
      d ⟨elemVecWInf F i i, elemVecWInf_mem_lSub F i i⟩ =
        d ⟨elemVecWInf F j j, elemVecWInf_mem_lSub F j j⟩ := fun i j ↦ by
    have hsub : (⟨elemVecWInf F i i, elemVecWInf_mem_lSub F i i⟩ : LSub F) -
        ⟨elemVecWInf F j j, elemVecWInf_mem_lSub F j j⟩ =
        ⟨cartanVecWInf F i j, slInf_le_lSub F (cartanVecWInf_mem_slInf i j)⟩ :=
      Subtype.ext <| Subtype.ext <| wx_ext fun k ↦ by simp [elemVecWInf_coe, cartanVecWInf_coe]
    have hd0 := congrArg d hsub
    rw [map_sub, hd_sl ⟨cartanVecWInf F i j, cartanVecWInf_mem_slInf i j⟩, sub_eq_zero] at hd0
    exact hd0
  have hdiag_zero : ∀ i : ℕ,
      (d ⟨elemVecWInf F i i, elemVecWInf_mem_lSub F i i⟩).1 i = 0 := fun i ↦ by
    let q : ℕ := i + 1
    have hiq : i ≠ q := (Nat.succ_ne_self i).symm
    have hcomm : ⁅elemVecWInf F i i, elemVecWInf F i q⁆ = elemVecWInf F i q := Subtype.ext <| by
      rw [LieSubalgebra.coe_bracket, elemVecWInf_coe, elemVecWInf_coe, lie_elemVec_elemVec]
      simp [hiq.symm]
    have hdeq : d ⟨elemVecWInf F i q, elemVecWInf_mem_lSub F i q⟩ = 0 :=
      hd_sl ⟨elemVecWInf F i q, elemVecWInf_mem_slInf hiq⟩
    have hv := lSub_deriv_lie_val d (elemVecWInf_mem_lSub F i i) (elemVecWInf_mem_lSub F i q)
    rw [show (⟨⁅elemVecWInf F i i, elemVecWInf F i q⁆, _⟩ : LSub F) =
        ⟨elemVecWInf F i q, elemVecWInf_mem_lSub F i q⟩ from Subtype.ext hcomm,
      hdeq, show (0 : WtildeXLieSubmodule F).1 = 0 from rfl, lie_zero, zero_sub] at hv
    have hc := congrArg (fun u : Wtilde F ↦ u q) (neg_eq_zero.mp hv.symm)
    rw [wtilde_zero_apply, lie_elemVecWInf_wtilde_apply,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hc
    obtain ⟨c, hc_val⟩ := hconst i q
    rwa [hc_val, MvPowerSeries.pderiv_C, mul_zero, zero_sub, neg_eq_zero] at hc
  intro i
  refine Subtype.ext (wtilde_ext fun k ↦ ?_)
  have h1 := congrArg (fun u : WtildeXLieSubmodule F ↦ u.1 k) (hindep i k)
  rwa [hdiag_zero k] at h1

/-- Vanishing of the first cohomology $H^1(L, \widetilde{W}_X) = 0$: every Lie derivation from
`LSub F` to `WtildeXLieSubmodule F` is inner. -/
theorem lemma8_firstCohomology_lSub_eq_zero {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (LSub F) (WtildeXLieSubmodule F)) :
    ∃ w : WtildeXLieSubmodule F,
      LieDerivation.inner F (LSub F) (WtildeXLieSubmodule F) w = d := by
  let dSl : LieDerivation F (slInf F) (Wtilde F) :=
    { toLinearMap :=
        { toFun := fun x ↦ (d ⟨x.1, slInf_le_lSub F x.2⟩).1
          map_add' := fun x y ↦ congrArg Subtype.val
            (map_add d ⟨x.1, slInf_le_lSub F x.2⟩ ⟨y.1, slInf_le_lSub F y.2⟩)
          map_smul' := fun c x ↦ congrArg Subtype.val
            (map_smul d c ⟨x.1, slInf_le_lSub F x.2⟩) }
      leibniz' := fun x y ↦ by
        change (d ⁅(⟨x.1, slInf_le_lSub F x.2⟩ : LSub F), ⟨y.1, slInf_le_lSub F y.2⟩⁆).1 =
          ⁅x, (d ⟨y.1, slInf_le_lSub F y.2⟩).1⁆ - ⁅y, (d ⟨x.1, slInf_le_lSub F x.2⟩).1⁆
        rw [d.apply_lie_eq_sub]
        change (⁅(⟨x.1, slInf_le_lSub F x.2⟩ : LSub F),
            d ⟨y.1, slInf_le_lSub F y.2⟩⁆ : WtildeXLieSubmodule F).1 -
          (⁅(⟨y.1, slInf_le_lSub F y.2⟩ : LSub F),
            d ⟨x.1, slInf_le_lSub F x.2⟩⁆ : WtildeXLieSubmodule F).1 = _
        rw [lie_lSub_wtildeX_coe, lie_lSub_wtildeX_coe, lie_slInf_wtilde_eq, lie_slInf_wtilde_eq] }
  obtain ⟨w₀, hw₀⟩ := lemma6_firstCohomology_slInf_eq_zero dSl
  have hw₀_eq : ∀ x : slInf F, ⁅x, w₀⁆ = (d ⟨x.1, slInf_le_lSub F x.2⟩).1 :=
    fun x ↦ by simpa [dSl] using LieDerivation.congr_fun hw₀ x
  obtain ⟨a, w', hw', hw₀_decomp, ha_pderiv⟩ := lemma7_slInf_maps_into_wtildeX w₀ fun x ↦ by
    rw [hw₀_eq x]; exact (mem_wtildeXLieSubmodule_iff _).mp (d ⟨x.1, slInf_le_lSub F x.2⟩).2
  obtain ⟨pa, hpa⟩ := lemma8_a_isPoly d hw₀_eq hw' hw₀_decomp ha_pderiv
  have hw₀_mem : w₀ ∈ WtildeX F := by
    rw [hw₀_decomp]
    refine (WtildeX F).add_mem
      (isPoly_components_mem_wtildeX fun i ↦ ⟨pa * MvPolynomial.X i, ?_⟩) hw'
    rw [Pi.smul_apply, eulerVec_apply, smul_eq_mul, ← hpa, ← MvPolynomial.coe_X,
      ← MvPolynomial.coe_mul]
  have hsub_val (d' : LieDerivation F (LSub F) (WtildeXLieSubmodule F))
      (v : WtildeXLieSubmodule F) (y : LSub F) :
      ((d' - LieDerivation.inner F (LSub F) (WtildeXLieSubmodule F) v) y).1 =
        (d' y).1 - ⁅(y : WInf F), (v : Wtilde F)⁆ := by
    change (d' y).1 - (LieDerivation.inner F (LSub F) (WtildeXLieSubmodule F) v y).1 = _
    rw [LieDerivation.inner_apply_apply, lie_lSub_wtildeX_coe]
  let w₀_sub : WtildeXLieSubmodule F := ⟨w₀, (mem_wtildeXLieSubmodule_iff _).mpr hw₀_mem⟩
  let d₁ : LieDerivation F (LSub F) (WtildeXLieSubmodule F) :=
    d - LieDerivation.inner F (LSub F) (WtildeXLieSubmodule F) w₀_sub
  have hd₁_sl : ∀ x : slInf F, d₁ ⟨x.1, slInf_le_lSub F x.2⟩ = 0 := fun x ↦ Subtype.ext <| by
    rw [show d₁ _ = (d - LieDerivation.inner F (LSub F) (WtildeXLieSubmodule F) w₀_sub) _ from rfl,
      hsub_val, ← lie_slInf_wtilde_eq x w₀, hw₀_eq x, sub_self]; rfl
  obtain ⟨α, hα⟩ := lemma8_vanishes_slInf_partial_form d₁ hd₁_sl
  let u : Wtilde F := α • eulerVec F
  let u_sub : WtildeXLieSubmodule F :=
    ⟨u, (mem_wtildeXLieSubmodule_iff _).mpr
      (wtildeFin_le_wtildeX F ((WtildeFin F).smul_mem α (eulerVec_mem_wtildeFin F)))⟩
  let d₂ : LieDerivation F (LSub F) (WtildeXLieSubmodule F) :=
    d₁ - LieDerivation.inner F (LSub F) (WtildeXLieSubmodule F) u_sub
  have hd₂_sl : ∀ x : slInf F, d₂ ⟨x.1, slInf_le_lSub F x.2⟩ = 0 := fun x ↦ Subtype.ext <| by
    rw [show d₂ _ = (d₁ - LieDerivation.inner F (LSub F) (WtildeXLieSubmodule F) u_sub) _ from rfl,
      hsub_val, hd₁_sl x, show (0 : WtildeXLieSubmodule F).1 = 0 from rfl, ← lie_slInf_wtilde_eq,
      ((cor2_slInf_centralizer u).mpr ⟨α, rfl⟩) x, sub_self]
  have hd₂_partial : ∀ i : ℕ, d₂ ⟨partialOpWInf F i, partialOpWInf_mem_lSub F i⟩ = 0 :=
    fun i ↦ Subtype.ext <| by
      rw [show d₂ _ = (d₁ - LieDerivation.inner F (LSub F) (WtildeXLieSubmodule F) u_sub) _
        from rfl, hsub_val, hα i]
      change α • toWtilde F (partialOp i) - ⁅partialOpWInf F i, α • eulerVec F⁆ = _
      rw [lie_smul, lie_partialOp_eulerVec, sub_self]; rfl
  have hd₂_elem : ∀ i j : ℕ, d₂ ⟨elemVecWInf F i j, elemVecWInf_mem_lSub F i j⟩ = 0 := fun i j ↦
    if hij : i = j then hij ▸ lemma8_vanishes_elem_diag d₂ hd₂_sl hd₂_partial i
    else hd₂_sl ⟨elemVecWInf F i j, elemVecWInf_mem_slInf hij⟩
  have hd₂_zero : d₂ = 0 := lSub_deriv_eq_zero_of_generators d₂ hd₂_partial hd₂_elem
  refine ⟨w₀_sub + u_sub, ?_⟩
  rw [map_add]
  rw [show d₂ = d - (LieDerivation.inner F (LSub F) (WtildeXLieSubmodule F) w₀_sub +
      LieDerivation.inner F (LSub F) (WtildeXLieSubmodule F) u_sub) from sub_sub _ _ _,
    sub_eq_zero] at hd₂_zero
  exact hd₂_zero.symm

/-! ### Section 3: Lemma 9 and Lemma 10 -/

private lemma mem_vars_X_mul {F : Type*} [CommRing F] (p : ℕ) {g : PolyX F} (hg : g ≠ 0) :
    p ∈ (MvPolynomial.X p * g).vars := by
  obtain ⟨m, hm⟩ := MvPolynomial.exists_coeff_ne_zero hg
  refine (MvPolynomial.mem_vars_iff_mem_support p).mpr
    ⟨m + Finsupp.single p 1, MvPolynomial.mem_support_iff.mpr ?_,
      Finsupp.mem_support_iff.mpr (by simp)⟩
  rw [MvPolynomial.coeff_X_mul', ite_eq_left_iff.mpr
    (fun h ↦ (h (Finsupp.mem_support_iff.mpr (by simp))).elim), add_tsub_cancel_right]
  exact hm

/-- If `w ∈ WtildeX F` is mapped into `WtildeFin F` by `slInf F`, then `w ∈ WtildeFin F`. -/
theorem lemma9_slInf_maps_into_wtildeFin {F : Type*} [Field F] [CharZero F] (w : Wtilde F)
    (hwX : w ∈ WtildeX F) (hw : ∀ x : slInf F, ⁅x, w⁆ ∈ WtildeFin F) : w ∈ WtildeFin F := by
  obtain ⟨D, rfl⟩ := (mem_wtildeX_iff w).mp hwX
  refine (mem_wtildeFin_iff (toWtilde F D)).mpr ⟨D, (mem_wFin_iff D).mpr fun q ↦ ?_, rfl⟩
  let p : ℕ := q + 1
  obtain ⟨E, hE_fin, hE_eq⟩ := (mem_wtildeFin_iff _).mp
    (hw ⟨elemVecWInf F p q, elemVecWInf_mem_slInf (Nat.succ_ne_self q)⟩)
  have hcoe : ((⟨elemVecWInf F p q, elemVecWInf_mem_slInf (Nat.succ_ne_self q)⟩ : slInf F) :
      WInf F) = elemVecWInf F p q := rfl
  have hEW : E = ⁅elemVec (F := F) p q, D⁆ := toWtilde_injective F <| by
    rw [hE_eq, lie_slInf_wtilde_eq, hcoe, ← elemVecWInf_coe F p q, toWtilde_lie]
  rw [hEW, mem_wFin_iff] at hE_fin
  refine ((hE_fin p).insert q).subset fun j hj ↦ ?_
  by_cases hjq : j = q
  · exact Or.inl hjq
  · right
    have hcomp : ((⁅elemVec (F := F) p q, D⁆ (MvPolynomial.X j) : PolyX F) : SeriesX F) =
        ((MvPolynomial.X p * MvPolynomial.pderiv q (D (MvPolynomial.X j)) : PolyX F) :
          SeriesX F) := by
      rw [← toWtilde_apply, ← elemVecWInf_coe F p q, toWtilde_lie, lie_elemVecWInf_wtilde_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hjq h).elim), sub_zero, toWtilde_apply, MvPolynomial.coe_mul,
        MvPolynomial.coe_X, MvPowerSeries.pderiv_coe]
    change p ∈ (⁅elemVec (F := F) p q, D⁆ (MvPolynomial.X j)).vars
    rw [MvPolynomial.coe_inj.mp hcomp]
    exact mem_vars_X_mul p fun h0 ↦ (pderiv_poly_eq_zero_iff_notMem_vars.mp h0) hj

private noncomputable def monomVecWInf (F : Type*) [Field F] (m : ℕ →₀ ℕ) (i : ℕ) : WInf F :=
  ⟨monomVec (F := F) m i, mem_wInf_iff.mpr ⟨i + 1, fun k hk ↦ by simp [Nat.ne_of_gt hk]⟩⟩

private lemma monomVecWInf_coe {F : Type*} [Field F] (m : ℕ →₀ ℕ) (i : ℕ) :
    (monomVecWInf F m i : WX F) = monomVec m i := rfl

private lemma monomVecWInf_zero {F : Type*} [Field F] (i : ℕ) :
    monomVecWInf F 0 i = partialOpWInf F i :=
  Subtype.ext (wx_ext fun k ↦ by
    rw [monomVecWInf_coe, partialOpWInf_coe, monomVec_X, partialOp_X, MvPolynomial.monomial_zero']
    by_cases hki : k = i <;> simp [hki, Ne.symm])

private lemma monomVecWInf_single {F : Type*} [Field F] (r i : ℕ) :
    monomVecWInf F (Finsupp.single r 1) i = elemVecWInf F r i :=
  Subtype.ext (wx_ext fun k ↦ by
    rw [monomVecWInf_coe, elemVecWInf_coe, monomVec_X, elemVec_X]
    by_cases hki : k = i
    · subst hki; rw [← pow_one (MvPolynomial.X r), MvPolynomial.X_pow_eq_monomial]
    · simp [hki])

private lemma wInf_sum_apply {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    (f : ι → WInf F) (k : ℕ) :
    ((∑ a ∈ s, f a : WInf F) : WX F) (MvPolynomial.X k) =
      ∑ a ∈ s, (f a : WX F) (MvPolynomial.X k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      show ((f a + ∑ x ∈ s, f x : WInf F) : WX F) =
        (f a : WX F) + ((∑ x ∈ s, f x : WInf F) : WX F) from rfl, add_apply, ih]

private lemma wInf_eq_sum_monomVec {F : Type*} [Field F] (D : WInf F) :
    ∃ N : ℕ, D = ∑ i ∈ Finset.range N,
      ∑ m ∈ ((D : WX F) (MvPolynomial.X i)).support,
        ((D : WX F) (MvPolynomial.X i)).coeff m • monomVecWInf F m i := by
  classical
  obtain ⟨N, hN⟩ := mem_wInf_iff.mp D.2
  refine ⟨N, Subtype.ext (wx_ext fun k ↦ ?_)⟩
  rw [wInf_sum_apply]
  simp_rw [wInf_sum_apply, SetLike.val_smul, smul_apply, monomVecWInf_coe, monomVec_X]
  by_cases hkN : k < N
  · refine Eq.symm <| (Finset.sum_eq_single k
      (fun i _ hik ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ (hik h.symm).elim), smul_zero])
      (fun h ↦ (h (Finset.mem_range.mpr hkN)).elim)).trans ?_
    simp only [↓reduceIte, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    exact ((D : WX F) (MvPolynomial.X k)).as_sum.symm
  · rw [hN k (Nat.not_lt.mp hkN)]
    refine Eq.symm (Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ ?_)
    have hki : k ≠ i := fun h ↦ hkN (h ▸ Finset.mem_range.mp hi)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hki h).elim), smul_zero]

private lemma lie_monomVec_partialOp {F : Type*} [Field F] (m : ℕ →₀ ℕ) (i k : ℕ) :
    ⁅monomVecWInf F m i, partialOpWInf F k⁆ =
      if m k = 0 then 0 else -((m k : F) • monomVecWInf F (m - Finsupp.single k 1) i) := by
  refine Subtype.ext (wx_ext fun r ↦ ?_)
  rw [LieSubalgebra.coe_bracket, monomVecWInf_coe, partialOpWInf_coe, lie_wx_X, monomVec_apply,
    partialOp_X, partialOp_apply, monomVec_X]
  have h1 : MvPolynomial.monomial m (1 : F) *
      MvPolynomial.pderiv i (if k = r then (1 : PolyX F) else 0) = 0 := by
    split_ifs <;> simp
  rw [h1, zero_sub]
  have hneg (x : WInf F) : ((-x : WInf F) : WX F) = -(x : WX F) := rfl
  by_cases hri : r = i
  · subst hri
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), MvPolynomial.pderiv_monomial]
    by_cases hmk : m k = 0
    · simp [hmk]
    · simp [hmk, hneg, SetLike.val_smul, monomVecWInf_coe, MvPolynomial.smul_monomial, mul_one]
  · by_cases hmk : m k = 0 <;> simp [hri, hmk, hneg, SetLike.val_smul, monomVecWInf_coe]

private lemma lie_monomVec_elemVec_swap {F : Type*} [Field F] {m : ℕ →₀ ℕ} {i j : ℕ}
    (hmi : 1 ≤ m i) (hij : i ≠ j) (hmj : m j = 0) :
    let m₂ := (m - Finsupp.single i 1) + Finsupp.single j 1
    ⁅monomVecWInf F m₂ i, elemVecWInf F i j⁆ =
      monomVecWInf F m₂ j - monomVecWInf F m i := by
  intro m₂
  refine Subtype.ext (wx_ext fun r ↦ ?_)
  rw [LieSubalgebra.coe_bracket, AddSubgroupClass.coe_sub, monomVecWInf_coe, elemVecWInf_coe,
    monomVecWInf_coe, monomVecWInf_coe, lie_wx_X, sub_apply, elemVec_X, monomVec_X, monomVec_X,
    monomVec_X]
  have hm2j : m₂ j = 1 := by simp [m₂, hmj, hij]
  have hm2_sub : m₂ - Finsupp.single j 1 = m - Finsupp.single i 1 := add_tsub_cancel_right _ _
  have hm_eq : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
    rw [add_comm]; exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmi)
  by_cases hrj : r = j
  · subst hrj; simp [hij.symm, monomVec_apply, elemVec_apply]
  · by_cases hri : r = i
    · subst hri
      simp [hrj, monomVec_apply, elemVec_apply, MvPolynomial.pderiv_monomial, hm2j, hm2_sub,
        X_mul_monomial_one, hm_eq]
    · simp [hrj, hri, monomVec_apply, elemVec_apply]

private lemma lie_elemVec_monomVec_add {F : Type*} [Field F] {m : ℕ →₀ ℕ} {i k : ℕ}
    (hmi : m i = 0) (hki : k ≠ i) (hmk : 1 ≤ m k) :
    let m₃ := (m - Finsupp.single k 1) + Finsupp.single i 1
    ⁅elemVecWInf F k i, monomVecWInf F m₃ i⁆ = monomVecWInf F m i := by
  intro m₃
  refine Subtype.ext (wx_ext fun r ↦ ?_)
  rw [LieSubalgebra.coe_bracket, elemVecWInf_coe, monomVecWInf_coe, monomVecWInf_coe, lie_wx_X,
    monomVec_X, elemVec_X, monomVec_X]
  have hm3i : m₃ i = 1 := by simp [m₃, hmi, hki]
  have hm3_sub : m₃ - Finsupp.single i 1 = m - Finsupp.single k 1 := add_tsub_cancel_right _ _
  have hm_eq : Finsupp.single k 1 + (m - Finsupp.single k 1) = m := by
    rw [add_comm]; exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmk)
  by_cases hri : r = i
  · subst hri
    simp [hki, elemVec_apply, monomVec_apply, MvPolynomial.pderiv_monomial, hm3i, hm3_sub,
      X_mul_monomial_one, hm_eq]
  · simp [hri, elemVec_apply, monomVec_apply]

private lemma exists_single_of_degree_eq_one {m : ℕ →₀ ℕ} (hm : m.degree = 1) :
    ∃ r : ℕ, m = Finsupp.single r 1 := by
  have hm_ne : m ≠ 0 := fun h ↦ by simp [h] at hm
  obtain ⟨r, hmr⟩ := Finsupp.ne_iff.mp hm_ne
  have hle : Finsupp.single r 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hmr)
  have hdeg := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add, Finsupp.degree_single, hm] at hdeg
  have hm0 : m - Finsupp.single r 1 = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
  exact ⟨r, by simpa [hm0] using (tsub_add_cancel_of_le hle).symm⟩

private lemma degree_sub_single {m : ℕ →₀ ℕ} {k : ℕ} (hmk : 1 ≤ m k) :
    (m - Finsupp.single k 1).degree + 1 = m.degree := by
  have h := congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmk))
  rwa [map_add, Finsupp.degree_single] at h

private lemma degree_sub_single_add_single {m : ℕ →₀ ℕ} {k i : ℕ} (hmk : 1 ≤ m k) :
    ((m - Finsupp.single k 1) + Finsupp.single i 1).degree = m.degree := by
  have h := degree_sub_single hmk; rw [map_add, Finsupp.degree_single]; omega

private lemma coeff_eq_zero_of_sup_lt (m : ℕ →₀ ℕ) {r : ℕ} (hr : m.support.sup id < r) :
    m r = 0 := by
  by_contra hnz
  have hle : r ≤ m.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hnz)
  omega

/-- If a Lie derivation `WInf F → Wtilde F` vanishes on `LSub F`, then it vanishes identically. -/
theorem lemma10_eq_zero_of_restrict_lSub_eq_zero {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (WInf F) (Wtilde F)) (hd : ∀ x : LSub F, d x.1 = 0) : d = 0 := by
  have hmonom : ∀ (n : ℕ) (m : ℕ →₀ ℕ) (i : ℕ), m.degree = n → d (monomVecWInf F m i) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · intro m i hm_deg
        rw [(Finsupp.degree_eq_zero_iff _).mp hm_deg, monomVecWInf_zero]
        exact hd ⟨partialOpWInf F i, partialOpWInf_mem_lSub F i⟩
      · intro m i hm_deg
        obtain ⟨r, rfl⟩ := exists_single_of_degree_eq_one hm_deg
        rw [monomVecWInf_single]
        exact hd ⟨elemVecWInf F r i, elemVecWInf_mem_lSub F r i⟩
      · have hshape : ∀ (m₀ : ℕ →₀ ℕ) (i₀ : ℕ), m₀.degree = n + 2 →
            ∃ α : F, d (monomVecWInf F m₀ i₀) =
              fun r ↦ if r = i₀ then MvPowerSeries.C α else 0 := by
          intro m₀ i₀ hm₀_deg
          have hconst : ∀ r : ℕ, d (monomVecWInf F m₀ i₀) r =
              MvPowerSeries.C (MvPowerSeries.coeff 0 (d (monomVecWInf F m₀ i₀) r)) := fun r ↦
            seriesX_eq_C_of_forall_pderiv_eq_zero fun k ↦ by
              have hd_lie := congrArg d (lie_monomVec_partialOp (F := F) m₀ i₀ k)
              have hleft : d ⁅monomVecWInf F m₀ i₀, partialOpWInf F k⁆ =
                  -⁅partialOpWInf F k, d (monomVecWInf F m₀ i₀)⁆ := by
                rw [d.apply_lie_eq_sub, hd ⟨partialOpWInf F k, partialOpWInf_mem_lSub F k⟩,
                  lie_zero, zero_sub]
              have hright : d (if m₀ k = 0 then 0 else
                  -((m₀ k : F) • monomVecWInf F (m₀ - Finsupp.single k 1) i₀)) = 0 := by
                split_ifs with hmk
                · exact map_zero d
                · have h1 := degree_sub_single (Nat.pos_of_ne_zero hmk)
                  rw [map_neg, map_smul, ih _ (by omega) _ i₀ rfl, smul_zero, neg_zero]
              rw [hleft, hright, neg_eq_zero] at hd_lie
              have hc := congrArg (fun u : Wtilde F ↦ u r) hd_lie
              rwa [wtilde_zero_apply, lie_partialOpWInf_wtilde_apply] at hc
          have hne_zero : ∀ p : ℕ, p ≠ i₀ → d (monomVecWInf F m₀ i₀) p = 0 := fun p hpi ↦ by
            let q : ℕ := max p (m₀.support.sup id + 1) + 1
            have hmq : m₀ q = 0 := coeff_eq_zero_of_sup_lt m₀ (by omega)
            have hcomm : ⁅monomVecWInf F m₀ i₀, elemVecWInf F p q⁆ = 0 := Subtype.ext <|
              wx_ext fun r ↦ by
                rw [LieSubalgebra.coe_bracket, monomVecWInf_coe, elemVecWInf_coe,
                  ZeroMemClass.coe_zero, lie_wx_X, zero_apply, elemVec_X, monomVec_X]
                split_ifs <;>
                  simp [hpi, monomVec_apply, elemVec_apply, MvPolynomial.pderiv_monomial, hmq]
            have hd_comm := congrArg d hcomm
            rw [map_zero, d.apply_lie_eq_sub, hd ⟨elemVecWInf F p q, elemVecWInf_mem_lSub F p q⟩,
              lie_zero, zero_sub, neg_eq_zero] at hd_comm
            have hc := congrArg (fun u : Wtilde F ↦ u q) hd_comm
            rwa [wtilde_zero_apply, lie_elemVecWInf_wtilde_apply,
              ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hconst q, MvPowerSeries.pderiv_C,
              mul_zero, zero_sub, neg_eq_zero] at hc
          refine ⟨MvPowerSeries.coeff 0 (d (monomVecWInf F m₀ i₀) i₀), funext fun r ↦ ?_⟩
          by_cases hri : r = i₀
          · subst hri; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]; exact hconst r
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hri h).elim)]; exact hne_zero r hri
        have hpos : ∀ (m₀ : ℕ →₀ ℕ) (i₀ : ℕ), m₀.degree = n + 2 → 1 ≤ m₀ i₀ →
            d (monomVecWInf F m₀ i₀) = 0 := fun m₀ i₀ hm₀_deg hm₀i ↦ by
          let j : ℕ := max i₀ (m₀.support.sup id + 1) + 1
          have hij : i₀ ≠ j := by omega
          have hmj : m₀ j = 0 := coeff_eq_zero_of_sup_lt m₀ (by omega)
          let m₂ := (m₀ - Finsupp.single i₀ 1) + Finsupp.single j 1
          have hm₂_deg : m₂.degree = n + 2 := (degree_sub_single_add_single hm₀i).trans hm₀_deg
          obtain ⟨α, hα⟩ := hshape m₀ i₀ hm₀_deg
          obtain ⟨β, hβ⟩ := hshape m₂ i₀ hm₂_deg
          obtain ⟨γ, hγ⟩ := hshape m₂ j hm₂_deg
          have hd_swap := congrArg d (lie_monomVec_elemVec_swap (F := F) hm₀i hij hmj)
          rw [d.apply_lie_eq_sub, hd ⟨elemVecWInf F i₀ j, elemVecWInf_mem_lSub F i₀ j⟩,
            lie_zero, zero_sub, map_sub] at hd_swap
          have hc := congrArg (fun u : Wtilde F ↦ u i₀) hd_swap
          rw [wtilde_neg_apply, wtilde_sub_apply, lie_elemVecWInf_wtilde_apply,
            ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), sub_zero] at hc
          change -(MvPowerSeries.X i₀ * MvPowerSeries.pderiv j (d (monomVecWInf F m₂ i₀) i₀)) =
            d (monomVecWInf F m₂ j) i₀ - d (monomVecWInf F m₀ i₀) i₀ at hc
          rw [hβ, hγ, hα] at hc
          dsimp only at hc
          rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), MvPowerSeries.pderiv_C, mul_zero,
            neg_zero, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), zero_sub] at hc
          have hα0 : MvPowerSeries.C α = 0 := neg_eq_zero.mp hc.symm
          rw [hα]; ext r; split_ifs <;> simp [hα0]
        intro m i hm_deg
        by_cases hmi : 1 ≤ m i
        · exact hpos m i hm_deg hmi
        · obtain ⟨k, hmk⟩ := Finsupp.ne_iff.mp (fun h ↦ by simp [h] at hm_deg : m ≠ 0)
          have hmi0 : m i = 0 := by omega
          have hki : k ≠ i := fun h ↦ hmk (h ▸ hmi0)
          have hmk1 : 1 ≤ m k := Nat.pos_of_ne_zero hmk
          let m₃ := (m - Finsupp.single k 1) + Finsupp.single i 1
          have hm₃_zero : d (monomVecWInf F m₃ i) = 0 :=
            hpos m₃ i ((degree_sub_single_add_single hmk1).trans hm_deg) (by simp [m₃])
          have hd_add := congrArg d (lie_elemVec_monomVec_add (F := F) hmi0 hki hmk1)
          rw [d.apply_lie_eq_sub, hd ⟨elemVecWInf F k i, elemVecWInf_mem_lSub F k i⟩,
            hm₃_zero, lie_zero, lie_zero, sub_self] at hd_add
          exact hd_add.symm
  refine LieDerivation.ext fun D ↦ ?_
  obtain ⟨N, hD⟩ := wInf_eq_sum_monomVec D
  rw [hD, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [map_smul, hmonom m.degree m i rfl, smul_zero]

/-! ### Sections 3–4 and Main Theorems: Theorem 1, Lemma 11, Theorem 2, and Theorem 3 -/

/-- Every Lie derivation from `WInf F` into `WX F` is given by bracketing with an element of
`WX F`. -/
theorem wInf_deriv_to_wX_inner {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (WInf F) (WX F)) :
    ∃ w : WX F, ∀ x : WInf F, d x = ⁅(x : WX F), w⁆ := by
  let dX : LieDerivation F (LSub F) (WtildeXLieSubmodule F) :=
    { toLinearMap :=
        { toFun := fun x ↦ ⟨toWtilde F (d x.1),
            (mem_wtildeXLieSubmodule_iff _).mpr ((mem_wtildeX_iff _).mpr ⟨d x.1, rfl⟩)⟩
          map_add' := fun x y ↦ Subtype.ext (by simp)
          map_smul' := fun c x ↦ Subtype.ext (by simp) }
      leibniz' := fun x y ↦ Subtype.ext <| by
        change toWtilde F (d ⁅x.1, y.1⁆) =
          (⁅x, ⟨toWtilde F (d y.1), _⟩⁆ : WtildeXLieSubmodule F).1 -
          (⁅y, ⟨toWtilde F (d x.1), _⟩⁆ : WtildeXLieSubmodule F).1
        rw [d.apply_lie_eq_sub, map_sub, lie_lSub_wtildeX_coe, lie_lSub_wtildeX_coe,
          LieSubalgebra.coe_bracket_of_module (L' := WInf F) x.1 (d y.1),
          LieSubalgebra.coe_bracket_of_module (L' := WInf F) y.1 (d x.1),
          toWtilde_lie, toWtilde_lie] }
  obtain ⟨w₀, hw₀⟩ := lemma8_firstCohomology_lSub_eq_zero dX
  obtain ⟨w, hw⟩ := (mem_wtildeX_iff w₀.1).mp ((mem_wtildeXLieSubmodule_iff _).mp w₀.2)
  refine ⟨w, fun x ↦ ?_⟩
  let dW : LieDerivation F (WInf F) (WX F) := d - LieDerivation.inner F (WInf F) (WX F) w
  let d' : LieDerivation F (WInf F) (Wtilde F) :=
    { toLinearMap :=
        { toFun := fun y ↦ toWtilde F (dW y)
          map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add]
          map_smul' := fun c y ↦ by rw [map_smul, map_smul, RingHom.id_apply] }
      leibniz' := fun y₁ y₂ ↦ by
        change toWtilde F (dW ⁅y₁, y₂⁆) =
          ⁅y₁, toWtilde F (dW y₂)⁆ - ⁅y₂, toWtilde F (dW y₁)⁆
        rw [dW.apply_lie_eq_sub, map_sub,
          LieSubalgebra.coe_bracket_of_module (L' := WInf F) y₁ (dW y₂),
          LieSubalgebra.coe_bracket_of_module (L' := WInf F) y₂ (dW y₁),
          toWtilde_lie, toWtilde_lie] }
  have hd'_lSub : ∀ y : LSub F, d' y.1 = 0 := fun y ↦ by
    have hy := congrArg Subtype.val (LieDerivation.congr_fun hw₀ y)
    rw [LieDerivation.inner_apply_apply, lie_lSub_wtildeX_coe, ← hw] at hy
    change _ = toWtilde F (d y.1) at hy
    change toWtilde F (d y.1 - ⁅y.1, w⁆) = 0
    rw [LieSubalgebra.coe_bracket_of_module (L' := WInf F) y.1 w, map_sub, toWtilde_lie, hy,
      sub_self]
  have hx0 := LieDerivation.congr_fun (lemma10_eq_zero_of_restrict_lSub_eq_zero d' hd'_lSub) x
  change toWtilde F (d x - ⁅x, w⁆) = 0 at hx0
  rw [LieSubalgebra.coe_bracket_of_module (L' := WInf F) x w] at hx0
  exact sub_eq_zero.mp (toWtilde_injective F (hx0.trans (map_zero (toWtilde F)).symm))

private lemma wFin_of_slInf_bracket_mem_wFin {F : Type*} [Field F] [CharZero F] (w : WX F)
    (hw : ∀ x : slInf F, ⁅((x : WInf F) : WX F), w⁆ ∈ WFin F) :
    ∃ a : WFin F, (a : WX F) = w := by
  have hw_sl : ∀ x : slInf F, ⁅x, toWtilde F w⁆ ∈ WtildeFin F := fun x ↦ by
    rw [lie_slInf_wtilde_eq, ← toWtilde_lie]
    exact (mem_wtildeFin_iff _).mpr ⟨_, hw x, rfl⟩
  obtain ⟨a, ha, ha_eq⟩ := (mem_wtildeFin_iff _).mp
    (lemma9_slInf_maps_into_wtildeFin (toWtilde F w) ((mem_wtildeX_iff _).mpr ⟨w, rfl⟩) hw_sl)
  exact ⟨⟨a, ha⟩, toWtilde_injective F ha_eq⟩

/-- Every Lie derivation of `WInf F` is the restriction of bracketing with an element of
`WFin F`. -/
theorem theo1_derivations_wInf {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (WInf F) (WInf F)) :
    ∃ a : WFin F, ∀ x : WInf F, (d x : WX F) = ⁅(x : WX F), (a : WX F)⁆ := by
  let dX : LieDerivation F (WInf F) (WX F) :=
    { toLinearMap := (WInf F).incl.toLinearMap.comp d.toLinearMap
      leibniz' := fun x y ↦ congrArg Subtype.val (d.apply_lie_eq_sub x y) }
  obtain ⟨w, hw⟩ := wInf_deriv_to_wX_inner dX
  obtain ⟨a, haw⟩ := wFin_of_slInf_bracket_mem_wFin w fun x ↦ by
    rw [← hw (x : WInf F)]; exact wInf_le_wFin F (d (x : WInf F)).2
  exact ⟨a, fun x ↦ by rw [haw]; exact hw x⟩

/-- The centralizer of `WInf F` in `Wtilde F` is zero. -/
theorem lemma11_centralizer_wInf_in_wtilde {F : Type*} [Field F] (w : Wtilde F)
    (hw : ∀ x : WInf F, ⁅x, w⁆ = 0) : w = 0 := by
  have hpd : ∀ (i l : ℕ), MvPowerSeries.pderiv i (w l) = 0 := fun i l ↦ by
    have h0 := congrArg (fun u : Wtilde F ↦ u l) (hw (partialOpWInf F i))
    rwa [wtilde_zero_apply, lie_partialOpWInf_wtilde_apply] at h0
  refine wtilde_ext fun i ↦ ?_
  have h0 := congrArg (fun u : Wtilde F ↦ u 0) (hw (elemVecWInf F i 0))
  rwa [wtilde_zero_apply, lie_elemVecWInf_wtilde_apply,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hpd 0 0, mul_zero, zero_sub, neg_eq_zero] at h0

/-- Every Lie derivation of `WFin F` is inner. -/
theorem theo2_derivations_wFin {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (WFin F) (WFin F)) :
    ∃ a : WFin F, LieDerivation.inner F (WFin F) (WFin F) a = d := by
  let dInf : LieDerivation F (WInf F) (WX F) :=
    { toLinearMap :=
        { toFun := fun x ↦ (d ⟨x.1, wInf_le_wFin F x.2⟩ : WX F)
          map_add' := fun x y ↦ congrArg Subtype.val
            (map_add d ⟨x.1, wInf_le_wFin F x.2⟩ ⟨y.1, wInf_le_wFin F y.2⟩)
          map_smul' := fun c x ↦ congrArg Subtype.val
            (map_smul d c ⟨x.1, wInf_le_wFin F x.2⟩) }
      leibniz' := fun x y ↦ congrArg Subtype.val
        (d.apply_lie_eq_sub ⟨x.1, wInf_le_wFin F x.2⟩ ⟨y.1, wInf_le_wFin F y.2⟩) }
  obtain ⟨w, hw⟩ := wInf_deriv_to_wX_inner dInf
  obtain ⟨aFin, haw⟩ := wFin_of_slInf_bracket_mem_wFin w fun x ↦ by
    rw [← hw (x : WInf F)]; exact (d ⟨_, wInf_le_wFin F (x : WInf F).2⟩).2
  refine ⟨aFin, ?_⟩
  let d' := d - LieDerivation.inner F (WFin F) (WFin F) aFin
  have hd'_wInf : ∀ x : WInf F, d' ⟨x.1, wInf_le_wFin F x.2⟩ = 0 := fun x ↦ Subtype.ext <| by
    change dInf x - ⁅(x : WX F), (aFin : WX F)⁆ = 0; rw [haw, hw x, sub_self]
  have hd'_zero : d' = 0 := LieDerivation.ext fun y ↦ Subtype.ext <| toWtilde_injective F <| by
    rw [LieDerivation.zero_apply, ZeroMemClass.coe_zero, map_zero]
    refine lemma11_centralizer_wInf_in_wtilde (toWtilde F (d' y : WX F)) fun x ↦ ?_
    rw [← toWtilde_lie]
    have hideal := lie_mem_wInf_of_mem_wInf_of_mem_wFin x.2 y.2
    have hd_xy := hd'_wInf ⟨⁅(x : WX F), (y : WX F)⁆, hideal⟩
    rw [show (⟨⁅(x : WX F), (y : WX F)⁆, wInf_le_wFin F hideal⟩ : WFin F) =
        ⁅(⟨x.1, wInf_le_wFin F x.2⟩ : WFin F), y⁆ from rfl,
      d'.apply_lie_eq_sub, hd'_wInf x, lie_zero, sub_zero] at hd_xy
    rw [show ⁅(x : WX F), (d' y : WX F)⁆ = 0 from congrArg Subtype.val hd_xy, map_zero]
  exact (sub_eq_zero.mp hd'_zero).symm

/-- Every Lie derivation of `WX F` is inner. -/
theorem theo3_derivations_wX {F : Type*} [Field F] [CharZero F]
    (d : LieDerivation F (WX F) (WX F)) :
    ∃ a : WX F, LieDerivation.inner F (WX F) (WX F) a = d :=
  theo3_of_restrict_wInf_inner wInf_deriv_to_wX_inner d

end Papers.arxiv_2507_04541

end
