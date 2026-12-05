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

public import Papers.arxiv_2506_05492.LimitStability
public import Papers.arxiv_2506_05492.InterlacingTools
public import PaperLib.Analysis.OrthogonalPolynomials.MarkovMonotonicity
public import PaperLib.Analysis.QCalculus.Laguerre
public import PaperLib.Analysis.QCalculus.HypergeomPoly

/-!
# Zeros of $q$-Laguerre and Stieltjes--Wigert Polynomials

Formalization of Section 2.2, Eqs. (9)--(13) of Martínez-Finkelshtein, Morales, and Perales
(`arXiv:2506.05492`), proved under standard Lean axioms:

1. **Definitions and bridges (Eqs. (9), (12))**: `qLaguerrePoly` ($L_n^{(b)}(x; q)$) and
   `stieltjesWigertPoly` ($S_n(x; q)$), coefficient formulas, exact degrees, alternating
   leading-coefficient signs, and pointwise bridges to `QCalculus.stieltjesWigert` and
   `QCalculus.qLaguerre`.
2. **Discrete orthogonality and Markov monotonicity**: second-order $q$-difference equation,
   orthogonality on $\{q^k : k \in \mathbb{Z}\}$ against `qLaguerreWeight`
   ($b^k / (-q^k; q)_\infty$), positivity and simplicity of all roots
   (`qLaguerrePoly_hasAllRootsIn_Ioi`), consecutive interlacing
   (`qLaguerrePoly_strictInterlaces_pred`), and Markov monotonicity in $b$
   (`qLaguerrePoly_strictRootLt_of_lt`).
3. **Tcheutia's interlacing (Eq. (11))**: $L_n^{(b)} \prec L_n^{(q^2 b)}$ and
   $L_n^{(b)} \prec L_n^{(t b)}$ for $q^2 \le t < 1$.
4. **Moak's logarithmic mesh (Eq. (10))**:
   $L_n^{(b)} \in \mathbb{P}_n^{q^2}(\mathbb{R}_{>0}) \subset \mathbb{P}_n^q(\mathbb{R}_{>0})$.
5. **Stieltjes--Wigert limit (Eqs. (12)--(13))**: coefficientwise limit
   $L_n^{(b)}(q b^{-1} x; q) \to S_n(x; q)$ as $b \to 0^+$ and
   $S_n \in \overline{\mathbb{P}_n^{q^2}}(\mathbb{R}_{>0})$.

## Source correspondence

- `little_q-jacobi.tex`, Section 2.2:
  - Eq. (9) (`QHGFLaguerre`): `qLaguerrePoly`, `coeff_qLaguerrePoly`.
  - Eq. (10) (`qlaguerrelmesh`): `qLaguerrePoly_inLogMeshClass_qSq`,
    `qLaguerrePoly_inLogMeshClass_q`.
  - Eq. (11) (`qLaguerreinterlacing`): `qLaguerrePoly_strictInterlaces_qSq`,
    `qLaguerrePoly_strictInterlaces_mul`.
  - Eq. (12) (`Stieltjes-Wigert`): `stieltjesWigertPoly`,
    `eval_stieltjesWigertPoly_eq_stieltjesWigert`, `tendsto_coeff_qLaguerrePoly_stieltjesWigert`.
  - Eq. (13) (`Stieltjeslmesh`): `stieltjesWigertPoly_inClosedLogMeshClass_qSq`.
-/

@[expose] public section

open Filter Topology
open scoped Polynomial

namespace Papers.arxiv_2506_05492

/-! ### Private algebraic and sign-transfer helpers -/

section Helpers

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (p : R[X]) (c : R) (i : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff i = p.coeff i * c ^ i := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp₁, hp₂, add_mul]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · rw [zero_mul]

private lemma qPochhammer_self_succ {R : Type*} [CommRing R] (q : R) (j : ℕ) :
    TauCeti.qPochhammer q q (j + 1) = TauCeti.qPochhammer q q j * (1 - q ^ (j + 1)) := by
  rw [TauCeti.qPochhammer_succ, ← pow_succ']

private lemma qPochhammer_shift_eq {R : Type*} [CommRing R] (a q : R) (k : ℕ) :
    (1 - a) * TauCeti.qPochhammer (a * q) q k = TauCeti.qPochhammer a q k * (1 - a * q ^ k) := by
  rw [← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]

private lemma qPochhammer_ne_zero_of_le {K : Type*} [Field K] {a q : K} {m n : ℕ} (hmn : m ≤ n)
    (hn : TauCeti.qPochhammer a q n ≠ 0) : TauCeti.qPochhammer a q m ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun k hk ↦
    TauCeti.qPochhammer_ne_zero_iff.mp hn k (lt_of_lt_of_le hk hmn)

private lemma qPochhammer_factor_ne_zero {K : Type*} [Field K] {a q : K} {k n : ℕ} (hkn : k < n)
    (hn : TauCeti.qPochhammer a q n ≠ 0) : 1 - a * q ^ k ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm ((TauCeti.qPochhammer_ne_zero_iff.mp hn) k hkn))

private lemma qPochhammer_inv_pow_succ_left {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n j : ℕ) :
    TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q (j + 1) =
      (1 - (q ^ (n + 1))⁻¹) * TauCeti.qPochhammer ((q ^ n)⁻¹) q j := by
  rw [TauCeti.qPochhammer_succ_left]
  congr 2; rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq, mul_one]

private lemma qPochhammer_inv_pow_ne_zero {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {n k : ℕ}
    (hkn : k ≤ n) (hqn : TauCeti.qPochhammer q q n ≠ 0) :
    TauCeti.qPochhammer ((q ^ n)⁻¹) q k ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j hj h
  have hqn' : q ^ j = q ^ n := by
    simpa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hq)] using congrArg (fun t ↦ q ^ n * t) h
  have hqnj : q ^ (n - j) = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero j hq)
    rw [← pow_add, Nat.add_sub_of_le (by omega), mul_one, hqn']
  have hfac := (TauCeti.qPochhammer_ne_zero_iff.mp hqn) (n - j - 1) (by omega)
  rw [← pow_succ', show n - j - 1 + 1 = n - j by omega] at hfac
  exact hfac hqnj

private lemma neg_one_pow_mul_qPochhammer_inv_pow_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {n k : ℕ} (hkn : k ≤ n) :
    0 < (-1 : ℝ) ^ k * TauCeti.qPochhammer ((q ^ n)⁻¹) q k := by
  rw [show (-1 : ℝ) ^ k * TauCeti.qPochhammer ((q ^ n)⁻¹) q k =
      ∏ j ∈ Finset.range k, (-1) * (1 - (q ^ n)⁻¹ * q ^ j) by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, TauCeti.qPochhammer_def]]
  refine Finset.prod_pos fun j hj ↦ ?_
  have h1 : 1 < (q ^ n)⁻¹ * q ^ j := by
    rw [lt_inv_mul_iff₀ (pow_pos hq₀ n), mul_one]
    exact pow_lt_pow_right_of_lt_one₀ hq₀ hq₁ (lt_of_lt_of_le (Finset.mem_range.mp hj) hkn)
  linarith

private lemma neg_one_pow_sq {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← mul_pow]; norm_num

private lemma choose_two_succ (j : ℕ) : (j + 1).choose 2 = j.choose 2 + j := by
  rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right, add_comm]

private lemma zpow_strictAnti_of_pos_of_lt_one {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictAnti (fun k : ℤ ↦ q ^ k) := fun j k hjk ↦ by
  obtain ⟨d, hd0, hdk⟩ : ∃ d : ℕ, 0 < d ∧ k = j + d := ⟨(k - j).toNat, by omega, by omega⟩
  dsimp only; rw [hdk, zpow_add₀ hq₀.ne', zpow_natCast]
  exact mul_lt_of_lt_one_right (zpow_pos hq₀ j) (pow_lt_one₀ hq₀.le hq₁ hd0.ne')

private lemma zpow_strictMono_of_one_lt {c : ℝ} (hc : 1 < c) :
    StrictMono (fun k : ℤ ↦ c ^ k) := fun j k hjk ↦ by
  obtain ⟨d, hd0, hdk⟩ : ∃ d : ℕ, 0 < d ∧ k = j + d := ⟨(k - j).toNat, by omega, by omega⟩
  dsimp only; rw [hdk, zpow_add₀ (zero_lt_one.trans hc).ne', zpow_natCast]
  exact lt_mul_of_one_lt_right (zpow_pos (zero_lt_one.trans hc) j) (one_lt_pow₀ hc hd0.ne')

private lemma no_common_root_of_strictInterlaces {p r : ℝ[X]} (h : StrictInterlaces p r)
    {z : ℝ} (hzp : p.eval z = 0) (hzr : r.eval z = 0) : False := by
  rcases List.getElem_of_mem
    (mem_sortedRootsAsc.mpr ((Polynomial.mem_roots h.ne_zero_left).mpr hzp)) with ⟨i, hi, hzi⟩
  rcases List.getElem_of_mem
    (mem_sortedRootsAsc.mpr ((Polynomial.mem_roots h.ne_zero_right).mpr hzr)) with ⟨j, hj, hzj⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := h.2.2.2.2.2.1 i hi (by omega)
    have := sortedRootsAsc_monotone (by omega : i < (sortedRootsAsc r).length) hj hij.le
    linarith
  · exact (h.2.2.2.2.2.1 i hi hj).ne (hzi.trans hzj.symm)
  · have := h.2.2.2.2.2.2 j hj (by omega)
    have := sortedRootsAsc_monotone (by omega : j + 1 < (sortedRootsAsc p).length) hi
      (Nat.succ_le_of_lt hij)
    linarith

private lemma isCoprime_of_splits_no_common_root' {f g : ℝ[X]} (hg0 : g ≠ 0)
    (hg_sp : g.Splits) (hno : ∀ z : ℝ, g.eval z = 0 → f.eval z ≠ 0) : IsCoprime f g := by
  rw [hg_sp.eq_prod_roots]
  refine IsCoprime.mul_right ⟨0, Polynomial.C g.leadingCoeff⁻¹, by
    rw [zero_mul, zero_add, ← Polynomial.C_mul,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0), Polynomial.C_1]⟩ ?_
  have haux : ∀ s : Multiset ℝ, (∀ r ∈ s, f.eval r ≠ 0) →
      IsCoprime f (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod := fun s ↦ by
    refine Multiset.induction_on s (fun _ ↦ by simpa using isCoprime_one_right) fun r s ih h ↦ ?_
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine IsCoprime.mul_right ?_ (ih fun t ht ↦ h t (Multiset.mem_cons_of_mem ht))
    exact ((Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd.mpr fun hdvd ↦
      h r (Multiset.mem_cons_self r s) (Polynomial.dvd_iff_isRoot.mp hdvd)).symm
  exact haux g.roots fun r hr ↦ hno r ((Polynomial.mem_roots hg0).mp hr)

private lemma brandenInterlaces_of_strictInterlaces_succ {p r : ℝ[X]}
    (hp_lead : 0 < p.leadingCoeff) (hr_lead : 0 < r.leadingCoeff)
    (hdeg : r.natDegree + 1 = p.natDegree) (h : StrictInterlaces p r) :
    r.BrandenInterlaces p ∧ IsCoprime r p := by
  have hlp := length_sortedRootsAsc_of_splits h.splits_left
  have hlr := length_sortedRootsAsc_of_splits h.splits_right
  have hdp := Polynomial.length_sortedRootsDesc_of_splits h.splits_left
  have hdr := Polynomial.length_sortedRootsDesc_of_splits h.splits_right
  have hint : r.HasInterlacingRoots p := by
    refine ⟨Or.inr (by omega), fun i hir hip ↦ ?_, fun i hir hip ↦ ?_⟩
    · rw [sortedRootsDesc_getElem_eq_sortedRootsAsc r hir,
        sortedRootsDesc_getElem_eq_sortedRootsAsc p hip]
      have hidx : (sortedRootsAsc p).length - 1 - i = ((sortedRootsAsc r).length - 1 - i) + 1 := by
        omega
      simp only [hidx]; exact (h.2.2.2.2.2.2 _ (by omega) (by omega)).le
    · rw [sortedRootsDesc_getElem_eq_sortedRootsAsc p hip,
        sortedRootsDesc_getElem_eq_sortedRootsAsc r hir]
      have hidx : (sortedRootsAsc p).length - 1 - (i + 1) = (sortedRootsAsc r).length - 1 - i := by
        omega
      simp only [hidx]; exact (h.2.2.2.2.2.1 _ (by omega) (by omega)).le
  exact ⟨Polynomial.brandenInterlaces_of_hasInterlacingRoots
      ⟨h.splits_right, hr_lead⟩ ⟨h.splits_left, hp_lead⟩ hint,
    isCoprime_of_splits_no_common_root' h.ne_zero_left h.splits_left
      fun _ hzp hzr ↦ no_common_root_of_strictInterlaces h hzp hzr⟩

private lemma normalize_lead_pos {p : ℝ[X]} (hp : p.leadingCoeff ≠ 0) :
    0 < (Polynomial.C p.leadingCoeff⁻¹ * p).leadingCoeff := by
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hp]; exact zero_lt_one

private lemma normalize_back {p : ℝ[X]} (hp : p.leadingCoeff ≠ 0) :
    Polynomial.C p.leadingCoeff * (Polynomial.C p.leadingCoeff⁻¹ * p) = p := by
  rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hp, Polynomial.C_1, one_mul]

private lemma transfer_sign_of_same_sign {p f : ℝ[X]} {z : ℝ} {k : ℕ}
    (hlead : 0 < f.leadingCoeff * p.leadingCoeff)
    (h1 : 0 < (-1 : ℝ) ^ k * (Polynomial.C p.leadingCoeff⁻¹ * p).eval z)
    (hsame : 0 < f.eval z * p.eval z) :
    0 < (-1 : ℝ) ^ k * (Polynomial.C f.leadingCoeff⁻¹ * f).eval z := by
  have h2 : 0 < (Polynomial.C f.leadingCoeff⁻¹ * f).eval z *
      (Polynomial.C p.leadingCoeff⁻¹ * p).eval z := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    have hprod := mul_pos (inv_pos.mpr hlead) hsame
    rw [mul_inv] at hprod; linarith [show f.leadingCoeff⁻¹ * f.eval z *
      (p.leadingCoeff⁻¹ * p.eval z) =
      f.leadingCoeff⁻¹ * p.leadingCoeff⁻¹ * (f.eval z * p.eval z) by ring]
  have hmul := mul_pos h1 h2
  rw [show ((-1 : ℝ) ^ k * (Polynomial.C p.leadingCoeff⁻¹ * p).eval z) *
    ((Polynomial.C f.leadingCoeff⁻¹ * f).eval z * (Polynomial.C p.leadingCoeff⁻¹ * p).eval z) =
    ((Polynomial.C p.leadingCoeff⁻¹ * p).eval z) ^ 2 *
      ((-1 : ℝ) ^ k * (Polynomial.C f.leadingCoeff⁻¹ * f).eval z) by ring] at hmul
  exact pos_of_mul_pos_right hmul (sq_nonneg _)

private lemma strictInterlaces_left_of_same_sign {p r f : ℝ[X]} {m : ℕ}
    (hp_deg : p.natDegree = m + 1) (hr_deg : r.natDegree = m) (hf_deg : f.natDegree = m + 1)
    (hpr : StrictInterlaces p r) (hlead : 0 < f.leadingCoeff * p.leadingCoeff)
    (hsame : ∀ z ∈ r.roots, 0 < f.eval z * p.eval z) : StrictInterlaces f r := by
  have hp_lc := Polynomial.leadingCoeff_ne_zero.mpr hpr.ne_zero_left
  have hr_lc := Polynomial.leadingCoeff_ne_zero.mpr hpr.ne_zero_right
  have hf_lc := left_ne_zero_of_mul hlead.ne'
  set p' := Polynomial.C p.leadingCoeff⁻¹ * p
  set r' := Polynomial.C r.leadingCoeff⁻¹ * r
  set f' := Polynomial.C f.leadingCoeff⁻¹ * f
  have hp'_lead := normalize_lead_pos hp_lc
  have hr'_lead := normalize_lead_pos hr_lc
  have hf'_lead := normalize_lead_pos hf_lc
  have hp'_deg : p'.natDegree = m + 1 :=
    (Polynomial.natDegree_C_mul (inv_ne_zero hp_lc)).trans hp_deg
  have hr'_deg : r'.natDegree = m := (Polynomial.natDegree_C_mul (inv_ne_zero hr_lc)).trans hr_deg
  have hf'_deg : f'.natDegree = m + 1 :=
    (Polynomial.natDegree_C_mul (inv_ne_zero hf_lc)).trans hf_deg
  have hpr' := (hpr.C_mul_left (inv_ne_zero hp_lc)).C_mul_right (inv_ne_zero hr_lc)
  obtain ⟨hbr_pr, hcop_pr⟩ :=
    brandenInterlaces_of_strictInterlaces_succ hp'_lead hr'_lead (by rw [hr'_deg, hp'_deg]) hpr'
  have hsign : ∀ (k : ℕ) (hk : k < r'.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ (k + 1) * f'.eval r'.sortedRootsDesc[k] := fun k hk ↦ by
    have hz_r : r'.sortedRootsDesc[k] ∈ r.roots := by
      rw [← Polynomial.roots_C_mul r (inv_ne_zero hr_lc)]
      exact Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk)
    exact transfer_sign_of_same_sign hlead
      (Polynomial.eval_sortedRootsDesc_right_sign_pos_of_brandenInterlaces_of_isCoprime
        ⟨hpr'.splits_right, hr'_lead⟩ ⟨hpr'.splits_left, hp'_lead⟩ hcop_pr hbr_pr hk)
      (hsame _ hz_r)
  obtain ⟨_, hbr_fr⟩ := Polynomial.brandenInterlaces_right_of_eval_sortedRootsDesc_sign
    ⟨hpr'.splits_right, hr'_lead⟩ hpr'.nodup_right hf'_lead
    (Or.inr (by rw [hr'_deg, hf'_deg])) hsign
  have hcop_fr : IsCoprime r' f' := (isCoprime_of_splits_no_common_root' hpr'.ne_zero_right
    hpr'.splits_right fun z hzr hzf ↦ by
      rcases List.getElem_of_mem (Polynomial.mem_sortedRootsDesc.mpr
        ((Polynomial.mem_roots hpr'.ne_zero_right).mpr hzr)) with ⟨k, hk, rfl⟩
      have hpos := hsign k hk; rw [hzf, mul_zero] at hpos; exact lt_irrefl 0 hpos).symm
  have hfr' := strictInterlaces_of_brandenInterlaces_succ
    (Polynomial.leadingCoeff_ne_zero.mp hf'_lead.ne') hpr'.ne_zero_right hbr_fr
    (by rw [hr'_deg, hf'_deg]) hcop_fr
  rw [← normalize_back hf_lc, ← normalize_back hr_lc]
  exact (hfr'.C_mul_left hf_lc).C_mul_right hr_lc

private lemma strictInterlaces_right_of_same_sign {p r f : ℝ[X]} {n : ℕ}
    (hp_deg : p.natDegree = n + 1) (hr_deg : r.natDegree = n) (hf_deg : f.natDegree = n)
    (hpr : StrictInterlaces p r) (hlead : 0 < f.leadingCoeff * r.leadingCoeff)
    (hsame : ∀ z ∈ p.roots, 0 < f.eval z * r.eval z) : StrictInterlaces p f := by
  have hp_lc := Polynomial.leadingCoeff_ne_zero.mpr hpr.ne_zero_left
  have hr_lc := Polynomial.leadingCoeff_ne_zero.mpr hpr.ne_zero_right
  have hf_lc := left_ne_zero_of_mul hlead.ne'
  set p' := Polynomial.C p.leadingCoeff⁻¹ * p
  set r' := Polynomial.C r.leadingCoeff⁻¹ * r
  set f' := Polynomial.C f.leadingCoeff⁻¹ * f
  have hp'_lead := normalize_lead_pos hp_lc
  have hr'_lead := normalize_lead_pos hr_lc
  have hf'_lead := normalize_lead_pos hf_lc
  have hp'_deg : p'.natDegree = n + 1 :=
    (Polynomial.natDegree_C_mul (inv_ne_zero hp_lc)).trans hp_deg
  have hr'_deg : r'.natDegree = n := (Polynomial.natDegree_C_mul (inv_ne_zero hr_lc)).trans hr_deg
  have hf'_deg : f'.natDegree = n := (Polynomial.natDegree_C_mul (inv_ne_zero hf_lc)).trans hf_deg
  have hpr' := (hpr.C_mul_left (inv_ne_zero hp_lc)).C_mul_right (inv_ne_zero hr_lc)
  obtain ⟨hbr_pr, hcop_pr⟩ :=
    brandenInterlaces_of_strictInterlaces_succ hp'_lead hr'_lead (by rw [hr'_deg, hp'_deg]) hpr'
  have hsign : ∀ (k : ℕ) (hk : k < p'.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ k * f'.eval p'.sortedRootsDesc[k] := fun k hk ↦ by
    have hz_p : p'.sortedRootsDesc[k] ∈ p.roots := by
      rw [← Polynomial.roots_C_mul p (inv_ne_zero hp_lc)]
      exact Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem hk)
    exact transfer_sign_of_same_sign hlead
      (Polynomial.eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime
        ⟨hpr'.splits_right, hr'_lead⟩ ⟨hpr'.splits_left, hp'_lead⟩ hcop_pr hbr_pr hk)
      (hsame _ hz_p)
  obtain ⟨_, hbr_pf⟩ := Polynomial.brandenInterlaces_of_eval_sortedRootsDesc_sign
    ⟨hpr'.splits_left, hp'_lead⟩ hpr'.nodup_left hf'_lead
    (Or.inr (by rw [hf'_deg, hp'_deg])) hsign
  have hcop_fp : IsCoprime f' p' := isCoprime_of_splits_no_common_root' hpr'.ne_zero_left
    hpr'.splits_left fun z hzp hzf ↦ by
      rcases List.getElem_of_mem (Polynomial.mem_sortedRootsDesc.mpr
        ((Polynomial.mem_roots hpr'.ne_zero_left).mpr hzp)) with ⟨k, hk, rfl⟩
      have hpos := hsign k hk; rw [hzf, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hpf' := strictInterlaces_of_brandenInterlaces_succ
    hpr'.ne_zero_left (Polynomial.leadingCoeff_ne_zero.mp hf'_lead.ne') hbr_pf
    (by rw [hf'_deg, hp'_deg]) hcop_fp
  rw [← normalize_back hp_lc, ← normalize_back hf_lc]
  exact (hpf'.C_mul_left hp_lc).C_mul_right hf_lc

end Helpers

/-! ### Section 1: $q$-Laguerre and Stieltjes--Wigert polynomials (Eqs. (9), (12)) -/

section DefinitionsField

variable {K : Type*} [Field K]

/-- The $q$-Laguerre polynomial (Eq. (9), `QHGFLaguerre`):
$L_n^{(b)}(x; q) = \frac{(b; q)_n}{(q; q)_n} {}_1\phi_1(q^{-n}; b; q, -q^n b x) \in K[X]$. -/
noncomputable def qLaguerrePoly (n : ℕ) (b q : K) : K[X] :=
  Polynomial.C (TauCeti.qPochhammer b q n / TauCeti.qPochhammer q q n) *
    (QCalculus.phi11Poly n b q).comp (Polynomial.C (-q ^ n * b) * Polynomial.X)

theorem qLaguerrePoly_def (n : ℕ) (b q : K) :
    qLaguerrePoly n b q =
      Polynomial.C (TauCeti.qPochhammer b q n / TauCeti.qPochhammer q q n) *
        (QCalculus.phi11Poly n b q).comp (Polynomial.C (-q ^ n * b) * Polynomial.X) := rfl

/-- The Stieltjes--Wigert polynomial (Eq. (12), `Stieltjes-Wigert`):
$S_n(x; q) = \frac{1}{(q; q)_n} {}_1\phi_1(q^{-n}; 0; q, -q^{n+1} x) \in K[X]$. -/
noncomputable def stieltjesWigertPoly (n : ℕ) (q : K) : K[X] :=
  Polynomial.C (TauCeti.qPochhammer q q n)⁻¹ *
    (QCalculus.phi11Poly n 0 q).comp (Polynomial.C (-q ^ (n + 1)) * Polynomial.X)

theorem stieltjesWigertPoly_def (n : ℕ) (q : K) :
    stieltjesWigertPoly n q =
      Polynomial.C (TauCeti.qPochhammer q q n)⁻¹ *
        (QCalculus.phi11Poly n 0 q).comp (Polynomial.C (-q ^ (n + 1)) * Polynomial.X) := rfl

/-- Explicit coefficient formula for `qLaguerrePoly` (Eq. (9)). -/
@[simp]
theorem coeff_qLaguerrePoly (n : ℕ) (b q : K) (k : ℕ) :
    (qLaguerrePoly n b q).coeff k =
      if k ≤ n then
        (TauCeti.qPochhammer b q n / TauCeti.qPochhammer q q n) *
          (TauCeti.qPochhammer ((q ^ n)⁻¹) q k /
            (TauCeti.qPochhammer b q k * TauCeti.qPochhammer q q k)) *
          q ^ (k.choose 2 + n * k) * b ^ k
      else 0 := by
  rw [qLaguerrePoly_def, Polynomial.coeff_C_mul, coeff_comp_C_mul_X, QCalculus.coeff_phi11Poly]
  split_ifs with hkn
  · have hsign : (-1 : K) ^ k * q ^ k.choose 2 * (-q ^ n * b) ^ k =
        q ^ (k.choose 2 + n * k) * b ^ k := by
      rw [show (-q ^ n * b : K) = (-1) * (q ^ n * b) by ring, mul_pow, mul_pow, ← pow_mul,
        pow_add]
      calc
        (-1 : K) ^ k * q ^ k.choose 2 * ((-1 : K) ^ k * (q ^ (n * k) * b ^ k))
            = ((-1 : K) ^ k * (-1 : K) ^ k) * (q ^ k.choose 2 * q ^ (n * k) * b ^ k) := by ring
        _ = q ^ k.choose 2 * q ^ (n * k) * b ^ k := by rw [neg_one_pow_sq, one_mul]
    calc
      _ = (TauCeti.qPochhammer b q n / TauCeti.qPochhammer q q n) *
            (TauCeti.qPochhammer ((q ^ n)⁻¹) q k /
              (TauCeti.qPochhammer b q k * TauCeti.qPochhammer q q k)) *
            ((-1 : K) ^ k * q ^ k.choose 2 * (-q ^ n * b) ^ k) := by ring
      _ = _ := by rw [hsign]; ring
  · simp

/-- Explicit coefficient formula for `stieltjesWigertPoly` (Eq. (12)). -/
@[simp]
theorem coeff_stieltjesWigertPoly (n : ℕ) (q : K) (k : ℕ) :
    (stieltjesWigertPoly n q).coeff k =
      if k ≤ n then
        (TauCeti.qPochhammer q q n)⁻¹ *
          (TauCeti.qPochhammer ((q ^ n)⁻¹) q k / TauCeti.qPochhammer q q k) *
          q ^ (k.choose 2 + (n + 1) * k)
      else 0 := by
  rw [stieltjesWigertPoly_def, Polynomial.coeff_C_mul, coeff_comp_C_mul_X,
    QCalculus.coeff_phi11Poly]
  split_ifs with hkn
  · have hsign : (-1 : K) ^ k * q ^ k.choose 2 * (-q ^ (n + 1)) ^ k =
        q ^ (k.choose 2 + (n + 1) * k) := by
      rw [show (-q ^ (n + 1) : K) = (-1) * q ^ (n + 1) by ring, mul_pow, ← pow_mul, pow_add]
      calc
        (-1 : K) ^ k * q ^ k.choose 2 * ((-1 : K) ^ k * q ^ ((n + 1) * k))
            = ((-1 : K) ^ k * (-1 : K) ^ k) * (q ^ k.choose 2 * q ^ ((n + 1) * k)) := by ring
        _ = q ^ k.choose 2 * q ^ ((n + 1) * k) := by rw [neg_one_pow_sq, one_mul]
    rw [TauCeti.qPochhammer_zero_left, one_mul]
    calc
      _ = (TauCeti.qPochhammer q q n)⁻¹ *
            (TauCeti.qPochhammer ((q ^ n)⁻¹) q k / TauCeti.qPochhammer q q k) *
            ((-1 : K) ^ k * q ^ k.choose 2 * (-q ^ (n + 1)) ^ k) := by ring
      _ = _ := by rw [hsign]
  · simp

@[simp] theorem qLaguerrePoly_zero (b q : K) : qLaguerrePoly 0 b q = 1 := by
  ext k; cases k <;> simp [Polynomial.coeff_one]

@[simp] theorem eval_qLaguerrePoly_zero (n : ℕ) (b q : K) :
    (qLaguerrePoly n b q).eval 0 = TauCeti.qPochhammer b q n / TauCeti.qPochhammer q q n := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]; simp

@[simp] theorem stieltjesWigertPoly_zero (q : K) : stieltjesWigertPoly 0 q = 1 := by
  ext k; cases k <;> simp [Polynomial.coeff_one]

@[simp] theorem eval_stieltjesWigertPoly_zero (n : ℕ) (q : K) :
    (stieltjesWigertPoly n q).eval 0 = (TauCeti.qPochhammer q q n)⁻¹ := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]; simp

theorem natDegree_qLaguerrePoly_le (n : ℕ) (b q : K) : (qLaguerrePoly n b q).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk; simp [Nat.not_le_of_gt hk]

theorem natDegree_stieltjesWigertPoly_le (n : ℕ) (q : K) :
    (stieltjesWigertPoly n q).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk; simp [Nat.not_le_of_gt hk]

/-! #### Universal coefficient recurrences for `qLaguerrePoly` -/

private lemma coeff_qLaguerrePoly_step_k {q b : K} (hq : q ≠ 0) {n j : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0) :
    (qLaguerrePoly n b q).coeff (j + 1) * (1 - b * q ^ j) * (1 - q ^ (j + 1)) =
      (qLaguerrePoly n b q).coeff j * (q ^ n - q ^ j) * q ^ j * b := by
  by_cases hjlt : j < n
  · have h1bj := qPochhammer_factor_ne_zero hjlt hb
    have h1bj' : 1 - q ^ j * b ≠ 0 := by rwa [mul_comm]
    have h1qj : 1 - q ^ (j + 1) ≠ 0 := by
      have := qPochhammer_factor_ne_zero hjlt hqn; rwa [← pow_succ'] at this
    have hbj := qPochhammer_ne_zero_of_le hjlt.le hb
    have hqj := qPochhammer_ne_zero_of_le hjlt.le hqn
    simp only [coeff_qLaguerrePoly, Nat.succ_le_of_lt hjlt, hjlt.le, ↓reduceIte]
    rw [TauCeti.qPochhammer_succ ((q ^ n)⁻¹) q j, TauCeti.qPochhammer_succ b q j,
      qPochhammer_self_succ q j, choose_two_succ,
      show j.choose 2 + j + n * (j + 1) = (j.choose 2 + n * j) + n + j by ring,
      pow_add q ((j.choose 2 + n * j) + n) j, pow_add q (j.choose 2 + n * j) n, pow_succ b j]
    field_simp [hq, h1bj, h1bj', h1qj, hbj, hqj, hqn, pow_ne_zero n hq]
  · rcases eq_or_lt_of_le (not_lt.mp hjlt) with rfl | hgt
    · simp only [coeff_qLaguerrePoly, show ¬ n + 1 ≤ n by omega, ↓reduceIte]; ring
    · simp only [coeff_qLaguerrePoly, show ¬ j + 1 ≤ n by omega, show ¬ j ≤ n by omega, ↓reduceIte]
      ring

private lemma coeff_qLaguerrePoly_step_nk {q b : K} (hq : q ≠ 0) {n j : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0) (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    (qLaguerrePoly (n + 1) b q).coeff (j + 1) * (1 - b * q ^ j) * (1 - q ^ (j + 1)) =
      -(qLaguerrePoly n b q).coeff j * (1 - b * q ^ n) * q ^ (2 * j) * b := by
  by_cases hjn : j ≤ n
  · have h1bj := qPochhammer_factor_ne_zero (Nat.lt_succ_of_le hjn) hb
    have h1qj : 1 - q ^ (j + 1) ≠ 0 := by
      have := qPochhammer_factor_ne_zero (Nat.lt_succ_of_le hjn) hqn; rwa [← pow_succ'] at this
    have h1qn : 1 - q ^ (n + 1) ≠ 0 := by
      have := qPochhammer_factor_ne_zero (Nat.lt_succ_self n) hqn; rwa [← pow_succ'] at this
    have hqn' := qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn
    have hqj := qPochhammer_ne_zero_of_le (by omega : j ≤ n + 1) hqn
    have hbj := qPochhammer_ne_zero_of_le (by omega : j ≤ n + 1) hb
    simp only [coeff_qLaguerrePoly, Nat.succ_le_succ hjn, hjn, ↓reduceIte]
    rw [TauCeti.qPochhammer_succ b q n, TauCeti.qPochhammer_succ b q j, qPochhammer_self_succ q n,
      qPochhammer_self_succ q j, qPochhammer_inv_pow_succ_left hq n j, choose_two_succ,
      show j.choose 2 + j + (n + 1) * (j + 1) = (j.choose 2 + n * j) + (n + 1) + 2 * j by ring,
      pow_add q ((j.choose 2 + n * j) + (n + 1)) (2 * j),
      pow_add q (j.choose 2 + n * j) (n + 1), pow_succ b j]
    field_simp [hq, h1bj, h1qj, h1qn, hqn', hqj, hbj, pow_ne_zero (n + 1) hq]; ring
  · simp only [coeff_qLaguerrePoly, show ¬ j + 1 ≤ n + 1 by omega, hjn, ↓reduceIte]; ring

private lemma coeff_qLaguerrePoly_step_b {q b : K} {n j : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0) :
    (qLaguerrePoly n (q * b) q).coeff j * (1 - b * q ^ j) =
      (qLaguerrePoly n b q).coeff j * (1 - b * q ^ n) * q ^ j := by
  by_cases hjn : j ≤ n
  · have h1b : 1 - b ≠ 0 := by simpa using qPochhammer_factor_ne_zero (Nat.succ_pos n) hb
    have h1bj := qPochhammer_factor_ne_zero (Nat.lt_succ_of_le hjn) hb
    have hbj := qPochhammer_ne_zero_of_le (by omega : j ≤ n + 1) hb
    have hqj := qPochhammer_ne_zero_of_le hjn hqn
    have hqb_n : TauCeti.qPochhammer (q * b) q n =
        TauCeti.qPochhammer b q n * (1 - b * q ^ n) / (1 - b) := by
      have h := qPochhammer_shift_eq b q n; rw [mul_comm b q] at h
      exact eq_div_of_mul_eq h1b (by linear_combination h)
    have hqb_j : TauCeti.qPochhammer (q * b) q j =
        TauCeti.qPochhammer b q j * (1 - b * q ^ j) / (1 - b) := by
      have h := qPochhammer_shift_eq b q j; rw [mul_comm b q] at h
      exact eq_div_of_mul_eq h1b (by linear_combination h)
    simp only [coeff_qLaguerrePoly, hjn, ↓reduceIte]
    rw [hqb_n, hqb_j, mul_pow q b j]
    field_simp [h1b, h1bj, hbj, hqj, hqn]
  · simp only [coeff_qLaguerrePoly, hjn, ↓reduceIte]; ring

private lemma coeff_qLaguerrePoly_step_n {q b : K} (hq : q ≠ 0) {n j : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0) (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    (qLaguerrePoly (n + 1) b q).coeff j * (q ^ (n + 1) - q ^ j) =
      -(qLaguerrePoly n b q).coeff j * (1 - b * q ^ n) * q ^ j := by
  by_cases hjn : j ≤ n
  · have h1qn : 1 - q ^ (n + 1) ≠ 0 := by
      have := qPochhammer_factor_ne_zero (Nat.lt_succ_self n) hqn; rwa [← pow_succ'] at this
    have hqn' := qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn
    have hqj := qPochhammer_ne_zero_of_le (by omega : j ≤ n + 1) hqn
    have hbj := qPochhammer_ne_zero_of_le hjn hb
    have hsh := qPochhammer_shift_eq ((q ^ (n + 1))⁻¹) q j
    rw [show (q ^ (n + 1))⁻¹ * q = (q ^ n)⁻¹ by
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq, mul_one]] at hsh
    have h1qi_eq : 1 - (q ^ (n + 1))⁻¹ = -(1 - q ^ (n + 1)) / q ^ (n + 1) := by
      field_simp [pow_ne_zero (n + 1) hq]; ring
    have h1qi : 1 - (q ^ (n + 1))⁻¹ ≠ 0 := by
      rw [h1qi_eq]; exact div_ne_zero (neg_ne_zero.mpr h1qn) (pow_ne_zero (n + 1) hq)
    have hqinv : TauCeti.qPochhammer ((q ^ n)⁻¹) q j =
        TauCeti.qPochhammer ((q ^ (n + 1))⁻¹) q j * (1 - (q ^ (n + 1))⁻¹ * q ^ j) /
          (-(1 - q ^ (n + 1)) / q ^ (n + 1)) := by
      rw [← h1qi_eq]; exact eq_div_of_mul_eq h1qi (by linear_combination hsh)
    simp only [coeff_qLaguerrePoly, Nat.le_succ_of_le hjn, hjn, ↓reduceIte]
    rw [TauCeti.qPochhammer_succ b q n, qPochhammer_self_succ q n, hqinv,
      show j.choose 2 + (n + 1) * j = (j.choose 2 + n * j) + j by ring,
      pow_add q (j.choose 2 + n * j) j]
    field_simp [hq, h1qn, hqn', hqj, hbj, pow_ne_zero (n + 1) hq]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (not_le.mp hjn)) with hEq | hgt
    · rw [← hEq, Nat.succ_eq_add_one, sub_self, mul_zero]
      simp only [coeff_qLaguerrePoly, show ¬ n + 1 ≤ n by omega, ↓reduceIte]; ring
    · simp only [coeff_qLaguerrePoly, show ¬ j ≤ n + 1 by omega, hjn, ↓reduceIte]; ring

/-- Raising identity for `qLaguerrePoly` over a field `K`:
$L_n^{(q b)}(x; q) - b (1 + x) L_n^{(q b)}(q x; q) = (1 - q^{n+1}) L_{n+1}^{(b)}(x; q)$. -/
theorem qLaguerrePoly_raising_eq {q b : K} (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0)
    (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    qLaguerrePoly n (q * b) q -
        Polynomial.C b * (1 + Polynomial.X) *
          (qLaguerrePoly n (q * b) q).comp (Polynomial.C q * Polynomial.X) =
      Polynomial.C (1 - q ^ (n + 1)) * qLaguerrePoly (n + 1) b q := by
  have hqn' := qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn
  have hb' := qPochhammer_ne_zero_of_le (Nat.le_succ n) hb
  ext k
  simp only [Polynomial.coeff_sub, mul_add, mul_one, add_mul, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, mul_assoc]
  cases k with
  | zero =>
    simp only [coeff_qLaguerrePoly, Nat.zero_le, ↓reduceIte, TauCeti.qPochhammer_zero, pow_zero,
      mul_one, div_one, Polynomial.coeff_X_mul_zero, coeff_comp_C_mul_X]
    rw [TauCeti.qPochhammer_succ_left b q n, qPochhammer_self_succ q n, mul_comm b q]
    have h1q : 1 - q ^ (n + 1) ≠ 0 := by
      have := qPochhammer_factor_ne_zero (Nat.lt_succ_self n) hqn; rwa [← pow_succ'] at this
    field_simp [h1q, hqn']; ring
  | succ j =>
    rw [Polynomial.coeff_X_mul, coeff_comp_C_mul_X, coeff_comp_C_mul_X]
    by_cases hjn : j ≤ n
    · have h1bj := qPochhammer_factor_ne_zero (Nat.lt_succ_of_le hjn) hb
      have h1qj : 1 - q ^ (j + 1) ≠ 0 := by
        have := qPochhammer_factor_ne_zero (Nat.lt_succ_of_le hjn) hqn; rwa [← pow_succ'] at this
      have hk := coeff_qLaguerrePoly_step_k (j := j) hq hb' hqn'
      have hnk := coeff_qLaguerrePoly_step_nk (j := j) hq hb hqn
      have hbj0 := coeff_qLaguerrePoly_step_b (j := j) hb hqn'
      have hbj1 : (qLaguerrePoly n (q * b) q).coeff (j + 1) * (1 - b * q ^ (j + 1)) =
          (qLaguerrePoly n b q).coeff (j + 1) * (1 - b * q ^ n) * q ^ (j + 1) := by
        rcases eq_or_lt_of_le hjn with rfl | hjlt
        · simp only [coeff_qLaguerrePoly, show ¬ j + 1 ≤ j by omega, ↓reduceIte]; ring
        · exact coeff_qLaguerrePoly_step_b (j := j + 1) hb hqn'
      apply mul_left_cancel₀ (mul_ne_zero h1bj h1qj)
      rw [show q ^ (2 * j) = q ^ j * q ^ j by rw [two_mul, pow_add]] at hnk
      rw [pow_succ q j] at hbj1 ⊢
      linear_combination (1 - b * q ^ j) * (1 - q ^ (j + 1)) * hbj1 +
        (1 - b * q ^ n) * q ^ j * q * hk - b * q ^ j * (1 - q ^ (j + 1)) * hbj0 -
        (1 - q ^ (n + 1)) * hnk
    · simp only [coeff_qLaguerrePoly, show ¬ j + 1 ≤ n by omega, hjn,
        show ¬ j + 1 ≤ n + 1 by omega, ↓reduceIte]; ring

end DefinitionsField

section BridgesAndReal

/-- Pointwise evaluation bridge to `QCalculus.stieltjesWigert` over any normed field `𝕜`. -/
theorem eval_stieltjesWigertPoly_eq_stieltjesWigert {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : q ≠ 0) (n : ℕ) (x : 𝕜) :
    (stieltjesWigertPoly n q).eval x = QCalculus.stieltjesWigert n q x := by
  rw [stieltjesWigertPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    QCalculus.eval_phi11Poly_eq_phi11 hq, QCalculus.stieltjesWigert_def, inv_pow, neg_mul]

/-- Pointwise evaluation bridge to `QCalculus.qLaguerre` for $b = q^{\alpha + 1}$ over `ℝ`. -/
theorem eval_qLaguerrePoly_eq_qLaguerre {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ)
    {α : ℝ} (hα : -1 < α) (x : ℝ) :
    (qLaguerrePoly n (q ^ (α + 1)) q).eval x = QCalculus.qLaguerre n α q x := by
  induction n generalizing α x with
  | zero => simp [qLaguerrePoly_zero, QCalculus.qLaguerre_zero]
  | succ m ih =>
    have hb_lt : q ^ (α + 1) < 1 := Real.rpow_lt_one hq₀.le hq₁ (by linarith)
    have hqb_eq : q * q ^ (α + 1) = q ^ ((α + 1) + 1) := by
      rw [Real.rpow_add hq₀ (α + 1) 1, Real.rpow_one, mul_comm]
    have hraise_poly := congrArg (Polynomial.eval x) (qLaguerrePoly_raising_eq hq₀.ne'
      (TauCeti.qPochhammer_pos hb_lt hq₀.le hq₁.le (m + 1)).ne'
      (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le (m + 1)).ne')
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_comp, hqb_eq] at hraise_poly
    rw [ih (by linarith) x, ih (by linarith) (q * x)] at hraise_poly
    have h1q : 1 - q ^ (m + 1) ≠ 0 :=
      sub_ne_zero.mpr (pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero m)).ne'
    exact mul_left_cancel₀ h1q
      (hraise_poly.symm.trans (QCalculus.qLaguerre_raising_eq hq₀ hq₁.ne m α x))

/-- Exact degree of `qLaguerrePoly n b q` for $0 < q < 1$ and $0 < b < 1$. -/
theorem natDegree_qLaguerrePoly_real {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (n : ℕ) : (qLaguerrePoly n b q).natDegree = n := by
  apply le_antisymm (natDegree_qLaguerrePoly_le n b q)
  refine Polynomial.le_natDegree_of_ne_zero ?_
  simp only [coeff_qLaguerrePoly, le_refl, ↓reduceIte]
  have hqn := (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  have hbn := (TauCeti.qPochhammer_pos hb₁ hq₀.le hq₁.le n).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero hbn hqn)
    (div_ne_zero (qPochhammer_inv_pow_ne_zero hq₀.ne' le_rfl hqn) (mul_ne_zero hbn hqn)))
    (pow_ne_zero _ hq₀.ne')) (pow_ne_zero n hb₀.ne')

theorem qLaguerrePoly_ne_zero {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hb₁ : b < 1) (n : ℕ) :
    qLaguerrePoly n b q ≠ 0 := fun h0 ↦ by
  have h := congrArg (Polynomial.eval 0) h0
  rw [eval_qLaguerrePoly_zero, Polynomial.eval_zero] at h
  exact (div_pos (TauCeti.qPochhammer_pos hb₁ hq₀.le hq₁.le n)
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n)).ne' h

theorem leadingCoeff_qLaguerrePoly {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (n : ℕ) :
    (qLaguerrePoly n b q).leadingCoeff =
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q n / (TauCeti.qPochhammer q q n) ^ 2) *
        q ^ (n.choose 2 + n * n) * b ^ n := by
  rw [Polynomial.leadingCoeff, natDegree_qLaguerrePoly_real hq₀ hq₁ hb₀ hb₁ n,
    coeff_qLaguerrePoly, ite_eq_left le_rfl]
  have hbn := (TauCeti.qPochhammer_pos hb₁ hq₀.le hq₁.le n).ne'
  have hqn := (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  field_simp [hbn, hqn]

/-- Alternating leading-coefficient sign: $(-1)^n \mathrm{lc}(L_n^{(b)}) > 0$. -/
theorem mul_leadingCoeff_qLaguerrePoly_pos {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * (qLaguerrePoly n b q).leadingCoeff := by
  rw [leadingCoeff_qLaguerrePoly hq₀ hq₁ hb₀ hb₁ n,
    show (-1 : ℝ) ^ n * ((TauCeti.qPochhammer ((q ^ n)⁻¹) q n / (TauCeti.qPochhammer q q n) ^ 2) *
        q ^ (n.choose 2 + n * n) * b ^ n) =
      (((-1 : ℝ) ^ n * TauCeti.qPochhammer ((q ^ n)⁻¹) q n) / (TauCeti.qPochhammer q q n) ^ 2) *
        q ^ (n.choose 2 + n * n) * b ^ n by ring]
  exact mul_pos (mul_pos (div_pos (neg_one_pow_mul_qPochhammer_inv_pow_pos hq₀ hq₁ le_rfl)
    (sq_pos_of_pos (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n))) (pow_pos hq₀ _))
    (pow_pos hb₀ n)

/-- Exact degree of `stieltjesWigertPoly n q` for $0 < q < 1$. -/
theorem natDegree_stieltjesWigertPoly_real {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ) :
    (stieltjesWigertPoly n q).natDegree = n := by
  apply le_antisymm (natDegree_stieltjesWigertPoly_le n q)
  refine Polynomial.le_natDegree_of_ne_zero ?_
  simp only [coeff_stieltjesWigertPoly, le_refl, ↓reduceIte]
  have hqn := (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero hqn)
    (div_ne_zero (qPochhammer_inv_pow_ne_zero hq₀.ne' le_rfl hqn) hqn)) (pow_ne_zero _ hq₀.ne')

theorem stieltjesWigertPoly_ne_zero {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ) :
    stieltjesWigertPoly n q ≠ 0 := fun h0 ↦ by
  have h := congrArg (Polynomial.eval 0) h0
  rw [eval_stieltjesWigertPoly_zero, Polynomial.eval_zero] at h
  exact (inv_pos.mpr (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n)).ne' h

theorem leadingCoeff_stieltjesWigertPoly {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ) :
    (stieltjesWigertPoly n q).leadingCoeff =
      (TauCeti.qPochhammer ((q ^ n)⁻¹) q n / (TauCeti.qPochhammer q q n) ^ 2) *
        q ^ (n.choose 2 + (n + 1) * n) := by
  rw [Polynomial.leadingCoeff, natDegree_stieltjesWigertPoly_real hq₀ hq₁ n,
    coeff_stieltjesWigertPoly, ite_eq_left le_rfl]
  have hqn := (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n).ne'
  field_simp [hqn]

theorem mul_leadingCoeff_stieltjesWigertPoly_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * (stieltjesWigertPoly n q).leadingCoeff := by
  rw [leadingCoeff_stieltjesWigertPoly hq₀ hq₁ n,
    show (-1 : ℝ) ^ n * ((TauCeti.qPochhammer ((q ^ n)⁻¹) q n / (TauCeti.qPochhammer q q n) ^ 2) *
        q ^ (n.choose 2 + (n + 1) * n)) =
      (((-1 : ℝ) ^ n * TauCeti.qPochhammer ((q ^ n)⁻¹) q n) / (TauCeti.qPochhammer q q n) ^ 2) *
        q ^ (n.choose 2 + (n + 1) * n) by ring]
  exact mul_pos (div_pos (neg_one_pow_mul_qPochhammer_inv_pow_pos hq₀ hq₁ le_rfl)
    (sq_pos_of_pos (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n))) (pow_pos hq₀ _)

end BridgesAndReal

/-! ### Section 2: Second-order $q$-difference equation and discrete orthogonality -/

section DiscreteOrthogonality

/-- Polynomial second-order $q$-difference equation for `qLaguerrePoly` over a field `K`:
$b (1 + X)(L_n^{(b)}(q X) - L_n^{(b)}(X)) + q (L_n^{(b)}(q^{-1} X) - L_n^{(b)}(X))
= b (q^n - 1) X L_n^{(b)}(X)$. -/
theorem qLaguerrePoly_qDiffEq_poly {K : Type*} [Field K] {q b : K} (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0) :
    Polynomial.C b * (1 + Polynomial.X) *
        ((qLaguerrePoly n b q).comp (Polynomial.C q * Polynomial.X) - qLaguerrePoly n b q) +
      Polynomial.C q *
        ((qLaguerrePoly n b q).comp (Polynomial.C q⁻¹ * Polynomial.X) - qLaguerrePoly n b q) =
      Polynomial.C (b * (q ^ n - 1)) * Polynomial.X * qLaguerrePoly n b q := by
  ext k
  simp only [Polynomial.coeff_add, mul_add, mul_one, add_mul, mul_sub, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, mul_assoc]
  cases k with
  | zero => simp
  | succ j =>
    simp only [Polynomial.coeff_X_mul, coeff_comp_C_mul_X]
    have hstep := coeff_qLaguerrePoly_step_k (j := j) hq hb hqn
    have hfac : b * (q ^ (j + 1) - 1) + q * ((q⁻¹) ^ (j + 1) - 1) =
        (q ^ j)⁻¹ * (1 - b * q ^ j) * (1 - q ^ (j + 1)) := by
      rw [inv_pow, pow_succ q j]; field_simp [hq, pow_ne_zero j hq]; ring
    have hrel : (qLaguerrePoly n b q).coeff (j + 1) *
        (b * (q ^ (j + 1) - 1) + q * ((q⁻¹) ^ (j + 1) - 1)) =
        (qLaguerrePoly n b q).coeff j * b * (q ^ n - q ^ j) := by
      rw [hfac, show (qLaguerrePoly n b q).coeff (j + 1) *
          ((q ^ j)⁻¹ * (1 - b * q ^ j) * (1 - q ^ (j + 1))) =
        (q ^ j)⁻¹ * ((qLaguerrePoly n b q).coeff (j + 1) * (1 - b * q ^ j) * (1 - q ^ (j + 1))) by
          ring, hstep]
      field_simp [pow_ne_zero j hq]
    linear_combination hrel

/-- Pointwise second-order $q$-difference equation for `qLaguerrePoly`. -/
theorem qLaguerrePoly_qDiffEq {K : Type*} [Field K] {q b : K} (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q n ≠ 0) (hqn : TauCeti.qPochhammer q q n ≠ 0) (x : K) :
    b * (1 + x) * ((qLaguerrePoly n b q).eval (q * x) - (qLaguerrePoly n b q).eval x) +
      q * ((qLaguerrePoly n b q).eval (q⁻¹ * x) - (qLaguerrePoly n b q).eval x) =
      b * (q ^ n - 1) * x * (qLaguerrePoly n b q).eval x := by
  have h := congrArg (Polynomial.eval x) (qLaguerrePoly_qDiffEq_poly hq hb hqn)
  simpa [Polynomial.eval_comp] using h

/-- Discrete orthogonality weight $w_k(b; q) = b^k / (-q^k; q)_\infty$ on $\{q^k : k \in
\mathbb{Z}\}$. -/
noncomputable def qLaguerreWeight (b q : ℝ) (k : ℤ) : ℝ :=
  b ^ k / TauCeti.qPochhammerInf (-(q ^ k)) q

theorem qLaguerreWeight_def (b q : ℝ) (k : ℤ) :
    qLaguerreWeight b q k = b ^ k / TauCeti.qPochhammerInf (-(q ^ k)) q := rfl

private lemma one_le_qPochhammerInf_of_nonpos {a q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (ha : a ≤ 0) :
    1 ≤ TauCeti.qPochhammerInf a q := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq₀.le]; exact hq₁
  refine ge_of_tendsto (TauCeti.tendsto_qPochhammer hnorm a) (Eventually.of_forall fun m ↦ ?_)
  induction m with
  | zero => rw [TauCeti.qPochhammer_zero]
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha (pow_nonneg hq₀.le m)]

private lemma one_le_pow_mul_qPochhammerInf_neg_zpow {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (r : ℕ) :
    1 ≤ q ^ (r * (r + 1) / 2) * TauCeti.qPochhammerInf (-(q ^ (-(r : ℤ)))) q := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq₀.le]; exact hq₁
  induction r with
  | zero => simpa using one_le_qPochhammerInf_of_nonpos hq₀ hq₁ (by norm_num)
  | succ r ih =>
    set f := TauCeti.qPochhammerInf (-(q ^ (-(r : ℤ)))) q
    set f' := TauCeti.qPochhammerInf (-(q ^ (-((r + 1 : ℕ) : ℤ)))) q
    have hsh : f' = (1 + (q ^ (r + 1))⁻¹) * f := by
      have h := TauCeti.qPochhammerInf_eq_mul_shift hnorm (-(q ^ (-((r + 1 : ℕ) : ℤ))))
      have hmul : -(q ^ (-((r + 1 : ℕ) : ℤ))) * q = -(q ^ (-(r : ℤ))) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ]
        field_simp [hq₀.ne', pow_ne_zero r hq₀.ne']
      have hz : q ^ (-((r + 1 : ℕ) : ℤ)) = (q ^ (r + 1))⁻¹ := by rw [zpow_neg, zpow_natCast]
      rw [hmul, sub_neg_eq_add, hz] at h; exact h
    have htri : (r + 1) * (r + 1 + 1) / 2 = r * (r + 1) / 2 + (r + 1) := by
      rw [show (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) by ring,
        Nat.add_mul_div_left _ _ zero_lt_two]
    have hf_pos : 0 < f := zero_lt_one.trans_le
      (one_le_qPochhammerInf_of_nonpos hq₀ hq₁ (neg_nonpos.mpr (zpow_pos hq₀ _).le))
    have hstep : f ≤ q ^ (r + 1) * f' := by
      rw [hsh, show q ^ (r + 1) * ((1 + (q ^ (r + 1))⁻¹) * f) = (q ^ (r + 1) + 1) * f by
        field_simp [pow_ne_zero (r + 1) hq₀.ne']]
      nlinarith [pow_pos hq₀ (r + 1)]
    rw [htri, pow_add q (r * (r + 1) / 2) (r + 1), mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left hstep (pow_nonneg hq₀.le _))

/-- Strict positivity of `qLaguerreWeight b q k` for $0 < q < 1$ and $0 < b$. -/
theorem qLaguerreWeight_pos {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hb₀ : 0 < b) (k : ℤ) :
    0 < qLaguerreWeight b q k :=
  div_pos (zpow_pos hb₀ k)
    (zero_lt_one.trans_le (one_le_qPochhammerInf_of_nonpos hq₀ hq₁
      (neg_nonpos.mpr (zpow_pos hq₀ k).le)))

private def intEquivNatSumNat : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim Int.ofNat Int.negSucc
  invFun
    | Int.ofNat n => Sum.inl n
    | Int.negSucc n => Sum.inr n
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Moment summability (`Polynomial.HasDiscreteMoments`) of `qLaguerreWeight` on $\{q^k : k \in
\mathbb{Z}\}$ for $0 < q < 1$ and $0 < b < 1$. -/
theorem hasDiscreteMoments_qLaguerre {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) :
    Polynomial.HasDiscreteMoments (fun k : ℤ ↦ q ^ k) (qLaguerreWeight b q) := by
  refine ⟨qLaguerreWeight_pos hq₀ hq₁ hb₀, fun m ↦ ?_⟩
  rw [← intEquivNatSumNat.summable_iff]
  refine Summable.sum _ ?_ ?_
  · refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (qLaguerreWeight_pos hq₀ hq₁ hb₀ k).le (by positivity)) (fun k ↦ ?_)
      (summable_geometric_of_lt_one hb₀.le hb₁)
    change qLaguerreWeight b q (k : ℤ) * |q ^ (k : ℤ)| ^ m ≤ b ^ k
    rw [qLaguerreWeight_def, zpow_natCast, zpow_natCast, abs_of_pos (pow_pos hq₀ k)]
    have hpoch := one_le_qPochhammerInf_of_nonpos hq₀ hq₁ (neg_nonpos.mpr (pow_nonneg hq₀.le k))
    have hqpow : (q ^ k) ^ m ≤ 1 := pow_le_one₀ (pow_nonneg hq₀.le k) (pow_le_one₀ hq₀.le hq₁.le)
    calc
      b ^ k / TauCeti.qPochhammerInf (-(q ^ k)) q * (q ^ k) ^ m
          ≤ b ^ k / 1 * 1 := mul_le_mul (div_le_div_of_nonneg_left (pow_nonneg hb₀.le k)
              zero_lt_one hpoch) hqpow (pow_nonneg (pow_nonneg hq₀.le k) m) (by positivity)
      _ = b ^ k := by simp
  · have hbq_pos : 0 < b * q ^ m := mul_pos hb₀ (pow_pos hq₀ m)
    obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).eventually
      (gt_mem_nhds hbq_pos)).exists
    have htail : Summable (fun r : ℕ ↦
        qLaguerreWeight b q (Int.negSucc (r + (2 * N + 1))) *
          |q ^ (Int.negSucc (r + (2 * N + 1)))| ^ m) := by
      refine Summable.of_nonneg_of_le
        (fun r ↦ mul_nonneg (qLaguerreWeight_pos hq₀ hq₁ hb₀ _).le (by positivity)) (fun r ↦ ?_)
        (summable_geometric_of_lt_one hq₀.le hq₁)
      set s : ℕ := r + (2 * N + 1) + 1
      change qLaguerreWeight b q (-(s : ℤ)) * |q ^ (-(s : ℤ))| ^ m ≤ q ^ r
      rw [qLaguerreWeight_def, abs_of_pos (zpow_pos hq₀ _)]
      have hbd := one_le_pow_mul_qPochhammerInf_neg_zpow hq₀ hq₁ s
      have hpoch_pos : 0 < TauCeti.qPochhammerInf (-(q ^ (-(s : ℤ)))) q :=
        zero_lt_one.trans_le (one_le_qPochhammerInf_of_nonpos hq₀ hq₁
          (neg_nonpos.mpr (zpow_pos hq₀ _).le))
      have hinv_le : (TauCeti.qPochhammerInf (-(q ^ (-(s : ℤ)))) q)⁻¹ ≤ q ^ (s * (s + 1) / 2) := by
        rw [inv_le_iff_one_le_mul₀' hpoch_pos]; linarith
      have hexp : (N + 1) * s ≤ s * (s + 1) / 2 := by
        have hs : 2 * (N + 1) ≤ s + 1 := by omega
        have hmul : 2 * ((N + 1) * s) ≤ s * (s + 1) := by nlinarith
        omega
      have hq_le := pow_le_pow_of_le_one hq₀.le hq₁.le hexp
      have hrat : q ^ (N + 1) / (b * q ^ m) ≤ q := by rw [div_le_iff₀ hbq_pos, pow_succ']; nlinarith
      calc
        b ^ (-(s : ℤ)) / TauCeti.qPochhammerInf (-(q ^ (-(s : ℤ)))) q * (q ^ (-(s : ℤ))) ^ m
            = (TauCeti.qPochhammerInf (-(q ^ (-(s : ℤ)))) q)⁻¹ / (b * q ^ m) ^ s := by
              rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_pow, ← pow_mul, mul_comm s m,
                pow_mul, mul_pow]
              field_simp [pow_ne_zero s hb₀.ne', pow_ne_zero s (pow_pos hq₀ m).ne']
        _ ≤ q ^ ((N + 1) * s) / (b * q ^ m) ^ s :=
              div_le_div_of_nonneg_right (hinv_le.trans hq_le) (pow_nonneg hbq_pos.le s)
        _ = (q ^ (N + 1) / (b * q ^ m)) ^ s := by rw [pow_mul, div_pow]
        _ ≤ q ^ s := pow_le_pow_left₀ (div_nonneg (pow_nonneg hq₀.le _) hbq_pos.le) hrat s
        _ ≤ q ^ r := pow_le_pow_of_le_one hq₀.le hq₁.le (by omega)
    exact (summable_nat_add_iff (2 * N + 1)).mp htail

/-- Discrete orthogonality of `qLaguerrePoly` on $\{q^k : k \in \mathbb{Z}\}$ for $m \ne n$. -/
theorem tsum_qLaguerreWeight_mul_eval_eq_zero {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) {m n : ℕ} (hmn : m ≠ n) :
    ∑' k : ℤ, qLaguerreWeight b q k *
        (qLaguerrePoly m b q).eval (q ^ k) * (qLaguerrePoly n b q).eval (q ^ k) = 0 := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq₀.le]; exact hq₁
  have hmom := hasDiscreteMoments_qLaguerre hq₀ hq₁ hb₀ hb₁
  set w : ℤ → ℝ := qLaguerreWeight b q
  set pm := qLaguerrePoly m b q
  set pn := qLaguerrePoly n b q
  set lam : ℕ → ℝ := fun r ↦ b * (q ^ r - 1)
  set B : ℤ → ℝ := fun k ↦ w k * b * (1 + q ^ k) / q ^ k
  set D : ℤ → ℝ := fun k ↦
    B k * (pm.eval (q ^ (k + 1)) * pn.eval (q ^ k) - pm.eval (q ^ k) * pn.eval (q ^ (k + 1)))
  have hstep : ∀ k : ℤ, w (k + 1) * (q / q ^ (k + 1)) = B k := fun k ↦ by
    have hsh := TauCeti.qPochhammerInf_eq_mul_shift hnorm (-(q ^ k))
    have harg : -(q ^ k) * q = -(q ^ (k + 1)) := by rw [zpow_add_one₀ hq₀.ne']; ring
    rw [harg, sub_neg_eq_add] at hsh
    have h1q : 1 + q ^ k ≠ 0 := by linarith [zpow_pos hq₀ k]
    have hpk1 : TauCeti.qPochhammerInf (-(q ^ (k + 1))) q ≠ 0 :=
      (zero_lt_one.trans_le (one_le_qPochhammerInf_of_nonpos hq₀ hq₁
        (neg_nonpos.mpr (zpow_pos hq₀ _).le))).ne'
    simp only [B, w, qLaguerreWeight_def, hsh, zpow_add_one₀ hq₀.ne', zpow_add_one₀ hb₀.ne']
    field_simp [hq₀.ne', (zpow_pos hq₀ k).ne', h1q, hpk1]
  have hdeq : ∀ r (k : ℤ),
      B k * ((qLaguerrePoly r b q).eval (q ^ (k + 1)) - (qLaguerrePoly r b q).eval (q ^ k)) +
        B (k - 1) *
          ((qLaguerrePoly r b q).eval (q ^ (k - 1)) - (qLaguerrePoly r b q).eval (q ^ k)) =
      lam r * w k * (qLaguerrePoly r b q).eval (q ^ k) := fun r k ↦ by
    have hqeq := qLaguerrePoly_qDiffEq hq₀.ne'
      (TauCeti.qPochhammer_pos hb₁ hq₀.le hq₁.le r).ne'
      (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le r).ne' (q ^ k)
    rw [show q * q ^ k = q ^ (k + 1) by rw [zpow_add_one₀ hq₀.ne', mul_comm],
      show q⁻¹ * q ^ k = q ^ (k - 1) by rw [zpow_sub_one₀ hq₀.ne', mul_comm]] at hqeq
    have hBk1 : B (k - 1) = w k * (q / q ^ k) := by
      have := (hstep (k - 1)).symm; rwa [sub_add_cancel] at this
    have hmul := congrArg (fun t ↦ (w k / q ^ k) * t) hqeq
    simp only [B, lam, hBk1]
    field_simp [(zpow_pos hq₀ k).ne'] at hmul ⊢; linarith
  have hdiff : ∀ k : ℤ,
      (lam m - lam n) * (w k * pm.eval (q ^ k) * pn.eval (q ^ k)) = D k - D (k - 1) := fun k ↦ by
    have hm : B k * (pm.eval (q ^ (k + 1)) - pm.eval (q ^ k)) +
        B (k - 1) * (pm.eval (q ^ (k - 1)) - pm.eval (q ^ k)) = lam m * w k * pm.eval (q ^ k) :=
      hdeq m k
    have hn : B k * (pn.eval (q ^ (k + 1)) - pn.eval (q ^ k)) +
        B (k - 1) * (pn.eval (q ^ (k - 1)) - pn.eval (q ^ k)) = lam n * w k * pn.eval (q ^ k) :=
      hdeq n k
    simp only [D, sub_add_cancel]
    linear_combination -pn.eval (q ^ k) * hm + pm.eval (q ^ k) * hn
  let P : ℝ[X] := Polynomial.C (b * (1 - q)) * (1 + Polynomial.X) *
    (pm * QAnalogue.polyQDeriv q pn - pn * QAnalogue.polyQDeriv q pm)
  have hD_eq : ∀ k : ℤ, D k = w k * P.eval (q ^ k) := fun k ↦ by
    have hdm := congrArg (Polynomial.eval (q ^ k)) (QAnalogue.one_sub_mul_X_mul_polyQDeriv q pm)
    have hdn := congrArg (Polynomial.eval (q ^ k)) (QAnalogue.one_sub_mul_X_mul_polyQDeriv q pn)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
      QAnalogue.eval_polyQScale,
      show q * q ^ k = q ^ (k + 1) by rw [zpow_add_one₀ hq₀.ne', mul_comm]] at hdm hdn
    simp only [D, B, P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_sub]
    rw [div_mul_eq_mul_div, div_eq_iff (zpow_pos hq₀ k).ne']
    linear_combination -(w k * b * (1 + q ^ k) * pm.eval (q ^ k)) * hdn +
      (w k * b * (1 + q ^ k) * pn.eval (q ^ k)) * hdm
  have hD_summ : Summable D := (hmom.summable_eval P).congr fun k ↦ (hD_eq k).symm
  have hD_shift : Summable (fun k : ℤ ↦ D (k - 1)) :=
    hD_summ.comp_injective (Equiv.subRight (1 : ℤ)).injective
  have htele : ∑' k : ℤ, (D k - D (k - 1)) = 0 := by
    rw [hD_summ.tsum_sub hD_shift,
      show (∑' k : ℤ, D (k - 1)) = ∑' k : ℤ, D k from (Equiv.subRight (1 : ℤ)).tsum_eq D, sub_self]
  have hmul_zero : (lam m - lam n) *
      ∑' k : ℤ, w k * pm.eval (q ^ k) * pn.eval (q ^ k) = 0 := by
    rw [← tsum_mul_left, tsum_congr hdiff, htele]
  have hlam_ne : lam m - lam n ≠ 0 := by
    rw [show lam m - lam n = b * (q ^ m - q ^ n) by simp only [lam]; ring]
    refine mul_ne_zero hb₀.ne' (sub_ne_zero.mpr ?_)
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact (pow_lt_pow_right_of_lt_one₀ hq₀ hq₁ hlt).ne'
    · exact (pow_lt_pow_right_of_lt_one₀ hq₀ hq₁ hgt).ne
  exact (mul_eq_zero.mp hmul_zero).resolve_left hlam_ne

/-- Discrete orthogonality of `qLaguerrePoly n b q` against every lower-degree polynomial `Q`. -/
theorem tsum_qLaguerreWeight_mul_eval_poly_eq_zero {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) {n : ℕ} {Q : ℝ[X]} (hQ : Q.degree < n) :
    ∑' k : ℤ, qLaguerreWeight b q k * ((qLaguerrePoly n b q * Q).eval (q ^ k)) = 0 := by
  have hmom := hasDiscreteMoments_qLaguerre hq₀ hq₁ hb₀ hb₁
  suffices h : ∀ m : ℕ, m ≤ n → ∀ P : ℝ[X], P.degree < m →
      ∑' k : ℤ, qLaguerreWeight b q k * ((qLaguerrePoly n b q * P).eval (q ^ k)) = 0 from
    h n le_rfl Q hQ
  intro m
  induction m with
  | zero =>
    intro _ P hP
    have hP0 : P = 0 := by
      ext j; rw [Polynomial.coeff_zero]
      exact Polynomial.coeff_eq_zero_of_degree_lt
        (hP.trans_le (WithBot.coe_le_coe.mpr (Nat.zero_le j)))
    simp [hP0]
  | succ m ih =>
    intro hmn P hP
    set pm := qLaguerrePoly m b q
    have hdeg_m : pm.natDegree = m := natDegree_qLaguerrePoly_real hq₀ hq₁ hb₀ hb₁ m
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr (qLaguerrePoly_ne_zero hq₀ hq₁ hb₁ m)
    set c : ℝ := P.coeff m / pm.leadingCoeff
    set R : ℝ[X] := P - Polynomial.C c * pm
    have hRdeg : R.degree < m := by
      rw [Polynomial.degree_lt_iff_coeff_zero]; intro j hj
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hj with rfl | hmj
      · rw [show pm.coeff m = pm.leadingCoeff by rw [Polynomial.leadingCoeff, hdeg_m],
          div_mul_cancel₀ _ hlc, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_degree_lt
            (hP.trans_le (WithBot.coe_le_coe.mpr (Nat.succ_le_of_lt hmj))),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    have hsplit : (fun k : ℤ ↦
        qLaguerreWeight b q k * ((qLaguerrePoly n b q * P).eval (q ^ k))) =
      fun k ↦ qLaguerreWeight b q k * ((qLaguerrePoly n b q * R).eval (q ^ k)) +
        c * (qLaguerreWeight b q k * (qLaguerrePoly n b q).eval (q ^ k) * pm.eval (q ^ k)) := by
      ext k; rw [show P = R + Polynomial.C c * pm by simp [R]]
      simp [Polynomial.eval_mul, Polynomial.eval_add]; ring
    rw [hsplit, Summable.tsum_add (hmom.summable_eval _)
      (by simpa [Polynomial.eval_mul, mul_assoc] using
        (hmom.summable_eval (qLaguerrePoly n b q * pm)).mul_left c),
      ih (by omega) R hRdeg, zero_add, tsum_mul_left,
      tsum_qLaguerreWeight_mul_eval_eq_zero hq₀ hq₁ hb₀ hb₁ (by omega : n ≠ m), mul_zero]

/-- All zeros of `qLaguerrePoly n b q` ($0 < q < 1$, $0 < b < 1$) are real, simple, and strictly
positive. -/
theorem qLaguerrePoly_hasAllRootsIn_Ioi {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (n : ℕ) :
    HasAllRootsIn (Set.Ioi 0) n (qLaguerrePoly n b q) ∧ (qLaguerrePoly n b q).roots.Nodup := by
  have hmom := hasDiscreteMoments_qLaguerre hq₀ hq₁ hb₀ hb₁
  have hx := (zpow_strictAnti_of_pos_of_lt_one hq₀ hq₁).injective
  have hdeg := natDegree_qLaguerrePoly_real hq₀ hq₁ hb₀ hb₁ n
  have horth : ∀ Q : ℝ[X], Q.degree < n →
      Polynomial.discretePolyFunctional (fun k : ℤ ↦ q ^ k) (qLaguerreWeight b q) hmom
        (qLaguerrePoly n b q * Q) = 0 := fun Q hQ ↦ by
    rw [Polynomial.discretePolyFunctional_apply]
    exact tsum_qLaguerreWeight_mul_eval_poly_eq_zero hq₀ hq₁ hb₀ hb₁ hQ
  obtain ⟨hsp, hnd⟩ := Polynomial.splits_and_nodup_of_discrete_orthogonal hx hmom hdeg horth
  exact ⟨⟨qLaguerrePoly_ne_zero hq₀ hq₁ hb₁ n, hsp, hdeg, fun r hr ↦
    Polynomial.roots_mem_Ioi_of_discrete_orthogonal hx hmom
      (fun k ↦ (zpow_pos hq₀ k).le) hdeg horth hr⟩, hnd⟩

/-- Consecutive $q$-Laguerre polynomials strictly interlace: $L_{n+1}^{(b)} \prec L_n^{(b)}$. -/
theorem qLaguerrePoly_strictInterlaces_pred {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (n : ℕ) :
    StrictInterlaces (qLaguerrePoly (n + 1) b q) (qLaguerrePoly n b q) := by
  have hmom := hasDiscreteMoments_qLaguerre hq₀ hq₁ hb₀ hb₁
  have hx := (zpow_strictAnti_of_pos_of_lt_one hq₀ hq₁).injective
  have h1 := (qLaguerrePoly_hasAllRootsIn_Ioi hq₀ hq₁ hb₀ hb₁ (n + 1)).1
  have h0 := (qLaguerrePoly_hasAllRootsIn_Ioi hq₀ hq₁ hb₀ hb₁ n).1
  obtain ⟨_, hb, hint⟩ := Polynomial.discrete_orthogonal_roots_interlace hx hmom
    (fun m ↦ qLaguerrePoly m b q) (qLaguerrePoly_ne_zero hq₀ hq₁ hb₁ 0)
    (natDegree_qLaguerrePoly_real hq₀ hq₁ hb₀ hb₁)
    (fun m k hmk ↦ by
      rw [Polynomial.discretePolyFunctional_apply]
      simpa [Polynomial.eval_mul, mul_assoc] using
        tsum_qLaguerreWeight_mul_eval_eq_zero hq₀ hq₁ hb₀ hb₁ hmk) n
  refine ⟨h1.ne_zero, h0.ne_zero, h1.splits, h0.splits,
    Or.inr (by rw [h1.natDegree_eq, h0.natDegree_eq]), fun k _ hkr ↦ ?_, fun k hkr _ ↦ ?_⟩
  · exact (hint k (hb ▸ hkr)).1
  · exact (hint k (hb ▸ hkr)).2

/-- **Markov monotonicity in $b$**: for $0 < b_1 < b_2 < 1$, every ordered root of
$L_n^{(b_2)}(x; q)$ is strictly smaller than the corresponding root of $L_n^{(b_1)}(x; q)$. -/
theorem qLaguerrePoly_strictRootLt_of_lt {b₁ b₂ q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₁ : 0 < b₁) (hb₁₂ : b₁ < b₂) (hb₂ : b₂ < 1) (n : ℕ) :
    StrictRootLt (qLaguerrePoly n b₂ q) (qLaguerrePoly n b₁ q) := by
  have h1 := (qLaguerrePoly_hasAllRootsIn_Ioi hq₀ hq₁ hb₁ (hb₁₂.trans hb₂) n).1
  have h2 := (qLaguerrePoly_hasAllRootsIn_Ioi hq₀ hq₁ (hb₁.trans hb₁₂) hb₂ n).1
  have hm1 := hasDiscreteMoments_qLaguerre hq₀ hq₁ hb₁ (hb₁₂.trans hb₂)
  have hm2 := hasDiscreteMoments_qLaguerre hq₀ hq₁ (hb₁.trans hb₁₂) hb₂
  have hanti := zpow_strictAnti_of_pos_of_lt_one hq₀ hq₁
  have hratio : ∀ j k : ℤ, q ^ j < q ^ k →
      qLaguerreWeight b₂ q k / qLaguerreWeight b₁ q k <
        qLaguerreWeight b₂ q j / qLaguerreWeight b₁ q j := fun j k hjk ↦ by
    have hval : ∀ t : ℤ,
        qLaguerreWeight b₂ q t / qLaguerreWeight b₁ q t = (b₂ / b₁) ^ t := fun t ↦ by
      have hp : TauCeti.qPochhammerInf (-(q ^ t)) q ≠ 0 :=
        (zero_lt_one.trans_le (one_le_qPochhammerInf_of_nonpos hq₀ hq₁
          (neg_nonpos.mpr (zpow_pos hq₀ t).le))).ne'
      simp only [qLaguerreWeight_def, div_zpow]; field_simp [hp, (zpow_pos hb₁ t).ne']
    rw [hval k, hval j]
    exact zpow_strictMono_of_one_lt ((one_lt_div hb₁).mpr hb₁₂) (hanti.lt_iff_gt.mp hjk)
  refine ⟨h2.ne_zero, h1.ne_zero, h2.splits, h1.splits,
    by rw [h2.natDegree_eq, h1.natDegree_eq], fun i hi2 hi1 ↦ ?_⟩
  exact Polynomial.discrete_markov_root_strictAnti hanti.injective hm1 hm2 hratio
    h1.natDegree_eq h2.natDegree_eq
    (fun Q hQ ↦ by
      rw [Polynomial.discretePolyFunctional_apply]
      exact tsum_qLaguerreWeight_mul_eval_poly_eq_zero hq₀ hq₁ hb₁ (hb₁₂.trans hb₂) hQ)
    (fun Q hQ ↦ by
      rw [Polynomial.discretePolyFunctional_apply]
      exact tsum_qLaguerreWeight_mul_eval_poly_eq_zero hq₀ hq₁ (hb₁.trans hb₁₂) hb₂ hQ)
    hi1 hi2

end DiscreteOrthogonality

/-! ### Section 3: Tcheutia's interlacing (Eq. (11)) and Moak's logarithmic mesh (Eq. (10)) -/

section TcheutiaAndMoak

section ContiguousIdentities

variable {K : Type*} [Field K]

/-- Parameter-shift identity $L_{n+1}^{(q b)} = q^{n+1} L_{n+1}^{(b)} + L_n^{(q b)}$. -/
theorem qLaguerrePoly_shift_param {q b : K} (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 2) ≠ 0) (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    qLaguerrePoly (n + 1) (q * b) q =
      Polynomial.C (q ^ (n + 1)) * qLaguerrePoly (n + 1) b q + qLaguerrePoly n (q * b) q := by
  have hb1 := qPochhammer_ne_zero_of_le (Nat.le_succ (n + 1)) hb
  have hb0 := qPochhammer_ne_zero_of_le (by omega : n ≤ n + 2) hb
  have hqn0 := qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn
  ext k
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
  by_cases hkn : k ≤ n + 1
  · have h1bk := qPochhammer_factor_ne_zero (Nat.lt_succ_of_le hkn) hb
    apply mul_left_cancel₀ h1bk
    have h1 := coeff_qLaguerrePoly_step_b (j := k) hb hqn
    have h2 := coeff_qLaguerrePoly_step_b (j := k) hb1 hqn0
    have h3 := coeff_qLaguerrePoly_step_n (j := k) hq hb0 hqn
    linear_combination h1 - h2 - h3
  · simp only [coeff_qLaguerrePoly, hkn, show ¬ k ≤ n by omega, ↓reduceIte]; ring

/-- Second parameter-shift identity
$(1 - b) L_n^{(q b)} = (1 - q^{n+1}) L_{n+1}^{(b)} + b X L_n^{(q^2 b)}$. -/
theorem qLaguerrePoly_shift_param_X {q b : K} (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 2) ≠ 0) (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    Polynomial.C (1 - b) * qLaguerrePoly n (q * b) q =
      Polynomial.C (1 - q ^ (n + 1)) * qLaguerrePoly (n + 1) b q +
        Polynomial.C b * Polynomial.X * qLaguerrePoly n (q ^ 2 * b) q := by
  have hb1 := qPochhammer_ne_zero_of_le (Nat.le_succ (n + 1)) hb
  have hb0 := qPochhammer_ne_zero_of_le (by omega : n ≤ n + 2) hb
  have hqb1 : TauCeti.qPochhammer (q * b) q (n + 1) ≠ 0 := fun h0 ↦ hb <| by
    rw [TauCeti.qPochhammer_succ_left, mul_comm b q, h0, mul_zero]
  have hqn0 := qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc]
  cases k with
  | zero =>
    simp only [coeff_qLaguerrePoly, Nat.zero_le, ↓reduceIte, TauCeti.qPochhammer_zero, pow_zero,
      mul_one, div_one, Polynomial.coeff_X_mul_zero, mul_zero, add_zero]
    rw [TauCeti.qPochhammer_succ_left b q n, mul_comm b q, qPochhammer_self_succ q n]
    have h1qn : 1 - q ^ (n + 1) ≠ 0 := by
      have := qPochhammer_factor_ne_zero (Nat.lt_succ_self n) hqn; rwa [← pow_succ'] at this
    field_simp [h1qn, hqn0]
  | succ j =>
    rw [Polynomial.coeff_X_mul]
    by_cases hjn : j ≤ n
    · have h1bj := qPochhammer_factor_ne_zero (by omega : j < n + 2) hb
      have h1bj1 := qPochhammer_factor_ne_zero (by omega : j + 1 < n + 2) hb
      have h1qj : 1 - q ^ (j + 1) ≠ 0 := by
        have := qPochhammer_factor_ne_zero (Nat.lt_succ_of_le hjn) hqn; rwa [← pow_succ'] at this
      have hk := coeff_qLaguerrePoly_step_k (j := j) hq hb0 hqn0
      have hnk := coeff_qLaguerrePoly_step_nk (j := j) hq hb1 hqn
      have hbj0 := coeff_qLaguerrePoly_step_b (j := j) hb1 hqn0
      have hbj1 : (qLaguerrePoly n (q * b) q).coeff (j + 1) * (1 - b * q ^ (j + 1)) =
          (qLaguerrePoly n b q).coeff (j + 1) * (1 - b * q ^ n) * q ^ (j + 1) := by
        rcases eq_or_lt_of_le hjn with rfl | hjlt
        · simp only [coeff_qLaguerrePoly, show ¬ j + 1 ≤ j by omega, ↓reduceIte]; ring
        · exact coeff_qLaguerrePoly_step_b (j := j + 1) hb1 hqn0
      have hq2bj := coeff_qLaguerrePoly_step_b (b := q * b) (j := j) hqb1 hqn0
      rw [show q * (q * b) = q ^ 2 * b by ring, show q * b * q ^ j = b * q ^ (j + 1) by
        rw [pow_succ']; ring, show q * b * q ^ n = b * q ^ (n + 1) by rw [pow_succ']; ring]
        at hq2bj
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h1bj1 h1bj) h1qj)
      rw [show q ^ (2 * j) = q ^ j * q ^ j by rw [two_mul, pow_add]] at hnk
      rw [pow_succ q j] at hbj1 hq2bj ⊢
      rw [pow_succ q n] at hq2bj ⊢
      linear_combination (1 - b) * (1 - b * q ^ j) * (1 - q ^ (j + 1)) * hbj1 +
        (1 - b) * (1 - b * q ^ n) * q ^ j * q * hk -
        (1 - q ^ (n + 1)) * (1 - b * (q ^ j * q)) * hnk -
        b * (1 - b * q ^ j) * (1 - q ^ (j + 1)) * hq2bj -
        b * (1 - b * (q ^ n * q)) * q ^ j * (1 - q ^ (j + 1)) * hbj0
    · simp only [coeff_qLaguerrePoly, show ¬ j + 1 ≤ n by omega, hjn,
        show ¬ j + 1 ≤ n + 1 by omega, ↓reduceIte]; ring

/-- **Tcheutia's contiguous identity** (supporting Eq. (11)):
$(1 - b) L_{n+1}^{(q^2 b)}(x) = q^{n+1}(1 - b q^{n+1}) L_{n+1}^{(b)}(x)
+ (1 - b + b q^{n+1} x) L_n^{(q^2 b)}(x)$. -/
theorem qLaguerrePoly_tcheutia_id {q b : K} (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 3) ≠ 0) (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    Polynomial.C (1 - b) * qLaguerrePoly (n + 1) (q ^ 2 * b) q =
      Polynomial.C (q ^ (n + 1) * (1 - b * q ^ (n + 1))) * qLaguerrePoly (n + 1) b q +
        (Polynomial.C (1 - b) + Polynomial.C (b * q ^ (n + 1)) * Polynomial.X) *
          qLaguerrePoly n (q ^ 2 * b) q := by
  have hb2 := qPochhammer_ne_zero_of_le (Nat.le_succ (n + 2)) hb
  have hqb2 : TauCeti.qPochhammer (q * b) q (n + 2) ≠ 0 := fun h0 ↦ hb <| by
    rw [TauCeti.qPochhammer_succ_left, mul_comm b q, h0, mul_zero]
  have h1 := qLaguerrePoly_shift_param hq hb2 hqn
  have h2 := qLaguerrePoly_shift_param hq hqb2 hqn
  rw [← mul_assoc, ← sq] at h2
  have h3 := qLaguerrePoly_shift_param_X hq hb2 hqn
  have hC : Polynomial.C (q ^ (n + 1) * (1 - b * q ^ (n + 1))) =
      Polynomial.C (1 - b) * Polynomial.C (q ^ (n + 1)) * Polynomial.C (q ^ (n + 1)) +
        Polynomial.C (q ^ (n + 1)) * Polynomial.C (1 - q ^ (n + 1)) := by
    simp only [← map_mul, ← map_add]; congr 1; ring
  have hCb : Polynomial.C (b * q ^ (n + 1)) = Polynomial.C (q ^ (n + 1)) * Polynomial.C b := by
    rw [← map_mul, mul_comm]
  rw [hC, hCb]
  linear_combination Polynomial.C (1 - b) * h2 +
    Polynomial.C (1 - b) * Polynomial.C (q ^ (n + 1)) * h1 + Polynomial.C (q ^ (n + 1)) * h3

/-- Single-step $q$-shift contiguous identity:
$(1 - q^{n+1}) L_{n+1}^{(b)}(x) = L_n^{(b)}(x) - b q^n (1 + x) L_n^{(b)}(q x)$. -/
theorem qLaguerrePoly_step_comp_q {q b : K} (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0) (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    Polynomial.C (1 - q ^ (n + 1)) * qLaguerrePoly (n + 1) b q =
      qLaguerrePoly n b q -
        Polynomial.C (b * q ^ n) * (1 + Polynomial.X) *
          (qLaguerrePoly n b q).comp (Polynomial.C q * Polynomial.X) := by
  have hb0 := qPochhammer_ne_zero_of_le (Nat.le_succ n) hb
  have hqn0 := qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn
  ext k
  simp only [Polynomial.coeff_sub, mul_add, mul_one, add_mul, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, mul_assoc]
  cases k with
  | zero =>
    simp only [coeff_qLaguerrePoly, Nat.zero_le, ↓reduceIte, TauCeti.qPochhammer_zero, pow_zero,
      mul_one, div_one, Polynomial.coeff_X_mul_zero, coeff_comp_C_mul_X]
    rw [TauCeti.qPochhammer_succ b q n, qPochhammer_self_succ q n]
    have h1q : 1 - q ^ (n + 1) ≠ 0 := by
      have := qPochhammer_factor_ne_zero (Nat.lt_succ_self n) hqn; rwa [← pow_succ'] at this
    field_simp [h1q, hqn0]; ring
  | succ j =>
    rw [Polynomial.coeff_X_mul, coeff_comp_C_mul_X, coeff_comp_C_mul_X]
    by_cases hjn : j ≤ n
    · have h1bj := qPochhammer_factor_ne_zero (Nat.lt_succ_of_le hjn) hb
      have h1qj : 1 - q ^ (j + 1) ≠ 0 := by
        have := qPochhammer_factor_ne_zero (Nat.lt_succ_of_le hjn) hqn; rwa [← pow_succ'] at this
      have hk := coeff_qLaguerrePoly_step_k (j := j) hq hb0 hqn0
      have hnk := coeff_qLaguerrePoly_step_nk (j := j) hq hb hqn
      apply mul_left_cancel₀ (mul_ne_zero h1bj h1qj)
      rw [show q ^ (2 * j) = q ^ j * q ^ j by rw [two_mul, pow_add]] at hnk
      rw [pow_succ q n, pow_succ q j]
      linear_combination (1 - q ^ n * q) * hnk - (1 - b * q ^ n * (q ^ j * q)) * hk
    · simp only [coeff_qLaguerrePoly, show ¬ j + 1 ≤ n by omega, hjn,
        show ¬ j + 1 ≤ n + 1 by omega, ↓reduceIte]; ring

/-- **Moak's $q^2$-dilation identity** (supporting Eq. (10)):
$b^2 q^n (1 + X)(1 + q X) L_n^{(b)}(q^2 X) = (b + q - b q^{n+1}) L_n^{(b)}(X)
- (1 - q^{n+1})(b + q + b q^{n+1} X) L_{n+1}^{(b)}(X)$. -/
theorem qLaguerrePoly_moak_id {q b : K} (hq : q ≠ 0) {n : ℕ}
    (hb : TauCeti.qPochhammer b q (n + 1) ≠ 0) (hqn : TauCeti.qPochhammer q q (n + 1) ≠ 0) :
    Polynomial.C (b ^ 2 * q ^ n) * (1 + Polynomial.X) * (1 + Polynomial.C q * Polynomial.X) *
        (qLaguerrePoly n b q).comp (Polynomial.C (q ^ 2) * Polynomial.X) =
      Polynomial.C (b + q - b * q ^ (n + 1)) * qLaguerrePoly n b q -
        Polynomial.C (1 - q ^ (n + 1)) *
          (Polynomial.C (b + q) + Polynomial.C (b * q ^ (n + 1)) * Polynomial.X) *
          qLaguerrePoly (n + 1) b q := by
  have hdeq := congrArg (fun p : K[X] ↦ p.comp (Polynomial.C q * Polynomial.X))
    (qLaguerrePoly_qDiffEq_poly hq (qPochhammer_ne_zero_of_le (Nat.le_succ n) hb)
      (qPochhammer_ne_zero_of_le (Nat.le_succ n) hqn))
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp,
    Polynomial.one_comp, Polynomial.X_comp, Polynomial.comp_assoc, ← mul_assoc, ← Polynomial.C_mul,
    ← sq, inv_mul_cancel₀ hq, Polynomial.C_1, one_mul, Polynomial.comp_X] at hdeq
  have hCsq : Polynomial.C q ^ 2 = Polynomial.C (q ^ 2) := (map_pow Polynomial.C q 2).symm
  have hC5 : Polynomial.C (b * (q ^ n - 1) * q) =
      Polynomial.C (b * q ^ n) * Polynomial.C q - Polynomial.C b * Polynomial.C q := by
    simp only [← map_mul, ← map_sub]; congr 1; ring
  rw [hCsq, hC5] at hdeq
  have hstep := qLaguerrePoly_step_comp_q hq hb hqn
  have hC1 : Polynomial.C (b ^ 2 * q ^ n) = Polynomial.C (b * q ^ n) * Polynomial.C b := by
    rw [← map_mul]; congr 1; ring
  have hC2 : Polynomial.C (b + q - b * q ^ (n + 1)) =
      Polynomial.C b + Polynomial.C q - Polynomial.C (b * q ^ n) * Polynomial.C q := by
    simp only [← map_mul, ← map_add, ← map_sub]; congr 1; rw [pow_succ]; ring
  have hC3 : Polynomial.C (b * q ^ (n + 1)) = Polynomial.C (b * q ^ n) * Polynomial.C q := by
    rw [← map_mul, mul_assoc, ← pow_succ]
  rw [hC1, hC2, hC3, map_add Polynomial.C b q]
  linear_combination Polynomial.C (b * q ^ n) * (1 + Polynomial.X) * hdeq +
    (Polynomial.C b + Polynomial.C q + Polynomial.C (b * q ^ n) * Polynomial.C q * Polynomial.X) *
      hstep

end ContiguousIdentities

/-- **Tcheutia's interlacing**: $L_n^{(b)}(x; q) \prec L_n^{(q^2 b)}(x; q)$ for $0 < q < 1$ and
$0 < b < 1$. -/
theorem qLaguerrePoly_strictInterlaces_qSq {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (n : ℕ) :
    StrictInterlaces (qLaguerrePoly n b q) (qLaguerrePoly n (q ^ 2 * b) q) := by
  have hq2b₀ : 0 < q ^ 2 * b := mul_pos (sq_pos_of_pos hq₀) hb₀
  have hq2b_lt : q ^ 2 * b < b := mul_lt_of_lt_one_left hb₀ (by nlinarith)
  have hq2b₁ : q ^ 2 * b < 1 := hq2b_lt.trans hb₁
  cases n with
  | zero =>
    have hlen : (sortedRootsAsc (1 : ℝ[X])).length = 0 := by simp
    refine ⟨by simp, by simp, by simp [Polynomial.Splits.one], by simp [Polynomial.Splits.one],
      Or.inl (by simp), fun k hp _ ↦ by rw [qLaguerrePoly_zero, hlen] at hp; omega,
      fun k hr _ ↦ by rw [qLaguerrePoly_zero, hlen] at hr; omega⟩
  | succ m =>
    have hlt := qLaguerrePoly_strictRootLt_of_lt hq₀ hq₁ hq2b₀ hq2b_lt hb₁ (m + 1)
    have hpred := qLaguerrePoly_strictInterlaces_pred hq₀ hq₁ hq2b₀ hq2b₁ m
    have htid := qLaguerrePoly_tcheutia_id hq₀.ne'
      (TauCeti.qPochhammer_pos hb₁ hq₀.le hq₁.le (m + 3)).ne'
      (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le (m + 1)).ne'
    have hlead : 0 < (qLaguerrePoly (m + 1) b q).leadingCoeff *
        (qLaguerrePoly (m + 1) (q ^ 2 * b) q).leadingCoeff := by
      have h1 := mul_leadingCoeff_qLaguerrePoly_pos hq₀ hq₁ hb₀ hb₁ (m + 1)
      have h2 := mul_leadingCoeff_qLaguerrePoly_pos hq₀ hq₁ hq2b₀ hq2b₁ (m + 1)
      rcases sq_eq_one_iff.mp (show ((-1 : ℝ) ^ (m + 1)) ^ 2 = 1 by rw [sq, neg_one_pow_sq])
        with h | h <;> rw [h] at h1 h2 <;> nlinarith
    have hsame : ∀ z ∈ (qLaguerrePoly m (q ^ 2 * b) q).roots,
        0 < (qLaguerrePoly (m + 1) b q).eval z * (qLaguerrePoly (m + 1) (q ^ 2 * b) q).eval z := by
      intro z hz
      have hrz : (qLaguerrePoly m (q ^ 2 * b) q).eval z = 0 :=
        (Polynomial.mem_roots (qLaguerrePoly_ne_zero hq₀ hq₁ hq2b₁ m)).mp hz
      have hev := congrArg (Polynomial.eval z) htid
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        hrz, mul_zero, add_zero] at hev
      have h1b : 0 < 1 - b := sub_pos.mpr hb₁
      have hc : 0 < q ^ (m + 1) * (1 - b * q ^ (m + 1)) := mul_pos (pow_pos hq₀ _)
        (sub_pos.mpr ((mul_le_of_le_one_right hb₀.le (pow_le_one₀ hq₀.le hq₁.le)).trans_lt hb₁))
      have hne : (qLaguerrePoly (m + 1) (q ^ 2 * b) q).eval z ≠ 0 :=
        fun h0 ↦ no_common_root_of_strictInterlaces hpred h0 hrz
      have heq : (qLaguerrePoly (m + 1) b q).eval z =
          (1 - b) / (q ^ (m + 1) * (1 - b * q ^ (m + 1))) *
            (qLaguerrePoly (m + 1) (q ^ 2 * b) q).eval z := by
        rw [div_mul_eq_mul_div, eq_div_iff hc.ne']; linarith
      rw [heq, mul_assoc, ← sq]
      exact mul_pos (div_pos h1b hc) (sq_pos_of_ne_zero hne)
    exact strictInterlaces_of_common_interlacer_right hlt
      (strictInterlaces_left_of_same_sign
        (natDegree_qLaguerrePoly_real hq₀ hq₁ hq2b₀ hq2b₁ (m + 1))
        (natDegree_qLaguerrePoly_real hq₀ hq₁ hq2b₀ hq2b₁ m)
        (natDegree_qLaguerrePoly_real hq₀ hq₁ hb₀ hb₁ (m + 1)) hpred hlead hsame) hpred

/-- **Equation (11) (`qLaguerreinterlacing`)**: for $0 < q < 1$, $0 < b < 1$, and $q^2 \le t < 1$,
$L_n^{(b)}(x; q) \prec L_n^{(t b)}(x; q)$. -/
theorem qLaguerrePoly_strictInterlaces_mul {b q t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (ht₀ : q ^ 2 ≤ t) (ht₁ : t < 1) (n : ℕ) :
    StrictInterlaces (qLaguerrePoly n b q) (qLaguerrePoly n (t * b) q) := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht_gt
  · exact qLaguerrePoly_strictInterlaces_qSq hq₀ hq₁ hb₀ hb₁ n
  · have hq2b₀ : 0 < q ^ 2 * b := mul_pos (sq_pos_of_pos hq₀) hb₀
    have hq2b_lt : q ^ 2 * b < t * b := mul_lt_mul_of_pos_right ht_gt hb₀
    have htb_lt : t * b < b := mul_lt_of_lt_one_left hb₀ ht₁
    have hlt1 := qLaguerrePoly_strictRootLt_of_lt hq₀ hq₁ (hq2b₀.trans hq2b_lt) htb_lt hb₁ n
    have hlt2 := qLaguerrePoly_strictRootLt_of_lt hq₀ hq₁ hq2b₀ hq2b_lt (htb_lt.trans hb₁) n
    have hint := qLaguerrePoly_strictInterlaces_qSq hq₀ hq₁ hb₀ hb₁ n
    refine ⟨hlt1.1, hlt1.2.1, hlt1.2.2.1, hlt1.2.2.2.1, Or.inl hlt1.2.2.2.2.1.symm,
      hlt1.2.2.2.2.2, fun k hkt hkb ↦ ?_⟩
    have hkq2 : k < (sortedRootsAsc (qLaguerrePoly n (q ^ 2 * b) q)).length := by
      rw [length_sortedRootsAsc_of_splits hlt2.2.2.2.1, ← hlt2.2.2.2.2.1,
        ← length_sortedRootsAsc_of_splits hlt2.2.2.1]
      exact hkt
    exact (hlt2.2.2.2.2.2 k hkt hkq2).trans (hint.2.2.2.2.2.2 k hkq2 hkb)

/-- **Equation (10) (`qlaguerrelmesh`)**: Moak's logarithmic mesh bound
$L_n^{(b)}(x; q) \in \mathbb{P}_n^{q^2}(\mathbb{R}_{>0})$ for $0 < q < 1$ and $0 < b < 1$. -/
theorem qLaguerrePoly_inLogMeshClass_qSq {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (n : ℕ) :
    InLogMeshClass (q ^ 2) (Set.Ioi 0) n (qLaguerrePoly n b q) := by
  have hall := (qLaguerrePoly_hasAllRootsIn_Ioi hq₀ hq₁ hb₀ hb₁ n).1
  have hq2₀ : 0 < q ^ 2 := sq_pos_of_pos hq₀
  have hq2₁ : q ^ 2 < 1 := by nlinarith
  rw [inLogMeshClass_Ioi_iff_strictInterlaces_comp_q hq2₀ hq2₁ hall]
  set fq := (qLaguerrePoly n b q).comp (Polynomial.C (q ^ 2) * Polynomial.X)
  have hpred := qLaguerrePoly_strictInterlaces_pred hq₀ hq₁ hb₀ hb₁ n
  have hmoak := qLaguerrePoly_moak_id hq₀.ne'
    (TauCeti.qPochhammer_pos hb₁ hq₀.le hq₁.le (n + 1)).ne'
    (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le (n + 1)).ne'
  have hfq_deg : fq.natDegree = n := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
      rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [hall.natDegree_eq]; exact hk), zero_mul]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [coeff_comp_C_mul_X, show (qLaguerrePoly n b q).coeff n =
        (qLaguerrePoly n b q).leadingCoeff by rw [Polynomial.leadingCoeff, hall.natDegree_eq]]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hall.ne_zero)
        (pow_ne_zero n hq2₀.ne')
  have hfq_lc : fq.leadingCoeff = (qLaguerrePoly n b q).leadingCoeff * (q ^ 2) ^ n := by
    rw [Polynomial.leadingCoeff, hfq_deg, coeff_comp_C_mul_X, Polynomial.leadingCoeff,
      hall.natDegree_eq]
  have hlead : 0 < fq.leadingCoeff * (qLaguerrePoly n b q).leadingCoeff := by
    rw [hfq_lc, show (qLaguerrePoly n b q).leadingCoeff * (q ^ 2) ^ n *
      (qLaguerrePoly n b q).leadingCoeff =
      ((qLaguerrePoly n b q).leadingCoeff) ^ 2 * (q ^ 2) ^ n by ring]
    exact mul_pos (sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hall.ne_zero))
      (pow_pos hq2₀ n)
  have hsame : ∀ z ∈ (qLaguerrePoly (n + 1) b q).roots,
      0 < fq.eval z * (qLaguerrePoly n b q).eval z := fun z hz ↦ by
    have hz_pos : 0 < z := (qLaguerrePoly_hasAllRootsIn_Ioi hq₀ hq₁ hb₀ hb₁ (n + 1)).1.root_mem hz
    have hp1z : (qLaguerrePoly (n + 1) b q).eval z = 0 :=
      (Polynomial.mem_roots (qLaguerrePoly_ne_zero hq₀ hq₁ hb₁ (n + 1))).mp hz
    have hev := congrArg (Polynomial.eval z) hmoak
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_one, Polynomial.eval_X, hp1z, mul_zero, sub_zero] at hev
    have hlhs_pos : 0 < b ^ 2 * q ^ n * (1 + z) * (1 + q * z) :=
      mul_pos (mul_pos (mul_pos (sq_pos_of_pos hb₀) (pow_pos hq₀ n)) (by linarith)) (by nlinarith)
    have hrhs_pos : 0 < b + q - b * q ^ (n + 1) := by
      have : b * q ^ (n + 1) < b := mul_lt_of_lt_one_right hb₀ (pow_lt_one₀ hq₀.le hq₁ (by omega))
      linarith
    have hpz_ne : (qLaguerrePoly n b q).eval z ≠ 0 :=
      fun h0 ↦ no_common_root_of_strictInterlaces hpred hp1z h0
    have hfq_val : fq.eval z =
        (b + q - b * q ^ (n + 1)) / (b ^ 2 * q ^ n * (1 + z) * (1 + q * z)) *
          (qLaguerrePoly n b q).eval z := by
      rw [div_mul_eq_mul_div, eq_div_iff hlhs_pos.ne']
      linarith [hev]
    rw [hfq_val, mul_assoc, ← sq]
    exact mul_pos (div_pos hrhs_pos hlhs_pos) (sq_pos_of_ne_zero hpz_ne)
  have hcommon := strictInterlaces_right_of_same_sign
    (natDegree_qLaguerrePoly_real hq₀ hq₁ hb₀ hb₁ (n + 1)) hall.natDegree_eq hfq_deg
    hpred hlead hsame
  have hsort_fq := sortedRootsAsc_comp_C_mul_pos hall.splits hq2₀
  have hlt : StrictRootLt (qLaguerrePoly n b q) fq := by
    refine ⟨hall.ne_zero, hcommon.ne_zero_right, hall.splits, hcommon.splits_right,
      by rw [hall.natDegree_eq, hfq_deg], fun k hkp _ ↦ ?_⟩
    simp only [fq, hsort_fq, List.getElem_map]
    have hrk : 0 < (sortedRootsAsc (qLaguerrePoly n b q))[k] :=
      hall.root_mem (mem_sortedRootsAsc.mp (List.getElem_mem hkp))
    exact (lt_inv_mul_iff₀ hq2₀).mpr (by nlinarith)
  exact strictInterlaces_of_common_interlacer_left hlt hpred hcommon

/-- Corollary of Eq. (10): $L_n^{(b)}(x; q) \in \mathbb{P}_n^q(\mathbb{R}_{>0})$ since
$q^2 \le q$. -/
theorem qLaguerrePoly_inLogMeshClass_q {b q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (n : ℕ) :
    InLogMeshClass q (Set.Ioi 0) n (qLaguerrePoly n b q) :=
  (qLaguerrePoly_inLogMeshClass_qSq hq₀ hq₁ hb₀ hb₁ n).mono_q (by nlinarith)

end TcheutiaAndMoak

/-! ### Section 4: Stieltjes--Wigert limit and logarithmic mesh (Eqs. (12)--(13)) -/

section StieltjesWigertLimit

/-- Exact coefficient scaling formula relating $L_n^{(b)}(q b^{-1} x; q)$ to $S_n(x; q)$. -/
theorem coeff_qLaguerrePoly_comp_inv {K : Type*} [Field K] {b : K} (hb : b ≠ 0) (n : ℕ)
    (q : K) {j : ℕ} (hjn : j ≤ n) :
    ((qLaguerrePoly n b q).comp (Polynomial.C (q * b⁻¹) * Polynomial.X)).coeff j =
      (TauCeti.qPochhammer b q n / TauCeti.qPochhammer b q j) *
        (stieltjesWigertPoly n q).coeff j := by
  rw [coeff_comp_C_mul_X, coeff_qLaguerrePoly, coeff_stieltjesWigertPoly, ite_eq_left hjn,
    ite_eq_left hjn, mul_pow, inv_pow,
    show j.choose 2 + (n + 1) * j = (j.choose 2 + n * j) + j by ring,
    pow_add q (j.choose 2 + n * j) j]
  field_simp [pow_ne_zero j hb]

/-- **Equation (12) (`Stieltjes-Wigert`)**: coefficientwise convergence
$L_n^{(b)}(q b^{-1} x; q) \to S_n(x; q)$ as $b \to 0^+$. -/
theorem tendsto_coeff_qLaguerrePoly_stieltjesWigert (q : ℝ) (n : ℕ) {j : ℕ} (hjn : j ≤ n) :
    Tendsto (fun b : ℝ ↦
        ((qLaguerrePoly n b q).comp (Polynomial.C (q * b⁻¹) * Polynomial.X)).coeff j)
      (𝓝[>] (0 : ℝ)) (𝓝 ((stieltjesWigertPoly n q).coeff j)) := by
  have hcont : ∀ m : ℕ, Continuous (fun b : ℝ ↦ TauCeti.qPochhammer b q m) := fun m ↦ by
    simp only [TauCeti.qPochhammer_def]; fun_prop
  have hratio : Tendsto (fun b : ℝ ↦ TauCeti.qPochhammer b q n / TauCeti.qPochhammer b q j)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h1 := ((hcont n).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h2 := ((hcont j).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [TauCeti.qPochhammer_zero_left] at h1 h2
    simpa only [Pi.div_def, div_one] using h1.div h2 one_ne_zero
  have hlim := hratio.mul_const ((stieltjesWigertPoly n q).coeff j)
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (coeff_qLaguerrePoly_comp_inv (Set.mem_Ioi.mp hb).ne' n q hjn).symm

/-- For $0 < q < 1$ and $x \le 0$, every term of $S_n(x; q)$ is nonnegative and the constant term
is $(q; q)_n^{-1} > 0$, so $S_n(x; q) > 0$. -/
theorem stieltjesWigertPoly_eval_nonpos_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ)
    {x : ℝ} (hx : x ≤ 0) : 0 < (stieltjesWigertPoly n q).eval x := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_stieltjesWigertPoly_le n q)),
    Finset.sum_range_succ']
  have h0 : 0 < (stieltjesWigertPoly n q).coeff 0 * x ^ 0 := by
    have hc0 : Nat.choose 0 2 = 0 := rfl
    simp only [coeff_stieltjesWigertPoly, Nat.zero_le, ↓reduceIte, TauCeti.qPochhammer_zero,
      div_one, hc0, mul_zero, add_zero, pow_zero, mul_one]
    exact inv_pos.mpr (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n)
  have hrest : 0 ≤ ∑ k ∈ Finset.range n, (stieltjesWigertPoly n q).coeff (k + 1) * x ^ (k + 1) := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hk1 : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    rw [coeff_stieltjesWigertPoly, ite_eq_left hk1]
    have hsign : TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1) * x ^ (k + 1) =
        ((-1 : ℝ) ^ (k + 1) * TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1)) * (-x) ^ (k + 1) := by
      rw [show (-x : ℝ) = (-1) * x by ring, mul_pow]
      calc
        TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1) * x ^ (k + 1)
            = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1)) *
                (TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1) * x ^ (k + 1)) := by
              rw [neg_one_pow_sq, one_mul]
        _ = ((-1 : ℝ) ^ (k + 1) * TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1)) *
              ((-1 : ℝ) ^ (k + 1) * x ^ (k + 1)) := by ring
    rw [show (TauCeti.qPochhammer q q n)⁻¹ *
        (TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1) / TauCeti.qPochhammer q q (k + 1)) *
          q ^ ((k + 1).choose 2 + (n + 1) * (k + 1)) * x ^ (k + 1) =
        (TauCeti.qPochhammer q q n)⁻¹ * (TauCeti.qPochhammer q q (k + 1))⁻¹ *
          q ^ ((k + 1).choose 2 + (n + 1) * (k + 1)) *
          (TauCeti.qPochhammer ((q ^ n)⁻¹) q (k + 1) * x ^ (k + 1)) by ring, hsign]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (inv_pos.mpr (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le n)).le
      (inv_pos.mpr (TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le (k + 1))).le)
      (pow_nonneg hq₀.le _))
      (mul_nonneg (neg_one_pow_mul_qPochhammer_inv_pow_pos hq₀ hq₁ hk1).le
        (pow_nonneg (neg_nonneg.mpr hx) _))
  linarith

theorem stieltjesWigertPoly_eval_nonpos_ne_zero {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ)
    {x : ℝ} (hx : x ≤ 0) : (stieltjesWigertPoly n q).eval x ≠ 0 :=
  (stieltjesWigertPoly_eval_nonpos_pos hq₀ hq₁ n hx).ne'

/-- **Equation (13) (`Stieltjeslmesh`)**: for $0 < q < 1$ and $n \in \mathbb{N}$,
$S_n(x; q) \in \overline{\mathbb{P}_n^{q^2}}(\mathbb{R}_{>0})$. -/
theorem stieltjesWigertPoly_inClosedLogMeshClass_qSq {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (n : ℕ) : InClosedLogMeshClass (q ^ 2) (Set.Ioi 0) n (stieltjesWigertPoly n q) := by
  have hP_class : ∀ᶠ b in 𝓝[>] (0 : ℝ),
      InLogMeshClass (q ^ 2) (Set.Ioi 0) n
        ((qLaguerrePoly n b q).comp (Polynomial.C (q * b⁻¹) * Polynomial.X)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with b hb
    exact inLogMeshClass_comp_C_mul_pos (sq_pos_of_pos hq₀)
      (mul_pos hq₀ (inv_pos.mpr hb.1)) Set.Subset.rfl Set.Subset.rfl
      (fun r hr ↦ mul_pos (inv_pos.mpr (mul_pos hq₀ (inv_pos.mpr hb.1))) hr)
      (qLaguerrePoly_inLogMeshClass_qSq hq₀ hq₁ hb.1 hb.2 n)
  have hpos : ∀ r ∈ (stieltjesWigertPoly n q).roots, 0 < r := fun r hr ↦ by
    by_contra hle; push Not at hle
    exact stieltjesWigertPoly_eval_nonpos_ne_zero hq₀ hq₁ n hle
      ((Polynomial.mem_roots (stieltjesWigertPoly_ne_zero hq₀ hq₁ n)).mp hr)
  exact tendsto_nhdsWithin_closedLogMesh (sq_pos_of_pos hq₀) hP_class
    (stieltjesWigertPoly_ne_zero hq₀ hq₁ n) (natDegree_stieltjesWigertPoly_real hq₀ hq₁ n) hpos
    (fun j hjn ↦ tendsto_coeff_qLaguerrePoly_stieltjesWigert q n hjn)

end StieltjesWigertLimit

end Papers.arxiv_2506_05492
