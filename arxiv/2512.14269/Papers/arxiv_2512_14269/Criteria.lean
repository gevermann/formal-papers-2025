module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Promies, Jasper Nalbach, Erika
   Ábrahám, Paul Wagner, "More is Less: Adding Polynomials for Faster Explanations in NLSAT",
   arXiv:2512.14269, https://arxiv.org/abs/2512.14269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14269.Termination
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Dynamic Linear Termination Criteria, Doubly-Exponential Degree Bounds, and Example 3

This module formalizes the doubly-exponential coordinatewise degree bound (`main.tex:520`), the
dynamic linear degree-threshold termination criterion (`main.tex:794-798`), Example 3
(Non-Termination, `ex:incompleteness`, `main.tex:696-704, 778`), and sharpness witnesses for
`c = 0` and unbounded auxiliary polynomial degrees (`main.tex:794, 798`) of Promies, Nalbach,
Ábrahám, and Wagner, *More is Less: Adding Polynomials for Faster Explanations in NLSAT*
(`arXiv:2512.14269`).

## Main definitions

* `Papers.arxiv_2512_14269.levelDegreeBound`, `RespectsLevelDegreeAt`: doubly-exponential
  downward levelwise coordinate degree bound (`main.tex:520`).
* `Papers.arxiv_2512_14269.exPolyCircle`, `exPolyCubic`: concrete 2D polynomials
  `p₂ = x₁² + x₂² - 1` and `p₃ = 2x₂ - 3x₁³` from Examples 1–3 (`main.tex:499, 627, 696`).

## Main results

* `Papers.arxiv_2512_14269.respectsLevelDegreeAt_apxSCC`: `apxSCC` with degree-bounded auxiliary
  polynomials preserves the doubly-exponential levelwise degree bound.
* `Papers.arxiv_2512_14269.terminates_of_dynamicLinearCriteria`: termination under
  `deg_{x_j}[p] ≥ c * n_cells + d` (`0 < c`) with bounded-degree (e.g., linear) auxiliary
  polynomials (`main.tex:794-798`).
* `Papers.arxiv_2512_14269.exists_nonterminating_apxSCC_run`: **Example 3 (`ex:incompleteness`,
  `main.tex:696-704`)**: concrete non-terminating NLSAT run on `p₂, p₃`, proving `apx-scc` is not
  a finite-basis explanation function (`main.tex:778`) and witnessing sharpness at `c = 0`
  (`main.tex:794`).
* `Papers.arxiv_2512_14269.exists_nonterminating_unboundedAuxDeg_run`: sharpness witness
  showing that unbounded auxiliary polynomial degrees break termination even when `0 < c`
  (`main.tex:798`).
-/

public section

open MvPolynomial Polynomial Set

namespace Papers.arxiv_2512_14269

/-! ### Doubly-Exponential Levelwise Degree Bound (`main.tex:520, 794-798`) -/

private def iterDegreeBound (D₀ M : ℕ) : ℕ → ℕ
  | 0 => max D₀ M
  | k + 1 => max (max D₀ M) (2 * iterDegreeBound D₀ M k * iterDegreeBound D₀ M k)

/-- Worst-case coordinatewise degree bound propagated downward from level `n` to level `j`
(`main.tex:520`): bounds all coordinatewise degrees of polynomials at level `≤ j` when initial
polynomials have degree `≤ D₀` and auxiliary polynomials have degree `≤ M`. -/
def levelDegreeBound (D₀ M n : ℕ) (j : ℕ) : ℕ :=
  iterDegreeBound D₀ M (n - j)

private lemma levelDegreeBound_step (D₀ M n j : ℕ) (hj : j < n) :
    levelDegreeBound D₀ M n j =
      max (max D₀ M) (2 * levelDegreeBound D₀ M n (j + 1) * levelDegreeBound D₀ M n (j + 1)) := by
  unfold levelDegreeBound
  have hsub : n - j = (n - (j + 1)) + 1 := by omega
  rw [hsub]
  rfl

private lemma le_levelDegreeBound (D₀ M n j : ℕ) : max D₀ M ≤ levelDegreeBound D₀ M n j := by
  unfold levelDegreeBound
  cases n - j with
  | zero => exact le_rfl
  | succ _ => exact le_max_left _ _

private lemma levelDegreeBound_anti (D₀ M n : ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    levelDegreeBound D₀ M n j₂ ≤ levelDegreeBound D₀ M n j₁ := by
  have hsub : n - j₂ ≤ n - j₁ := Nat.sub_le_sub_left h n
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hsub
  unfold levelDegreeBound
  rw [hk]
  clear hk
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine ih.trans ?_
    change iterDegreeBound D₀ M (n - j₂ + k) ≤
      max (max D₀ M) (2 * iterDegreeBound D₀ M (n - j₂ + k) * iterDegreeBound D₀ M (n - j₂ + k))
    set a := iterDegreeBound D₀ M (n - j₂ + k)
    by_cases ha : a = 0
    · rw [ha]; exact Nat.zero_le _
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
      have h2 : a ≤ 2 * a * a := by nlinarith
      exact h2.trans (le_max_right _ _)

/-- Coordinatewise degree monotonicity under divisibility in `Poly i = MvPolynomial (Fin i) ℚ`. -/
theorem degreeOf_le_of_dvd {i : ℕ} {a b : Poly i} (hb : b ≠ 0) (hdvd : a ∣ b) (k : Fin i) :
    a.degreeOf k ≤ b.degreeOf k := by
  obtain ⟨c, rfl⟩ := hdvd
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [MvPolynomial.degreeOf_mul_eq ha hc]
  exact Nat.le_add_right _ _

/-- Recursive levelwise coordinatewise degree invariant: a polynomial `q ∈ Poly i` respects
`levelDegreeBound D₀ M n` at its actual level (the largest variable it depends on). -/
noncomputable def RespectsLevelDegreeAt (D₀ M n : ℕ) : {i : ℕ} → Poly i → Prop
  | 0, _ => True
  | j + 1, q =>
      (IsTopLevel q → ∀ k : Fin (j + 1), q.degreeOf k ≤ levelDegreeBound D₀ M n (j + 1)) ∧
      (¬ IsTopLevel q → RespectsLevelDegreeAt D₀ M n ((toUnivPoly j q).coeff 0))

private lemma respectsLevelDegreeAt_of_le {D₀ M n : ℕ} :
    ∀ {i : ℕ} {q : Poly i},
      (∀ k : Fin i, q.degreeOf k ≤ levelDegreeBound D₀ M n i) →
      RespectsLevelDegreeAt D₀ M n q
  | 0, _, _ => trivial
  | j + 1, q, hle => by
    unfold RespectsLevelDegreeAt
    refine ⟨fun _ ↦ hle, fun _ ↦ respectsLevelDegreeAt_of_le fun k ↦ ?_⟩
    have h1 := degreeOf_coeff_toUnivPoly_le q 0 k
    exact h1.trans ((hle k.castSucc).trans (levelDegreeBound_anti D₀ M n (Nat.le_succ j)))

private lemma respectsLevelDegreeAt_embedPoly_succ {D₀ M n j : ℕ} {q : Poly j} :
    RespectsLevelDegreeAt D₀ M n (embedPoly (Nat.le_succ j) q) ↔
      RespectsLevelDegreeAt D₀ M n q := by
  have hnt : ¬ IsTopLevel (embedPoly (Nat.le_succ j) q) :=
    (not_isTopLevel_iff_exists_embedPoly _).mpr ⟨q, rfl⟩
  conv_lhs => unfold RespectsLevelDegreeAt
  simp only [hnt, not_false_eq_true, IsEmpty.forall_iff, true_and, forall_true_left,
    toUnivPoly_embedPoly_succ, Polynomial.coeff_C_zero]

private lemma respectsLevelDegreeAt_embedPoly {D₀ M n : ℕ} :
    ∀ {i : ℕ} (hi : i ≤ n) {q : Poly i},
      RespectsLevelDegreeAt D₀ M n (embedPoly hi q) ↔ RespectsLevelDegreeAt D₀ M n q := by
  intro i hi
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
  induction k generalizing i with
  | zero =>
    have heq : i = n := by omega
    subst heq
    intro q
    rw [embedPoly_refl]
  | succ k ih =>
    intro q
    have hi' : i + 1 ≤ n := by omega
    rw [← embedPoly_comp (Nat.le_succ i) hi', ih hi' (by omega),
      respectsLevelDegreeAt_embedPoly_succ]

private lemma degreeOf_le_levelDegreeBound_zero {D₀ M n : ℕ} :
    ∀ {i : ℕ} {q : Poly i},
      RespectsLevelDegreeAt D₀ M n q →
      ∀ k : Fin i, q.degreeOf k ≤ levelDegreeBound D₀ M n 0
  | 0, _, _, k => k.elim0
  | j + 1, q, hresp, k => by
    unfold RespectsLevelDegreeAt at hresp
    by_cases htop : IsTopLevel q
    · exact (hresp.1 htop k).trans (levelDegreeBound_anti D₀ M n (Nat.zero_le _))
    · rw [← embedPoly_coeff_zero_of_not_isTopLevel htop, degreeOf_embedPoly]
      split_ifs with hk
      · exact degreeOf_le_levelDegreeBound_zero (hresp.2 htop) ⟨k.val, hk⟩
      · exact Nat.zero_le _

private lemma degreeOf_polyDiscr_le {j : ℕ} {b : Poly (j + 1)} (hdeg : 0 < degInLast b)
    (hdiscr : polyDiscr b ≠ 0) (k : Fin j) :
    (polyDiscr b).degreeOf k ≤ 2 * degInLast b * b.degreeOf k.castSucc := by
  have hb_ne : toUnivPoly j b ≠ 0 := by
    intro h0
    rw [← natDegree_toUnivPoly, h0, Polynomial.natDegree_zero] at hdeg
    exact Nat.lt_irrefl 0 hdeg
  have hld_ne : ldcfInLast b ≠ 0 := by
    rw [ldcfInLast_eq_leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hb_ne
  have hdisc_eq := polyDiscriminant_eq_mul_polyDiscr hdeg
  have hdisc_ne : polyDiscriminant b ≠ 0 := by
    rw [hdisc_eq]
    refine mul_ne_zero (mul_ne_zero ?_ hld_ne) hdiscr
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hdvd : polyDiscr b ∣ polyDiscriminant b := by
    rw [hdisc_eq]
    exact dvd_mul_left _ _
  have hle1 : (polyDiscr b).degreeOf k ≤ (polyDiscriminant b).degreeOf k :=
    degreeOf_le_of_dvd hdisc_ne hdvd k
  let b' : Poly (j + 1) := (toUnivPoly j).symm (toUnivPoly j b).derivative
  have hdisc_res : polyDiscriminant b = polyResultant b b' := by
    have h1 : toUnivPoly j b' = (toUnivPoly j b).derivative := by simp [b']
    rw [polyDiscriminant_eq_resultant, polyResultant_eq_resultant, h1]
  have hb'_deg : degInLast b' ≤ degInLast b := by
    rw [← natDegree_toUnivPoly, ← natDegree_toUnivPoly]
    simp only [b', AlgEquiv.apply_symm_apply]
    exact (Polynomial.natDegree_derivative_le (toUnivPoly j b)).trans (Nat.sub_le _ 1)
  have hb'_sum : b' = ∑ m ∈ Finset.range (degInLast b' + 1),
      embedPoly (Nat.le_succ j) ((toUnivPoly j b').coeff m) * MvPolynomial.X (Fin.last j) ^ m := by
    apply (toUnivPoly j).injective
    rw [map_sum, ← natDegree_toUnivPoly b']
    conv_lhs => rw [(toUnivPoly j b').as_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, map_pow, toUnivPoly_embedPoly_succ, toUnivPoly_X_last,
      Polynomial.C_mul_X_pow_eq_monomial]
  have hb'_k : b'.degreeOf k.castSucc ≤ b.degreeOf k.castSucc := by
    rw [hb'_sum]
    refine (MvPolynomial.degreeOf_sum_le k.castSucc _ _).trans (Finset.sup_le fun m _ ↦ ?_)
    rw [MvPolynomial.degreeOf_mul_X_pow_of_ne m (Fin.castSucc_lt_last k).ne, degreeOf_embedPoly]
    simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]
    have hcoeff : (toUnivPoly j b').coeff m =
        (toUnivPoly j b).coeff (m + 1) * ((m + 1 : ℕ) : Poly j) := by
      simp [b', Polynomial.coeff_derivative]
    rw [hcoeff]
    refine (MvPolynomial.degreeOf_mul_le k _ _).trans ?_
    have hnat : (((m + 1 : ℕ) : Poly j)).degreeOf k = 0 := by
      have hC : (((m + 1 : ℕ) : Poly j)) = MvPolynomial.C ((m + 1 : ℕ) : ℚ) := by simp
      rw [hC, MvPolynomial.degreeOf_C]
    rw [hnat, add_zero]
    exact degreeOf_coeff_toUnivPoly_le b (m + 1) k
  calc (polyDiscr b).degreeOf k
      ≤ (polyResultant b b').degreeOf k := hdisc_res ▸ hle1
    _ ≤ degInLast b * b'.degreeOf k.castSucc + b.degreeOf k.castSucc * degInLast b' :=
        degreeOf_polyResultant_le b b' k
    _ ≤ degInLast b * b.degreeOf k.castSucc + b.degreeOf k.castSucc * degInLast b :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hb'_k) (Nat.mul_le_mul_left _ hb'_deg)
    _ = 2 * degInLast b * b.degreeOf k.castSucc := by ring

private lemma respectsLevelDegreeAt_levelwiseProjection {D₀ M n j : ℕ} (hj : j < n)
    {sel : ResultantSelector} (hsel : sel.IsSound) {P_top : Finset (Poly (j + 1))} (r : Fin j → ℝ)
    (I : SymbolicInterval j)
    (hP_top : ∀ f ∈ P_top, ∀ k : Fin (j + 1), f.degreeOf k ≤ levelDegreeBound D₀ M n (j + 1)) :
    ∀ q ∈ levelwiseProjection sel P_top r I, RespectsLevelDegreeAt D₀ M n q := by
  classical
  let : NormalizedGCDMonoid (Poly j) := polyNormalizedGCDMonoid j
  set D := levelDegreeBound D₀ M n (j + 1)
  have hD_le : D ≤ levelDegreeBound D₀ M n j := levelDegreeBound_anti D₀ M n (Nat.le_succ j)
  have h2D2_le : 2 * D * D ≤ levelDegreeBound D₀ M n j := by
    rw [levelDegreeBound_step D₀ M n j hj]
    exact le_max_right _ _
  have hB_deg : ∀ b ∈ squarefreeBasis P_top, ∀ k : Fin (j + 1), b.degreeOf k ≤ D := by
    intro b hb k
    obtain ⟨f', hf', hf'0, hdvd⟩ :=
      (isIrreducibleBasis_squarefreeBasis P_top).exists_dvd _ (Finset.mem_image_of_mem _ hb)
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
    have hf0 : f ≠ 0 := fun h0 ↦ hf'0 (by simp [h0])
    have hdvd' : b ∣ f := by
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨(toUnivPoly j).symm c, (toUnivPoly j).injective ?_⟩
      simp [hc]
    exact (degreeOf_le_of_dvd hf0 hdvd' k).trans (hP_top f hf k)
  intro q hq
  rw [mem_levelwiseProjection_iff] at hq
  rcases hq with ⟨f, hf, rfl⟩ | ⟨b, hb, hcb⟩ | ⟨b, hb, rfl⟩ | ⟨e, he_sel, -, rfl⟩
  · refine respectsLevelDegreeAt_of_le fun k ↦ ?_
    by_cases hf0 : toUnivPoly j f = 0
    · simp [hf0]
    · have hld0 : ldcfInLast f ≠ 0 := by
        rw [ldcfInLast_eq_leadingCoeff]
        exact Polynomial.leadingCoeff_ne_zero.mpr hf0
      have hdvd : (toUnivPoly j f).content ∣ ldcfInLast f := by
        rw [ldcfInLast_eq_coeff]
        exact Polynomial.content_dvd_coeff _
      exact ((degreeOf_le_of_dvd hld0 hdvd k).trans
        (by rw [ldcfInLast_eq_coeff]; exact degreeOf_coeff_toUnivPoly_le f _ k)).trans
        ((hP_top f hf k.castSucc).trans hD_le)
  · obtain ⟨m, _, rfl⟩ := mem_coeffsInLast_iff.mp (truncationCoeffs_subset_coeffsInLast b r hcb)
    refine respectsLevelDegreeAt_of_le fun k ↦ ?_
    exact (degreeOf_coeff_toUnivPoly_le b m k).trans ((hB_deg b hb k.castSucc).trans hD_le)
  · refine respectsLevelDegreeAt_of_le fun k ↦ ?_
    have hdeg_pos : 0 < degInLast b := isTopLevel_iff.mp (isTopLevel_of_mem_squarefreeBasis hb)
    have hdiscr_ne : polyDiscr b ≠ 0 := by
      rw [polyDiscr_eq_discr]
      exact (isSquarefreeBasis_squarefreeBasis P_top).discr_ne_zero (Finset.mem_image_of_mem _ hb)
    have h1 := degreeOf_polyDiscr_le hdeg_pos hdiscr_ne k
    have h2 : degInLast b ≤ D := by
      rw [degInLast_eq_degreeOf]
      exact hB_deg b hb (Fin.last j)
    have h3 : b.degreeOf k.castSucc ≤ D := hB_deg b hb k.castSucc
    have hmul : 2 * degInLast b * b.degreeOf k.castSucc ≤ 2 * D * D :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) h3
    exact (h1.trans hmul).trans h2D2_le
  · refine respectsLevelDegreeAt_of_le fun k ↦ ?_
    have he_mem := (hsel (squarefreeBasis P_top) r I).1 e he_sel
    have hb₁ : e.1.poly ∈ squarefreeBasis P_top := (mem_irExp_iff.mp he_mem.1).1
    have hb₂ : e.2.poly ∈ squarefreeBasis P_top := (mem_irExp_iff.mp he_mem.2).1
    have h1 := degreeOf_polyResultant_le e.1.poly e.2.poly k
    have hd1 : degInLast e.1.poly ≤ D := by
      rw [degInLast_eq_degreeOf]; exact hB_deg _ hb₁ (Fin.last j)
    have hd2 : degInLast e.2.poly ≤ D := by
      rw [degInLast_eq_degreeOf]; exact hB_deg _ hb₂ (Fin.last j)
    have hk1 : e.1.poly.degreeOf k.castSucc ≤ D := hB_deg _ hb₁ k.castSucc
    have hk2 : e.2.poly.degreeOf k.castSucc ≤ D := hB_deg _ hb₂ k.castSucc
    have hmul : degInLast e.1.poly * e.2.poly.degreeOf k.castSucc +
        e.1.poly.degreeOf k.castSucc * degInLast e.2.poly ≤ 2 * D * D := by
      have hm1 := Nat.mul_le_mul hd1 hk2
      have hm2 := Nat.mul_le_mul hk1 hd2
      linarith
    exact (h1.trans hmul).trans h2D2_le

/-- Preservation of `RespectsLevelDegreeAt` across `apxSCC`: if every input polynomial respects
`levelDegreeBound D₀ M n` and every auxiliary polynomial has coordinatewise degree `≤ M`, then
every boundary literal of the cell computed by `apxSCC` respects `levelDegreeBound D₀ M n`. -/
theorem respectsLevelDegreeAt_apxSCC {D₀ M n : ℕ} {sel : ResultantSelector} (hsel : sel.IsSound)
    {oracle : ApxOracle}
    (haux : ∀ {j : ℕ} (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ),
      ∀ q ∈ oracle.polys P s, ∀ k : Fin (j + 1), q.degreeOf k ≤ M) :
    ∀ {i : ℕ} (hi : i ≤ n) {P : Finset (Poly i)} {s : Fin i → ℝ} {cell : SymbolicCell i},
      (∀ p ∈ P, RespectsLevelDegreeAt D₀ M n p) →
      apxSCC sel oracle P s = some cell →
      ∀ l ∈ cellNegationLiterals hi cell, RespectsLevelDegreeAt D₀ M n l.polyOf
  | 0, _, _, _, .nil, _, _, l, hl => by simp at hl
  | j + 1, hi, P, s, cell, hP, hres, l, hl => by
    classical
    by_cases hnull1 : ∃ p ∈ topPolys P, IsNullified p (Fin.init s)
    · rw [apxSCC_succ_of_nullified sel oracle P s hnull1] at hres
      cases hres
    rw [apxSCC_succ_of_not_nullified sel oracle P s hnull1] at hres
    dsimp only at hres
    set Q_top : Finset (Poly (j + 1)) :=
      if oracle.criteria (topPolys P) s then oracle.polys (topPolys P) s else ∅
    set P' := P ∪ Q_top
    by_cases hnull2 : ∃ p ∈ topPolys P', IsNullified p (Fin.init s)
    · simp [hnull2] at hres
    simp only [hnull2, ↓reduceIte] at hres
    set B := squarefreeBasis (topPolys P')
    set I := selectInterval B s
    set P_next := lowerPolys P' ∪ levelwiseProjection sel (topPolys P') (Fin.init s) I
    cases hrec : apxSCC sel oracle P_next (Fin.init s) with
    | none => simp [hrec] at hres
    | some base =>
      simp only [hrec, Option.map_some, Option.some.injEq] at hres
      subst hres
      have hP' : ∀ p ∈ P', RespectsLevelDegreeAt D₀ M n p := by
        intro p hp
        rcases Finset.mem_union.mp hp with hpP | hpQ
        · exact hP p hpP
        · refine respectsLevelDegreeAt_of_le fun k ↦ ?_
          dsimp only [Q_top] at hpQ
          split_ifs at hpQ with hcrit
          · exact (haux _ _ p hpQ k).trans
              ((le_max_right D₀ M).trans (le_levelDegreeBound D₀ M n (j + 1)))
          · exact absurd hpQ (Finset.notMem_empty _)
      have hP'_top : ∀ f ∈ topPolys P',
          ∀ k : Fin (j + 1), f.degreeOf k ≤ levelDegreeBound D₀ M n (j + 1) := by
        intro f hf
        obtain ⟨hfP', htop⟩ := mem_topPolys_iff.mp hf
        have h := hP' f hfP'
        unfold RespectsLevelDegreeAt at h
        exact h.1 htop
      have hP_next : ∀ q ∈ P_next, RespectsLevelDegreeAt D₀ M n q := by
        intro q hq
        rcases Finset.mem_union.mp hq with hq_low | hq_proj
        · exact respectsLevelDegreeAt_embedPoly_succ.mp (hP' _ (mem_lowerPolys_iff.mp hq_low))
        · exact respectsLevelDegreeAt_levelwiseProjection (Nat.lt_of_succ_le hi) hsel _ _ hP'_top
            q hq_proj
      rw [mem_cellNegationLiterals_snoc] at hl
      rcases hl with hl_base | hl_top
      · exact respectsLevelDegreeAt_apxSCC hsel haux (Nat.le_of_succ_le hi) hP_next hrec l hl_base
      · have hbd_resp : ∀ ξ ∈ I.bounds,
            RespectsLevelDegreeAt D₀ M n (embedPoly hi ξ.poly) := by
          intro ξ hξ
          rw [respectsLevelDegreeAt_embedPoly hi]
          have hb : ξ.poly ∈ B := (mem_irExp_iff.mp ((selectInterval_spec B s).2.1 ξ hξ)).1
          refine respectsLevelDegreeAt_of_le fun k ↦ ?_
          obtain ⟨f', hf', hf'0, hdvd⟩ :=
            (isIrreducibleBasis_squarefreeBasis (topPolys P')).exists_dvd _
              (Finset.mem_image_of_mem _ hb)
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
          have hf0 : f ≠ 0 := fun h0 ↦ hf'0 (by simp [h0])
          have hdvd' : ξ.poly ∣ f := by
            obtain ⟨c, hc⟩ := hdvd
            refine ⟨(toUnivPoly j).symm c, (toUnivPoly j).injective ?_⟩
            simp [hc]
          exact (degreeOf_le_of_dvd hf0 hdvd' k).trans (hP'_top f hf k)
        cases hI : I with
        | univ => simp [hI] at hl_top
        | sec ξ =>
          simp only [hI, intervalNegationLiterals_sec, Finset.mem_singleton] at hl_top
          subst hl_top
          simpa [NLSATLiteral.polyOf_ext] using hbd_resp ξ (by rw [hI]; simp)
        | lower ξ =>
          simp only [hI, intervalNegationLiterals_lower, Finset.mem_singleton] at hl_top
          subst hl_top
          simpa [NLSATLiteral.polyOf_ext] using hbd_resp ξ (by rw [hI]; simp)
        | upper ξ =>
          simp only [hI, intervalNegationLiterals_upper, Finset.mem_singleton] at hl_top
          subst hl_top
          simpa [NLSATLiteral.polyOf_ext] using hbd_resp ξ (by rw [hI]; simp)
        | sector lo hi' =>
          simp only [hI, mem_intervalNegationLiterals_sector] at hl_top
          rcases hl_top with rfl | rfl
          · simpa [NLSATLiteral.polyOf_ext] using hbd_resp lo (by rw [hI]; simp)
          · simpa [NLSATLiteral.polyOf_ext] using hbd_resp hi' (by rw [hI]; simp)

private lemma apxCriteriaFired_eq_false_of_degreeBound {D₀ M n : ℕ} {sel : ResultantSelector}
    (hsel : sel.IsSound) {oracle : ApxOracle}
    (hcrit : ∀ {j : ℕ} (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ),
      (∀ p ∈ P, degInLast p ≤ levelDegreeBound D₀ M n 0) → oracle.criteria P s = false) :
    ∀ {i : ℕ}, i ≤ n → ∀ {P : Finset (Poly i)} {s : Fin i → ℝ},
      (∀ p ∈ P, RespectsLevelDegreeAt D₀ M n p) →
      apxCriteriaFired sel oracle P s = false
  | 0, _, P, s, _ => apxCriteriaFired_zero sel oracle P s
  | j + 1, hi, P, s, hP => by
    classical
    by_cases hnull : ∃ p ∈ topPolys P, IsNullified p (Fin.init s)
    · exact apxCriteriaFired_succ_of_nullified sel oracle P s hnull
    rw [apxCriteriaFired_succ_of_not_nullified sel oracle P s hnull]
    dsimp only
    have htop_deg : ∀ p ∈ topPolys P, degInLast p ≤ levelDegreeBound D₀ M n 0 := by
      intro p hp
      rw [degInLast_eq_degreeOf]
      exact degreeOf_le_levelDegreeBound_zero (hP p (mem_topPolys_iff.mp hp).1) (Fin.last j)
    have hcf : oracle.criteria (topPolys P) s = false := hcrit (topPolys P) s htop_deg
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, Finset.union_empty, hnull, Bool.false_or]
    have hP_top : ∀ f ∈ topPolys P,
        ∀ k : Fin (j + 1), f.degreeOf k ≤ levelDegreeBound D₀ M n (j + 1) := by
      intro f hf
      obtain ⟨hfP, htop⟩ := mem_topPolys_iff.mp hf
      have h := hP f hfP
      unfold RespectsLevelDegreeAt at h
      exact h.1 htop
    have hP_next : ∀ q ∈ lowerPolys P ∪ levelwiseProjection sel (topPolys P) (Fin.init s)
        (selectInterval (squarefreeBasis (topPolys P)) s), RespectsLevelDegreeAt D₀ M n q := by
      intro q hq
      rcases Finset.mem_union.mp hq with hq_low | hq_proj
      · exact respectsLevelDegreeAt_embedPoly_succ.mp (hP _ (mem_lowerPolys_iff.mp hq_low))
      · exact respectsLevelDegreeAt_levelwiseProjection (Nat.lt_of_succ_le hi) hsel _ _ hP_top
          q hq_proj
    exact apxCriteriaFired_eq_false_of_degreeBound hsel hcrit (Nat.le_of_succ_le hi) hP_next

/-- **Dynamic linear degree-threshold termination (`main.tex:794-798`)**: suppose
1. `apx-criteria` only fires when some `p ∈ P_j` satisfies `deg_{x_j}[p] ≥ c * n_cells + d` with
   strictly positive slope `0 < c`,
2. all auxiliary polynomials added by `apx-polys` have coordinatewise degree `≤ M` (in particular
   `M = 1` for linear auxiliary polynomials, `main.tex:798`), and
3. the finite-basis fallback `fb` extends `levelwiseSCC sel` and preserves `RespectsLevelDegreeAt`.
Then every NLSAT run starting from initial clauses of coordinatewise degree `≤ D₀` **terminates**.
-/
theorem terminates_of_dynamicLinearCriteria {n D₀ M : ℕ} {sel : ResultantSelector}
    (hsel : sel.IsSound) {fb : FiniteBasisBackend n} (hext : IsLevelwiseExtension sel fb)
    (hfb_deg : ∀ {i : ℕ} (hi : i ≤ n) (P : Finset (Poly i)) (s : Fin i → ℝ),
      (∀ p ∈ P, RespectsLevelDegreeAt D₀ M n p) →
      ∀ l ∈ cellNegationLiterals hi (fb.explain hi P s), RespectsLevelDegreeAt D₀ M n l.polyOf)
    {oracle : StatefulApxOracle} {c d : ℚ} (hc : 0 < c)
    (hcrit : ∀ k {j : ℕ} (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ),
      (oracle k).criteria P s = true → ∃ p ∈ P, c * (k : ℚ) + d ≤ (degInLast p : ℚ))
    (haux : ∀ k {j : ℕ} (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ),
      ∀ q ∈ (oracle k).polys P s, ∀ m : Fin (j + 1), q.degreeOf m ≤ M)
    {F₀ : Finset (NLSATClause n)}
    (hF₀ : ∀ p ∈ clausePolys F₀, ∀ m : Fin n, p.degreeOf m ≤ D₀)
    (run : NLSATRun sel fb oracle F₀) :
    run.Terminates := by
  have hdeg_inv : ∀ t, ∀ p ∈ clausePolys (run.state t).clauses, RespectsLevelDegreeAt D₀ M n p := by
    intro t
    induction t with
    | zero =>
      rw [run.init]
      intro p hp
      refine respectsLevelDegreeAt_of_le fun m ↦ ?_
      exact (hF₀ p hp m).trans ((le_max_left D₀ M).trans (le_levelDegreeBound D₀ M n n))
    | succ t ih =>
      classical
      have hstep := run.step t
      generalize hs1 : run.state t = s1, hs2 : run.state (t + 1) = s2,
        hf : run.firedAt t = fl at hstep
      cases hstep with
      | stutter _ => rw [← hs1]; exact ih
      | halt _ => dsimp only; rw [← hs1]; exact ih
      | decideOrPropagate _ _ _ _ => dsimp only; rw [← hs1]; exact ih
      | conflictExplain _ hi P s hP C_base hC_base _ _ _ =>
        dsimp only
        intro p hp
        obtain ⟨C, hC, l, hl, rfl⟩ := mem_clausePolys_iff.mp hp
        rcases Finset.mem_insert.mp hC with rfl | hC_old
        · rcases Finset.mem_union.mp hl with hl_base | hl_cell
          · obtain ⟨C', hC', hl'⟩ := mem_clauseLiterals_iff.mp (hC_base l hl_base)
            rw [← hs1] at hC'
            exact ih _ (mem_clausePolys_iff.mpr ⟨C', hC', l, hl', rfl⟩)
          · have hP_resp : ∀ q ∈ P, RespectsLevelDegreeAt D₀ M n q := fun q hq ↦
              (respectsLevelDegreeAt_embedPoly hi).mp (ih _ (hs1 ▸ hP q hq))
            cases hapx : apxSCC sel (oracle s1.nCells) P s with
            | none =>
              rw [apxExplainWithFallback_of_none hi hapx] at hl_cell
              exact hfb_deg hi P s hP_resp l hl_cell
            | some cell =>
              rw [apxExplainWithFallback_of_some hi hapx] at hl_cell
              exact respectsLevelDegreeAt_apxSCC hsel (haux _) hi hP_resp hapx l hl_cell
        · rw [← hs1] at hC_old
          exact ih _ (mem_clausePolys_iff.mpr ⟨C, hC_old, l, hl, rfl⟩)
  set D_max := levelDegreeBound D₀ M n 0
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (D_max : ℚ) < c * (K : ℚ) + d := by
    obtain ⟨K, hK⟩ := exists_nat_gt (((D_max : ℚ) - d) / c)
    refine ⟨K, ?_⟩
    have hmul := (div_lt_iff₀ hc).mp hK
    linarith
  have hle : ∀ t, (run.state t).nCells ≤ K := by
    intro t
    induction t with
    | zero =>
      rw [run.init]
      exact Nat.zero_le K
    | succ t ih =>
      rw [nCells_succ_eq]
      by_cases hlt : (run.state t).nCells < K
      · split_ifs <;> omega
      · have hge : K ≤ (run.state t).nCells := Nat.le_of_not_lt hlt
        have hnf : run.firedAt t = false := by
          have hstep := run.step t
          generalize hs1 : run.state t = s1, hs2 : run.state (t + 1) = s2,
            hf : run.firedAt t = fl at hstep
          cases hstep with
          | stutter _ => rfl
          | halt _ => rfl
          | decideOrPropagate _ _ _ _ => rfl
          | conflictExplain _ hi P s hP _ _ _ _ _ =>
            have hP_resp : ∀ q ∈ P, RespectsLevelDegreeAt D₀ M n q := fun q hq ↦
              (respectsLevelDegreeAt_embedPoly hi).mp (hdeg_inv t _ (hs1 ▸ hP q hq))
            refine apxCriteriaFired_eq_false_of_degreeBound hsel (fun Q r hQdeg ↦ ?_) hi hP_resp
            by_contra htrue
            have ht : (oracle s1.nCells).criteria Q r = true :=
              Bool.eq_true_of_not_eq_false htrue
            obtain ⟨p, hpQ, hdp⟩ := hcrit s1.nCells Q r ht
            have hple : (degInLast p : ℚ) ≤ (D_max : ℚ) := by exact_mod_cast hQdeg p hpQ
            rw [hs1] at hge
            have hkle : (K : ℚ) ≤ (s1.nCells : ℚ) := by exact_mod_cast hge
            have hck : c * (K : ℚ) ≤ c * (s1.nCells : ℚ) :=
              mul_le_mul_of_nonneg_left hkle hc.le
            linarith
        simp [hnf, ih]
  exact (nlsat_apxSCC_terminates_iff hext run).mpr (finite_firedAt_of_nCells_bounded run hle)

/-! ### Example 3 (`ex:incompleteness`) & Sharpness Witnesses (`main.tex:696-704, 778, 794, 798`) -/

/-- Even-degree family `x₁² + x₂^{2(m+1)} - 1`; for `m = 0` this is `p₂ = x₁² + x₂² - 1` from
Examples 1–3 (`main.tex:499, 627, 696`). -/
noncomputable def exPolyEven (m : ℕ) : Poly 2 :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ (2 * (m + 1)) - 1

/-- `p₂ = x₁² + x₂² - 1` from Examples 1–3 (`main.tex:499, 627, 696`). -/
noncomputable def exPolyCircle : Poly 2 := exPolyEven 0

/-- `p₃ = 2 x₂ - 3 x₁³` from Examples 1–3 (`main.tex:499, 627, 696`). -/
noncomputable def exPolyCubic : Poly 2 :=
  MvPolynomial.C 2 * MvPolynomial.X 1 - MvPolynomial.C 3 * MvPolynomial.X 0 ^ 3

/-- Trivial complete fallback backend in dimension `2` (never invoked on non-nullified Example 3
runs). -/
noncomputable def trivialBackendTwo : FiniteBasisBackend 2 where
  explain := fun {i} _ _ _ ↦
    match i with
    | 0 => .nil
    | 1 => SymbolicCell.nil.snoc .univ
    | 2 => (SymbolicCell.nil.snoc .univ).snoc .univ
  wellIndexed := fun {i} hi _ _ l hl ↦ by
    match i, hi with
    | 0, _ => simp at hl
    | 1, _ => simp at hl
    | 2, _ => simp at hl
  contains_sample := fun {i} hi _ _ ↦ by
    match i, hi with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp
  finiteBasis := fun P₀ ↦ ⟨P₀, Finset.Subset.refl _, fun {i} hi _ _ _ l hl ↦ by
    match i, hi with
    | 0, _ => simp at hl
    | 1, _ => simp at hl
    | 2, _ => simp at hl⟩

/-- Evaluation of `exPolyCircle = x₁² + x₂² - 1` at `r ∈ ℝ²`. -/
theorem evalReal_exPolyCircle (r : Fin 2 → ℝ) :
    evalReal exPolyCircle r = r 0 ^ 2 + r 1 ^ 2 - 1 := by
  simp only [exPolyCircle, exPolyEven, evalReal_sub, evalReal_add, evalReal_pow, evalReal_X,
    evalReal_one]

/-- Evaluation of `exPolyCubic = 2 x₂ - 3 x₁³` at `r ∈ ℝ²`. -/
theorem evalReal_exPolyCubic (r : Fin 2 → ℝ) :
    evalReal exPolyCubic r = 2 * r 1 - 3 * r 0 ^ 3 := by
  simp only [exPolyCubic, evalReal_sub, evalReal_mul, evalReal_C, evalReal_X, evalReal_pow]
  norm_num

/-- Real roots of `exPolyEven m` over `x₁ = 0` are `{-1, 1}`. -/
theorem exPolyEven_realRoots_zero (m : ℕ) :
    realRoots (exPolyEven m) ![0] = {-1, 1} := by
  ext t
  rw [mem_realRoots_iff_isRoot, Polynomial.IsRoot, eval_substLower]
  have hsn : Fin.snoc (![0] : Fin 1 → ℝ) t = ![0, t] := by
    ext k; fin_cases k <;> rfl
  rw [hsn]
  simp only [exPolyEven, evalReal_sub, evalReal_add, evalReal_pow, evalReal_X, evalReal_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have hpow : t ^ (2 * (m + 1)) = 1 := by linarith
    have habs : |t| ^ (2 * (m + 1)) = 1 := by
      rw [← abs_pow, hpow, abs_one]
    have h1 : |t| = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_lt_one₀ (abs_nonneg t) hlt (by omega : 2 * (m + 1) ≠ 0)
        linarith
      · have := one_lt_pow₀ hgt (by omega : 2 * (m + 1) ≠ 0)
        linarith
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1 with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · rw [pow_mul, neg_one_sq, one_pow]; ring
    · simp

/-- Real roots of `exPolyCircle` over `x₁ = 0` are `{-1, 1}`. -/
theorem exPolyCircle_realRoots_zero : realRoots exPolyCircle ![0] = {-1, 1} :=
  exPolyEven_realRoots_zero 0

/-- Real roots of `exPolyCubic` over `x₁ = 0` are `{0}`. -/
theorem exPolyCubic_realRoots_zero :
    realRoots exPolyCubic ![0] = {0} := by
  ext t
  rw [mem_realRoots_iff_isRoot, Polynomial.IsRoot, eval_substLower]
  have hsn : Fin.snoc (![0] : Fin 1 → ℝ) t = ![0, t] := by
    ext k; fin_cases k <;> rfl
  rw [hsn]
  simp only [exPolyCubic, evalReal_sub, evalReal_mul, evalReal_C, evalReal_X, evalReal_pow,
    Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_singleton_iff]
  constructor
  · intro h; norm_num at h; linarith
  · rintro rfl; norm_num

/-- Degree of `exPolyEven m` in `x₂` is `2 * (m + 1)`. -/
theorem exPolyEven_degInLast (m : ℕ) : degInLast (exPolyEven m) = 2 * (m + 1) := by
  have h1 : toUnivPoly 1 (exPolyEven m) =
      Polynomial.X ^ (2 * (m + 1)) + Polynomial.C (MvPolynomial.X 0 ^ 2 - 1) := by
    simp only [exPolyEven, map_sub, map_add, map_pow, map_one,
      show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
      show (1 : Fin 2) = Fin.last 1 from rfl,
      toUnivPoly_X_castSucc, toUnivPoly_X_last]
    ring
  rw [← natDegree_toUnivPoly, h1, Polynomial.natDegree_X_pow_add_C]

/-- Degree of `exPolyCircle` in `x₂` is `2`. -/
theorem exPolyCircle_degInLast : degInLast exPolyCircle = 2 :=
  exPolyEven_degInLast 0

/-- Degree of `exPolyCubic` in `x₂` is `1`. -/
theorem exPolyCubic_degInLast : degInLast exPolyCubic = 1 := by
  have h2ne : (MvPolynomial.C (2 : ℚ) : Poly 1) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval₂ (RingHom.id ℚ) (fun _ ↦ 0)) h0
    norm_num at this
  have h1 : toUnivPoly 1 exPolyCubic =
      Polynomial.C (MvPolynomial.C 2) *
        (Polynomial.X + Polynomial.C (-(MvPolynomial.C (3 / 2) * MvPolynomial.X 0 ^ 3))) := by
    have hmul : (MvPolynomial.C (2 : ℚ) : Poly 1) * MvPolynomial.C (3 / 2 : ℚ) =
        MvPolynomial.C (3 : ℚ) := by
      rw [← map_mul]; norm_num
    simp only [exPolyCubic, map_sub, map_mul, map_pow,
      show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
      show (1 : Fin 2) = Fin.last 1 from rfl,
      toUnivPoly_C, toUnivPoly_X_castSucc, toUnivPoly_X_last]
    rw [mul_add, ← Polynomial.C_mul]
    have hcoeff : (MvPolynomial.C (2 : ℚ) : Poly 1) *
        (-(MvPolynomial.C (3 / 2 : ℚ) * MvPolynomial.X 0 ^ 3)) =
        -(MvPolynomial.C 3 * MvPolynomial.X 0 ^ 3) := by
      calc (MvPolynomial.C (2 : ℚ) : Poly 1) *
              (-(MvPolynomial.C (3 / 2 : ℚ) * MvPolynomial.X 0 ^ 3))
          = -((MvPolynomial.C (2 : ℚ) * MvPolynomial.C (3 / 2 : ℚ)) * MvPolynomial.X 0 ^ 3) := by
              ring
        _ = -(MvPolynomial.C 3 * MvPolynomial.X 0 ^ 3) := by rw [hmul]
    rw [hcoeff]
    simp only [Polynomial.C_neg, Polynomial.C_mul, Polynomial.C_pow]
    ring
  rw [← natDegree_toUnivPoly, h1, Polynomial.natDegree_C_mul h2ne, Polynomial.natDegree_X_add_C]

private lemma not_isNullified_of_realRoots_subset_fin {p : Poly 2} {S : Set ℝ} (hS : (2 : ℝ) ∉ S)
    (hsub : realRoots p ![0] ⊆ S) : ¬ IsNullified p ![0] := by
  intro h0
  have h2 : (2 : ℝ) ∈ realRoots p ![0] := by
    rw [isNullified_iff.mp h0]
    trivial
  exact hS (hsub h2)

/-- Unified non-termination engine for Example 3 (`ex:incompleteness`, `main.tex:696-704`) and the
sharpness witnesses (`main.tex:794, 798`). -/
private theorem exists_nonterminating_apxSCC_run_of_auxSeq
    (fb : FiniteBasisBackend 2) (m₀ : ℕ) (q : ℕ → Poly 2)
    (hq_irr : ∀ k, Irreducible (toUnivPoly 1 (q k)))
    (hq_deg : ∀ k, 0 < degInLast (q k))
    (hq_roots : ∀ k, realRoots (q k) ![0] = {-(1 / (2 * 4 ^ (k + 1) : ℝ))})
    (oracle : StatefulApxOracle)
    (horacle_crit : ∀ k (P : Finset (Poly 2)),
      exPolyEven m₀ ∈ P → exPolyCubic ∈ P →
      (0 < k → ∃ p ∈ P, degInLast p = degInLast (q (k - 1))) →
      (oracle k).criteria P ![0, -(1 / (4 ^ (k + 1) : ℝ))] = true)
    (horacle_polys : ∀ k (P : Finset (Poly 2)),
      exPolyEven m₀ ∈ P → exPolyCubic ∈ P →
      (oracle k).polys P ![0, -(1 / (4 ^ (k + 1) : ℝ))] = {q k})
    (horacle_low : ∀ k (P : Finset (Poly 1)) (s : Fin 1 → ℝ),
      (oracle k).criteria P s = false) :
    let F₀ : Finset (NLSATClause 2) :=
      { ({NLSATLiteral.poly ⟨exPolyEven m₀, .ge⟩} : NLSATClause 2),
        ({NLSATLiteral.poly ⟨exPolyCubic, .ge⟩} : NLSATClause 2) }
    ∃ (run : NLSATRun boundaryStarSelector fb oracle F₀),
      ¬ run.Terminates ∧
      (∀ t, run.firedAt t = true) ∧
      ∀ B : Finset (Poly 2), ∃ t, ¬ (clausePolys (run.state t).clauses ⊆ B) := by
  classical
  let : NormalizedGCDMonoid (Poly 1) := polyNormalizedGCDMonoid 1
  intro F₀
  let p₀ := exPolyEven m₀
  let s : ℕ → (Fin 2 → ℝ) := fun k ↦ ![0, -(1 / (4 ^ (k + 1) : ℝ))]
  let cval : ℕ → ℝ := fun k ↦ -(1 / (2 * 4 ^ (k + 1) : ℝ))
  have hcval_neg : ∀ k, cval k < 0 := fun k ↦ by
    dsimp only [cval]
    have hpos : (0 : ℝ) < 1 / (2 * 4 ^ (k + 1) : ℝ) := by positivity
    linarith
  have hcval_strictMono : StrictMono cval := by
    intro a b hab
    dsimp only [cval]
    have hpow : (4 : ℝ) ^ (a + 1) < (4 : ℝ) ^ (b + 1) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have hpos1 : (0 : ℝ) < 2 * (4 : ℝ) ^ (a + 1) := by positivity
    have hdiv : 1 / (2 * (4 : ℝ) ^ (b + 1)) < 1 / (2 * (4 : ℝ) ^ (a + 1)) :=
      one_div_lt_one_div_of_lt hpos1 (by linarith)
    linarith
  have hs_init : ∀ k, Fin.init (s k) = ![0] := fun k ↦ by ext m; fin_cases m; rfl
  have hs_last : ∀ k, s k (Fin.last 1) = -(1 / (4 ^ (k + 1) : ℝ)) := fun _ ↦ rfl
  have hs_lt_ck : ∀ k, s k (Fin.last 1) < cval k := fun k ↦ by
    rw [hs_last k]; dsimp only [cval]
    have hpos : (0 : ℝ) < (4 : ℝ) ^ (k + 1) := by positivity
    have : 1 / (2 * (4 : ℝ) ^ (k + 1)) < 1 / ((4 : ℝ) ^ (k + 1)) :=
      one_div_lt_one_div_of_lt hpos (by linarith)
    linarith
  have hcj_lt_s : ∀ {j k}, j < k → cval j < s k (Fin.last 1) := fun {j k} hjk ↦ by
    rw [hs_last k]; dsimp only [cval]
    have h1 : (4 : ℝ) ^ (j + 1) * 4 ≤ (4 : ℝ) ^ (k + 1) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos0 : (0 : ℝ) < (4 : ℝ) ^ (j + 1) := by positivity
    have hpos : (0 : ℝ) < 2 * (4 : ℝ) ^ (j + 1) := by positivity
    have hdiv : 1 / ((4 : ℝ) ^ (k + 1)) < 1 / (2 * (4 : ℝ) ^ (j + 1)) :=
      one_div_lt_one_div_of_lt hpos (by linarith)
    linarith
  have hm1_lt_s : ∀ k, (-1 : ℝ) < s k (Fin.last 1) := fun k ↦ by
    rw [hs_last k]
    have hpow : (1 : ℝ) < (4 : ℝ) ^ (k + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
    have hdiv : 1 / ((4 : ℝ) ^ (k + 1)) < 1 := (div_lt_one (by positivity)).mpr hpow
    linarith
  -- Inductive step: given `(P, st)` satisfying the step-`k` invariant, construct `(P', st')`
  let Inv (k : ℕ) (P : Finset (Poly 2)) (st : NLSATState 2) : Prop :=
    st.halted = false ∧
    st.nCells = k ∧
    st.trailSize = 0 ∧
    p₀ ∈ P ∧ exPolyCubic ∈ P ∧
    (∀ p ∈ P, IsTopLevel p) ∧
    (∀ p ∈ P, p = p₀ ∨ p = exPolyCubic ∨ ∃ j < k, realRoots p ![0] = {cval j}) ∧
    (∀ p ∈ P, p ∈ clausePolys st.clauses) ∧
    (∀ p ∈ clausePolys st.clauses, ¬ IsTopLevel p ∨
      ∀ v ∈ realRoots p ![0], v = -1 ∨ v = 1 ∨ v = 0 ∨ ∃ j < k, v = cval j) ∧
    (∀ _ : 0 < k, ∃ p ∈ P, degInLast p = degInLast (q (k - 1)))
  have hstep_build : ∀ k P st, Inv k P st →
      ∃ P' st', Inv (k + 1) P' st' ∧
        NLSATStep boundaryStarSelector fb oracle st st' true ∧
        ∃ b ∈ clausePolys st'.clauses, realRoots b ![0] = {cval k} := by
    intro k P st ⟨hhalted, hnCells, htrail, hp₀P, hp₃P, hPtop, hPsub, hPcl, hdb_rt, hdeg_prev⟩
    have hP_top_eq : topPolys P = P := by
      ext p; simp only [mem_topPolys_iff, and_iff_left_iff_imp]; exact hPtop p
    have hnull_P : ¬ ∃ p ∈ topPolys P, IsNullified p (Fin.init (s k)) := by
      rw [hP_top_eq, hs_init k]
      rintro ⟨p, hp, hnull⟩
      rcases hPsub p hp with rfl | rfl | ⟨j, _, hjrt⟩
      · exact not_isNullified_of_realRoots_subset_fin (by norm_num)
          (exPolyEven_realRoots_zero m₀).subset hnull
      · exact not_isNullified_of_realRoots_subset_fin (by norm_num)
          exPolyCubic_realRoots_zero.subset hnull
      · exact not_isNullified_of_realRoots_subset_fin
          (by intro h; simp only [Set.mem_singleton_iff] at h; linarith [hcval_neg j])
          hjrt.subset hnull
    have hcrit : (oracle k).criteria (topPolys P) (s k) = true := by
      rw [hP_top_eq]; exact horacle_crit k P hp₀P hp₃P hdeg_prev
    have hpol : (oracle k).polys (topPolys P) (s k) = {q k} := by
      rw [hP_top_eq]; exact horacle_polys k P hp₀P hp₃P
    set P1 := P ∪ {q k}
    have hP1_top : topPolys P1 = P1 := by
      ext p
      simp only [mem_topPolys_iff, and_iff_left_iff_imp, P1, Finset.mem_union, Finset.mem_singleton]
      rintro (hp | rfl)
      · exact hPtop p hp
      · exact isTopLevel_iff.mpr (hq_deg k)
    have hnull_P1 : ¬ ∃ p ∈ topPolys P1, IsNullified p (Fin.init (s k)) := by
      rw [hP1_top, hs_init k]
      rintro ⟨p, hp, hnull⟩
      rcases Finset.mem_union.mp hp with hpP | hpq
      · exact hnull_P ⟨p, by rw [hP_top_eq]; exact hpP, by rw [hs_init k]; exact hnull⟩
      · rw [Finset.mem_singleton.mp hpq] at hnull
        exact not_isNullified_of_realRoots_subset_fin
          (by intro h; simp only [Set.mem_singleton_iff] at h; linarith [hcval_neg k])
          (hq_roots k).subset hnull
    set B := squarefreeBasis P1
    set I₂ := selectInterval B (s k)
    set P_next := lowerPolys P1 ∪ levelwiseProjection boundaryStarSelector P1 (Fin.init (s k)) I₂
    set I₁ := selectInterval (squarefreeBasis (topPolys P_next)) (Fin.init (s k))
    let cell : SymbolicCell 2 := (SymbolicCell.nil.snoc I₁).snoc I₂
    have hcell_eq : apxSCC boundaryStarSelector (oracle k) P (s k) = some cell := by
      rw [apxSCC_succ_of_not_nullified boundaryStarSelector (oracle k) P (s k) hnull_P]
      dsimp only
      simp only [hcrit, ↓reduceIte, hpol]
      have hnull_P1' : ¬ ∃ p ∈ topPolys (P ∪ {q k}), IsNullified p (Fin.init (s k)) := hnull_P1
      simp only [hnull_P1', ↓reduceIte]
      have htop_eq : topPolys (P ∪ {q k}) = P1 := hP1_top
      have hnf1 : apxCriteriaFired boundaryStarSelector (oracle k) P_next (Fin.init (s k)) =
          false := by
        by_cases hn : ∃ p ∈ topPolys P_next, IsNullified p (Fin.init (Fin.init (s k)))
        · exact apxCriteriaFired_succ_of_nullified boundaryStarSelector (oracle k) P_next _ hn
        · rw [apxCriteriaFired_succ_of_not_nullified boundaryStarSelector (oracle k) P_next _ hn]
          dsimp only
          simp only [horacle_low k, Bool.false_eq_true, ↓reduceIte, Finset.union_empty, hn,
            Bool.false_or, apxCriteriaFired_zero]
      have harg_eq : lowerPolys (P ∪ {q k}) ∪ levelwiseProjection boundaryStarSelector
          (topPolys (P ∪ {q k})) (Fin.init (s k))
          (selectInterval (squarefreeBasis (topPolys (P ∪ {q k}))) (s k)) = P_next := by
        rw [htop_eq]
      rw [harg_eq, apxSCC_eq_levelwiseSCC_of_not_fired boundaryStarSelector (oracle k) hnf1,
        levelwiseSCC_one_eq_some, htop_eq]
      rfl
    have hfired : apxCriteriaFired boundaryStarSelector (oracle k) P (s k) = true := by
      rw [apxCriteriaFired_succ_of_not_nullified boundaryStarSelector (oracle k) P (s k) hnull_P]
      dsimp only
      simp only [hcrit, ↓reduceIte, hpol]
      have hnull_P1' : ¬ ∃ p ∈ topPolys (P ∪ {q k}), IsNullified p (Fin.init (s k)) := hnull_P1
      simp only [hnull_P1', ↓reduceIte, Bool.true_or]
    have hIrrB := isIrreducibleBasis_squarefreeBasis P1
    obtain ⟨b', hb', hass⟩ :=
      (hIrrB.exists_associated_iff (hq_irr k) (natDegree_toUnivPoly (q k) ▸ hq_deg k)).mpr
        ⟨toUnivPoly 1 (q k), Finset.mem_image_of_mem _ (Finset.mem_union_right _
          (Finset.mem_singleton_self _)), (hq_irr k).ne_zero, dvd_refl _⟩
    obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hb'
    have hb_roots : realRoots b ![0] = {cval k} := by
      rw [← realRoots_eq_of_associated_toUnivPoly hass ![0]]; exact hq_roots k
    have hb_deg : degInLast b = degInLast (q k) := by
      obtain ⟨u, hu⟩ := hass
      obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
      rw [← natDegree_toUnivPoly, ← natDegree_toUnivPoly, ← hu, ← hcu, mul_comm,
        Polynomial.natDegree_C_mul_of_isUnit hc]
    have hb_nn : ¬ IsNullified b ![0] :=
      not_isNullified_of_realRoots_subset_fin
        (by intro h; simp only [Set.mem_singleton_iff] at h; linarith [hcval_neg k])
        hb_roots.subset
    have hB_root_cases : ∀ bp ∈ B, ∀ v ∈ realRoots bp ![0],
        v = -1 ∨ v = 1 ∨ v = 0 ∨ v = cval k ∨ ∃ j < k, v = cval j := by
      intro bp hbp v hvrt
      obtain ⟨f', hf', -, hdvd⟩ := hIrrB.exists_dvd _ (Finset.mem_image_of_mem _ hbp)
      obtain ⟨f, hfP1, rfl⟩ := Finset.mem_image.mp hf'
      have hvf : v ∈ realRoots f ![0] := by
        rw [mem_realRoots_iff_isRoot, substLower_eq_map] at hvrt ⊢
        exact hvrt.dvd (Polynomial.map_dvd _ hdvd)
      rcases Finset.mem_union.mp hfP1 with hfP | hfq
      · rcases hPsub f hfP with rfl | rfl | ⟨j, hjk, hjrt⟩
        · rw [exPolyEven_realRoots_zero m₀] at hvf
          rcases hvf with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rw [exPolyCubic_realRoots_zero] at hvf
          exact Or.inr (Or.inr (Or.inl hvf))
        · rw [hjrt] at hvf
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hjk, hvf⟩)))
      · rw [Finset.mem_singleton.mp hfq, hq_roots k] at hvf
        exact Or.inr (Or.inr (Or.inr (Or.inl hvf)))
    have hξb_eval : (IndexedRootExpr.mk b 1).eval (Fin.init (s k)) = some (cval k) := by
      rw [hs_init k]
      have hsort : sortedRealRoots b ![0] = [cval k] := by
        have hnd := sortedRealRoots_nodup b ![0]
        have hperm : (sortedRealRoots b ![0]).Perm [cval k] := by
          refine (List.perm_ext_iff_of_nodup hnd (List.nodup_singleton _)).mpr fun x ↦ ?_
          rw [mem_sortedRealRoots_iff hb_nn, hb_roots, Set.mem_singleton_iff, List.mem_singleton]
        exact hperm.eq_singleton
      rw [IndexedRootExpr.eval_eq_getElem?_of_not_isNullified hb_nn one_ne_zero, hsort]
      rfl
    have hξb_mem : IndexedRootExpr.mk b 1 ∈ irExp B (Fin.init (s k)) :=
      mem_irExp_iff.mpr ⟨hbB, by rw [hξb_eval]; simp⟩
    obtain ⟨ht, hbd, huniv, hlow, hupp, hsec⟩ := selectInterval_spec B (s k)
    have hpoly_eq_b : ∀ ξ ∈ irExp B (Fin.init (s k)),
        ξ.eval (Fin.init (s k)) = some (cval k) → ξ.poly = b := by
      intro ξ hξ hξev
      obtain ⟨hbξ, _⟩ := mem_irExp_iff.mp hξ
      have hrt : cval k ∈ realRoots ξ.poly ![0] := by
        have := (IndexedRootExpr.mem_realRoots_of_eval_eq_some hξev).2
        rwa [hs_init k] at this
      obtain ⟨f', hf', -, hdvd⟩ := hIrrB.exists_dvd _ (Finset.mem_image_of_mem _ hbξ)
      obtain ⟨f, hfP1, rfl⟩ := Finset.mem_image.mp hf'
      have hvf : cval k ∈ realRoots f ![0] := by
        rw [mem_realRoots_iff_isRoot, substLower_eq_map] at hrt ⊢
        exact hrt.dvd (Polynomial.map_dvd _ hdvd)
      rcases Finset.mem_union.mp hfP1 with hfP | hfq
      · exfalso
        rcases hPsub f hfP with rfl | rfl | ⟨j, hjk, hjrt⟩
        · simp only [p₀, exPolyEven_realRoots_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
            at hvf
          rcases hvf with h | h <;> linarith [hm1_lt_s k, hs_lt_ck k, hcval_neg k]
        · simp only [exPolyCubic_realRoots_zero, Set.mem_singleton_iff] at hvf
          linarith [hcval_neg k]
        · simp only [hjrt, Set.mem_singleton_iff] at hvf
          exact (hcval_strictMono hjk).ne hvf.symm
      · rw [Finset.mem_singleton.mp hfq] at hdvd
        have hass' : Associated (toUnivPoly 1 ξ.poly) (toUnivPoly 1 (q k)) :=
          (hIrrB.irreducible _ (Finset.mem_image_of_mem _ hbξ)).associated_of_dvd (hq_irr k) hdvd
        have heq := hIrrB.eq_of_associated _ (Finset.mem_image_of_mem _ hbξ) _
          (Finset.mem_image_of_mem _ hbB) (hass'.trans hass)
        exact (toUnivPoly 1).injective heq
    have hb_in_cell : ∃ l ∈ cellNegationLiterals (le_refl 2) cell, l.polyOf = b := by
      suffices ∃ l ∈ intervalNegationLiterals (by omega : 1 < 2) I₂, l.polyOf = b by
        obtain ⟨l, hl, hp⟩ := this
        exact ⟨l, by simp [cell, hl], hp⟩
      have hroot_of_eval : ∀ ξ ∈ irExp B (Fin.init (s k)), ∀ v,
          ξ.eval (Fin.init (s k)) = some v →
          v = -1 ∨ v = 1 ∨ v = 0 ∨ v = cval k ∨ ∃ j < k, v = cval j := by
        intro ξ hξ v hv
        have hrt : v ∈ realRoots ξ.poly ![0] := by
          have := (IndexedRootExpr.mem_realRoots_of_eval_eq_some hv).2
          rwa [hs_init k] at this
        exact hB_root_cases ξ.poly (mem_irExp_iff.mp hξ).1 v hrt
      cases hI : I₂ with
      | univ =>
        exfalso
        have hempty := huniv hI
        rw [hempty] at hξb_mem
        exact Finset.notMem_empty _ hξb_mem
      | sec ξ =>
        exfalso
        have hξ := hbd ξ (by change ξ ∈ I₂.bounds; rw [hI]; simp)
        have hts : ξ.eval (Fin.init (s k)) = some (s k (Fin.last 1)) := by
          change s k (Fin.last 1) ∈ I₂.eval (Fin.init (s k)) at ht
          simpa [hI] using ht
        rcases hroot_of_eval ξ hξ _ hts with h | h | h | h | ⟨j, hjk, h⟩
        · linarith [hm1_lt_s k]
        · linarith [hs_lt_ck k, hcval_neg k]
        · linarith [hs_lt_ck k, hcval_neg k]
        · linarith [hs_lt_ck k]
        · exact (hcj_lt_s hjk).ne h.symm
      | lower ξ =>
        exfalso
        have hξ := hbd ξ (by change ξ ∈ I₂.bounds; rw [hI]; simp)
        have hts : ∃ v, ξ.eval (Fin.init (s k)) = some v ∧ v < s k (Fin.last 1) := by
          change s k (Fin.last 1) ∈ I₂.eval (Fin.init (s k)) at ht
          simpa [hI] using ht
        obtain ⟨v, hv, hlt⟩ := hts
        have hle := hlow ξ hI ⟨b, 1⟩ hξb_mem v (cval k) hv hξb_eval
        linarith [hs_lt_ck k]
      | upper hi =>
        have hhi := hbd hi (by change hi ∈ I₂.bounds; rw [hI]; simp)
        have hts : ∃ w, hi.eval (Fin.init (s k)) = some w ∧ s k (Fin.last 1) < w := by
          change s k (Fin.last 1) ∈ I₂.eval (Fin.init (s k)) at ht
          simpa [hI] using ht
        obtain ⟨w, hw, hlt⟩ := hts
        have hle := hupp hi hI ⟨b, 1⟩ hξb_mem w (cval k) hw hξb_eval
        have hw_eq : w = cval k := by
          rcases hroot_of_eval hi hhi w hw with h | h | h | h | ⟨j, hjk, h⟩
          · linarith [hm1_lt_s k]
          · linarith [hcval_neg k]
          · linarith [hcval_neg k]
          · exact h
          · linarith [hcj_lt_s hjk]
        have hpb := hpoly_eq_b hi hhi (hw_eq ▸ hw)
        refine ⟨.ext ⟨1, by omega⟩ ⟨.ge, hi⟩, by simp, ?_⟩
        simp [hpb]
      | sector lo hi =>
        have hhi := hbd hi (by change hi ∈ I₂.bounds; rw [hI]; simp)
        have hts : ∃ u w, lo.eval (Fin.init (s k)) = some u ∧ hi.eval (Fin.init (s k)) = some w ∧
            u < s k (Fin.last 1) ∧ s k (Fin.last 1) < w := by
          change s k (Fin.last 1) ∈ I₂.eval (Fin.init (s k)) at ht
          simpa [hI] using ht
        obtain ⟨u, w, hu, hw, hlt1, hlt2⟩ := hts
        have hside := (hsec lo hi hI u w hu hw).2.2 ⟨b, 1⟩ hξb_mem (cval k) hξb_eval
        have hw_le : w ≤ cval k := by
          rcases hside with h1 | h2
          · linarith [hs_lt_ck k]
          · exact h2
        have hw_eq : w = cval k := by
          rcases hroot_of_eval hi hhi w hw with h | h | h | h | ⟨j, hjk, h⟩
          · linarith [hm1_lt_s k]
          · linarith [hcval_neg k]
          · linarith [hcval_neg k]
          · exact h
          · linarith [hcj_lt_s hjk]
        have hpb := hpoly_eq_b hi hhi (hw_eq ▸ hw)
        refine ⟨.ext ⟨1, by omega⟩ ⟨.ge, hi⟩, by simp, ?_⟩
        simp [hpb]
    -- Every literal in `cellNegationLiterals` is either not top-level (level 1) or has roots
    -- at `![0]` inside `{-1, 1, 0} ∪ {cval j | j < k + 1}`!
    have hcell_rt : ∀ l ∈ cellNegationLiterals (le_refl 2) cell,
        ¬ IsTopLevel l.polyOf ∨
        ∀ v ∈ realRoots l.polyOf ![0], v = -1 ∨ v = 1 ∨ v = 0 ∨ ∃ j < k + 1, v = cval j := by
      intro l hl
      simp only [cell, mem_cellNegationLiterals_snoc] at hl
      rcases hl with hl1 | hl2
      · left
        rcases hl1 with hl0 | hl1'
        · simp at hl0
        · cases hI1 : I₁ with
          | univ => simp [hI1] at hl1'
          | sec ξ =>
            simp only [hI1, intervalNegationLiterals_sec, Finset.mem_singleton] at hl1'
            subst hl1'
            exact (not_isTopLevel_iff_exists_embedPoly _).mpr
              ⟨ξ.poly, by simp [NLSATLiteral.polyOf_ext]⟩
          | lower ξ =>
            simp only [hI1, intervalNegationLiterals_lower, Finset.mem_singleton] at hl1'
            subst hl1'
            exact (not_isTopLevel_iff_exists_embedPoly _).mpr
              ⟨ξ.poly, by simp [NLSATLiteral.polyOf_ext]⟩
          | upper ξ =>
            simp only [hI1, intervalNegationLiterals_upper, Finset.mem_singleton] at hl1'
            subst hl1'
            exact (not_isTopLevel_iff_exists_embedPoly _).mpr
              ⟨ξ.poly, by simp [NLSATLiteral.polyOf_ext]⟩
          | sector lo hi =>
            simp only [hI1, mem_intervalNegationLiterals_sector] at hl1'
            rcases hl1' with rfl | rfl
            · exact (not_isTopLevel_iff_exists_embedPoly _).mpr
                ⟨lo.poly, by simp [NLSATLiteral.polyOf_ext]⟩
            · exact (not_isTopLevel_iff_exists_embedPoly _).mpr
                ⟨hi.poly, by simp [NLSATLiteral.polyOf_ext]⟩
      · right
        have hbd_rt : ∀ ξ ∈ I₂.bounds, ∀ v ∈ realRoots (embedPoly (le_refl 2) ξ.poly) ![0],
            v = -1 ∨ v = 1 ∨ v = 0 ∨ ∃ j < k + 1, v = cval j := by
          intro ξ hξ v hv
          rw [embedPoly_refl] at hv
          have hξB : ξ.poly ∈ B := (mem_irExp_iff.mp (hbd ξ hξ)).1
          rcases hB_root_cases ξ.poly hξB v hv with h | h | h | h | ⟨j, hjk, h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr ⟨k, Nat.lt_succ_self k, h⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨j, Nat.lt_succ_of_lt hjk, h⟩))
        cases hI : I₂ with
        | univ => simp [hI] at hl2
        | sec ξ =>
          simp only [hI, intervalNegationLiterals_sec, Finset.mem_singleton] at hl2
          subst hl2
          simpa [NLSATLiteral.polyOf_ext] using hbd_rt ξ (by rw [hI]; simp)
        | lower ξ =>
          simp only [hI, intervalNegationLiterals_lower, Finset.mem_singleton] at hl2
          subst hl2
          simpa [NLSATLiteral.polyOf_ext] using hbd_rt ξ (by rw [hI]; simp)
        | upper ξ =>
          simp only [hI, intervalNegationLiterals_upper, Finset.mem_singleton] at hl2
          subst hl2
          simpa [NLSATLiteral.polyOf_ext] using hbd_rt ξ (by rw [hI]; simp)
        | sector lo hi =>
          simp only [hI, mem_intervalNegationLiterals_sector] at hl2
          rcases hl2 with rfl | rfl
          · simpa [NLSATLiteral.polyOf_ext] using hbd_rt lo (by rw [hI]; simp)
          · simpa [NLSATLiteral.polyOf_ext] using hbd_rt hi (by rw [hI]; simp)
    -- Hence `b ∉ clausePolys st.clauses`, so `cellNegationLiterals cell ∉ st.clauses`!
    have hb_not_in_st : b ∉ clausePolys st.clauses := by
      intro hmem
      rcases hdb_rt b hmem with hnt | hrt
      · exact hnt (isTopLevel_of_mem_squarefreeBasis hbB)
      · have hck : cval k ∈ realRoots b ![0] := by rw [hb_roots]; rfl
        rcases hrt (cval k) hck with h | h | h | ⟨j, hjk, h⟩
        · linarith [hm1_lt_s k, hs_lt_ck k]
        · linarith [hcval_neg k]
        · linarith [hcval_neg k]
        · exact (hcval_strictMono hjk).ne h.symm
    obtain ⟨lb, hlb_mem, hlb_poly⟩ := hb_in_cell
    have hcl_new : (∅ ∪ cellNegationLiterals (le_refl 2)
        (apxExplainWithFallback boundaryStarSelector fb (oracle st.nCells)
          (le_refl 2) P (s k))) ∉ st.clauses := by
      rw [hnCells, apxExplainWithFallback_of_some (le_refl 2) hcell_eq, Finset.empty_union]
      intro hin
      exact hb_not_in_st (mem_clausePolys_iff.mpr ⟨_, hin, lb, hlb_mem, hlb_poly⟩)
    let C_learn := cellNegationLiterals (le_refl 2) cell
    let st' : NLSATState 2 :=
      { halted := false
        clauses := insert C_learn st.clauses
        nCells := k + 1
        trailSize := 0 }
    have hstep_ok : NLSATStep boundaryStarSelector fb oracle st st' true := by
      have hraw := NLSATStep.conflictExplain (sel := boundaryStarSelector)
        (fb := fb) (oracle := oracle) st hhalted (le_refl 2) P (s k)
        (fun p hp ↦ by rw [embedPoly_refl]; exact hPcl p hp)
        ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) 0 (Nat.zero_le _) hcl_new
      simpa [hnCells, apxExplainWithFallback_of_some (le_refl 2) hcell_eq, hfired, C_learn, st']
        using hraw
    refine ⟨insert b P, st', ?_, hstep_ok, b, ?_, hb_roots⟩
    · refine ⟨rfl, rfl, rfl, Finset.mem_insert_of_mem hp₀P, Finset.mem_insert_of_mem hp₃P,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpP
        · exact isTopLevel_of_mem_squarefreeBasis hbB
        · exact hPtop p hpP
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpP
        · exact Or.inr (Or.inr ⟨k, Nat.lt_succ_self k, hb_roots⟩)
        · rcases hPsub p hpP with h1 | h2 | ⟨j, hjk, hj⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨j, Nat.lt_succ_of_lt hjk, hj⟩)
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpP
        · exact mem_clausePolys_iff.mpr ⟨C_learn, Finset.mem_insert_self _ _, lb, hlb_mem, hlb_poly⟩
        · obtain ⟨C, hC, l, hl, rfl⟩ := mem_clausePolys_iff.mp (hPcl p hpP)
          exact mem_clausePolys_iff.mpr ⟨C, Finset.mem_insert_of_mem hC, l, hl, rfl⟩
      · intro p hp
        obtain ⟨C, hC, l, hl, rfl⟩ := mem_clausePolys_iff.mp hp
        rcases Finset.mem_insert.mp hC with rfl | hC_old
        · exact hcell_rt l hl
        · rcases hdb_rt l.polyOf (mem_clausePolys_iff.mpr ⟨C, hC_old, l, hl, rfl⟩) with hnt | hrt
          · exact Or.inl hnt
          · right
            intro v hv
            rcases hrt v hv with h1 | h2 | h3 | ⟨j, hjk, hj⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨j, Nat.lt_succ_of_lt hjk, hj⟩))
      · intro _
        exact ⟨b, Finset.mem_insert_self _ _, hb_deg⟩
    · exact mem_clausePolys_iff.mpr ⟨C_learn, Finset.mem_insert_self _ _, lb, hlb_mem, hlb_poly⟩
  -- Build the infinite sequence by recursion on `k`
  let st0 : NLSATState 2 := { halted := false, clauses := F₀, nCells := 0, trailSize := 0 }
  have hinv0 : Inv 0 {p₀, exPolyCubic} st0 := by
    refine ⟨rfl, rfl, rfl, by simp, by simp, ?_, ?_, ?_, ?_, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [isTopLevel_iff, exPolyEven_degInLast]; omega
      · rw [isTopLevel_iff, exPolyCubic_degInLast]; omega
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_clausePolys_iff.mpr
          ⟨({NLSATLiteral.poly ⟨p₀, .ge⟩} : NLSATClause 2), by simp [st0, F₀, p₀],
            .poly ⟨p₀, .ge⟩, by simp, NLSATLiteral.polyOf_poly _⟩
      · exact mem_clausePolys_iff.mpr
          ⟨({NLSATLiteral.poly ⟨exPolyCubic, .ge⟩} : NLSATClause 2), by simp [st0, F₀],
            .poly ⟨exPolyCubic, .ge⟩, by simp, NLSATLiteral.polyOf_poly _⟩
    · intro p hp
      obtain ⟨C, hC, l, hl, rfl⟩ := mem_clausePolys_iff.mp hp
      simp only [st0, F₀, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · simp only [Finset.mem_singleton] at hl; subst hl
        right; intro v hv
        rw [NLSATLiteral.polyOf_poly, exPolyEven_realRoots_zero m₀] at hv
        rcases hv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · simp only [Finset.mem_singleton] at hl; subst hl
        right; intro v hv
        rw [NLSATLiteral.polyOf_poly, exPolyCubic_realRoots_zero] at hv
        exact Or.inr (Or.inr (Or.inl hv))
  let Pack (k : ℕ) := { x : Finset (Poly 2) × NLSATState 2 // Inv k x.1 x.2 }
  let seq : ∀ k, Pack k := Nat.rec ⟨({p₀, exPolyCubic}, st0), hinv0⟩ fun k prev ↦
    let h := hstep_build k prev.1.1 prev.1.2 prev.2
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
      (Classical.choose_spec (Classical.choose_spec h)).1⟩
  let run : NLSATRun boundaryStarSelector fb oracle F₀ := {
    state := fun k ↦ (seq k).1.2
    firedAt := fun _ ↦ true
    init := rfl
    init_wellIndexed := fun C hC l hl ↦ by
      simp only [F₀, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl <;>
        (simp only [Finset.mem_singleton] at hl; subst hl; exact NLSATLiteral.wellIndexed_poly _)
    step := fun k ↦
      (Classical.choose_spec (Classical.choose_spec (hstep_build k (seq k).1.1 (seq k).1.2
        (seq k).2))).2.1 }
  refine ⟨run, ?_, fun _ ↦ rfl, ?_⟩
  · intro hterm
    obtain ⟨T, hT⟩ := (NLSATRun.terminates_iff run).mp hterm
    have hfalse : (run.state T).halted = false := (seq T).2.1
    rw [hfalse] at hT
    cases hT
  · intro B
    have hb_at : ∀ k, ∃ b ∈ clausePolys (run.state (k + 1)).clauses, realRoots b ![0] = {cval k} :=
      fun k ↦ (Classical.choose_spec (Classical.choose_spec
        (hstep_build k (seq k).1.1 (seq k).1.2 (seq k).2))).2.2
    choose bOf hbMem hbRt using hb_at
    have hinj : Function.Injective bOf := by
      intro k₁ k₂ heq
      have hrt : ({cval k₁} : Set ℝ) = {cval k₂} := (hbRt k₁).symm.trans (heq ▸ hbRt k₂)
      have hv : cval k₁ = cval k₂ := Set.singleton_eq_singleton_iff.mp hrt
      exact hcval_strictMono.injective hv
    by_contra hall
    push Not at hall
    have hinf : (Set.range bOf).Infinite := Set.infinite_range_of_injective hinj
    refine hinf (B.finite_toSet.subset ?_)
    rintro _ ⟨k, rfl⟩
    exact hall (k + 1) (hbMem k)

private lemma isUnit_of_mul_eq_one_comm {R : Type*} [CommRing R] (a b : R) (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩

private lemma irreducible_X_add_C_linear (a : ℚ) :
    Irreducible (toUnivPoly 1 (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C a)) := by
  have hlin : toUnivPoly 1 (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C a) =
      Polynomial.X + Polynomial.C (MvPolynomial.C a) := by
    rw [map_add, show (1 : Fin 2) = Fin.last 1 from rfl, toUnivPoly_X_last, toUnivPoly_C]
  rw [hlin]
  have hmon := Polynomial.monic_X_add_C (MvPolynomial.C a : Poly 1)
  have hdeg := Polynomial.natDegree_X_add_C (MvPolynomial.C a : Poly 1)
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro g h hgh
  have hg0 : g ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hgh, h0, zero_mul])
  have hh0 : h ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hgh, h0, mul_zero])
  have hsum : g.natDegree + h.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hdeg]
  have hld : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hgh, hmon.leadingCoeff]
  rcases (show g.natDegree = 0 ∨ h.natDegree = 0 by omega) with hg | hh
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg]
    have hgc : g.coeff 0 * h.leadingCoeff = 1 := by
      rwa [Polynomial.leadingCoeff, hg] at hld
    exact Polynomial.isUnit_C.mpr (isUnit_of_mul_eq_one_comm _ _ hgc)
  · right
    rw [Polynomial.eq_C_of_natDegree_eq_zero hh]
    have hhc : h.coeff 0 * g.leadingCoeff = 1 := by
      rw [mul_comm] at hld
      rwa [Polynomial.leadingCoeff, hh] at hld
    exact Polynomial.isUnit_C.mpr (isUnit_of_mul_eq_one_comm _ _ hhc)

/-- **Example 3 (Non-Termination, `ex:incompleteness`, `main.tex:696-704, 778`)** and **sharpness
at `c = 0` (`main.tex:794`)**: for ANY finite-basis fallback backend `fb : FiniteBasisBackend 2`
(never invoked because no nullification occurs along the run), on the concrete 2D polynomial system
`p₂ = x₁² + x₂² - 1` and `p₃ = 2x₂ - 3x₁³`, using the constant-threshold criterion
`deg_{x_j}[p] ≥ 0 * n_cells + 2` and linear auxiliary polynomials
`p_*^{(k)} = x₂ + 1 / (2 · 4^{k+1})`, there exists a valid infinite non-terminating NLSAT run that
fires `apx-criteria` at every step and generates infinitely many distinct polynomials (showing
`apx-scc` is not a finite-basis explanation function). -/
theorem exists_nonterminating_apxSCC_run (fb : FiniteBasisBackend 2) :
    let F₀ : Finset (NLSATClause 2) :=
      { ({NLSATLiteral.poly ⟨exPolyCircle, .ge⟩} : NLSATClause 2),
        ({NLSATLiteral.poly ⟨exPolyCubic, .ge⟩} : NLSATClause 2) }
    ∃ (oracle : StatefulApxOracle),
      (∀ k {j : ℕ} (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ),
        (oracle k).criteria P s = true → ∃ p ∈ P, (0 : ℚ) * (k : ℚ) + 2 ≤ (degInLast p : ℚ)) ∧
      (∀ k {j : ℕ} (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ),
        ∀ q ∈ (oracle k).polys P s, ∀ m : Fin (j + 1), q.degreeOf m ≤ 1) ∧
      ∃ (run : NLSATRun boundaryStarSelector fb oracle F₀),
        ¬ run.Terminates ∧
        (∀ t, run.firedAt t = true) ∧
        ∀ B : Finset (Poly 2), ∃ t, ¬ (clausePolys (run.state t).clauses ⊆ B) := by
  classical
  let q : ℕ → Poly 2 := fun k ↦
    MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (1 / (2 * 4 ^ (k + 1) : ℚ))
  let oracle : StatefulApxOracle := fun k ↦ {
    criteria := fun {j} P _ ↦ decide (j = 1 ∧ ∃ p ∈ P, 2 ≤ degInLast p)
    polys := fun {j} _ _ ↦ if h : j + 1 = 2 then h ▸ ({q k} : Finset (Poly 2)) else ∅ }
  have hq_deg : ∀ k, degInLast (q k) = 1 := fun k ↦ by
    have hlin : toUnivPoly 1 (q k) =
        Polynomial.X + Polynomial.C (MvPolynomial.C (1 / (2 * 4 ^ (k + 1) : ℚ))) := by
      rw [map_add, show (1 : Fin 2) = Fin.last 1 from rfl, toUnivPoly_X_last, toUnivPoly_C]
    rw [← natDegree_toUnivPoly, hlin, Polynomial.natDegree_X_add_C]
  have hq_roots : ∀ k, realRoots (q k) ![0] = {-(1 / (2 * 4 ^ (k + 1) : ℝ))} := fun k ↦ by
    ext t
    rw [mem_realRoots_iff_isRoot, Polynomial.IsRoot, eval_substLower]
    have hsn : Fin.snoc (![0] : Fin 1 → ℝ) t = ![0, t] := by ext m; fin_cases m <;> rfl
    rw [hsn]
    simp only [q, evalReal_add, evalReal_X, evalReal_C, Matrix.cons_val_one, Set.mem_singleton_iff]
    push_cast
    constructor <;> intro h <;> linarith
  refine ⟨oracle, ?_, ?_, ?_⟩
  · intro k j P s hc
    simp only [oracle, decide_eq_true_eq] at hc
    obtain ⟨_, p, hp, hdeg⟩ := hc
    exact ⟨p, hp, by norm_num; exact_mod_cast hdeg⟩
  · intro k j P s p hp m
    dsimp only [oracle] at hp
    split_ifs at hp with hj
    · have hj1 : j = 1 := by omega
      subst hj1
      simp only [Finset.mem_singleton] at hp
      subst hp
      refine (MvPolynomial.degreeOf_add_le m _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.degreeOf_X]; split_ifs <;> omega
      · rw [MvPolynomial.degreeOf_C]; exact Nat.zero_le 1
    · exact absurd hp (Finset.notMem_empty _)
  · exact exists_nonterminating_apxSCC_run_of_auxSeq fb 0 q
      (fun k ↦ irreducible_X_add_C_linear _)
      (fun k ↦ by rw [hq_deg k]; exact Nat.zero_lt_one)
      hq_roots oracle
      (fun k P hp₀ _ _ ↦ by
        simp only [oracle, decide_eq_true_eq]
        exact ⟨trivial, exPolyEven 0, hp₀, by rw [exPolyEven_degInLast]⟩)
      (fun k P _ _ ↦ by simp [oracle])
      (fun k P s ↦ by simp [oracle])

private lemma irreducible_odd_pow_add_X0 (m : ℕ) (a : ℚ) :
    Irreducible (toUnivPoly 1
      (MvPolynomial.X (1 : Fin 2) ^ (2 * m + 1) +
        MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a)) := by
  let p : Poly 2 :=
    MvPolynomial.X (1 : Fin 2) ^ (2 * m + 1) + MvPolynomial.X (0 : Fin 2) + MvPolynomial.C a
  have hp_deg0 : p.degreeOf (0 : Fin 2) = 1 := by
    refine le_antisymm ?_ ?_
    · refine (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.degreeOf_add_le 0 _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.degreeOf_pow_le 0 _ _).trans ?_
        rw [MvPolynomial.degreeOf_X]; simp
      · rw [MvPolynomial.degreeOf_X]; simp
    · have hmem : Finsupp.single (0 : Fin 2) 1 ∈ p.support := by
        rw [MvPolynomial.mem_support_iff]
        have hcoeff : p.coeff (Finsupp.single 0 1) = 1 := by
          have h1 : Finsupp.single (1 : Fin 2) (2 * m + 1) ≠ Finsupp.single (0 : Fin 2) 1 := by
            intro h
            have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
            simp at this
          have h2 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := by
            intro h
            have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
            simp at this
          have hpow : (MvPolynomial.X (1 : Fin 2) ^ (2 * m + 1) : Poly 2).coeff
              (Finsupp.single 0 1) = 0 := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
              ite_eq_right_iff.mpr fun h ↦ absurd h h1]
          have hX0 : (MvPolynomial.X (0 : Fin 2) : Poly 2).coeff (Finsupp.single 0 1) = 1 := by
            simp [MvPolynomial.coeff_X]
          have hCa : (MvPolynomial.C a : Poly 2).coeff (Finsupp.single 0 1) = 0 := by
            simp [MvPolynomial.coeff_C, h2]
          dsimp only [p]
          rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            Finsupp.add_apply]
          change (MvPolynomial.X (1 : Fin 2) ^ (2 * m + 1) : Poly 2).coeff _ +
              (MvPolynomial.X (0 : Fin 2) : Poly 2).coeff _ +
              (MvPolynomial.C a : Poly 2).coeff _ = 1
          rw [hpow, hX0, hCa]; ring
        simp [hcoeff]
      have hle := MvPolynomial.le_degreeOf_of_mem_support (0 : Fin 2) hmem
      simpa using hle
  have hp_pderiv0 : MvPolynomial.pderiv (0 : Fin 2) p = 1 := by
    simp [p, MvPolynomial.pderiv_X]
  have hp_irr : Irreducible p := by
    have hnotu : ¬ IsUnit p := by
      intro hu
      have hdeg := hp_deg0
      have h0 : p.degreeOf (0 : Fin 2) = 0 := by
        obtain ⟨d, hd⟩ := hu.exists_right_inv
        have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hd; exact zero_ne_one hd
        have hmul := MvPolynomial.degreeOf_mul_eq (n := (0 : Fin 2)) hu.ne_zero hd0
        rw [hd, MvPolynomial.degreeOf_one] at hmul
        omega
      omega
    refine ⟨hnotu, fun f g hfg ↦ ?_⟩
    have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hfg; simp [hfg] at hp_pderiv0
    have hg0 : g ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hfg; simp [hfg] at hp_pderiv0
    have hsum : f.degreeOf (0 : Fin 2) + g.degreeOf (0 : Fin 2) = 1 := by
      rw [← MvPolynomial.degreeOf_mul_eq hf0 hg0, ← hfg, hp_deg0]
    have hpd_zero : ∀ q : Poly 2, q.degreeOf (0 : Fin 2) = 0 →
        MvPolynomial.pderiv (0 : Fin 2) q = 0 := by
      intro q hq0
      ext d
      rw [MvPolynomial.coeff_pderiv]
      have hnot : d + Finsupp.single 0 1 ∉ q.support := by
        intro hmem
        have hle := MvPolynomial.le_degreeOf_of_mem_support (0 : Fin 2) hmem
        simp [hq0] at hle
      have hcz : q.coeff (d + Finsupp.single 0 1) = 0 := MvPolynomial.notMem_support_iff.mp hnot
      rw [hcz, zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rcases (show f.degreeOf (0 : Fin 2) = 0 ∨ g.degreeOf (0 : Fin 2) = 0 by omega) with hf | hg
    · left
      have h1 : MvPolynomial.pderiv (0 : Fin 2) p = f * MvPolynomial.pderiv (0 : Fin 2) g := by
        rw [hfg, Derivation.leibniz, hpd_zero f hf, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      rw [hp_pderiv0] at h1
      exact isUnit_of_mul_eq_one_comm f _ h1.symm
    · right
      have h1 : MvPolynomial.pderiv (0 : Fin 2) p = MvPolynomial.pderiv (0 : Fin 2) f * g := by
        rw [hfg, Derivation.leibniz, hpd_zero g hg, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
          mul_comm]
      rw [hp_pderiv0] at h1
      exact isUnit_of_mul_eq_one_comm g _ (by rw [mul_comm]; exact h1.symm)
  exact hp_irr.map (toUnivPoly 1).toMulEquiv

/-- **Sharpness for unbounded auxiliary polynomial degrees (`main.tex:798`)**: for ANY finite-basis
fallback backend `fb : FiniteBasisBackend 2` and ANY dynamic linear degree threshold
`deg_{x_j}[p] ≥ c * n_cells + d` (even with `0 < c` and arbitrary `d`), dropping the degree bound
on auxiliary polynomials allows an explicit infinite non-terminating NLSAT run firing
`apx-criteria` at every step. -/
theorem exists_nonterminating_unboundedAuxDeg_run (fb : FiniteBasisBackend 2) (c d : ℚ) :
    ∃ (m₀ : ℕ) (oracle : StatefulApxOracle),
      let F₀ : Finset (NLSATClause 2) :=
        { ({NLSATLiteral.poly ⟨exPolyEven m₀, .ge⟩} : NLSATClause 2),
          ({NLSATLiteral.poly ⟨exPolyCubic, .ge⟩} : NLSATClause 2) }
      (∀ k {j : ℕ} (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ),
        (oracle k).criteria P s = true → ∃ p ∈ P, c * (k : ℚ) + d ≤ (degInLast p : ℚ)) ∧
      ∃ (run : NLSATRun boundaryStarSelector fb oracle F₀),
        ¬ run.Terminates ∧
        (∀ t, run.firedAt t = true) ∧
        ∀ B : Finset (Poly 2), ∃ t, ¬ (clausePolys (run.state t).clauses ⊆ B) := by
  classical
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, d ≤ (2 * (m₀ + 1) : ℚ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt d
    exact ⟨N, by have h0 : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N; linarith⟩
  have hm_exists : ∀ k : ℕ, ∃ m : ℕ, c * ((k + 1 : ℕ) : ℚ) + d ≤ (2 * m + 1 : ℚ) := fun k ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (c * ((k + 1 : ℕ) : ℚ) + d)
    exact ⟨N, by have h0 : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N; linarith⟩
  choose mSeq hmSeq using hm_exists
  let q : ℕ → Poly 2 := fun k ↦
    MvPolynomial.X (1 : Fin 2) ^ (2 * mSeq k + 1) + MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C ((1 / (2 * 4 ^ (k + 1) : ℚ)) ^ (2 * mSeq k + 1))
  let oracle : StatefulApxOracle := fun k ↦ {
    criteria := fun {j} P _ ↦
      decide (j = 1 ∧ ∃ p ∈ P, c * (k : ℚ) + d ≤ (degInLast p : ℚ))
    polys := fun {j} _ _ ↦ if h : j + 1 = 2 then h ▸ ({q k} : Finset (Poly 2)) else ∅ }
  have hq_deg : ∀ k, degInLast (q k) = 2 * mSeq k + 1 := fun k ↦ by
    have h1 : toUnivPoly 1 (q k) =
        Polynomial.X ^ (2 * mSeq k + 1) +
          Polynomial.C (MvPolynomial.X 0 +
            MvPolynomial.C ((1 / (2 * 4 ^ (k + 1) : ℚ)) ^ (2 * mSeq k + 1))) := by
      simp only [q, map_add, map_pow, show (1 : Fin 2) = Fin.last 1 from rfl,
        show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, toUnivPoly_X_last, toUnivPoly_X_castSucc,
        toUnivPoly_C]
      ring
    rw [← natDegree_toUnivPoly, h1, Polynomial.natDegree_X_pow_add_C]
  have hq_roots : ∀ k, realRoots (q k) ![0] = {-(1 / (2 * 4 ^ (k + 1) : ℝ))} := fun k ↦ by
    ext t
    rw [mem_realRoots_iff_isRoot, Polynomial.IsRoot, eval_substLower]
    have hsn : Fin.snoc (![0] : Fin 1 → ℝ) t = ![0, t] := by ext r; fin_cases r <;> rfl
    rw [hsn]
    simp only [q, evalReal_add, evalReal_pow, evalReal_X, evalReal_C, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_singleton_iff]
    push_cast
    have hodd : Odd (2 * mSeq k + 1) := ⟨mSeq k, rfl⟩
    have hneg_pow : (-(1 / (2 * (4 : ℝ) ^ (k + 1)))) ^ (2 * mSeq k + 1) =
        -((1 / (2 * (4 : ℝ) ^ (k + 1))) ^ (2 * mSeq k + 1)) := hodd.neg_pow _
    constructor
    · intro h
      have heq : t ^ (2 * mSeq k + 1) = (-(1 / (2 * (4 : ℝ) ^ (k + 1)))) ^ (2 * mSeq k + 1) := by
        rw [hneg_pow]; linarith
      exact hodd.strictMono_pow.injective heq
    · rintro rfl
      rw [hneg_pow]; ring
  refine ⟨m₀, oracle, ?_, ?_⟩
  · intro k j P s hc
    simp only [oracle, decide_eq_true_eq] at hc
    exact hc.2
  · exact exists_nonterminating_apxSCC_run_of_auxSeq fb m₀ q
      (fun k ↦ irreducible_odd_pow_add_X0 (mSeq k) _)
      (fun k ↦ by rw [hq_deg k]; omega)
      hq_roots oracle
      (fun k P hp₀ _ hprev ↦ by
        simp only [oracle, decide_eq_true_eq]
        refine ⟨trivial, ?_⟩
        cases k with
        | zero =>
          refine ⟨exPolyEven m₀, hp₀, ?_⟩
          rw [exPolyEven_degInLast]
          push_cast; linarith
        | succ k' =>
          obtain ⟨p, hpP, hpdeg⟩ := hprev (Nat.succ_pos k')
          refine ⟨p, hpP, ?_⟩
          rw [hpdeg, show k' + 1 - 1 = k' from rfl, hq_deg k']
          have := hmSeq k'
          push_cast at this ⊢
          linarith)
      (fun k P _ _ ↦ by simp [oracle])
      (fun k P s ↦ by simp [oracle])

end Papers.arxiv_2512_14269
