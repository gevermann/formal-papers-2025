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

public import Papers.arxiv_2512_14269.Defs
public import Papers.arxiv_2512_14269.LevelwiseSCC
public import Papers.arxiv_2512_14269.Termination
public import Papers.arxiv_2512_14269.Criteria
public import Papers.arxiv_2512_14269.Variants
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Order.IntermediateValue

/-!
# Concrete Geometric Witnesses and Non-Vacuity Examples

This module provides concrete non-degenerate intended-domain witnesses for the geometric
phenomena and main theorems of Promies, Nalbach, Ábrahám, and Wagner, *More is Less: Adding
Polynomials for Faster Explanations in NLSAT* (`arXiv:2512.14269`).

## Main results

* `Papers.arxiv_2512_14269.exists_apxSCC_not_subset_levelwiseSCC`: concrete 2D two-way
  incomparability of `apx-scc` and `levelwise-scc` cells (`main.tex:661`, Fig. 2(c)).
* `Papers.arxiv_2512_14269.example_apxSCC_strict_underapprox`: non-degenerate 2D nonlinear
  witness for Examples 1–2 (`ex:levelwise`, `ex:apx`), Theorem 1 (`apxSCC_correct`), and strict
  under-approximation `S' ⊂ S_max` (`main.tex:663`).
* `Papers.arxiv_2512_14269.example_dynamicLinear_terminates`: joint non-vacuity witness for
  `terminates_of_dynamicLinearCriteria` under the paper's `Dynamic` threshold `c = 1/5, d = 3`
  (`main.tex:978`).
-/

public section

open MvPolynomial Polynomial Set

namespace Papers.arxiv_2512_14269

/-! ### Under-Approximation Incomparability (`main.tex:661`, Fig. 2(c)) -/

private lemma isUnit_of_mul_eq_one_v {R : Type*} [CommRing R] (a b : R) (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩

private lemma irreducible_monic_deg_one {j : ℕ} (p : Poly (j + 1)) (g : Poly j)
    (hp : toUnivPoly j p = Polynomial.X + Polynomial.C g) :
    Irreducible (toUnivPoly j p) := by
  rw [hp]
  have hmon := Polynomial.monic_X_add_C g
  have hdeg := Polynomial.natDegree_X_add_C g
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hab, h0, mul_zero])
  have hsum : a.natDegree + b.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have hld : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hab, hmon.leadingCoeff]
  rcases (show a.natDegree = 0 ∨ b.natDegree = 0 by omega) with ha | hb
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
    have hac : a.coeff 0 * b.leadingCoeff = 1 := by rwa [Polynomial.leadingCoeff, ha] at hld
    exact Polynomial.isUnit_C.mpr (isUnit_of_mul_eq_one_v _ _ hac)
  · right
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
    have hbc : b.coeff 0 * a.leadingCoeff = 1 := by
      rw [mul_comm] at hld; rwa [Polynomial.leadingCoeff, hb] at hld
    exact Polynomial.isUnit_C.mpr (isUnit_of_mul_eq_one_v _ _ hbc)

private lemma evalReal_ne_zero_of_isUnit {j : ℕ} {c : Poly j} (hc : IsUnit c) (r : Fin j → ℝ) :
    evalReal c r ≠ 0 := by
  obtain ⟨d, hd⟩ := hc.exists_right_inv
  intro h0
  have h1 := congrArg (fun p ↦ evalReal p r) hd
  rw [evalReal_mul, evalReal_one, h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma evalReal_polyResultant_eq_zero_iff_of_associated {j : ℕ}
    {p₁ p₂ q₁ q₂ : Poly (j + 1)}
    (hp : Associated (toUnivPoly j p₁) (toUnivPoly j p₂))
    (hq : Associated (toUnivPoly j q₁) (toUnivPoly j q₂)) (r : Fin j → ℝ) :
    evalReal (polyResultant p₁ q₁) r = 0 ↔ evalReal (polyResultant p₂ q₂) r = 0 := by
  obtain ⟨up, hup⟩ := hp
  obtain ⟨uq, huq⟩ := hq
  obtain ⟨cp, hcp, hcpu⟩ := Polynomial.isUnit_iff.mp up.isUnit
  obtain ⟨cq, hcq, hcqu⟩ := Polynomial.isUnit_iff.mp uq.isUnit
  have hp2 : toUnivPoly j p₂ = Polynomial.C cp * toUnivPoly j p₁ := by
    rw [← hup, ← hcpu, mul_comm]
  have hq2 : toUnivPoly j q₂ = Polynomial.C cq * toUnivPoly j q₁ := by
    rw [← huq, ← hcqu, mul_comm]
  have hres : polyResultant p₂ q₂ =
      cp ^ (toUnivPoly j q₁).natDegree * cq ^ (toUnivPoly j p₁).natDegree *
        polyResultant p₁ q₁ := by
    rw [polyResultant_eq_resultant, polyResultant_eq_resultant, hp2, hq2,
      Polynomial.natDegree_C_mul_of_isUnit hcp, Polynomial.natDegree_C_mul_of_isUnit hcq,
      Polynomial.resultant_C_mul_left, Polynomial.resultant_C_mul_right]
    ring
  rw [hres, evalReal_mul, evalReal_mul, evalReal_pow, evalReal_pow]
  have hcp0 : evalReal cp r ≠ 0 := evalReal_ne_zero_of_isUnit hcp r
  have hcq0 : evalReal cq r ≠ 0 := evalReal_ne_zero_of_isUnit hcq r
  have hmul0 : evalReal cp r ^ (toUnivPoly j q₁).natDegree *
      evalReal cq r ^ (toUnivPoly j p₁).natDegree ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hcp0) (pow_ne_zero _ hcq0)
  simp [mul_eq_zero, hmul0]

/-- **Two-way under-approximation incomparability (`main.tex:661`, Fig. 2(c))**: on the concrete 2D
polynomial set `P = {x₂ - x₁, x₂ + 2x₁ - 1}` and sample `s = (0, -1)`, inserting the linear
auxiliary polynomial `p_* = x₂ + 1/2` produces an approximated cell `S'` that is **incomparable**
with the original `levelwise-scc` cell `S`:
- `(1/2, -1) ∈ S' \ S`, so `S' ⊈ S` (strengthening `I₂` allows weakening `I₁` past `x₁ = 1/3`!),
- `(0, -1/4) ∈ S \ S'`, so `S ⊈ S'`. -/
theorem exists_apxSCC_not_subset_levelwiseSCC :
    let p₁ : Poly 2 := MvPolynomial.X 1 - MvPolynomial.X 0
    let p₂ : Poly 2 := MvPolynomial.X 1 + MvPolynomial.C 2 * MvPolynomial.X 0 - 1
    let P : Finset (Poly 2) := {p₁, p₂}
    let s : Fin 2 → ℝ := ![0, -1]
    let oracle : ApxOracle := {
      criteria := fun {j} _ _ ↦ decide (j = 1)
      polys := fun {j} _ _ ↦
        if h : j + 1 = 2 then h ▸ ({linearPoly (-1 / 2)} : Finset (Poly 2)) else ∅ }
    ∃ (cellLev cellApx : SymbolicCell 2),
      levelwiseSCC boundaryStarSelector P s = some cellLev ∧
      apxSCC boundaryStarSelector oracle P s = some cellApx ∧
      ¬ (cellApx.toSet ⊆ cellLev.toSet) ∧
      ¬ (cellLev.toSet ⊆ cellApx.toSet) := by
  classical
  let : NormalizedGCDMonoid (Poly 1) := polyNormalizedGCDMonoid 1
  intro p₁ p₂ P s oracle
  let pStar : Poly 2 := linearPoly (-1 / 2)
  have hp1_u : toUnivPoly 1 p₁ = Polynomial.X + Polynomial.C (-MvPolynomial.X 0) := by
    simp only [p₁, map_sub, show (1 : Fin 2) = Fin.last 1 from rfl,
      show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, toUnivPoly_X_last, toUnivPoly_X_castSucc,
      Polynomial.C_neg]
    ring
  have hp2_u : toUnivPoly 1 p₂ =
      Polynomial.X + Polynomial.C (MvPolynomial.C 2 * MvPolynomial.X 0 - 1) := by
    simp only [p₂, map_sub, map_add, map_mul, map_one, show (1 : Fin 2) = Fin.last 1 from rfl,
      show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, toUnivPoly_X_last, toUnivPoly_X_castSucc,
      toUnivPoly_C]
    ring
  have hpS_u : toUnivPoly 1 pStar = Polynomial.X + Polynomial.C (MvPolynomial.C (1 / 2)) := by
    rw [toUnivPoly_linearPoly]
    have hneg : (MvPolynomial.C (-1 / 2 : ℚ) : Poly 1) = -MvPolynomial.C (1 / 2 : ℚ) := by
      rw [← map_neg]; norm_num
    rw [hneg, Polynomial.C_neg, sub_neg_eq_add]
  have hp1_irr : Irreducible (toUnivPoly 1 p₁) := irreducible_monic_deg_one p₁ _ hp1_u
  have hp2_irr : Irreducible (toUnivPoly 1 p₂) := irreducible_monic_deg_one p₂ _ hp2_u
  have hpS_irr : Irreducible (toUnivPoly 1 pStar) := irreducible_monic_deg_one pStar _ hpS_u
  have hp1_deg : degInLast p₁ = 1 := by
    rw [← natDegree_toUnivPoly, hp1_u, Polynomial.natDegree_X_add_C]
  have hp2_deg : degInLast p₂ = 1 := by
    rw [← natDegree_toUnivPoly, hp2_u, Polynomial.natDegree_X_add_C]
  have hpS_deg : degInLast pStar = 1 := degInLast_linearPoly (-1 / 2)
  have hp1_rt : ∀ x : ℝ, realRoots p₁ ![x] = {x} := fun x ↦ by
    ext t
    rw [mem_realRoots_iff_isRoot, Polynomial.IsRoot, eval_substLower, Set.mem_singleton_iff]
    have hsn : Fin.snoc (![x] : Fin 1 → ℝ) t = ![x, t] := by ext m; fin_cases m <;> rfl
    rw [hsn]
    simp only [p₁, evalReal_sub, evalReal_X, Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero]
  have hp2_rt : ∀ x : ℝ, realRoots p₂ ![x] = {1 - 2 * x} := fun x ↦ by
    ext t
    rw [mem_realRoots_iff_isRoot, Polynomial.IsRoot, eval_substLower, Set.mem_singleton_iff]
    have hsn : Fin.snoc (![x] : Fin 1 → ℝ) t = ![x, t] := by ext m; fin_cases m <;> rfl
    rw [hsn]
    simp only [p₂, evalReal_sub, evalReal_add, evalReal_mul, evalReal_X, evalReal_C, evalReal_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    constructor <;> intro h <;> linarith
  have hpS_rt : ∀ x : ℝ, realRoots pStar ![x] = {-1 / 2} := fun x ↦ by
    rw [realRoots_linearPoly]; norm_num
  have hs_init : Fin.init s = ![0] := by ext m; fin_cases m; rfl
  have hs_last : s (Fin.last 1) = -1 := rfl
  have hnn_of_rt : ∀ (p : Poly 2) (v : ℝ), realRoots p ![0] = {v} → ¬ IsNullified p ![0] := by
    intro p v hrt hnull
    have h1 : v + 1 ∈ realRoots p ![0] := by rw [isNullified_iff.mp hnull]; trivial
    rw [hrt, Set.mem_singleton_iff] at h1
    linarith
  have hP_top : topPolys P = P := by
    ext p
    simp only [mem_topPolys_iff, and_iff_left_iff_imp, P, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · exact isTopLevel_iff.mpr (by rw [hp1_deg]; omega)
    · exact isTopLevel_iff.mpr (by rw [hp2_deg]; omega)
  have hP_null : ¬ ∃ p ∈ topPolys P, IsNullified p (Fin.init s) := by
    rw [hP_top, hs_init]
    rintro ⟨p, hp, hnull⟩
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hnn_of_rt p₁ 0 (hp1_rt 0) hnull
    · exact hnn_of_rt p₂ 1 (by simpa using hp2_rt 0) hnull
  let P' : Finset (Poly 2) := P ∪ {pStar}
  have hP'_top : topPolys P' = P' := by
    ext p
    simp only [mem_topPolys_iff, and_iff_left_iff_imp, P', Finset.mem_union, Finset.mem_singleton]
    rintro (hp | rfl)
    · exact (mem_topPolys_iff.mp (hP_top.symm ▸ hp)).2
    · exact isTopLevel_linearPoly (-1 / 2)
  have hP'_null : ¬ ∃ p ∈ topPolys P', IsNullified p (Fin.init s) := by
    rw [hP'_top, hs_init]
    rintro ⟨p, hp, hnull⟩
    rcases Finset.mem_union.mp hp with hpP | hpS
    · exact hP_null ⟨p, by rw [hP_top]; exact hpP, by rw [hs_init]; exact hnull⟩
    · rw [Finset.mem_singleton.mp hpS] at hnull
      exact not_isNullified_linearPoly (-1 / 2) ![0] hnull
  -- Compute both `cellLev` and `cellApx` explicitly
  set B_lev := squarefreeBasis P
  set I₂_lev := selectInterval B_lev s
  set P_next_lev := lowerPolys P ∪ levelwiseProjection boundaryStarSelector P (Fin.init s) I₂_lev
  set I₁_lev := selectInterval (squarefreeBasis (topPolys P_next_lev)) (Fin.init s)
  let cellLev : SymbolicCell 2 := (SymbolicCell.nil.snoc I₁_lev).snoc I₂_lev
  set B_apx := squarefreeBasis P'
  set I₂_apx := selectInterval B_apx s
  set P_next_apx := lowerPolys P' ∪ levelwiseProjection boundaryStarSelector P' (Fin.init s) I₂_apx
  set I₁_apx := selectInterval (squarefreeBasis (topPolys P_next_apx)) (Fin.init s)
  let cellApx : SymbolicCell 2 := (SymbolicCell.nil.snoc I₁_apx).snoc I₂_apx
  have hlev_eq : levelwiseSCC boundaryStarSelector P s = some cellLev := by
    rw [levelwiseSCC_succ_of_not_nullified boundaryStarSelector P s hP_null]
    dsimp only
    rw [hP_top, levelwiseSCC_one_eq_some]
    rfl
  have hapx_eq : apxSCC boundaryStarSelector oracle P s = some cellApx := by
    rw [apxSCC_succ_of_not_nullified boundaryStarSelector oracle P s hP_null]
    dsimp only
    have hcrit : oracle.criteria (topPolys P) s = true := by simp [oracle]
    have hpol : oracle.polys (topPolys P) s = {pStar} := by simp [oracle, pStar]
    simp only [hcrit, ↓reduceIte, hpol]
    have hP'_null' : ¬ ∃ p ∈ topPolys (P ∪ {pStar}), IsNullified p (Fin.init s) := hP'_null
    simp only [hP'_null', ↓reduceIte]
    have htop' : topPolys (P ∪ {pStar}) = P' := hP'_top
    have hnf : apxCriteriaFired boundaryStarSelector oracle P_next_apx (Fin.init s) = false := by
      by_cases hn : ∃ p ∈ topPolys P_next_apx, IsNullified p (Fin.init (Fin.init s))
      · exact apxCriteriaFired_succ_of_nullified boundaryStarSelector oracle P_next_apx _ hn
      · rw [apxCriteriaFired_succ_of_not_nullified boundaryStarSelector oracle P_next_apx _ hn]
        dsimp only
        have hc0 : oracle.criteria (topPolys P_next_apx) (Fin.init s) = false := by simp [oracle]
        simp only [hc0, Bool.false_eq_true, ↓reduceIte, Finset.union_empty, hn, Bool.false_or,
          apxCriteriaFired_zero]
    have harg : lowerPolys (P ∪ {pStar}) ∪ levelwiseProjection boundaryStarSelector
        (topPolys (P ∪ {pStar})) (Fin.init s)
        (selectInterval (squarefreeBasis (topPolys (P ∪ {pStar}))) s) = P_next_apx := by
      rw [htop']
    rw [harg, apxSCC_eq_levelwiseSCC_of_not_fired boundaryStarSelector oracle hnf,
      levelwiseSCC_one_eq_some, htop']
    rfl
  -- Helper for extracting singleton root evaluations of associated irreducible basis elements
  have hsingle_eval : ∀ (b : Poly 2) (r : Fin 1 → ℝ) (v : ℝ),
      realRoots b r = {v} → ¬ IsNullified b r →
      (IndexedRootExpr.mk b 1).eval r = some v := by
    intro b r v hrt hnn
    have hsort : sortedRealRoots b r = [v] := by
      have hperm : (sortedRealRoots b r).Perm [v] :=
        (List.perm_ext_iff_of_nodup (sortedRealRoots_nodup b r) (List.nodup_singleton v)).mpr
          fun x ↦ by
            rw [mem_sortedRealRoots_iff hnn, hrt, Set.mem_singleton_iff, List.mem_singleton]
      exact hperm.eq_singleton
    rw [IndexedRootExpr.eval_eq_getElem?_of_not_isNullified hnn one_ne_zero, hsort]
    rfl
  -- Analyze `I₂_lev`: must be `.upper ξ₁` with `ξ₁.poly` associated to `p₁` (`ξ₁(0) = 0`)
  have hIrrLev := isIrreducibleBasis_squarefreeBasis P
  obtain ⟨b1', hb1', hass1⟩ := (hIrrLev.exists_associated_iff hp1_irr
    (natDegree_toUnivPoly p₁ ▸ by rw [hp1_deg]; omega)).mpr
    ⟨toUnivPoly 1 p₁, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),
      hp1_irr.ne_zero, dvd_refl _⟩
  obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hb1'
  obtain ⟨b2', hb2', hass2⟩ := (hIrrLev.exists_associated_iff hp2_irr
    (natDegree_toUnivPoly p₂ ▸ by rw [hp2_deg]; omega)).mpr
    ⟨toUnivPoly 1 p₂,
      Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      hp2_irr.ne_zero, dvd_refl _⟩
  obtain ⟨b2, hb2, rfl⟩ := Finset.mem_image.mp hb2'
  have hb1_rt : ∀ x : ℝ, realRoots b1 ![x] = {x} := fun x ↦ by
    rw [← realRoots_eq_of_associated_toUnivPoly hass1 ![x]]; exact hp1_rt x
  have hb2_rt : ∀ x : ℝ, realRoots b2 ![x] = {1 - 2 * x} := fun x ↦ by
    rw [← realRoots_eq_of_associated_toUnivPoly hass2 ![x]]; exact hp2_rt x
  have hb1_ne_b2 : b1 ≠ b2 := by
    intro h
    have hrt : ({0} : Set ℝ) = {1} := by
      have h1 := hb1_rt 0; have h2 := hb2_rt 0; norm_num at h2
      rw [← h1, ← h2, h]
    have : (0 : ℝ) = 1 := Set.singleton_eq_singleton_iff.mp hrt
    norm_num at this
  have hBlev_sub : ∀ b ∈ B_lev, b = b1 ∨ b = b2 := by
    intro b hb
    obtain ⟨f', hf', -, hdvd⟩ := hIrrLev.exists_dvd _ (Finset.mem_image_of_mem _ hb)
    obtain ⟨f, hfP, rfl⟩ := Finset.mem_image.mp hf'
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hfP
    rcases hfP with rfl | rfl
    · left
      have hass' := (hIrrLev.irreducible _ (Finset.mem_image_of_mem _ hb)).associated_of_dvd
        hp1_irr hdvd
      exact (toUnivPoly 1).injective (hIrrLev.eq_of_associated _ (Finset.mem_image_of_mem _ hb) _
        (Finset.mem_image_of_mem _ hb1) (hass'.trans hass1))
    · right
      have hass' := (hIrrLev.irreducible _ (Finset.mem_image_of_mem _ hb)).associated_of_dvd
        hp2_irr hdvd
      exact (toUnivPoly 1).injective (hIrrLev.eq_of_associated _ (Finset.mem_image_of_mem _ hb) _
        (Finset.mem_image_of_mem _ hb2) (hass'.trans hass2))
  have hξ1_ev : (IndexedRootExpr.mk b1 1).eval (Fin.init s) = some 0 := by
    rw [hs_init]; exact hsingle_eval b1 ![0] 0 (hb1_rt 0) (hnn_of_rt b1 0 (hb1_rt 0))
  have hξ2_ev : (IndexedRootExpr.mk b2 1).eval (Fin.init s) = some 1 := by
    rw [hs_init]
    exact hsingle_eval b2 ![0] 1 (by simpa using hb2_rt 0)
      (hnn_of_rt b2 1 (by simpa using hb2_rt 0))
  have hξ1_mem : IndexedRootExpr.mk b1 1 ∈ irExp B_lev (Fin.init s) :=
    mem_irExp_iff.mpr ⟨hb1, by rw [hξ1_ev]; simp⟩
  have hξ2_mem : IndexedRootExpr.mk b2 1 ∈ irExp B_lev (Fin.init s) :=
    mem_irExp_iff.mpr ⟨hb2, by rw [hξ2_ev]; simp⟩
  have hI2_lev : I₂_lev = .upper ⟨b1, 1⟩ := by
    obtain ⟨ht, hbd, huniv, hlow, hupp, hsec⟩ := selectInterval_spec B_lev s
    have hrt_cases : ∀ ξ ∈ irExp B_lev (Fin.init s), ∀ v, ξ.eval (Fin.init s) = some v →
        (ξ = ⟨b1, 1⟩ ∧ v = 0) ∨ (ξ = ⟨b2, 1⟩ ∧ v = 1) := by
      intro ξ hξ v hv
      have hvrt : v ∈ realRoots ξ.poly ![0] := by
        have := (IndexedRootExpr.mem_realRoots_of_eval_eq_some hv).2; rwa [hs_init] at this
      have hidx : ξ.index = 1 := by
        have hpos : ξ.index ≠ 0 := by
          intro h0
          have hξ0 : ξ = ⟨ξ.poly, 0⟩ := by cases ξ; simp_all
          rw [hξ0, IndexedRootExpr.eval_eq_none_of_index_zero] at hv
          cases hv
        have hnn : ¬ IsNullified ξ.poly ![0] := by
          rcases hBlev_sub ξ.poly (mem_irExp_iff.mp hξ).1 with h | h <;> rw [h]
          · exact hnn_of_rt b1 0 (hb1_rt 0)
          · exact hnn_of_rt b2 1 (by simpa using hb2_rt 0)
        rw [hs_init, IndexedRootExpr.eval_eq_getElem?_of_not_isNullified hnn hpos] at hv
        have hlen : (sortedRealRoots ξ.poly ![0]).length = 1 := by
          rcases hBlev_sub ξ.poly (mem_irExp_iff.mp hξ).1 with h | h <;> rw [h]
          · have hperm : (sortedRealRoots b1 ![0]).Perm [0] :=
              (List.perm_ext_iff_of_nodup (sortedRealRoots_nodup _ _) (List.nodup_singleton _)).mpr
                fun x ↦ by rw [mem_sortedRealRoots_iff (hnn_of_rt b1 0 (hb1_rt 0)), hb1_rt 0]; simp
            rw [hperm.length_eq]; rfl
          · have hperm : (sortedRealRoots b2 ![0]).Perm [1] :=
              (List.perm_ext_iff_of_nodup (sortedRealRoots_nodup _ _) (List.nodup_singleton _)).mpr
                fun x ↦ by
                  rw [mem_sortedRealRoots_iff (hnn_of_rt b2 1 (by simpa using hb2_rt 0)), hb2_rt 0]
                  norm_num
            rw [hperm.length_eq]; rfl
        have hlt : ξ.index - 1 < (sortedRealRoots ξ.poly ![0]).length :=
          (List.getElem?_eq_some_iff.mp hv).1
        omega
      rcases hBlev_sub ξ.poly (mem_irExp_iff.mp hξ).1 with h | h
      · left; rw [h, hb1_rt 0, Set.mem_singleton_iff] at hvrt
        exact ⟨by cases ξ; simp_all, hvrt⟩
      · right; rw [h, hb2_rt 0] at hvrt; norm_num at hvrt
        exact ⟨by cases ξ; simp_all, hvrt⟩
    rw [hs_last] at ht
    change selectInterval B_lev s = .upper ⟨b1, 1⟩
    generalize selectInterval B_lev s = I at ht hbd huniv hlow hupp hsec ⊢
    cases I with
    | univ =>
      exfalso; have := huniv rfl; rw [this] at hξ1_mem; exact Finset.notMem_empty _ hξ1_mem
    | sec ξ =>
      exfalso
      have hξ := hbd ξ (by simp)
      have hts : ξ.eval (Fin.init s) = some (-1) := by simpa using ht
      rcases hrt_cases ξ hξ (-1) hts with ⟨_, h⟩ | ⟨_, h⟩ <;> norm_num at h
    | lower ξ =>
      exfalso
      have hξ := hbd ξ (by simp)
      have hts : ∃ v, ξ.eval (Fin.init s) = some v ∧ v < -1 := by simpa using ht
      obtain ⟨v, hv, hlt⟩ := hts
      rcases hrt_cases ξ hξ v hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> linarith
    | sector lo hi =>
      exfalso
      have hlo := hbd lo (by simp)
      have hts : ∃ u w, lo.eval (Fin.init s) = some u ∧ hi.eval (Fin.init s) = some w ∧
          u < -1 ∧ -1 < w := by simpa using ht
      obtain ⟨u, _, hu, _, hlt, _⟩ := hts
      rcases hrt_cases lo hlo u hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> linarith
    | upper hi =>
      have hhi := hbd hi (by simp)
      have hts : ∃ w, hi.eval (Fin.init s) = some w ∧ -1 < w := by simpa using ht
      obtain ⟨w, hw, _⟩ := hts
      have hle := hupp hi rfl ⟨b1, 1⟩ hξ1_mem w 0 hw hξ1_ev
      rcases hrt_cases hi hhi w hw with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · rfl
      · linarith
  -- Part 1: `(1/2, -1) ∉ cellLev.toSet` because `res[b1, b2]` vanishes at `1/3` and not at `0`
  have hnot_in_lev : (![1 / 2, -1] : Fin 2 → ℝ) ∉ cellLev.toSet := by
    intro hmem
    have hr12_mem : polyResultant b1 b2 ∈ P_next_lev := by
      refine Finset.mem_union_right _ ?_
      rw [mem_levelwiseProjection_iff]
      right; right; right
      refine ⟨(⟨b1, 1⟩, ⟨b2, 1⟩), ?_, hb1_ne_b2, rfl⟩
      rw [hI2_lev, mem_boundaryStarSelector_pairs_upper B_lev (Fin.init s) hξ1_mem]
      exact ⟨⟨b2, 1⟩, hξ2_mem, rfl⟩
    have hlev1 : levelwiseSCC boundaryStarSelector P_next_lev (Fin.init s) =
        some (SymbolicCell.nil.snoc I₁_lev) := levelwiseSCC_one_eq_some _ _ _
    obtain ⟨hcell1, -, hs1, hsign1⟩ := isSCCSolution_iff.mp
      (levelwiseSCC_correct boundaryStarSelector_isSound hlev1)
    have hr12_sign := isSignInvariantOn_iff.mp
      ((isSignInvariantSet_iff.mp hsign1) (polyResultant b1 b2) hr12_mem)
    have hr12_at_third : evalReal (polyResultant b1 b2) ![1 / 3] = 0 := by
      have hp1_at : evalReal p₁ (Fin.snoc (![1 / 3] : Fin 1 → ℝ) (1 / 3)) = 0 := by
        have hsn : Fin.snoc (![1 / 3] : Fin 1 → ℝ) (1 / 3) = ![1 / 3, 1 / 3] := by
          ext m; fin_cases m <;> rfl
        rw [hsn]; simp [p₁]
      have hp2_at : evalReal p₂ (Fin.snoc (![1 / 3] : Fin 1 → ℝ) (1 / 3)) = 0 := by
        have hsn : Fin.snoc (![1 / 3] : Fin 1 → ℝ) (1 / 3) = ![1 / 3, 1 / 3] := by
          ext m; fin_cases m <;> rfl
        rw [hsn]; simp [p₂]; norm_num
      have hres_p := evalReal_polyResultant_eq_zero_of_common_root
        (Or.inl (by rw [hp1_deg]; omega)) hp1_at hp2_at
      exact (evalReal_polyResultant_eq_zero_iff_of_associated hass1 hass2 ![1 / 3]).mp hres_p
    have hr12_at_zero : evalReal (polyResultant b1 b2) ![0] ≠ 0 := by
      have hp12_val : evalReal (polyResultant p₁ p₂) ![0] = -1 := by
        rw [polyResultant_eq_resultant, hp1_u, hp2_u,
          Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C]
        have hsub : (Polynomial.X + Polynomial.C (-MvPolynomial.X (0 : Fin 1)) : (Poly 1)[X]) =
            Polynomial.X - Polynomial.C (MvPolynomial.X (0 : Fin 1)) := by
          simp [sub_eq_add_neg]
        rw [hsub, Polynomial.resultant_X_sub_C_left _ 1 _ (Polynomial.natDegree_X_add_C _).le]
        simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      intro h0
      have h0' := (evalReal_polyResultant_eq_zero_iff_of_associated hass1 hass2 ![0]).mpr h0
      rw [hp12_val] at h0'
      norm_num at h0'
    have hhalf_in : (![1 / 2] : Fin 1 → ℝ) ∈ (SymbolicCell.nil.snoc I₁_lev).toSet := by
      rw [show cellLev = (SymbolicCell.nil.snoc I₁_lev).snoc I₂_lev from rfl,
        SymbolicCell.toSet_snoc] at hmem
      have h1 := hmem.1
      have hinit : Fin.init (![1 / 2, -1] : Fin 2 → ℝ) = ![1 / 2] := by ext m; fin_cases m; rfl
      rwa [hinit] at h1
    have hzero_in : (![0] : Fin 1 → ℝ) ∈ (SymbolicCell.nil.snoc I₁_lev).toSet := by
      rwa [hs_init] at hs1
    have hthird_in : (![1 / 3] : Fin 1 → ℝ) ∈ (SymbolicCell.nil.snoc I₁_lev).toSet := by
      have hconn : IsPreconnected ((fun r : Fin 1 → ℝ ↦ r 0) ''
          (SymbolicCell.nil.snoc I₁_lev).toSet) :=
        (isCell_iff.mp hcell1).isPreconnected.image _ (continuous_apply 0).continuousOn
      have h0im : (0 : ℝ) ∈ (fun r : Fin 1 → ℝ ↦ r 0) '' (SymbolicCell.nil.snoc I₁_lev).toSet :=
        ⟨![0], hzero_in, rfl⟩
      have hhalf_im : (1 / 2 : ℝ) ∈ (fun r : Fin 1 → ℝ ↦ r 0) ''
          (SymbolicCell.nil.snoc I₁_lev).toSet := ⟨![1 / 2], hhalf_in, rfl⟩
      have hmem_im : (1 / 3 : ℝ) ∈ (fun r : Fin 1 → ℝ ↦ r 0) ''
          (SymbolicCell.nil.snoc I₁_lev).toSet :=
        (hconn.Icc_subset h0im hhalf_im) ⟨by norm_num, by norm_num⟩
      obtain ⟨r, hr, hr0⟩ := hmem_im
      have hreq : r = ![1 / 3] := by ext m; fin_cases m; exact hr0
      exact hreq ▸ hr
    have hsign_eq := (TauCeti.signInvariant_def.mp hr12_sign) ![1 / 3] hthird_in ![0] hzero_in
    rw [hr12_at_third] at hsign_eq
    exact hr12_at_zero (sign_eq_zero_iff.mp (hsign_eq.symm.trans sign_zero))
  -- Part 2: `(1/2, -1) ∈ cellApx.toSet`!
  have hIrrApx := isIrreducibleBasis_squarefreeBasis P'
  obtain ⟨bS', hbS', hassS⟩ := (hIrrApx.exists_associated_iff hpS_irr
    (natDegree_toUnivPoly pStar ▸ by rw [hpS_deg]; omega)).mpr
    ⟨toUnivPoly 1 pStar, Finset.mem_image_of_mem _ (Finset.mem_union_right _
      (Finset.mem_singleton_self _)), hpS_irr.ne_zero, dvd_refl _⟩
  obtain ⟨bS, hbS, rfl⟩ := Finset.mem_image.mp hbS'
  have hbS_rt : ∀ x : ℝ, realRoots bS ![x] = {-1 / 2} := fun x ↦ by
    rw [← realRoots_eq_of_associated_toUnivPoly hassS ![x]]; exact hpS_rt x
  have hBapx_ass : ∀ b ∈ B_apx, Associated (toUnivPoly 1 p₁) (toUnivPoly 1 b) ∨
      Associated (toUnivPoly 1 p₂) (toUnivPoly 1 b) ∨
      Associated (toUnivPoly 1 pStar) (toUnivPoly 1 b) := by
    intro b hb
    obtain ⟨f', hf', -, hdvd⟩ := hIrrApx.exists_dvd _ (Finset.mem_image_of_mem _ hb)
    obtain ⟨f, hfP', rfl⟩ := Finset.mem_image.mp hf'
    rcases Finset.mem_union.mp hfP' with hfP | hfS
    · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hfP
      rcases hfP with rfl | rfl
      · exact Or.inl ((hIrrApx.irreducible _ (Finset.mem_image_of_mem _ hb)).associated_of_dvd
          hp1_irr hdvd).symm
      · exact Or.inr (Or.inl ((hIrrApx.irreducible _
          (Finset.mem_image_of_mem _ hb)).associated_of_dvd hp2_irr hdvd).symm)
    · rw [Finset.mem_singleton.mp hfS] at hdvd
      exact Or.inr (Or.inr ((hIrrApx.irreducible _
        (Finset.mem_image_of_mem _ hb)).associated_of_dvd hpS_irr hdvd).symm)
  have hξS_ev : ∀ x : ℝ, (IndexedRootExpr.mk bS 1).eval ![x] = some (-1 / 2) := fun x ↦
    hsingle_eval bS ![x] (-1 / 2) (hbS_rt x) (by
      intro hnull
      have h1 : (0 : ℝ) ∈ realRoots bS ![x] := by rw [isNullified_iff.mp hnull]; trivial
      rw [hbS_rt x, Set.mem_singleton_iff] at h1; norm_num at h1)
  have hξS_mem : IndexedRootExpr.mk bS 1 ∈ irExp B_apx (Fin.init s) :=
    mem_irExp_iff.mpr ⟨hbS, by rw [hs_init, hξS_ev 0]; simp⟩
  have hI2_apx : I₂_apx = .upper ⟨bS, 1⟩ := by
    obtain ⟨ht, hbd, huniv, hlow, hupp, hsec⟩ := selectInterval_spec B_apx s
    have hrt_apx : ∀ ξ ∈ irExp B_apx (Fin.init s), ∀ v, ξ.eval (Fin.init s) = some v →
        (v = -1 / 2 ∧ ξ = ⟨bS, 1⟩) ∨ v = 0 ∨ v = 1 := by
      intro ξ hξ v hv
      have hbξ := (mem_irExp_iff.mp hξ).1
      have hvrt : v ∈ realRoots ξ.poly ![0] := by
        have := (IndexedRootExpr.mem_realRoots_of_eval_eq_some hv).2; rwa [hs_init] at this
      rcases hBapx_ass ξ.poly hbξ with h1 | h2 | hS
      · rw [← realRoots_eq_of_associated_toUnivPoly h1 ![0], hp1_rt 0,
          Set.mem_singleton_iff] at hvrt
        exact Or.inr (Or.inl hvrt)
      · rw [← realRoots_eq_of_associated_toUnivPoly h2 ![0], hp2_rt 0] at hvrt
        norm_num at hvrt; exact Or.inr (Or.inr hvrt)
      · rw [← realRoots_eq_of_associated_toUnivPoly hS ![0], hpS_rt 0,
          Set.mem_singleton_iff] at hvrt
        left
        have hpeq : ξ.poly = bS := (toUnivPoly 1).injective
          (hIrrApx.eq_of_associated _ (Finset.mem_image_of_mem _ hbξ) _
            (Finset.mem_image_of_mem _ hbS) (hS.symm.trans hassS))
        have hidx : ξ.index = 1 := by
          have hpos : ξ.index ≠ 0 := fun h0 ↦ by
            have hξ0 : ξ = ⟨ξ.poly, 0⟩ := by cases ξ; simp_all
            rw [hξ0, IndexedRootExpr.eval_eq_none_of_index_zero] at hv
            cases hv
          have hnn : ¬ IsNullified bS ![0] := fun hnull ↦ by
            have h1 : (0 : ℝ) ∈ realRoots bS ![0] := by rw [isNullified_iff.mp hnull]; trivial
            rw [hbS_rt 0, Set.mem_singleton_iff] at h1; norm_num at h1
          rw [hs_init, IndexedRootExpr.eval_eq_getElem?_of_not_isNullified (hpeq ▸ hnn) hpos,
            hpeq] at hv
          have hperm : (sortedRealRoots bS ![0]).Perm [-1 / 2] :=
            (List.perm_ext_iff_of_nodup (sortedRealRoots_nodup _ _) (List.nodup_singleton _)).mpr
              fun x ↦ by rw [mem_sortedRealRoots_iff hnn, hbS_rt 0]; simp
          have hlt := (List.getElem?_eq_some_iff.mp hv).1
          rw [hperm.length_eq] at hlt
          change ξ.index - 1 < 1 at hlt
          omega
        exact ⟨hvrt, by cases ξ; simp_all⟩
    rw [hs_last] at ht
    change selectInterval B_apx s = .upper ⟨bS, 1⟩
    generalize selectInterval B_apx s = I at ht hbd huniv hlow hupp hsec ⊢
    cases I with
    | univ =>
      exfalso; have := huniv rfl; rw [this] at hξS_mem; exact Finset.notMem_empty _ hξS_mem
    | sec ξ =>
      exfalso
      have hξ := hbd ξ (by simp)
      have hts : ξ.eval (Fin.init s) = some (-1) := by simpa using ht
      rcases hrt_apx ξ hξ (-1) hts with ⟨h, _⟩ | h | h <;> norm_num at h
    | lower ξ =>
      exfalso
      have hξ := hbd ξ (by simp)
      have hts : ∃ v, ξ.eval (Fin.init s) = some v ∧ v < -1 := by simpa using ht
      obtain ⟨v, hv, hlt⟩ := hts
      rcases hrt_apx ξ hξ v hv with ⟨rfl, _⟩ | rfl | rfl <;> linarith
    | sector lo hi =>
      exfalso
      have hlo := hbd lo (by simp)
      have hts : ∃ u w, lo.eval (Fin.init s) = some u ∧ hi.eval (Fin.init s) = some w ∧
          u < -1 ∧ -1 < w := by simpa using ht
      obtain ⟨u, _, hu, _, hlt, _⟩ := hts
      rcases hrt_apx lo hlo u hu with ⟨rfl, _⟩ | rfl | rfl <;> linarith
    | upper hi =>
      have hhi := hbd hi (by simp)
      have hts : ∃ w, hi.eval (Fin.init s) = some w ∧ -1 < w := by simpa using ht
      obtain ⟨w, hw, _⟩ := hts
      have hle := hupp hi rfl ⟨bS, 1⟩ hξS_mem w (-1 / 2) hw (by rw [hs_init]; exact hξS_ev 0)
      rcases hrt_apx hi hhi w hw with ⟨_, rfl⟩ | rfl | rfl
      · rfl
      · linarith
      · linarith
  -- Show every root of `P_next_apx` lies in `{-1/2, 3/4}`, so `1/2 ∈ I₁_apx.eval ![]`
  have hPnext_apx_roots : ∀ q ∈ P_next_apx, ∀ x : ℝ, evalReal q ![x] = 0 →
      x = -1 / 2 ∨ x = 3 / 4 := by
    intro q hq x hqx
    rcases Finset.mem_union.mp hq with hq_low | hq_proj
    · exfalso
      have hmem := mem_lowerPolys_iff.mp hq_low
      have hnt := (not_isTopLevel_iff_exists_embedPoly _).mpr ⟨q, rfl⟩
      exact hnt (mem_topPolys_iff.mp (hP'_top.symm ▸ hmem)).2
    · rw [mem_levelwiseProjection_iff] at hq_proj
      have hmonic_ass : ∀ b ∈ B_apx, ∃ (c : Poly 1) (g : Poly 1), IsUnit c ∧
          toUnivPoly 1 b = Polynomial.C c * (Polynomial.X + Polynomial.C g) := by
        intro b hb
        rcases hBapx_ass b hb with h1 | h2 | hS
        · obtain ⟨u, hu⟩ := h1
          obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
          exact ⟨c, -MvPolynomial.X 0, hc, by rw [← hu, ← hcu, hp1_u, mul_comm]⟩
        · obtain ⟨u, hu⟩ := h2
          obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
          exact ⟨c, MvPolynomial.C 2 * MvPolynomial.X 0 - 1, hc,
            by rw [← hu, ← hcu, hp2_u, mul_comm]⟩
        · obtain ⟨u, hu⟩ := hS
          obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
          exact ⟨c, MvPolynomial.C (1 / 2), hc, by rw [← hu, ← hcu, hpS_u, mul_comm]⟩
      rcases hq_proj with ⟨f, hf, rfl⟩ | ⟨b, hb, hcb⟩ | ⟨b, hb, rfl⟩ | ⟨e, he_sel, hne_p, rfl⟩
      · exfalso
        have hmon : (toUnivPoly 1 f).Monic := by
          rcases Finset.mem_union.mp hf with hfP | hfS
          · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hfP
            rcases hfP with rfl | rfl
            · rw [hp1_u]; exact Polynomial.monic_X_add_C _
            · rw [hp2_u]; exact Polynomial.monic_X_add_C _
          · rw [Finset.mem_singleton.mp hfS, hpS_u]; exact Polynomial.monic_X_add_C _
        have hcont : IsUnit (toUnivPoly 1 f).content :=
          isUnit_of_dvd_one (by simpa [hmon.leadingCoeff] using
            Polynomial.content_dvd_coeff (p := toUnivPoly 1 f) (toUnivPoly 1 f).natDegree)
        exact evalReal_ne_zero_of_isUnit hcont ![x] hqx
      · exfalso
        obtain ⟨c, g, hc, hbu⟩ := hmonic_ass b hb
        have hld_eq : ldcfInLast b = c := by
          rw [ldcfInLast_eq_leadingCoeff, hbu, Polynomial.leadingCoeff_mul,
            Polynomial.leadingCoeff_C, (Polynomial.monic_X_add_C g).leadingCoeff, mul_one]
        have hld_nz : evalReal (ldcfInLast b) (Fin.init s) ≠ 0 := by
          rw [hld_eq]; exact evalReal_ne_zero_of_isUnit hc _
        rw [truncationCoeffs_eq_singleton_ldcf hld_nz, Finset.mem_singleton] at hcb
        rw [hcb, hld_eq] at hqx
        exact evalReal_ne_zero_of_isUnit hc ![x] hqx
      · exfalso
        obtain ⟨c, g, hc, hbu⟩ := hmonic_ass b hb
        have hdeg1 : degInLast b = 1 := by
          rw [← natDegree_toUnivPoly, hbu, Polynomial.natDegree_C_mul_of_isUnit hc,
            Polynomial.natDegree_X_add_C]
        have hdisc_mul := polyDiscriminant_eq_mul_polyDiscr (p := b) (by rw [hdeg1]; omega)
        have hld_eq : ldcfInLast b = c := by
          rw [ldcfInLast_eq_leadingCoeff, hbu, Polynomial.leadingCoeff_mul,
            Polynomial.leadingCoeff_C, (Polynomial.monic_X_add_C g).leadingCoeff, mul_one]
        have hderiv : (toUnivPoly 1 b).derivative = Polynomial.C c := by
          rw [hbu, Polynomial.derivative_C_mul, Polynomial.derivative_add, Polynomial.derivative_X,
            Polynomial.derivative_C, add_zero, mul_one]
        have hdisc_eq : polyDiscriminant b = c := by
          rw [polyDiscriminant_eq_resultant, hderiv, Polynomial.natDegree_C, natDegree_toUnivPoly,
            hdeg1, Polynomial.resultant_C_zero_right]
          simp
        rw [hdisc_eq, hdeg1, hld_eq] at hdisc_mul
        have hdisc1 : polyDiscr b = 1 := by
          have : c * polyDiscr b = c * 1 := by simpa using hdisc_mul.symm
          exact mul_left_cancel₀ hc.ne_zero this
        rw [hdisc1, evalReal_one] at hqx
        exact one_ne_zero hqx
      · rw [hI2_apx, mem_boundaryStarSelector_pairs_upper B_apx (Fin.init s) hξS_mem] at he_sel
        obtain ⟨ξ', hξ', rfl⟩ := he_sel
        dsimp only at hne_p hqx
        have hb' := (mem_irExp_iff.mp hξ').1
        rcases hBapx_ass ξ'.poly hb' with h1 | h2 | hS
        · left
          have h0 := (evalReal_polyResultant_eq_zero_iff_of_associated hassS h1 ![x]).mpr hqx
          rw [evalReal_polyResultant_linearPoly_left] at h0
          have hsn : Fin.snoc (![x] : Fin 1 → ℝ) (-1 / 2 : ℚ) = ![x, -1 / 2] := by
            ext m; fin_cases m <;> norm_num
          rw [hsn] at h0
          simp only [p₁, evalReal_sub, evalReal_X, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
          linarith
        · right
          have h0 := (evalReal_polyResultant_eq_zero_iff_of_associated hassS h2 ![x]).mpr hqx
          rw [evalReal_polyResultant_linearPoly_left] at h0
          have hsn : Fin.snoc (![x] : Fin 1 → ℝ) (-1 / 2 : ℚ) = ![x, -1 / 2] := by
            ext m; fin_cases m <;> norm_num
          rw [hsn] at h0
          simp only [p₂, evalReal_sub, evalReal_add, evalReal_mul, evalReal_X, evalReal_C,
            evalReal_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
          norm_num at h0
          linarith
        · exfalso
          have heq := (toUnivPoly 1).injective (hIrrApx.eq_of_associated _
            (Finset.mem_image_of_mem _ hbS) _ (Finset.mem_image_of_mem _ hb')
            (hassS.symm.trans hS))
          exact hne_p heq
  have hhalf_in_apx : (![1 / 2, -1] : Fin 2 → ℝ) ∈ cellApx.toSet := by
    have hinit_half : Fin.init (![1 / 2, -1] : Fin 2 → ℝ) = ![1 / 2] := by ext m; fin_cases m; rfl
    rw [show cellApx = (SymbolicCell.nil.snoc I₁_apx).snoc I₂_apx from rfl,
      SymbolicCell.toSet_snoc]
    refine ⟨?_, ?_⟩
    · rw [SymbolicCell.toSet_snoc]
      refine ⟨by simp, ?_⟩
      rw [hinit_half]
      have hroot1 : ∀ ξ ∈ irExp (squarefreeBasis (topPolys P_next_apx)) (Fin.init (Fin.init s)),
          ∀ v, ξ.eval (Fin.init (Fin.init s)) = some v → v = -1 / 2 ∨ v = 3 / 4 := by
        intro ξ hξ v hv
        have hbξ := (mem_irExp_iff.mp hξ).1
        have hvrt : v ∈ realRoots ξ.poly ![] := by
          have := (IndexedRootExpr.mem_realRoots_of_eval_eq_some hv).2
          have h0 : Fin.init (Fin.init s) = ![] := by ext m; exact m.elim0
          rwa [h0] at this
        let : NormalizedGCDMonoid (Poly 0) := polyNormalizedGCDMonoid 0
        obtain ⟨f', hf', -, hdvd⟩ := (isIrreducibleBasis_squarefreeBasis
          (topPolys P_next_apx)).exists_dvd _ (Finset.mem_image_of_mem _ hbξ)
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
        have hvf : evalReal f ![v] = 0 := by
          have hroot : (substLower f ![]).IsRoot v :=
            ((mem_realRoots_iff_isRoot _ _ _).mp hvrt).dvd (by
              rw [substLower_eq_map, substLower_eq_map]; exact Polynomial.map_dvd _ hdvd)
          have hsn : Fin.snoc (![] : Fin 0 → ℝ) v = ![v] := by ext m; fin_cases m; rfl
          rwa [Polynomial.IsRoot, eval_substLower, hsn] at hroot
        exact hPnext_apx_roots f (mem_topPolys_iff.mp hf).1 v hvf
      set B₁ := squarefreeBasis (topPolys P_next_apx)
      obtain ⟨ht1, hbd1, -, -, -, -⟩ := selectInterval_spec B₁ (Fin.init s)
      have hinit_s_last : (Fin.init s) (Fin.last 0) = 0 := rfl
      rw [hinit_s_last] at ht1
      have hfin_eq : Fin.init (![1 / 2] : Fin 1 → ℝ) = Fin.init (Fin.init s) := by
        ext m; exact m.elim0
      rw [hfin_eq]
      change (![1 / 2] : Fin 1 → ℝ) (Fin.last 0) ∈
        (selectInterval B₁ (Fin.init s)).eval (Fin.init (Fin.init s))
      generalize selectInterval B₁ (Fin.init s) = I at ht1 hbd1 ⊢
      cases I with
      | univ => simp
      | sec ξ =>
        exfalso
        have hξ := hbd1 ξ (by simp)
        have hts : ξ.eval (Fin.init (Fin.init s)) = some 0 := by simpa using ht1
        rcases hroot1 ξ hξ 0 hts with h | h <;> norm_num at h
      | lower ξ =>
        have hξ := hbd1 ξ (by simp)
        have hts : ∃ v, ξ.eval (Fin.init (Fin.init s)) = some v ∧ v < 0 := by simpa using ht1
        obtain ⟨v, hv, hlt⟩ := hts
        rw [SymbolicInterval.eval_lower]
        exact ⟨v, hv, by change v < (1 / 2 : ℝ); linarith⟩
      | upper ξ =>
        have hξ := hbd1 ξ (by simp)
        have hts : ∃ v, ξ.eval (Fin.init (Fin.init s)) = some v ∧ 0 < v := by simpa using ht1
        obtain ⟨v, hv, hlt⟩ := hts
        rcases hroot1 ξ hξ v hv with rfl | rfl
        · linarith
        · rw [SymbolicInterval.eval_upper]
          exact ⟨3 / 4, hv, by change (1 / 2 : ℝ) < 3 / 4; norm_num⟩
      | sector lo hi =>
        have hlo := hbd1 lo (by simp)
        have hhi := hbd1 hi (by simp)
        have hts : ∃ u w, lo.eval (Fin.init (Fin.init s)) = some u ∧
            hi.eval (Fin.init (Fin.init s)) = some w ∧ u < 0 ∧ 0 < w := by simpa using ht1
        obtain ⟨u, w, hu, hw, hlt1, hlt2⟩ := hts
        rcases hroot1 lo hlo u hu with rfl | rfl
        · rcases hroot1 hi hhi w hw with rfl | rfl
          · linarith
          · rw [SymbolicInterval.eval_sector]
            exact ⟨-1 / 2, 3 / 4, hu, hw, by change (-1 / 2 : ℝ) < 1 / 2; norm_num,
              by change (1 / 2 : ℝ) < 3 / 4; norm_num⟩
        · linarith
    · rw [hI2_apx, hinit_half, SymbolicInterval.eval_upper]
      exact ⟨-1 / 2, hξS_ev (1 / 2), by change (-1 : ℝ) < -1 / 2; norm_num⟩
  -- Part 3: `(0, -1/4) ∈ cellLev.toSet \ cellApx.toSet`
  have hq2_in_lev : (![0, -1 / 4] : Fin 2 → ℝ) ∈ cellLev.toSet := by
    have hs_lev := (isSCCSolution_iff.mp
      (levelwiseSCC_correct boundaryStarSelector_isSound hlev_eq)).2.2.1
    rw [show cellLev = (SymbolicCell.nil.snoc I₁_lev).snoc I₂_lev from rfl,
      SymbolicCell.toSet_snoc] at hs_lev ⊢
    have hinit2 : Fin.init (![0, -1 / 4] : Fin 2 → ℝ) = Fin.init s := by
      ext m; fin_cases m; rfl
    refine ⟨?_, ?_⟩
    · rw [hinit2]; exact hs_lev.1
    · rw [hI2_lev, hinit2, SymbolicInterval.eval_upper]
      exact ⟨0, hξ1_ev, by change (-1 / 4 : ℝ) < 0; norm_num⟩
  have hq2_not_apx : (![0, -1 / 4] : Fin 2 → ℝ) ∉ cellApx.toSet := by
    intro hmem
    rw [show cellApx = (SymbolicCell.nil.snoc I₁_apx).snoc I₂_apx from rfl,
      SymbolicCell.toSet_snoc] at hmem
    have htop := hmem.2
    have hinit2 : Fin.init (![0, -1 / 4] : Fin 2 → ℝ) = ![0] := by ext m; fin_cases m; rfl
    rw [hI2_apx, hinit2, SymbolicInterval.eval_upper] at htop
    obtain ⟨v, hv, hlt⟩ := htop
    rw [hξS_ev 0, Option.some.injEq] at hv
    subst hv
    change (-1 / 4 : ℝ) < -1 / 2 at hlt
    norm_num at hlt
  exact ⟨cellLev, cellApx, hlev_eq, hapx_eq,
    fun hsub ↦ hnot_in_lev (hsub hhalf_in_apx),
    fun hsub ↦ hq2_not_apx (hsub hq2_in_lev)⟩

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses (`ex:levelwise`, `ex:apx`, Theorem 1,
`Dynamic` Criterion) -/

/-- **Examples 1–2 & Theorem 1 non-vacuity witness (`ex:levelwise`, `ex:apx`, `main.tex:499,
627, 663, 672`)**: on the concrete nonlinear 2D polynomial system
`P = {x₁² + x₂² - 1, 2x₂ - 3x₁³}` at `s = (0, -1/2)` with auxiliary polynomial `p_* = x₂ + 1/4`,
both `levelwiseSCC` and `apxSCC` succeed, satisfy `IsSCCSolution`, and the approximated cell is
strictly contained in `maximalSignInvariantCell P s`. -/
theorem example_apxSCC_strict_underapprox :
    let P : Finset (Poly 2) := {exPolyCircle, exPolyCubic}
    let s : Fin 2 → ℝ := ![0, -1 / 2]
    let oracle : ApxOracle := {
      criteria := fun {j} _ _ ↦ decide (j = 1)
      polys := fun {j} _ _ ↦
        if h : j + 1 = 2 then h ▸ ({linearPoly (-1 / 4)} : Finset (Poly 2)) else ∅ }
    ∃ (cellLev cellApx : SymbolicCell 2),
      levelwiseSCC boundaryStarSelector P s = some cellLev ∧
      apxSCC boundaryStarSelector oracle P s = some cellApx ∧
      IsSCCSolution P s cellLev.toSet ∧
      IsSCCSolution P s cellApx.toSet ∧
      cellApx.toSet ⊂ maximalSignInvariantCell P s := by
  classical
  intro P s oracle
  have hs_init : Fin.init s = ![0] := by ext m; fin_cases m; rfl
  have hP_top : topPolys P = P := by
    ext p
    simp only [mem_topPolys_iff, and_iff_left_iff_imp, P, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl)
    · rw [isTopLevel_iff, exPolyCircle_degInLast]; omega
    · rw [isTopLevel_iff, exPolyCubic_degInLast]; omega
  have hP_null : ¬ ∃ p ∈ topPolys P, IsNullified p (Fin.init s) := by
    rw [hP_top, hs_init]
    rintro ⟨p, hp, hnull⟩
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    have h2 : (2 : ℝ) ∈ realRoots p ![0] := by rw [isNullified_iff.mp hnull]; trivial
    rcases hp with rfl | rfl
    · rw [exPolyCircle_realRoots_zero] at h2; norm_num at h2
    · rw [exPolyCubic_realRoots_zero] at h2; norm_num at h2
  let pStar : Poly 2 := linearPoly (-1 / 4)
  let P' : Finset (Poly 2) := P ∪ {pStar}
  have hP'_top : topPolys P' = P' := by
    ext p
    simp only [mem_topPolys_iff, and_iff_left_iff_imp, P', Finset.mem_union, Finset.mem_singleton]
    rintro (hp | rfl)
    · exact (mem_topPolys_iff.mp (hP_top.symm ▸ hp)).2
    · exact isTopLevel_linearPoly (-1 / 4)
  have hP'_null : ¬ ∃ p ∈ topPolys P', IsNullified p (Fin.init s) := by
    rw [hP'_top, hs_init]
    rintro ⟨p, hp, hnull⟩
    rcases Finset.mem_union.mp hp with hpP | hpS
    · exact hP_null ⟨p, by rw [hP_top]; exact hpP, by rw [hs_init]; exact hnull⟩
    · rw [Finset.mem_singleton.mp hpS] at hnull
      exact not_isNullified_linearPoly (-1 / 4) ![0] hnull
  have hlev_some : ∃ cellLev, levelwiseSCC boundaryStarSelector P s = some cellLev := by
    rw [levelwiseSCC_succ_of_not_nullified boundaryStarSelector P s hP_null]
    dsimp only
    rw [levelwiseSCC_one_eq_some]
    exact ⟨_, rfl⟩
  obtain ⟨cellLev, hlev⟩ := hlev_some
  have hapx_some : ∃ cellApx, apxSCC boundaryStarSelector oracle P s = some cellApx := by
    rw [apxSCC_succ_of_not_nullified boundaryStarSelector oracle P s hP_null]
    dsimp only
    have hcrit : oracle.criteria (topPolys P) s = true := by simp [oracle]
    have hpol : oracle.polys (topPolys P) s = {pStar} := by simp [oracle, pStar]
    simp only [hcrit, ↓reduceIte, hpol]
    have hP'_null' : ¬ ∃ p ∈ topPolys (P ∪ {pStar}), IsNullified p (Fin.init s) := hP'_null
    simp only [hP'_null', ↓reduceIte]
    set P_next := lowerPolys (P ∪ {pStar}) ∪ levelwiseProjection boundaryStarSelector
      (topPolys (P ∪ {pStar})) (Fin.init s)
      (selectInterval (squarefreeBasis (topPolys (P ∪ {pStar}))) s)
    have hnf : apxCriteriaFired boundaryStarSelector oracle P_next (Fin.init s) = false := by
      by_cases hn : ∃ p ∈ topPolys P_next, IsNullified p (Fin.init (Fin.init s))
      · exact apxCriteriaFired_succ_of_nullified boundaryStarSelector oracle P_next _ hn
      · rw [apxCriteriaFired_succ_of_not_nullified boundaryStarSelector oracle P_next _ hn]
        dsimp only
        have hc0 : oracle.criteria (topPolys P_next) (Fin.init s) = false := by simp [oracle]
        simp only [hc0, Bool.false_eq_true, ↓reduceIte, Finset.union_empty, hn, Bool.false_or,
          apxCriteriaFired_zero]
    rw [apxSCC_eq_levelwiseSCC_of_not_fired boundaryStarSelector oracle hnf,
      levelwiseSCC_one_eq_some]
    exact ⟨_, rfl⟩
  obtain ⟨cellApx, hapx⟩ := hapx_some
  -- `pStar ∈ apxAddedPolys`, `pStar(0, -1/2) ≠ 0`, `pStar(0, -1/4) = 0`, and `(0, -1/4) ∈ S_max`
  have hpStar_added : pStar ∈ apxAddedPolys boundaryStarSelector oracle P s := by
    have hcrit : oracle.criteria (topPolys P) s = true := by simp [oracle]
    have hsub := subset_apxAddedPolys_of_criteria boundaryStarSelector oracle hP_null hcrit
    exact hsub (by simp [oracle, pStar])
  have hpStar_s : evalReal pStar s ≠ 0 := by
    rw [evalReal_linearPoly]
    simp only [s, show Fin.last 1 = (1 : Fin 2) from rfl, Matrix.cons_val_one]
    norm_num
  have hpStar_r : evalReal pStar (![0, -1 / 4] : Fin 2 → ℝ) = 0 := by
    rw [evalReal_linearPoly]
    simp only [show Fin.last 1 = (1 : Fin 2) from rfl, Matrix.cons_val_one]
    norm_num
  have hr_in_smax : (![0, -1 / 4] : Fin 2 → ℝ) ∈ maximalSignInvariantCell P s := by
    let seg : Set (Fin 2 → ℝ) := (fun t : ℝ ↦ (![0, t] : Fin 2 → ℝ)) '' Set.Icc (-1 / 2) (-1 / 4)
    have hcont : Continuous (fun t : ℝ ↦ (![0, t] : Fin 2 → ℝ)) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_id
    have hconn : IsConnected seg :=
      (isConnected_Icc (by norm_num : (-1 / 2 : ℝ) ≤ -1 / 4)).image _ hcont.continuousOn
    have hs_seg : s ∈ seg := ⟨-1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩
    have hr_seg : (![0, -1 / 4] : Fin 2 → ℝ) ∈ seg := ⟨-1 / 4, ⟨by norm_num, le_rfl⟩, rfl⟩
    have hsign : IsSignInvariantSet P seg := by
      rw [isSignInvariantSet_iff]
      intro p hp
      rw [isSignInvariantOn_iff, TauCeti.signInvariant_def]
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · have h1 : evalReal exPolyCircle ![0, t₁] < 0 := by
          rw [evalReal_exPolyCircle]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [ht₁.1, ht₁.2]
        have h2 : evalReal exPolyCircle ![0, t₂] < 0 := by
          rw [evalReal_exPolyCircle]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [ht₂.1, ht₂.2]
        rw [sign_neg h1, sign_neg h2]
      · have h1 : evalReal exPolyCubic ![0, t₁] < 0 := by
          rw [evalReal_exPolyCubic]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith [ht₁.2]
        have h2 : evalReal exPolyCubic ![0, t₂] < 0 := by
          rw [evalReal_exPolyCubic]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith [ht₂.2]
        rw [sign_neg h1, sign_neg h2]
    exact subset_maximalSignInvariantCell hconn hs_seg hsign hr_seg
  exact ⟨cellLev, cellApx, hlev, hapx,
    levelwiseSCC_correct boundaryStarSelector_isSound hlev,
    apxSCC_correct boundaryStarSelector_isSound oracle hapx,
    apxSCC_ssubset_maximalSignInvariantCell boundaryStarSelector_isSound oracle hapx
      hpStar_added hpStar_s hr_in_smax hpStar_r⟩

/-- **Joint non-vacuity witness for `terminates_of_dynamicLinearCriteria` and the paper's `Dynamic`
criterion (`c = 1/5, d = 3`, `main.tex:978`)**: in dimension `1`, with `fb =
levelwiseFiniteBasisBackendOne boundaryStarSelector boundaryStarSelector_isSound` and initial
quadratic clause `F₀ = { {x₁² - 1 ≥ 0} }`, EVERY valid `NLSATRun` using the `Dynamic` linear
criterion terminates (and a concrete valid run exists). -/
theorem example_dynamicLinear_terminates :
    let F₀ : Finset (NLSATClause 1) :=
      { ({NLSATLiteral.poly ⟨MvPolynomial.X 0 ^ 2 - 1, .ge⟩} : NLSATClause 1) }
    let fb := levelwiseFiniteBasisBackendOne boundaryStarSelector boundaryStarSelector_isSound
    let oracle : StatefulApxOracle := fun k ↦ {
      criteria := fun {_} P _ ↦
        decide (∃ p ∈ P, (1 / 5 : ℚ) * (k : ℚ) + 3 ≤ (degInLast p : ℚ))
      polys := fun {j} _ _ ↦ {linearPoly (j := j) 0} }
    (∃ run : NLSATRun boundaryStarSelector fb oracle F₀, run.Terminates) ∧
    (∀ run : NLSATRun boundaryStarSelector fb oracle F₀, run.Terminates) := by
  classical
  intro F₀ fb oracle
  have hfb_deg : ∀ {i : ℕ} (hi : i ≤ 1) (P : Finset (Poly i)) (s : Fin i → ℝ),
      (∀ p ∈ P, RespectsLevelDegreeAt 2 1 1 p) →
      ∀ l ∈ cellNegationLiterals hi (fb.explain hi P s), RespectsLevelDegreeAt 2 1 1 l.polyOf := by
    intro i hi P s hP l hl
    match i, hi, P, s, hP, l, hl with
    | 0, hi, P, s, _, l, hl =>
      have heq : fb.explain hi P s = SymbolicCell.nil :=
        isLevelwiseExtension_iff.mp
          (isLevelwiseExtension_backendOne boundaryStarSelector boundaryStarSelector_isSound)
          hi P s SymbolicCell.nil (levelwiseSCC_zero boundaryStarSelector P s)
      rw [heq] at hl
      simp at hl
    | 1, hi, P, s, hP, l, hl =>
      have hres := levelwiseSCC_one_eq_some boundaryStarSelector P s
      have heq : fb.explain hi P s =
          SymbolicCell.nil.snoc (selectInterval (squarefreeBasis (topPolys P)) s) :=
        isLevelwiseExtension_iff.mp
          (isLevelwiseExtension_backendOne boundaryStarSelector boundaryStarSelector_isSound)
          hi P s _ hres
      rw [heq] at hl
      let noopOracle : ApxOracle := { criteria := fun _ _ ↦ false, polys := fun _ _ ↦ ∅ }
      have hapx : apxSCC boundaryStarSelector noopOracle P s =
          some (SymbolicCell.nil.snoc (selectInterval (squarefreeBasis (topPolys P)) s)) := by
        have hnf : apxCriteriaFired boundaryStarSelector noopOracle P s = false := by
          by_cases hn : ∃ p ∈ topPolys P, IsNullified p (Fin.init s)
          · exact apxCriteriaFired_succ_of_nullified _ _ _ _ hn
          · rw [apxCriteriaFired_succ_of_not_nullified _ _ _ _ hn]
            simp [noopOracle, hn]
        rw [apxSCC_eq_levelwiseSCC_of_not_fired _ _ hnf, hres]
      exact respectsLevelDegreeAt_apxSCC (D₀ := 2) (M := 1) (n := 1)
        boundaryStarSelector_isSound (oracle := noopOracle)
        (fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)) hi hP hapx l hl
  have hF₀ : ∀ p ∈ clausePolys F₀, ∀ m : Fin 1, p.degreeOf m ≤ 2 := by
    intro p hp m
    obtain ⟨C, hC, l, hl, rfl⟩ := mem_clausePolys_iff.mp hp
    simp only [F₀, Finset.mem_singleton] at hC
    subst hC
    simp only [Finset.mem_singleton] at hl
    subst hl
    rw [NLSATLiteral.polyOf_poly, sub_eq_add_neg]
    refine (MvPolynomial.degreeOf_add_le m _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_pow_le m _ _).trans ?_
      rw [MvPolynomial.degreeOf_X]
      split_ifs <;> omega
    · rw [show (-1 : Poly 1) = MvPolynomial.C (-1 : ℚ) by simp, MvPolynomial.degreeOf_C]
      exact Nat.zero_le 2
  have hall : ∀ run : NLSATRun boundaryStarSelector fb oracle F₀, run.Terminates := fun run ↦
    terminates_of_dynamicLinearCriteria (D₀ := 2) (M := 1)
      boundaryStarSelector_isSound
      (isLevelwiseExtension_backendOne boundaryStarSelector boundaryStarSelector_isSound)
      hfb_deg (c := 1 / 5) (d := 3) (by norm_num)
      (fun k j P s hc ↦ by simpa [oracle] using hc)
      (fun k j P s q hq m ↦ by
        simp only [oracle, Finset.mem_singleton] at hq
        subst hq
        exact degreeOf_linearPoly_le 0 m)
      hF₀ run
  let st0 : NLSATState 1 := { halted := false, clauses := F₀, nCells := 0, trailSize := 0 }
  let stHalt : NLSATState 1 := { st0 with halted := true }
  let run0 : NLSATRun boundaryStarSelector fb oracle F₀ := {
    state := fun t ↦ if t = 0 then st0 else stHalt
    firedAt := fun _ ↦ false
    init := rfl
    init_wellIndexed := fun C hC l hl ↦ by
      simp only [F₀, Finset.mem_singleton] at hC
      subst hC
      simp only [Finset.mem_singleton] at hl
      subst hl
      exact NLSATLiteral.wellIndexed_poly _
    step := fun t ↦ by
      cases t with
      | zero => exact NLSATStep.halt st0 rfl
      | succ k => exact NLSATStep.stutter stHalt rfl }
  exact ⟨⟨run0, hall run0⟩, hall⟩

end Papers.arxiv_2512_14269
