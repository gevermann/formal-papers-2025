module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Rana, Sriparna Bandopadhyay,
   "Irreducible Combinatorially Symmetric Sign Patterns Requiring a Unique Inertia",
   arXiv:2508.21509, https://arxiv.org/abs/2508.21509. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/
public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2508_21509.GraphDefs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
/-!
# Spectral Symmetry, Principal-Minor Cycle Expansion, Perturbation, and Cycle Blocks
Spectral symmetry, characteristic-polynomial cycle expansion, eigenvalue-continuity perturbation
lemmas, weighted block-cycle matrix constructions, and inertia/consistency criteria for
`arXiv:2508.21509` (Section 1 L248–279, `lem1`/`xlem1` L306–319, `l1` L328–330, `xnl1` L411–420,
`th4` L616–618, `lem2` L621–626, and `xnl2` L1160–1176). Source discrepancies: none. -/
public section
namespace Papers.arxiv_2508_21509
open Matrix Polynomial Filter Topology
/-! ### 1. Characteristic Polynomial Cycle Expansion via `Matrix.principalMinorSum` -/
section CycleExpansion
variable {ι : Type*}
private lemma signType_coe_mul (a b : SignType) : ((a * b : SignType) : ℝ) = (a : ℝ) * (b : ℝ) := by
  rcases SignType.trichotomy a with rfl | rfl | rfl <;>
    rcases SignType.trichotomy b with rfl | rfl | rfl <;> simp
private lemma signType_coe_prod {α : Type*} (s : Finset α) (f : α → SignType) :
    ((∏ x ∈ s, f x : SignType) : ℝ) = ∏ x ∈ s, (f x : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.prod_insert has, Finset.prod_insert has, signType_coe_mul, ih]
private lemma sign_units_int_coe (u : ℤˣ) :
    ((SignType.sign (u : ℤ) : SignType) : ℝ) = ((u : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
private lemma sign_pos_mul_coe {c : ℝ} (hc : 0 < c) (s : SignType) :
    SignType.sign (c * (s : ℝ)) = s := by
  rcases SignType.trichotomy s with rfl | rfl | rfl
  · rw [SignType.coe_neg_one, mul_neg_one]; exact sign_neg (neg_lt_zero.2 hc)
  · simp
  · rw [SignType.coe_one, mul_one]; exact sign_pos hc
/-- The maximum composite cycle length of `P` is at most `Fintype.card ι`. -/
theorem maxCompositeCycleLen_le_card [Fintype ι] (P : Matrix ι ι SignType) :
    maxCompositeCycleLen P ≤ Fintype.card ι := by
  obtain ⟨S, -, -, hcard⟩ := exists_maxCompositeCycle P; rw [← hcard]; exact Finset.card_le_univ S
/-- Expansion of `A.principalMinorSum k` over composite cycles `(S, σ)` of length `k` in `D(P)`. -/
theorem principalMinorSum_eq_sum_compositeCycles [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType}
    [∀ (S : Finset ι) (σ : Equiv.Perm S), Decidable (IsCompositeCycle P S σ)]
    {A : Matrix ι ι ℝ} (hA : A ∈ qualitativeClass P) (k : ℕ) :
    A.principalMinorSum k = ∑ S ∈ Finset.univ.powersetCard k, ∑ σ : Equiv.Perm S,
      if IsCompositeCycle P S σ then
        (compositeCycleSign P S σ : ℝ) * ∏ x : S, |A x.1 (σ x).1| else 0 := by
  rw [Matrix.principalMinorSum_def]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Matrix.principalMinor_def, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
  by_cases hcyc : IsCompositeCycle P S σ
  · simp only [hcyc, ↓reduceIte]
    rw [compositeCycleSign_def, signType_coe_mul, sign_units_int_coe, signType_coe_prod,
      Units.smul_def, zsmul_eq_mul, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun x _ ↦ entry_eq_sign_mul_abs hA x.1 (σ x).1
  · simp only [hcyc, ↓reduceIte]; rw [isCompositeCycle_iff] at hcyc; push Not at hcyc
    obtain ⟨x₀, hx₀⟩ := hcyc; rw [Finset.prod_eq_zero (Finset.mem_univ x₀)
      ((eq_zero_iff_of_mem_qualitativeClass hA x₀.1 (σ x₀).1).2 hx₀), smul_zero]
/-- All order-`k` principal minor sums vanish above the maximum composite cycle length. -/
theorem principalMinorSum_eq_zero_of_gt_maxCompositeCycleLen [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} {A : Matrix ι ι ℝ} (hA : A ∈ qualitativeClass P)
    {k : ℕ} (hk : maxCompositeCycleLen P < k) : A.principalMinorSum k = 0 := by
  classical
  rw [principalMinorSum_eq_sum_compositeCycles hA k]
  refine Finset.sum_eq_zero fun S hS ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
  have hnot : ¬ IsCompositeCycle P S σ := fun hcyc ↦ by
    have := card_le_maxCompositeCycleLen hcyc; have := (Finset.mem_powersetCard.1 hS).2; omega
  simp only [hnot, ↓reduceIte]
/-- Every `A ∈ Q(P)` has at least `Fintype.card ι - maxCompositeCycleLen P` zero eigenvalues. -/
theorem eigZeroCount_ge_sub_maxCompositeCycleLen [Fintype ι] {P : Matrix ι ι SignType}
    {A : Matrix ι ι ℝ} (hA : A ∈ qualitativeClass P) :
    Fintype.card ι - maxCompositeCycleLen P ≤ eigZeroCount A := by
  classical
  rw [eigZeroCount_def, complexEigs_def, Polynomial.count_roots,
    Polynomial.le_rootMultiplicity_iff ((Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)).ne_zero,
    map_zero, sub_zero, Polynomial.X_pow_dvd_iff]
  intro d hd; rw [Polynomial.coeff_map]
  have hsub : Fintype.card ι - (Fintype.card ι - d) = d := by omega
  rw [← hsub, Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum A (Nat.sub_le _ _),
    principalMinorSum_eq_zero_of_gt_maxCompositeCycleLen hA (by omega), mul_zero, map_zero]
private lemma complexEigs_filter_ne_zero_prod [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} {A : Matrix ι ι ℝ} (hA : A ∈ qualitativeClass P)
    (hne : A.principalMinorSum (maxCompositeCycleLen P) ≠ 0) :
    (((complexEigs A).filter (· ≠ 0)).prod : ℂ) =
      (A.principalMinorSum (maxCompositeCycleLen P) : ℂ) := by
  classical
  set n := Fintype.card ι; set m := maxCompositeCycleLen P
  have hm_le : m ≤ n := maxCompositeCycleLen_le_card P
  set p : ℂ[X] := A.charpoly.map (algebraMap ℝ ℂ)
  have hpm : p.Monic := (Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)
  have hp_split : p = (p.roots.map fun z ↦ X - C z).prod := by
    simpa [hpm.leadingCoeff] using Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits p)
  have hsplit : p.roots = p.roots.filter (· = 0) + p.roots.filter (· ≠ 0) :=
    (Multiset.filter_add_not (· = 0) p.roots).symm
  have hz_card : (p.roots.filter (· = 0)).card = n - m := by
    refine le_antisymm ?_ (by
      have h1 := eigZeroCount_ge_sub_maxCompositeCycleLen hA
      rw [eigZeroCount_def, complexEigs_def, Multiset.count_eq_card_filter_eq] at h1
      simpa only [eq_comm] using h1)
    by_contra hlt; push Not at hlt; have hdvd : X ^ (n - m + 1) ∣ p := by
      simpa using (Polynomial.le_rootMultiplicity_iff hpm.ne_zero).1 (show n - m + 1 ≤
        p.rootMultiplicity 0 by
          rw [← Polynomial.count_roots, Multiset.count_eq_card_filter_eq]
          simpa only [eq_comm] using Nat.succ_le_of_lt hlt)
    have hc := (Polynomial.X_pow_dvd_iff.1 hdvd) (n - m) (Nat.lt_succ_self _)
    rw [Polynomial.coeff_map,
      Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum A hm_le] at hc
    exact hne (by simpa using hc)
  have hnz_card : (p.roots.filter (· ≠ 0)).card = m := by
    have htot := congrArg Multiset.card hsplit
    have hcp : p.roots.card = n := by rw [← complexEigs_def A]; exact card_complexEigs A
    rw [Multiset.card_add, hz_card] at htot; omega
  have hp_eq : p = X ^ (n - m) * ((p.roots.filter (· ≠ 0)).map fun z ↦ X - C z).prod := by
    conv_lhs => rw [hp_split, hsplit, Multiset.map_add, Multiset.prod_add]
    congr 1
    rw [show (p.roots.filter (· = 0)).map (fun z : ℂ ↦ X - C z) = Multiset.replicate (n - m) X by
      rw [← hz_card]; refine Multiset.eq_replicate.2 ⟨by simp, fun q hq ↦ ?_⟩
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hq; simp [(Multiset.mem_filter.1 hz).2],
      Multiset.prod_replicate]
  have hc : p.coeff (n - m) = (-1 : ℂ) ^ m * (p.roots.filter (· ≠ 0)).prod := by
    conv_lhs => rw [hp_eq]
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.2 fun h ↦ absurd le_rfl h, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod, Multiset.map_map,
      show ((p.roots.filter (· ≠ 0)).map (Polynomial.eval 0 ∘ fun z : ℂ ↦ X - C z)) =
        (p.roots.filter (· ≠ 0)).map fun z : ℂ ↦ (-1 : ℂ) * z from
      Multiset.map_congr rfl fun _ _ ↦ by simp, Multiset.prod_map_mul, Multiset.map_const',
      Multiset.prod_replicate, hnz_card, Multiset.map_id']
  rw [Polynomial.coeff_map,
    Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum A hm_le] at hc
  rw [complexEigs_def A]; exact (mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1 : ℂ) ≠ 0))
    (by simpa [map_mul, map_pow] using hc)).symm
private lemma real_multiset_prod [DecidablePred fun z : ℂ ↦ z.re < 0] (t : Multiset ℂ)
    (ht : ∀ z ∈ t, z.im = 0 ∧ z ≠ 0) :
    ∃ P : ℝ, 0 < P ∧ t.prod = (((-1 : ℝ) ^ (t.countP fun z : ℂ ↦ z.re < 0) * P : ℝ) : ℂ) := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | cons z t ih =>
    obtain ⟨him, hz0⟩ := ht z (Multiset.mem_cons_self _ _)
    obtain ⟨P, hP, hprod⟩ := ih fun w hw ↦ ht w (Multiset.mem_cons_of_mem hw)
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rcases lt_or_gt_of_ne (fun h ↦ hz0 (Complex.ext h him) : z.re ≠ 0) with hneg | hpos
    · refine ⟨-z.re * P, mul_pos (neg_pos.2 hneg) hP, ?_⟩
      rw [Multiset.prod_cons, Multiset.countP_cons, ite_eq_left_iff.2 fun h ↦ absurd hneg h, hprod]
      conv_lhs => rw [hz_eq]
      push_cast; rw [pow_succ]; ring
    · refine ⟨z.re * P, mul_pos hpos hP, ?_⟩
      rw [Multiset.prod_cons, Multiset.countP_cons,
        ite_eq_right_iff.2 fun h ↦ absurd h (not_lt_of_gt hpos), add_zero, hprod]
      conv_lhs => rw [hz_eq]
      push_cast; ring
/-- If the top principal minor sum `A.principalMinorSum (maxCompositeCycleLen P)` is nonzero, its
sign equals `1` when `eigNegCount A` is even and `-1` when `eigNegCount A` is odd. -/
theorem sign_principalMinorSum_max_eq_of_ne_zero [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} {A : Matrix ι ι ℝ} (hA : A ∈ qualitativeClass P)
    (hne : A.principalMinorSum (maxCompositeCycleLen P) ≠ 0) :
    SignType.sign (A.principalMinorSum (maxCompositeCycleLen P)) =
      if Even (eigNegCount A) then 1 else -1 := by
  classical
  set s := (complexEigs A).filter (· ≠ 0); set s_real := s.filter fun z : ℂ ↦ z.im = 0
  set s_nr := s.filter fun z : ℂ ↦ z.im ≠ 0; set s_pos := s.filter fun z : ℂ ↦ 0 < z.im
  have hconj : ∀ z, s.count (starRingEnd ℂ z) = s.count z := fun z ↦ by
    simp only [s, Multiset.count_filter, _root_.map_ne_zero, count_conj_complexEigs A]
  have hs_split : s = s_real + s_nr := (Multiset.filter_add_not (fun z : ℂ ↦ z.im = 0) s).symm
  have hs_nr : s_nr = s_pos + s_pos.map (starRingEnd ℂ) := Multiset.ext.2 fun w ↦ by
    have hcm : (s_pos.map (starRingEnd ℂ)).count w = s_pos.count (starRingEnd ℂ w) := by
      conv_lhs => rw [← Complex.conj_conj w]
      exact Multiset.count_map_eq_count' (starRingEnd ℂ) s_pos
        (Function.Involutive.injective Complex.conj_conj) (starRingEnd ℂ w)
    rw [Multiset.count_add, hcm]
    simp only [s_nr, s_pos, Multiset.count_filter, Complex.conj_im, Left.neg_pos_iff, hconj w]
    rcases lt_trichotomy w.im 0 with h | h | h
    · simp [ne_of_lt h, h, not_lt_of_gt h]
    · simp [h]
    · simp [ne_of_gt h, h, not_lt_of_gt h]
  obtain ⟨P₁, hP₁, hprod₁⟩ := real_multiset_prod s_real fun z hz ↦
    ⟨(Multiset.mem_filter.1 hz).2, (Multiset.mem_filter.1 (Multiset.mem_filter.1 hz).1).2⟩
  have hnr_pos : 0 < Complex.normSq s_pos.prod := Complex.normSq_pos.2
    (Multiset.prod_ne_zero fun h ↦ (Multiset.mem_filter.1 (Multiset.mem_filter.1 h).1).2 rfl)
  have hval : A.principalMinorSum (maxCompositeCycleLen P) =
      (-1 : ℝ) ^ (s_real.countP fun z : ℂ ↦ z.re < 0) * (P₁ * Complex.normSq s_pos.prod) :=
    Complex.ofReal_injective (by
      rw [← complexEigs_filter_ne_zero_prod hA hne]; change s.prod = _
      rw [hs_split, Multiset.prod_add, hprod₁, hs_nr, Multiset.prod_add,
        ← map_multiset_prod (starRingEnd ℂ), Complex.mul_conj]; push_cast; ring)
  have hneg_eq : eigNegCount A = (s_real.countP fun z : ℂ ↦ z.re < 0) +
      ((s_pos.countP fun z : ℂ ↦ z.re < 0) + (s_pos.countP fun z : ℂ ↦ z.re < 0)) := by
    have hfilt : s.filter (·.re < 0) = (complexEigs A).filter (·.re < 0) := by
      rw [Multiset.filter_filter]
      exact Multiset.filter_congr fun z _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hz0 ↦ by simp [hz0] at h⟩⟩
    rw [eigNegCount_def, Multiset.countP_eq_card_filter, ← hfilt, ← Multiset.countP_eq_card_filter,
      hs_split, Multiset.countP_add, hs_nr, Multiset.countP_add, Multiset.countP_map]
    congr 2; rw [Multiset.countP_eq_card_filter]; simp only [Complex.conj_re]
  have hpar : Even (eigNegCount A) ↔ Even (s_real.countP fun z : ℂ ↦ z.re < 0) := by
    rw [hneg_eq, Nat.even_add]
    have h2 : Even ((s_pos.countP fun z : ℂ ↦ z.re < 0) + (s_pos.countP fun z : ℂ ↦ z.re < 0)) :=
      ⟨_, rfl⟩; simp [h2]
  rw [hval]; by_cases hev : Even (eigNegCount A)
  · simp only [hev, ↓reduceIte]
    rw [(hpar.1 hev).neg_one_pow, one_mul, sign_pos (mul_pos hP₁ hnr_pos)]
  · simp only [hev, ↓reduceIte]
    rw [(Nat.not_even_iff_odd.1 fun h ↦ hev (hpar.2 h)).neg_one_pow, neg_one_mul,
      sign_neg (neg_lt_zero.2 (mul_pos hP₁ hnr_pos))]
end CycleExpansion
/-! ### 2. Even/Odd Polynomials and `-z`-Symmetry (Lemma `lem1` & Corollary `xlem1`) -/
section NegSymmetry
variable {ι : Type*}
private lemma coeff_comp_neg_X (p : ℂ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : ℂ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' generalizing k with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial, neg_pow,
      show (-1 : ℂ[X]) ^ n = C ((-1 : ℂ) ^ n) by simp, ← mul_assoc, ← C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h <;> simp [h, mul_comm]
private lemma rootMultiplicity_comp_neg_X (p : ℂ[X]) (z : ℂ) :
    (p.comp (-X)).rootMultiplicity (-z) = p.rootMultiplicity z := by
  by_cases hp : p = 0; · subst hp; simp
  have hinvol : ∀ q : ℂ[X], (q.comp (-X)).comp (-X) = q := fun q ↦ by
    rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]
  have hle : ∀ q : ℂ[X], q ≠ 0 → ∀ w : ℂ,
      q.rootMultiplicity w ≤ (q.comp (-X)).rootMultiplicity (-w) := fun q hq w ↦ by
    rw [Polynomial.le_rootMultiplicity_iff fun h ↦ hq (by rw [← hinvol q, h, Polynomial.zero_comp])]
    obtain ⟨r, hr⟩ := Polynomial.pow_rootMultiplicity_dvd q w
    refine ⟨C ((-1 : ℂ) ^ q.rootMultiplicity w) * r.comp (-X), ?_⟩
    have hcomp := congrArg (fun f : ℂ[X] ↦ f.comp (-X)) hr
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp, show (-X - C w : ℂ[X]) = -(X - C (-w)) by
        simp [map_neg, sub_eq_add_neg, add_comm], neg_pow,
      show (-1 : ℂ[X]) ^ q.rootMultiplicity w = C ((-1 : ℂ) ^ q.rootMultiplicity w) by simp]
      at hcomp
    rw [hcomp]; ring
  refine le_antisymm ?_ (hle p hp z)
  have h2 := hle (p.comp (-X)) (fun h ↦ hp (by rw [← hinvol p, h, Polynomial.zero_comp])) (-z)
  rwa [hinvol, neg_neg] at h2
/-- **Lemma `lem1`**: Even-degree polynomials with only even powers have `-z`-symmetric roots. -/
theorem even_poly_rootMultiplicity_neg {f : ℝ[X]} (heven : Even f.natDegree)
    (hcoeff : ∀ k, Odd k → f.coeff k = 0) (z : ℂ) :
    (f.map (algebraMap ℝ ℂ)).rootMultiplicity (-z) =
      (f.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
  rcases heven with ⟨d, hd⟩
  have hcomp : (f.map (algebraMap ℝ ℂ)).comp (-X) = f.map (algebraMap ℝ ℂ) := by
    ext k; rw [coeff_comp_neg_X, Polynomial.coeff_map]; by_cases hk : k ≤ d + d
    · rcases Nat.even_or_odd k with he | ho
      · rw [he.neg_one_pow, one_mul]
      · rw [hcoeff k ho, map_zero, mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, mul_zero]
  conv_lhs => rw [← hcomp]; exact rootMultiplicity_comp_neg_X (f.map (algebraMap ℝ ℂ)) z
/-- **Corollary `xlem1`**: Odd-degree polynomials with only odd powers have `-z`-symmetric roots.
-/
theorem odd_poly_rootMultiplicity_neg {f : ℝ[X]} (hodd : Odd f.natDegree)
    (hcoeff : ∀ k, Even k → f.coeff k = 0) (z : ℂ) :
    (f.map (algebraMap ℝ ℂ)).rootMultiplicity (-z) =
      (f.map (algebraMap ℝ ℂ)).rootMultiplicity z := by
  have hf0 : f ≠ 0 := by intro h; subst h; simp at hodd
  set g : ℝ[X] := f.divX
  have hfg : f = X * g := by
    have h := Polynomial.X_mul_divX_add f; rw [hcoeff 0 ⟨0, rfl⟩, map_zero, add_zero] at h
    exact h.symm
  have hg0 : g ≠ 0 := fun h ↦ hf0 (by rw [hfg, h, mul_zero])
  have hg_even : Even g.natDegree := by
    have hdeg := Polynomial.natDegree_X_mul hg0; rw [← hfg] at hdeg
    rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have hmul_ne : (X : ℂ[X]) * g.map (algebraMap ℝ ℂ) ≠ 0 := mul_ne_zero Polynomial.X_ne_zero
    (by rwa [ne_eq, Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective])
  rw [show f.map (algebraMap ℝ ℂ) = X * g.map (algebraMap ℝ ℂ) by
      rw [hfg, Polynomial.map_mul, Polynomial.map_X],
    Polynomial.rootMultiplicity_mul hmul_ne, Polynomial.rootMultiplicity_mul hmul_ne,
    even_poly_rootMultiplicity_neg hg_even (fun k hk ↦ by
      rw [Polynomial.coeff_divX]; exact hcoeff (k + 1) (hk.add_odd odd_one)) z]
  congr 1; by_cases hz : z = 0
  · subst hz; simp
  · rw [Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using neg_ne_zero.2 hz),
      Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hz)]
/-- If `D(P)` has only even cycles, every odd-codimension coefficient of `A.charpoly` vanishes. -/
theorem HasOnlyEvenCycles.charpoly_coeff_zero_of_odd [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} (hEven : HasOnlyEvenCycles P) {A : Matrix ι ι ℝ}
    (hA : A ∈ qualitativeClass P) {k : ℕ} (hk : k ≤ Fintype.card ι) (hodd : Odd k) :
    A.charpoly.coeff (Fintype.card ι - k) = 0 := by
  classical
  rw [Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum A hk,
    principalMinorSum_eq_sum_compositeCycles hA k,
    Finset.sum_eq_zero fun S hS ↦ Finset.sum_eq_zero fun σ _ ↦ by
      have hnot : ¬ IsCompositeCycle P S σ := fun hcyc ↦ by
        have hev := hasOnlyEvenCycles_iff.1 hEven S σ hcyc
        rw [(Finset.mem_powersetCard.1 hS).2] at hev; exact (Nat.not_even_iff_odd.2 hodd) hev
      simp only [hnot, ↓reduceIte], mul_zero]
/-- If `D(P)` has only even cycles, then `complexEigs A` is symmetric under `z ↦ -z`. -/
theorem HasOnlyEvenCycles.count_neg_complexEigs [Fintype ι] {P : Matrix ι ι SignType}
    (hEven : HasOnlyEvenCycles P) {A : Matrix ι ι ℝ} (hA : A ∈ qualitativeClass P) (z : ℂ) :
    (complexEigs A).count (-z) = (complexEigs A).count z := by
  classical
  rw [complexEigs_def, Polynomial.count_roots, Polynomial.count_roots]
  have hdeg : A.charpoly.natDegree = Fintype.card ι := Matrix.charpoly_natDegree_eq_dim A
  have hzero_of : ∀ j, (j ≤ Fintype.card ι → Odd (Fintype.card ι - j)) →
      A.charpoly.coeff j = 0 := fun j hj ↦ by
    by_cases hjle : j ≤ Fintype.card ι
    · have hsub : Fintype.card ι - (Fintype.card ι - j) = j := by omega
      rw [← hsub]; exact hEven.charpoly_coeff_zero_of_odd hA (Nat.sub_le _ _) (hj hjle)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rcases Nat.even_or_odd (Fintype.card ι) with hev | hodd
  · exact even_poly_rootMultiplicity_neg (hdeg ▸ hev) (fun j hj ↦ hzero_of j fun _ ↦ by
      rcases hev with ⟨a, ha⟩; rcases hj with ⟨b, hb⟩; exact ⟨a - b - 1, by omega⟩) z
  · exact odd_poly_rootMultiplicity_neg (hdeg ▸ hodd) (fun j hj ↦ hzero_of j fun _ ↦ by
      rcases hodd with ⟨a, ha⟩; rcases hj with ⟨b, hb⟩; exact ⟨a - b, by omega⟩) z
/-- Any real matrix whose spectrum is `-z`-symmetric satisfies `eigPosCount A = eigNegCount A`. -/
theorem eigPosCount_eq_eigNegCount_of_neg_symm [Fintype ι] {A : Matrix ι ι ℝ}
    (hsym : ∀ z, (complexEigs A).count (-z) = (complexEigs A).count z) :
    eigPosCount A = eigNegCount A := by
  classical
  rw [eigPosCount_def, eigNegCount_def, Multiset.countP_eq_card_filter,
    Multiset.countP_eq_card_filter]
  have hmap : ((complexEigs A).filter fun z : ℂ ↦ 0 < z.re).map (fun z : ℂ ↦ -z) =
      (complexEigs A).filter fun z : ℂ ↦ z.re < 0 := by
    ext z; conv_lhs => rw [← neg_neg z]
    rw [Multiset.count_map_eq_count' (fun w : ℂ ↦ -w) _ neg_injective (-z),
      Multiset.count_filter, Multiset.count_filter, hsym z]
    simp only [Complex.neg_re, Left.neg_pos_iff]
  rw [← hmap, Multiset.card_map]
end NegSymmetry
/-! ### 3. Continuity of Eigenvalues and Master Perturbation Lemmas -/
section Perturbation
variable {ι : Type*}
private lemma continuousAt_finset_sum' {α : Type*} {s : Finset α} {f : α → ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ x ∈ s, ContinuousAt (f x) t₀) : ContinuousAt (fun t ↦ ∑ x ∈ s, f x t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s has ih =>
    rw [show (fun t ↦ ∑ x ∈ insert a s, f x t) = fun t ↦ f a t + ∑ x ∈ s, f x t by
      ext t; exact Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
private lemma continuousAt_finset_prod' {α : Type*} {s : Finset α} {f : α → ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ x ∈ s, ContinuousAt (f x) t₀) : ContinuousAt (fun t ↦ ∏ x ∈ s, f x t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s has ih =>
    rw [show (fun t ↦ ∏ x ∈ insert a s, f x t) = fun t ↦ f a t * ∏ x ∈ s, f x t by
      ext t; exact Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
private lemma exists_pos_le_finset {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 < f x) : ∃ ε > 0, ∀ x ∈ s, ε ≤ f x := by
  by_cases hs : s.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := s.exists_min_image f hs; exact ⟨f x₀, hf x₀ hx₀, hmin⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs; exact ⟨1, zero_lt_one, by simp⟩
private lemma exists_sep_radius (s : Multiset ℂ) :
    ∃ ε > 0, ∀ z ∈ s, ∀ w ∈ s, z ≠ w → 2 * ε ≤ ‖z - w‖ := by
  classical
  obtain ⟨r, hr, hle⟩ := exists_pos_le_finset
    ((s.toFinset ×ˢ s.toFinset).filter fun p : ℂ × ℂ ↦ p.1 ≠ p.2) (fun p ↦ ‖p.1 - p.2‖)
    fun p hp ↦ norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_filter.1 hp).2)
  exact ⟨r / 2, half_pos hr, fun z hz w hw hzw ↦ by
    linarith [hle (z, w) (Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Multiset.mem_toFinset.2 hz, Multiset.mem_toFinset.2 hw⟩, hzw⟩)]⟩
private lemma multiset_rel_countP_le {α : Type*} {R : α → α → Prop} {s t : Multiset α}
    (h : s.Rel R t) {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ a ∈ s, ∀ b ∈ t, R a b → p a → q b) : s.countP p ≤ t.countP q := by
  induction h with
  | zero => simp
  | @cons a b s t hab _ ih =>
    simp only [Multiset.countP_cons]; have hsub := ih fun x hx y hy hxy hpx ↦
      hpq x (Multiset.mem_cons_of_mem hx) y (Multiset.mem_cons_of_mem hy) hxy hpx
    by_cases hpa : p a
    · simp [hpa, hpq a (Multiset.mem_cons_self _ _) b (Multiset.mem_cons_self _ _) hab hpa, hsub]
    · simp only [hpa, ↓reduceIte, add_zero]; split_ifs <;> omega
private lemma eq_of_countP_ball_eq_one_of_involution
    {s : Multiset ℂ} {τ : ℂ → ℂ} {z₀ w : ℂ} {ε : ℝ} [DecidablePred (· ∈ Metric.ball z₀ ε)]
    (hτ_fix : τ z₀ = z₀) (hτ_dist : ∀ u v, ‖τ u - τ v‖ = ‖u - v‖)
    (hτ_mem : ∀ u ∈ s, τ u ∈ s) (hcard : s.countP (· ∈ Metric.ball z₀ ε) = 1)
    (hw : w ∈ s) (hw_ball : w ∈ Metric.ball z₀ ε) : τ w = w := by
  have hτw_ball : τ w ∈ Metric.ball z₀ ε := by
    rw [Metric.mem_ball, dist_eq_norm, ← hτ_fix, hτ_dist]
    simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
  rw [Multiset.countP_eq_card_filter] at hcard; obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 hcard
  exact (Multiset.mem_singleton.1 (ha ▸ Multiset.mem_filter.2 ⟨hτ_mem w hw, hτw_ball⟩)).trans
    (Multiset.mem_singleton.1 (ha ▸ Multiset.mem_filter.2 ⟨hw, hw_ball⟩)).symm
private lemma sum_countP_disjoint_balls_le {s : Multiset ℂ} {S : Finset ℂ} {ε : ℝ}
    {p : ℂ → Prop} [DecidablePred p] [∀ z : ℂ, DecidablePred (· ∈ Metric.ball z ε)]
    (hdisj : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → Disjoint (Metric.ball z₁ ε) (Metric.ball z₂ ε))
    (himp : ∀ z ∈ S, ∀ w ∈ s, w ∈ Metric.ball z ε → p w) :
    ∑ z ∈ S, s.countP (· ∈ Metric.ball z ε) ≤ s.countP p := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons w t ih =>
    have ht := ih fun z hz u hu hball ↦ himp z hz u (Multiset.mem_cons_of_mem hu) hball
    simp only [Multiset.countP_cons, Finset.sum_add_distrib]; by_cases hpw : p w
    · have h1 : (∑ z ∈ S, if w ∈ Metric.ball z ε then 1 else 0) ≤ 1 := by
        by_cases hex : ∃ z₀ ∈ S, w ∈ Metric.ball z₀ ε
        · obtain ⟨z₀, hz₀, hwz₀⟩ := hex
          rw [Finset.sum_eq_single z₀ (fun z hz hne ↦ by
            simp [Set.disjoint_left.1 (hdisj z₀ hz₀ z hz hne.symm) hwz₀]) (fun h ↦ absurd hz₀ h)]
          simp [hwz₀]
        · push Not at hex
          rw [Finset.sum_eq_zero fun z hz ↦ by simp [hex z hz]]; exact Nat.zero_le 1
      simp only [hpw, ↓reduceIte]; omega
    · have h0 : (∑ z ∈ S, if w ∈ Metric.ball z ε then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun z hz ↦ by
          simp [show w ∉ Metric.ball z ε from fun hwz ↦
            hpw (himp z hz w (Multiset.mem_cons_self _ _) hwz)]
      rw [h0]; simp only [hpw, ↓reduceIte, add_zero]; omega
/-- Coefficients of the complexified characteristic polynomial vary continuously with `M t`. -/
theorem continuousAt_charpoly_map_coeff [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ} (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀) (k : ℕ) :
    ContinuousAt (fun t ↦ ((M t).charpoly.map (algebraMap ℝ ℂ)).coeff k) t₀ := by
  have hreal : ContinuousAt (fun t ↦ (M t).charpoly.coeff k) t₀ := by
    by_cases hk : k ≤ Fintype.card ι
    · let r := Fintype.card ι - k; have hsub : Fintype.card ι - r = k := by omega
      rw [show (fun t ↦ (M t).charpoly.coeff k) =
          fun t ↦ (-1 : ℝ) ^ r * ∑ S ∈ Finset.univ.powersetCard r, ∑ σ : Equiv.Perm S,
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ x : S, M t (σ x).1 x.1 by
        ext t; rw [← hsub, Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (M t)
          (Nat.sub_le _ _), Matrix.principalMinorSum_def]
        congr 1; refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Matrix.principalMinor_def, Matrix.det_apply]
        exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]]
      exact continuousAt_const.mul (continuousAt_finset_sum' fun S _ ↦
        continuousAt_finset_sum' fun σ _ ↦
          continuousAt_const.mul (continuousAt_finset_prod' fun x _ ↦ hM (σ x).1 x.1))
    · rw [show (fun t ↦ (M t).charpoly.coeff k) = fun _ ↦ (0 : ℝ) by
        ext t; exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Matrix.charpoly_natDegree_eq_dim]; omega)]
      exact continuousAt_const
  simpa only [Function.comp_def, Polynomial.coeff_map, Complex.coe_algebraMap] using
    (Complex.continuous_ofReal.continuousAt.comp hreal)
/-- Continuity of `complexEigs (M t)` as a `Multiset.Rel` matching at distance `< ε`. -/
theorem eventually_rel_complexEigs [Fintype ι] {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, (complexEigs (M t₀)).Rel (fun z w ↦ ‖z - w‖ < ε) (complexEigs (M t)) := by
  classical
  rw [complexEigs_def (M t₀)]; simp_rw [complexEigs_def]
  refine Polynomial.eventually_rel_roots_norm_sub_lt
    (F := fun t ↦ (M t).charpoly.map (algebraMap ℝ ℂ)) (d := Fintype.card ι)
    (fun i _ ↦ continuousAt_charpoly_map_coeff hM i) (Filter.Eventually.of_forall fun t ↦ ?_) hε
  rw [Polynomial.degree_eq_natDegree ((Matrix.charpoly_monic (M t)).map (algebraMap ℝ ℂ)).ne_zero,
    (Matrix.charpoly_monic (M t)).natDegree_map (algebraMap ℝ ℂ), Matrix.charpoly_natDegree_eq_dim]
private lemma eventually_countP_ball_complexEigs [Fintype ι] {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀) {ε : ℝ} (hε : 0 < ε)
    [∀ z : ℂ, DecidablePred (· ∈ Metric.ball z ε)]
    (hsep : ∀ z ∈ complexEigs (M t₀), ∀ w ∈ complexEigs (M t₀), z ≠ w → 2 * ε ≤ ‖z - w‖) :
    ∀ᶠ t in 𝓝 t₀, (∀ z ∈ complexEigs (M t₀),
        (complexEigs (M t)).countP (· ∈ Metric.ball z ε) = (complexEigs (M t₀)).count z) ∧
      ∀ w ∈ complexEigs (M t), ∃ z ∈ complexEigs (M t₀), ‖w - z‖ < ε := by
  classical
  filter_upwards [eventually_rel_complexEigs hM hε] with t hrel
  rw [complexEigs_def (M t₀), complexEigs_def (M t)] at hrel ⊢
  have hiff := (Polynomial.rel_roots_iff_countP_roots_mem_ball (by
    simpa [complexEigs_def] using hsep)).1 hrel
  refine ⟨fun z hz ↦ ?_, hiff.2⟩; rw [Polynomial.count_roots]; convert hiff.1 z hz
private lemma eventually_countP_ge_of_open_prop [Fintype ι] {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀) {p : ℂ → Prop} [DecidablePred p] (r : ℂ → ℝ)
    (hr_pos : ∀ z, p z → 0 < r z) (hr_imp : ∀ z w, p z → ‖z - w‖ < r z → p w) :
    ∀ᶠ t in 𝓝 t₀, (complexEigs (M t₀)).countP p ≤ (complexEigs (M t)).countP p := by
  classical
  obtain ⟨ε, hε, hle⟩ := exists_pos_le_finset ((complexEigs (M t₀)).toFinset.filter p) r
    fun z hz ↦ hr_pos z (Finset.mem_filter.1 hz).2
  filter_upwards [eventually_rel_complexEigs hM hε] with t hrel
  exact multiset_rel_countP_le hrel fun z hz w _ hdist hpz ↦
    hr_imp z w hpz (hdist.trans_le (hle z (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hz, hpz⟩)))
/-- Lower semicontinuity of `eigPosCount` along continuous real matrix families. -/
theorem eventually_eigPosCount_ge [Fintype ι] {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀) :
    ∀ᶠ t in 𝓝 t₀, eigPosCount (M t₀) ≤ eigPosCount (M t) := by
  simp_rw [eigPosCount_def]
  exact eventually_countP_ge_of_open_prop hM Complex.re (fun _ h ↦ h) fun z w _ hdist ↦ by
    have h1 : |z.re - w.re| ≤ ‖z - w‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w)
    linarith [(abs_lt.1 (h1.trans_lt hdist)).2]
/-- Lower semicontinuity of `eigNegCount` along continuous real matrix families. -/
theorem eventually_eigNegCount_ge [Fintype ι] {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀) :
    ∀ᶠ t in 𝓝 t₀, eigNegCount (M t₀) ≤ eigNegCount (M t) := by
  simp_rw [eigNegCount_def]
  exact eventually_countP_ge_of_open_prop hM (fun z ↦ -z.re) (fun _ h ↦ neg_pos.2 h)
    fun z w _ hdist ↦ by
      have h1 : |z.re - w.re| ≤ ‖z - w‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w)
      linarith [(abs_lt.1 (h1.trans_lt hdist)).1]
/-- Lower semicontinuity of `eigNonrealCount` along continuous real matrix families. -/
theorem eventually_eigNonrealCount_ge [Fintype ι] {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀) :
    ∀ᶠ t in 𝓝 t₀, eigNonrealCount (M t₀) ≤ eigNonrealCount (M t) := by
  simp_rw [eigNonrealCount_def]
  exact eventually_countP_ge_of_open_prop hM (fun z ↦ |z.im|) (fun _ h ↦ abs_pos.2 h)
    fun z w _ hdist hw0 ↦ by
      have h1 : |z.im - w.im| ≤ ‖z - w‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - w)
      have him := h1.trans_lt hdist; rw [hw0, sub_zero] at him; linarith
/-- Simplicity of all eigenvalues is an open property along continuous real matrix families. -/
theorem eventually_distinct_complexEigs [Fintype ι] {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ}
    (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀)
    (hdist : ∀ z : ℂ, (complexEigs (M t₀)).count z ≤ 1) :
    ∀ᶠ t in 𝓝 t₀, ∀ z : ℂ, (complexEigs (M t)).count z ≤ 1 := by
  classical
  obtain ⟨ε, hε, hsep⟩ := exists_sep_radius (complexEigs (M t₀))
  filter_upwards [eventually_countP_ball_complexEigs hM hε hsep] with t ⟨hball, hcov⟩ w
  by_cases hw : w ∈ complexEigs (M t)
  · obtain ⟨z, hz, hwz⟩ := hcov w hw
    have hle : (complexEigs (M t)).count w ≤ (complexEigs (M t)).countP (· ∈ Metric.ball z ε) := by
      rw [Multiset.count_eq_card_filter_eq, Multiset.countP_eq_card_filter]
      refine Multiset.card_le_card (Multiset.le_iff_count.2 fun u ↦ ?_)
      simp only [Multiset.count_filter]; split_ifs with h1 h2
      · exact le_rfl
      · subst h1; exact absurd (by simpa [Metric.mem_ball, dist_eq_norm] using hwz) h2
      · exact Nat.zero_le _
      · exact le_rfl
    have := hball z hz; have := hdist z; omega
  · rw [Multiset.count_eq_zero.2 hw]; exact Nat.zero_le 1
private lemma eventually_countP_ge_of_simple_fixed [Fintype ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 t₀)
    (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀)
    {S : Finset ℂ} {τ : ℂ → ℂ} {q : ℂ → Prop} [DecidablePred q]
    (hτ_dist : ∀ u v, ‖τ u - τ v‖ = ‖u - v‖) (hτ_fix : ∀ z ∈ S, τ z = z)
    (hS_cnt : ∀ z ∈ S, (complexEigs (M t₀)).count z = 1)
    (hτ_mem : ∀ᶠ t in l, ∀ u ∈ complexEigs (M t), τ u ∈ complexEigs (M t))
    (hball_q : ∃ ε₀ > 0, ∀ z ∈ S, ∀ w : ℂ, ‖w - z‖ < ε₀ → τ w = w → q w) :
    ∀ᶠ t in l, S.card ≤ (complexEigs (M t)).countP q := by
  classical
  obtain ⟨ε₁, hε₁, hsep₁⟩ := exists_sep_radius (complexEigs (M t₀))
  obtain ⟨ε₀, hε₀, hq⟩ := hball_q; set ε := min ε₁ ε₀
  have hsep : ∀ z ∈ complexEigs (M t₀), ∀ w ∈ complexEigs (M t₀), z ≠ w → 2 * ε ≤ ‖z - w‖ :=
    fun z hz w hw hne ↦ by linarith [hsep₁ z hz w hw hne, min_le_left ε₁ ε₀]
  filter_upwards [hl (eventually_countP_ball_complexEigs hM (lt_min hε₁ hε₀) hsep), hτ_mem] with
    t ⟨hball, _⟩ htτ
  have hsum_eq : ∑ z ∈ S, (complexEigs (M t)).countP (· ∈ Metric.ball z ε) = S.card := by
    rw [Finset.sum_congr rfl fun z hz ↦ by
      have hc := hS_cnt z hz; rw [hball z (Multiset.count_pos.1 (by omega)), hc]]; simp
  rw [← hsum_eq]
  refine sum_countP_disjoint_balls_le (fun z₁ hz₁ z₂ hz₂ hne ↦ ?_) (fun z hz w hw hw_ball ↦ ?_)
  · rw [Set.disjoint_left]; intro u hu₁ hu₂
    have h1 : ‖u - z₁‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hu₁
    have h2 : ‖u - z₂‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hu₂
    have htri := norm_sub_le_norm_sub_add_norm_sub z₁ u z₂; rw [norm_sub_rev z₁ u] at htri
    linarith [hsep z₁ (Multiset.count_pos.1 (by linarith [hS_cnt z₁ hz₁]))
      z₂ (Multiset.count_pos.1 (by linarith [hS_cnt z₂ hz₂])) hne]
  · have hc1 : (complexEigs (M t)).countP (· ∈ Metric.ball z ε) = 1 := by
      have hc := hS_cnt z hz; rw [hball z (Multiset.count_pos.1 (by omega)), hc]
    exact hq z hz w ((by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball : ‖w - z‖ < ε).trans_le
      (min_le_right ε₁ ε₀))
      (eq_of_countP_ball_eq_one_of_involution (hτ_fix z hz) hτ_dist htτ hc1 hw hw_ball)
private lemma card_toFinset_filter_eq_countP_of_le_one (s : Multiset ℂ) (p : ℂ → Prop)
    [DecidablePred p] (h : ∀ z, p z → s.count z ≤ 1) : (s.toFinset.filter p).card = s.countP p := by
  classical
  rw [Multiset.countP_eq_card_filter, show s.toFinset.filter p = (s.filter p).toFinset by
    ext z; simp, Multiset.toFinset_card_of_nodup (Multiset.nodup_iff_count_le_one.2 fun z ↦ by
      rw [Multiset.count_filter]; split_ifs with hz; exacts [h z hz, Nat.zero_le 1])]
private lemma eventually_countP_ge_of_simple_involution [Fintype ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 t₀)
    (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀) {p : ℂ → Prop} [DecidablePred p] {τ : ℂ → ℂ}
    (hsimple : ∀ z : ℂ, p z → (complexEigs (M t₀)).count z ≤ 1)
    (hτ_dist : ∀ u v, ‖τ u - τ v‖ = ‖u - v‖) (hτ_iff : ∀ z : ℂ, τ z = z ↔ p z)
    (hτ_mem : ∀ᶠ t in l, ∀ u ∈ complexEigs (M t), τ u ∈ complexEigs (M t)) :
    ∀ᶠ t in l, (complexEigs (M t₀)).countP p ≤ (complexEigs (M t)).countP p := by
  classical
  rw [← card_toFinset_filter_eq_countP_of_le_one _ p hsimple]
  exact eventually_countP_ge_of_simple_fixed hl hM hτ_dist
    (fun z hz ↦ (hτ_iff z).2 (Finset.mem_filter.1 hz).2) (fun z hz ↦ by
      have h1 := Multiset.count_pos.2 (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hz).1)
      have h2 := hsimple z (Finset.mem_filter.1 hz).2; omega)
    hτ_mem ⟨1, zero_lt_one, fun _ _ w _ hfix ↦ (hτ_iff w).1 hfix⟩
private lemma neg_conj_dist (u v : ℂ) : ‖-starRingEnd ℂ u - -starRingEnd ℂ v‖ = ‖u - v‖ := by
  rw [show -starRingEnd ℂ u - -starRingEnd ℂ v = -(starRingEnd ℂ (u - v)) by rw [map_sub]; ring,
    norm_neg, Complex.norm_conj]
private lemma neg_conj_fix_iff (z : ℂ) : -starRingEnd ℂ z = z ↔ z.re = 0 :=
  ⟨fun h ↦ by
    have hre := congrArg Complex.re h; simp only [Complex.neg_re, Complex.conj_re] at hre; linarith,
   fun h ↦ Complex.ext (by simp [h]) (by simp)⟩
private lemma exists_Ioo_of_eventually_nhdsWithin_Ioi {t₀ : ℝ} {P : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝[>] t₀, P t) : ∃ δ > 0, ∀ t ∈ Set.Ioo t₀ (t₀ + δ), P t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 h
  refine ⟨δ, hδ, fun t ht ↦ hball ⟨?_, ht.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]; linarith [ht.2]
/-- **Master perturbation lemma (inertia invariance)**: if every `z.re = 0` eigenvalue of `M t₀` is
simple and `M t` has `-z`-symmetric spectrum along `l ≤ 𝓝 t₀`, then `inertia (M t) = inertia (M
t₀)` eventually along `l`. -/
theorem eventually_inertia_eq_of_simple_zeroRe_and_neg_symm [Fintype ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 t₀)
    (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀)
    (hsimple : ∀ z : ℂ, z.re = 0 → (complexEigs (M t₀)).count z ≤ 1)
    (hsym : ∀ᶠ t in l, ∀ z : ℂ, (complexEigs (M t)).count (-z) = (complexEigs (M t)).count z) :
    ∀ᶠ t in l, inertia (M t) = inertia (M t₀) := by
  have hzre : ∀ᶠ t in l, eigZeroReCount (M t₀) ≤ eigZeroReCount (M t) := by
    simp_rw [eigZeroReCount_def]
    exact eventually_countP_ge_of_simple_involution hl hM hsimple neg_conj_dist neg_conj_fix_iff
      (hsym.mono fun t htsym u hu ↦ Multiset.count_pos.1 (by
        rw [htsym, count_conj_complexEigs]; exact Multiset.count_pos.2 hu))
  filter_upwards [hl (eventually_eigPosCount_ge hM), hl (eventually_eigNegCount_ge hM), hzre] with
    t htpos htneg htzero
  have := eigPosCount_add_eigNegCount_add_eigZeroReCount (M t)
  have := eigPosCount_add_eigNegCount_add_eigZeroReCount (M t₀)
  simp only [inertia_def, Prod.mk.injEq]; exact ⟨by omega, by omega, by omega⟩
/-- **Master perturbation lemma (distinct eigenvalues + inertia)**: if `M t₀` has all distinct
eigenvalues and `M t` has `-z`-symmetry on `(t₀, t₀ + δ₀)`, then for small `t > t₀`, `M t` keeps
the same inertia and all distinct eigenvalues. -/
theorem eventually_inertia_eq_and_distinct_of_distinct_and_neg_symm [Fintype ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ} (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀)
    (hdist : ∀ z : ℂ, (complexEigs (M t₀)).count z ≤ 1) (hsym : ∀ᶠ t in 𝓝[>] t₀, ∀ z : ℂ,
      (complexEigs (M t)).count (-z) = (complexEigs (M t)).count z) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo t₀ (t₀ + δ),
      inertia (M t) = inertia (M t₀) ∧ ∀ z : ℂ, (complexEigs (M t)).count z ≤ 1 :=
  exists_Ioo_of_eventually_nhdsWithin_Ioi
    ((eventually_inertia_eq_of_simple_zeroRe_and_neg_symm nhdsWithin_le_nhds hM
      (fun z _ ↦ hdist z) hsym).and
      (nhdsWithin_le_nhds (eventually_distinct_complexEigs hM hdist)))
/-- Simple nonzero purely imaginary eigenvalues of `M t₀` persist along `l ≤ 𝓝 t₀` with
`-z`-symmetry. -/
theorem eventually_eigPureImagNonzeroCount_ge_of_simple [Fintype ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 t₀)
    {S_im : Finset ℂ} (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀)
    (hS : ∀ z ∈ S_im, z.re = 0 ∧ z ≠ 0 ∧ (complexEigs (M t₀)).count z = 1)
    (hsym : ∀ᶠ t in l, ∀ z : ℂ, (complexEigs (M t)).count (-z) = (complexEigs (M t)).count z) :
    ∀ᶠ t in l, S_im.card ≤ eigPureImagNonzeroCount (M t) := by
  obtain ⟨ε₀, hε₀, hnorm⟩ := exists_pos_le_finset S_im norm fun z hz ↦ norm_pos_iff.2 (hS z hz).2.1
  simp_rw [eigPureImagNonzeroCount_def]
  exact eventually_countP_ge_of_simple_fixed hl hM (τ := fun u ↦ -starRingEnd ℂ u) neg_conj_dist
    (fun z hz ↦ (neg_conj_fix_iff z).2 (hS z hz).1) (fun z hz ↦ (hS z hz).2.2)
    (hsym.mono fun t htsym u hu ↦ Multiset.count_pos.1 (by
      rw [htsym, count_conj_complexEigs]; exact Multiset.count_pos.2 hu))
    ⟨ε₀, hε₀, fun z hz w hwz hfix ↦ ⟨(neg_conj_fix_iff w).1 hfix,
      fun hw0 ↦ by rw [hw0, zero_sub, norm_neg] at hwz; linarith [hnorm z hz]⟩⟩
/-- **Master perturbation lemma (`eigZeroReCount` lower bound)**: if `M t` has `-z`-symmetry and at
least `c₀` zero eigenvalues for small `t > t₀`, then simple nonzero purely imaginary eigenvalues of
`M t₀` add to `eigZeroReCount (M t)` for small `t > t₀`. -/
theorem eventually_eigZeroReCount_ge_of_simple_pureImag [Fintype ι]
    {M : ℝ → Matrix ι ι ℝ} {t₀ : ℝ} {c₀ : ℕ} {S_im : Finset ℂ}
    (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) t₀)
    (hS : ∀ z ∈ S_im, z.re = 0 ∧ z ≠ 0 ∧ (complexEigs (M t₀)).count z = 1)
    (hsym : ∀ᶠ t in 𝓝[>] t₀, ∀ z : ℂ, (complexEigs (M t)).count (-z) = (complexEigs (M t)).count z)
    (hzero : ∀ᶠ t in 𝓝[>] t₀, c₀ ≤ eigZeroCount (M t)) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo t₀ (t₀ + δ), c₀ + S_im.card ≤ eigZeroReCount (M t) :=
  exists_Ioo_of_eventually_nhdsWithin_Ioi (by
    filter_upwards [hzero,
      eventually_eigPureImagNonzeroCount_ge_of_simple nhdsWithin_le_nhds hM hS hsym] with t hz hp
    have := eigZeroCount_add_eigPureImagNonzeroCount (M t); omega)
end Perturbation
/-! ### 4. Block Diagonalization and Weighted Disjoint Cycles (`blockCycleMatrix`) -/
section BlockCycles
variable {ι : Type*}
/-- Block-triangular matrices have factorized characteristic polynomials across `T` and `Tᶜ`. -/
theorem blockDiag_charpoly_eq_mul [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {T : Finset ι} (hblock : ∀ i ∈ T, ∀ j ∉ T, M i j = 0) :
    M.charpoly = (M.submatrix (Subtype.val : T → ι) Subtype.val).charpoly *
      (M.submatrix (Subtype.val : (Finset.univ \ T : Finset ι) → ι) Subtype.val).charpoly := by
  let e : ↥T ⊕ ↥(Finset.univ \ T : Finset ι) ≃ ι :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i ↦ if hi : i ∈ T then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩⟩
      left_inv := fun x ↦ by
        rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
        · simp [hi]
        · simp [(Finset.mem_sdiff.1 hi).2]
      right_inv := fun i ↦ by by_cases hi : i ∈ T <;> simp [hi] }
  have hre : Matrix.reindex e.symm e.symm M =
      Matrix.fromBlocks (M.submatrix (Subtype.val : T → ι) Subtype.val) 0
        (M.submatrix (Subtype.val : (Finset.univ \ T : Finset ι) → ι) Subtype.val)
        (M.submatrix (Subtype.val : (Finset.univ \ T : Finset ι) → ι) Subtype.val) := by
    ext (i | i) (j | j)
    · simp [e]
    · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact hblock i.1 i.2 j.1 (Finset.mem_sdiff.1 j.2).2
    · simp [e]
    · simp [e]
  rw [← Matrix.charpoly_reindex e.symm M, hre, Matrix.charpoly_fromBlocks_zero₁₂]
/-- Block-triangular matrices have additive `complexEigs`. -/
theorem blockDiag_complexEigs_eq_add [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {T : Finset ι} (hblock : ∀ i ∈ T, ∀ j ∉ T, M i j = 0) :
    complexEigs M = complexEigs (M.submatrix (Subtype.val : T → ι) Subtype.val) +
      complexEigs (M.submatrix (Subtype.val : (Finset.univ \ T : Finset ι) → ι) Subtype.val) := by
  rw [complexEigs_def, complexEigs_def, complexEigs_def, blockDiag_charpoly_eq_mul hblock,
    Polynomial.map_mul, Polynomial.roots_mul]
  exact mul_ne_zero ((Matrix.charpoly_monic _).map (algebraMap ℝ ℂ)).ne_zero
    ((Matrix.charpoly_monic _).map (algebraMap ℝ ℂ)).ne_zero
/-- The finset of `σ`-orbits (cycle supports) of a permutation `σ` on a finite type `α`. -/
noncomputable def permOrbits {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    Finset (Finset α) :=
  let _ := Classical.decRel σ.SameCycle
  Finset.univ.image fun x : α ↦ Finset.univ.filter (σ.SameCycle x)
/-- Definitional formula for `permOrbits`. -/
theorem permOrbits_def {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    [DecidableRel σ.SameCycle] :
    permOrbits σ = Finset.univ.image fun x : α ↦ Finset.univ.filter (σ.SameCycle x) := by
  unfold permOrbits; convert rfl
/-- Membership characterization for `permOrbits`. -/
theorem mem_permOrbits_iff {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    [DecidableRel σ.SameCycle] {O : Finset α} :
    O ∈ permOrbits σ ↔ ∃ x : α, O = Finset.univ.filter (σ.SameCycle x) := by
  rw [permOrbits_def, Finset.mem_image]; simp [eq_comm]
/-- Every orbit in `permOrbits σ` has positive cardinality. -/
theorem card_pos_of_mem_permOrbits {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    {O : Finset α} (hO : O ∈ permOrbits σ) : 0 < O.card := by
  obtain ⟨x, rfl⟩ := mem_permOrbits_iff.1 hO
  exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, .rfl⟩⟩
/-- Distinct orbits in `permOrbits σ` are disjoint. -/
theorem disjoint_of_mem_permOrbits {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    {O₁ O₂ : Finset α} (h₁ : O₁ ∈ permOrbits σ) (h₂ : O₂ ∈ permOrbits σ) (hne : O₁ ≠ O₂) :
    Disjoint O₁ O₂ := by
  obtain ⟨x₁, rfl⟩ := mem_permOrbits_iff.1 h₁; obtain ⟨x₂, rfl⟩ := mem_permOrbits_iff.1 h₂
  rw [Finset.disjoint_left]; intro y hy₁ hy₂
  have h12 : σ.SameCycle x₁ x₂ := (Finset.mem_filter.1 hy₁).2.trans (Finset.mem_filter.1 hy₂).2.symm
  apply hne; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h12.symm.trans h, fun h ↦ h12.trans h⟩
/-- Existence of positive, orbit-constant weights above `M` separating distinct orbits of `σ`. -/
theorem exists_orbit_const_weights {α : Type*} [Finite α] (σ : Equiv.Perm α) (M : ℝ) :
    ∃ w : α → ℝ, (∀ x, max 0 M < w x) ∧ (∀ x, w (σ x) = w x) ∧
      (∀ x y, w x = w y → σ.SameCycle x y) := by
  cases nonempty_fintype α; classical
  let e : ↥(permOrbits σ) ≃ Fin (Fintype.card ↥(permOrbits σ)) := Fintype.equivFin _
  let orb : α → ↥(permOrbits σ) := fun x ↦
    ⟨Finset.univ.filter (σ.SameCycle x), mem_permOrbits_iff.2 ⟨x, rfl⟩⟩
  refine ⟨fun x ↦ max 0 M + 1 + ((e (orb x) : ℕ) : ℝ),
    fun x ↦ by linarith [Nat.cast_nonneg (α := ℝ) (e (orb x) : ℕ)],
    fun x ↦ by dsimp only; rw [show orb (σ x) = orb x from
      Subtype.ext (by ext y; simp [orb, Equiv.Perm.sameCycle_apply_left])], fun x y hxy ↦ ?_⟩
  have hnat : (e (orb x) : ℕ) = (e (orb y) : ℕ) := by
    exact_mod_cast (by linarith : ((e (orb x) : ℕ) : ℝ) = ((e (orb y) : ℕ) : ℝ))
  have hmem : y ∈ (orb x).1 := by
    rw [e.injective (Fin.ext hnat)]; exact Finset.mem_filter.2 ⟨Finset.mem_univ y, .rfl⟩
  exact (Finset.mem_filter.1 hmem).2
private def permWeightedMatrix {α : Type*} [DecidableEq α] (a : α → ℝ) (σ : Equiv.Perm α) :
    Matrix α α ℝ := Matrix.of fun x y ↦ if σ x = y then a x else 0
private def restrictPerm {α : Type*} (σ : Equiv.Perm α) (S : Finset α)
    (hinv : ∀ x : α, x ∈ S ↔ σ x ∈ S) : Equiv.Perm ↥S where
  toFun x := ⟨σ x.1, (hinv x.1).1 x.2⟩
  invFun x := ⟨σ.symm x.1, (hinv (σ.symm x.1)).2 (by simp [x.2])⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)
private lemma restrictPerm_pow_val {α : Type*} (σ : Equiv.Perm α) (S : Finset α)
    (hinv : ∀ x : α, x ∈ S ↔ σ x ∈ S) (m : ℕ) (x : ↥S) :
    ((restrictPerm σ S hinv ^ m) x).1 = (σ ^ m) x.1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]; exact congrArg σ ih
private lemma restrictPerm_sameCycle_iff {α : Type*} [Finite α] (σ : Equiv.Perm α) (S : Finset α)
    (hinv : ∀ x : α, x ∈ S ↔ σ x ∈ S) (x y : ↥S) :
    (restrictPerm σ S hinv).SameCycle x y ↔ σ.SameCycle x.1 y.1 := by
  constructor <;> intro h <;> obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
  · exact ⟨(m : ℤ), by rw [zpow_natCast, ← restrictPerm_pow_val σ S hinv m x]; exact congrArg _ hm⟩
  · exact ⟨(m : ℤ), Subtype.ext (by rw [zpow_natCast, restrictPerm_pow_val]; exact hm)⟩
private lemma charpoly_permWeightedMatrix_of_transitive {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (a : α → ℝ) (σ : Equiv.Perm α) (htrans : ∀ x y : α, σ.SameCycle x y) :
    (permWeightedMatrix a σ).charpoly = X ^ Fintype.card α - C (∏ x : α, a x) := by
  obtain ⟨x₀⟩ := ‹Nonempty α›; by_cases h1 : Fintype.card α = 1
  · have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 h1.le
    rw [Matrix.charpoly, Matrix.det_eq_elem_of_subsingleton _ x₀, h1, pow_one]
    simp [Matrix.charmatrix, permWeightedMatrix, Subsingleton.elim (σ x₀) x₀,
      Fintype.prod_subsingleton _ x₀]
  · have h2 : 2 ≤ Fintype.card α := by have := Fintype.card_pos (α := α); omega
    have hnofix : ∀ x : α, σ x ≠ x := fun x hx ↦ by
      have hall : ∀ y : α, x = y := fun y ↦ (htrans x y).eq_of_left hx
      have := Fintype.card_le_one_iff_subsingleton.2 ⟨fun y z ↦ (hall y).symm.trans (hall z)⟩; omega
    have hcyc : σ.IsCycle := ⟨x₀, hnofix x₀, fun y _ ↦ htrans x₀ y⟩
    have hsign : (Equiv.Perm.sign σ : ℤ) = -(-1 : ℤ) ^ Fintype.card α := by
      have hs := hcyc.sign
      rw [show σ.support = Finset.univ by ext x; simp [hnofix x], Finset.card_univ] at hs
      simpa using congrArg Units.val hs
    rw [Matrix.charpoly, ← Matrix.det_transpose, Matrix.det_apply,
      Finset.sum_eq_add (a := (1 : Equiv.Perm α)) (b := σ) (fun h ↦ hnofix x₀ (by simp [← h]))
        (fun τ _ hτ ↦ by
          suffices ∃ x : α, (Matrix.charmatrix (permWeightedMatrix a σ)) x (τ x) = 0 by
            obtain ⟨x, hx⟩ := this; rw [Finset.prod_eq_zero (Finset.mem_univ x)
              (by simpa [Matrix.transpose_apply] using hx), smul_zero]
          by_contra hall; push Not at hall
          have hstep : ∀ x : α, τ x = x ∨ τ x = σ x := fun x ↦ by
            by_contra h; push Not at h
            exact hall x (by simp [Matrix.charmatrix, permWeightedMatrix, Ne.symm h.1, Ne.symm h.2])
          have hex : ∃ x : α, τ x ≠ x := by by_contra h; push Not at h; exact hτ.1 (Equiv.ext h)
          obtain ⟨x, hx⟩ := hex
          have hpow : ∀ m : ℕ, τ ((σ ^ m) x) = σ ((σ ^ m) x) := fun m ↦ by
            induction m with
            | zero => simpa using (hstep x).resolve_left hx
            | succ m ih =>
              rw [pow_succ', Equiv.Perm.mul_apply]; exact (hstep _).resolve_left fun hfix ↦
                hnofix ((σ ^ m) x) (τ.injective (hfix.trans ih.symm))
          exact hτ.2 (Equiv.ext fun y ↦ by
            obtain ⟨m, rfl⟩ := (htrans x y).exists_nat_pow_eq; exact hpow m))
        (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hterm1 : Equiv.Perm.sign (1 : Equiv.Perm α) •
        ∏ x : α, (Matrix.charmatrix (permWeightedMatrix a σ))ᵀ ((1 : Equiv.Perm α) x) x =
        X ^ Fintype.card α := by simp [Matrix.charmatrix, permWeightedMatrix, hnofix]
    have htermσ : Equiv.Perm.sign σ •
        ∏ x : α, (Matrix.charmatrix (permWeightedMatrix a σ))ᵀ (σ x) x = -C (∏ x : α, a x) := by
      have hpt : ∀ x : α, (Matrix.charmatrix (permWeightedMatrix a σ))ᵀ (σ x) x =
          (-1 : ℝ[X]) * C (a x) := fun x ↦ by
        simp [Matrix.charmatrix, permWeightedMatrix, Ne.symm (hnofix x)]
      rw [show (∏ x : α, (Matrix.charmatrix (permWeightedMatrix a σ))ᵀ (σ x) x) =
          (-1 : ℝ[X]) ^ Fintype.card α * C (∏ x : α, a x) by
        simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, map_prod],
        Units.smul_def, hsign, zsmul_eq_mul]; push_cast; rw [neg_mul, ← mul_assoc, ← mul_pow]
      norm_num
    rw [hterm1, htermσ, sub_eq_add_neg]
private lemma charpoly_permWeightedMatrix_sub {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ℝ) (σ : Equiv.Perm α) (ℱ : Finset (Finset α)) (hℱ : ℱ ⊆ permOrbits σ) :
    ((permWeightedMatrix a σ).submatrix (Subtype.val : ↥(ℱ.biUnion id) → α) Subtype.val).charpoly =
      ∏ O ∈ ℱ, (X ^ O.card - C (∏ x ∈ O, a x)) := by
  induction ℱ using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥((∅ : Finset (Finset α)).biUnion id) := ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
    rw [Finset.prod_empty, Matrix.charpoly, Matrix.det_isEmpty]
  | insert O ℱ hOℱ ih =>
    have hO : O ∈ permOrbits σ := hℱ (Finset.mem_insert_self O ℱ)
    have hℱ' : ℱ ⊆ permOrbits σ := Finset.Subset.trans (Finset.subset_insert O ℱ) hℱ
    have hdisj : Disjoint O (ℱ.biUnion id) := (Finset.disjoint_biUnion_right O ℱ id).2 fun O' hO' ↦
      disjoint_of_mem_permOrbits hO (hℱ' hO') fun heq ↦ hOℱ (heq ▸ hO')
    obtain ⟨x₀, rfl⟩ := mem_permOrbits_iff.1 hO; set O₀ := Finset.univ.filter (σ.SameCycle x₀)
    have hO₀_inv : ∀ x : α, x ∈ O₀ ↔ σ x ∈ O₀ := fun x ↦ by
      simp [O₀, Equiv.Perm.sameCycle_apply_right]
    set S := (insert O₀ ℱ).biUnion id; set T : Finset ↥S := Finset.univ.filter fun x : ↥S ↦ x.1 ∈ O₀
    rw [blockDiag_charpoly_eq_mul (T := T) fun i hi j hj ↦ by
      simp only [Matrix.submatrix_apply, permWeightedMatrix, Matrix.of_apply, ite_eq_right_iff]
      intro heq; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j,
        heq ▸ (hO₀_inv i.1).1 (Finset.mem_filter.1 hi).2⟩) hj]
    let e₁ : ↥T ≃ ↥O₀ :=
      { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩
        invFun := fun x ↦ ⟨⟨x.1, Finset.mem_biUnion.2 ⟨O₀, Finset.mem_insert_self _ _, x.2⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    let e₂ : ↥(Finset.univ \ T : Finset ↥S) ≃ ↥(ℱ.biUnion id) :=
      { toFun := fun x ↦ ⟨x.1.1, by
          obtain ⟨O', hO', hxO'⟩ := Finset.mem_biUnion.1 x.1.2
          rcases Finset.mem_insert.1 hO' with rfl | hO'ℱ
          · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ x.1, hxO'⟩)
              (Finset.mem_sdiff.1 x.2).2
          · exact Finset.mem_biUnion.2 ⟨O', hO'ℱ, hxO'⟩⟩
        invFun := fun x ↦
          ⟨⟨x.1, Finset.mem_biUnion.2 (by
              obtain ⟨O', hO', hx⟩ := Finset.mem_biUnion.1 x.2
              exact ⟨O', Finset.mem_insert_of_mem hO', hx⟩)⟩,
            Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hT ↦
              Finset.disjoint_left.1 hdisj (Finset.mem_filter.1 hT).2 x.2⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    have : Nonempty ↥O₀ := ⟨⟨x₀, Finset.mem_filter.2 ⟨Finset.mem_univ x₀, .rfl⟩⟩⟩
    rw [← Matrix.charpoly_reindex e₁, ← Matrix.charpoly_reindex e₂, show Matrix.reindex e₁ e₁ _ =
        permWeightedMatrix (fun x : ↥O₀ ↦ a x.1) (restrictPerm σ O₀ hO₀_inv) by
        ext x y; simp [permWeightedMatrix, restrictPerm, e₁, Subtype.ext_iff],
      show Matrix.reindex e₂ e₂ _ =
        (permWeightedMatrix a σ).submatrix (Subtype.val : ↥(ℱ.biUnion id) → α) Subtype.val by
        ext x y; rfl,
      charpoly_permWeightedMatrix_of_transitive _ _ fun x y ↦
        (restrictPerm_sameCycle_iff σ O₀ hO₀_inv x y).2
          ((Finset.mem_filter.1 x.2).2.symm.trans (Finset.mem_filter.1 y.2).2),
      ih hℱ', Finset.prod_insert hOℱ, Fintype.card_coe, Finset.prod_coe_sort]
private lemma charpoly_permWeightedMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ℝ) (σ : Equiv.Perm α) :
    (permWeightedMatrix a σ).charpoly = ∏ O ∈ permOrbits σ, (X ^ O.card - C (∏ x ∈ O, a x)) := by
  let e : ↥((permOrbits σ).biUnion id) ≃ α :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Finset.mem_biUnion.2 ⟨Finset.univ.filter (σ.SameCycle x),
        mem_permOrbits_iff.2 ⟨x, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ x, .rfl⟩⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← charpoly_permWeightedMatrix_sub a σ (permOrbits σ) Finset.Subset.rfl,
    ← Matrix.charpoly_reindex e]; congr 1
/-- Block + weighted composite-cycle matrix: `B₀` on `T × T`, `w x * P x (σ x)` on arcs of `(U,
σ)`, and `ε * P i j` elsewhere. -/
def blockCycleMatrix [DecidableEq ι] (P : Matrix ι ι SignType) (T : Finset ι) (B₀ : Matrix ι ι ℝ)
    (U : Finset ι) (σ : Equiv.Perm U) (w : U → ℝ) (ε : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if i ∈ T ∧ j ∈ T then B₀ i j else if hi : i ∈ U then
      if (σ ⟨i, hi⟩).1 = j then w ⟨i, hi⟩ * (P i j : ℝ) else ε * (P i j : ℝ)
    else ε * (P i j : ℝ)
/-- Definitional formula for `blockCycleMatrix`. -/
theorem blockCycleMatrix_def [DecidableEq ι] (P : Matrix ι ι SignType) (T : Finset ι)
    (B₀ : Matrix ι ι ℝ) (U : Finset ι) (σ : Equiv.Perm U) (w : U → ℝ) (ε : ℝ) (i j : ι) :
    blockCycleMatrix P T B₀ U σ w ε i j =
      if i ∈ T ∧ j ∈ T then B₀ i j else if hi : i ∈ U then
        if (σ ⟨i, hi⟩).1 = j then w ⟨i, hi⟩ * (P i j : ℝ) else ε * (P i j : ℝ)
      else ε * (P i j : ℝ) := by rfl
/-- Entry of `blockCycleMatrix` inside `T × T`. -/
theorem blockCycleMatrix_apply_mem_T [DecidableEq ι] (P : Matrix ι ι SignType) {T : Finset ι}
    (B₀ : Matrix ι ι ℝ) (U : Finset ι) (σ : Equiv.Perm U) (w : U → ℝ) (ε : ℝ)
    {i j : ι} (hi : i ∈ T) (hj : j ∈ T) :
    blockCycleMatrix P T B₀ U σ w ε i j = B₀ i j := by simp [blockCycleMatrix_def, hi, hj]
/-- Entry of `blockCycleMatrix` along an arc `(x, σ x)` of `(U, σ)`. -/
theorem blockCycleMatrix_apply_cycle [DecidableEq ι] (P : Matrix ι ι SignType) {T U : Finset ι}
    (hdisj : Disjoint T U) (B₀ : Matrix ι ι ℝ) (σ : Equiv.Perm U) (w : U → ℝ) (ε : ℝ)
    {i j : ι} (hi : i ∈ U) (hσ : (σ ⟨i, hi⟩).1 = j) :
    blockCycleMatrix P T B₀ U σ w ε i j = w ⟨i, hi⟩ * (P i j : ℝ) := by
  simp [blockCycleMatrix_def, Finset.disjoint_right.1 hdisj hi, hi, hσ]
/-- For `ε > 0`, `blockCycleMatrix P T B₀ U σ w ε` lies in `qualitativeClass P`. -/
theorem blockCycleMatrix_mem_qualitativeClass [DecidableEq ι] {P : Matrix ι ι SignType}
    {T U : Finset ι} {B₀ : Matrix ι ι ℝ} (hB₀ : ∀ i ∈ T, ∀ j ∈ T, SignType.sign (B₀ i j) = P i j)
    (σ : Equiv.Perm U) {w : U → ℝ} (hw : ∀ x : U, 0 < w x) {ε : ℝ} (hε : 0 < ε) :
    blockCycleMatrix P T B₀ U σ w ε ∈ qualitativeClass P := by
  rw [mem_qualitativeClass_iff]; intro i j; rw [blockCycleMatrix_def]
  split_ifs with hT hi _ <;> simp [hB₀, sign_pos_mul_coe, hT, hw, hε]
/-- Each entry of `blockCycleMatrix` varies continuously with `ε`. -/
theorem continuous_blockCycleMatrix_apply [DecidableEq ι] (P : Matrix ι ι SignType) (T : Finset ι)
    (B₀ : Matrix ι ι ℝ) (U : Finset ι) (σ : Equiv.Perm U) (w : U → ℝ) (i j : ι) :
    Continuous fun ε : ℝ ↦ blockCycleMatrix P T B₀ U σ w ε i j := by
  simp only [blockCycleMatrix_def]
  split_ifs <;> first | exact continuous_const | exact continuous_id.mul continuous_const
/-- Characteristic polynomial factorization of `blockCycleMatrix P T B₀ U σ w 0`. -/
theorem blockCycleMatrix_zero_charpoly [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} {T U : Finset ι} (hdisj : Disjoint T U)
    (B₀ : Matrix ι ι ℝ) (σ : Equiv.Perm U) (w : U → ℝ) :
    (blockCycleMatrix P T B₀ U σ w 0).charpoly =
      X ^ (Fintype.card ι - T.card - U.card) *
        (B₀.submatrix (Subtype.val : T → ι) Subtype.val).charpoly *
        ∏ O ∈ permOrbits σ, (X ^ O.card - C (∏ x ∈ O, (w x * (P x.1 (σ x).1 : ℝ)))) := by
  set M := blockCycleMatrix P T B₀ U σ w 0
  rw [blockDiag_charpoly_eq_mul (T := T) fun i hi j hj ↦ by
      simp [M, blockCycleMatrix_def, hj, Finset.disjoint_left.1 hdisj hi],
    show M.submatrix (Subtype.val : T → ι) (Subtype.val : T → ι) =
      B₀.submatrix (Subtype.val : T → ι) (Subtype.val : T → ι) by
      ext i j; exact blockCycleMatrix_apply_mem_T P B₀ U σ w 0 i.2 j.2]
  set Tc : Finset ι := Finset.univ \ T; set M_Tc := M.submatrix (Subtype.val : ↥Tc → ι) Subtype.val
  set U' : Finset ↥Tc := Finset.univ.filter fun x : ↥Tc ↦ x.1 ∈ U
  rw [blockDiag_charpoly_eq_mul (T := U') fun i hi j hj ↦ by
    have hiU : i.1 ∈ U := (Finset.mem_filter.1 hi).2
    have hσne : (σ ⟨i.1, hiU⟩).1 ≠ j.1 := fun h ↦
      hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, h ▸ (σ ⟨i.1, hiU⟩).2⟩)
    simp [M_Tc, M, blockCycleMatrix_def, (Finset.mem_sdiff.1 i.2).2, hiU, hσne]]
  let eU : ↥U' ≃ ↥U :=
    { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩
      invFun := fun x ↦
        ⟨⟨x.1, Finset.mem_sdiff.2 ⟨Finset.mem_univ x.1, Finset.disjoint_right.1 hdisj x.2⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hzero_block : (M_Tc.submatrix (Subtype.val : ↥(Finset.univ \ U') → ↥Tc)
      (Subtype.val : ↥(Finset.univ \ U') → ↥Tc)) = 0 := Matrix.ext fun i j ↦ by
    have hiU : i.1.1 ∉ U := fun h ↦ (Finset.mem_sdiff.1 i.2).2 (by simp [U', h])
    change M i.1.1 j.1.1 = 0; simp [M, blockCycleMatrix_def, (Finset.mem_sdiff.1 i.1.2).2, hiU]
  have hchar_zero : (0 : Matrix ↥(Finset.univ \ U') ↥(Finset.univ \ U') ℝ).charpoly =
      X ^ (Fintype.card ι - T.card - U.card) := by
    have hcard_rem : Fintype.card ↥(Finset.univ \ U') = Fintype.card ι - T.card - U.card := by
      have hU'_card : U'.card = U.card := by simpa [Fintype.card_coe] using Fintype.card_congr eU
      simp [Tc, Fintype.card_coe, hU'_card]
    rw [← hcard_rem, Matrix.charpoly, Matrix.charmatrix, map_zero, sub_zero, Matrix.scalar_apply,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  have hcharU : (M_Tc.submatrix (Subtype.val : ↥U' → ↥Tc) Subtype.val).charpoly =
      ∏ O ∈ permOrbits σ, (X ^ O.card - C (∏ x ∈ O, (w x * (P x.1 (σ x).1 : ℝ)))) := by
    rw [← Matrix.charpoly_reindex eU,
      show Matrix.reindex eU eU (M_Tc.submatrix (Subtype.val : ↥U' → ↥Tc) Subtype.val) =
        permWeightedMatrix (fun x : ↥U ↦ w x * (P x.1 (σ x).1 : ℝ)) σ by
        ext x y; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, permWeightedMatrix,
          Matrix.of_apply, M_Tc, M, blockCycleMatrix_def, eU, Equiv.coe_fn_symm_mk,
          Finset.disjoint_right.1 hdisj x.2, false_and, ↓reduceIte, x.2, ↓reduceDIte, zero_mul]
        by_cases hσ : σ x = y; · subst hσ; simp
        · simp [hσ, show (σ x).1 ≠ y.1 from fun h ↦ hσ (Subtype.ext h)]]
    exact charpoly_permWeightedMatrix _ σ
  rw [hzero_block, hchar_zero, hcharU]; ring
/-- Complex eigenvalue multiset decomposition of `blockCycleMatrix P T B₀ U σ w 0`. -/
theorem blockCycleMatrix_zero_complexEigs [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} {T U : Finset ι} (hdisj : Disjoint T U)
    (B₀ : Matrix ι ι ℝ) (σ : Equiv.Perm U) (w : U → ℝ) :
    complexEigs (blockCycleMatrix P T B₀ U σ w 0) =
      Multiset.replicate (Fintype.card ι - T.card - U.card) 0 +
        complexEigs (B₀.submatrix (Subtype.val : T → ι) Subtype.val) +
        ((permOrbits σ).val.map fun O ↦
          (X ^ O.card - C ((∏ x ∈ O, (w x * (P x.1 (σ x).1 : ℝ)) : ℝ) : ℂ))).bind
            Polynomial.roots := by
  rw [complexEigs_def, complexEigs_def, blockCycleMatrix_zero_charpoly hdisj]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_C, Complex.coe_algebraMap]
  have hpow_ne : (X : ℂ[X]) ^ (Fintype.card ι - T.card - U.card) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have hB_ne : ((B₀.submatrix (Subtype.val : T → ι) Subtype.val).charpoly.map
      (algebraMap ℝ ℂ)) ≠ 0 := ((Matrix.charpoly_monic _).map (algebraMap ℝ ℂ)).ne_zero
  have hfac_ne : ∀ O ∈ permOrbits σ,
      (X ^ O.card - C ((∏ x ∈ O, (w x * (P x.1 (σ x).1 : ℝ)) : ℝ) : ℂ)) ≠ 0 := fun O hO ↦
    (Polynomial.monic_X_pow_sub_C _ (card_pos_of_mem_permOrbits hO).ne').ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hpow_ne hB_ne)
        (Finset.prod_ne_zero_iff.2 hfac_ne)),
    Polynomial.roots_mul (mul_ne_zero hpow_ne hB_ne), Polynomial.roots_X_pow,
    Multiset.nsmul_singleton]
  congr 1; exact Polynomial.roots_multiset_prod _ fun h ↦ by
    obtain ⟨O, hO, hO0⟩ := Multiset.mem_map.1 h; exact hfac_ne O hO hO0
/-- Cardinality of complex roots of `X ^ k - C (s * R ^ k)`. -/
theorem roots_X_pow_sub_C_card (k : ℕ) (s : SignType) (R : ℝ) :
    ((X ^ k - C ((s : ℝ) * R ^ k : ℂ) : ℂ[X]).roots).card = k := by
  rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _),
    Polynomial.natDegree_X_pow_sub_C]
/-- Every complex root `z` of `X ^ k - C (s * R ^ k)` (`1 ≤ k`, `s ≠ 0`, `R > 0`) has `‖z‖ = R`. -/
theorem roots_X_pow_sub_C_norm {k : ℕ} (hk : 1 ≤ k) {s : SignType} (hs : s ≠ 0)
    {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ (X ^ k - C ((s : ℝ) * R ^ k : ℂ) : ℂ[X]).roots) : ‖z‖ = R := by
  have hroot : z ^ k = ((s : ℝ) * R ^ k : ℂ) := by
    simpa [Polynomial.IsRoot.def, sub_eq_zero] using
      (Polynomial.mem_roots (Polynomial.monic_X_pow_sub_C _ (by omega)).ne_zero).1 hz
  have hnorm_pow : ‖z‖ ^ k = R ^ k := by
    rw [← norm_pow, hroot, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
    rcases SignType.trichotomy s with rfl | rfl | rfl <;> simp_all
  exact (pow_left_inj₀ (norm_nonneg z) hR.le (by omega)).1 hnorm_pow
/-- Every complex root of `X ^ k - C (s * R ^ k)` (`1 ≤ k`, `s ≠ 0`, `R > 0`) is simple. -/
theorem roots_X_pow_sub_C_count_le_one {k : ℕ} (hk : 1 ≤ k) {s : SignType} (hs : s ≠ 0)
    {R : ℝ} (hR : 0 < R) (z : ℂ) :
    ((X ^ k - C ((s : ℝ) * R ^ k : ℂ) : ℂ[X]).roots).count z ≤ 1 := by
  set p : ℂ[X] := X ^ k - C ((s : ℝ) * R ^ k : ℂ)
  have hmon : p.Monic := Polynomial.monic_X_pow_sub_C _ (by omega); by_cases hz : z ∈ p.roots
  · by_contra hgt; push Not at hgt
    obtain ⟨q, hq⟩ := (Polynomial.le_rootMultiplicity_iff hmon.ne_zero).1
      (by rwa [← Polynomial.count_roots] : 2 ≤ p.rootMultiplicity z)
    have hd0 : (Polynomial.derivative p).eval z = 0 := by
      rw [hq]; simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
    have hd1 : (Polynomial.derivative p).eval z = (k : ℂ) * z ^ (k - 1) := by
      rw [show p = X ^ k - C ((s : ℝ) * R ^ k : ℂ) from rfl, Polynomial.derivative_sub,
        Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hnz : z ≠ 0 := fun h0 ↦ by
      have := roots_X_pow_sub_C_norm hk hs hR hz; rw [h0, norm_zero] at this; linarith
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hnz) (hd1.symm.trans hd0)
  · rw [Multiset.count_eq_zero.2 hz]; exact Nat.zero_le 1
/-- At most two roots of `X ^ k - C (s * R ^ k)` (`1 ≤ k`, `s ≠ 0`, `R > 0`) have `z.re = 0`. -/
theorem roots_X_pow_sub_C_countP_re_zero_le_two {k : ℕ} (hk : 1 ≤ k) {s : SignType} (hs : s ≠ 0)
    {R : ℝ} (hR : 0 < R) [DecidablePred fun z : ℂ ↦ z.re = 0] :
    ((X ^ k - C ((s : ℝ) * R ^ k : ℂ) : ℂ[X]).roots).countP (fun z : ℂ ↦ z.re = 0) ≤ 2 := by
  classical
  set p : ℂ[X] := X ^ k - C ((s : ℝ) * R ^ k : ℂ)
  rw [← card_toFinset_filter_eq_countP_of_le_one p.roots (fun z : ℂ ↦ z.re = 0)
    fun z _ ↦ roots_X_pow_sub_C_count_le_one hk hs hR z]
  have hsub : (p.roots.toFinset.filter fun z : ℂ ↦ z.re = 0) ⊆
      ({(R : ℂ) * Complex.I, -((R : ℂ) * Complex.I)} : Finset ℂ) := by
    intro z hz; obtain ⟨hzr, hzre⟩ := Finset.mem_filter.1 hz; have hsq : z.im ^ 2 = R ^ 2 := by
      have h1 : Complex.normSq z = R ^ 2 := by
        rw [Complex.normSq_eq_norm_sq,
          roots_X_pow_sub_C_norm hk hs hR (Multiset.mem_toFinset.1 hzr)]
      rw [Complex.normSq_apply, hzre, zero_mul, zero_add, ← sq] at h1; exact h1
    rcases (abs_eq hR.le).1 (by rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq hR.le]) with h | h
    · exact Finset.mem_insert.2 (Or.inl (Complex.ext (by simp [hzre]) (by simp [h])))
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2
        (Complex.ext (by simp [hzre]) (by simp [h]))))
  exact (Finset.card_le_card hsub).trans Finset.card_le_two
/-- Roots of `X ^ 2 - C (R ^ 2)` over `ℂ`: exactly `{(R : ℂ), -(R : ℂ)}`. -/
theorem roots_X_pow_two_sub_C_pos (R : ℝ) :
    ((X ^ 2 - C (((1 : SignType) : ℝ) * R ^ 2 : ℂ) : ℂ[X]).roots) = {(R : ℂ), -(R : ℂ)} := by
  rw [show (X ^ 2 - C (((1 : SignType) : ℝ) * R ^ 2 : ℂ) : ℂ[X]) =
      (X - C (R : ℂ)) * (X - C (-(R : ℂ))) by
      rw [SignType.coe_one, Complex.ofReal_one, one_mul, map_pow, map_neg]; ring,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
/-- Roots of `X ^ 2 - C (-R ^ 2)` over `ℂ`: exactly `{R * I, -(R * I)}`. -/
theorem roots_X_pow_two_sub_C_neg (R : ℝ) :
    ((X ^ 2 - C (((-1 : SignType) : ℝ) * R ^ 2 : ℂ) : ℂ[X]).roots) =
      {(R : ℂ) * Complex.I, -((R : ℂ) * Complex.I)} := by
  have hfac : (X ^ 2 - C (((-1 : SignType) : ℝ) * R ^ 2 : ℂ) : ℂ[X]) =
      (X - C ((R : ℂ) * Complex.I)) * (X - C (-((R : ℂ) * Complex.I))) := by
    have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
    simp only [SignType.coe_neg_one, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, map_neg,
      map_pow, map_mul]
    calc (X ^ 2 - -(C (R : ℂ) ^ 2) : ℂ[X]) = X ^ 2 - (C (R : ℂ)) ^ 2 * (C Complex.I) ^ 2 := by
            rw [hI2]; ring
      _ = (X - C (R : ℂ) * C Complex.I) * (X - -(C (R : ℂ) * C Complex.I)) := by ring
  rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
private lemma orbit_prod_eq_sign_mul_pow [DecidableEq ι] (P : Matrix ι ι SignType) {U : Finset ι}
    {σ : Equiv.Perm U} {w : U → ℝ} (hw_const : ∀ x : U, w (σ x) = w x)
    {O : Finset U} (hO : O ∈ permOrbits σ) {x₀ : U} (hx₀ : x₀ ∈ O) :
    ∏ x ∈ O, (w x * (P x.1 (σ x).1 : ℝ)) =
      ((∏ x ∈ O, P x.1 (σ x).1 : SignType) : ℝ) * (w x₀) ^ O.card := by
  obtain ⟨y, rfl⟩ := mem_permOrbits_iff.1 hO
  have hw_pow : ∀ m : ℕ, w ((σ ^ m) x₀) = w x₀ := fun m ↦ by
    induction m with | zero => rfl | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hw_const, ih]
  rw [Finset.prod_mul_distrib, signType_coe_prod, mul_comm]; congr 1
  rw [Finset.prod_congr rfl (g := fun _ ↦ w x₀) fun x hx ↦ by
    obtain ⟨m, rfl⟩ := ((Finset.mem_filter.1 hx₀).2.symm.trans
      (Finset.mem_filter.1 hx).2).exists_nat_pow_eq
    exact hw_pow m, Finset.prod_const]
private lemma twoCycle_orbit_card_and_prod [DecidableEq ι] {P : Matrix ι ι SignType} {U : Finset ι}
    {σ : Equiv.Perm U} (h : IsTwoCycleComposite P U σ) {w : U → ℝ}
    (hw_const : ∀ x : U, w (σ x) = w x) {O : Finset U} (hO : O ∈ permOrbits σ) :
    ∃ x : U, O.card = 2 ∧
      ∏ y ∈ O, (w y * (P y.1 (σ y).1 : ℝ)) =
        ((edgeSign P x.1 (σ x).1 : SignType) : ℝ) * (w x) ^ 2 := by
  have hinv := (isTwoCycleComposite_iff.1 h).2; obtain ⟨x, rfl⟩ := mem_permOrbits_iff.1 hO
  have hpow : ∀ m : ℕ, (σ ^ m) x = x ∨ (σ ^ m) x = σ x := fun m ↦ by
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]; rcases ih with h | h <;> simp [h, (hinv x).1]
  have hpair : Finset.univ.filter (σ.SameCycle x) = {x, σ x} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hsc ↦ by obtain ⟨m, rfl⟩ := hsc.exists_nat_pow_eq; exact hpow m, ?_⟩
    rintro (rfl | rfl)
    · exact .rfl
    · exact (Equiv.Perm.sameCycle_apply_right (f := σ)).2 .rfl
  refine ⟨x, by rw [hpair, Finset.card_pair (hinv x).2.symm], ?_⟩
  rw [hpair, Finset.prod_pair (hinv x).2.symm, hw_const x, (hinv x).1, edgeSign_def,
    signType_coe_mul]; ring
private lemma complexEigs_empty_submatrix (B : Matrix ι ι ℝ) :
    complexEigs (B.submatrix (Subtype.val : (∅ : Finset ι) → ι) Subtype.val) = 0 := by
  rw [complexEigs_def, Matrix.charpoly, Matrix.det_isEmpty, Polynomial.map_one,
    Polynomial.roots_one]; rfl
private lemma blockCycleMatrix_empty_zero_eigs [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι SignType) (U : Finset ι) (σ : Equiv.Perm U) (w : U → ℝ) :
    complexEigs (blockCycleMatrix P ∅ 0 U σ w 0) =
      Multiset.replicate (Fintype.card ι - U.card) 0 +
        ((permOrbits σ).val.map fun O ↦
          (X ^ O.card - C ((∏ x ∈ O, (w x * (P x.1 (σ x).1 : ℝ)) : ℝ) : ℂ))).bind
            Polynomial.roots := by
  have h0 := blockCycleMatrix_zero_complexEigs (P := P) (T := ∅) (Finset.disjoint_empty_left U)
    (0 : Matrix ι ι ℝ) σ w
  rwa [complexEigs_empty_submatrix, add_zero, Finset.card_empty, Nat.sub_zero] at h0
private lemma blockCycleMatrix_empty_mem [DecidableEq ι] (P : Matrix ι ι SignType)
    {U : Finset ι} (σ : Equiv.Perm U) {w : U → ℝ} (hw : ∀ x : U, 0 < w x) {ε : ℝ} (hε : 0 < ε) :
    blockCycleMatrix P ∅ 0 U σ w ε ∈ qualitativeClass P :=
  blockCycleMatrix_mem_qualitativeClass (fun _ h ↦ (Finset.notMem_empty _ h).elim) σ hw hε
private lemma countP_replicate_zero_re (k : ℕ) [DecidablePred fun z : ℂ ↦ z.re = 0] :
    (Multiset.replicate k (0 : ℂ)).countP (fun z : ℂ ↦ z.re = 0) = k := by
  induction k with | zero => simp | succ k ih => simp [Multiset.replicate_succ, ih]
private lemma multiset_countP_bind {α β : Type*} (s : Multiset α) (f : α → Multiset β)
    (p : β → Prop) [DecidablePred p] :
    (s.bind f).countP p = (s.map fun a ↦ (f a).countP p).sum := by
  induction s using Multiset.induction_on with
  | empty => simp | cons a t ih => simp [Multiset.cons_bind, Multiset.countP_add, ih]
/-- **Separated weighted-cycle simplicity**: when distinct orbits of `σ` have distinct positive
orbit-constant weights exceeding the spectral radius of `B₀_T`, every cycle-block eigenvalue of
`blockCycleMatrix P T B₀ U σ w 0` is simple, nonzero, and disjoint from `complexEigs B₀_T`. -/
theorem blockCycleMatrix_zero_cycle_eigs_simple_and_disjoint [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} {T U : Finset ι} (hdisj : Disjoint T U)
    (B₀ : Matrix ι ι ℝ) {σ : Equiv.Perm U} (hcyc : IsCompositeCycle P U σ)
    {w : U → ℝ} (hw_pos : ∀ x : U, 0 < w x) (hw_const : ∀ x : U, w (σ x) = w x)
    (hw_inj : ∀ x y : U, w x = w y → σ.SameCycle x y)
    (hw_gt : ∀ x : U, ∀ z ∈ complexEigs (B₀.submatrix (Subtype.val : T → ι) Subtype.val),
      ‖z‖ < w x)
    {O : Finset U} (hO : O ∈ permOrbits σ) {z : ℂ}
    (hz : z ∈ (X ^ O.card - C ((∏ x ∈ O, (w x * (P x.1 (σ x).1 : ℝ)) : ℝ) : ℂ)).roots) :
    z ≠ 0 ∧ z ∉ complexEigs (B₀.submatrix (Subtype.val : T → ι) Subtype.val) ∧
      (complexEigs (blockCycleMatrix P T B₀ U σ w 0)).count z = 1 := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (card_pos_of_mem_permOrbits hO)
  have hO_pos : 1 ≤ O.card := card_pos_of_mem_permOrbits hO
  set sO : SignType := ∏ x ∈ O, P x.1 (σ x).1
  have hsO : sO ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ ↦ isCompositeCycle_iff.1 hcyc x
  have hprod_eq := orbit_prod_eq_sign_mul_pow P hw_const hO hx₀
  have hz' : z ∈ (X ^ O.card - C ((sO : ℝ) * (w x₀) ^ O.card : ℂ) : ℂ[X]).roots := by
    simpa only [hprod_eq, Complex.ofReal_mul, Complex.ofReal_pow] using hz
  have hnorm : ‖z‖ = w x₀ := roots_X_pow_sub_C_norm hO_pos hsO (hw_pos x₀) hz'
  have hnz : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith [hw_pos x₀]
  have hnotB : z ∉ complexEigs (B₀.submatrix (Subtype.val : T → ι) Subtype.val) := fun hmem ↦ by
    linarith [hw_gt x₀ z hmem]
  refine ⟨hnz, hnotB, ?_⟩
  rw [blockCycleMatrix_zero_complexEigs hdisj, Multiset.count_add, Multiset.count_add,
    Multiset.count_replicate, ite_eq_right_iff.2 fun h ↦ absurd h.symm hnz,
    Multiset.count_eq_zero.2 hnotB, zero_add, zero_add, Multiset.count_bind, Multiset.map_map]
  change (∑ O' ∈ permOrbits σ,
    (X ^ O'.card - C ((∏ x ∈ O', (w x * (P x.1 (σ x).1 : ℝ)) : ℝ) : ℂ)).roots.count z) = 1
  rw [Finset.sum_eq_single O]
  · have hle := roots_X_pow_sub_C_count_le_one hO_pos hsO (hw_pos x₀) z
    have hge : 1 ≤ (X ^ O.card - C ((sO : ℝ) * (w x₀) ^ O.card : ℂ) : ℂ[X]).roots.count z :=
      Multiset.count_pos.2 hz'
    simpa only [hprod_eq, Complex.ofReal_mul, Complex.ofReal_pow] using
      (show (X ^ O.card - C ((sO : ℝ) * (w x₀) ^ O.card : ℂ) : ℂ[X]).roots.count z = 1 by omega)
  · intro O' hO' hne; rw [Multiset.count_eq_zero]; intro hzO'
    obtain ⟨x', hx'⟩ := Finset.card_pos.1 (card_pos_of_mem_permOrbits hO')
    have hsO' : (∏ x ∈ O', P x.1 (σ x).1) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun x _ ↦ isCompositeCycle_iff.1 hcyc x
    have hnorm' : ‖z‖ = w x' :=
      roots_X_pow_sub_C_norm (card_pos_of_mem_permOrbits hO') hsO' (hw_pos x') (by
        simpa only [orbit_prod_eq_sign_mul_pow P hw_const hO' hx', Complex.ofReal_mul,
          Complex.ofReal_pow] using hzO')
    have hsc := hw_inj x₀ x' (hnorm.symm.trans hnorm')
    obtain ⟨y, rfl⟩ := mem_permOrbits_iff.1 hO; obtain ⟨y', rfl⟩ := mem_permOrbits_iff.1 hO'
    have hyy : σ.SameCycle y' y :=
      (Finset.mem_filter.1 hx').2.trans (hsc.symm.trans (Finset.mem_filter.1 hx₀).2.symm)
    apply hne; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ hyy.symm.trans h, fun h ↦ hyy.trans h⟩
  · intro h; exact absurd hO h
/-- **Single `k`-cycle (`k ≥ 3`) corollary**: all `k` nonzero eigenvalues of the weighted `k`-cycle
matrix are simple on `‖z‖ = R`, and at least one has `z.re ≠ 0`. -/
theorem blockCycleMatrix_zero_singleCycle_props [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} {U : Finset ι} {σ : Equiv.Perm U}
    (hcyc : IsCompositeCycle P U σ) (hsingle : ∀ x y : U, σ.SameCycle x y)
    (hk : 3 ≤ U.card) {R : ℝ} (hR : 0 < R) : let M := blockCycleMatrix P ∅ 0 U σ (fun _ ↦ R) 0
    (∀ z ∈ complexEigs M, z ≠ 0 → ‖z‖ = R ∧ (complexEigs M).count z = 1) ∧
    (∃ z ∈ complexEigs M, z.re ≠ 0) ∧ eigZeroReCount M < Fintype.card ι := by
  intro M; obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
  have horb : permOrbits σ = {Finset.univ} := by
    ext O; rw [mem_permOrbits_iff, Finset.mem_singleton]
    exact ⟨fun ⟨x, hO⟩ ↦ hO ▸ by ext y; simp [hsingle x y],
      fun hO ↦ hO ▸ ⟨⟨x₀, hx₀⟩, by ext y; simp [hsingle ⟨x₀, hx₀⟩ y]⟩⟩
  set sU : SignType := ∏ x : U, P x.1 (σ x).1
  have hsU : sU ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ ↦ isCompositeCycle_iff.1 hcyc x
  set p : ℂ[X] := X ^ U.card - C ((sU : ℝ) * R ^ U.card : ℂ)
  have heigs : complexEigs M = Multiset.replicate (Fintype.card ι - U.card) 0 + p.roots := by
    have h0 := blockCycleMatrix_empty_zero_eigs P U σ (fun _ ↦ R)
    have hprod : (∏ x : U, (R * (P x.1 (σ x).1 : ℝ))) = (sU : ℝ) * R ^ U.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        ← signType_coe_prod, mul_comm]
    rw [horb] at h0
    simpa only [M, p, Finset.singleton_val, Multiset.map_singleton, Multiset.singleton_bind,
      Finset.card_univ, Fintype.card_coe, hprod, Complex.ofReal_mul, Complex.ofReal_pow] using h0
  have hp_re0 : p.roots.countP (fun z : ℂ ↦ z.re = 0) ≤ 2 :=
    roots_X_pow_sub_C_countP_re_zero_le_two (k := U.card) (by omega) hsU hR
  have hp_card : p.roots.card = U.card := roots_X_pow_sub_C_card U.card sU R
  refine ⟨fun z hz hnz ↦ ?_, ?_, ?_⟩
  · rw [heigs] at hz ⊢
    have hzp : z ∈ p.roots := (Multiset.mem_add.1 hz).resolve_left fun hrep ↦
      hnz (Multiset.eq_of_mem_replicate hrep)
    refine ⟨roots_X_pow_sub_C_norm (k := U.card) (by omega) hsU hR hzp, ?_⟩
    rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right_iff.2 fun h ↦ absurd h.symm hnz,
      zero_add]
    have hle : p.roots.count z ≤ 1 :=
      roots_X_pow_sub_C_count_le_one (k := U.card) (by omega) hsU hR z
    have hge : 1 ≤ p.roots.count z := Multiset.count_pos.2 hzp; omega
  · by_contra hall; push Not at hall
    have heq : p.roots.countP (fun z : ℂ ↦ z.re = 0) = p.roots.card :=
      Multiset.countP_eq_card.2 fun z hz ↦
        hall z (by rw [heigs]; exact Multiset.mem_add.2 (Or.inr hz))
    omega
  · rw [eigZeroReCount_def, heigs, Multiset.countP_add, countP_replicate_zero_re];
      have := Finset.card_le_univ U; omega
/-- A composite cycle of positive-edge `2`-cycles yields `U.card` eigenvalues with `z.re ≠ 0`. -/
theorem blockCycleMatrix_zero_twoCycle_pos_eigs [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} {U : Finset ι} {σ : Equiv.Perm U}
    (hpos : AllTwoCyclesPosEdge P U σ) {w : U → ℝ}
    (hw_pos : ∀ x : U, 0 < w x) (hw_const : ∀ x : U, w (σ x) = w x) :
    let M := blockCycleMatrix P ∅ 0 U σ w 0; eigPosCount M + eigNegCount M = U.card := by
  intro M; rcases allTwoCyclesPosEdge_iff.1 hpos with ⟨htwo, hedge⟩
  have hzre : eigZeroReCount M = Fintype.card ι - U.card := by
    rw [eigZeroReCount_def, show M = blockCycleMatrix P ∅ 0 U σ w 0 from rfl,
      blockCycleMatrix_empty_zero_eigs, Multiset.countP_add, countP_replicate_zero_re,
      multiset_countP_bind, Multiset.map_map]
    change Fintype.card ι - U.card + ∑ O ∈ permOrbits σ,
      (X ^ O.card - C ((∏ x ∈ O, (w x * (P x.1 (σ x).1 : ℝ)) : ℝ) : ℂ)).roots.countP
        (fun z : ℂ ↦ z.re = 0) = Fintype.card ι - U.card
    rw [Finset.sum_eq_zero fun O hO ↦ ?_, add_zero]
    obtain ⟨x, hcard, hprod⟩ := twoCycle_orbit_card_and_prod htwo hw_const hO
    rw [hcard, hprod, hedge x, show (X ^ 2 - C (((((1 : SignType) : ℝ) * w x ^ 2 : ℝ) : ℂ)) :
        ℂ[X]).roots = {(w x : ℂ), -(w x : ℂ)} from by simpa using roots_X_pow_two_sub_C_pos (w x)]
    change ((w x : ℂ) ::ₘ (-(w x : ℂ)) ::ₘ 0).countP (fun z : ℂ ↦ z.re = 0) = 0
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.countP_zero]
    simp [ne_of_gt (hw_pos x)]
  have := eigPosCount_add_eigNegCount_add_eigZeroReCount M; have := Finset.card_le_univ U; omega
/-- A composite cycle of negative-edge `2`-cycles with orbit-separating weights yields `U.card`
simple nonzero purely imaginary eigenvalues. -/
theorem blockCycleMatrix_zero_twoCycle_neg_eigs [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} {U : Finset ι} {σ : Equiv.Perm U}
    (hneg : AllTwoCyclesNegEdge P U σ) {w : U → ℝ}
    (hw_pos : ∀ x : U, 0 < w x) (hw_const : ∀ x : U, w (σ x) = w x)
    (hw_inj : ∀ x y : U, w x = w y → σ.SameCycle x y) :
    let M := blockCycleMatrix P ∅ 0 U σ w 0; ∃ S_im : Finset ℂ, S_im.card = U.card ∧
      ∀ z ∈ S_im, z.re = 0 ∧ z ≠ 0 ∧ (complexEigs M).count z = 1 := by
  classical
  intro M; rcases allTwoCyclesNegEdge_iff.1 hneg with ⟨htwo, hedge⟩
  have hcyc : IsCompositeCycle P U σ := (isTwoCycleComposite_iff.1 htwo).1
  set S_im : Finset ℂ := (complexEigs M).toFinset.filter (· ≠ 0)
  have h0 := blockCycleMatrix_empty_zero_eigs P U σ w
  set rest := ((permOrbits σ).val.map fun O ↦
    (X ^ O.card - C ((∏ x ∈ O, (w x * (P x.1 (σ x).1 : ℝ)) : ℝ) : ℂ))).bind Polynomial.roots
  have hrest_props : ∀ z ∈ rest, z.re = 0 ∧ z ≠ 0 ∧ (complexEigs M).count z = 1 := by
    intro z hz; obtain ⟨q, hq, hzq⟩ := Multiset.mem_bind.1 hz
    obtain ⟨O, hO, rfl⟩ := Multiset.mem_map.1 hq
    have hsimp := blockCycleMatrix_zero_cycle_eigs_simple_and_disjoint (T := ∅)
      (Finset.disjoint_empty_left U) (0 : Matrix ι ι ℝ) hcyc hw_pos hw_const hw_inj
      (fun _ _ hz0 ↦ (by rw [complexEigs_empty_submatrix] at hz0; exact nomatch hz0)) hO hzq
    obtain ⟨x, hcard, hprod⟩ := twoCycle_orbit_card_and_prod htwo hw_const hO
    rw [hcard, hprod, hedge x] at hzq
    have hz_in : z ∈ ({(w x : ℂ) * Complex.I, -((w x : ℂ) * Complex.I)} : Multiset ℂ) := by
      rw [← roots_X_pow_two_sub_C_neg (w x)]; simpa using hzq
    refine ⟨?_, hsimp.1, hsimp.2.2⟩; rcases Multiset.mem_cons.1 hz_in with rfl | hrest <;> simp_all
  have hprops : ∀ z ∈ S_im, z.re = 0 ∧ z ≠ 0 ∧ (complexEigs M).count z = 1 := fun z hz ↦ by
    obtain ⟨hzM, hnz⟩ := Finset.mem_filter.1 hz
    have hzmem : z ∈ complexEigs M := Multiset.mem_toFinset.1 hzM
    rw [show M = blockCycleMatrix P ∅ 0 U σ w 0 from rfl, h0, Multiset.mem_add] at hzmem
    exact hrest_props z (hzmem.resolve_left fun hrep ↦ hnz (Multiset.eq_of_mem_replicate hrep))
  refine ⟨S_im, ?_, hprops⟩
  have hcard_rest : rest.card = U.card := by
    have htot := congrArg Multiset.card h0
    rw [card_complexEigs, Multiset.card_add, Multiset.card_replicate] at htot
    have := Finset.card_le_univ U; omega
  rw [card_toFinset_filter_eq_countP_of_le_one (complexEigs M) (· ≠ 0) fun z hz ↦ by
    by_cases hmem : z ∈ complexEigs M
    · exact (hprops z (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hmem, hz⟩)).2.2.le
    · rw [Multiset.count_eq_zero.2 hmem]; exact Nat.zero_le 1,
    Multiset.countP_eq_card_filter, show M = blockCycleMatrix P ∅ 0 U σ w 0 from rfl, h0,
    Multiset.filter_add, Multiset.card_add,
    Multiset.filter_eq_nil.2 fun z hz ↦ by simp [Multiset.eq_of_mem_replicate hz],
    Multiset.card_zero, zero_add,
    Multiset.filter_eq_self.2 fun z hz ↦ (hrest_props z hz).2.1, hcard_rest]
end BlockCycles
/-! ### 5. Paper Theorems `th4`, `lem2`, `l1`, `xnl1`, and `xnl2` -/
section PaperTheorems
variable {ι : Type*}
private lemma eq_at_zero_one_of_locally_const_Icc {α : Type*} (f : ℝ → α)
    (hf : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ t in 𝓝 t₀, t ∈ Set.Icc (0 : ℝ) 1 → f t = f t₀) :
    f 0 = f 1 := by
  have hg : IsLocallyConstant (fun t : ↥(Set.Icc (0 : ℝ) 1) ↦ f t.1) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ ↦ by
      rw [nhds_subtype_eq_comap]
      exact ((hf t₀.1 t₀.2).comap Subtype.val).mono fun t ht ↦ ht t.2
  have : PreconnectedSpace ↥(Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected
  exact hg.apply_eq_of_preconnectedSpace ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
    ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
private lemma continuousAt_convex_comb (A B : Matrix ι ι ℝ) (t₀ : ℝ) (i j : ι) :
    ContinuousAt (fun t : ℝ ↦ ((1 - t) • A + t • B) i j) t₀ :=
  (((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)).continuousAt
private lemma pos_div_lt_of_two_le {m : ℕ} (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    0 < δ / (m : ℝ) ∧ δ / (m : ℝ) < δ := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  exact ⟨div_pos hδ (zero_lt_one.trans hm1), (div_lt_iff₀ (zero_lt_one.trans hm1)).2 (by nlinarith)⟩
/-- **Theorem `th4` (part 1)**: `P` requires a unique inertia iff `eigZeroReCount` is constant on
`qualitativeClass P`. -/
theorem requiresUniqueInertia_iff_const_eigZeroReCount [Fintype ι] {P : Matrix ι ι SignType} :
    RequiresUniqueInertia P ↔
      ∀ A ∈ qualitativeClass P, ∀ B ∈ qualitativeClass P, eigZeroReCount A = eigZeroReCount B := by
  refine ⟨fun h A hA B hB ↦ ?_, fun hconst ↦ requiresUniqueInertia_iff.2 fun A hA B hB ↦ ?_⟩
  · have hin := requiresUniqueInertia_iff.1 h A hA B hB
    simp only [inertia_def, Prod.mk.injEq] at hin; exact hin.2.2
  · let M : ℝ → Matrix ι ι ℝ := fun t ↦ (1 - t) • A + t • B
    have hMc : ∀ t₀ i j, ContinuousAt (fun t ↦ M t i j) t₀ := continuousAt_convex_comb A B
    suffices inertia (M 0) = inertia (M 1) by simpa [M] using this
    refine eq_at_zero_one_of_locally_const_Icc (fun t ↦ inertia (M t)) fun t₀ ht₀ ↦ ?_
    filter_upwards [eventually_eigPosCount_ge (hMc t₀),
      eventually_eigNegCount_ge (hMc t₀)] with t hpos hneg ht
    have hz := hconst (M t) (convex_combination_mem_qualitativeClass hA hB ht.1 ht.2)
      (M t₀) (convex_combination_mem_qualitativeClass hA hB ht₀.1 ht₀.2)
    have := eigPosCount_add_eigNegCount_add_eigZeroReCount (M t)
    have := eigPosCount_add_eigNegCount_add_eigZeroReCount (M t₀)
    simp only [inertia_def, Prod.mk.injEq]; exact ⟨by omega, by omega, hz⟩
/-- **Theorem `th4` (part 2)**: `P` requires a unique refined inertia iff both `eigZeroCount` and
`eigPureImagNonzeroCount` are constant on `qualitativeClass P`. -/
theorem requiresUniqueRefinedInertia_iff_const_eigZeroCount_and_eigPureImagNonzeroCount
    [Fintype ι] {P : Matrix ι ι SignType} : RequiresUniqueRefinedInertia P ↔
      (∀ A ∈ qualitativeClass P, ∀ B ∈ qualitativeClass P, eigZeroCount A = eigZeroCount B) ∧
      (∀ A ∈ qualitativeClass P, ∀ B ∈ qualitativeClass P,
        eigPureImagNonzeroCount A = eigPureImagNonzeroCount B) := by
  constructor
  · intro h; refine ⟨fun A hA B hB ↦ ?_, fun A hA B hB ↦ ?_⟩ <;>
      have hrin := requiresUniqueRefinedInertia_iff.1 h A hA B hB <;>
      simp_all only [refinedInertia_def, Prod.mk.injEq]
  · rintro ⟨hz, hp⟩
    have huniq : RequiresUniqueInertia P :=
      requiresUniqueInertia_iff_const_eigZeroReCount.2 fun A hA B hB ↦ by
        rw [← eigZeroCount_add_eigPureImagNonzeroCount A,
          ← eigZeroCount_add_eigPureImagNonzeroCount B, hz A hA B hB, hp A hA B hB]
    rw [requiresUniqueRefinedInertia_iff]; intro A hA B hB
    have hin := requiresUniqueInertia_iff.1 huniq A hA B hB
    simp only [inertia_def, Prod.mk.injEq] at hin; simp only [refinedInertia_def, Prod.mk.injEq]
    exact ⟨hin.1, hin.2.1, hz A hA B hB, hp A hA B hB⟩
/-- **Theorem `lem2`**: if `i_0(A) + (n - i_0(B)) ≥ n + 1` for `A, B ∈ Q(P)`, then `P` does not
require a unique inertia. -/
theorem not_requiresUniqueInertia_of_add_gt [Fintype ι] {P : Matrix ι ι SignType}
    {A B : Matrix ι ι ℝ} (hA : A ∈ qualitativeClass P) (hB : B ∈ qualitativeClass P)
    (hgt : Fintype.card ι + 1 ≤ eigZeroReCount A + (Fintype.card ι - eigZeroReCount B)) :
    ¬ RequiresUniqueInertia P := by
  intro hreq; have := requiresUniqueInertia_iff_const_eigZeroReCount.1 hreq A hA B hB
  have := eigPosCount_add_eigNegCount_add_eigZeroReCount B; omega
/-- **Lemma `l1`**: if `P` does not allow repeated real eigenvalues, then `P` is consistent. -/
theorem isConsistent_of_not_allowsRepeatedRealEig [Fintype ι] {P : Matrix ι ι SignType}
    (h : ¬ AllowsRepeatedRealEig P) : IsConsistent P := by
  rw [allowsRepeatedRealEig_iff] at h; push Not at h
  rw [isConsistent_iff_eigRealCount_const]; intro A hA B hB
  let M : ℝ → Matrix ι ι ℝ := fun t ↦ (1 - t) • A + t • B
  have hMc : ∀ t₀ i j, ContinuousAt (fun t ↦ M t i j) t₀ := continuousAt_convex_comb A B
  have heq : eigRealCount (M 0) = eigRealCount (M 1) :=
    eq_at_zero_one_of_locally_const_Icc (fun t ↦ eigRealCount (M t)) fun t₀ ht₀ ↦ by
      have hreal : ∀ᶠ t in 𝓝 t₀, eigRealCount (M t₀) ≤ eigRealCount (M t) := by
        simp_rw [eigRealCount_def]; exact eventually_countP_ge_of_simple_involution le_rfl (hMc t₀)
          (fun z hz ↦ by
            have := h (M t₀) (convex_combination_mem_qualitativeClass hA hB ht₀.1 ht₀.2) z hz
            omega)
          (fun u v ↦ by rw [← map_sub (starRingEnd ℂ), Complex.norm_conj])
          (fun z ↦ ⟨fun hfix ↦ by
              have him := congrArg Complex.im hfix; simp only [Complex.conj_im] at him; linarith,
            fun him ↦ Complex.ext (by simp) (by simp [him])⟩)
          (Filter.Eventually.of_forall fun t u hu ↦ Multiset.count_pos.1 (by
            rw [count_conj_complexEigs]; exact Multiset.count_pos.2 hu))
      filter_upwards [hreal, eventually_eigNonrealCount_ge (hMc t₀)] with t hr hnr _
      have := eigRealCount_add_eigNonrealCount (M t)
      have := eigRealCount_add_eigNonrealCount (M t₀); omega
  simpa [M] using heq
private lemma blockCycleMatrix_zero_principalMinorSum_eq_compositeCycleSign
    [Fintype ι] [DecidableEq ι] (P : Matrix ι ι SignType) (U : Finset ι) (σ : Equiv.Perm U) :
    (blockCycleMatrix P ∅ 0 U σ (fun _ ↦ 1) 0).principalMinorSum U.card =
      (compositeCycleSign P U σ : ℝ) := by
  set M := blockCycleMatrix P ∅ 0 U σ (fun _ ↦ 1) 0
  rw [Matrix.principalMinorSum_def, Finset.sum_eq_single U]
  · rw [Matrix.principalMinor_def, ← Matrix.det_transpose, Matrix.det_apply, Finset.sum_eq_single σ]
    · simp only [Matrix.transpose_apply, Matrix.submatrix_apply, compositeCycleSign_def,
        signType_coe_mul, sign_units_int_coe, signType_coe_prod, Units.smul_def, zsmul_eq_mul]
      congr 1; exact Finset.prod_congr rfl fun x _ ↦ by simp [M, blockCycleMatrix_def, x.2]
    · intro τ _ hne
      have hex : ∃ x : U, τ x ≠ σ x := by by_contra h; push Not at h; exact hne (Equiv.ext h)
      obtain ⟨x, hx⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ x) (by
        have hne' : (σ x).1 ≠ (τ x).1 := fun h ↦ hx (Subtype.ext h.symm)
        simp [M, blockCycleMatrix_def, x.2, hne']), smul_zero]
    · intro h; exact absurd (Finset.mem_univ σ) h
  · intro S hS hne
    obtain ⟨x₀, hx₀S, hx₀U⟩ := Finset.not_subset.1 fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (Finset.mem_powersetCard.1 hS).2.ge)
    rw [Matrix.principalMinor_def, ← Matrix.det_transpose, Matrix.det_apply]
    exact Finset.sum_eq_zero fun τ _ ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨x₀, hx₀S⟩)
        (by simp [M, blockCycleMatrix_def, hx₀U]), smul_zero]
  · intro h; exact absurd (Finset.mem_powersetCard.2 ⟨Finset.subset_univ U, rfl⟩) h
/-- **Lemma `xnl1`**: two oppositely signed maximum-length composite cycles (`m ≥ 2`) prevent
unique inertia. -/
theorem not_requiresUniqueInertia_of_opp_sign_maxCompositeCycle [Fintype ι]
    {P : Matrix ι ι SignType} (hm : 2 ≤ maxCompositeCycleLen P)
    {S₁ S₂ : Finset ι} {σ₁ : Equiv.Perm S₁} {σ₂ : Equiv.Perm S₂}
    (h₁ : IsCompositeCycle P S₁ σ₁) (h₂ : IsCompositeCycle P S₂ σ₂)
    (hc₁ : S₁.card = maxCompositeCycleLen P) (hc₂ : S₂.card = maxCompositeCycleLen P)
    (hopp : compositeCycleSign P S₁ σ₁ = -compositeCycleSign P S₂ σ₂) :
    ¬ RequiresUniqueInertia P := by
  classical
  set m := maxCompositeCycleLen P
  have hex_real : ∀ (S : Finset ι) (σ : Equiv.Perm S), IsCompositeCycle P S σ → S.card = m →
      ∃ A ∈ qualitativeClass P, A.principalMinorSum m ≠ 0 ∧
        SignType.sign (A.principalMinorSum m) = compositeCycleSign P S σ := by
    intro S σ hS hc; let M : ℝ → Matrix ι ι ℝ := fun ε ↦ blockCycleMatrix P ∅ 0 S σ (fun _ ↦ 1) ε
    have hcont_pm : ContinuousAt (fun ε ↦ (M ε).principalMinorSum m) 0 := by
      have hm_le : m ≤ Fintype.card ι := maxCompositeCycleLen_le_card P
      rw [show (fun ε ↦ (M ε).principalMinorSum m) =
          fun ε ↦ (-1 : ℝ) ^ m * (M ε).charpoly.coeff (Fintype.card ι - m) by
        ext ε; rw [Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (M ε) hm_le,
          ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]]
      have hre := Complex.continuous_re.continuousAt.comp (continuousAt_charpoly_map_coeff
        (M := M) (t₀ := 0) (fun i j ↦
          (continuous_blockCycleMatrix_apply P ∅ 0 S σ (fun _ ↦ 1) i j).continuousAt)
        (Fintype.card ι - m))
      exact continuousAt_const.mul (by
        simpa only [Function.comp_def, Polynomial.coeff_map, Complex.coe_algebraMap,
          Complex.ofReal_re] using hre)
    have hval0 : (M 0).principalMinorSum m = (compositeCycleSign P S σ : ℝ) := by
      rw [← hc]; exact blockCycleMatrix_zero_principalMinorSum_eq_compositeCycleSign P S σ
    have hev_sign : ∀ᶠ ε in 𝓝 (0 : ℝ), (M ε).principalMinorSum m ≠ 0 ∧
          SignType.sign ((M ε).principalMinorSum m) = compositeCycleSign P S σ := by
      rcases SignType.trichotomy (compositeCycleSign P S σ) with hneg | hzero | hpos
      · exact (hcont_pm.eventually (Iio_mem_nhds (by dsimp; rw [hval0, hneg]; norm_num))).mono
          fun _ hlt ↦ ⟨ne_of_lt hlt, by rw [sign_neg hlt, hneg]⟩
      · exact absurd hzero (compositeCycleSign_ne_zero hS)
      · exact (hcont_pm.eventually (Ioi_mem_nhds (by dsimp; rw [hval0, hpos]; norm_num))).mono
          fun _ hgt ↦ ⟨ne_of_gt hgt, by rw [sign_pos hgt, hpos]⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev_sign
    obtain ⟨hdm, hlt⟩ := pos_div_lt_of_two_le hm hδ
    obtain ⟨hne, hsg⟩ := hball (y := δ / (m : ℝ)) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hdm])
    exact ⟨M (δ / m), blockCycleMatrix_empty_mem P σ (fun _ ↦ zero_lt_one) hdm, hne, hsg⟩
  obtain ⟨A₁, hA₁, hne₁, hs₁⟩ := hex_real S₁ σ₁ h₁ hc₁
  obtain ⟨A₂, hA₂, hne₂, hs₂⟩ := hex_real S₂ σ₂ h₂ hc₂
  intro hreq; have hin := requiresUniqueInertia_iff.1 hreq A₁ hA₁ A₂ hA₂
  simp only [inertia_def, Prod.mk.injEq] at hin
  have h1' := sign_principalMinorSum_max_eq_of_ne_zero hA₁ hne₁
  have h2' := sign_principalMinorSum_max_eq_of_ne_zero hA₂ hne₂
  rw [hs₁] at h1'; rw [hs₂, ← hin.2.1, ← h1'] at h2'; rw [h2'] at hopp
  have hne := compositeCycleSign_ne_zero h₁;
    rcases SignType.trichotomy (compositeCycleSign P S₁ σ₁) with h | h | h <;> simp [h] at hopp hne
/-- **Lemma `xnl2`**: when `D(P)` has only even cycles (`m ≥ 2`), negative-edge and positive-edge
`2`-cycle composites with `|S₁| + |S₂| ≥ m + 2` prevent unique inertia. -/
theorem not_requiresUniqueInertia_of_twoCycleComposites [Fintype ι]
    {P : Matrix ι ι SignType} (hEven : HasOnlyEvenCycles P) (hm : 2 ≤ maxCompositeCycleLen P)
    {S₁ S₂ : Finset ι} {σ₁ : Equiv.Perm S₁} {σ₂ : Equiv.Perm S₂}
    (h₁ : AllTwoCyclesNegEdge P S₁ σ₁) (h₂ : AllTwoCyclesPosEdge P S₂ σ₂)
    (hsum : maxCompositeCycleLen P + 2 ≤ S₁.card + S₂.card) : ¬ RequiresUniqueInertia P := by
  classical
  set m := maxCompositeCycleLen P
  obtain ⟨w₁, hw₁_gt, hw₁_const, hw₁_inj⟩ := exists_orbit_const_weights σ₁ 0
  have hw₁_pos : ∀ x : S₁, 0 < w₁ x := fun x ↦ lt_of_le_of_lt (le_max_left 0 0) (hw₁_gt x)
  obtain ⟨S_im, hS_card, hS_props⟩ :=
    blockCycleMatrix_zero_twoCycle_neg_eigs h₁ hw₁_pos hw₁_const hw₁_inj
  let M₁ : ℝ → Matrix ι ι ℝ := fun ε ↦ blockCycleMatrix P ∅ 0 S₁ σ₁ w₁ ε
  have hM₁_mem : ∀ ε > 0, M₁ ε ∈ qualitativeClass P := fun _ ↦
    blockCycleMatrix_empty_mem P σ₁ hw₁_pos
  obtain ⟨δ₁, hδ₁, hM₁_bound⟩ := eventually_eigZeroReCount_ge_of_simple_pureImag
    (M := M₁) (t₀ := 0) (c₀ := Fintype.card ι - m) (S_im := S_im)
    (fun i j ↦ (continuous_blockCycleMatrix_apply P ∅ 0 S₁ σ₁ w₁ i j).continuousAt) hS_props
    (eventually_nhdsWithin_of_forall fun ε hε ↦ hEven.count_neg_complexEigs (hM₁_mem ε hε))
    (eventually_nhdsWithin_of_forall fun ε hε ↦
      eigZeroCount_ge_sub_maxCompositeCycleLen (hM₁_mem ε hε))
  obtain ⟨hε₁_pos, _⟩ := pos_div_lt_of_two_le hm hδ₁
  have hA₁_bound := hM₁_bound (δ₁ / m) ⟨hε₁_pos, by rwa [zero_add]⟩; rw [hS_card] at hA₁_bound
  let M₂ : ℝ → Matrix ι ι ℝ := fun ε ↦ blockCycleMatrix P ∅ 0 S₂ σ₂ (fun _ ↦ 1) ε
  have hM₂_mem : ∀ ε > 0, M₂ ε ∈ qualitativeClass P := fun _ ↦
    blockCycleMatrix_empty_mem P σ₂ (fun _ ↦ zero_lt_one)
  have hM₂_cont : ∀ i j, ContinuousAt (fun ε ↦ M₂ ε i j) 0 := fun i j ↦
    (continuous_blockCycleMatrix_apply P ∅ 0 S₂ σ₂ (fun _ ↦ 1) i j).continuousAt
  have hM₂_0 : eigPosCount (M₂ 0) + eigNegCount (M₂ 0) = S₂.card :=
    blockCycleMatrix_zero_twoCycle_pos_eigs h₂ (fun _ ↦ zero_lt_one) (fun _ ↦ rfl)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.1 (show ∀ᶠ ε in 𝓝 (0 : ℝ),
      S₂.card ≤ Fintype.card ι - eigZeroReCount (M₂ ε) by
    filter_upwards [eventually_eigPosCount_ge hM₂_cont, eventually_eigNegCount_ge hM₂_cont] with
      ε hpos hneg; have := eigPosCount_add_eigNegCount_add_eigZeroReCount (M₂ ε); omega)
  obtain ⟨hε₂_pos, _⟩ := pos_div_lt_of_two_le hm hδ₂; have hm_le := maxCompositeCycleLen_le_card P
  exact not_requiresUniqueInertia_of_add_gt (hM₁_mem _ hε₁_pos) (hM₂_mem _ hε₂_pos) (by
    have := hball₂ (by rwa [Real.dist_eq, sub_zero, abs_of_pos hε₂_pos]); have := hM₂_0; omega)
end PaperTheorems
end Papers.arxiv_2508_21509
