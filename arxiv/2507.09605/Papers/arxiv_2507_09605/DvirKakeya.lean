module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Izabella Łaba, Mukul Rai Choudhuri, Joshua
   Zahl, "A bound for plany Kakeya sets in $\mathbb{F}_q^4$ using the planebrush method",
   arXiv:2507.09605 (source 2025-07-12-planebrush.tex, pub. 2025-07-13; no vN tag in
   SOURCE_LICENSE.txt), https://arxiv.org/abs/2507.09605, DOI:
   https://doi.org/10.1007/s40687-025-00594-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09605.Defs

import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Dvir's Finite-Field Kakeya Theorem

This file formalizes Dvir's theorem (the finite-field Kakeya conjecture) using the polynomial
method via homogeneous-degree interpolation and the Schwartz–Zippel lemma, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2507_09605.dvir_finiteField_kakeya_explicit`: explicit lower bound
  $|K| \ge q^n / n^n$ for any Kakeya set $K \subseteq \mathbb{F}_q^n$ with $n \ge 2$.
- `Papers.arxiv_2507_09605.dvir_finiteField_kakeya`: existential version matching
  Theorem `\ref{ffk}` of the source paper, giving a constant $C > 0$ depending only on $n$ with
  $|K| \ge C q^n$.

## Source correspondence

- `2025-07-12-planebrush.tex`:
  - Section 2, Theorem `\ref{ffk}` (lines 124–127): `dvir_finiteField_kakeya`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_09605

private lemma pow_le_choose_mul_pow (q n : ℕ) (hq : 1 ≤ q) :
    q ^ n ≤ (q - 1 + n).choose n * n ^ n := by
  have hprod : q ^ n ≤ Nat.descFactorial (q - 1 + n) n := by
    rw [Nat.descFactorial_eq_prod_range]
    calc
      q ^ n = ∏ _i ∈ Finset.range n, q := by simp
      _ ≤ ∏ i ∈ Finset.range n, (q - 1 + n - i) := by
        refine Finset.prod_le_prod fun i hi ↦ ?_
        have hi' : i < n := Finset.mem_range.mp hi
        omega
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hfac : n.factorial * (q - 1 + n).choose n ≤ n ^ n * (q - 1 + n).choose n :=
    Nat.mul_le_mul_right _ (Nat.factorial_le_pow n)
  linarith [hprod, hfac]

private lemma card_choose_le_of_isKakeyaSet {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 1 ≤ n) {K : Finset (Fin n → F)} (hK : IsKakeyaSet (K : Set (Fin n → F))) :
    (Fintype.card F - 1 + n).choose n ≤ K.card := by
  classical
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card.nat_succ_le
  by_contra! hK_lt
  let W := MvPolynomial.restrictTotalDegree (Fin n) F (q - 1)
  let ev : W →ₗ[F] (K → F) :=
    LinearMap.pi fun x : K ↦ (MvPolynomial.aeval x.1).toLinearMap.comp W.subtype
  have hfin_K : Module.finrank F (K → F) = K.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hfin_W : Module.finrank F W = (q - 1 + n).choose n := by
    dsimp [W]
    rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
  have hfin_lt : Module.finrank F (K → F) < Module.finrank F W := by
    rw [hfin_K, hfin_W]
    exact hK_lt
  have hker : LinearMap.ker ev ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin_lt
  obtain ⟨P, hP_ker, hP_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let p : MvPolynomial (Fin n) F := P.1
  have hp_ne : p ≠ 0 := fun hp0 ↦ hP_ne (Subtype.ext hp0)
  have hp_deg : p.totalDegree ≤ q - 1 :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mp P.2
  have hp_zero : ∀ x ∈ K, MvPolynomial.eval x p = 0 := by
    intro x hx
    have hfun : ev P ⟨x, hx⟩ = 0 := congrFun (LinearMap.mem_ker.mp hP_ker) ⟨x, hx⟩
    simpa [ev, p, MvPolynomial.aeval_eq_eval] using hfun
  set d : ℕ := p.totalDegree
  have hd_lt_q : d < q := by omega
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hpC : p = MvPolynomial.C (p.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    let i₀ : Fin n := ⟨0, by omega⟩
    let v₀ : Fin n → F := Pi.single i₀ 1
    have hv₀ : v₀ ≠ 0 :=
      fun h ↦ one_ne_zero (α := F) (by simpa [v₀] using congrFun h i₀)
    obtain ⟨a, ha⟩ := (isKakeyaSet_iff_exists_line.mp hK) v₀ hv₀
    have haK : a ∈ K := by
      have h0 := ha 0
      simpa using h0
    have ha0 : MvPolynomial.eval a p = 0 := hp_zero a haK
    rw [hpC, MvPolynomial.eval_C] at ha0
    exact hp_ne (by rw [hpC, ha0, map_zero])
  let pd : MvPolynomial (Fin n) F := MvPolynomial.homogeneousComponent d p
  have hpd_ne : pd ≠ 0 := MvPolynomial.homogeneousComponent_totalDegree_ne_zero p hp_ne
  have hpd_hom : pd.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d p
  have hpd_eval_zero : ∀ v : Fin n → F, MvPolynomial.eval v pd = 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      rw [MvPolynomial.eval_zero]
      exact hpd_hom.constantCoeff_eq_zero hd_ne
    · obtain ⟨a, ha⟩ := (isKakeyaSet_iff_exists_line.mp hK) v hv
      let g : Polynomial F :=
        MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) p
      have hg_eval : ∀ t : F, g.eval t = 0 := by
        intro t
        rw [MvPolynomial.eval_aeval_C_add_C_mul_X]
        exact hp_zero _ (ha t)
      have hg_deg : g.natDegree ≤ d := by
        simpa [g, MvPolynomial.aeval_def, Polynomial.algebraMap_eq] using
          MvPolynomial.natDegree_eval₂_C_add_C_mul_X_le p (RingHom.id F) a v
      have hg0 : g = 0 := by
        by_contra hg_ne
        have hsub : (Finset.univ : Finset F) ⊆ g.roots.toFinset := by
          intro t _
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne]
          exact hg_eval t
        have hcard_le : q ≤ g.natDegree := by
          calc q = (Finset.univ : Finset F).card := (Finset.card_univ).symm
            _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le g.roots
            _ ≤ g.natDegree := Polynomial.card_roots' g
        omega
      have hcoeff : g.coeff d = MvPolynomial.eval v pd := by
        have h := MvPolynomial.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le
          p (RingHom.id F) a v (le_refl d)
        simpa [g, pd, MvPolynomial.aeval_def, Polynomial.algebraMap_eq] using h
      rw [← hcoeff, hg0, Polynomial.coeff_zero]
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hpd_ne (Finset.univ : Finset F)
  have hfilter :
      {f ∈ Fintype.piFinset fun _ : Fin n ↦ (Finset.univ : Finset F) |
          MvPolynomial.eval f pd = 0} = Finset.univ := by
    ext f
    simp [hpd_eval_zero f]
  rw [hfilter] at hsz
  have hcard_lhs : ((Finset.univ : Finset (Fin n → F)).card : ℚ≥0) = (q ^ n : ℚ≥0) := by
    simp [q]
  have hcard_S : ((Finset.univ : Finset F).card : ℚ≥0) = (q : ℚ≥0) := by
    simp [q]
  rw [hcard_lhs, hcard_S] at hsz
  have hq_pos : (0 : ℚ≥0) < q := by positivity
  have hqn_ne : (q ^ n : ℚ≥0) ≠ 0 := by positivity
  rw [div_self hqn_ne] at hsz
  have hdeg_le : (pd.totalDegree : ℚ≥0) ≤ d := by
    exact_mod_cast hpd_hom.totalDegree_le
  have hbound : (1 : ℚ≥0) ≤ (d : ℚ≥0) / (q : ℚ≥0) :=
    hsz.trans (div_le_div_of_nonneg_right hdeg_le (by positivity))
  rw [one_le_div hq_pos] at hbound
  have hq_le_d : q ≤ d := by exact_mod_cast hbound
  omega

/-- **Dvir's Finite-Field Kakeya Theorem (explicit bound).**
For any $n \ge 2$ and any Kakeya set $K \subseteq \mathbb{F}_q^n$, we have
$|K| \ge q^n / n^n$. -/
theorem dvir_finiteField_kakeya_explicit {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 2 ≤ n)
    {K : Finset (Fin n → F)} (hK : IsKakeyaSet (K : Set (Fin n → F))) :
    (Fintype.card F : ℝ) ^ n / (n : ℝ) ^ n ≤ (K.card : ℝ) := by
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hn1 : 1 ≤ n := by omega
  have hchoose : (Fintype.card F - 1 + n).choose n ≤ K.card :=
    card_choose_le_of_isKakeyaSet hn1 hK
  have hnat : Fintype.card F ^ n ≤ K.card * n ^ n :=
    (pow_le_choose_mul_pow (Fintype.card F) n hq1).trans
      (Nat.mul_le_mul_right (n ^ n) hchoose)
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hn_pos]
  exact_mod_cast hnat

/-- **Dvir's Finite-Field Kakeya Theorem.**
For any $n \ge 2$, there exists a constant $C > 0$ depending only on $n$ (and independent of
the finite field $\mathbb{F}_q$ and the set $K$) such that every Kakeya set
$K \subseteq \mathbb{F}_q^n$ satisfies $|K| \ge C |\mathbb{F}_q|^n$. -/
theorem dvir_finiteField_kakeya.{u} {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] [Fintype F] (K : Finset (Fin n → F)),
      IsKakeyaSet (K : Set (Fin n → F)) → C * (Fintype.card F : ℝ) ^ n ≤ (K.card : ℝ) := by
  refine ⟨(n : ℝ)⁻¹ ^ n, by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity, fun {F} _ _ K hK ↦ ?_⟩
  have h := dvir_finiteField_kakeya_explicit hn hK
  rwa [inv_pow, inv_mul_eq_div]

end Papers.arxiv_2507_09605
