module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xubin Hu, Liming Ma, "The automorphism
   groups of a maximal function field with the second largest genus and its algebraic geometry
   codes", arXiv:2511.21292 (v1), https://arxiv.org/abs/2511.21292. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.Maximal
public import PaperLib.FieldTheory.FunctionField.Wesemeyer
public import Papers.arxiv_2511_21292.Defs
public import TauCeti.FieldTheory.FunctionField.Consequences.WeierstrassGaps
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.FrobeniusNumber
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.FieldTheory.FunctionField.Automorphism.WeierstrassGaps
import TauCeti.FieldTheory.FunctionField.Place.ConstantField

/-!
# Weierstrass Semigroups, Weighted Monomial Bases, and Orbit of the Infinity Place

Establishes Hasse–Weil maximality `FunctionField.IsMaximal` for the Abdón–Torres function field
over $\mathbb{F}_{(2^n)^2}$, determines the pole divisors of $x$ and $y$, the Weierstrass semigroup
$H(P_\infty) = \langle 2^{n-1}, 2^n + 1 \rangle$, and the weighted monomial basis of every
one-point Riemann–Roch space $\mathcal{L}(m P_\infty)$, develops the arithmetic of the numerical
semigroup $\langle q - 1, q, q + 1 \rangle$, computes the principal divisor of the auxiliary
function $f_{a,b}$ and the tangent-line function $t_{a,b}$ at every finite rational place
$P_{a,b}$, proves $H(P_{a,b}) = \langle 2^n - 1, 2^n, 2^n + 1 \rangle$ for all finite rational
places $P_{a,b}$, and deduces that $\mathrm{Aut}(F / k)$ fixes $P_\infty$ (`orbit_inftyPlace` and
`stabilizer_inftyPlace`), 100% under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_21292.weierstrassSemigroup`,
  `Papers.arxiv_2511_21292.weierstrassSemigroup_def`,
  `Papers.arxiv_2511_21292.mem_weierstrassSemigroup_iff`,
  `Papers.arxiv_2511_21292.weierstrassSemigroup_smul`: Weierstrass semigroup $H(P)$ bundled as
  an `AddSubmonoid ℕ` over canonical `TauCeti.Place.IsPoleNumber`.
- `Papers.arxiv_2511_21292.mem_closure_pred_self_succ_iff`,
  `Papers.arxiv_2511_21292.isNumericalSemigroup_closure_pred_self_succ`,
  `Papers.arxiv_2511_21292.numericalGenus_closure_pred_self_succ`,
  `Papers.arxiv_2511_21292.div_two_notMem_closure_pred_self_succ`: membership, numerical
  semigroup structure, genus $q(q-2)/4$, and exclusion of $q / 2$ for $\langle q - 1, q, q + 1
  \rangle$.
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.isMaximal`: maximality bridge to
  `FunctionField.IsMaximal`.
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.poles_x`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.poles_y`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.principal_x`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.principal_y`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.weierstrassSemigroup_inftyPlace`: pole and
  principal divisors of $x, y$ and $H(P_\infty) = \langle 2^{n-1}, 2^n + 1 \rangle$.
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.hasWeightedMonomialBasis_inftyPlace`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.riemannRochSpace_inftyPlace_of_lt`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.riemannRochSpace_inftyPlace_half`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.riemannRochSpace_inftyPlace_two_pow`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.riemannRochSpace_inftyPlace_succ_two_pow`:
  weighted monomial basis of $\mathcal{L}(m P_\infty)$ for all $m \in \mathbb{N}$ and explicit
  low-degree bases.
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.weierstrassSemigroup_affinePlace_zero`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.affinePrincipalFun`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.principal_affinePrincipalFun`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.tangentLineFun`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.principal_tangentLineFun`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.weierstrassSemigroup_affinePlace_of_ne_zero`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.weierstrassSemigroup_affinePlace`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.weierstrassSemigroup_classification`:
  Weierstrass semigroups of all rational places $P_{a,b}$.
- `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.smul_inftyPlace`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.orbit_inftyPlace`,
  `Papers.arxiv_2511_21292.IsAbdonTorresCoordinates.stabilizer_inftyPlace`: invariance of
  $P_\infty$ under $\mathrm{Aut}(F / k)$ and equality $\mathrm{Aut}(F / k) = G(P_\infty)$.

## Source correspondence

- `Automorphism_group_of_Abdon-Torres_curve.tex`
  (`arXiv:2511.21292v1`):
  - Proposition `\label{prop:ram_Y2}`(4): `IsAbdonTorresCoordinates.isMaximal`.
  - Section 3.1 (`L350–364`): `weierstrassSemigroup`, `IsAbdonTorresCoordinates.poles_x`,
    `IsAbdonTorresCoordinates.poles_y`, `IsAbdonTorresCoordinates.principal_x`,
    `IsAbdonTorresCoordinates.principal_y`,
    `IsAbdonTorresCoordinates.weierstrassSemigroup_inftyPlace`,
    `IsAbdonTorresCoordinates.hasWeightedMonomialBasis_inftyPlace`, and low-degree
    `riemannRochSpace_inftyPlace_*` characterizations (`L378–379`).
  - Section 3.2, Lemma `\label{lem:0b}` (`L441–445`):
    `IsAbdonTorresCoordinates.weierstrassSemigroup_affinePlace_zero`,
    `IsAbdonTorresCoordinates.weierstrassSemigroup_affinePlace_of_eval_eq_zero`.
  - Section 3.2, Lemma `\label{lem:tangentline}` (`L453–459`) and principal divisor `(f_{a,b})`
    (`L478`): `IsAbdonTorresCoordinates.tangentLineFun`,
    `IsAbdonTorresCoordinates.principal_tangentLineFun`,
    `IsAbdonTorresCoordinates.affinePrincipalFun`,
    `IsAbdonTorresCoordinates.principal_affinePrincipalFun`.
  - Section 3.2, Lemma `\label{lem:ab}` (`L480–484`) and Proposition `\label{prop:semigroup}`
    (`L502–508`): `IsAbdonTorresCoordinates.weierstrassSemigroup_affinePlace_of_ne_zero`,
    `IsAbdonTorresCoordinates.weierstrassSemigroup_affinePlace`,
    `IsAbdonTorresCoordinates.weierstrassSemigroup_of_ne_inftyPlace`,
    `IsAbdonTorresCoordinates.weierstrassSemigroup_classification`.
  - Section 3.3, Proposition `\label{prop:orbit}` (`L518–529`) and Theorem
    `\label{thm:mainresult}` (`L531–541`): `IsAbdonTorresCoordinates.smul_inftyPlace`,
    `IsAbdonTorresCoordinates.orbit_inftyPlace`,
    `IsAbdonTorresCoordinates.stabilizer_inftyPlace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_21292

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

/-! ### 0. Weierstrass Semigroup `H(P)` Over Canonical `TauCeti.Place.IsPoleNumber` -/

private theorem addSubmonoid_eq_of_le_of_numericalGenus_eq {S₁ S₂ : AddSubmonoid ℕ}
    (hle : S₁ ≤ S₂) (hS₁ : S₁.IsNumericalSemigroup)
    (hgen : S₁.numericalGenus = S₂.numericalGenus) : S₂ = S₁ := by
  have hsub : S₂.numericalGaps ⊆ S₁.numericalGaps := fun n hn ↦
    (AddSubmonoid.mem_numericalGaps S₁).mpr fun hmem ↦
      (AddSubmonoid.mem_numericalGaps S₂).mp hn (hle hmem)
  have hcard : S₁.numericalGaps.ncard ≤ S₂.numericalGaps.ncard := by
    rw [← AddSubmonoid.numericalGenus_def, ← AddSubmonoid.numericalGenus_def, hgen]
  have heq := Set.eq_of_subset_of_ncard_le hsub hcard hS₁.finite_numericalGaps
  refine SetLike.ext fun n ↦ not_iff_not.mp ?_
  simpa only [AddSubmonoid.mem_numericalGaps, eq_iff_iff] using congrArg (n ∈ ·) heq

/-- The **Weierstrass semigroup** $H(P)$ of pole numbers at a place `P : Place k F`, bundled as an
`AddSubmonoid ℕ` over canonical `TauCeti.Place.IsPoleNumber`. -/
def weierstrassSemigroup {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F) :
    AddSubmonoid ℕ where
  carrier := {n : ℕ | P.IsPoleNumber n}
  zero_mem' := P.isPoleNumber_zero
  add_mem' ha hb := Place.IsPoleNumber.add ha hb

/-- Definitional carrier formula for `weierstrassSemigroup`. -/
theorem weierstrassSemigroup_def {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) :
    (weierstrassSemigroup P : Set ℕ) = {n : ℕ | P.IsPoleNumber n} := by
  ext n; rfl

/-- Membership in `weierstrassSemigroup P` is equivalent to `P.IsPoleNumber`. -/
@[simp]
theorem mem_weierstrassSemigroup_iff {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) {n : ℕ} : n ∈ weierstrassSemigroup P ↔ P.IsPoleNumber n := by
  rfl

/-- Field automorphisms fixing `k` preserve `weierstrassSemigroup`. -/
@[simp]
theorem weierstrassSemigroup_smul {k F : Type*} [Field k] [Field F] [Algebra k F]
    (σ : F ≃ₐ[k] F) (P : Place k F) :
    weierstrassSemigroup (σ • P) = weierstrassSemigroup P := by
  ext n; simp only [mem_weierstrassSemigroup_iff, Place.isPoleNumber_smul_iff]

private theorem weierstrassSemigroup_eq_of_le_of_numericalGenus_eq {k F : Type*} [Field k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {P : Place k F} (hP : P.degree = 1)
    {S : AddSubmonoid ℕ} (hle : S ≤ weierstrassSemigroup P) (hS : S.IsNumericalSemigroup)
    (hgen : S.numericalGenus = genus k F) : weierstrassSemigroup P = S := by
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  have hgaps : (weierstrassSemigroup P).numericalGaps = (P.weierstrassGaps : Set ℕ) := by
    ext n
    rw [AddSubmonoid.mem_numericalGaps, mem_weierstrassSemigroup_iff, Finset.mem_coe,
      P.mem_weierstrassGaps_iff_isGap hF hex n, Place.isGap_iff_not_isPoleNumber]
  have hgenus : (weierstrassSemigroup P).numericalGenus = genus k F := by
    rw [AddSubmonoid.numericalGenus_def, hgaps, Set.ncard_coe_finset, P.card_weierstrassGaps hF hP]
  exact addSubmonoid_eq_of_le_of_numericalGenus_eq hle hS (hgen.trans hgenus.symm)

/-! ### 1. The Numerical Semigroup `⟨q - 1, q, q + 1⟩` -/

/-- Membership characterization for `⟨q - 1, q, q + 1⟩` when $2 \le q$: a natural number `n` lies
in the additive closure iff $k (q - 1) \le n \le k (q + 1)$ for some $k \in \mathbb{N}$. -/
theorem mem_closure_pred_self_succ_iff {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    n ∈ AddSubmonoid.closure ({q - 1, q, q + 1} : Set ℕ) ↔
      ∃ k : ℕ, k * (q - 1) ≤ n ∧ n ≤ k * (q + 1) := by
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> exact ⟨1, by omega, by omega⟩
    | zero => exact ⟨0, by omega, by omega⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨kx, hxl, hxu⟩ := ihx; obtain ⟨ky, hyl, hyu⟩ := ihy
      exact ⟨kx + ky, by nlinarith, by nlinarith⟩
  · rintro ⟨k, hkl, hku⟩
    induction k generalizing n with
    | zero => rw [show n = 0 by omega]; exact zero_mem _
    | succ k ih =>
      rw [show (k + 1) * (q - 1) = k * (q - 1) + (q - 1) by ring] at hkl
      rw [show (k + 1) * (q + 1) = k * (q + 1) + (q + 1) by ring] at hku
      by_cases hmid : n ≤ k * (q + 1) + (q - 1)
      · rw [show n = (n - (q - 1)) + (q - 1) by omega]
        exact add_mem (ih (n - (q - 1)) (by omega) (by omega))
          (AddSubmonoid.subset_closure (by simp))
      · rcases Nat.eq_or_lt_of_le (by omega : k * (q + 1) + q ≤ n) with rfl | _
        · exact add_mem (ih (k * (q + 1)) (Nat.mul_le_mul_left k (by omega)) le_rfl)
            (AddSubmonoid.subset_closure (by simp))
        · rw [show n = k * (q + 1) + (q + 1) by omega]
          exact add_mem (ih (k * (q + 1)) (Nat.mul_le_mul_left k (by omega)) le_rfl)
            (AddSubmonoid.subset_closure (by simp))

/-- For $2 \le q$, the additive submonoid `⟨q - 1, q, q + 1⟩` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_pred_self_succ {q : ℕ} (hq : 2 ≤ q) :
    (AddSubmonoid.closure ({q - 1, q, q + 1} : Set ℕ)).IsNumericalSemigroup := by
  refine (AddSubmonoid.isNumericalSemigroup_iff_exists_bound _).mpr ⟨q * (q - 1), fun n hn ↦ ?_⟩
  rw [mem_closure_pred_self_succ_iff hq]
  set k := n / (q - 1)
  have hpos : 0 < q - 1 := by omega
  have hk_ge : q ≤ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa [Nat.mul_comm] using hn)
  have hlt : n < (k + 1) * (q - 1) := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hpos
  have hstep : (k + 1) * (q - 1) ≤ k * (q + 1) + 1 := by zify [show 1 ≤ q by omega]; nlinarith
  exact ⟨k, Nat.div_mul_le_self n (q - 1), by omega⟩

private lemma sum_two_mul_sub_eq (m : ℕ) :
    ∑ k ∈ Finset.range (m - 1), 2 * (m - 1 - k) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [show m + 1 + 1 - 1 = (m + 1 - 1) + 1 by omega, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.add_sub_cancel]
      have hterm : ∀ k ∈ Finset.range m, 2 * (m + 1 - (k + 1)) = 2 * (m - k) := fun k _ ↦ by
        congr 1; omega
      rw [Finset.sum_congr rfl hterm, show ∑ k ∈ Finset.range m, 2 * (m - k) = (m + 1) * m from
        by simpa [Nat.add_sub_cancel] using ih]
      ring

private lemma card_Ioo_gap (m k : ℕ) (hk : k < m - 1) :
    (Finset.Ioo (k * (m + m + 1)) ((k + 1) * (m + m - 1))).card = 2 * (m - 1 - k) := by
  rw [Nat.card_Ioo]
  apply Nat.sub_eq_of_eq_add; apply Nat.sub_eq_of_eq_add
  zify [show 1 ≤ m + m by omega, show k + 1 ≤ m by omega,
    show 1 ≤ m by omega, show k ≤ m - 1 by omega]
  ring

/-- For even $q \ge 2$, the numerical genus of `⟨q - 1, q, q + 1⟩` is $q (q - 2) / 4$. -/
theorem numericalGenus_closure_pred_self_succ {q : ℕ} (hq_even : Even q) (hq : 2 ≤ q) :
    (AddSubmonoid.closure ({q - 1, q, q + 1} : Set ℕ)).numericalGenus = q * (q - 2) / 4 := by
  obtain ⟨m, rfl⟩ := hq_even
  have hm : 1 ≤ m := by omega
  let gaps : Finset ℕ :=
    (Finset.range (m - 1)).biUnion fun k ↦ Finset.Ioo (k * (m + m + 1)) ((k + 1) * (m + m - 1))
  have hgaps_eq : (AddSubmonoid.closure ({m + m - 1, m + m, m + m + 1} : Set ℕ)).numericalGaps =
      (gaps : Set ℕ) := by
    ext n
    rw [AddSubmonoid.mem_numericalGaps, mem_closure_pred_self_succ_iff hq, Finset.mem_coe,
      Finset.mem_biUnion]
    push Not
    refine ⟨fun hnot ↦ ?_, fun ⟨k, hk, hn⟩ j hj_le ↦ ?_⟩
    · have hpos : 0 < m + m - 1 := by omega
      have hlt_bound : n < (m - 1) * (m + m - 1) := by
        by_contra! hge
        set k := n / (m + m - 1)
        have hk_ge : m - 1 ≤ k :=
          (Nat.le_div_iff_mul_le hpos).mpr (by simpa [Nat.mul_comm] using hge)
        have hlt : n < (k + 1) * (m + m - 1) := by
          rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hpos
        have hstep : (k + 1) * (m + m - 1) ≤ k * (m + m + 1) + 1 := by
          zify [show 1 ≤ m + m by omega, hm] at hk_ge ⊢; nlinarith
        exact absurd (by omega : n ≤ k * (m + m + 1))
          (not_le.mpr (hnot k (Nat.div_mul_le_self n _)))
      set k := n / (m + m - 1)
      have hk_lt : k < m - 1 := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hlt_bound)
      have hlt : n < (k + 1) * (m + m - 1) := by
        rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hpos
      exact ⟨k, Finset.mem_range.mpr hk_lt,
        Finset.mem_Ioo.mpr ⟨hnot k (Nat.div_mul_le_self n _), hlt⟩⟩
    · rw [Finset.mem_range] at hk; rw [Finset.mem_Ioo] at hn
      by_cases hjk : j ≤ k
      · have := Nat.mul_le_mul_right (m + m + 1) hjk; omega
      · have := Nat.mul_le_mul_right (m + m - 1) (by omega : k + 1 ≤ j); omega
  have hdisj : Set.PairwiseDisjoint (Finset.range (m - 1) : Set ℕ)
      fun k ↦ Finset.Ioo (k * (m + m + 1)) ((k + 1) * (m + m - 1)) := by
    intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x hxa hxb; rw [Finset.mem_Ioo] at hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have h1 : (a + 1) * (m + m - 1) ≤ b * (m + m - 1) := Nat.mul_le_mul_right _ hlt
      have h2 : b * (m + m - 1) ≤ b * (m + m + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    · have h1 : (b + 1) * (m + m - 1) ≤ a * (m + m - 1) := Nat.mul_le_mul_right _ hlt
      have h2 : a * (m + m - 1) ≤ a * (m + m + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
  rw [AddSubmonoid.numericalGenus_def, hgaps_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun k hk ↦ card_Ioo_gap m k (Finset.mem_range.mp hk),
    sum_two_mul_sub_eq m]
  have h4 : (m + m) * (m + m - 2) = 4 * (m * (m - 1)) := by
    zify [hm, show 2 ≤ m + m by omega]; ring
  rw [h4, Nat.mul_div_right _ (by decide)]

/-- For $4 \le q$, $q / 2$ does not belong to `⟨q - 1, q, q + 1⟩`. -/
theorem div_two_notMem_closure_pred_self_succ {q : ℕ} (hq : 4 ≤ q) :
    q / 2 ∉ AddSubmonoid.closure ({q - 1, q, q + 1} : Set ℕ) := by
  rw [mem_closure_pred_self_succ_iff (by omega)]
  rintro ⟨k, hkl, hku⟩
  cases k with
  | zero => simp at hku; omega
  | succ k =>
    have h1 : q - 1 ≤ (k + 1) * (q - 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k); omega

/-- For $2 \le n$, $2^{n-1}$ does not belong to `⟨2^n - 1, 2^n, 2^n + 1⟩`. -/
theorem two_pow_pred_notMem_closure_two_pow {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (n - 1) ∉ AddSubmonoid.closure ({2 ^ n - 1, 2 ^ n, 2 ^ n + 1} : Set ℕ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h4 : 4 ≤ 2 ^ (r + 2) := by
    simpa [pow_add] using Nat.mul_le_mul_left 4 (Nat.two_pow_pos r)
  have hdiv : 2 ^ (r + 2) / 2 = 2 ^ (r + 2 - 1) := by
    rw [show r + 2 - 1 = r + 1 by omega, pow_succ, Nat.mul_div_left _ (by decide)]
  rw [← hdiv]
  exact div_two_notMem_closure_pred_self_succ h4

/-! ### 2. Maximality Bridge, Pole Divisors, Weierstrass Semigroup of $P_\infty$, and Monomial Basis
-/

namespace IsAbdonTorresCoordinates

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable {n : ℕ} {x y : F} (h : IsAbdonTorresCoordinates k n x y)
include h

/-- Over $\mathbb{F}_{(2^n)^2}$, the Abdón–Torres function field is Hasse–Weil maximal. -/
theorem isMaximal [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2) :
    FunctionField.IsMaximal h.isFunctionField :=
  (FunctionField.isMaximal_iff_of_natCard_eq_sq h.isFunctionField hk).mpr
    (h.rationalPlaceCard_eq_hasseWeilBound hk)

private theorem two_le_two_pow_pred : 2 ≤ 2 ^ (n - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
  simpa [show r + 2 - 1 = r + 1 by omega, pow_succ] using
    Nat.mul_le_mul_left 2 (Nat.two_pow_pos r)

private theorem four_le_two_pow : 4 ≤ 2 ^ n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
  simpa [pow_add] using Nat.mul_le_mul_left 4 (Nat.two_pow_pos r)

private theorem two_pow_eq_two_mul_pred : 2 ^ n = 2 * 2 ^ (n - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
  rw [Nat.add_sub_cancel, pow_succ, mul_comm]

private theorem coprime_two_pow_pred_succ : (2 ^ (n - 1)).Coprime (2 ^ n + 1) := by
  rw [h.two_pow_eq_two_mul_pred]
  refine Nat.Coprime.pow_left (n - 1) ?_
  rw [Nat.coprime_two_left, Nat.odd_iff]
  omega

/-- The pole divisor of $x$ is $(x)_\infty = 2^{n-1} P_\infty$. -/
theorem poles_x :
    Divisor.poles h.isFunctionField (Units.mk0 x h.transcendental_x.ne_zero) =
      ((2 ^ (n - 1) : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace :=
  Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg h.isFunctionField
    (by rw [Units.val_mk0, h.ord_inftyPlace_x]; push_cast; rfl)
    fun Q hQ ↦ Q.mem_integers_iff_ord_nonneg.mp (h.x_mem_integers_of_ne_inftyPlace hQ)

/-- The pole divisor of $y$ is $(y)_\infty = (2^n + 1) P_\infty$. -/
theorem poles_y :
    Divisor.poles h.isFunctionField (Units.mk0 y h.transcendental_y.ne_zero) =
      ((2 ^ n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace :=
  Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg h.isFunctionField
    (by rw [Units.val_mk0, h.ord_inftyPlace_y])
    fun Q hQ ↦ Q.mem_integers_iff_ord_nonneg.mp (h.y_mem_integers_of_ne_inftyPlace hQ)

/-- Over $\mathbb{F}_{(2^n)^2}$, the principal divisor of $x$ is
$(x) = -2^{n-1} P_\infty + \sum_{c \in \Omega} P_{0,c}$. -/
theorem principal_x [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2) :
    Divisor.principal h.isFunctionField (Units.mk0 x h.transcendental_x.ne_zero) =
      -(2 ^ (n - 1) : ℤ) • WeilDivisor.ofPoint h.inftyPlace +
        ∑ c ∈ (abdonTorresZeroSet k n).attach,
          WeilDivisor.ofPoint (h.affinePlace (a := 0) (b := c.1)
            (by rw [mem_abdonTorresZeroSet.mp c.2, zero_pow (by positivity)])) := by
  have hb0 : (abdonTorresPoly k n).eval (0 : k) = (0 : k) ^ (2 ^ n + 1) := by
    rw [eval_abdonTorresPoly_zero, zero_pow (by positivity)]
  have hsub := h.principal_x_sub_C_of_eval_eq hk hb0
  have hu : Units.mk0 x h.transcendental_x.ne_zero =
      Units.mk0 (x - algebraMap k F 0)
        (fun h0 ↦ h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap 0)) := by
    ext; simp
  rw [hu, hsub]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  exact (h.affinePlace_inj _ _).mpr ⟨rfl, zero_add c.1⟩

/-- Over $\mathbb{F}_{(2^n)^2}$, the principal divisor of $y$ is
$(y) = (2^n + 1)(P_{0,0} - P_\infty)$. -/
theorem principal_y [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2) :
    Divisor.principal h.isFunctionField (Units.mk0 y h.transcendental_y.ne_zero) =
      (2 ^ n + 1 : ℤ) •
        (WeilDivisor.ofPoint (h.affinePlace (a := 0) (b := 0)
          (by rw [eval_abdonTorresPoly_zero, zero_pow (by positivity)])) -
          WeilDivisor.ofPoint h.inftyPlace) := by
  have hsub := h.principal_y_sub_C_of_eval_eq_zero hk (eval_abdonTorresPoly_zero n)
  have hu : Units.mk0 y h.transcendental_y.ne_zero =
      Units.mk0 (y - algebraMap k F 0)
        (fun h0 ↦ h.transcendental_y (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap 0)) := by
    ext; simp
  rw [hu, hsub]

/-- $2^{n-1}$ is a pole number of $P_\infty$. -/
theorem two_pow_pred_mem_weierstrassSemigroup_inftyPlace :
    2 ^ (n - 1) ∈ weierstrassSemigroup h.inftyPlace :=
  (mem_weierstrassSemigroup_iff h.inftyPlace).mpr <|
    (Place.isPoleNumber_iff h.inftyPlace _).mpr
      ⟨x, h.transcendental_x.ne_zero, by rw [h.ord_inftyPlace_x]; push_cast; rfl,
        fun Q hQ ↦ Q.mem_integers_iff_ord_nonneg.mp (h.x_mem_integers_of_ne_inftyPlace hQ)⟩

/-- $2^n + 1$ is a pole number of $P_\infty$. -/
theorem two_pow_add_one_mem_weierstrassSemigroup_inftyPlace :
    2 ^ n + 1 ∈ weierstrassSemigroup h.inftyPlace :=
  (mem_weierstrassSemigroup_iff h.inftyPlace).mpr <|
    (Place.isPoleNumber_iff h.inftyPlace _).mpr
      ⟨y, h.transcendental_y.ne_zero, h.ord_inftyPlace_y,
        fun Q hQ ↦ Q.mem_integers_iff_ord_nonneg.mp (h.y_mem_integers_of_ne_inftyPlace hQ)⟩

omit h in
private lemma numericalGenus_closure_pair_of_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalGenus = (a - 1) * (b - 1) / 2 := by
  classical
  set S := AddSubmonoid.closure ({a, b} : Set ℕ)
  set N := a * b - a - b
  have hN1 : N + 1 = (a - 1) * (b - 1) := by
    dsimp only [N]
    rw [Nat.sub_sub]
    zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show a + b ≤ a * b by nlinarith]
    ring
  have hfrob := frobeniusNumber_iff.mp (frobeniusNumber_pair hab (by omega) (by omega))
  have hiff : ∀ r ≤ N, (r ∉ S ↔ N - r ∈ S) := fun r hr ↦ by
    refine ⟨fun hr_not ↦ ?_, fun hsub hr_in ↦ hfrob.1 ?_⟩
    · have hinj : Function.Injective (fun j : Fin a ↦ (⟨(j.1 * b) % a, Nat.mod_lt _ (by omega)⟩ :
          Fin a)) := fun j₁ j₂ h ↦ by
        have hmod : j₁.1 * b ≡ j₂.1 * b [MOD a] := congrArg Fin.val h
        rw [mul_comm j₁.1 b, mul_comm j₂.1 b] at hmod
        have hj := Nat.ModEq.cancel_left_of_coprime hab hmod
        exact Fin.ext (by rw [← Nat.mod_eq_of_lt j₁.2, ← Nat.mod_eq_of_lt j₂.2]; exact hj)
      obtain ⟨j, hj⟩ := hinj.bijective_of_finite.2 ⟨r % a, Nat.mod_lt _ (by omega)⟩
      have hmod : j.1 * b ≡ r [MOD a] := congrArg Fin.val hj
      have hlt_jb : r < j.1 * b := by
        by_contra! hle
        obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
        rw [mul_comm a i] at hi
        exact hr_not (by
          rw [show r = i • a + j.1 • b by simp [smul_eq_mul]; omega]
          exact S.add_mem (S.nsmul_mem (AddSubmonoid.subset_closure (by simp)) i)
            (S.nsmul_mem (AddSubmonoid.subset_closure (by simp)) j.1))
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hlt_jb.le).mp hmod.symm
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · omega
        · exact hpos
      have hj_pos : 1 ≤ j.1 := by
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hpos
        · rw [hj0] at hlt_jb; simp at hlt_jb
        · exact hpos
      have hsub_eq : N - r = (k - 1) • a + (a - 1 - j.1) • b := by
        simp only [smul_eq_mul]
        have h1 : (k - 1) * a + a = a * k := by
          rw [mul_comm a k, ← add_one_mul, Nat.sub_add_cancel hk_pos]
        have h2 : (a - 1 - j.1) * b + j.1 * b + b = a * b := by
          have : a - 1 - j.1 + j.1 + 1 = a := by omega
          calc (a - 1 - j.1) * b + j.1 * b + b
              = (a - 1 - j.1 + j.1 + 1) * b := by ring
            _ = a * b := by rw [this]
        have hab_ge : a + b ≤ a * b := by nlinarith
        dsimp only [N]
        omega
      rw [hsub_eq]
      exact S.add_mem (S.nsmul_mem (AddSubmonoid.subset_closure (by simp)) _)
        (S.nsmul_mem (AddSubmonoid.subset_closure (by simp)) _)
    · change N ∈ S
      rw [show N = r + (N - r) by omega]
      exact S.add_mem hr_in hsub
  let G := (Finset.range (N + 1)).filter (· ∉ S)
  let P := (Finset.range (N + 1)).filter (· ∈ S)
  have hgaps_eq : S.numericalGaps = (G : Set ℕ) := by
    ext r
    simp only [AddSubmonoid.mem_numericalGaps, G, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨fun hr ↦ ⟨by by_contra! hge; exact hr (hfrob.2 r (by omega)), hr⟩, And.right⟩
  have hcard_eq : G.card = P.card :=
    Finset.card_bij (fun r _ ↦ N - r)
      (fun r hr ↦ by
        obtain ⟨hrN, hrS⟩ := Finset.mem_filter.mp hr
        have hrle : r ≤ N := by rw [Finset.mem_range] at hrN; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hiff r hrle).mp hrS⟩)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        have h1 : r₁ < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have h2 : r₂ < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        omega)
      (fun s hs ↦ by
        obtain ⟨hsN, hsS⟩ := Finset.mem_filter.mp hs
        have hsle : s ≤ N := by rw [Finset.mem_range] at hsN; omega
        refine ⟨N - s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        rw [hiff (N - s) (by omega), show N - (N - s) = s by omega]
        exact hsS)
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1)) (· ∈ S)
  change P.card + G.card = (Finset.range (N + 1)).card at hpart
  rw [Finset.card_range, ← hcard_eq, hN1] at hpart
  rw [AddSubmonoid.numericalGenus_def, hgaps_eq, Set.ncard_coe_finset]
  omega

/-- **Weierstrass semigroup of $P_\infty$**:
$H(P_\infty) = \langle 2^{n-1}, 2^n + 1 \rangle$. -/
theorem weierstrassSemigroup_inftyPlace :
    weierstrassSemigroup h.inftyPlace =
      AddSubmonoid.closure ({2 ^ (n - 1), 2 ^ n + 1} : Set ℕ) := by
  have hle : AddSubmonoid.closure ({2 ^ (n - 1), 2 ^ n + 1} : Set ℕ) ≤
      weierstrassSemigroup h.inftyPlace := by
    rw [AddSubmonoid.closure_le]
    rintro m (rfl | rfl)
    · exact h.two_pow_pred_mem_weierstrassSemigroup_inftyPlace
    · exact h.two_pow_add_one_mem_weierstrassSemigroup_inftyPlace
  have hS : (AddSubmonoid.closure ({2 ^ (n - 1), 2 ^ n + 1} : Set ℕ)).IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff _ _).mpr h.coprime_two_pow_pred_succ
  have h2 : 2 ≤ 2 ^ (n - 1) := h.two_le_two_pow_pred
  have hgen : (AddSubmonoid.closure ({2 ^ (n - 1), 2 ^ n + 1} : Set ℕ)).numericalGenus =
      genus k F := by
    rw [numericalGenus_closure_pair_of_two_le h2 (by have := h.four_le_two_pow; omega)
      h.coprime_two_pow_pred_succ, h.genus_eq, Nat.add_sub_cancel, h.two_pow_eq_two_mul_pred]
    have hmul : (2 ^ (n - 1) - 1) * (2 * 2 ^ (n - 1)) =
        2 * (2 ^ (n - 1) * (2 ^ (n - 1) - 1)) := by ring
    have hmul2 : 2 * 2 ^ (n - 1) * (2 * 2 ^ (n - 1) - 2) =
        4 * (2 ^ (n - 1) * (2 ^ (n - 1) - 1)) := by
      zify [show 1 ≤ 2 ^ (n - 1) by omega, show 2 ≤ 2 * 2 ^ (n - 1) by omega]; ring
    rw [hmul, hmul2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
  exact weierstrassSemigroup_eq_of_le_of_numericalGenus_eq h.isFunctionField
    h.degree_inftyPlace hle hS hgen

private theorem ord_inftyPlace_monomial (i j : ℕ) :
    h.inftyPlace.ord (x ^ i * y ^ j) = -((i * 2 ^ (n - 1) + j * (2 ^ n + 1) : ℕ) : ℤ) := by
  rw [h.inftyPlace.ord_mul (pow_ne_zero _ h.transcendental_x.ne_zero)
    (pow_ne_zero _ h.transcendental_y.ne_zero), h.inftyPlace.ord_pow, h.inftyPlace.ord_pow,
    h.ord_inftyPlace_x, h.ord_inftyPlace_y]
  push_cast; ring

private theorem weight_inj {i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < 2 ^ (n - 1)) (hj₂ : j₂ < 2 ^ (n - 1))
    (heq : i₁ * 2 ^ (n - 1) + j₁ * (2 ^ n + 1) = i₂ * 2 ^ (n - 1) + j₂ * (2 ^ n + 1)) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  set A := 2 ^ (n - 1)
  set B := 2 ^ n + 1
  have hmod : j₁ * B ≡ j₂ * B [MOD A] := by
    have h1 : (i₁ * A + j₁ * B) % A = (j₁ * B) % A := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
    have h2 : (i₂ * A + j₂ * B) % A = (j₂ * B) % A := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
    rw [Nat.ModEq, ← h1, ← h2, heq]
  have hj_mod : j₁ ≡ j₂ [MOD A] := by
    rw [mul_comm j₁ B, mul_comm j₂ B] at hmod
    exact Nat.ModEq.cancel_left_of_coprime h.coprime_two_pow_pred_succ hmod
  have hj_eq : j₁ = j₂ := by
    rw [← Nat.mod_eq_of_lt hj₁, ← Nat.mod_eq_of_lt hj₂]; exact hj_mod
  subst hj_eq
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (Nat.add_right_cancel heq), rfl⟩

/-- **Weighted monomial basis of $\mathcal{L}(m P_\infty)$**: for every $m \in \mathbb{N}$, the
monomials $\{x^i y^j : j < 2^{n-1},\; i \cdot 2^{n-1} + j (2^n + 1) \le m\}$ form a $k$-basis of
$\mathcal{L}(m P_\infty)$. -/
theorem hasWeightedMonomialBasis_inftyPlace :
    h.inftyPlace.HasWeightedMonomialBasis (2 ^ (n - 1)) (2 ^ n + 1) x y := by
  classical
  rw [Place.hasWeightedMonomialBasis_iff]
  intro m
  set A := 2 ^ (n - 1)
  set B := 2 ^ n + 1
  have hA_pos : 0 < A := Nat.two_pow_pos (n - 1)
  let I := {p : ℕ × ℕ // p.2 < A ∧ p.1 * A + p.2 * B ≤ m}
  let fam : I → F := fun p ↦ x ^ p.1.1 * y ^ p.1.2
  have hfam_ne : ∀ p : I, fam p ≠ 0 := fun p ↦
    mul_ne_zero (pow_ne_zero _ h.transcendental_x.ne_zero)
      (pow_ne_zero _ h.transcendental_y.ne_zero)
  have hlin : LinearIndependent k fam :=
    h.inftyPlace.linearIndependent_of_injective_ord hfam_ne fun p q hpq ↦ by
      dsimp only [fam] at hpq
      rw [h.ord_inftyPlace_monomial, h.ord_inftyPlace_monomial, neg_inj, Nat.cast_inj] at hpq
      obtain ⟨h1, h2⟩ := h.weight_inj p.2.1 q.2.1 hpq
      exact Subtype.ext (Prod.ext h1 h2)
  have hspan_le : Submodule.span k (Set.range fam) ≤
      riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, mem_riemannRochSpace_zsmul_ofPoint_iff (hfam_ne p)]
    refine ⟨?_, fun Q hQ ↦ Q.mem_integers_iff_ord_nonneg.mp
      (mul_mem (pow_mem (h.x_mem_integers_of_ne_inftyPlace hQ) _)
        (pow_mem (h.y_mem_integers_of_ne_inftyPlace hQ) _))⟩
    dsimp only [fam]
    rw [h.ord_inftyPlace_monomial, neg_le_neg_iff]
    exact_mod_cast p.2.2
  refine ⟨hlin, ?_⟩
  set S_m : Finset (ℕ × ℕ) :=
    (Finset.range (m / A + 1) ×ˢ Finset.range A).filter fun p ↦ p.1 * A + p.2 * B ≤ m
  have hmem_Sm : ∀ p : ℕ × ℕ, p ∈ S_m ↔ p.2 < A ∧ p.1 * A + p.2 * B ≤ m := fun p ↦ by
    simp only [S_m, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h2, h3⟩, fun ⟨h2, h3⟩ ↦ ⟨⟨?_, h2⟩, h3⟩⟩
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hA_pos).mpr
      ((Nat.le_add_right (p.1 * A) (p.2 * B)).trans h3))
  let eI : I ≃ {p : ℕ × ℕ // p ∈ S_m} :=
    Equiv.subtypeEquivRight fun p ↦ (hmem_Sm p).symm
  let _ : Fintype I := Fintype.ofEquiv {p : ℕ × ℕ // p ∈ S_m} eI.symm
  have hcard_I : Fintype.card I = S_m.card := by
    rw [Fintype.card_of_bijective eI.bijective, Fintype.card_coe]
  let w : ℕ × ℕ → ℕ := fun p ↦ p.1 * A + p.2 * B
  have hw_inj : Set.InjOn w (S_m : Set (ℕ × ℕ)) := fun p hp q hq hpq ↦ by
    obtain ⟨h1, h2⟩ := h.weight_inj ((hmem_Sm p).mp hp).1 ((hmem_Sm q).mp hq).1 hpq
    exact Prod.ext h1 h2
  have himg : S_m.image w =
      (Finset.Iic m).filter (· ∈ weierstrassSemigroup h.inftyPlace) := by
    ext r
    simp only [Finset.mem_image, hmem_Sm, Finset.mem_filter, Finset.mem_Iic,
      h.weierstrassSemigroup_inftyPlace]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨_, hij⟩, rfl⟩
      refine ⟨hij, ?_⟩
      rw [show w (i, j) = i • A + j • B by simp [w, smul_eq_mul]]
      exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (by simp [A])) i)
        (nsmul_mem (AddSubmonoid.subset_closure (by simp [B])) j)
    · rintro ⟨hrm, hrS⟩
      obtain ⟨i₀, j₀, rfl⟩ : ∃ i₀ j₀ : ℕ, r = i₀ * A + j₀ * B := by
        clear hrm
        induction hrS using AddSubmonoid.closure_induction with
        | mem z hz =>
          rcases hz with rfl | rfl
          · exact ⟨1, 0, by simp [A]⟩
          · exact ⟨0, 1, by simp [B]⟩
        | zero => exact ⟨0, 0, by simp⟩
        | add z₁ z₂ _ _ ih₁ ih₂ =>
          obtain ⟨i₁, j₁, rfl⟩ := ih₁
          obtain ⟨i₂, j₂, rfl⟩ := ih₂
          exact ⟨i₁ + i₂, j₁ + j₂, by ring⟩
      have heq : (i₀ + (j₀ / A) * B) * A + (j₀ % A) * B = i₀ * A + j₀ * B := by
        conv_rhs => rw [← Nat.div_add_mod j₀ A]
        ring
      exact ⟨(i₀ + (j₀ / A) * B, j₀ % A), ⟨Nat.mod_lt _ hA_pos, heq ▸ hrm⟩, heq⟩
  have hgaps : (Finset.Iic m).filter (· ∉ weierstrassSemigroup h.inftyPlace) =
      h.inftyPlace.gapNumbersUpTo m := by
    ext r
    rw [Finset.mem_filter, Finset.mem_Iic, mem_weierstrassSemigroup_iff,
      Place.mem_gapNumbersUpTo_iff, Place.isGap_iff_not_isPoleNumber]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exact absurd h.inftyPlace.isPoleNumber_zero h2
    · exact hpos
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Iic m)
    (· ∈ weierstrassSemigroup h.inftyPlace)
  rw [Nat.card_Iic, hgaps] at hpart
  have hdim := h.inftyPlace.card_gapNumbersUpTo_add_dim h.isFunctionField h.isIntegrallyClosedIn
    h.degree_inftyPlace m
  have hcard_eq : Fintype.card I =
      Module.finrank k (riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace)) := by
    rw [hcard_I, ← Finset.card_image_of_injOn hw_inj, himg, ← Divisor.dim_def]
    omega
  have := finiteDimensional_riemannRochSpace h.isFunctionField
    ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace)
  exact Submodule.eq_of_le_of_finrank_eq hspan_le ((finrank_span_eq_card hlin).trans hcard_eq)

/-- For $m < 2^{n-1}$, $\mathcal{L}(m P_\infty) = k \cdot 1$. -/
theorem riemannRochSpace_inftyPlace_of_lt {m : ℕ} (hm : m < 2 ^ (n - 1)) :
    riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) =
      Submodule.span k {(1 : F)} := by
  rw [← h.hasWeightedMonomialBasis_inftyPlace.span_eq m]
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_singleton_iff]
  have h2n := h.two_pow_eq_two_mul_pred
  refine ⟨?_, fun hz ↦ ⟨⟨(0, 0), Nat.two_pow_pos _, by simp⟩, by simp [hz]⟩⟩
  rintro ⟨⟨⟨i, j⟩, _, hij⟩, rfl⟩
  dsimp only at hij
  rw [h2n] at hij
  have hi0 : i = 0 := by
    by_contra hi
    have := Nat.mul_le_mul_right (2 ^ (n - 1)) (Nat.pos_of_ne_zero hi)
    omega
  have hj0 : j = 0 := by
    by_contra hj
    have := Nat.mul_le_mul_right (2 * 2 ^ (n - 1) + 1) (Nat.pos_of_ne_zero hj)
    omega
  subst hi0 hj0; simp

/-- For $2^{n-1} \le m < 2^n$, $\mathcal{L}(m P_\infty)$ is spanned over $k$ by $\{1, x\}$. -/
theorem riemannRochSpace_inftyPlace_half {m : ℕ} (hm₁ : 2 ^ (n - 1) ≤ m) (hm₂ : m < 2 ^ n) :
    riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) =
      Submodule.span k {(1 : F), x} := by
  rw [← h.hasWeightedMonomialBasis_inftyPlace.span_eq m]
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h2n := h.two_pow_eq_two_mul_pred
  constructor
  · rintro ⟨⟨⟨i, j⟩, _, hij⟩, rfl⟩
    dsimp only at hij
    rw [h2n] at hij hm₂
    have hj0 : j = 0 := by
      by_contra hj
      have := Nat.mul_le_mul_right (2 * 2 ^ (n - 1) + 1) (Nat.pos_of_ne_zero hj)
      omega
    subst hj0
    have hi2 : i < 2 := by
      by_contra! hi
      have := Nat.mul_le_mul_right (2 ^ (n - 1)) hi
      omega
    interval_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨⟨(0, 0), Nat.two_pow_pos _, by simp⟩, by simp⟩
    · exact ⟨⟨(1, 0), Nat.two_pow_pos _, by simpa⟩, by simp⟩

/-- Membership in $\mathcal{L}(m P_\infty)$ for $2^{n-1} \le m < 2^n$: every element has the form
$a x + b$ with $a, b \in k$. -/
theorem mem_riemannRochSpace_inftyPlace_half_iff {m : ℕ} (hm₁ : 2 ^ (n - 1) ≤ m)
    (hm₂ : m < 2 ^ n) {f : F} :
    f ∈ riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint h.inftyPlace) ↔
      ∃ a b : k, f = algebraMap k F a * x + algebraMap k F b := by
  rw [h.riemannRochSpace_inftyPlace_half hm₁ hm₂, Submodule.mem_span_pair]
  refine ⟨fun ⟨b, a, hf⟩ ↦ ⟨a, b, ?_⟩, fun ⟨a, b, hf⟩ ↦ ⟨b, a, ?_⟩⟩
  · rw [← hf, Algebra.smul_def, Algebra.smul_def, mul_one, add_comm]
  · rw [hf, Algebra.smul_def, Algebra.smul_def, mul_one, add_comm]

/-- For $m = 2^n$, $\mathcal{L}(2^n P_\infty)$ is spanned over $k$ by $\{1, x, x^2\}$. -/
theorem riemannRochSpace_inftyPlace_two_pow :
    riemannRochSpace (((2 ^ n : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) =
      Submodule.span k {(1 : F), x, x ^ 2} := by
  rw [← h.hasWeightedMonomialBasis_inftyPlace.span_eq (2 ^ n)]
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h2n := h.two_pow_eq_two_mul_pred
  have hA_pos : 0 < 2 ^ (n - 1) := Nat.two_pow_pos _
  constructor
  · rintro ⟨⟨⟨i, j⟩, _, hij⟩, rfl⟩
    dsimp only at hij
    rw [h2n] at hij
    have hj0 : j = 0 := by
      by_contra hj
      have := Nat.mul_le_mul_right (2 * 2 ^ (n - 1) + 1) (Nat.pos_of_ne_zero hj)
      omega
    subst hj0
    have hi3 : i < 3 := by
      by_contra! hi
      have := Nat.mul_le_mul_right (2 ^ (n - 1)) hi
      omega
    interval_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨(0, 0), hA_pos, by simp⟩, by simp⟩
    · exact ⟨⟨(1, 0), hA_pos, by omega⟩, by simp⟩
    · exact ⟨⟨(2, 0), hA_pos, by omega⟩, by simp⟩

/-- For $m = 2^n + 1$, $\mathcal{L}((2^n + 1) P_\infty)$ is spanned over $k$ by
$\{1, x, x^2, y\}$. -/
theorem riemannRochSpace_inftyPlace_succ_two_pow :
    riemannRochSpace (((2 ^ n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) =
      Submodule.span k {(1 : F), x, x ^ 2, y} := by
  rw [← h.hasWeightedMonomialBasis_inftyPlace.span_eq (2 ^ n + 1)]
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h2n := h.two_pow_eq_two_mul_pred
  have hA2 := h.two_le_two_pow_pred
  constructor
  · rintro ⟨⟨⟨i, j⟩, _, hij⟩, rfl⟩
    dsimp only at hij
    rw [h2n] at hij
    have hj2 : j < 2 := by
      by_contra! hj
      have := Nat.mul_le_mul_right (2 * 2 ^ (n - 1) + 1) hj
      omega
    interval_cases j
    · have hi3 : i < 3 := by
        by_contra! hi
        have := Nat.mul_le_mul_right (2 ^ (n - 1)) hi
        omega
      interval_cases i <;> simp
    · have hi0 : i = 0 := by
        by_contra hi
        have := Nat.mul_le_mul_right (2 ^ (n - 1)) (Nat.pos_of_ne_zero hi)
        omega
      subst hi0; simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨(0, 0), by omega, by simp⟩, by simp⟩
    · exact ⟨⟨(1, 0), by omega, by omega⟩, by simp⟩
    · exact ⟨⟨(2, 0), by omega, by omega⟩, by simp⟩
    · exact ⟨⟨(0, 1), by omega, by omega⟩, by simp⟩

/-- Membership in $\mathcal{L}((2^n + 1) P_\infty)$: every element has the form
$E y + A x^2 + B x + c$ with $E, A, B, c \in k$. -/
theorem mem_riemannRochSpace_inftyPlace_succ_two_pow_iff {f : F} :
    f ∈ riemannRochSpace (((2 ^ n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace) ↔
      ∃ E A B c : k,
        f = algebraMap k F E * y + algebraMap k F A * x ^ 2 +
          algebraMap k F B * x + algebraMap k F c := by
  rw [h.riemannRochSpace_inftyPlace_succ_two_pow, Submodule.mem_span_insert]
  simp only [Submodule.mem_span_insert, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, _, ⟨B, _, ⟨A, _, ⟨E, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨E, A, B, c, ?_⟩
    simp only [Algebra.smul_def]; ring
  · rintro ⟨E, A, B, c, rfl⟩
    refine ⟨c, algebraMap k F B * x + (algebraMap k F A * x ^ 2 + algebraMap k F E * y),
      ⟨B, algebraMap k F A * x ^ 2 + algebraMap k F E * y,
        ⟨A, algebraMap k F E * y, ⟨E, by rw [Algebra.smul_def]⟩,
          by simp only [Algebra.smul_def]⟩,
        by simp only [Algebra.smul_def]⟩,
      by simp only [Algebra.smul_def]; ring⟩

/-! ### 3. Weierstrass Semigroups of Finite Rational Places $P_{a,b}$ -/

omit h in
private theorem ord_eval_abdonTorresPoly_of_ord_pos {Q : Place k F} {z : F} (hz : 0 < Q.ord z)
    {m : ℕ} (hm : 1 ≤ m) : Q.ord ((abdonTorresPoly F m).eval z) = Q.ord z := by
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Q.ord_zero] at hz; omega
  rw [eval_abdonTorresPoly]
  have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
  have heq := Q.ord_sum_eq_of_forall_lt (f := fun j ↦ z ^ (2 ^ j)) h0 (by simpa using hz0)
    fun j _ hj0 ↦ by
      rw [pow_zero, pow_one, Q.ord_pow]
      have h2j : 1 < 2 ^ j := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hj0)
        have := Nat.two_pow_pos r; rw [pow_succ]; omega
      calc Q.ord z = 1 * Q.ord z := (one_mul _).symm
        _ < ((2 ^ j : ℕ) : ℤ) * Q.ord z :=
          mul_lt_mul_of_pos_right (by exact_mod_cast h2j) hz
  simpa using heq

private theorem ord_inftyPlace_y_add {r : F}
    (hr : r ∈ riemannRochSpace (((2 ^ n : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace)) :
    h.inftyPlace.ord (y + r) = -((2 ^ n + 1 : ℕ) : ℤ) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [h.ord_inftyPlace_y]
  · have hr_ord : -((2 ^ n : ℕ) : ℤ) ≤ h.inftyPlace.ord r :=
      ((mem_riemannRochSpace_zsmul_ofPoint_iff hr0).mp hr).1
    have hlt : h.inftyPlace.ord y < h.inftyPlace.ord r := by
      rw [h.ord_inftyPlace_y]; omega
    rw [h.inftyPlace.ord_add_eq_min_of_ord_ne h.transcendental_y.ne_zero hr0 hlt.ne,
      min_eq_left hlt.le, h.ord_inftyPlace_y]

omit h in
/-- The tangent-line function $t_{a,b} = (y - b) - a^{2^n} (x - a)$ at $(a, b) \in k^2$. -/
noncomputable def tangentLineFun (_h : IsAbdonTorresCoordinates k n x y) (a b : k) : F :=
  (y - algebraMap k F b) - algebraMap k F (a ^ (2 ^ n)) * (x - algebraMap k F a)

/-- Definitional formula for `IsAbdonTorresCoordinates.tangentLineFun`. -/
theorem tangentLineFun_def (a b : k) :
    h.tangentLineFun a b =
      (y - algebraMap k F b) - algebraMap k F (a ^ (2 ^ n)) * (x - algebraMap k F a) := by rfl

private theorem ord_inftyPlace_tangentLineFun (a b : k) :
    h.inftyPlace.ord (h.tangentLineFun a b) = -((2 ^ n + 1 : ℕ) : ℤ) := by
  rw [h.tangentLineFun_def, show (y - algebraMap k F b) -
      algebraMap k F (a ^ (2 ^ n)) * (x - algebraMap k F a) =
      y + (algebraMap k F (-a ^ (2 ^ n)) * x +
        algebraMap k F (a ^ (2 ^ n) * a - b)) by push_cast; ring]
  refine h.ord_inftyPlace_y_add (riemannRochSpace_mono ?_
    ((h.mem_riemannRochSpace_inftyPlace_half_iff le_rfl
      (by rw [h.two_pow_eq_two_mul_pred]; have := h.two_le_two_pow_pred; omega)).mpr ⟨_, _, rfl⟩))
  rw [WeilDivisor.le_iff]
  intro Q
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
  rcases eq_or_ne Q h.inftyPlace with rfl | hQ
  · rw [WeilDivisor.coeff_ofPoint_self, mul_one, mul_one, h.two_pow_eq_two_mul_pred]
    exact_mod_cast (by omega : 2 ^ (n - 1) ≤ 2 * 2 ^ (n - 1))
  · simp [WeilDivisor.coeff_ofPoint_of_ne hQ]

/-- The tangent-line function $t_{a,b}$ is nonzero in $F$. -/
theorem tangentLineFun_ne_zero (a b : k) : h.tangentLineFun a b ≠ 0 := fun h0 ↦ by
  have hord := h.ord_inftyPlace_tangentLineFun a b
  rw [h0, Place.ord_zero] at hord
  have hpos : (0 : ℤ) < ((2 ^ n + 1 : ℕ) : ℤ) := by positivity
  linarith

private theorem ord_affinePlace_tangentLineFun {a b : k} (ha : a ≠ 0)
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    (h.affinePlace hb).ord (h.tangentLineFun a b) = 2 := by
  have := h.char_two; have := h.charP_top
  set P := h.affinePlace hb
  set w : F := y - algebraMap k F b
  set dx : F := x - algebraMap k F a
  have hdx0 : dx ≠ 0 := fun h0 ↦
    h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a)
  have hdx_ord : P.ord dx = 1 := h.ord_affinePlace_x_sub_C hb
  have hw_ge : 1 ≤ P.ord w := h.one_le_ord_affinePlace_y_sub_C hb
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, P.ord_zero] at hw_ge; omega
  have hx_eq : x = dx + algebraMap k F a := by dsimp only [dx]; ring
  have heval_w : (abdonTorresPoly F n).eval w =
      dx ^ (2 ^ n + 1) + algebraMap k F a * dx ^ (2 ^ n) +
        algebraMap k F (a ^ (2 ^ n)) * dx := by
    rw [eval_abdonTorresPoly_sub, h.eval_equation,
      ← map_abdonTorresPoly (algebraMap k F), eval_map_apply, hb, map_pow, hx_eq,
      pow_succ (dx + algebraMap k F a) (2 ^ n), add_pow_expChar_pow dx _ 2 n, map_pow,
      pow_succ dx (2 ^ n), pow_succ (algebraMap k F a) (2 ^ n)]
    ring
  set rdx : F := dx ^ (2 ^ n + 1) + algebraMap k F a * dx ^ (2 ^ n)
  have ha_ne : algebraMap k F a ≠ 0 := (_root_.map_ne_zero _).mpr ha
  have haq_ne : algebraMap k F (a ^ (2 ^ n)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (pow_ne_zero _ ha)
  have h1_ord : P.ord (dx ^ (2 ^ n + 1)) = ((2 ^ n + 1 : ℕ) : ℤ) := by
    rw [P.ord_pow, hdx_ord, mul_one]
  have h2_ord : P.ord (algebraMap k F a * dx ^ (2 ^ n)) = ((2 ^ n : ℕ) : ℤ) := by
    rw [P.ord_mul ha_ne (pow_ne_zero _ hdx0), P.ord_algebraMap, zero_add, P.ord_pow, hdx_ord,
      mul_one]
  have h4 := h.four_le_two_pow
  have hrdx_ne : rdx ≠ 0 := fun h0 ↦ by
    have hord := P.ord_add_eq_min_of_ord_ne (pow_ne_zero (2 ^ n + 1) hdx0)
      (mul_ne_zero ha_ne (pow_ne_zero (2 ^ n) hdx0)) (by rw [h1_ord, h2_ord]; omega)
    rw [show dx ^ (2 ^ n + 1) + algebraMap k F a * dx ^ (2 ^ n) = rdx from rfl,
      h0, P.ord_zero, h1_ord, h2_ord] at hord
    omega
  have hrdx_ord : P.ord rdx = ((2 ^ n : ℕ) : ℤ) := by
    dsimp only [rdx]
    rw [P.ord_add_eq_min_of_ord_ne (pow_ne_zero _ hdx0)
      (mul_ne_zero ha_ne (pow_ne_zero _ hdx0)) (by rw [h1_ord, h2_ord]; omega), h1_ord, h2_ord]
    omega
  have haqdx_ord : P.ord (algebraMap k F (a ^ (2 ^ n)) * dx) = 1 := by
    rw [P.ord_mul haq_ne hdx0, P.ord_algebraMap, zero_add, hdx_ord]
  have hw_ord : P.ord w = 1 := by
    rw [← ord_eval_abdonTorresPoly_of_ord_pos (by omega : 0 < P.ord w) h.one_le, heval_w,
      P.ord_add_eq_min_of_ord_ne hrdx_ne (mul_ne_zero haq_ne hdx0)
        (by rw [hrdx_ord, haqdx_ord]; omega), hrdx_ord, haqdx_ord]
    omega
  set sw : F := ∑ j ∈ Finset.Ico 1 n, w ^ (2 ^ j)
  have hpoly_split : (abdonTorresPoly F n).eval w = w + sw := by
    rw [eval_abdonTorresPoly, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot h.one_le,
      pow_zero, pow_one]
  have htan_eq : h.tangentLineFun a b = sw + rdx := by
    rw [h.tangentLineFun_def, CharTwo.sub_eq_add]
    have hsum : w + sw = rdx + algebraMap k F (a ^ (2 ^ n)) * dx :=
      hpoly_split.symm.trans heval_w
    calc w + algebraMap k F (a ^ (2 ^ n)) * dx
        = (w + sw) + sw + algebraMap k F (a ^ (2 ^ n)) * dx := by
          rw [add_assoc w sw sw, CharTwo.add_self_eq_zero, add_zero]
      _ = (rdx + algebraMap k F (a ^ (2 ^ n)) * dx) + sw +
          algebraMap k F (a ^ (2 ^ n)) * dx := by rw [hsum]
      _ = sw + rdx + (algebraMap k F (a ^ (2 ^ n)) * dx +
          algebraMap k F (a ^ (2 ^ n)) * dx) := by ring
      _ = sw + rdx := by rw [CharTwo.add_self_eq_zero, add_zero]
  have h1_mem : 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨le_rfl, h.two_le⟩
  have hsw_ord : P.ord sw = 2 := by
    have heq := P.ord_sum_eq_of_forall_lt (s := Finset.Ico 1 n) (f := fun j ↦ w ^ (2 ^ j))
      h1_mem (pow_ne_zero _ hw0) fun j hj hj1 ↦ by
        rw [pow_one, P.ord_pow, P.ord_pow, hw_ord, mul_one, mul_one]
        have hj2 : 2 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
        have h4j : 4 ≤ 2 ^ j := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj2
          simpa [pow_add] using Nat.mul_le_mul_left 4 (Nat.two_pow_pos r)
        exact_mod_cast (by omega : 2 < 2 ^ j)
    rw [heq, pow_one, P.ord_pow, hw_ord]; ring
  have hsw_ne : sw ≠ 0 := fun h0 ↦ by rw [h0, P.ord_zero] at hsw_ord; omega
  rw [htan_eq, P.ord_add_eq_min_of_ord_ne hsw_ne hrdx_ne
    (by rw [hsw_ord, hrdx_ord]; omega), hsw_ord, hrdx_ord]
  omega

/-- **Principal divisor of the tangent-line function $t_{a,b}$**: for $a \ne 0$ with
$h(b) = a^{2^n + 1}$, there exists an effective divisor $E \ge 0$ disjoint from
$\{P_{a,b}, P_\infty\}$ such that $(t_{a,b}) = 2 P_{a,b} + E - (2^n + 1) P_\infty$. -/
theorem principal_tangentLineFun {a b : k} (ha : a ≠ 0)
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    ∃ E : Divisor k F,
      0 ≤ E ∧
      E.coeff (h.affinePlace hb) = 0 ∧
      E.coeff h.inftyPlace = 0 ∧
      Divisor.principal h.isFunctionField (Units.mk0 (h.tangentLineFun a b)
        (h.tangentLineFun_ne_zero a b)) =
        2 • WeilDivisor.ofPoint (h.affinePlace hb) + E -
          ((2 ^ n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace := by
  set u := Units.mk0 (h.tangentLineFun a b) (h.tangentLineFun_ne_zero a b)
  set P := h.affinePlace hb
  have hP_ord : P.ord (h.tangentLineFun a b) = 2 := h.ord_affinePlace_tangentLineFun ha hb
  let E : Divisor k F :=
    Divisor.principal h.isFunctionField u - 2 • WeilDivisor.ofPoint P +
      ((2 ^ n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint h.inftyPlace
  have hEP : E.coeff P = 0 := by
    dsimp only [E, u]
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, Divisor.coeff_principal,
      Units.val_mk0, hP_ord, WeilDivisor.coeff_nsmul, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_ofPoint_of_ne (h.affinePlace_ne_inftyPlace hb)]
    norm_num
  have hEinf : E.coeff h.inftyPlace = 0 := by
    dsimp only [E, u]
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, Divisor.coeff_principal,
      Units.val_mk0, h.ord_inftyPlace_tangentLineFun a b, WeilDivisor.coeff_nsmul,
      WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_ofPoint_of_ne (h.affinePlace_ne_inftyPlace hb).symm]
    ring
  refine ⟨E, (WeilDivisor.nonneg_iff E).mpr fun Q ↦ ?_, hEP, hEinf, by dsimp only [E]; abel⟩
  by_cases hQP : Q = P
  · rw [hQP, hEP]
  · by_cases hQinf : Q = h.inftyPlace
    · rw [hQinf, hEinf]
    · dsimp only [E, u]
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, Divisor.coeff_principal,
        Units.val_mk0, WeilDivisor.coeff_nsmul, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne hQP, WeilDivisor.coeff_ofPoint_of_ne hQinf,
        mul_zero, mul_zero, sub_zero, add_zero, h.tangentLineFun_def]
      exact Q.mem_integers_iff_ord_nonneg.mp <|
        sub_mem (sub_mem (h.y_mem_integers_of_ne_inftyPlace hQinf) (Q.algebraMap_mem_integers b))
          (mul_mem (Q.algebraMap_mem_integers _)
            (sub_mem (h.x_mem_integers_of_ne_inftyPlace hQinf) (Q.algebraMap_mem_integers a)))

omit h in
/-- The auxiliary function
$f_{a,b} = y + a^{2 \cdot 2^n} x^2 + a^{2^n} x + (b + a^{2 \cdot 2^n + 2} + a^{2^n + 1})$ whose
principal divisor over $\mathbb{F}_{(2^n)^2}$ is $(2^n + 1)(P_{a,b} - P_\infty)$. -/
noncomputable def affinePrincipalFun (_h : IsAbdonTorresCoordinates k n x y) (a b : k) : F :=
  y + algebraMap k F (a ^ (2 * 2 ^ n)) * x ^ 2 +
    algebraMap k F (a ^ (2 ^ n)) * x +
    algebraMap k F (b + a ^ (2 * 2 ^ n + 2) + a ^ (2 ^ n + 1))

/-- Definitional formula for `IsAbdonTorresCoordinates.affinePrincipalFun`. -/
theorem affinePrincipalFun_def (a b : k) :
    h.affinePrincipalFun a b =
      y + algebraMap k F (a ^ (2 * 2 ^ n)) * x ^ 2 +
        algebraMap k F (a ^ (2 ^ n)) * x +
        algebraMap k F (b + a ^ (2 * 2 ^ n + 2) + a ^ (2 ^ n + 1)) := by rfl

private theorem affinePrincipalFun_eq_centered (a b : k) :
    h.affinePrincipalFun a b =
      (y - algebraMap k F b) +
        algebraMap k F (a ^ (2 * 2 ^ n)) * (x - algebraMap k F a) ^ 2 +
        algebraMap k F (a ^ (2 ^ n)) * (x - algebraMap k F a) := by
  have := h.char_two; have := h.charP_top
  rw [h.affinePrincipalFun_def, CharTwo.sub_eq_add, CharTwo.sub_eq_add,
    add_pow_expChar x (algebraMap k F a) 2, ← map_pow, map_add, map_add]
  have h1 : algebraMap k F (a ^ (2 * 2 ^ n + 2)) =
      algebraMap k F (a ^ (2 * 2 ^ n)) * algebraMap k F (a ^ 2) := by
    rw [← map_mul, ← pow_add]
  have h2 : algebraMap k F (a ^ (2 ^ n + 1)) =
      algebraMap k F (a ^ (2 ^ n)) * algebraMap k F a := by
    rw [← map_mul, ← pow_succ]
  rw [h1, h2]
  ring

private theorem ord_inftyPlace_affinePrincipalFun (a b : k) :
    h.inftyPlace.ord (h.affinePrincipalFun a b) = -((2 ^ n + 1 : ℕ) : ℤ) := by
  rw [h.affinePrincipalFun_def, add_assoc y, add_assoc y]
  refine h.ord_inftyPlace_y_add ?_
  rw [h.riemannRochSpace_inftyPlace_two_pow]
  have h1 : (1 : F) ∈ Submodule.span k {(1 : F), x, x ^ 2} :=
    Submodule.subset_span (by simp)
  have hx : x ∈ Submodule.span k {(1 : F), x, x ^ 2} :=
    Submodule.subset_span (by simp)
  have hx2 : x ^ 2 ∈ Submodule.span k {(1 : F), x, x ^ 2} :=
    Submodule.subset_span (by simp)
  have hsmul (c : k) {z : F} (hz : z ∈ Submodule.span k {(1 : F), x, x ^ 2}) :
      algebraMap k F c * z ∈ Submodule.span k {(1 : F), x, x ^ 2} := by
    rw [← Algebra.smul_def]; exact Submodule.smul_mem _ c hz
  refine add_mem (add_mem (hsmul _ hx2) (hsmul _ hx)) ?_
  rw [← mul_one (algebraMap k F _)]
  exact hsmul (b + a ^ (2 * 2 ^ n + 2) + a ^ (2 ^ n + 1)) h1

/-- The auxiliary function $f_{a,b}$ is nonzero in $F$. -/
theorem affinePrincipalFun_ne_zero (a b : k) : h.affinePrincipalFun a b ≠ 0 := fun h0 ↦ by
  have hord := h.ord_inftyPlace_affinePrincipalFun a b
  rw [h0, Place.ord_zero] at hord
  have hpos : (0 : ℤ) < ((2 ^ n + 1 : ℕ) : ℤ) := by positivity
  linarith

omit h in
private theorem valuation_algebraMap_mul_lt_one {Q : Place k F} (c : k) {z : F}
    (hz : Q.valuation z < 1) : Q.valuation (algebraMap k F c * z) < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [map_mul, Q.valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap c)
      ((_root_.map_ne_zero _).mpr hc), one_mul]
    exact hz

omit h in
private theorem valuation_sq_lt_one {Q : Place k F} {z : F} (hz : Q.valuation z < 1) :
    Q.valuation (z ^ 2) < 1 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · rw [Q.valuation_lt_one_iff_ord_pos (pow_ne_zero 2 hz0), Q.ord_pow]
    have := (Q.valuation_lt_one_iff_ord_pos hz0).mp hz
    omega

section FiniteFieldSemigroups

variable [Finite k] (hk : Nat.card k = (2 ^ n) ^ 2)
include hk

/-- Over $\mathbb{F}_{(2^n)^2}$, for $(a, b) \in k^2$ with $h(b) = a^{2^n + 1}$,
$h(f_{a,b}) = (x - a)^{2^n + 1}$. -/
theorem eval_abdonTorresPoly_affinePrincipalFun {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    (abdonTorresPoly F n).eval (h.affinePrincipalFun a b) =
      (x - algebraMap k F a) ^ (2 ^ n + 1) := by
  have := h.char_two; have := h.charP_top
  let _ : Fintype k := Fintype.ofFinite k
  have ha_card : a ^ ((2 ^ n) ^ 2) = a := by
    rw [← hk, ← Fintype.card_eq_nat_card]; exact FiniteField.pow_card a
  set u : F := algebraMap k F (a ^ (2 ^ n)) * x
  have hu2 : algebraMap k F (a ^ (2 * 2 ^ n)) * x ^ 2 = u ^ 2 := by
    dsimp only [u]; rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (2 ^ n) 2]
  have hsplit : h.affinePrincipalFun a b =
      y + (u ^ 2 + u) +
        algebraMap k F (b + ((a ^ (2 ^ n + 1)) ^ 2 + a ^ (2 ^ n + 1))) := by
    rw [h.affinePrincipalFun_def, hu2, ← pow_mul, show (2 ^ n + 1) * 2 = 2 * 2 ^ n + 2 by ring,
      add_assoc b]
    dsimp only [u]
    ring
  rw [hsplit, eval_abdonTorresPoly_add, eval_abdonTorresPoly_add, h.eval_equation,
    eval_abdonTorresPoly_sq_add_self h.one_le u,
    ← map_abdonTorresPoly (algebraMap k F), eval_map_apply,
    eval_abdonTorresPoly_add, hb, eval_abdonTorresPoly_sq_add_self h.one_le,
    pow_succ_two_pow_pow_add_self hk a, add_zero]
  have huq : u ^ (2 ^ n) = algebraMap k F a * x ^ (2 ^ n) := by
    dsimp only [u]; rw [mul_pow, ← map_pow, ← pow_mul, ← sq, ha_card]
  rw [huq, CharTwo.sub_eq_add, pow_succ (x + algebraMap k F a) (2 ^ n),
    add_pow_expChar_pow x (algebraMap k F a) 2 n, pow_succ x (2 ^ n),
    map_pow, pow_succ (algebraMap k F a) (2 ^ n)]
  dsimp only [u]
  rw [map_pow]
  ring

/-- **Principal divisor of $f_{a,b}$**: over $\mathbb{F}_{(2^n)^2}$, for every $(a, b) \in k^2$
with $h(b) = a^{2^n + 1}$, $(f_{a,b}) = (2^n + 1)(P_{a,b} - P_\infty)$. -/
theorem principal_affinePrincipalFun {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    Divisor.principal h.isFunctionField
      (Units.mk0 (h.affinePrincipalFun a b) (h.affinePrincipalFun_ne_zero a b)) =
      ((2 ^ n + 1 : ℕ) : ℤ) •
        (WeilDivisor.ofPoint (h.affinePlace hb) - WeilDivisor.ofPoint h.inftyPlace) := by
  set P := h.affinePlace hb
  set f := h.affinePrincipalFun a b
  have hf0 : f ≠ 0 := h.affinePrincipalFun_ne_zero a b
  have hv_x : P.valuation (x - algebraMap k F a) < 1 := h.valuation_affinePlace_x_sub_C_lt_one hb
  have hv_y : P.valuation (y - algebraMap k F b) < 1 := h.valuation_affinePlace_y_sub_C_lt_one hb
  have hv_f : P.valuation f < 1 := by
    dsimp only [f]; rw [h.affinePrincipalFun_eq_centered]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hv_y
      (valuation_algebraMap_mul_lt_one _ (valuation_sq_lt_one hv_x)))
      (valuation_algebraMap_mul_lt_one _ hv_x)
  have hP_pos : 0 < P.ord f := (P.valuation_lt_one_iff_ord_pos hf0).mp hv_f
  have hP_ord : P.ord f = ((2 ^ n + 1 : ℕ) : ℤ) := by
    rw [← ord_eval_abdonTorresPoly_of_ord_pos hP_pos h.one_le,
      h.eval_abdonTorresPoly_affinePrincipalFun hk hb, P.ord_pow,
      h.ord_affinePlace_x_sub_C hb, mul_one]
  have hQ_ord : ∀ Q : Place k F, Q ≠ h.inftyPlace → Q ≠ P → Q.ord f = 0 := by
    intro Q hQinf hQP
    have hf_int : f ∈ Q.integers := by
      dsimp only [f]; rw [h.affinePrincipalFun_def]
      exact add_mem (add_mem (add_mem (h.y_mem_integers_of_ne_inftyPlace hQinf)
        (mul_mem (Q.algebraMap_mem_integers _)
          (pow_mem (h.x_mem_integers_of_ne_inftyPlace hQinf) 2)))
        (mul_mem (Q.algebraMap_mem_integers _) (h.x_mem_integers_of_ne_inftyPlace hQinf)))
        (Q.algebraMap_mem_integers _)
    have hnn := Q.mem_integers_iff_ord_nonneg.mp hf_int
    by_contra hne
    have hpos : 0 < Q.ord f := lt_of_le_of_ne hnn (Ne.symm hne)
    have hx_pos : 0 < Q.ord (x - algebraMap k F a) := by
      have hev := ord_eval_abdonTorresPoly_of_ord_pos hpos h.one_le
      rw [h.eval_abdonTorresPoly_affinePrincipalFun hk hb, Q.ord_pow] at hev
      have hpos' : 0 < ((2 ^ n + 1 : ℕ) : ℤ) * Q.ord (x - algebraMap k F a) := hev ▸ hpos
      exact pos_of_mul_pos_right hpos' (by positivity)
    have hdx0 : x - algebraMap k F a ≠ 0 := fun h0 ↦
      h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a)
    have hvQ_x : Q.valuation (x - algebraMap k F a) < 1 :=
      (Q.valuation_lt_one_iff_ord_pos hdx0).mpr hx_pos
    have hvQ_f : Q.valuation f < 1 := (Q.valuation_lt_one_iff_ord_pos hf0).mpr hpos
    have hvQ_y : Q.valuation (y - algebraMap k F b) < 1 := by
      have hy_eq : y - algebraMap k F b =
          f - algebraMap k F (a ^ (2 * 2 ^ n)) * (x - algebraMap k F a) ^ 2 -
            algebraMap k F (a ^ (2 ^ n)) * (x - algebraMap k F a) := by
        dsimp only [f]; rw [h.affinePrincipalFun_eq_centered]; ring
      rw [hy_eq]
      exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ hvQ_f
        (valuation_algebraMap_mul_lt_one _ (valuation_sq_lt_one hvQ_x)))
        (valuation_algebraMap_mul_lt_one _ hvQ_x)
    exact hQP (h.eq_affinePlace_of_valuation_lt_one hk hb hvQ_x hvQ_y)
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub]
  by_cases hQP : Q = P
  · subst hQP
    rw [hP_ord, WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_ofPoint_of_ne (h.affinePlace_ne_inftyPlace hb), sub_zero, mul_one]
  · by_cases hQinf : Q = h.inftyPlace
    · subst hQinf
      rw [h.ord_inftyPlace_affinePrincipalFun, WeilDivisor.coeff_ofPoint_of_ne hQP,
        WeilDivisor.coeff_ofPoint_self, zero_sub, mul_neg, mul_one]
    · rw [hQ_ord Q hQinf hQP, WeilDivisor.coeff_ofPoint_of_ne hQP,
        WeilDivisor.coeff_ofPoint_of_ne hQinf, sub_self, mul_zero]

/-- **Weierstrass semigroup of $P_{0,b}$**: for $b \in k$ with $h(b) = 0^{2^n + 1}$,
$H(P_{0,b}) = \langle 2^n - 1, 2^n, 2^n + 1 \rangle$. -/
theorem weierstrassSemigroup_affinePlace_zero {b : k}
    (hb : (abdonTorresPoly k n).eval b = (0 : k) ^ (2 ^ n + 1)) :
    weierstrassSemigroup (h.affinePlace hb) =
      AddSubmonoid.closure ({2 ^ n - 1, 2 ^ n, 2 ^ n + 1} : Set ℕ) := by
  have hb0 : (abdonTorresPoly k n).eval b = 0 := by rwa [zero_pow (by positivity)] at hb
  set P₀ := h.affinePlace hb
  have hne_inf : P₀ ≠ h.inftyPlace := h.affinePlace_ne_inftyPlace hb
  set u : F := y - algebraMap k F b
  have hu0 : u ≠ 0 := fun h0 ↦ h.transcendental_y (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap b)
  have hprinc := h.principal_y_sub_C_of_eval_eq_zero hk hb0
  have hP₀_eq : h.affinePlace (a := 0) (b := b) (by rw [hb0, zero_pow (by positivity)]) = P₀ :=
    (h.affinePlace_inj _ _).mpr ⟨rfl, rfl⟩
  rw [hP₀_eq] at hprinc
  have hu_ord_P₀ : P₀.ord u = ((2 ^ n + 1 : ℕ) : ℤ) := by
    have hc := congrArg (fun D : Divisor k F ↦ D.coeff P₀) hprinc
    rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hne_inf, sub_zero,
      mul_one] at hc
    dsimp only [u]; push_cast; exact hc
  have hu_ord_inf : h.inftyPlace.ord u = -((2 ^ n + 1 : ℕ) : ℤ) := by
    have hc := congrArg (fun D : Divisor k F ↦ D.coeff h.inftyPlace) hprinc
    rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_of_ne hne_inf.symm, WeilDivisor.coeff_ofPoint_self] at hc
    dsimp only [u]; push_cast; linarith
  have hu_ord_out : ∀ Q : Place k F, Q ≠ P₀ → Q ≠ h.inftyPlace → Q.ord u = 0 := by
    intro Q hQP₀ hQinf
    have hc := congrArg (fun D : Divisor k F ↦ D.coeff Q) hprinc
    simpa [Divisor.coeff_principal, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_of_ne hQP₀, WeilDivisor.coeff_ofPoint_of_ne hQinf, u] using hc
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  have hx_ord_P₀ : P₀.ord x = 1 := by simpa using h.ord_affinePlace_x_sub_C hb
  have hx_ord_inf : h.inftyPlace.ord x = -((2 ^ (n - 1) : ℕ) : ℤ) := by
    rw [h.ord_inftyPlace_x]; push_cast; rfl
  have h2n := h.two_pow_eq_two_mul_pred
  have h4 := h.four_le_two_pow
  have hmem_succ : 2 ^ n + 1 ∈ weierstrassSemigroup P₀ :=
    (mem_weierstrassSemigroup_iff P₀).mpr <| (Place.isPoleNumber_iff P₀ _).mpr
      ⟨u⁻¹, inv_ne_zero hu0, by rw [P₀.ord_inv, hu_ord_P₀], fun Q hQ ↦ by
        rw [Q.ord_inv]
        rcases eq_or_ne Q h.inftyPlace with rfl | hQinf
        · rw [hu_ord_inf]; omega
        · rw [hu_ord_out Q hQ hQinf]; omega⟩
  have hmem_self : 2 ^ n ∈ weierstrassSemigroup P₀ :=
    (mem_weierstrassSemigroup_iff P₀).mpr <| (Place.isPoleNumber_iff P₀ _).mpr
      ⟨x / u, div_ne_zero hx0 hu0,
        by rw [P₀.ord_div hx0 hu0, hx_ord_P₀, hu_ord_P₀]; omega,
        fun Q hQ ↦ by
          rw [Q.ord_div hx0 hu0]
          rcases eq_or_ne Q h.inftyPlace with rfl | hQinf
          · rw [hx_ord_inf, hu_ord_inf, h2n]; omega
          · rw [hu_ord_out Q hQ hQinf, sub_zero]
            exact Q.mem_integers_iff_ord_nonneg.mp (h.x_mem_integers_of_ne_inftyPlace hQinf)⟩
  have hmem_pred : 2 ^ n - 1 ∈ weierstrassSemigroup P₀ :=
    (mem_weierstrassSemigroup_iff P₀).mpr <| (Place.isPoleNumber_iff P₀ _).mpr
      ⟨x ^ 2 / u, div_ne_zero (pow_ne_zero 2 hx0) hu0, by
        rw [P₀.ord_div (pow_ne_zero 2 hx0) hu0, P₀.ord_pow, hx_ord_P₀, hu_ord_P₀]
        omega,
        fun Q hQ ↦ by
          rw [Q.ord_div (pow_ne_zero 2 hx0) hu0, Q.ord_pow]
          rcases eq_or_ne Q h.inftyPlace with rfl | hQinf
          · rw [hx_ord_inf, hu_ord_inf, h2n]; omega
          · rw [hu_ord_out Q hQ hQinf, sub_zero]
            have := Q.mem_integers_iff_ord_nonneg.mp (h.x_mem_integers_of_ne_inftyPlace hQinf)
            omega⟩
  have hle : AddSubmonoid.closure ({2 ^ n - 1, 2 ^ n, 2 ^ n + 1} : Set ℕ) ≤
      weierstrassSemigroup P₀ := by
    rw [AddSubmonoid.closure_le]
    rintro m (rfl | rfl | rfl)
    · exact hmem_pred
    · exact hmem_self
    · exact hmem_succ
  have heven : Even (2 ^ n) := ⟨2 ^ (n - 1), by rw [h2n]; ring⟩
  exact weierstrassSemigroup_eq_of_le_of_numericalGenus_eq h.isFunctionField
    (h.degree_affinePlace hk hb) hle
    (isNumericalSemigroup_closure_pred_self_succ (by omega))
    ((numericalGenus_closure_pred_self_succ heven (by omega)).trans h.genus_eq.symm)

/-- Convenience form of `weierstrassSemigroup_affinePlace_zero` taking `(hb : h(b) = 0)`. -/
theorem weierstrassSemigroup_affinePlace_of_eval_eq_zero {b : k}
    (hb : (abdonTorresPoly k n).eval b = 0) :
    weierstrassSemigroup (h.affinePlace (a := 0) (b := b)
      (by rw [hb, zero_pow (by positivity)])) =
      AddSubmonoid.closure ({2 ^ n - 1, 2 ^ n, 2 ^ n + 1} : Set ℕ) :=
  h.weierstrassSemigroup_affinePlace_zero hk _

/-- **Weierstrass semigroup of $P_{a,b}$ for $a \ne 0$**: when $a \ne 0$ and
$h(b) = a^{2^n + 1}$, $H(P_{a,b}) = \langle 2^n - 1, 2^n, 2^n + 1 \rangle$. -/
theorem weierstrassSemigroup_affinePlace_of_ne_zero {a b : k} (ha : a ≠ 0)
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    weierstrassSemigroup (h.affinePlace hb) =
      AddSubmonoid.closure ({2 ^ n - 1, 2 ^ n, 2 ^ n + 1} : Set ℕ) := by
  set P := h.affinePlace hb
  have hne_inf : P ≠ h.inftyPlace := h.affinePlace_ne_inftyPlace hb
  set f := h.affinePrincipalFun a b
  have hf0 : f ≠ 0 := h.affinePrincipalFun_ne_zero a b
  have hprinc := h.principal_affinePrincipalFun hk hb
  have hf_ord_P : P.ord f = ((2 ^ n + 1 : ℕ) : ℤ) := by
    have hc := congrArg (fun D : Divisor k F ↦ D.coeff P) hprinc
    simpa [Divisor.coeff_principal, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hne_inf, f, P] using hc
  have hf_ord_inf : h.inftyPlace.ord f = -((2 ^ n + 1 : ℕ) : ℤ) :=
    h.ord_inftyPlace_affinePrincipalFun a b
  have hf_ord_out : ∀ Q : Place k F, Q ≠ P → Q ≠ h.inftyPlace → Q.ord f = 0 := by
    intro Q hQP hQinf
    have hc := congrArg (fun D : Divisor k F ↦ D.coeff Q) hprinc
    simpa [Divisor.coeff_principal, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_ofPoint_of_ne hQP, WeilDivisor.coeff_ofPoint_of_ne hQinf, f, P] using hc
  set dx : F := x - algebraMap k F a
  have hdx0 : dx ≠ 0 := fun h0 ↦
    h.transcendental_x (sub_eq_zero.mp h0 ▸ isAlgebraic_algebraMap a)
  set t := h.tangentLineFun a b
  have ht0 : t ≠ 0 := h.tangentLineFun_ne_zero a b
  have h2n := h.two_pow_eq_two_mul_pred
  have h4 := h.four_le_two_pow
  have hmem_succ : 2 ^ n + 1 ∈ weierstrassSemigroup P :=
    (mem_weierstrassSemigroup_iff P).mpr <| (Place.isPoleNumber_iff P _).mpr
      ⟨f⁻¹, inv_ne_zero hf0, by rw [P.ord_inv, hf_ord_P], fun Q hQ ↦ by
        rw [Q.ord_inv]
        rcases eq_or_ne Q h.inftyPlace with rfl | hQinf
        · rw [hf_ord_inf]; omega
        · rw [hf_ord_out Q hQ hQinf]; omega⟩
  have hmem_self : 2 ^ n ∈ weierstrassSemigroup P :=
    (mem_weierstrassSemigroup_iff P).mpr <| (Place.isPoleNumber_iff P _).mpr
      ⟨dx / f, div_ne_zero hdx0 hf0, by
        rw [P.ord_div hdx0 hf0, h.ord_affinePlace_x_sub_C hb, hf_ord_P]; omega,
        fun Q hQ ↦ by
          rw [Q.ord_div hdx0 hf0]
          rcases eq_or_ne Q h.inftyPlace with rfl | hQinf
          · have hdx_inf : h.inftyPlace.ord dx = -((2 ^ (n - 1) : ℕ) : ℤ) := by
              dsimp only [dx]
              have hlt : h.inftyPlace.ord x < h.inftyPlace.ord (-algebraMap k F a) := by
                rw [h.inftyPlace.ord_neg, h.inftyPlace.ord_algebraMap, h.ord_inftyPlace_x]
                exact neg_neg_of_pos (by positivity)
              rw [sub_eq_add_neg, h.inftyPlace.ord_add_eq_min_of_ord_ne
                h.transcendental_x.ne_zero (neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr ha))
                hlt.ne, min_eq_left hlt.le, h.ord_inftyPlace_x]
              push_cast; rfl
            rw [hdx_inf, hf_ord_inf, h2n]; omega
          · rw [hf_ord_out Q hQ hQinf, sub_zero]
            exact Q.mem_integers_iff_ord_nonneg.mp
              (sub_mem (h.x_mem_integers_of_ne_inftyPlace hQinf) (Q.algebraMap_mem_integers a))⟩
  have hmem_pred : 2 ^ n - 1 ∈ weierstrassSemigroup P :=
    (mem_weierstrassSemigroup_iff P).mpr <| (Place.isPoleNumber_iff P _).mpr
      ⟨t / f, div_ne_zero ht0 hf0, by
        rw [P.ord_div ht0 hf0, h.ord_affinePlace_tangentLineFun ha hb, hf_ord_P]; omega,
        fun Q hQ ↦ by
          rw [Q.ord_div ht0 hf0]
          rcases eq_or_ne Q h.inftyPlace with rfl | hQinf
          · rw [h.ord_inftyPlace_tangentLineFun a b, hf_ord_inf, sub_self]
          · rw [hf_ord_out Q hQ hQinf, sub_zero]
            dsimp only [t]; rw [h.tangentLineFun_def]
            exact Q.mem_integers_iff_ord_nonneg.mp <|
              sub_mem (sub_mem (h.y_mem_integers_of_ne_inftyPlace hQinf)
                (Q.algebraMap_mem_integers b))
                (mul_mem (Q.algebraMap_mem_integers _)
                  (sub_mem (h.x_mem_integers_of_ne_inftyPlace hQinf)
                    (Q.algebraMap_mem_integers a)))⟩
  have hle : AddSubmonoid.closure ({2 ^ n - 1, 2 ^ n, 2 ^ n + 1} : Set ℕ) ≤
      weierstrassSemigroup P := by
    rw [AddSubmonoid.closure_le]
    rintro m (rfl | rfl | rfl)
    · exact hmem_pred
    · exact hmem_self
    · exact hmem_succ
  have heven : Even (2 ^ n) := ⟨2 ^ (n - 1), by rw [h2n]; ring⟩
  exact weierstrassSemigroup_eq_of_le_of_numericalGenus_eq h.isFunctionField
    (h.degree_affinePlace hk hb) hle
    (isNumericalSemigroup_closure_pred_self_succ (by omega))
    ((numericalGenus_closure_pred_self_succ heven (by omega)).trans h.genus_eq.symm)

/-- **Weierstrass semigroup of every finite rational place $P_{a,b}$**: over
$\mathbb{F}_{(2^n)^2}$, for every $(a, b) \in k^2$ with $h(b) = a^{2^n + 1}$,
$H(P_{a,b}) = \langle 2^n - 1, 2^n, 2^n + 1 \rangle$. -/
theorem weierstrassSemigroup_affinePlace {a b : k}
    (hb : (abdonTorresPoly k n).eval b = a ^ (2 ^ n + 1)) :
    weierstrassSemigroup (h.affinePlace hb) =
      AddSubmonoid.closure ({2 ^ n - 1, 2 ^ n, 2 ^ n + 1} : Set ℕ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact h.weierstrassSemigroup_affinePlace_zero hk hb
  · exact h.weierstrassSemigroup_affinePlace_of_ne_zero hk ha hb

/-- Every rational place $P \ne P_\infty$ over $\mathbb{F}_{(2^n)^2}$ has Weierstrass semigroup
$\langle 2^n - 1, 2^n, 2^n + 1 \rangle$. -/
theorem weierstrassSemigroup_of_ne_inftyPlace {P : Place k F} (hP : P.degree = 1)
    (hne : P ≠ h.inftyPlace) :
    weierstrassSemigroup P =
      AddSubmonoid.closure ({2 ^ n - 1, 2 ^ n, 2 ^ n + 1} : Set ℕ) := by
  rcases h.eq_inftyPlace_or_exists_affinePlace hk hP with rfl | ⟨a, b, hb, rfl⟩
  · exact absurd rfl hne
  · exact h.weierstrassSemigroup_affinePlace hk hb

/-- **Complete Weierstrass semigroup classification for rational places**: over
$\mathbb{F}_{(2^n)^2}$, $H(P_\infty) = \langle 2^{n-1}, 2^n + 1 \rangle$, while
$H(P) = \langle 2^n - 1, 2^n, 2^n + 1 \rangle$ for every rational place $P \ne P_\infty$. -/
theorem weierstrassSemigroup_classification :
    weierstrassSemigroup h.inftyPlace =
        AddSubmonoid.closure ({2 ^ (n - 1), 2 ^ n + 1} : Set ℕ) ∧
      ∀ P : Place k F, P.degree = 1 → P ≠ h.inftyPlace →
        weierstrassSemigroup P =
          AddSubmonoid.closure ({2 ^ n - 1, 2 ^ n, 2 ^ n + 1} : Set ℕ) :=
  ⟨h.weierstrassSemigroup_inftyPlace, fun _ hP hne ↦
    h.weierstrassSemigroup_of_ne_inftyPlace hk hP hne⟩

/-! ### 4. Orbit and Stabilizer of $P_\infty$ Under $\mathrm{Aut}(F / k)$ -/

/-- Every $k$-automorphism of $F$ over $\mathbb{F}_{(2^n)^2}$ fixes $P_\infty$. -/
@[simp]
theorem smul_inftyPlace (σ : F ≃ₐ[k] F) : σ • h.inftyPlace = h.inftyPlace := by
  by_contra hne
  have hdeg : (σ • h.inftyPlace).degree = 1 := by
    rw [Place.degree_smul, h.degree_inftyPlace]
  have hsem₁ := h.weierstrassSemigroup_of_ne_inftyPlace hk hdeg hne
  rw [weierstrassSemigroup_smul, h.weierstrassSemigroup_inftyPlace] at hsem₁
  have hmem : 2 ^ (n - 1) ∈ AddSubmonoid.closure ({2 ^ n - 1, 2 ^ n, 2 ^ n + 1} : Set ℕ) := by
    rw [← hsem₁]; exact AddSubmonoid.subset_closure (by simp)
  exact two_pow_pred_notMem_closure_two_pow h.two_le hmem

/-- **Orbit of $P_\infty$**: the $\mathrm{Aut}(F / k)$-orbit of $P_\infty$ over
$\mathbb{F}_{(2^n)^2}$ is $\{P_\infty\}$. -/
theorem orbit_inftyPlace :
    MulAction.orbit (F ≃ₐ[k] F) h.inftyPlace = {h.inftyPlace} := by
  ext P
  simp only [MulAction.mem_orbit_iff, h.smul_inftyPlace hk, exists_const, Set.mem_singleton_iff,
    eq_comm]

/-- **Full automorphism group equals the stabilizer of $P_\infty$**: over $\mathbb{F}_{(2^n)^2}$,
$\mathrm{Stab}_{\mathrm{Aut}(F / k)}(P_\infty) = \top$. -/
theorem stabilizer_inftyPlace :
    MulAction.stabilizer (F ≃ₐ[k] F) h.inftyPlace = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  exact MulAction.mem_stabilizer_iff.mpr (h.smul_inftyPlace hk σ)

end FiniteFieldSemigroups

end IsAbdonTorresCoordinates

end Papers.arxiv_2511_21292
