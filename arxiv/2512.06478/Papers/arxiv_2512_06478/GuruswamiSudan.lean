module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhu Sudan, "Algebra in Algorithmic Coding
   Theory", arXiv:2512.06478 (v1), https://arxiv.org/abs/2512.06478. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06478.ReedSolomonListDecoding
public import PaperLib.InformationTheory.Coding.GuruswamiSudan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# Root Multiplicities and the Guruswami–Sudan Reed–Solomon List-Decoding Theorem

This module formalizes univariate and bivariate root multiplicities via Taylor shift operators
and proves the Guruswami–Sudan list-decoding theorem for Reed–Solomon codes up to the Johnson
bound `t > √(k n)` with an explicit polynomial list-size bound, building on the canonical
bivariate shift and Hasse multiplicity carriers `TauCeti.bivarShiftAlgEquiv` and
`TauCeti.HasBivarMultiplicityAt` from `PaperLib.InformationTheory.Coding.GuruswamiSudan`:
1. Univariate Taylor shifts `univShift`, univariate root multiplicity `HasUnivRootMultiplicity`,
   and equivalence with vanishing of low-degree shifted coefficients.
2. Bivariate Taylor shifts `bivShift` (transparent `abbrev` for `TauCeti.bivarShiftAlgEquiv`),
   bivariate root multiplicity at `(0, 0)` and `(a, b)` (`HasBivRootMultiplicityOrigin`, and
   `HasBivRootMultiplicity` as a transparent `abbrev` for `TauCeti.HasBivarMultiplicityAt`),
   and compatibility with univariate substitution `Q(X, p(X))`.
3. Multiplicity bivariate interpolation (`exists_mult_biv_interp`), multiplicity Bézout
   divisibility (`mult_biv_bezout`, `mult_biv_bezout_div_lt`, via
   `TauCeti.pow_X_sub_C_dvd_eval_of_hasBivarMultiplicityAt`), and the Guruswami–Sudan
   Reed–Solomon list-decoding theorem (`guruswami_sudan_rs_list_decoding`).

## Main declarations

* `Papers.«arxiv-2512.06478».univShift`, `Papers.«arxiv-2512.06478».HasUnivRootMultiplicity`,
  `Papers.«arxiv-2512.06478».hasUnivRootMultiplicity_iff_pow_dvd_shift`,
  `Papers.«arxiv-2512.06478».hasUnivRootMultiplicity_iff_coeff_shift_eq_zero`: univariate shift
  homomorphism and equivalent characterizations of univariate root multiplicity.
* `Papers.«arxiv-2512.06478».HasBivRootMultiplicityOrigin`,
  `Papers.«arxiv-2512.06478».bivShift`, `Papers.«arxiv-2512.06478».bivShift_eq_map_comp`,
  `Papers.«arxiv-2512.06478».bivShiftCoeffLinearMap`,
  `Papers.«arxiv-2512.06478».HasBivRootMultiplicity`,
  `Papers.«arxiv-2512.06478».univShift_bivSubst`,
  `Papers.«arxiv-2512.06478».bivEval_eq_zero_of_hasBivRootMultiplicity`: bivariate shift
  operators, root multiplicity at `(0, 0)` and `(a, b)`, and substitution compatibility.
* `Papers.«arxiv-2512.06478».exists_mult_biv_interp`,
  `Papers.«arxiv-2512.06478».hasUnivRootMultiplicity_bivSubst_of_hasBivRootMultiplicity`,
  `Papers.«arxiv-2512.06478».mult_biv_bezout`,
  `Papers.«arxiv-2512.06478».mult_biv_bezout_div_lt`,
  `Papers.«arxiv-2512.06478».guruswami_sudan_rs_list_decoding`: multiplicity interpolation with
  uniform $Y$-degree bound, multiplicity Bézout divisibility, and the Guruswami–Sudan theorem.

## Source correspondence

* `arxiv-v2.tex`, Section 5.2 (Univariate and bivariate root
  multiplicity definitions, `\label{lem:mult-biv-interp}`, `\label{lem:mult-biv-bezout}`,
  `\label{thm:rs-gs}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_06478

open Polynomial

/-! ### Section 1: Univariate and Bivariate Shifts and Root Multiplicities -/

/-- The univariate Taylor shift ring homomorphism $P(X) \mapsto P(X + a)$ on $F[X]$. -/
def univShift {F : Type*} [CommRing F] (a : F) : Polynomial F →+* Polynomial F :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C a)

@[simp]
theorem univShift_C {F : Type*} [CommRing F] (a c : F) :
    univShift a (Polynomial.C c) = Polynomial.C c := by
  simp [univShift]

@[simp]
theorem univShift_X {F : Type*} [CommRing F] (a : F) :
    univShift a Polynomial.X = Polynomial.X + Polynomial.C a := by
  simp [univShift]

@[simp]
theorem univShift_zero {F : Type*} [CommRing F] (P : Polynomial F) :
    univShift 0 P = P := by
  simp [univShift]

/-- Shifting by $a$ followed by $-a$ is the identity on $F[X]$. -/
theorem univShift_comp_neg {F : Type*} [CommRing F] (a : F) :
    (univShift (-a)).comp (univShift a) = RingHom.id (Polynomial F) := by
  apply Polynomial.ringHom_ext'
  · ext c
    simp
  · simp

@[simp]
theorem univShift_neg_univShift {F : Type*} [CommRing F] (a : F) (P : Polynomial F) :
    univShift (-a) (univShift a P) = P := by
  change ((univShift (-a)).comp (univShift a)) P = P
  rw [univShift_comp_neg, RingHom.id_apply]

@[simp]
theorem eval_univShift {F : Type*} [CommRing F] (a x : F) (P : Polynomial F) :
    (univShift a P).eval x = P.eval (x + a) := by
  change (Polynomial.evalRingHom x) (P.eval₂ Polynomial.C (Polynomial.X + Polynomial.C a)) =
    P.eval₂ (RingHom.id F) (x + a)
  rw [Polynomial.hom_eval₂]
  have hcomp : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id F := by
    ext c
    simp
  rw [hcomp]
  congr 1
  simp

/-- Predicate asserting that a univariate polynomial $P(X) \in F[X]$ has a root of multiplicity at
least $m$ at $a \in F$, defined by $(X - a)^m \mid P(X)$. -/
def HasUnivRootMultiplicity {F : Type*} [CommRing F] (P : Polynomial F) (m : ℕ) (a : F) : Prop :=
  (Polynomial.X - Polynomial.C a) ^ m ∣ P

theorem hasUnivRootMultiplicity_def {F : Type*} [CommRing F] (P : Polynomial F) (m : ℕ) (a : F) :
    HasUnivRootMultiplicity P m a ↔ (Polynomial.X - Polynomial.C a) ^ m ∣ P := by
  rfl

/-- A polynomial $P(X) \in F[X]$ has a root of multiplicity $m$ at $a$ if and only if $X^m$ divides
the shifted polynomial $P(X + a)$. -/
theorem hasUnivRootMultiplicity_iff_pow_dvd_shift {F : Type*} [CommRing F]
    (P : Polynomial F) (m : ℕ) (a : F) :
    HasUnivRootMultiplicity P m a ↔ Polynomial.X ^ m ∣ univShift a P := by
  constructor
  · intro h
    have hmap := map_dvd (univShift a) h
    have hX : univShift a ((Polynomial.X - Polynomial.C a) ^ m) = Polynomial.X ^ m := by
      simp
    rwa [hX] at hmap
  · intro h
    have hmap := map_dvd (univShift (-a)) h
    have hX : univShift (-a) (Polynomial.X ^ m) = (Polynomial.X - Polynomial.C a) ^ m := by
      simp [sub_eq_add_neg]
    rw [hX, univShift_neg_univShift] at hmap
    exact hmap

private theorem X_pow_dvd_iff_coeff_eq_zero {R : Type*} [CommSemiring R]
    (P : Polynomial R) (m : ℕ) :
    Polynomial.X ^ m ∣ P ↔ ∀ i < m, P.coeff i = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩ i hi
    induction i generalizing m Q with
    | zero =>
      cases m with
      | zero => omega
      | succ m => simp [pow_succ', mul_assoc]
    | succ i ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul]
        exact ih m Q (Nat.lt_of_succ_lt_succ hi)
  · intro h
    rw [← Polynomial.sum_monomial_eq P, Polynomial.sum]
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hmi : m ≤ i := by
      by_contra hlt
      exact Polynomial.mem_support_iff.mp hi (h i (Nat.not_le.mp hlt))
    refine ⟨Polynomial.monomial (i - m) (P.coeff i), ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    calc Polynomial.C (P.coeff i) * Polynomial.X ^ i
        = Polynomial.C (P.coeff i) * Polynomial.X ^ (m + (i - m)) := by
          rw [Nat.add_sub_of_le hmi]
      _ = Polynomial.X ^ m * (Polynomial.C (P.coeff i) * Polynomial.X ^ (i - m)) := by
          rw [pow_add]
          ring

/-- A polynomial $P(X) \in F[X]$ has a root of multiplicity $m$ at $a$ if and only if all
coefficients of $P(X + a)$ of degree strictly less than $m$ vanish. -/
theorem hasUnivRootMultiplicity_iff_coeff_shift_eq_zero {F : Type*} [CommRing F]
    (P : Polynomial F) (m : ℕ) (a : F) :
    HasUnivRootMultiplicity P m a ↔ ∀ i < m, (univShift a P).coeff i = 0 := by
  rw [hasUnivRootMultiplicity_iff_pow_dvd_shift, X_pow_dvd_iff_coeff_eq_zero]

/-- Predicate asserting that a bivariate polynomial $Q(X, Y) \in F[X][Y]$ has a root of
multiplicity at least $m$ at the origin $(0, 0)$, meaning that $Q$ has zero coefficient on every
monomial $X^i Y^j$ of total degree $i + j < m$. -/
def HasBivRootMultiplicityOrigin {F : Type*} [Semiring F]
    (Q : Polynomial (Polynomial F)) (m : ℕ) : Prop :=
  ∀ i j : ℕ, i + j < m → bivCoeff Q i j = 0

theorem hasBivRootMultiplicityOrigin_def {F : Type*} [Semiring F]
    (Q : Polynomial (Polynomial F)) (m : ℕ) :
    HasBivRootMultiplicityOrigin Q m ↔ ∀ i j : ℕ, i + j < m → bivCoeff Q i j = 0 := by
  rfl

/-- The bivariate Taylor shift $Q(X, Y) \mapsto Q(X + a, Y + b)$ on $F[X][Y]$, given by the
canonical algebra automorphism `TauCeti.bivarShiftAlgEquiv`. -/
abbrev bivShift {F : Type*} [CommRing F] (Q : Polynomial (Polynomial F)) (a b : F) :
    Polynomial (Polynomial F) :=
  TauCeti.bivarShiftAlgEquiv F a b Q

/-- Explicit formula expressing `bivShift Q a b` as coefficient-wise `univShift a` followed by
outer substitution $Y \mapsto Y + b$. -/
theorem bivShift_eq_map_comp {F : Type*} [CommRing F] (Q : Polynomial (Polynomial F)) (a b : F) :
    bivShift Q a b =
      (Q.map (univShift a)).comp (Polynomial.X + Polynomial.C (Polynomial.C b)) := by
  change TauCeti.bivarShiftAlgEquiv F a b Q = _
  rw [TauCeti.bivarShiftAlgEquiv_apply, Polynomial.taylor_apply]
  congr 1

/-- Shifting a bivariate polynomial by `(0, 0)` is the identity. -/
theorem bivShift_zero_zero {F : Type*} [CommRing F] (Q : Polynomial (Polynomial F)) :
    bivShift Q 0 0 = Q := by
  rw [bivShift_eq_map_comp]
  have hmap : Q.map (univShift (0 : F)) = Q := by
    ext j i
    simp [univShift_zero]
  simp [hmap]

/-- The $F$-linear map extracting the $(u, v)$-coefficient of the shifted bivariate polynomial
$Q(X + a, Y + b)$. -/
def bivShiftCoeffLinearMap (F : Type*) [CommRing F] (a b : F) (u v : ℕ) :
    Polynomial (Polynomial F) →ₗ[F] F where
  toFun Q := bivCoeff (bivShift Q a b) u v
  map_add' Q₁ Q₂ := by
    change bivCoeff (TauCeti.bivarShiftAlgEquiv F a b (Q₁ + Q₂)) u v = _
    rw [map_add, bivCoeff_add]
  map_smul' c Q := by
    change bivCoeff (TauCeti.bivarShiftAlgEquiv F a b (c • Q)) u v = _
    rw [map_smul, bivCoeff_smul, RingHom.id_apply, smul_eq_mul]

@[simp]
theorem bivShiftCoeffLinearMap_apply {F : Type*} [CommRing F] (a b : F) (u v : ℕ)
    (Q : Polynomial (Polynomial F)) :
    bivShiftCoeffLinearMap F a b u v Q = bivCoeff (bivShift Q a b) u v := by
  rfl

/-- Predicate asserting that $Q(X, Y) \in F[X][Y]$ has a root of multiplicity at least $m$ at
$(a, b) \in F \times F$, defined via the canonical predicate `TauCeti.HasBivarMultiplicityAt`. -/
abbrev HasBivRootMultiplicity {F : Type*} [CommRing F]
    (Q : Polynomial (Polynomial F)) (m : ℕ) (a b : F) : Prop :=
  TauCeti.HasBivarMultiplicityAt Q a b m

theorem hasBivRootMultiplicity_def {F : Type*} [CommRing F]
    (Q : Polynomial (Polynomial F)) (m : ℕ) (a b : F) :
    HasBivRootMultiplicity Q m a b ↔ HasBivRootMultiplicityOrigin (bivShift Q a b) m := by
  change TauCeti.HasBivarMultiplicityAt Q a b m ↔ _
  rw [TauCeti.hasBivarMultiplicityAt_def, hasBivRootMultiplicityOrigin_def]
  simp only [bivCoeff_def]

/-- Bivariate root multiplicity at `(0, 0)` coincides with `HasBivRootMultiplicityOrigin`. -/
theorem hasBivRootMultiplicity_zero_zero_iff {F : Type*} [CommRing F]
    (Q : Polynomial (Polynomial F)) (m : ℕ) :
    HasBivRootMultiplicity Q m 0 0 ↔ HasBivRootMultiplicityOrigin Q m := by
  rw [hasBivRootMultiplicity_def, bivShift_zero_zero]

/-- Shifting $Q(X, Y)$ by $(a, b)$ and then substituting $Y \mapsto \tilde{p}(X) - b$ coincides
with shifting the univariate substitution $Q(X, p(X))$ by $a$. -/
theorem univShift_bivSubst {F : Type*} [CommRing F] (Q : Polynomial (Polynomial F))
    (p : Polynomial F) (a b : F) :
    univShift a (bivSubst Q p) =
      bivSubst (bivShift Q a b) (univShift a p - Polynomial.C b) := by
  rw [bivSubst_def, bivSubst_def]
  exact (TauCeti.eval_bivarShiftAlgEquiv a b Q p).symm

/-- If $Q(X, Y)$ has a root of multiplicity $m \ge 1$ at $(a, b)$, then $Q(a, b) = 0$. -/
theorem bivEval_eq_zero_of_hasBivRootMultiplicity {F : Type*} [CommRing F]
    {Q : Polynomial (Polynomial F)} {m : ℕ} {a b : F} (hm : 1 ≤ m)
    (hQ : HasBivRootMultiplicity Q m a b) :
    bivEval Q a b = 0 := by
  have hdvd : (Polynomial.X - Polynomial.C a) ^ m ∣ Q.eval (Polynomial.C b) :=
    TauCeti.pow_X_sub_C_dvd_eval_of_hasBivarMultiplicityAt hQ Polynomial.eval_C
  have hdvd1 : Polynomial.X - Polynomial.C a ∣ Q.eval (Polynomial.C b) :=
    (dvd_pow_self _ (by omega : m ≠ 0)).trans hdvd
  have hroot : (Q.eval (Polynomial.C b)).eval a = 0 := Polynomial.dvd_iff_isRoot.mp hdvd1
  have hev : bivEval Q a b = (bivSubst Q (Polynomial.C b)).eval a := by
    rw [eval_bivSubst, Polynomial.eval_C]
  rw [hev, bivSubst_def]
  exact hroot

/-! ### Section 2: Multiplicity Interpolation, Multiplicity Bézout, and Guruswami–Sudan -/

/-- Multiplicity bivariate interpolation lemma: for every evaluation set $S \subseteq F$, received
word $r : S \to F$, degree parameter $k \ge 1$, and multiplicity $m \ge 1$, there exists a nonzero
bivariate polynomial $Q(X, Y) \in F[X][Y]$ with
$\mathrm{deg}_Y(Q) \le \lfloor\sqrt{m (m + 1) k |S|}\rfloor$ and $(1, k - 1)$-weighted degree at
most $\lfloor\sqrt{m (m + 1) k |S|}\rfloor$ that vanishes with multiplicity at least $m$ at
$(a, r(a))$ for every $a \in S$. -/
theorem exists_mult_biv_interp {F : Type*} [Field F] (S : Finset F) (r : S → F)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∃ Q : Polynomial (Polynomial F),
      Q ≠ 0 ∧ Q.natDegree ≤ Nat.sqrt (m * (m + 1) * k * S.card) ∧
        HasWeightedDegLE Q 1 (k - 1) (Nat.sqrt (m * (m + 1) * k * S.card)) ∧
        ∀ a : S, HasBivRootMultiplicity Q m a.1 (r a) := by
  let U : Finset (ℕ × ℕ) := (Finset.range m ×ˢ Finset.range m).filter fun uv ↦ uv.1 + uv.2 < m
  have hU_eq : U = (Finset.range (m - 1 + 1)).biUnion (fun j ↦ (Finset.range (m - j)).map
      ⟨fun i ↦ (i, j), fun _ _ h ↦ congr_arg Prod.fst h⟩) := by
    rw [Nat.sub_add_cancel hm]
    ext ⟨i, j⟩
    simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_map]
    refine ⟨fun ⟨⟨_, hj⟩, hij⟩ ↦ ⟨j, hj, i, by omega, rfl⟩, ?_⟩
    rintro ⟨j', hj', i', hi', hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨⟨by omega, hj'⟩, by omega⟩
  have hU_sum : U.card = ∑ j ∈ Finset.range (m - 1 + 1), (m - j * 1) := by
    rw [hU_eq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨i₂, _, hpair⟩ := Finset.mem_map.mp hx₂
      exact hne (congr_arg Prod.snd hpair).symm
  have hU_card2 : 2 * U.card = m * (m + 1) := by
    have h := two_mul_sum_sub_mul m 1 (m - 1) (by omega)
    rw [← hU_sum, Nat.sub_add_cancel hm,
      (by omega : 2 * m - (m - 1) * 1 = m + 1)] at h
    exact h
  let D := Nat.sqrt (m * (m + 1) * k * S.card)
  have hD : 2 * k * (S.card * U.card) < (D + 1) ^ 2 := by
    have heq : 2 * k * (S.card * U.card) = m * (m + 1) * k * S.card := by
      calc 2 * k * (S.card * U.card) = (2 * U.card) * k * S.card := by ring
        _ = m * (m + 1) * k * S.card := by rw [hU_card2]
    rw [heq]
    simpa [sq] using Nat.lt_succ_sqrt (m * (m + 1) * k * S.card)
  obtain ⟨M, hM_deg, hM_card⟩ := exists_weighted_monomial_finset_of_lt_sq hk hD
  let L : Polynomial (Polynomial F) →ₗ[F] (S × U → F) :=
    LinearMap.pi fun auv : S × U ↦ bivShiftCoeffLinearMap F auv.1.1 (r auv.1) auv.2.1.1 auv.2.1.2
  have hlt : Fintype.card (S × U) < M.card := by
    rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  obtain ⟨Q, hQ_ne, hQ_supp, hLQ⟩ := exists_bivPoly_supported_in_of_lt_card M L hlt
  refine ⟨Q, hQ_ne,
    natDegree_le_of_forall_bivCoeff_snd_le fun i j hne ↦ (hM_deg (i, j) (hQ_supp i j hne)).2,
    (hasWeightedDegLE_def Q 1 (k - 1) D).mpr fun i j hne ↦ (hM_deg (i, j) (hQ_supp i j hne)).1,
    fun a ↦ (TauCeti.hasBivarMultiplicityAt_def Q a.1 (r a) m).mpr fun i j hij ↦ ?_⟩
  have huv : (i, j) ∈ U := by
    simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hij⟩
  have h0 : bivShiftCoeffLinearMap F a.1 (r a) i j Q = 0 := congr_fun hLQ (a, ⟨(i, j), huv⟩)
  rw [bivShiftCoeffLinearMap_apply, bivCoeff_def] at h0
  exact h0

/-- If $Q(X, Y)$ has a root of multiplicity $m$ at $(a, p(a))$, then the univariate substitution
$g(X) = Q(X, p(X))$ has a root of multiplicity $m$ at $a$. -/
theorem hasUnivRootMultiplicity_bivSubst_of_hasBivRootMultiplicity {F : Type*} [CommRing F]
    {Q : Polynomial (Polynomial F)} {p : Polynomial F} {m : ℕ} {a : F}
    (hQ : HasBivRootMultiplicity Q m a (p.eval a)) :
    HasUnivRootMultiplicity (bivSubst Q p) m a := by
  rw [hasUnivRootMultiplicity_def, bivSubst_def]
  exact TauCeti.pow_X_sub_C_dvd_eval_of_hasBivarMultiplicityAt hQ rfl

private theorem isCoprime_X_sub_C_pow {F : Type*} [Field F] {a₁ a₂ : F} (hne : a₁ ≠ a₂) (m : ℕ) :
    IsCoprime ((Polynomial.X - Polynomial.C a₁) ^ m) ((Polynomial.X - Polynomial.C a₂) ^ m) := by
  refine IsCoprime.pow ⟨Polynomial.C (a₂ - a₁)⁻¹, -Polynomial.C (a₂ - a₁)⁻¹, ?_⟩
  calc Polynomial.C (a₂ - a₁)⁻¹ * (Polynomial.X - Polynomial.C a₁) +
        -Polynomial.C (a₂ - a₁)⁻¹ * (Polynomial.X - Polynomial.C a₂)
      = Polynomial.C ((a₂ - a₁)⁻¹ * (a₂ - a₁)) := by rw [map_mul, map_sub]; ring
    _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), map_one]

/-- Multiplicity Bézout divisibility criterion: if $Q(X, Y) \in F[X][Y]$ has $(1, k - 1)$-weighted
degree at most $D$, $p(X) \in F[X]$ has $\mathrm{deg}(p) \le k - 1$, $m \ge 1$, and there is a
finite set $A \subseteq F$ of size $|A| > D / m$ (equivalently $D < m |A|$) such that $Q$ has a
root of multiplicity at least $m$ at $(a, p(a))$ for every $a \in A$, then $Y - p(X)$ divides
$Q(X, Y)$. -/
theorem mult_biv_bezout {F : Type*} [Field F]
    {Q : Polynomial (Polynomial F)} {k D m : ℕ} (hQ : HasWeightedDegLE Q 1 (k - 1) D)
    {p : Polynomial F} (hp : p.natDegree ≤ k - 1)
    (A : Finset F) (hA : ∀ a ∈ A, HasBivRootMultiplicity Q m a (p.eval a))
    (hcard : D < m * A.card) :
    (Polynomial.X - Polynomial.C p) ∣ Q := by
  rw [linearFactor_dvd_iff_bivSubst_eq_zero]
  by_contra hne
  have hdeg : (bivSubst Q p).natDegree ≤ D := natDegree_bivSubst_le_of_hasWeightedDegLE hQ hp
  have hprod_dvd : (∏ a ∈ A, (Polynomial.X - Polynomial.C a) ^ m) ∣ bivSubst Q p :=
    Finset.prod_dvd_of_coprime (fun _ _ _ _ hne' ↦ isCoprime_X_sub_C_pow hne' m) fun a ha ↦
      hasUnivRootMultiplicity_bivSubst_of_hasBivRootMultiplicity (hA a ha)
  have hprod_deg : (∏ a ∈ A, (Polynomial.X - Polynomial.C a) ^ m).natDegree = m * A.card := by
    rw [Polynomial.natDegree_prod_of_monic A _ (fun a _ ↦ (Polynomial.monic_X_sub_C a).pow m)]
    simp [Nat.mul_comm]
  have hle : m * A.card ≤ D := by
    calc m * A.card
        = (∏ a ∈ A, (Polynomial.X - Polynomial.C a) ^ m).natDegree := hprod_deg.symm
      _ ≤ (bivSubst Q p).natDegree := Polynomial.natDegree_le_of_dvd hprod_dvd hne
      _ ≤ D := hdeg
  exact Nat.not_le.mpr hcard hle

/-- Real-valued variant of the multiplicity Bézout divisibility criterion with condition
$D / m < |A|$. -/
theorem mult_biv_bezout_div_lt {F : Type*} [Field F]
    {Q : Polynomial (Polynomial F)} {k D m : ℕ} (hm : 1 ≤ m)
    (hQ : HasWeightedDegLE Q 1 (k - 1) D) {p : Polynomial F} (hp : p.natDegree ≤ k - 1)
    (A : Finset F) (hA : ∀ a ∈ A, HasBivRootMultiplicity Q m a (p.eval a))
    (hcard : (D : ℝ) / (m : ℝ) < (A.card : ℝ)) :
    (Polynomial.X - Polynomial.C p) ∣ Q := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hltR : (D : ℝ) < (m : ℝ) * (A.card : ℝ) := by linarith [(div_lt_iff₀ hmR).mp hcard]
  exact mult_biv_bezout hQ hp A hA (by exact_mod_cast hltR)

/-- The Guruswami–Sudan Reed–Solomon list-decoding theorem: for every evaluation set
$S \subseteq F$, received word $r : S \to F$, degree bound $k \ge 1$, and agreement threshold
$t > \sqrt{k |S|}$, there exist a multiplicity $m$ with $1 \le m \le k |S| + 1$ and a nonzero
bivariate polynomial $Q(X, Y) \in F[X][Y]$ of $(1, k - 1)$-weighted degree at most
$\lfloor\sqrt{m (m + 1) k |S|}\rfloor$ vanishing with multiplicity at least $m$ at $(a, r(a))$ for
all $a \in S$ whose decoded candidate list has cardinality at most
$\lfloor\sqrt{m (m + 1) k |S|}\rfloor$ (polynomially bounded in $k$ and $|S|$) and includes every
polynomial $p \in F[X]$ of degree $< k$ with agreement count $\ge t$. -/
theorem guruswami_sudan_rs_list_decoding {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (r : S → F) {k t : ℕ} (hk : 1 ≤ k)
    (ht : Real.sqrt ((k : ℝ) * (S.card : ℝ)) < (t : ℝ)) :
    ∃ (m : ℕ) (Q : Polynomial (Polynomial F)),
      1 ≤ m ∧ m ≤ k * S.card + 1 ∧ Q ≠ 0 ∧
        HasWeightedDegLE Q 1 (k - 1) (Nat.sqrt (m * (m + 1) * k * S.card)) ∧
        (∀ a : S, HasBivRootMultiplicity Q m a.1 (r a)) ∧
        (rsDecodedList Q k).card ≤ Nat.sqrt (m * (m + 1) * k * S.card) ∧
        ∀ p ∈ Polynomial.degreeLT F k,
          t ≤ rsAgreementCount S r p →
            (Polynomial.X - Polynomial.C p) ∣ Q ∧ p ∈ rsDecodedList Q k := by
  have hsqR : (k : ℝ) * (S.card : ℝ) < (t : ℝ) * (t : ℝ) := by
    have := mul_self_lt_mul_self (Real.sqrt_nonneg _) ht
    rwa [Real.mul_self_sqrt (by positivity)] at this
  have hsq : k * S.card < t * t := by exact_mod_cast hsqR
  let m : ℕ := k * S.card + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 (k * S.card)
  have hsq1 : m ≤ t * t := hsq
  obtain ⟨Q, hQ_ne, hQ_ydeg, hQ_deg, hQ_mult⟩ := exists_mult_biv_interp S r hk hm
  refine ⟨m, Q, hm, le_rfl, hQ_ne, hQ_deg, hQ_mult,
    (card_rsDecodedList_le_natDegree Q k).trans hQ_ydeg, fun p hp h_ag ↦ ?_⟩
  have hp_deg : p.natDegree ≤ k - 1 := natDegree_le_pred_of_mem_degreeLT hp
  let A : Finset F := (rsAgreementSet S r p).image Subtype.val
  have hA_card : A.card = rsAgreementCount S r p := by
    rw [rsAgreementCount_def]
    exact Finset.card_image_of_injOn fun _ _ _ _ h ↦ Subtype.ext h
  have hA_mult : ∀ a ∈ A, HasBivRootMultiplicity Q m a (p.eval a) := by
    intro a ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    rw [(mem_rsAgreementSet S r p a').mp ha']
    exact hQ_mult a'
  have hD_lt : Nat.sqrt (m * (m + 1) * k * S.card) < m * A.card := by
    rw [hA_card]
    refine (Nat.sqrt_lt.mpr ?_).trans_le (Nat.mul_le_mul_left m h_ag)
    have h1 : (m + 1) * (k * S.card) < m * m := by dsimp [m]; nlinarith
    have h2 : m * m ≤ m * (t * t) := Nat.mul_le_mul_left m hsq1
    nlinarith
  have hdvd : (Polynomial.X - Polynomial.C p) ∣ Q :=
    mult_biv_bezout hQ_deg hp_deg A hA_mult hD_lt
  exact ⟨hdvd, (mem_rsDecodedList_iff hQ_ne k p).mpr ⟨hdvd, hp⟩⟩

end Papers.arxiv_2512_06478
