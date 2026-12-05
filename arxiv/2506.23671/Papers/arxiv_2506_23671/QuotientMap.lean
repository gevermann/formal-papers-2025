module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel Hitchin, "Remarks on the intersection
   of two quadrics", arXiv:2506.23671, https://arxiv.org/abs/2506.23671. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Sym.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Papers.arxiv_2506_23671.VeryStable

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Multiset.UnionInter
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The `\mathbb{Z}_2^{n+2}`-Quotient of `X = Q \cap Q_1` and `\mathrm{Sym}^n(\mathbb{P}^1)`

This module formalizes the quotient theorem stated in Section 1 (lines 78–79) and Section 5,
Remark 2 (line 216) of Nigel Hitchin, *Remarks on the intersection of two quadrics*
(`arXiv:2506.23671`):

> For the intersection `X = Q \cap Q_1` of dimension `n`, the quotient by `\mathbb{Z}_2^{n+2}` is
> isomorphic to `\mathbb{P}^n` realized as the `n`-fold symmetric product of `\mathbb{P}^1`, and
> the very stable points map to the `n`-tuples of *distinct* points.

## Main declarations

- `signAct`, `effectiveSignAct`, `effectiveSignActProj`, `effectiveSignSetoid`: the coordinate
  sign-change action of `\mathbb{Z}_2^{n+2} \cong (\mathbb{Z}^\times)^{n+2}` (of cardinality
  `2^{n+2}`) on `X = Q \cap Q_1 \subset \mathbb{P}^{n+2}`.
- `quadricToProjPoly`, `quadricToProjPoly_eq_iff`, `quadricToProjPoly_surjective`,
  `quadricQuotEquivProjPoly`: the bijection `X / \mathbb{Z}_2^{n+2} \simeq \mathbb{P}(K[z]_{\le n})`
  (`\cong \mathbb{P}^n`) induced by `[x] \mapsto [\mathrm{auxPoly}\,\mu\,x]`.
- `projPolyToSymOnePoint`, `projPolyEquivSymOnePoint`, `projPolyEquivSymP1`: Vieta realization of
  `\mathbb{P}(K[z]_{\le n}) \cong \mathbb{P}^n` as the `n`-fold symmetric product
  `\mathrm{Sym}^n(\mathbb{P}^1)` (`Sym (ℙ K (Fin 2 → K)) n`), recording finite roots with
  multiplicity and `\infty` with multiplicity `n - \deg p`.
- `quadricToSymP1`, `quadricQuotEquivSymP1`, `isVeryStable_iff_symP1_nodup`,
  `quadricQuotEquivSymP1_veryStable_iff`: the composed bijection
  `X / \mathbb{Z}_2^{n+2} \simeq \mathrm{Sym}^n(\mathbb{P}^1)` sending the very stable points of
  `X` precisely onto the `n`-tuples of pairwise distinct points of `\mathbb{P}^1`.

## Source correspondence

- `laumon12.tex`, Section 1 (lines 78–79) and Section 5, Remark 2
  (line 216).
-/

public section

namespace Papers.arxiv_2506_23671

open scoped BigOperators

section SignGroupAction

variable {K : Type*} [Field K]

/-- Coordinatewise sign change `(ε_1 x_1, …, ε_N x_N)` by `ε : Fin N → ℤˣ`. -/
def signAct {N : ℕ} (ε : Fin N → ℤˣ) (x : Fin N → K) : Fin N → K :=
  fun i ↦ (ε i : K) * x i

@[simp]
lemma signAct_apply {N : ℕ} (ε : Fin N → ℤˣ) (x : Fin N → K) (i : Fin N) :
    signAct ε x i = (ε i : K) * x i := by rfl

lemma signAct_one {N : ℕ} (x : Fin N → K) : signAct (1 : Fin N → ℤˣ) x = x := by
  ext i
  simp

lemma signAct_mul {N : ℕ} (ε₁ ε₂ : Fin N → ℤˣ) (x : Fin N → K) :
    signAct (ε₁ * ε₂) x = signAct ε₁ (signAct ε₂ x) := by
  ext i
  simp [mul_assoc]

lemma signAct_smul {N : ℕ} (ε : Fin N → ℤˣ) (c : K) (x : Fin N → K) :
    signAct ε (c • x) = c • signAct ε x := by
  ext i
  simp only [signAct_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma int_unit_sq (u : ℤˣ) : ((u : ℤ) : K) ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

lemma signAct_sq {N : ℕ} (ε : Fin N → ℤˣ) (x : Fin N → K) (i : Fin N) :
    (signAct ε x i) ^ 2 = x i ^ 2 := by
  rw [signAct_apply, mul_pow, int_unit_sq, one_mul]

lemma signAct_eq_zero_iff {N : ℕ} (ε : Fin N → ℤˣ) (x : Fin N → K) :
    signAct ε x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi := congr_fun h i
    simp only [signAct_apply, Pi.zero_apply] at hi
    have hsq : x i ^ 2 = 0 := by
      calc
        x i ^ 2 = ((ε i : K) * x i) ^ 2 := (signAct_sq ε x i).symm
        _ = 0 ^ 2 := by rw [hi]
        _ = 0 := by ring
    exact eq_zero_of_pow_eq_zero hsq
  · intro h
    subst h
    ext i
    simp

/-- Coordinate sign changes preserve the intersection of two quadrics `Q \cap Q_1`. -/
theorem onQuadricIntersection_signAct {N : ℕ} {μ x : Fin N → K} (ε : Fin N → ℤˣ) :
    OnQuadricIntersection μ (signAct ε x) ↔ OnQuadricIntersection μ x := by
  simp only [onQuadricIntersection_iff, ne_eq, signAct_eq_zero_iff, signAct_sq]

/-- Coordinate sign changes leave the auxiliary polynomial `auxPoly μ x` invariant. -/
theorem auxPoly_signAct {N : ℕ} (μ x : Fin N → K) (ε : Fin N → ℤˣ) :
    auxPoly μ (signAct ε x) = auxPoly μ x := by
  simp only [auxPoly_def, signAct_sq]

/-- Effective `\mathbb{Z}_2^{n+2}` action on `K^{n+3}` fixing the `0`-th sign (`ε_0 = 1`) and
acting by signs on coordinates `1, \dots, n+2` (modding out the projectively trivial global sign
`-1 \in (\mathbb{Z}^\times)^{n+3}`). -/
def effectiveSignEmbed {n : ℕ} (ε : Fin (n + 2) → ℤˣ) : Fin (n + 3) → ℤˣ :=
  Fin.cons 1 ε

/-- The effective group `\mathbb{Z}_2^{n+2}` has cardinality `2^{n+2}`. -/
theorem card_effectiveSignGroup (n : ℕ) : Fintype.card (Fin (n + 2) → ℤˣ) = 2 ^ (n + 2) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  have h2 : Fintype.card ℤˣ = 2 := by decide
  rw [h2]

/-- Projective action of `\mathbb{Z}_2^{n+2}` on `X = Q \cap Q_1 \subset \mathbb{P}^{n+2}`. -/
noncomputable def effectiveSignActProj {n : ℕ} {μ : Fin (n + 3) → K}
    (ε : Fin (n + 2) → ℤˣ) (p : quadricIntersectionLocus μ) : quadricIntersectionLocus μ :=
  let v : Fin (n + 3) → K := signAct (effectiveSignEmbed ε) p.1.rep
  have hv : v ≠ 0 := (signAct_eq_zero_iff _ _).not.mpr (Projectivization.rep_ne_zero p.1)
  ⟨Projectivization.mk K v hv, by
    rw [mk_mem_quadricIntersectionLocus_iff hv]
    have hp : OnQuadricIntersection μ p.1.rep := by
      have hmk : Projectivization.mk K p.1.rep (Projectivization.rep_ne_zero p.1) = p.1 :=
        Projectivization.mk_rep p.1
      exact (mk_mem_quadricIntersectionLocus_iff (Projectivization.rep_ne_zero p.1)).mp
        (hmk.symm ▸ p.2)
    exact (onQuadricIntersection_signAct _).mpr hp⟩

lemma effectiveSignActProj_one {n : ℕ} {μ : Fin (n + 3) → K}
    (p : quadricIntersectionLocus μ) :
    effectiveSignActProj (1 : Fin (n + 2) → ℤˣ) p = p := by
  apply Subtype.ext
  dsimp [effectiveSignActProj]
  have hem : effectiveSignEmbed (1 : Fin (n + 2) → ℤˣ) = 1 := by
    ext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl
  have hrep : signAct (effectiveSignEmbed (1 : Fin (n + 2) → ℤˣ)) p.1.rep = p.1.rep := by
    rw [hem, signAct_one]
  calc
    Projectivization.mk K (signAct (effectiveSignEmbed 1) p.1.rep) _
      = Projectivization.mk K p.1.rep (Projectivization.rep_ne_zero p.1) := by
          rw [Projectivization.mk_eq_mk_iff]
          exact ⟨1, by simp [hrep]⟩
    _ = p.1 := Projectivization.mk_rep p.1

lemma effectiveSignActProj_mul {n : ℕ} {μ : Fin (n + 3) → K}
    (ε₁ ε₂ : Fin (n + 2) → ℤˣ) (p : quadricIntersectionLocus μ) :
    effectiveSignActProj (ε₁ * ε₂) p =
      effectiveSignActProj ε₁ (effectiveSignActProj ε₂ p) := by
  apply Subtype.ext
  set v₂ : Fin (n + 3) → K := signAct (effectiveSignEmbed ε₂) p.1.rep
  have hv₂ : v₂ ≠ 0 := (signAct_eq_zero_iff _ _).not.mpr (Projectivization.rep_ne_zero p.1)
  have hmk : Projectivization.mk K (effectiveSignActProj ε₂ p).1.rep
      (Projectivization.rep_ne_zero _) = Projectivization.mk K v₂ hv₂ :=
    Projectivization.mk_rep _
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hmk
  change Projectivization.mk K (signAct (effectiveSignEmbed (ε₁ * ε₂)) p.1.rep) _ =
    Projectivization.mk K (signAct (effectiveSignEmbed ε₁) (effectiveSignActProj ε₂ p).1.rep) _
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨c⁻¹, ?_⟩
  have hem : effectiveSignEmbed (ε₁ * ε₂) = effectiveSignEmbed ε₁ * effectiveSignEmbed ε₂ := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [effectiveSignEmbed]
    · intro j; simp [effectiveSignEmbed]
  rw [Units.smul_def, ← signAct_smul, ← Units.smul_def, ← hc, inv_smul_smul, ← signAct_mul, ← hem]

/-- Orbit equivalence relation on `X = Q \cap Q_1` under the effective `\mathbb{Z}_2^{n+2}`
action. -/
def effectiveSignSetoid {n : ℕ} (μ : Fin (n + 3) → K) :
    Setoid (quadricIntersectionLocus μ) where
  r p q := ∃ ε : Fin (n + 2) → ℤˣ, effectiveSignActProj ε p = q
  iseqv :=
    { refl := fun p ↦ ⟨1, effectiveSignActProj_one p⟩
      symm := fun ⟨ε, hε⟩ ↦ ⟨ε⁻¹, by
        rw [← hε, ← effectiveSignActProj_mul, inv_mul_cancel, effectiveSignActProj_one]⟩
      trans := fun ⟨ε₁, h₁⟩ ⟨ε₂, h₂⟩ ↦ ⟨ε₂ * ε₁, by
        rw [effectiveSignActProj_mul, h₁, h₂]⟩ }

lemma effectiveSignSetoid_iff {n : ℕ} {μ : Fin (n + 3) → K}
    {p q : quadricIntersectionLocus μ} :
    (effectiveSignSetoid μ).r p q ↔
      ∃ ε : Fin (n + 2) → ℤˣ, effectiveSignActProj ε p = q := Iff.rfl

/-- Projective invariance of `OnQuadricIntersection` on representatives of
`quadricIntersectionLocus μ`. -/
lemma rep_onQuadricIntersection {N : ℕ} {μ : Fin N → K} (p : quadricIntersectionLocus μ) :
    OnQuadricIntersection μ p.1.rep := by
  have hmk : Projectivization.mk K p.1.rep (Projectivization.rep_ne_zero p.1) = p.1 :=
    Projectivization.mk_rep p.1
  exact (mk_mem_quadricIntersectionLocus_iff (Projectivization.rep_ne_zero p.1)).mp
    (hmk.symm ▸ p.2)

/-- Projective invariance of `IsVeryStable` on `quadricIntersectionLocus μ` under the
`\mathbb{Z}_2^{n+2}` action. -/
theorem isVeryStable_effectiveSignActProj {n : ℕ} {μ : Fin (n + 3) → K}
    (ε : Fin (n + 2) → ℤˣ) (p : quadricIntersectionLocus μ) :
    IsVeryStable μ (effectiveSignActProj ε p).1.rep ↔ IsVeryStable μ p.1.rep := by
  set v : Fin (n + 3) → K := signAct (effectiveSignEmbed ε) p.1.rep
  have hv : v ≠ 0 := (signAct_eq_zero_iff _ _).not.mpr (Projectivization.rep_ne_zero p.1)
  have hmk : Projectivization.mk K (effectiveSignActProj ε p).1.rep
      (Projectivization.rep_ne_zero _) = Projectivization.mk K v hv :=
    Projectivization.mk_rep _
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hmk
  rw [← hc, Units.smul_def, isVeryStable_smul c.ne_zero]
  -- Compare `IsVeryStable μ (signAct δ x)` with `IsVeryStable μ x`.
  set δ := effectiveSignEmbed ε
  set x := p.1.rep
  have hfn : ∀ y : Fin (n + 3) → K, ∀ i : Fin (n + 3),
      integrableFn μ (signAct δ x) y i = integrableFn μ x (signAct δ y) i := by
    intro y i
    rw [integrableFn_def, integrableFn_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : ((δ i : K) * x i * y j - (δ j : K) * x j * y i) ^ 2 =
        (x i * ((δ j : K) * y j) - x j * ((δ i : K) * y i)) ^ 2 := by
      have hi : ((δ i : K)) ^ 2 = 1 := int_unit_sq (δ i)
      have hj : ((δ j : K)) ^ 2 = 1 := int_unit_sq (δ j)
      have hprod : ((δ i : K) * (δ j : K)) ^ 2 = 1 := by
        rw [mul_pow, hi, hj, one_mul]
      calc
        ((δ i : K) * x i * y j - (δ j : K) * x j * y i) ^ 2
          = ((δ i : K) * (δ j : K)) ^ 2 *
              (x i * ((δ j : K) * y j) - x j * ((δ i : K) * y i)) ^ 2 := by
            have h1 : (δ i : K) * (δ j : K) *
                (x i * ((δ j : K) * y j) - x j * ((δ i : K) * y i)) =
                (δ i : K) * x i * y j * (δ j : K) ^ 2 -
                  (δ j : K) * x j * y i * (δ i : K) ^ 2 := by ring
            rw [← mul_pow, h1, hi, hj]
            ring
        _ = (x i * ((δ j : K) * y j) - x j * ((δ i : K) * y i)) ^ 2 := by rw [hprod, one_mul]
    simp only [signAct_apply]
    rw [hsq]
  have hamb : ∀ y : Fin (n + 3) → K,
      y ∈ cotangentAmbient (signAct δ x) ↔ signAct δ y ∈ cotangentAmbient x := by
    intro y
    rw [mem_cotangentAmbient_iff, mem_cotangentAmbient_iff]
    have hsum : ∑ i : Fin (n + 3), signAct δ x i * y i =
        ∑ i : Fin (n + 3), x i * signAct δ y i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [signAct_apply]; ring
    rw [hsum]
  have hcon : ∀ y : Fin (n + 3) → K,
      y ∈ conormalSubspace μ (signAct δ x) ↔ signAct δ y ∈ conormalSubspace μ x := by
    intro y
    rw [mem_conormalSubspace_iff, mem_conormalSubspace_iff]
    constructor
    · rintro ⟨t, s, rfl⟩
      refine ⟨t, s, funext fun i ↦ ?_⟩
      have hi : ((δ i : K)) ^ 2 = 1 := int_unit_sq (δ i)
      simp only [signAct_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, muScale_apply]
      linear_combination (t * x i + s * μ i * x i) * hi
    · rintro ⟨t, s, h⟩
      refine ⟨t, s, funext fun i ↦ ?_⟩
      have hi := congr_fun h i
      have hsq : ((δ i : K)) ^ 2 = 1 := int_unit_sq (δ i)
      simp only [signAct_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, muScale_apply] at hi ⊢
      linear_combination (δ i : K) * hi - y i * hsq
  have hinv_act : ∀ y : Fin (n + 3) → K, signAct δ (signAct δ y) = y := by
    intro y
    ext i
    have hsq : ((δ i : K)) ^ 2 = 1 := int_unit_sq (δ i)
    simp only [signAct_apply]
    linear_combination y i * hsq
  rw [isVeryStable_def, isVeryStable_def]
  constructor
  · intro h y hy hf
    have h1 : signAct δ y ∈ conormalSubspace μ (signAct δ x) := by
      refine h (signAct δ y) ((hamb _).mpr (by rw [hinv_act]; exact hy)) fun i ↦ ?_
      rw [hfn, hinv_act]
      exact hf i
    rw [hcon, hinv_act] at h1
    exact h1
  · intro h y hy hf
    rw [hcon]
    refine h (signAct δ y) ((hamb y).mp hy) fun i ↦ ?_
    rw [← hfn]
    exact hf i

end SignGroupAction

section QuotientToProjectiveSpace

variable {K : Type*} [Field K]

/-- The auxiliary polynomial `auxPoly μ x` packaged inside the `(n + 1)`-dimensional space
`Polynomial.degreeLE K n`. -/
noncomputable def auxPolyDegLE {n : ℕ} {μ x : Fin (n + 3) → K}
    (hx : OnQuadricIntersection μ x) : Polynomial.degreeLE K n :=
  ⟨auxPoly μ x, Polynomial.mem_degreeLE.mpr (le_trans Polynomial.degree_le_natDegree
    (WithBot.coe_le_coe.mpr (by simpa using auxPoly_natDegree_le hx)))⟩

@[simp]
lemma auxPolyDegLE_val {n : ℕ} {μ x : Fin (n + 3) → K} (hx : OnQuadricIntersection μ x) :
    (auxPolyDegLE hx).1 = auxPoly μ x := by rfl

lemma auxPolyDegLE_ne_zero {n : ℕ} {μ x : Fin (n + 3) → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) : auxPolyDegLE hx ≠ 0 := by
  intro h0
  have hval : auxPoly μ x = 0 := congrArg Subtype.val h0
  exact auxPoly_ne_zero hμ ((onQuadricIntersection_iff μ x).mp hx).1 hval

/-- The morphism `X = Q \cap Q_1 \to \mathbb{P}(K[z]_{\le n}) \cong \mathbb{P}^n` sending `[x]` to
the projective class of `p(z) = \mathrm{auxPoly}\,\mu\,x`. -/
noncomputable def quadricToProjPoly {n : ℕ} {μ : Fin (n + 3) → K} (hμ : Function.Injective μ)
    (p : quadricIntersectionLocus μ) : Projectivization K (Polynomial.degreeLE K n) :=
  Projectivization.mk K (auxPolyDegLE (rep_onQuadricIntersection p))
    (auxPolyDegLE_ne_zero hμ (rep_onQuadricIntersection p))

private lemma exists_sqrt_of_isAlgClosed [IsAlgClosed K] (c : K) : ∃ r : K, r ^ 2 = c := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C c).degree ≠ 0 := by
    have hm := Polynomial.monic_X_pow_sub_C c (by norm_num : 2 ≠ 0)
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.natDegree_X_pow_sub_C]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨r, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr
  exact hr

/-- Over an algebraically closed field, two points of `X = Q \cap Q_1` have the same image under
`quadricToProjPoly` if and only if they lie in the same `\mathbb{Z}_2^{n+2}`-orbit. -/
theorem quadricToProjPoly_eq_iff [IsAlgClosed K] {n : ℕ} {μ : Fin (n + 3) → K}
    (hμ : Function.Injective μ) (p q : quadricIntersectionLocus μ) :
    quadricToProjPoly hμ p = quadricToProjPoly hμ q ↔ (effectiveSignSetoid μ).r p q := by
  classical
  constructor
  · intro heq
    have heq' := heq.symm
    rw [quadricToProjPoly, quadricToProjPoly, Projectivization.mk_eq_mk_iff] at heq'
    obtain ⟨c, hc⟩ := heq'
    have hc_poly : (c : K) • auxPoly μ p.1.rep = auxPoly μ q.1.rep := by
      have hval := congrArg Subtype.val hc
      simpa [auxPolyDegLE_val, Units.smul_def] using hval
    have hsq_coord : ∀ i : Fin (n + 3), (c : K) * p.1.rep i ^ 2 = q.1.rep i ^ 2 := by
      intro i
      have hev := congrArg (Polynomial.eval (μ i)) hc_poly
      rw [Polynomial.eval_smul, smul_eq_mul, auxPoly_eval_mu, auxPoly_eval_mu] at hev
      have hprod : ∏ j ∈ Finset.univ.erase i, (μ i - μ j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦
          sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase hj (hμ h).symm
      apply mul_right_cancel₀ hprod
      linear_combination hev
    obtain ⟨r, hr⟩ := exists_sqrt_of_isAlgClosed (c : K)
    have hr0 : r ≠ 0 := fun h0 ↦ c.ne_zero (by rw [← hr, h0]; ring)
    have hsign_all : ∀ i : Fin (n + 3), ∃ u : ℤˣ, (u : K) * (r * p.1.rep i) = q.1.rep i := by
      intro i
      have hdiff : (q.1.rep i - r * p.1.rep i) * (q.1.rep i + r * p.1.rep i) = 0 := by
        linear_combination -hsq_coord i - p.1.rep i ^ 2 * hr
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · exact ⟨1, by simp; linear_combination -h1⟩
      · exact ⟨-1, by simp; linear_combination -h2⟩
    choose δ hδ using hsign_all
    let ε : Fin (n + 2) → ℤˣ := fun j ↦ (δ 0)⁻¹ * δ j.succ
    refine ⟨ε, ?_⟩
    apply Subtype.ext
    dsimp [effectiveSignActProj]
    have hmk : Projectivization.mk K q.1.rep (Projectivization.rep_ne_zero q.1) = q.1 :=
      Projectivization.mk_rep q.1
    rw [← hmk]
    symm
    rw [Projectivization.mk_eq_mk_iff]
    let lam : Kˣ := Units.mk0 ((δ 0 : K) * r) (mul_ne_zero (by
      rcases Int.units_eq_one_or (δ 0) with h | h <;> simp [h]) hr0)
    refine ⟨lam, funext fun i ↦ ?_⟩
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, signAct_apply, lam, Units.val_mk0]
    refine Fin.cases ?_ ?_ i
    · have h0 := hδ 0
      simp only [effectiveSignEmbed, Fin.cons_zero, Units.val_one, Int.cast_one, one_mul]
      linear_combination h0
    · intro j
      have hj := hδ j.succ
      have h0sq : ((δ 0 : K)) ^ 2 = 1 := int_unit_sq (δ 0)
      have hinv : ((δ 0)⁻¹ : ℤˣ) = δ 0 := by
        rcases Int.units_eq_one_or (δ 0) with h | h <;> simp [h]
      simp only [effectiveSignEmbed, Fin.cons_succ, ε, hinv, Units.val_mul, Int.cast_mul]
      linear_combination hj + ((δ j.succ : K) * r * p.1.rep j.succ) * h0sq
  · rintro ⟨ε, rfl⟩
    rw [quadricToProjPoly, quadricToProjPoly, Projectivization.mk_eq_mk_iff]
    set v : Fin (n + 3) → K := signAct (effectiveSignEmbed ε) p.1.rep
    have hv : v ≠ 0 := (signAct_eq_zero_iff _ _).not.mpr (Projectivization.rep_ne_zero p.1)
    have hmk : Projectivization.mk K (effectiveSignActProj ε p).1.rep
        (Projectivization.rep_ne_zero _) = Projectivization.mk K v hv :=
      Projectivization.mk_rep _
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hmk
    refine ⟨(c ^ 2)⁻¹, Subtype.ext ?_⟩
    have haux_scale : auxPoly μ (c • v) = (c : K) ^ 2 • auxPoly μ v := by
      rw [auxPoly_def, auxPoly_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, mul_pow, Polynomial.C_mul,
        Polynomial.smul_eq_C_mul, mul_assoc]
    have haux_v : auxPoly μ v = auxPoly μ p.1.rep := auxPoly_signAct μ p.1.rep _
    have h1 : auxPoly μ (effectiveSignActProj ε p).1.rep = (c : K) ^ 2 • auxPoly μ p.1.rep := by
      rw [← hc, haux_scale, haux_v]
    simp only [auxPolyDegLE_val, Submodule.coe_smul_of_tower, Units.smul_def,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    rw [h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 c.ne_zero), one_smul]

/-- Over an algebraically closed field, `quadricToProjPoly` is surjective onto
`\mathbb{P}(K[z]_{\le n}) \cong \mathbb{P}^n`. -/
theorem quadricToProjPoly_surjective [IsAlgClosed K] {n : ℕ} {μ : Fin (n + 3) → K}
    (hμ : Function.Injective μ) :
    Function.Surjective (quadricToProjPoly (n := n) hμ) := by
  classical
  intro P
  set f : Polynomial K := P.rep.1
  have hf0 : f ≠ 0 := by
    intro h0
    exact Projectivization.rep_ne_zero P (Subtype.ext h0)
  have hf_deg : f.natDegree ≤ n := by
    have hle : f.degree ≤ (n : WithBot ℕ) := Polynomial.mem_degreeLE.mp P.rep.2
    exact Polynomial.natDegree_le_of_degree_le hle
  let w : Fin (n + 3) → K :=
    fun i ↦ f.eval (μ i) / ∏ j ∈ Finset.univ.erase i, (μ i - μ j)
  choose x hx_sq using fun i : Fin (n + 3) ↦ exists_sqrt_of_isAlgClosed (w i)
  have haux_eq : auxPoly μ x = f := by
    have hdeg_aux : (auxPoly μ x).natDegree < n + 3 := by
      rw [auxPoly_def]
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun i _ ↦ ?_⟩
      refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [eraseProd_natDegree]
      omega
    -- Lagrange uniqueness at the `n + 3` distinct points `μ i`.
    by_contra hne
    have hsub : auxPoly μ x - f ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_sub : (auxPoly μ x - f).natDegree < n + 3 :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hdeg_aux (by omega))
    have hroots : Finset.univ.image μ ⊆ (auxPoly μ x - f).roots.toFinset := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
        Polynomial.eval_sub, auxPoly_eval_mu, hx_sq i]
      have hprod : ∏ j ∈ Finset.univ.erase i, (μ i - μ j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦
          sub_ne_zero.mpr fun h ↦ Finset.ne_of_mem_erase hj (hμ h).symm
      dsimp [w]
      rw [div_mul_cancel₀ _ hprod, sub_self]
    have hcard1 : (Finset.univ.image μ).card = n + 3 := by
      rw [Finset.card_image_of_injective _ hμ, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (Finset.univ.image μ).card ≤ (auxPoly μ x - f).roots.card :=
      le_trans (Finset.card_le_card hroots) (Multiset.toFinset_card_le _)
    have hcard3 : (auxPoly μ x - f).roots.card ≤ (auxPoly μ x - f).natDegree :=
      Polynomial.card_roots' _
    omega
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at haux_eq
    have hzero : auxPoly μ (0 : Fin (n + 3) → K) = 0 := by
      simp [auxPoly_def]
    rw [hzero] at haux_eq
    exact hf0 haux_eq.symm
  have hq : ∑ i : Fin (n + 3), x i ^ 2 = 0 := by
    have hc : (auxPoly μ x).coeff (n + 2) = ∑ i : Fin (n + 3), x i ^ 2 := by
      rw [auxPoly_def, ← Polynomial.lcoeff_apply (R := K), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
      have h := eraseProd_coeff_sub μ i 0 (by omega)
      simp only [Nat.sub_zero, pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at h
      have hn2 : n + 3 - 1 = n + 2 := by omega
      rw [hn2] at h
      rw [h, mul_one]
    rw [← hc, haux_eq]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hq1 : ∑ i : Fin (n + 3), μ i * x i ^ 2 = 0 := by
    have hc : (auxPoly μ x).coeff (n + 1) =
        (polePoly μ).coeff (n + 2) * (∑ i : Fin (n + 3), x i ^ 2) +
          ∑ i : Fin (n + 3), μ i * x i ^ 2 := by
      rw [auxPoly_def, ← Polynomial.lcoeff_apply (R := K), map_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
      have h := eraseProd_coeff_sub μ i 1 (by omega)
      have hn1 : n + 3 - 1 - 1 = n + 1 := by omega
      have hn2 : n + 3 - 1 + 0 = n + 2 := by omega
      rw [hn1, Finset.sum_range_one, hn2, pow_one, pow_zero, mul_one] at h
      rw [h]
      ring
    rw [hq, mul_zero, zero_add] at hc
    rw [← hc, haux_eq]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hx_on : OnQuadricIntersection μ x := (onQuadricIntersection_iff μ x).mpr ⟨hx0, hq, hq1⟩
  let pt : quadricIntersectionLocus μ :=
    ⟨Projectivization.mk K x hx0, (mk_mem_quadricIntersectionLocus_iff hx0).mpr hx_on⟩
  refine ⟨pt, ?_⟩
  have hmk_pt : Projectivization.mk K pt.1.rep (Projectivization.rep_ne_zero pt.1) =
      Projectivization.mk K x hx0 :=
    Projectivization.mk_rep pt.1
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hmk_pt
  have hmk_P : Projectivization.mk K P.rep (Projectivization.rep_ne_zero P) = P :=
    Projectivization.mk_rep P
  rw [← hmk_P, quadricToProjPoly, Projectivization.mk_eq_mk_iff]
  refine ⟨c ^ 2, Subtype.ext ?_⟩
  have haux_scale : auxPoly μ (c • x) = (c : K) ^ 2 • auxPoly μ x := by
    rw [auxPoly_def, auxPoly_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, mul_pow, Polynomial.C_mul,
      Polynomial.smul_eq_C_mul, mul_assoc]
  simp only [auxPolyDegLE_val, Submodule.coe_smul_of_tower, Units.smul_def,
    Units.val_pow_eq_pow_val]
  rw [← hc, haux_scale, haux_eq]

/-- The bijection `X / \mathbb{Z}_2^{n+2} \simeq \mathbb{P}(K[z]_{\le n}) \cong \mathbb{P}^n`
(Section 1, lines 78–79). -/
noncomputable def quadricQuotEquivProjPoly [IsAlgClosed K] {n : ℕ} {μ : Fin (n + 3) → K}
    (hμ : Function.Injective μ) :
    Quotient (effectiveSignSetoid μ) ≃ Projectivization K (Polynomial.degreeLE K n) := by
  let f : Quotient (effectiveSignSetoid μ) → Projectivization K (Polynomial.degreeLE K n) :=
    Quotient.lift (quadricToProjPoly hμ) fun p q hr ↦ (quadricToProjPoly_eq_iff hμ p q).mpr hr
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨p, rfl⟩ := Quotient.exists_rep a
      obtain ⟨q, rfl⟩ := Quotient.exists_rep b
      exact Quotient.sound ((quadricToProjPoly_eq_iff hμ p q).mp hab)
    · intro P
      obtain ⟨p, hp⟩ := quadricToProjPoly_surjective hμ P
      exact ⟨⟦p⟧, hp⟩
  exact Equiv.ofBijective f hbij

@[simp]
lemma quadricQuotEquivProjPoly_mk [IsAlgClosed K] {n : ℕ} {μ : Fin (n + 3) → K}
    (hμ : Function.Injective μ) (p : quadricIntersectionLocus μ) :
    quadricQuotEquivProjPoly hμ ⟦p⟧ = quadricToProjPoly hμ p := by rfl

/-- The vector space `Polynomial.degreeLE K n` has dimension `n + 1`, confirming that
`Projectivization K (Polynomial.degreeLE K n)` is `\mathbb{P}^n`. -/
theorem finrank_degreeLE_eq (n : ℕ) :
    Module.finrank K (Polynomial.degreeLE K n) = n + 1 := by
  have heq : Polynomial.degreeLE K n = Polynomial.degreeLT K (n + 1) := by
    ext p
    simp only [Polynomial.mem_degreeLE, Polynomial.mem_degreeLT, Nat.cast_withBot]
    cases p.degree with
    | bot => simp
    | coe d =>
      rw [WithBot.coe_le_coe]
      change d ≤ n ↔ WithBot.some d < WithBot.some (n + 1)
      rw [WithBot.coe_lt_coe]
      omega
  rw [heq, Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K (n + 1)), Fintype.card_fin]

end QuotientToProjectiveSpace

section SymmetricProductOfP1

/-- Extract finite points of `OnePoint α`, mapping `OnePoint.infty` to `none`. -/
def onePointToOption {α : Type*} (o : OnePoint α) : Option α :=
  match o with
  | OnePoint.infty => none
  | OnePoint.some r => some r

lemma onePointToOption_infty {α : Type*} :
    onePointToOption (OnePoint.infty : OnePoint α) = none := by rfl

lemma onePointToOption_some {α : Type*} (r : α) :
    onePointToOption (OnePoint.some r) = some r := by rfl

private lemma card_filterMap_le {α β : Type*} (f : α → Option β) (m : Multiset α) :
    (m.filterMap f).card ≤ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    cases h : f a with
    | none =>
      rw [Multiset.filterMap_cons_none a m h, Multiset.card_cons]
      omega
    | some b =>
      rw [Multiset.filterMap_cons_some f a m h, Multiset.card_cons, Multiset.card_cons]
      omega

variable {K : Type*} [Field K]

private noncomputable def onePointEquivP1 :
    OnePoint K ≃ Projectivization K (Fin 2 → K) :=
  @OnePoint.equivProjectivization K _ (Classical.decEq K)

/-- The unordered `n`-tuple of roots in `\mathbb{P}^1 = \mathrm{OnePoint}\,K = K \cup \{\infty\}`
of a nonzero polynomial `p` of degree at most `n`, recording finite roots with multiplicity and
`\infty` with multiplicity `n - \deg p`. -/
noncomputable def polyRootsSymOnePoint [IsAlgClosed K] {n : ℕ} (p : Polynomial K)
    (_hp : p ≠ 0) (hdeg : p.natDegree ≤ n) : Sym (OnePoint K) n :=
  ⟨p.roots.map (OnePoint.some : K → OnePoint K) +
    Multiset.replicate (n - p.natDegree) (OnePoint.infty : OnePoint K), by
    have hsplit : p.Splits := by
      simpa using IsAlgClosed.splits_domain (f := RingHom.id K) p
    rw [Multiset.card_add, Multiset.card_map, hsplit.natDegree_eq_card_roots.symm,
      Multiset.card_replicate]
    omega⟩

lemma polyRootsSymOnePoint_smul [IsAlgClosed K] {n : ℕ} {c : K} (hc : c ≠ 0) (p : Polynomial K)
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ n) :
    polyRootsSymOnePoint (c • p) (smul_ne_zero hc hp)
      (le_trans (Polynomial.natDegree_smul_le c p) hdeg) =
      polyRootsSymOnePoint p hp hdeg := by
  apply Subtype.ext
  have hroots : (c • p).roots = p.roots := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.roots_C_mul _ hc]
  have hdeg_eq : (c • p).natDegree = p.natDegree := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hc]
  simp only [polyRootsSymOnePoint, hroots, hdeg_eq]

/-- The Vieta map `\mathbb{P}(K[z]_{\le n}) \to \mathrm{Sym}^n(\mathrm{OnePoint}\,K)`. -/
noncomputable def projPolyToSymOnePoint [IsAlgClosed K] {n : ℕ}
    (P : Projectivization K (Polynomial.degreeLE K n)) : Sym (OnePoint K) n :=
  polyRootsSymOnePoint P.rep.1
    (fun h0 ↦ Projectivization.rep_ne_zero P (Subtype.ext h0))
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp P.rep.2))

lemma projPolyToSymOnePoint_mk [IsAlgClosed K] {n : ℕ} (p : Polynomial.degreeLE K n)
    (hp : p ≠ 0) :
    projPolyToSymOnePoint (Projectivization.mk K p hp) =
      polyRootsSymOnePoint p.1 (fun h0 ↦ hp (Subtype.ext h0))
        (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp p.2)) := by
  have hmk : Projectivization.mk K (Projectivization.mk K p hp).rep
      (Projectivization.rep_ne_zero _) = Projectivization.mk K p hp :=
    Projectivization.mk_rep _
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hmk
  have hval : (c : K) • p.1 = (Projectivization.mk K p hp).rep.1 := by
    have h := congrArg Subtype.val hc
    simpa [Units.smul_def] using h
  rw [projPolyToSymOnePoint]
  have hsm := polyRootsSymOnePoint_smul c.ne_zero p.1 (fun h0 ↦ hp (Subtype.ext h0))
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp p.2))
  rw [← hsm]
  congr 1
  exact hval.symm

/-- Construct a monic polynomial of degree `\le n` from `s \in \mathrm{Sym}^n(\mathbb{P}^1)`
by taking the product of `(X - C r)` over all finite points `r` in `s`. -/
noncomputable def symOnePointToPoly {n : ℕ} (s : Sym (OnePoint K) n) : Polynomial K :=
  ((s.val.filterMap onePointToOption).map
    (fun r : K ↦ Polynomial.X - Polynomial.C r)).prod

lemma symOnePointToPoly_monic {n : ℕ} (s : Sym (OnePoint K) n) :
    (symOnePointToPoly s).Monic := by
  rw [symOnePointToPoly]
  exact Polynomial.monic_multiset_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r

lemma symOnePointToPoly_natDegree {n : ℕ} (s : Sym (OnePoint K) n) :
    (symOnePointToPoly s).natDegree =
      (s.val.filterMap onePointToOption).card := by
  rw [symOnePointToPoly, Polynomial.natDegree_multiset_prod_of_monic _ fun q hq ↦ by
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq
    exact Polynomial.monic_X_sub_C r]
  rw [Multiset.map_map]
  have hfn : (Polynomial.natDegree ∘ fun r : K ↦ Polynomial.X - Polynomial.C r) = fun _ ↦ 1 := by
    ext r; simp
  rw [hfn, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]

lemma symOnePointToPoly_natDegree_le {n : ℕ} (s : Sym (OnePoint K) n) :
    (symOnePointToPoly s).natDegree ≤ n := by
  rw [symOnePointToPoly_natDegree]
  exact le_trans (card_filterMap_le _ _) (le_of_eq s.prop)

lemma symOnePointToPoly_roots {n : ℕ} (s : Sym (OnePoint K) n) :
    (symOnePointToPoly s).roots = s.val.filterMap onePointToOption := by
  rw [symOnePointToPoly, Polynomial.roots_multiset_prod_X_sub_C]

omit [Field K] in
private lemma multiset_onePoint_decomp (m : Multiset (OnePoint K)) :
    (m.filterMap onePointToOption).map (OnePoint.some : K → OnePoint K) +
      Multiset.replicate
        (m.card - (m.filterMap onePointToOption).card) (OnePoint.infty : OnePoint K) =
      m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    cases a with
    | infty =>
      have hfm : ((OnePoint.infty : OnePoint K) ::ₘ m).filterMap onePointToOption =
          m.filterMap onePointToOption :=
        Multiset.filterMap_cons_none _ m onePointToOption_infty
      have hcard_le : (m.filterMap onePointToOption).card ≤ m.card :=
        card_filterMap_le _ _
      rw [hfm, Multiset.card_cons, Nat.sub_add_comm hcard_le, Multiset.replicate_add,
        Multiset.replicate_one, ← add_assoc, add_comm _ {(OnePoint.infty : OnePoint K)},
        Multiset.singleton_add, ih]
    | coe r =>
      have hfm : ((OnePoint.some r) ::ₘ m).filterMap onePointToOption =
          r ::ₘ m.filterMap onePointToOption :=
        Multiset.filterMap_cons_some onePointToOption (OnePoint.some r) m (onePointToOption_some r)
      change ((OnePoint.some r) ::ₘ m).filterMap onePointToOption |>.map OnePoint.some |>
        fun t ↦ t + Multiset.replicate
          (((OnePoint.some r) ::ₘ m).card -
            (((OnePoint.some r) ::ₘ m).filterMap onePointToOption).card)
          (OnePoint.infty : OnePoint K) = (OnePoint.some r) ::ₘ m
      dsimp only
      rw [hfm, Multiset.map_cons, Multiset.card_cons, Multiset.card_cons,
        Nat.add_sub_add_right, Multiset.cons_add, ih]

/-- Vieta bijection `\mathbb{P}(K[z]_{\le n}) \simeq \mathrm{Sym}^n(\mathrm{OnePoint}\,K)`
over an algebraically closed field `K`. -/
noncomputable def projPolyEquivSymOnePoint [IsAlgClosed K] (n : ℕ) :
    Projectivization K (Polynomial.degreeLE K n) ≃ Sym (OnePoint K) n where
  toFun := projPolyToSymOnePoint
  invFun s :=
    Projectivization.mk K
      ⟨symOnePointToPoly s, Polynomial.mem_degreeLE.mpr (le_trans Polynomial.degree_le_natDegree
        (WithBot.coe_le_coe.mpr (symOnePointToPoly_natDegree_le s)))⟩
      (fun h0 ↦ (symOnePointToPoly_monic s).ne_zero (congrArg Subtype.val h0))
  left_inv P := by
    have hmk : Projectivization.mk K P.rep (Projectivization.rep_ne_zero P) = P :=
      Projectivization.mk_rep P
    nth_rw 2 [← hmk]
    rw [Projectivization.mk_eq_mk_iff]
    set p : Polynomial K := P.rep.1
    have hp0 : p ≠ 0 := fun h0 ↦ Projectivization.rep_ne_zero P (Subtype.ext h0)
    have hsplit : p.Splits := by
      simpa using IsAlgClosed.splits_domain (f := RingHom.id K) p
    have hfm : (projPolyToSymOnePoint P).val.filterMap onePointToOption = p.roots := by
      dsimp [projPolyToSymOnePoint, polyRootsSymOnePoint]
      rw [Multiset.filterMap_add]
      have h1 : (p.roots.map (OnePoint.some : K → OnePoint K)).filterMap
          onePointToOption = p.roots := by
        rw [Multiset.filterMap_map]
        have hcomp : onePointToOption ∘ (OnePoint.some : K → OnePoint K) = some := by
          ext r; rfl
        rw [hcomp, Multiset.filterMap_some]
      have h2 : (Multiset.replicate (n - p.natDegree) (OnePoint.infty : OnePoint K)).filterMap
          onePointToOption = 0 := by
        induction (n - p.natDegree) with
        | zero => simp
        | succ k ih =>
          rw [Multiset.replicate_succ,
            Multiset.filterMap_cons_none _ _ onePointToOption_infty, ih]
      rw [h1, h2, add_zero]
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    refine ⟨(Units.mk0 p.leadingCoeff hlc)⁻¹, Subtype.ext ?_⟩
    simp only [Submodule.coe_smul_of_tower, Units.smul_def, Units.val_inv_eq_inv_val,
      Units.val_mk0, Polynomial.smul_eq_C_mul]
    rw [symOnePointToPoly, hfm]
    have heq : p = Polynomial.C p.leadingCoeff *
        (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
      hsplit.eq_prod_roots
    calc
      Polynomial.C p.leadingCoeff⁻¹ * p
        = Polynomial.C p.leadingCoeff⁻¹ *
            (Polynomial.C p.leadingCoeff *
              (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod) := by rw [← heq]
      _ = (Polynomial.C p.leadingCoeff⁻¹ * Polynomial.C p.leadingCoeff) *
            (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by rw [mul_assoc]
      _ = (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hlc, map_one, one_mul]
  right_inv s := by
    rw [projPolyToSymOnePoint_mk]
    apply Subtype.ext
    dsimp [polyRootsSymOnePoint]
    rw [symOnePointToPoly_roots, symOnePointToPoly_natDegree]
    have hsub : n - (s.val.filterMap onePointToOption).card =
        s.val.card - (s.val.filterMap onePointToOption).card := by
      rw [s.prop]
    rw [hsub]
    exact multiset_onePoint_decomp s.val

/-- Vieta bijection realizing `\mathbb{P}(K[z]_{\le n}) \cong \mathbb{P}^n` as the `n`-fold
symmetric product `\mathrm{Sym}^n(\mathbb{P}^1)` (`Sym (ℙ K (Fin 2 → K)) n`). -/
noncomputable def projPolyEquivSymP1 [IsAlgClosed K] (n : ℕ) :
    Projectivization K (Polynomial.degreeLE K n) ≃ Sym (Projectivization K (Fin 2 → K)) n :=
  (projPolyEquivSymOnePoint n).trans (Sym.equivCongr onePointEquivP1)

/-- **Section 1 Quotient Theorem** (lines 78–79): for the `n`-dimensional intersection of two
quadrics `X = Q \cap Q_1 \subset \mathbb{P}^{n+2}` over an algebraically closed field `K`, the
quotient `X / \mathbb{Z}_2^{n+2}` is in canonical bijection with `\mathrm{Sym}^n(\mathbb{P}^1)`. -/
noncomputable def quadricQuotEquivSymP1 [IsAlgClosed K] {n : ℕ} {μ : Fin (n + 3) → K}
    (hμ : Function.Injective μ) :
    Quotient (effectiveSignSetoid μ) ≃ Sym (Projectivization K (Fin 2 → K)) n :=
  (quadricQuotEquivProjPoly hμ).trans (projPolyEquivSymP1 n)

/-- The composed map `X \to \mathrm{Sym}^n(\mathbb{P}^1)` sending `[x]` to the `n`-tuple of
projective roots of `p(z) = \mathrm{auxPoly}\,\mu\,x`. -/
noncomputable def quadricToSymP1 [IsAlgClosed K] {n : ℕ} {μ : Fin (n + 3) → K}
    (hμ : Function.Injective μ) (p : quadricIntersectionLocus μ) :
    Sym (Projectivization K (Fin 2 → K)) n :=
  quadricQuotEquivSymP1 hμ ⟦p⟧

/-- A nonzero polynomial `p` of degree `\le n` over an algebraically closed field satisfies
`HasDistinctProjectiveRoots n p` if and only if its `n`-tuple of roots in `\mathbb{P}^1`
is pairwise distinct (`Nodup`). -/
theorem hasDistinctProjectiveRoots_iff_symOnePoint_nodup [IsAlgClosed K] {n : ℕ}
    {p : Polynomial K} (hp : p ≠ 0) (hdeg : p.natDegree ≤ n) :
    HasDistinctProjectiveRoots n p ↔ (polyRootsSymOnePoint p hp hdeg).val.Nodup := by
  rw [hasDistinctProjectiveRoots_iff_rootMultiplicity hp]
  dsimp [polyRootsSymOnePoint]
  rw [Multiset.nodup_add]
  have hdisj : Disjoint (p.roots.map (OnePoint.some : K → OnePoint K))
      (Multiset.replicate (n - p.natDegree) (OnePoint.infty : OnePoint K)) := by
    rw [Multiset.disjoint_left]
    intro a ha hinf
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp ha
    have heq := Multiset.eq_of_mem_replicate hinf
    exact OnePoint.coe_ne_infty r heq
  have hnodup_map : (p.roots.map (OnePoint.some : K → OnePoint K)).Nodup ↔ p.roots.Nodup :=
    Multiset.nodup_map_iff_of_injective OnePoint.coe_injective
  have hnodup_roots : p.roots.Nodup ↔ ∀ r : K, p.rootMultiplicity r ≤ 1 := by
    classical
    rw [Multiset.nodup_iff_count_le_one]
    simp_rw [Polynomial.count_roots]
  have hnodup_rep : (Multiset.replicate (n - p.natDegree) (OnePoint.infty : OnePoint K)).Nodup ↔
      n - 1 ≤ p.natDegree := by
    change (↑(List.replicate (n - p.natDegree) (OnePoint.infty : OnePoint K)) :
      Multiset (OnePoint K)).Nodup ↔ n - 1 ≤ p.natDegree
    rw [Multiset.coe_nodup, List.nodup_replicate]
    omega
  rw [hnodup_map, hnodup_roots, hnodup_rep]
  simp [hdisj]

/-- **Section 1 & Section 5 Main Geometric Characterization** (lines 78–79, 204–211): under the
quotient map `X \to X / \mathbb{Z}_2^{n+2} \simeq \mathrm{Sym}^n(\mathbb{P}^1)`, a point of
`X = Q \cap Q_1` is very stable if and only if its image in `\mathrm{Sym}^n(\mathbb{P}^1)` is an
`n`-tuple of *distinct* points of `\mathbb{P}^1`. -/
theorem isVeryStable_iff_symP1_nodup [IsAlgClosed K] {n : ℕ} {μ : Fin (n + 3) → K}
    (hμ : Function.Injective μ) (p : quadricIntersectionLocus μ) :
    IsVeryStable μ p.1.rep ↔ (quadricToSymP1 hμ p).val.Nodup := by
  have hx := rep_onQuadricIntersection p
  rw [isVeryStable_iff_hasDistinctProjectiveRoots hμ hx]
  have hp0 : auxPoly μ p.1.rep ≠ 0 :=
    auxPoly_ne_zero hμ ((onQuadricIntersection_iff μ p.1.rep).mp hx).1
  have hdeg : (auxPoly μ p.1.rep).natDegree ≤ n := by
    simpa using auxPoly_natDegree_le hx
  rw [hasDistinctProjectiveRoots_iff_symOnePoint_nodup hp0 hdeg]
  change (polyRootsSymOnePoint (auxPoly μ p.1.rep) hp0 hdeg).val.Nodup ↔
    ((Sym.equivCongr onePointEquivP1)
      (projPolyEquivSymOnePoint n (quadricToProjPoly hμ p))).val.Nodup
  have hmap : ((Sym.equivCongr onePointEquivP1)
      (projPolyEquivSymOnePoint n (quadricToProjPoly hμ p))).val =
      (projPolyEquivSymOnePoint n (quadricToProjPoly hμ p)).val.map
        onePointEquivP1 := rfl
  rw [hmap, Multiset.nodup_map_iff_of_injective onePointEquivP1.injective]
  have heval : projPolyEquivSymOnePoint n (quadricToProjPoly hμ p) =
      polyRootsSymOnePoint (auxPoly μ p.1.rep) hp0 hdeg := by
    dsimp [projPolyEquivSymOnePoint, quadricToProjPoly]
    exact projPolyToSymOnePoint_mk _ _
  rw [heval]

/-- Quotient-level statement of the very stable locus characterization: the image of the very
stable points in `X / \mathbb{Z}_2^{n+2}` under `quadricQuotEquivSymP1 hμ` is precisely the
locus of `n`-tuples of distinct points in `\mathrm{Sym}^n(\mathbb{P}^1)`. -/
theorem quadricQuotEquivSymP1_veryStable_iff [IsAlgClosed K] {n : ℕ} {μ : Fin (n + 3) → K}
    (hμ : Function.Injective μ) (p : quadricIntersectionLocus μ) :
    IsVeryStable μ p.1.rep ↔ (quadricQuotEquivSymP1 hμ ⟦p⟧).val.Nodup :=
  isVeryStable_iff_symP1_nodup hμ p

end SymmetricProductOfP1

end Papers.arxiv_2506_23671
