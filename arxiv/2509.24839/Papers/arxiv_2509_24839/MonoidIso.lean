module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Björn Kriepke, Gohar Kyureghyan,
   "There are siblings of χ which are permutations for n even", arXiv:2509.24839 (v1),
   https://arxiv.org/abs/2509.24839. Original paper copyright (c) 2025 Björn Kriepke and
   Gohar Kyureghyan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2509_24839.LinearRep

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Monoid Isomorphism `G_n ≅ M_n`, Coprimality Criterion, and CRT

Formalizes the algebraic and group-theoretic main results of Section 2 of Kriepke and
Kyureghyan (`arXiv:2509.24839v1`), together with the odd-$n$ bijectivity and kernel properties used
in Sections 3 and 4:

- **Theorem 1** (`thm:isom-monoid`):
  - `gMonoidMulEquivMSubmonoid`: for even $n \ge 2$, $(G_n, \circ)$ is a commutative monoid
    isomorphic to $(\mathcal{M}_n, \cdot)$ via $\varphi$.
  - `bijectiveGMonoidMulEquivRQuotUnits` and `gUnitsMulEquivRQuotUnits`: the group $G_n^*$ of
    bijective maps in $G_n$ is isomorphic to $\mathcal{R}_n^\times$.
- **Theorem 2** (`thm:permutation_iff_gcd_1`, `bijective_evalGammas_iff`):
  for even $n = 2^s m$ ($s \ge 1$, $m$ odd) and $F(X) = 1 + \sum_{i=1}^{n-1} a_i X^i$,
  $\psi([F])$ is a permutation on $\mathbb{F}_2^n$ if and only if $[F] \in \mathcal{R}_n^\times$,
  if and only if $\gcd(F, 1 + X^{n/2}) = 1$, if and only if $\gcd(F, 1 + X^m) = 1$.
- **Consequences & Corollary 1** (`cor:power2`):
  - `not_bijective_chi_of_even`: $\chi = \gamma_0 + \gamma_2$ is not a permutation on
    $\mathbb{F}_2^n$ for even $n \ge 2$.
  - `odd_card_support_of_bijective_evalGammas`: any permutation in $G_n$ for even $n$ has an odd
    number of nonzero $\gamma_{2k}$ terms.
  - `bijective_evalGammas_iff_odd_card_of_pow_two`: when $n = 2^s$ ($s \ge 1$), $f \in G_n$ is a
    permutation if and only if $f$ has an odd number of nonzero terms.
- **Odd-$n$ kernel & bijectivity**: `evalGammas_eq_zero_iff_X_pow_dvd_of_odd`,
  `inv_evalGammas_eq_of_odd`, `inv_evalGammas_eq_of_even`, `bijective_evalGammas_of_odd`.
- **Repaired CRT decomposition & $n = 2$ counterexamples**:
  `crtRingEquivOfEven`, `crtUnitsMulEquivOfEven`, `source_crt_ring_counterexample_at_two`,
  `source_crt_units_counterexample_at_two`.

## Main declarations

- `Papers.«arxiv-2509.24839».gMonoidMulEquivMSubmonoid`: Theorem 1(a).
- `Papers.«arxiv-2509.24839».bijectiveGMonoidMulEquivRQuotUnits`: Theorem 1(b).
- `Papers.«arxiv-2509.24839».bijective_evalGammas_iff`: Theorem 2.
- `Papers.«arxiv-2509.24839».bijective_evalGammas_iff_odd_card_of_pow_two`: Corollary 1.
- `Papers.«arxiv-2509.24839».crtRingEquivOfEven`,
  `Papers.«arxiv-2509.24839».crtUnitsMulEquivOfEven`: repaired CRT isomorphisms.

## Source correspondence

- `siblings_chi_n_even.tex` (`arXiv:2509.24839v1`): Section 2
  (Theorems 1–2, Corollary 1, and Chinese Remainder Theorem decomposition).
-/

@[expose] public section

namespace Papers.arxiv_2509_24839

open BooleanFunction Polynomial

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma zmod2_poly_neg (P : (ZMod 2)[X]) : -P = P := by
  ext k
  rw [coeff_neg]
  rcases zmod2_eq_zero_or_one (P.coeff k) with h | h <;> rw [h] <;> decide

private lemma zmod2_poly_sub (P Q : (ZMod 2)[X]) : P - Q = P + Q := by
  rw [sub_eq_add_neg, zmod2_poly_neg]

private lemma zmod2_poly_add_self (P : (ZMod 2)[X]) : P + P = 0 := by
  ext k
  rw [coeff_add, coeff_zero]
  rcases zmod2_eq_zero_or_one (P.coeff k) with h | h <;> rw [h] <;> decide

private lemma zmod2_poly_add_sq (P Q : (ZMod 2)[X]) : (P + Q) ^ 2 = P ^ 2 + Q ^ 2 := by
  calc (P + Q) ^ 2 = P ^ 2 + (P * Q + P * Q) + Q ^ 2 := by ring
    _ = P ^ 2 + 0 + Q ^ 2 := by rw [zmod2_poly_add_self]
    _ = P ^ 2 + Q ^ 2 := by ring

private lemma X_sub_one_eq_one_add_X : (X - C 1 : (ZMod 2)[X]) = 1 + X := by
  rw [map_one, zmod2_poly_sub, add_comm]

/-! ### Theorem 1: Monoid Isomorphism `G_n ≅ M_n` and Unit Group Isomorphism `G_n^* ≅ R_n^*` -/

section MonoidAndUnitIsomorphism

lemma eval_zero_eq_of_rQuotMk_eq {n : ℕ} (hn2 : 2 ≤ n) {F G : (ZMod 2)[X]}
    (h : rQuotMk n F = rQuotMk n G) : F.eval 0 = G.eval 0 := by
  have hmem : F - G ∈ Ideal.span ({X ^ n + X ^ (n / 2)} : Set (ZMod 2)[X]) :=
    Ideal.Quotient.eq.mp h
  rcases Ideal.mem_span_singleton.mp hmem with ⟨Q, hQ⟩
  have hmod0 : (X ^ n + X ^ (n / 2) : (ZMod 2)[X]).eval 0 = 0 := by
    simp [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n / 2 ≠ 0)]
  have h0 : (F - G).eval 0 = 0 := by
    rw [hQ, eval_mul, hmod0, zero_mul]
  simpa [sub_eq_zero] using h0

lemma mem_gammaSubspace_of_mem_gSet {n : ℕ}
    {f : (Fin n → ZMod 2) → (Fin n → ZMod 2)} (hf : f ∈ GSet n) :
    f ∈ GammaSubspace n := by
  rcases (mem_gSet_iff_exists_poly n f).mp hf with ⟨F, _, rfl⟩
  exact evalGammas_mem_gammaSubspace n F

/-- For even `n ≥ 2`, $(G_n, \circ)$ is a commutative monoid
isomorphic to $(\mathcal{M}_n, \cdot)$ via $\varphi$. -/
noncomputable def gMonoidMulEquivMSubmonoid {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    GMonoid n ≃* MSubmonoid n where
  toFun f :=
    ⟨phiLinearEquiv hn (by omega) ⟨f.1, mem_gammaSubspace_of_mem_gSet f.2⟩,
     by
      rcases (mem_gSet_iff_exists_poly n f.1).mp f.2 with ⟨F, hF0, hF⟩
      refine ⟨F, hF0, ?_⟩
      have hsub : (⟨f.1, mem_gammaSubspace_of_mem_gSet f.2⟩ : GammaSubspace n) =
          ⟨evalGammas n F, evalGammas_mem_gammaSubspace n F⟩ := Subtype.ext hF.symm
      rw [hsub, phiLinearEquiv_evalGammas hn (by omega) F]⟩
  invFun r :=
    ⟨(psiLinearEquiv hn (by omega) r.1 : (Fin n → ZMod 2) → (Fin n → ZMod 2)),
     by
      rcases (mem_mSubmonoid_iff n r.1).mp r.2 with ⟨F, hF0, hrF⟩
      have hsub : r.1 = rQuotMk n F := hrF.symm
      rw [hsub]
      exact (mem_gSet_iff_exists_poly n _).mpr ⟨F, hF0, rfl⟩⟩
  left_inv f := by
    ext x z
    change (psiLinearEquiv hn (by omega)
      ((psiLinearEquiv hn (by omega)).symm
        ⟨f.1, mem_gammaSubspace_of_mem_gSet f.2⟩)).1 x z = f.1 x z
    rw [(psiLinearEquiv hn (by omega)).apply_symm_apply]
  right_inv r := by
    ext
    exact (psiLinearEquiv hn (by omega)).symm_apply_apply r.1
  map_mul' f g := by
    rcases (mem_gSet_iff_exists_poly n f.1).mp f.2 with ⟨F, hF0, hF⟩
    rcases (mem_gSet_iff_exists_poly n g.1).mp g.2 with ⟨G, hG0, hG⟩
    ext
    have hfg : (f * g).1 = evalGammas n (F * G) := by
      change f.1 ∘ g.1 = evalGammas n (F * G)
      rw [← hF, ← hG, evalGammas_comp_eq_mul n hF0 hG0]
    have hsub_fg : (⟨(f * g).1, mem_gammaSubspace_of_mem_gSet (f * g).2⟩ : GammaSubspace n) =
        ⟨evalGammas n (F * G), evalGammas_mem_gammaSubspace n (F * G)⟩ := Subtype.ext hfg
    have hsub_f : (⟨f.1, mem_gammaSubspace_of_mem_gSet f.2⟩ : GammaSubspace n) =
        ⟨evalGammas n F, evalGammas_mem_gammaSubspace n F⟩ := Subtype.ext hF.symm
    have hsub_g : (⟨g.1, mem_gammaSubspace_of_mem_gSet g.2⟩ : GammaSubspace n) =
        ⟨evalGammas n G, evalGammas_mem_gammaSubspace n G⟩ := Subtype.ext hG.symm
    change (phiLinearEquiv hn (by omega)
        ⟨(f * g).1, mem_gammaSubspace_of_mem_gSet (f * g).2⟩) =
      (phiLinearEquiv hn (by omega) ⟨f.1, mem_gammaSubspace_of_mem_gSet f.2⟩) *
      (phiLinearEquiv hn (by omega) ⟨g.1, mem_gammaSubspace_of_mem_gSet g.2⟩)
    rw [hsub_fg, hsub_f, hsub_g, phiLinearEquiv_evalGammas, phiLinearEquiv_evalGammas,
      phiLinearEquiv_evalGammas, map_mul]

@[simp] lemma gMonoidMulEquivMSubmonoid_apply_evalGammas {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n)
    (F : (ZMod 2)[X]) (hF0 : F.eval 0 = 1) :
    ((gMonoidMulEquivMSubmonoid hn hn2
      ⟨evalGammas n F, (mem_gSet_iff_exists_poly n _).mpr ⟨F, hF0, rfl⟩⟩ : MSubmonoid n) :
        RQuot n) = rQuotMk n F := by
  have hf : evalGammas n F ∈ GSet n := (mem_gSet_iff_exists_poly n _).mpr ⟨F, hF0, rfl⟩
  change (phiLinearEquiv hn (by omega)
    ⟨evalGammas n F, mem_gammaSubspace_of_mem_gSet hf⟩) = rQuotMk n F
  exact phiLinearEquiv_evalGammas hn (by omega) F

lemma mem_mSubmonoid_of_isUnit {n : ℕ} (hn2 : 2 ≤ n) {r : RQuot n} (hr : IsUnit r) :
    r ∈ MSubmonoid n := by
  rcases hr with ⟨u, rfl⟩
  obtain ⟨F, hu⟩ := Ideal.Quotient.mk_surjective (u : RQuot n)
  obtain ⟨G, hv⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (RQuot n)ˣ) : RQuot n)
  have huv : rQuotMk n (F * G) = rQuotMk n 1 := by
    rw [map_mul, map_one]
    change rQuotMk n F = (u : RQuot n) at hu
    change rQuotMk n G = ((u⁻¹ : (RQuot n)ˣ) : RQuot n) at hv
    rw [hu, hv]
    exact u.mul_inv
  have heval : (F * G).eval 0 = (1 : (ZMod 2)[X]).eval 0 :=
    eval_zero_eq_of_rQuotMk_eq hn2 huv
  rw [eval_mul, eval_one] at heval
  have hF0 : F.eval 0 = 1 := by
    rcases zmod2_eq_zero_or_one (F.eval 0) with h | h
    · simp [h] at heval
    · exact h
  exact ⟨F, hF0, hu⟩

/-- Every unit of $\mathcal{R}_n$ lies in $\mathcal{M}_n$, giving a group isomorphism
$\mathcal{M}_n^\times \simeq^* \mathcal{R}_n^\times$ for even $n \ge 2$. -/
noncomputable def mSubmonoidUnitsMulEquivRQuotUnits {n : ℕ} (hn2 : 2 ≤ n) :
    (MSubmonoid n)ˣ ≃* (RQuot n)ˣ where
  toFun u := Units.map (MSubmonoid n).subtype u
  invFun u :=
    { val := ⟨u.1, mem_mSubmonoid_of_isUnit hn2 ⟨u, rfl⟩⟩
      inv := ⟨(u⁻¹ : (RQuot n)ˣ).1, mem_mSubmonoid_of_isUnit hn2 ⟨u⁻¹, rfl⟩⟩
      val_inv := Subtype.ext u.mul_inv
      inv_val := Subtype.ext u.inv_mul }
  left_inv u := by ext; rfl
  right_inv u := by ext; rfl
  map_mul' u v := by ext; rfl

/-- The submonoid $G_n^* \subseteq G_n$ of bijective functions in $G_n$. -/
def bijectiveGMonoidSubmonoid (n : ℕ) : Submonoid (GMonoid n) where
  carrier := { f | Function.Bijective f.1 }
  one_mem' := by
    change Function.Bijective (gamma n 0)
    rw [gamma_zero]
    exact Function.bijective_id
  mul_mem' hf hg := hf.comp hg

@[simp] lemma mem_bijectiveGMonoidSubmonoid_iff (n : ℕ) (f : GMonoid n) :
    f ∈ bijectiveGMonoidSubmonoid n ↔ Function.Bijective f.1 :=
  Iff.rfl

lemma isUnit_gMonoid_iff_bijective (n : ℕ) (f : GMonoid n) :
    IsUnit f ↔ Function.Bijective f.1 := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · have hinv : ((u⁻¹ : (GMonoid n)ˣ) * u : GMonoid n) = 1 := Units.inv_mul u
      have hfun : ((u⁻¹ : (GMonoid n)ˣ) * u : GMonoid n).1 = id := by
        have h1 := congrArg GMonoid.toFun hinv
        change ((u⁻¹ : (GMonoid n)ˣ) * u : GMonoid n).1 = gamma n 0 at h1
        exact h1.trans (gamma_zero n)
      calc x = ((u⁻¹ : (GMonoid n)ˣ) * u : GMonoid n).1 x := (congrFun hfun x).symm
        _ = (u⁻¹ : (GMonoid n)ˣ).1 ((u : GMonoid n).1 x) := rfl
        _ = (u⁻¹ : (GMonoid n)ˣ).1 ((u : GMonoid n).1 y) := by rw [hxy]
        _ = ((u⁻¹ : (GMonoid n)ˣ) * u : GMonoid n).1 y := rfl
        _ = y := congrFun hfun y
    · refine ⟨(u⁻¹ : (GMonoid n)ˣ).1 y, ?_⟩
      have hinv : (u * (u⁻¹ : (GMonoid n)ˣ) : GMonoid n) = 1 := Units.mul_inv u
      have hfun : (u * (u⁻¹ : (GMonoid n)ˣ) : GMonoid n).1 = id := by
        have h1 := congrArg GMonoid.toFun hinv
        change (u * (u⁻¹ : (GMonoid n)ˣ) : GMonoid n).1 = gamma n 0 at h1
        exact h1.trans (gamma_zero n)
      exact congrFun hfun y
  · intro hbij
    have : Finite (GMonoid n) :=
      Finite.of_injective (fun g : GMonoid n ↦ g.1) fun a b h ↦ GMonoid.ext h
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ f ^ (k + 1))
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm heq.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hab.symm)
    obtain ⟨d, hdpos, rfl⟩ : ∃ d, 0 < d ∧ b = a + d := ⟨b - a, by omega, by omega⟩
    have hpow : f ^ (a + 1) = f ^ (a + 1) * f ^ d := by
      rw [← pow_add, show a + 1 + d = a + d + 1 by omega, heq]
    have hpow_inj : Function.Injective (f ^ (a + 1)).1 := by
      have hiter : (f ^ (a + 1)).1 = f.1^[a + 1] := by
        induction a + 1 with
        | zero => exact gamma_zero n
        | succ m ih =>
          rw [pow_succ']
          change f.1 ∘ (f ^ m).1 = f.1^[m + 1]
          rw [ih, Function.iterate_succ']
      rw [hiter]
      exact hbij.injective.iterate (a + 1)
    have hid : (1 : GMonoid n) = f ^ d := by
      ext x z
      change gamma n 0 x z = (f ^ d).1 x z
      rw [gamma_zero]
      exact congrFun (hpow_inj (congrFun (congrArg GMonoid.toFun hpow) x)) z
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [pow_succ'] at hid
    exact ⟨⟨f, f ^ d', hid.symm, (mul_comm (f ^ d') f).trans hid.symm⟩, rfl⟩

/-- For even `n ≥ 2`, `(GMonoid n)ˣ` is
isomorphic to `(RQuot n)ˣ`. -/
noncomputable def gUnitsMulEquivRQuotUnits {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    (GMonoid n)ˣ ≃* (RQuot n)ˣ :=
  (Units.mapEquiv (gMonoidMulEquivMSubmonoid hn hn2)).trans
    (mSubmonoidUnitsMulEquivRQuotUnits hn2)

/-- For even `n ≥ 2`, the group `bijectiveGMonoidSubmonoid n`
of bijective maps in $G_n$ is isomorphic to the unit group $\mathcal{R}_n^\times$. -/
noncomputable def bijectiveGMonoidMulEquivRQuotUnits {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    bijectiveGMonoidSubmonoid n ≃* (RQuot n)ˣ where
  toEquiv :=
    { toFun := fun f ↦ gUnitsMulEquivRQuotUnits hn hn2
        ((isUnit_gMonoid_iff_bijective n f.1).mpr f.2).unit
      invFun := fun u ↦ ⟨((gUnitsMulEquivRQuotUnits hn hn2).symm u : GMonoid n),
        (isUnit_gMonoid_iff_bijective n _).mp
          ⟨(gUnitsMulEquivRQuotUnits hn hn2).symm u, rfl⟩⟩
      left_inv := fun f ↦ by
        ext x z
        change ((gUnitsMulEquivRQuotUnits hn hn2).symm
          (gUnitsMulEquivRQuotUnits hn hn2
            ((isUnit_gMonoid_iff_bijective n f.1).mpr f.2).unit) : GMonoid n).1 x z = f.1 x z
        rw [(gUnitsMulEquivRQuotUnits hn hn2).symm_apply_apply]
        rfl
      right_inv := fun u ↦ by ext; simp }
  map_mul' f g := by
    rw [← map_mul]
    ext
    rfl

/-- Explicit `CommGroup` structure on `bijectiveGMonoidSubmonoid n` (the group $G_n^*$ of
bijective functions in $G_n$ under composition) for even `n ≥ 2`. -/
@[instance_reducible]
noncomputable def bijectiveGMonoidCommGroup {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    CommGroup (bijectiveGMonoidSubmonoid n) :=
  let e := bijectiveGMonoidMulEquivRQuotUnits hn hn2
  { (bijectiveGMonoidSubmonoid n).toCommMonoid with
    inv := fun f ↦ e.symm (e f)⁻¹
    inv_mul_cancel := fun f ↦ by
      apply e.injective
      rw [map_mul, e.apply_symm_apply, inv_mul_cancel, map_one] }

/-- For $n \ge 1$, the set of bijective functions in $\Gamma_n$ coincides with the set of
bijective functions in $G_n$ (hence with `bijectiveGMonoidSubmonoid n`). -/
theorem bijective_mem_gammaSubspace_iff_mem_gSet {n : ℕ} (hn0 : 0 < n)
    (f : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    (Function.Bijective f ∧ f ∈ GammaSubspace n) ↔
      (Function.Bijective f ∧ f ∈ GSet n) :=
  ⟨fun ⟨hbij, hmem⟩ ↦ ⟨hbij, mem_gSet_of_mem_gammaSubspace_of_injective hn0 hmem hbij.injective⟩,
    fun ⟨hbij, hmem⟩ ↦ ⟨hbij, mem_gammaSubspace_of_mem_gSet hmem⟩⟩

end MonoidAndUnitIsomorphism

/-! ### Theorem 2 & Corollary 1: Coprimality Characterization of Bijectivity -/

section BijectivityCharacterization

lemma isUnit_quotMk_iff_isCoprime (P F : (ZMod 2)[X]) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 2)[X])) F) ↔ IsCoprime F P := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨G, hv⟩ := Ideal.Quotient.mk_surjective
      ((u⁻¹ : ((ZMod 2)[X] ⧸ Ideal.span ({P} : Set (ZMod 2)[X]))ˣ) :
        (ZMod 2)[X] ⧸ Ideal.span ({P} : Set (ZMod 2)[X]))
    have hmul :
        Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 2)[X])) (F * G - 1) = 0 := by
      rw [map_sub, map_mul, map_one, ← hu, hv, Units.mul_inv, sub_self]
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmul) with ⟨Q, hQ⟩
    refine ⟨G, -Q, ?_⟩
    calc G * F + (-Q) * P = F * G - P * Q := by ring
      _ = F * G - (F * G - 1) := by rw [← hQ]
      _ = 1 := by ring
  · rintro ⟨A, B, hAB⟩
    refine ⟨⟨Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 2)[X])) F,
        Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 2)[X])) A, ?_, ?_⟩, rfl⟩
    · rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 2)[X]))),
        Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-B, by calc F * A - 1 = F * A - (A * F + B * P) := by rw [hAB]
        _ = P * (-B) := by ring⟩
    · rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span ({P} : Set (ZMod 2)[X]))),
        Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-B, by calc A * F - 1 = A * F - (A * F + B * P) := by rw [hAB]
        _ = P * (-B) := by ring⟩

lemma isCoprime_X_of_eval_zero_eq_one {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    IsCoprime F X := by
  have h0 : (F - 1).eval 0 = 0 := by simp [hF0]
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr h0
  rw [map_zero, sub_zero] at hQ
  refine ⟨1, -Q, ?_⟩
  calc 1 * F + (-Q) * X = F - X * Q := by ring
    _ = F - (F - 1) := by rw [← hQ]
    _ = 1 := by ring

private lemma one_add_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] (a : R) (r : ℕ) :
    (1 + a) ^ (2 ^ r) = 1 + a ^ (2 ^ r) := by
  have h2 : ∀ x : R, (2 : R) * x = 0 := fun x ↦ by
    rw [← Nat.cast_two, (CharP.cast_eq_zero_iff R 2 2).mpr dvd_rfl, zero_mul]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih]
    calc (1 + a ^ 2 ^ r) ^ 2 = 1 + 2 * (a ^ 2 ^ r) + (a ^ 2 ^ r) ^ 2 := by ring
      _ = 1 + 0 + a ^ (2 ^ r * 2) := by rw [h2, ← pow_mul]
      _ = 1 + a ^ (2 ^ (r + 1)) := by rw [add_zero, pow_succ]

lemma isCoprime_zmod2_poly_iff_gcd_eq_one (A B : (ZMod 2)[X]) :
    IsCoprime A B ↔ EuclideanDomain.gcd A B = 1 := by
  constructor
  · intro hcop
    have hdvd : EuclideanDomain.gcd A B ∣ 1 :=
      (hcop.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left A B)
        (EuclideanDomain.gcd_dvd_right A B)).dvd
    have hunit : IsUnit (EuclideanDomain.gcd A B) := isUnit_of_dvd_one hdvd
    rw [Polynomial.isUnit_iff] at hunit
    rcases hunit with ⟨r, hr_unit, hr_eq⟩
    rcases zmod2_eq_zero_or_one r with rfl | rfl
    · simp at hr_unit
    · rw [← hr_eq, map_one]
  · intro hgcd
    have hab := EuclideanDomain.gcd_eq_gcd_ab A B
    rw [hgcd] at hab
    refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
    calc EuclideanDomain.gcdA A B * A + EuclideanDomain.gcdB A B * B
        = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by ring
      _ = 1 := hab.symm

private lemma bijective_evalGammas_chain_of_pow_two_mul {s m : ℕ} (hs : 1 ≤ s) (hm : Odd m)
    {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    let n := 2 ^ s * m
    (Function.Bijective (evalGammas n F) ↔ IsUnit (rQuotMk n F)) ∧
    (IsUnit (rQuotMk n F) ↔ EuclideanDomain.gcd F (1 + X ^ (n / 2)) = 1) ∧
    (EuclideanDomain.gcd F (1 + X ^ (n / 2)) = 1 ↔ EuclideanDomain.gcd F (1 + X ^ m) = 1) := by
  intro n
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hm1 : 1 ≤ m := by obtain ⟨j, rfl⟩ := hm; omega
  have hn : Even n := by
    dsimp only [n]
    rw [pow_succ', mul_assoc]
    exact ⟨2 ^ k * m, by ring⟩
  have hn2 : 2 ≤ n := by
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    dsimp only [n]
    rw [pow_succ']
    nlinarith
  have hg_mem : evalGammas n F ∈ GSet n := (mem_gSet_iff_exists_poly n _).mpr ⟨F, hF0, rfl⟩
  let g : GMonoid n := ⟨evalGammas n F, hg_mem⟩
  have hbij_unit : Function.Bijective (evalGammas n F) ↔ IsUnit (rQuotMk n F) := by
    rw [← isUnit_gMonoid_iff_bijective n g]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨gUnitsMulEquivRQuotUnits hn hn2 u, ?_⟩
      have hu' : (u : GMonoid n) = g := hu
      have hsub : (gUnitsMulEquivRQuotUnits hn hn2 u : RQuot n) =
          ((gMonoidMulEquivMSubmonoid hn hn2 (u : GMonoid n) : MSubmonoid n) : RQuot n) := rfl
      rw [hsub, hu']
      exact gMonoidMulEquivMSubmonoid_apply_evalGammas hn hn2 F hF0
    · rintro ⟨u, hu⟩
      let v : (GMonoid n)ˣ := (gUnitsMulEquivRQuotUnits hn hn2).symm u
      have hv_eq : (v : GMonoid n) = g := by
        apply (gMonoidMulEquivMSubmonoid hn hn2).injective
        ext
        have h1 : ((gMonoidMulEquivMSubmonoid hn hn2 (v : GMonoid n) : MSubmonoid n) : RQuot n) =
            (gUnitsMulEquivRQuotUnits hn hn2 v : RQuot n) := rfl
        rw [h1]
        have h2 : gUnitsMulEquivRQuotUnits hn hn2 v = u :=
          (gUnitsMulEquivRQuotUnits hn hn2).apply_symm_apply u
        rw [h2, hu]
        exact (gMonoidMulEquivMSubmonoid_apply_evalGammas hn hn2 F hF0).symm
      exact ⟨v, hv_eq⟩
  have hmod_eq : (X ^ n + X ^ (n / 2) : (ZMod 2)[X]) = X ^ (n / 2) * (1 + X ^ (n / 2)) := by
    have hn_half : n / 2 + n / 2 = n := by obtain ⟨j, hj⟩ := hn; omega
    calc X ^ n + X ^ (n / 2) = X ^ (n / 2 + n / 2) + X ^ (n / 2) := by rw [hn_half]
      _ = X ^ (n / 2) * X ^ (n / 2) + X ^ (n / 2) * 1 := by rw [pow_add, mul_one]
      _ = X ^ (n / 2) * (1 + X ^ (n / 2)) := by ring
  have hcop_half : IsUnit (rQuotMk n F) ↔ IsCoprime F (1 + X ^ (n / 2)) := by
    rw [rQuotMk_def, isUnit_quotMk_iff_isCoprime, hmod_eq, IsCoprime.mul_right_iff]
    have hcopX : IsCoprime F (X ^ (n / 2)) := (isCoprime_X_of_eval_zero_eq_one hF0).pow_right
    exact and_iff_right hcopX
  have hhalf_pow : (1 + X ^ (n / 2) : (ZMod 2)[X]) = (1 + X ^ m) ^ (2 ^ k) := by
    have hpow_eq : n / 2 = m * 2 ^ k := by
      dsimp only [n]
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2), mul_comm]
    rw [one_add_pow_two_pow, ← pow_mul, hpow_eq]
  have hcop_m : IsCoprime F (1 + X ^ (n / 2)) ↔ IsCoprime F (1 + X ^ m) := by
    rw [hhalf_pow, IsCoprime.pow_right_iff (by positivity : 0 < 2 ^ k)]
  rw [← isCoprime_zmod2_poly_iff_gcd_eq_one, ← isCoprime_zmod2_poly_iff_gcd_eq_one]
  exact ⟨hbij_unit, hcop_half, hcop_m⟩

/-- Equivalence of the four bijectivity conditions for `evalGammas n F` when $n$ is even
($n > 0$) and $F(0) = 1$, where $m = n / 2^{v_2(n)}$ is the largest odd divisor of $n$. -/
theorem bijective_evalGammas_iff {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    let m := n / 2 ^ (n.factorization 2)
    (Function.Bijective (evalGammas n F) ↔ IsUnit (rQuotMk n F)) ∧
    (IsUnit (rQuotMk n F) ↔ EuclideanDomain.gcd F (1 + X ^ (n / 2)) = 1) ∧
    (EuclideanDomain.gcd F (1 + X ^ (n / 2)) = 1 ↔ EuclideanDomain.gcd F (1 + X ^ m) = 1) := by
  intro m
  have hs : 1 ≤ n.factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0.ne' (even_iff_two_dvd.mp hn)
  have hm : Odd m :=
    Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two hn0.ne'))
  have hnm : 2 ^ (n.factorization 2) * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hchain := bijective_evalGammas_chain_of_pow_two_mul hs hm hF0
  dsimp only at hchain
  rwa [hnm] at hchain

/-- `evalGammas n F` ($F(0) = 1$, $n$ even, $n > 0$) is a permutation on $\mathbb{F}_2^n$ if and
only if `rQuotMk n F` is a unit in $\mathcal{R}_n$. -/
theorem bijective_evalGammas_iff_isUnit {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    Function.Bijective (evalGammas n F) ↔ IsUnit (rQuotMk n F) :=
  (bijective_evalGammas_iff hn hn0 hF0).1

/-- `evalGammas n F` ($F(0) = 1$, $n$ even, $n > 0$) is a permutation on $\mathbb{F}_2^n$ if and
only if $\gcd(F(X), 1 + X^{n/2}) = 1$. -/
theorem bijective_evalGammas_iff_gcd_half {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    Function.Bijective (evalGammas n F) ↔ EuclideanDomain.gcd F (1 + X ^ (n / 2)) = 1 :=
  (bijective_evalGammas_iff hn hn0 hF0).1.trans (bijective_evalGammas_iff hn hn0 hF0).2.1

/-- `evalGammas (2 ^ s * m) F` ($F(0) = 1$, $s \ge 1$, $m$ odd) is a permutation on
$\mathbb{F}_2^{2^s m}$ if and only if $\gcd(F(X), 1 + X^m) = 1$. -/
theorem bijective_evalGammas_iff_gcd_odd {s m : ℕ} (hs : 1 ≤ s) (hm : Odd m)
    {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    Function.Bijective (evalGammas (2 ^ s * m) F) ↔ EuclideanDomain.gcd F (1 + X ^ m) = 1 :=
  ((bijective_evalGammas_chain_of_pow_two_mul hs hm hF0).1.trans
    (bijective_evalGammas_chain_of_pow_two_mul hs hm hF0).2.1).trans
    (bijective_evalGammas_chain_of_pow_two_mul hs hm hF0).2.2

/-- For even `n ≥ 2`, `chi n` is not a permutation on $\mathbb{F}_2^n$. -/
theorem not_bijective_chi_of_even {n : ℕ} (hn : Even n) (hn0 : 0 < n) :
    ¬ Function.Bijective (chi n) := by
  set m := n / 2 ^ (n.factorization 2)
  have hm : Odd m :=
    Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two hn0.ne'))
  have hchi : chi n = evalGammas n (1 + X) := by
    rw [chi_eq_gamma_zero_add_gamma_two, map_add, evalGammas_one, evalGammas_X]
  have h1X0 : (1 + X : (ZMod 2)[X]).eval 0 = 1 := by simp
  have hiff := (bijective_evalGammas_iff hn hn0 h1X0).1.trans
    ((bijective_evalGammas_iff hn hn0 h1X0).2.1.trans (bijective_evalGammas_iff hn hn0 h1X0).2.2)
  rw [hchi, hiff]
  intro hgcd
  have hdvd : (1 + X : (ZMod 2)[X]) ∣ 1 + X ^ m := by
    have hroot : (1 + X ^ m : (ZMod 2)[X]).IsRoot 1 := by
      simp only [IsRoot, eval_add, eval_one, eval_pow, eval_X, one_pow]
      decide
    have hdvd' := dvd_iff_isRoot.mpr hroot
    rwa [map_one, zmod2_poly_sub, add_comm] at hdvd'
  have hdvd_gcd : (1 + X : (ZMod 2)[X]) ∣ EuclideanDomain.gcd (1 + X) (1 + X ^ m) :=
    EuclideanDomain.dvd_gcd dvd_rfl hdvd
  rw [hgcd] at hdvd_gcd
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd_gcd one_ne_zero
  simp at hdeg

private lemma eval_one_eq_card_support_mod_two (F : (ZMod 2)[X]) :
    F.eval 1 = (F.support.card : ZMod 2) := by
  rw [eval_eq_sum]
  change (∑ i ∈ F.support, F.coeff i * (1 : ZMod 2) ^ i) = (F.support.card : ZMod 2)
  have h1 : ∀ i ∈ F.support, F.coeff i * (1 : ZMod 2) ^ i = 1 := by
    intro i hi
    have hne := mem_support_iff.mp hi
    rcases zmod2_eq_zero_or_one (F.coeff i) with hc | hc
    · exact absurd hc hne
    · simp [hc]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Necessary condition for bijectivity when `n` is even: any `evalGammas n F` (`F.eval 0 = 1`)
that is a permutation must have an odd number of nonzero terms. -/
theorem odd_card_support_of_bijective_evalGammas {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) (hbij : Function.Bijective (evalGammas n F)) :
    Odd F.support.card := by
  set m := n / 2 ^ (n.factorization 2)
  have hm : Odd m :=
    Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two hn0.ne'))
  have hiff := (bijective_evalGammas_iff hn hn0 hF0).1.trans
    ((bijective_evalGammas_iff hn hn0 hF0).2.1.trans (bijective_evalGammas_iff hn hn0 hF0).2.2)
  have hcop : IsCoprime F (1 + X ^ m) :=
    (isCoprime_zmod2_poly_iff_gcd_eq_one F (1 + X ^ m)).mpr (hiff.mp hbij)
  have hF1 : F.eval 1 = 1 := by
    by_contra hne
    have hF1_zero : F.eval 1 = 0 := by
      rcases zmod2_eq_zero_or_one (F.eval 1) with h | h
      · exact h
      · exact absurd h hne
    have h1X_dvd_F : (1 + X : (ZMod 2)[X]) ∣ F := by
      have hdvd := dvd_iff_isRoot.mpr hF1_zero
      rwa [map_one, zmod2_poly_sub, add_comm] at hdvd
    have h1X_dvd_m : (1 + X : (ZMod 2)[X]) ∣ 1 + X ^ m := by
      have hroot : (1 + X ^ m : (ZMod 2)[X]).IsRoot 1 := by
        simp only [IsRoot, eval_add, eval_one, eval_pow, eval_X, one_pow]
        decide
      have hdvd := dvd_iff_isRoot.mpr hroot
      rwa [map_one, zmod2_poly_sub, add_comm] at hdvd
    have hunit := hcop.isUnit_of_dvd' h1X_dvd_F h1X_dvd_m
    rw [Polynomial.isUnit_iff] at hunit
    simp at hunit
  rw [eval_one_eq_card_support_mod_two] at hF1
  rw [Nat.odd_iff]
  by_contra heven
  have hmod2 : F.support.card % 2 = 0 := by omega
  have hcast : (F.support.card : ZMod 2) = 0 := by
    rw [← Nat.div_add_mod F.support.card 2, hmod2, add_zero]
    push_cast
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20, zero_mul]
  rw [hcast] at hF1
  exact absurd hF1 (by decide)

/-- When `n = 2 ^ s` (`1 ≤ s`), `evalGammas n F` (`F.eval 0 = 1`) is a permutation on
$\mathbb{F}_2^n$ if and only if `F` has an odd number of nonzero terms. -/
theorem bijective_evalGammas_iff_odd_card_of_pow_two {s : ℕ} (hs : 1 ≤ s)
    {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1) :
    Function.Bijective (evalGammas (2 ^ s) F) ↔ Odd F.support.card := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hn : Even (2 ^ (k + 1)) := by
    rw [pow_succ']
    exact ⟨2 ^ k, by ring⟩
  have hn0 : 0 < 2 ^ (k + 1) := by positivity
  refine ⟨odd_card_support_of_bijective_evalGammas hn hn0 hF0, fun hodd ↦ ?_⟩
  have hgcd_iff : Function.Bijective (evalGammas (2 ^ (k + 1)) F) ↔
      EuclideanDomain.gcd F (1 + X ^ 1) = 1 := by
    have h1 := bijective_evalGammas_iff_gcd_odd (by omega : 1 ≤ k + 1) odd_one hF0
    rwa [mul_one] at h1
  rw [hgcd_iff]
  have hF1 : F.eval 1 = 1 := by
    rw [eval_one_eq_card_support_mod_two]
    obtain ⟨j, hj⟩ := hodd
    rw [hj]
    push_cast
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20, zero_mul, zero_add]
  have hcop1 : IsCoprime F (1 + X ^ 1) := by
    have h1 : (F - 1).eval 1 = 0 := by simp [hF1]
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr h1
    rw [X_sub_one_eq_one_add_X] at hQ
    refine ⟨1, -Q, ?_⟩
    rw [pow_one]
    calc 1 * F + (-Q) * (1 + X) = F - (1 + X) * Q := by ring
      _ = F - (F - 1) := by rw [← hQ]
      _ = 1 := by ring
  exact (isCoprime_zmod2_poly_iff_gcd_eq_one _ _).mp hcop1

/-- Evaluation of a `Fin m` polynomial combination `∑ i : Fin m, a i • X ^ i.val` under
`evalGammas n`. -/
lemma evalGammas_sum_fin (n m : ℕ) (a : Fin m → ZMod 2) :
    evalGammas n (∑ i : Fin m, a i • X ^ i.val) = ∑ i : Fin m, a i • gamma n (2 * i.val) := by
  simp only [map_sum, map_smul, evalGammas_X_pow]

private lemma eval_zero_sum_fin {n : ℕ} (hn0 : 0 < n) {a : Fin n → ZMod 2}
    (ha0 : a ⟨0, hn0⟩ = 1) :
    ((∑ i : Fin n, a i • (X : (ZMod 2)[X]) ^ i.val)).eval 0 = 1 := by
  rw [← coe_evalRingHom, map_sum, Finset.sum_eq_single ⟨0, hn0⟩]
  · simp [ha0]
  · intro i _ hi
    have hival : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [coe_evalRingHom, hival]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Equivalence of the four bijectivity conditions for $f = \sum_{i=0}^{n-1} a_i \gamma_{2i}$
($a_0 = 1$) when $n$ is even ($n > 0$), where $m = n / 2^{v_2(n)}$ is the largest odd divisor
of $n$. -/
theorem bijective_sum_gamma_iff {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    {a : Fin n → ZMod 2} (ha0 : a ⟨0, hn0⟩ = 1) :
    let m := n / 2 ^ (n.factorization 2)
    let F : (ZMod 2)[X] := ∑ i : Fin n, a i • X ^ i.val
    (Function.Bijective (∑ i : Fin n, a i • gamma n (2 * i.val)) ↔ IsUnit (rQuotMk n F)) ∧
    (IsUnit (rQuotMk n F) ↔ EuclideanDomain.gcd F (1 + X ^ (n / 2)) = 1) ∧
    (EuclideanDomain.gcd F (1 + X ^ (n / 2)) = 1 ↔ EuclideanDomain.gcd F (1 + X ^ m) = 1) := by
  intro m F
  have hF0 : F.eval 0 = 1 := eval_zero_sum_fin hn0 ha0
  rw [← evalGammas_sum_fin]
  exact bijective_evalGammas_iff hn hn0 hF0

/-- Basis-expansion largest-odd-divisor criterion: for $n = 2^s m$ ($s \ge 1$, $m$ odd) and
$f = \sum_{i=0}^{n-1} a_i \gamma_{2i}$ with $a_0 = 1$, $f$ is a permutation on $\mathbb{F}_2^n$
if and only if $\gcd(1 + \sum_{i=1}^{n-1} a_i X^i, 1 + X^m) = 1$. -/
theorem bijective_sum_gamma_iff_gcd_odd {s m : ℕ} (hs : 1 ≤ s) (hm : Odd m)
    {a : Fin (2 ^ s * m) → ZMod 2} (ha0 : a ⟨0, Nat.mul_pos (Nat.two_pow_pos s) hm.pos⟩ = 1) :
    Function.Bijective (∑ i : Fin (2 ^ s * m), a i • gamma (2 ^ s * m) (2 * i.val)) ↔
      EuclideanDomain.gcd (∑ i : Fin (2 ^ s * m), a i • (X : (ZMod 2)[X]) ^ i.val)
        (1 + X ^ m) = 1 := by
  have hn0 : 0 < 2 ^ s * m := Nat.mul_pos (Nat.two_pow_pos s) hm.pos
  have hF0 : (∑ i : Fin (2 ^ s * m), a i • (X : (ZMod 2)[X]) ^ i.val).eval 0 = 1 :=
    eval_zero_sum_fin hn0 ha0
  rw [← evalGammas_sum_fin]
  exact bijective_evalGammas_iff_gcd_odd hs hm hF0

private lemma support_sum_fin_card {n : ℕ} (a : Fin n → ZMod 2) :
    (∑ i : Fin n, a i • (X : (ZMod 2)[X]) ^ i.val).support.card =
      (Finset.univ.filter (fun i : Fin n ↦ a i ≠ 0)).card := by
  have hsupp : (∑ i : Fin n, a i • (X : (ZMod 2)[X]) ^ i.val).support =
      (Finset.univ.filter (fun i : Fin n ↦ a i ≠ 0)).image Fin.val := by
    ext k
    rw [mem_support_iff, ← lcoeff_apply, map_sum]
    have hcoeff : ∀ i : Fin n, (lcoeff (ZMod 2) k) (a i • (X : (ZMod 2)[X]) ^ i.val) =
        if k = i.val then a i else 0 := by
      intro i
      rw [map_smul, lcoeff_apply, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp_rw [hcoeff]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hk : k < n
    · have hsum : (∑ x : Fin n, if k = x.val then a x else 0) = a ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro x _ hx
          have hne : k ≠ x.val := fun h ↦ hx (Fin.ext h.symm)
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsum]
      exact ⟨fun ha ↦ ⟨⟨k, hk⟩, ha, rfl⟩, fun ⟨i, hai, hik⟩ ↦ by subst hik; exact hai⟩
    · have hsum : (∑ x : Fin n, if k = x.val then a x else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hne : k ≠ x.val := fun h ↦ hk (h ▸ x.isLt)
        simp [hne]
      rw [hsum]
      exact ⟨fun h ↦ absurd rfl h, fun ⟨i, _, hik⟩ ↦ absurd (hik ▸ i.isLt) hk⟩
  rw [hsupp, Finset.card_image_of_injective _ Fin.val_injective]

/-- Necessary odd-term condition in basis-expansion form: if $n$ is even ($0 < n$) and
$f = \sum_{i=0}^{n-1} a_i \gamma_{2i} \in G_n$ ($a_0 = 1$) is a permutation on $\mathbb{F}_2^n$,
then $f$ has an odd number of nonzero coefficients $a_i \ne 0$. -/
theorem odd_card_nonzero_of_bijective_sum_gamma {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    {a : Fin n → ZMod 2} (ha0 : a ⟨0, hn0⟩ = 1)
    (hbij : Function.Bijective (∑ i : Fin n, a i • gamma n (2 * i.val))) :
    Odd (Finset.univ.filter (fun i : Fin n ↦ a i ≠ 0)).card := by
  have hF0 : (∑ i : Fin n, a i • (X : (ZMod 2)[X]) ^ i.val).eval 0 = 1 :=
    eval_zero_sum_fin hn0 ha0
  rw [← evalGammas_sum_fin] at hbij
  rw [← support_sum_fin_card a]
  exact odd_card_support_of_bijective_evalGammas hn hn0 hF0 hbij

/-- When `n = 2 ^ s` (`1 ≤ s`), a function $f = \sum_{i=0}^{n-1} a_i \gamma_{2i} \in G_n$
($a_0 = 1$) is a permutation on $\mathbb{F}_2^n$ if and only if it contains an odd number of
nonzero terms $a_i \ne 0$. -/
theorem bijective_gSet_iff_odd_card_of_pow_two {s : ℕ} (hs : 1 ≤ s)
    {a : Fin (2 ^ s) → ZMod 2} (ha0 : a ⟨0, by positivity⟩ = 1) :
    Function.Bijective (∑ i : Fin (2 ^ s), a i • gamma (2 ^ s) (2 * i.val)) ↔
      Odd (Finset.univ.filter (fun i : Fin (2 ^ s) ↦ a i ≠ 0)).card := by
  have hn0 : 0 < 2 ^ s := by positivity
  have hF0 : (∑ i : Fin (2 ^ s), a i • (X : (ZMod 2)[X]) ^ i.val).eval 0 = 1 :=
    eval_zero_sum_fin hn0 ha0
  rw [← evalGammas_sum_fin, bijective_evalGammas_iff_odd_card_of_pow_two hs hF0,
    support_sum_fin_card a]

/-- Intended-domain non-vacuity witness for the monoid isomorphism and bijectivity criterion:
at $n = 6$ and $n = 12$ ($m = 3$), $F(X) = 1 + X + X^3$ satisfies $\gcd(F, 1 + X^3) = 1$, so
`evalGammas 6 F` and `evalGammas 12 F` are non-identity permutations in $G_6^*$ and $G_{12}^*$. -/
theorem perm_witness_n6_n12 :
    Function.Bijective (evalGammas 6 (1 + X + X ^ 3)) ∧
    Function.Bijective (evalGammas 12 (1 + X + X ^ 3)) := by
  have h2_poly : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hcop : IsCoprime (1 + X + X ^ 3 : (ZMod 2)[X]) (1 + X ^ 3) := by
    refine ⟨X ^ 2, 1 + X ^ 2, sub_eq_zero.mp ?_⟩
    calc (X ^ 2 * (1 + X + X ^ 3) + (1 + X ^ 2) * (1 + X ^ 3) : (ZMod 2)[X]) - 1
        = 2 * (X ^ 2 + X ^ 3 + X ^ 5) := by ring
      _ = 0 := by rw [h2_poly, zero_mul]
  have hgcd : EuclideanDomain.gcd (1 + X + X ^ 3 : (ZMod 2)[X]) (1 + X ^ 3) = 1 :=
    (isCoprime_zmod2_poly_iff_gcd_eq_one _ _).mp hcop
  have hF0 : (1 + X + X ^ 3 : (ZMod 2)[X]).eval 0 = 1 := by simp
  refine ⟨?_, ?_⟩
  · have h6 : (6 : ℕ) = 2 ^ 1 * 3 := rfl
    rw [h6]
    exact (bijective_evalGammas_iff_gcd_odd le_rfl (by decide : Odd 3) hF0).mpr hgcd
  · have h12 : (12 : ℕ) = 2 ^ 2 * 3 := rfl
    rw [h12]
    exact (bijective_evalGammas_iff_gcd_odd (by decide : 1 ≤ 2) (by decide : Odd 3) hF0).mpr hgcd

end BijectivityCharacterization

/-! ### Odd-`n` Kernel, Explicit Inverse Bridge, and Odd-`n` Bijectivity -/

section OddKernelAndInverse

private lemma evalGammas_mul_X_pow_half_eq_zero {n : ℕ} (hn : Odd n) (Q : (ZMod 2)[X]) :
    evalGammas n (X ^ ((n + 1) / 2) * Q) = 0 := by
  rw [as_sum_support_C_mul_X_pow Q, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hterm : X ^ ((n + 1) / 2) * (C (Q.coeff r) * X ^ r) =
      Q.coeff r • X ^ ((n + 1) / 2 + r) := by
    rw [← smul_eq_C_mul, Algebra.mul_smul_comm, ← pow_add]
  rw [hterm, map_smul, evalGammas_X_pow, gamma_eq_zero_of_odd hn (by omega), smul_zero]

/-- For odd $n \ge 1$, `evalGammas n F = 0` if and only if $X^{(n+1)/2} \mid F$. -/
theorem evalGammas_eq_zero_iff_X_pow_dvd_of_odd {n : ℕ} (hn : Odd n) (F : (ZMod 2)[X]) :
    evalGammas n F = 0 ↔ X ^ ((n + 1) / 2) ∣ F := by
  let k₀ := (n + 1) / 2
  have hk₀_pos : 1 ≤ k₀ := by obtain ⟨m, rfl⟩ := hn; omega
  let P : (ZMod 2)[X] := X ^ k₀
  have hP_monic : P.Monic := monic_X_pow k₀
  have hP_deg : P.natDegree = k₀ := natDegree_X_pow k₀
  have hP_ne_one : P ≠ 1 := fun h ↦ by
    have := congrArg natDegree h
    simp [hP_deg] at this
    omega
  let R := F %ₘ P
  have hdiv : F = P * (F /ₘ P) + R := by rw [add_comm, modByMonic_add_div F P]
  have heval_eq : evalGammas n F = evalGammas n R := by
    conv_lhs => rw [hdiv, map_add, evalGammas_mul_X_pow_half_eq_zero hn, zero_add]
  have hR_lt : ∀ i ∈ R.support, i < k₀ := fun i hi ↦
    (le_natDegree_of_mem_supp i hi).trans_lt
      (hP_deg ▸ natDegree_modByMonic_lt F hP_monic hP_ne_one)
  have hR_sum : evalGammas n R = ∑ k : Fin k₀, R.coeff k.val • gamma n (2 * k.val) := by
    rw [evalGammas_eq_sum_range n hR_lt, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dite_eq_left (Finset.mem_range.mp hi)]
  rw [heval_eq]
  constructor
  · intro hR_eval
    rw [hR_sum] at hR_eval
    have hcoeff0 : ∀ k : Fin k₀, R.coeff k.val = 0 :=
      (Fintype.linearIndependent_iff.mp (gamma_linearIndependent_of_odd hn))
        (fun k : Fin k₀ ↦ R.coeff k.val) hR_eval
    have hR_zero : R = 0 := by
      ext i
      by_cases hik : i < k₀
      · exact hcoeff0 ⟨i, hik⟩
      · exact notMem_support_iff.mp fun hi ↦ hik (hR_lt i hi)
    rw [hR_zero, add_zero] at hdiv
    exact ⟨F /ₘ P, hdiv⟩
  · rintro ⟨Q, hQ⟩
    have hR_zero : R = 0 := by
      by_contra hR0
      have hR_eq : R = P * (Q - F /ₘ P) := by
        calc R = F - P * (F /ₘ P) := eq_sub_of_add_eq' hdiv.symm
          _ = P * Q - P * (F /ₘ P) := by rw [hQ]
          _ = P * (Q - F /ₘ P) := by ring
      have hQne : Q - F /ₘ P ≠ 0 := fun h ↦ hR0 (by simp [hR_eq, h])
      have hdeg_le : R.natDegree < k₀ :=
        hP_deg ▸ natDegree_modByMonic_lt F hP_monic hP_ne_one
      have hdeg_ge : k₀ ≤ (P * (Q - F /ₘ P)).natDegree := by
        rw [hP_monic.natDegree_mul' hQne, hP_deg]
        omega
      rw [← hR_eq] at hdeg_ge
      omega
    rw [hR_zero, map_zero]

/-- Explicit inverse bridge for odd $n \ge 1$: if $F(0) = 1$ and $X^{(n+1)/2} \mid F \cdot G - 1$,
then `evalGammas n F` is a permutation on $\mathbb{F}_2^n$ with inverse `evalGammas n G`. -/
theorem inv_evalGammas_eq_of_odd {n : ℕ} (hn : Odd n) {F G : (ZMod 2)[X]}
    (hF0 : F.eval 0 = 1) (hdvd : X ^ ((n + 1) / 2) ∣ F * G - 1) :
    Function.Bijective (evalGammas n F) ∧ Function.invFun (evalGammas n F) = evalGammas n G := by
  have hk_pos : 1 ≤ (n + 1) / 2 := by obtain ⟨m, rfl⟩ := hn; omega
  have hXdvd : X - C 0 ∣ F * G - 1 := by
    rw [map_zero, sub_zero]
    exact dvd_trans (dvd_pow_self X (by omega)) hdvd
  have h0 : (F * G - 1).eval 0 = 0 := dvd_iff_isRoot.mp hXdvd
  have hG0 : G.eval 0 = 1 := by
    simp only [eval_sub, eval_mul, eval_one, hF0, one_mul, sub_eq_zero] at h0
    exact h0
  have heval_eq : evalGammas n (F * G) = evalGammas n 1 := by
    rw [← sub_eq_zero, ← map_sub]
    exact (evalGammas_eq_zero_iff_X_pow_dvd_of_odd hn (F * G - 1)).mpr hdvd
  have hFG : Function.RightInverse (evalGammas n G) (evalGammas n F) := by
    intro y
    change (evalGammas n F ∘ evalGammas n G) y = y
    rw [evalGammas_comp_eq_mul n hF0 hG0, heval_eq, evalGammas_one, gamma_zero, id_eq]
  have hGF : Function.LeftInverse (evalGammas n G) (evalGammas n F) := by
    intro x
    change (evalGammas n G ∘ evalGammas n F) x = x
    rw [evalGammas_comp_eq_mul n hG0 hF0, mul_comm G F, heval_eq, evalGammas_one, gamma_zero, id_eq]
  refine ⟨Function.bijective_iff_has_inverse.mpr ⟨evalGammas n G, hGF, hFG⟩, ?_⟩
  ext y z
  calc Function.invFun (evalGammas n F) y z
      = evalGammas n G (evalGammas n F (Function.invFun (evalGammas n F) y)) z := by
        rw [hGF _]
    _ = evalGammas n G y z := by
        rw [Function.invFun_eq ⟨evalGammas n G y, hFG y⟩]

/-- Explicit inverse bridge for even $n \ge 2$: if $F(0) = 1$ and `rQuotMk n (F * G) = 1`,
then `evalGammas n F` is a permutation on $\mathbb{F}_2^n$ with inverse `evalGammas n G`. -/
theorem inv_evalGammas_eq_of_even {n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) {F G : (ZMod 2)[X]}
    (hF0 : F.eval 0 = 1) (hr : rQuotMk n (F * G) = 1) :
    Function.Bijective (evalGammas n F) ∧ Function.invFun (evalGammas n F) = evalGammas n G := by
  have hG0 : G.eval 0 = 1 := by
    have h0 := eval_zero_eq_of_rQuotMk_eq hn2 (hr.trans (map_one (rQuotMk n)).symm)
    simpa [hF0] using h0
  have heval_eq : evalGammas n (F * G) = evalGammas n 1 :=
    (evalGammas_eq_iff_rQuotMk_eq hn (by omega) (F * G) 1).mpr
      (hr.trans (map_one (rQuotMk n)).symm)
  have hFG : Function.RightInverse (evalGammas n G) (evalGammas n F) := by
    intro y
    change (evalGammas n F ∘ evalGammas n G) y = y
    rw [evalGammas_comp_eq_mul n hF0 hG0, heval_eq, evalGammas_one, gamma_zero, id_eq]
  have hGF : Function.LeftInverse (evalGammas n G) (evalGammas n F) := by
    intro x
    change (evalGammas n G ∘ evalGammas n F) x = x
    rw [evalGammas_comp_eq_mul n hG0 hF0, mul_comm G F, heval_eq, evalGammas_one, gamma_zero, id_eq]
  refine ⟨Function.bijective_iff_has_inverse.mpr ⟨evalGammas n G, hGF, hFG⟩, ?_⟩
  ext y z
  calc Function.invFun (evalGammas n F) y z
      = evalGammas n G (evalGammas n F (Function.invFun (evalGammas n F) y)) z := by
        rw [hGF _]
    _ = evalGammas n G y z := by
        rw [Function.invFun_eq ⟨evalGammas n G y, hFG y⟩]

/-- For odd $n \ge 1$, every $F \in \mathbb{F}_2[X]$ with $F(0) = 1$ defines a permutation
`evalGammas n F` on $\mathbb{F}_2^n$ (Theorem 3 of Kriepke–Kyureghyan 2024). -/
theorem bijective_evalGammas_of_odd {n : ℕ} (hn : Odd n) {F : (ZMod 2)[X]}
    (hF0 : F.eval 0 = 1) :
    Function.Bijective (evalGammas n F) := by
  rcases (isCoprime_X_of_eval_zero_eq_one hF0).pow_right (n := (n + 1) / 2) with ⟨G, Q, hGQ⟩
  have hdvd : X ^ ((n + 1) / 2) ∣ F * G - 1 :=
    ⟨-Q, by calc F * G - 1 = F * G - (G * F + Q * X ^ ((n + 1) / 2)) := by rw [hGQ]
      _ = X ^ ((n + 1) / 2) * (-Q) := by ring⟩
  exact (inv_evalGammas_eq_of_odd hn hF0 hdvd).1

/-- For odd $n \ge 1$, `chi n` is a permutation on $\mathbb{F}_2^n$. -/
theorem bijective_chi_of_odd {n : ℕ} (hn : Odd n) : Function.Bijective (chi n) := by
  rw [chi_eq_gamma_zero_add_gamma_two, ← evalGammas_one, ← evalGammas_X, ← map_add]
  exact bijective_evalGammas_of_odd hn (by simp)

/-- For $n \ge 1$, `chi n` is a permutation on $\mathbb{F}_2^n$ if and only if $n$ is odd. -/
theorem bijective_chi_iff_odd {n : ℕ} (hn0 : 0 < n) :
    Function.Bijective (chi n) ↔ Odd n := by
  refine ⟨fun hbij ↦ ?_, bijective_chi_of_odd⟩
  rcases Nat.even_or_odd n with hev | hodd
  · exact absurd hbij (not_bijective_chi_of_even hev hn0)
  · exact hodd

end OddKernelAndInverse

/-! ### Chinese Remainder Theorem Decomposition (Repaired) and Source Erratum Counterexample -/

section ChineseRemainder

private lemma one_add_X_pow_eq_one_add_X_mul_geom (m : ℕ) :
    (1 + X ^ m : (ZMod 2)[X]) = (1 + X) * ∑ j ∈ Finset.range m, X ^ j := by
  have h2_poly : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  induction m with
  | zero =>
    rw [pow_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
    exact sub_eq_zero.mp (by calc (1 + 1 : (ZMod 2)[X]) - 0 = 2 * 1 := by ring
      _ = 0 := by rw [h2_poly, zero_mul])
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    exact sub_eq_zero.mp (by
      calc (1 + X ^ (m + 1) : (ZMod 2)[X]) - ((1 + X ^ m) + (1 + X) * X ^ m)
          = 2 * (-X ^ m) := by ring
        _ = 0 := by rw [h2_poly, zero_mul])

lemma crt_ideal_decomp {n s m : ℕ} (hs : 1 ≤ s) (hm : Odd m)
    (hnm : n = 2 ^ s * m) (q : (ZMod 2)[X]) (hq : 1 + X ^ m = (1 + X) * q) :
    Ideal.span ({X ^ n + X ^ (n / 2)} : Set (ZMod 2)[X]) =
      Ideal.span ({X ^ (n / 2)} : Set (ZMod 2)[X]) *
        (Ideal.span ({(1 + X) ^ (2 ^ (s - 1))} : Set (ZMod 2)[X]) *
          Ideal.span ({q ^ (2 ^ (s - 1))} : Set (ZMod 2)[X])) ∧
    IsCoprime
      (Ideal.span ({X ^ (n / 2)} : Set (ZMod 2)[X]))
      (Ideal.span ({(1 + X) ^ (2 ^ (s - 1))} : Set (ZMod 2)[X]) *
        Ideal.span ({q ^ (2 ^ (s - 1))} : Set (ZMod 2)[X])) ∧
    IsCoprime
      (Ideal.span ({(1 + X) ^ (2 ^ (s - 1))} : Set (ZMod 2)[X]))
      (Ideal.span ({q ^ (2 ^ (s - 1))} : Set (ZMod 2)[X])) := by
  have hsk : s = (s - 1) + 1 := by omega
  have h2_poly : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have hq_eq : q = ∑ j ∈ Finset.range m, X ^ j := by
    have hmul : (1 + X : (ZMod 2)[X]) * q = (1 + X) * ∑ j ∈ Finset.range m, X ^ j := by
      rw [← hq, one_add_X_pow_eq_one_add_X_mul_geom]
    have h1X_ne : (1 + X : (ZMod 2)[X]) ≠ 0 := by
      intro h
      have := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) h
      simp at this
    exact mul_left_cancel₀ h1X_ne hmul
  have hq0 : q.eval 0 = 1 := by
    have h0 := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) hq
    simp only [eval_add, eval_one, eval_pow, eval_X, add_zero, eval_mul] at h0
    have hm0 : m ≠ 0 := by obtain ⟨j, rfl⟩ := hm; omega
    rw [zero_pow hm0, add_zero, one_mul] at h0
    exact h0.symm
  have hq1 : q.eval 1 = 1 := by
    rw [hq_eq, ← coe_evalRingHom, map_sum]
    simp only [coe_evalRingHom, eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    obtain ⟨j, rfl⟩ := hm
    push_cast
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20, zero_mul, zero_add]
  have hcop_X_1X : IsCoprime (X : (ZMod 2)[X]) (1 + X) :=
    ⟨1, 1, sub_eq_zero.mp (by calc (1 * X + 1 * (1 + X) : (ZMod 2)[X]) - 1 = 2 * X := by ring
      _ = 0 := by rw [h2_poly, zero_mul])⟩
  have hcop_X_q : IsCoprime (X : (ZMod 2)[X]) q := (isCoprime_X_of_eval_zero_eq_one hq0).symm
  have hcop_1X_q : IsCoprime (1 + X : (ZMod 2)[X]) q := by
    have h1 : (q - 1).eval 1 = 0 := by simp [hq1]
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr h1
    refine ⟨-R, 1, sub_eq_zero.mp ?_⟩
    have hdiff : ((-R) * (1 + X) + 1 * q : (ZMod 2)[X]) - 1 =
        (q - 1) - (X - C 1) * R + R * (2 * (-1)) := by
      rw [map_one]
      ring
    rw [hdiff, hR, sub_self, h2_poly, zero_mul, mul_zero, add_zero]
  have hcop_AB : IsCoprime (X ^ (n / 2) : (ZMod 2)[X]) ((1 + X) ^ (2 ^ (s - 1))) :=
    hcop_X_1X.pow
  have hcop_AC : IsCoprime (X ^ (n / 2) : (ZMod 2)[X]) (q ^ (2 ^ (s - 1))) :=
    hcop_X_q.pow
  have hcop_BC : IsCoprime ((1 + X) ^ (2 ^ (s - 1)) : (ZMod 2)[X]) (q ^ (2 ^ (s - 1))) :=
    hcop_1X_q.pow
  have hcop_A_BC :
      IsCoprime (X ^ (n / 2) : (ZMod 2)[X]) ((1 + X) ^ (2 ^ (s - 1)) * q ^ (2 ^ (s - 1))) :=
    hcop_AB.mul_right hcop_AC
  have hmod_eq : (X ^ n + X ^ (n / 2) : (ZMod 2)[X]) =
      X ^ (n / 2) * ((1 + X) ^ (2 ^ (s - 1)) * q ^ (2 ^ (s - 1))) := by
    have hn_half : n / 2 = m * 2 ^ (s - 1) := by
      conv_lhs => rw [hnm, hsk, pow_succ', mul_assoc]
      rw [Nat.mul_div_right _ (by decide : 0 < 2), mul_comm]
    have hnn : n / 2 + n / 2 = n := by
      rw [hn_half]
      conv_rhs => rw [hnm, hsk, pow_succ']
      ring
    have hBC : ((1 + X) ^ (2 ^ (s - 1)) * q ^ (2 ^ (s - 1)) : (ZMod 2)[X]) =
        1 + X ^ (n / 2) := by
      rw [← mul_pow, ← hq, one_add_pow_two_pow, ← pow_mul, hn_half]
    calc X ^ n + X ^ (n / 2) = X ^ (n / 2 + n / 2) + X ^ (n / 2) := by rw [hnn]
      _ = X ^ (n / 2) * (1 + X ^ (n / 2)) := by rw [pow_add]; ring
      _ = X ^ (n / 2) * ((1 + X) ^ (2 ^ (s - 1)) * q ^ (2 ^ (s - 1))) := by rw [hBC]
  have span_cop : ∀ {a b : (ZMod 2)[X]}, IsCoprime a b →
      IsCoprime (Ideal.span ({a} : Set (ZMod 2)[X])) (Ideal.span ({b} : Set (ZMod 2)[X])) := by
    rintro a b ⟨x, y, hxy⟩
    refine ⟨Ideal.span {x}, Ideal.span {y}, ?_⟩
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
      Ideal.one_eq_top, Ideal.eq_top_iff_one, ← hxy]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
      (Ideal.mem_sup_right (Ideal.subset_span rfl))
  refine ⟨?_, ?_, span_cop hcop_BC⟩
  · rw [hmod_eq, ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton]
  · rw [Ideal.span_singleton_mul_span_singleton]
    exact span_cop hcop_A_BC

/-- **Repaired CRT Ring Isomorphism** (Section 2): for $n = 2^s m$ ($s \ge 1$, $m$ odd) and
$1 + X^m = (1 + X) q(X)$, the residue ring $\mathcal{R}_n = \mathbb{F}_2[X]/(X^n + X^{n/2})$
decomposes as $\mathbb{F}_2[X]/(X^{n/2}) \times \mathbb{F}_2[X]/((1 + X)^{2^{s-1}}) \times
\mathbb{F}_2[X]/(q(X)^{2^{s-1}})$. -/
noncomputable def crtRingEquivOfEven {n s m : ℕ} (hs : 1 ≤ s) (hm : Odd m)
    (hnm : n = 2 ^ s * m) (q : (ZMod 2)[X]) (hq : 1 + X ^ m = (1 + X) * q) :
    RQuot n ≃+*
      ((ZMod 2)[X] ⧸ Ideal.span ({X ^ (n / 2)} : Set (ZMod 2)[X])) ×
      ((ZMod 2)[X] ⧸ Ideal.span ({(1 + X) ^ (2 ^ (s - 1))} : Set (ZMod 2)[X])) ×
      ((ZMod 2)[X] ⧸ Ideal.span ({q ^ (2 ^ (s - 1))} : Set (ZMod 2)[X])) :=
  (Ideal.quotEquivOfEq (crt_ideal_decomp hs hm hnm q hq).1).trans
    ((Ideal.quotientMulEquivQuotientProd
      (Ideal.span ({X ^ (n / 2)} : Set (ZMod 2)[X]))
      (Ideal.span ({(1 + X) ^ (2 ^ (s - 1))} : Set (ZMod 2)[X]) *
        Ideal.span ({q ^ (2 ^ (s - 1))} : Set (ZMod 2)[X]))
      (crt_ideal_decomp hs hm hnm q hq).2.1).trans
      (RingEquiv.prodCongr (RingEquiv.refl _)
        (Ideal.quotientMulEquivQuotientProd
          (Ideal.span ({(1 + X) ^ (2 ^ (s - 1))} : Set (ZMod 2)[X]))
          (Ideal.span ({q ^ (2 ^ (s - 1))} : Set (ZMod 2)[X]))
          (crt_ideal_decomp hs hm hnm q hq).2.2)))

/-- **Repaired CRT Unit Group Isomorphism**: unit group isomorphism corresponding to
`crtRingEquivOfEven`. -/
noncomputable def crtUnitsMulEquivOfEven {n s m : ℕ} (hs : 1 ≤ s) (hm : Odd m)
    (hnm : n = 2 ^ s * m) (q : (ZMod 2)[X]) (hq : 1 + X ^ m = (1 + X) * q) :
    (RQuot n)ˣ ≃*
      ((ZMod 2)[X] ⧸ Ideal.span ({X ^ (n / 2)} : Set (ZMod 2)[X]))ˣ ×
      ((ZMod 2)[X] ⧸ Ideal.span ({(1 + X) ^ (2 ^ (s - 1))} : Set (ZMod 2)[X]))ˣ ×
      ((ZMod 2)[X] ⧸ Ideal.span ({q ^ (2 ^ (s - 1))} : Set (ZMod 2)[X]))ˣ :=
  (Units.mapEquiv (crtRingEquivOfEven hs hm hnm q hq)).trans
    (MulEquiv.prodUnits.trans (MulEquiv.refl _ |>.prodCongr MulEquiv.prodUnits))

/-- **Source Erratum Counterexample (Ring Isomorphism at $n = 2$)**:
at $n = 2 = 2^1 \cdot 1$ ($s = 1$, $m = 1$, $q(X) = 1$), $\mathcal{R}_2 = \mathbb{F}_2[X]/(X^2 + X)$
has $4$ elements, whereas the source's CRT product with exponent $2^s = 2$ has $8$ elements. -/
theorem source_crt_ring_counterexample_at_two :
    IsEmpty (RQuot 2 ≃+*
      ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 1} : Set (ZMod 2)[X])) ×
      ((ZMod 2)[X] ⧸ Ideal.span ({(1 + X) ^ 2} : Set (ZMod 2)[X])) ×
      ((ZMod 2)[X] ⧸ Ideal.span ({(1 : (ZMod 2)[X]) ^ 2} : Set (ZMod 2)[X]))) := by
  refine ⟨fun e ↦ ?_⟩
  let mkA := Ideal.Quotient.mk (Ideal.span ({(X : (ZMod 2)[X]) ^ 1} : Set (ZMod 2)[X]))
  let mkB := Ideal.Quotient.mk (Ideal.span ({(1 + X : (ZMod 2)[X]) ^ 2} : Set (ZMod 2)[X]))
  let mkC := Ideal.Quotient.mk (Ideal.span ({(1 : (ZMod 2)[X]) ^ 2} : Set (ZMod 2)[X]))
  let polyB : Fin 4 → (ZMod 2)[X]
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => X
    | ⟨3, _⟩ => 1 + X
  have hpolyB_deg : ∀ i : Fin 4, ∀ k, 2 ≤ k → (polyB i).coeff k = 0 := by
    intro i k hk
    rcases k with _ | _ | k
    · omega
    · omega
    · fin_cases i <;> simp [polyB, coeff_X, coeff_one]
  have hfB_inj : Function.Injective (fun i : Fin 4 ↦ mkB (polyB i)) := by
    intro i j hij
    have hdvd : (1 + X : (ZMod 2)[X]) ^ 2 ∣ polyB i - polyB j :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hij)
    have hsub_zero : polyB i - polyB j = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      have hdeg2 : ((1 + X : (ZMod 2)[X]) ^ 2).natDegree = 2 := by
        rw [zmod2_poly_add_sq, one_pow, add_comm]
        simp
      have hlt2 : (polyB i - polyB j).natDegree < 2 := by
        by_contra hge
        have h2le : 2 ≤ (polyB i - polyB j).natDegree := by omega
        have hnz := leadingCoeff_ne_zero.mpr hne
        rw [leadingCoeff, coeff_sub, hpolyB_deg i _ h2le, hpolyB_deg j _ h2le, sub_zero] at hnz
        exact hnz rfl
      omega
    have hev : ((polyB i).eval 0, (polyB i).eval 1) =
        ((polyB j).eval 0, (polyB j).eval 1) := by
      have h0 := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) hsub_zero
      have h1 := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 1) hsub_zero
      simp only [eval_sub, eval_zero, sub_eq_zero] at h0 h1
      exact Prod.ext h0 h1
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | simp [polyB] at hev
  let fRHS : Fin 2 × Fin 4 →
      ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 1} : Set (ZMod 2)[X])) ×
      ((ZMod 2)[X] ⧸ Ideal.span ({(1 + X) ^ 2} : Set (ZMod 2)[X])) ×
      ((ZMod 2)[X] ⧸ Ideal.span ({(1 : (ZMod 2)[X]) ^ 2} : Set (ZMod 2)[X]))
    | (⟨0, _⟩, b) => (mkA 0, mkB (polyB b), mkC 0)
    | (⟨1, _⟩, b) => (mkA 1, mkB (polyB b), mkC 0)
  have hfRHS_inj : Function.Injective fRHS := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have hA_ne : mkA 0 ≠ mkA 1 := by
      intro h01
      have hdvd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h01)
      have hne : (0 - 1 : (ZMod 2)[X]) ≠ 0 := fun h0 ↦ by
        have := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) h0
        simp at this
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne
      simp at hle
    fin_cases a₁ <;> fin_cases a₂
    · simp only [fRHS, Prod.mk.injEq, true_and, and_true] at h
      exact Prod.ext rfl (hfB_inj h)
    · simp only [fRHS, Prod.mk.injEq] at h
      exact absurd h.1 hA_ne
    · simp only [fRHS, Prod.mk.injEq] at h
      exact absurd h.1.symm hA_ne
    · simp only [fRHS, Prod.mk.injEq, true_and, and_true] at h
      exact Prod.ext rfl (hfB_inj h)
  let rep2 : RQuot 2 → Fin 2 × Fin 2 := fun r ↦
    let P := Quotient.out r %ₘ (X ^ 2 + X ^ (2 / 2))
    (if P.coeff 0 = 0 then 0 else 1, if P.coeff 1 = 0 then 0 else 1)
  have hrep2_inj : Function.Injective rep2 := by
    intro r₁ r₂ hr
    set M : (ZMod 2)[X] := X ^ 2 + X ^ (2 / 2)
    have hM_monic : M.Monic := monic_mod_poly (by decide)
    have hM_deg : M.natDegree = 2 := natDegree_mod_poly (by decide)
    have hM_ne_one : M ≠ 1 := fun h ↦ by
      have := congrArg natDegree h
      simp [hM_deg] at this
    set P₁ := Quotient.out r₁ %ₘ M
    set P₂ := Quotient.out r₂ %ₘ M
    have hP_eq : P₁ = P₂ := by
      ext k
      have h0 : P₁.coeff 0 = P₂.coeff 0 := by
        have hfst : (if P₁.coeff 0 = 0 then (0 : Fin 2) else 1) =
            (if P₂.coeff 0 = 0 then 0 else 1) := congrArg Prod.fst hr
        rcases zmod2_eq_zero_or_one (P₁.coeff 0) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (P₂.coeff 0) with h2 | h2 <;>
          simp_all
      have h1 : P₁.coeff 1 = P₂.coeff 1 := by
        have hsnd : (if P₁.coeff 1 = 0 then (0 : Fin 2) else 1) =
            (if P₂.coeff 1 = 0 then 0 else 1) := congrArg Prod.snd hr
        rcases zmod2_eq_zero_or_one (P₁.coeff 1) with ha | ha <;>
          rcases zmod2_eq_zero_or_one (P₂.coeff 1) with hb | hb <;>
          simp_all
      rcases k with _ | _ | k
      · exact h0
      · exact h1
      · have hlt1 : P₁.natDegree < 2 :=
          lt_of_lt_of_eq (natDegree_modByMonic_lt (Quotient.out r₁) hM_monic hM_ne_one) hM_deg
        have hlt2 : P₂.natDegree < 2 :=
          lt_of_lt_of_eq (natDegree_modByMonic_lt (Quotient.out r₂) hM_monic hM_ne_one) hM_deg
        rw [coeff_eq_zero_of_natDegree_lt (by omega : P₁.natDegree < k + 2),
          coeff_eq_zero_of_natDegree_lt (by omega : P₂.natDegree < k + 2)]
    have hr_out : ∀ r : RQuot 2, r = rQuotMk 2 (Quotient.out r %ₘ M) := by
      intro r
      conv_lhs => rw [← Quotient.out_eq r]
      change rQuotMk 2 (Quotient.out r) = rQuotMk 2 (Quotient.out r %ₘ M)
      conv_lhs => rw [← modByMonic_add_div (Quotient.out r) M]
      have hM0 : rQuotMk 2 M = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simp [map_add, map_mul, hM0]
    rw [hr_out r₁, hr_out r₂]
    change rQuotMk 2 P₁ = rQuotMk 2 P₂
    rw [hP_eq]
  have hinj8 : Function.Injective (fun x : Fin 2 × Fin 4 ↦ rep2 (e.symm (fRHS x))) :=
    hrep2_inj.comp (e.symm.injective.comp hfRHS_inj)
  have hcard := Fintype.card_le_of_injective _ hinj8
  simp at hcard

/-- **Source Erratum Counterexample (Unit Group Isomorphism at $n = 2$)**:
at $n = 2$, $(\mathcal{R}_2)^\times$ is trivial ($1$ element), whereas the unit group of the
source's CRT product with exponent $2^s = 2$ has a nontrivial unit $[X]$ in
$\mathbb{F}_2[X]/((1 + X)^2)$. -/
theorem source_crt_units_counterexample_at_two :
    IsEmpty ((RQuot 2)ˣ ≃*
      ((ZMod 2)[X] ⧸ Ideal.span ({X ^ 1} : Set (ZMod 2)[X]))ˣ ×
      ((ZMod 2)[X] ⧸ Ideal.span ({(1 + X) ^ 2} : Set (ZMod 2)[X]))ˣ ×
      ((ZMod 2)[X] ⧸ Ideal.span ({(1 : (ZMod 2)[X]) ^ 2} : Set (ZMod 2)[X]))ˣ) := by
  refine ⟨fun e ↦ ?_⟩
  have h2_poly : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  let mkB := Ideal.Quotient.mk (Ideal.span ({(1 + X : (ZMod 2)[X]) ^ 2} : Set (ZMod 2)[X]))
  have hXsq : (X : (ZMod 2)[X]) * X - 1 ∈
      Ideal.span ({(1 + X : (ZMod 2)[X]) ^ 2} : Set (ZMod 2)[X]) := by
    rw [Ideal.mem_span_singleton]
    refine ⟨1, sub_eq_zero.mp ?_⟩
    calc ((X : (ZMod 2)[X]) * X - 1) - (1 + X) ^ 2 * 1
        = 2 * (-1 - X) := by ring
      _ = 0 := by rw [h2_poly, zero_mul]
  let uX : ((ZMod 2)[X] ⧸ Ideal.span ({(1 + X : (ZMod 2)[X]) ^ 2} : Set (ZMod 2)[X]))ˣ :=
    ⟨mkB X, mkB X,
      by rw [← map_mul, ← map_one mkB, Ideal.Quotient.eq]; exact hXsq,
      by rw [← map_mul, ← map_one mkB, Ideal.Quotient.eq]; exact hXsq⟩
  let rhsX :
      ((ZMod 2)[X] ⧸ Ideal.span ({(X : (ZMod 2)[X]) ^ 1} : Set (ZMod 2)[X]))ˣ ×
      ((ZMod 2)[X] ⧸ Ideal.span ({(1 + X : (ZMod 2)[X]) ^ 2} : Set (ZMod 2)[X]))ˣ ×
      ((ZMod 2)[X] ⧸ Ideal.span ({(1 : (ZMod 2)[X]) ^ 2} : Set (ZMod 2)[X]))ˣ :=
    (1, uX, 1)
  have huX_ne : rhsX ≠ 1 := by
    intro h
    have hBX : mkB X = mkB 1 := congrArg (fun t ↦ Units.val t.2.1) h
    have hdvd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hBX)
    have hX1_ne : (X - 1 : (ZMod 2)[X]) ≠ 0 := fun h0 ↦ by
      have := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) h0
      simp at this
    have hle := Polynomial.natDegree_le_of_dvd hdvd hX1_ne
    have hdeg2 : ((1 + X : (ZMod 2)[X]) ^ 2).natDegree = 2 := by
      rw [zmod2_poly_add_sq, one_pow, add_comm]
      simp
    have hdeg1 : (X - 1 : (ZMod 2)[X]).natDegree = 1 := natDegree_X_sub_C 1
    omega
  have hsub : Subsingleton (RQuot 2)ˣ := by
    refine ⟨fun u₁ u₂ ↦ ?_⟩
    have hu_eq_one : ∀ u : (RQuot 2)ˣ, u = 1 := by
      intro u
      obtain ⟨F, hF⟩ := Ideal.Quotient.mk_surjective (u : RQuot 2)
      change rQuotMk 2 F = (u : RQuot 2) at hF
      have hF0 : F.eval 0 = 1 := by
        have hu_unit : IsUnit (rQuotMk 2 F) := hF ▸ ⟨u, rfl⟩
        obtain ⟨G, hG0, hGF⟩ := mem_mSubmonoid_of_isUnit (by decide : 2 ≤ 2) hu_unit
        exact (eval_zero_eq_of_rQuotMk_eq (by decide) hGF.symm).trans hG0
      have hmod2 : (X ^ 2 + X ^ (2 / 2) : (ZMod 2)[X]) = X * (1 + X) := by
        rw [show 2 / 2 = 1 by decide]
        ring
      have hcop_X_1X : IsCoprime F (X * (1 + X)) := by
        rw [← isUnit_quotMk_iff_isCoprime, ← hmod2]
        exact ⟨u, hF.symm⟩
      have hcop_1X : IsCoprime F (1 + X) := (IsCoprime.mul_right_iff.mp hcop_X_1X).2
      have hF1 : F.eval 1 = 1 := by
        by_contra hne
        have hF1_zero : F.eval 1 = 0 := by
          rcases zmod2_eq_zero_or_one (F.eval 1) with h | h
          · exact h
          · exact absurd h hne
        have h1X_dvd_F : (1 + X : (ZMod 2)[X]) ∣ F := by
          have hdvd := dvd_iff_isRoot.mpr hF1_zero
          rwa [X_sub_one_eq_one_add_X] at hdvd
        have hunit := hcop_1X.isUnit_of_dvd' h1X_dvd_F dvd_rfl
        rw [Polynomial.isUnit_iff] at hunit
        simp at hunit
      ext
      rw [← hF, Units.val_one, ← map_one (rQuotMk 2), rQuotMk_def, Ideal.Quotient.eq,
        Ideal.mem_span_singleton]
      have hdvd0 : (X : (ZMod 2)[X]) ∣ F - 1 := by
        have := dvd_iff_isRoot.mpr (by simp [hF0] : (F - 1).IsRoot 0)
        simpa using this
      have hdvd1 : (1 + X : (ZMod 2)[X]) ∣ F - 1 := by
        have := dvd_iff_isRoot.mpr (by simp [hF1] : (F - 1).IsRoot 1)
        rwa [X_sub_one_eq_one_add_X] at this
      have hcop : IsCoprime (X : (ZMod 2)[X]) (1 + X) :=
        ⟨1, 1, sub_eq_zero.mp (by calc (1 * X + 1 * (1 + X) : (ZMod 2)[X]) - 1 = 2 * X := by ring
          _ = 0 := by rw [h2_poly, zero_mul])⟩
      rw [hmod2]
      exact hcop.mul_dvd hdvd0 hdvd1
    rw [hu_eq_one u₁, hu_eq_one u₂]
  have heq : rhsX = 1 := e.symm.injective (Subsingleton.elim (e.symm rhsX) (e.symm 1))
  exact huX_ne heq

end ChineseRemainder

end Papers.arxiv_2509_24839
