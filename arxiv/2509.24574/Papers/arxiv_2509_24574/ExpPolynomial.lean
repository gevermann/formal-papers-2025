module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Shaobin Tan, Qing Wang,
   "Whittaker modules over the loop Virasoro algebra", arXiv:2509.24574,
   https://arxiv.org/abs/2509.24574. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Exp-Polynomial Functionals on Laurent Polynomials

This module formalizes the $\mathcal{A}$-module structure on
$\mathcal{A}^* = \mathrm{Hom}_{\mathbb{C}}(\mathcal{A}, \mathbb{C})$ for
$\mathcal{A} = \mathbb{C}[t, t^{-1}]$, the annihilator ideal $\mathrm{Ann}(\phi)$, the
exp-polynomial subspace $\mathcal{E} \subseteq \mathcal{A}^*$, and Lemmas 3.1 and 3.2 of
`arXiv:2509.24574v1` under standard Lean axioms.

## Main Definitions & Results

* `Papers.arxiv_2509_24574.laurentAct`: the $\mathcal{A}$-action $(f \cdot \phi)(g) = \phi(fg)$
  on $\mathcal{A}^*$.
* `Papers.arxiv_2509_24574.laurentAnn`: the annihilator ideal
  $\mathrm{Ann}(\phi) = \{h \in \mathcal{A} \mid h \cdot \phi = 0\}$.
* `Papers.arxiv_2509_24574.expPolyBasisFun`, `Papers.arxiv_2509_24574.expPolySubmodule`:
  the basic exp-polynomial functionals $t^n \mapsto n^k \lambda^n$
  ($k \in \mathbb{N}, \lambda \in \mathbb{C}^\times$) and their $\mathbb{C}$-linear span
  $\mathcal{E}$.
* `laurentAnn_ne_bot_iff_mem_expPolySubmodule`: **Lemma 3.1**, proving $\mathrm{Ann}(\phi) \neq
  0 \iff \phi \in \mathcal{E}$ and that
  $\mathcal{E}$ is an $\mathcal{A}$-submodule of $\mathcal{A}^*$.
* `laurentAct_mem_expPolySubmodule_iff_eq_zero`: **Lemma 3.2**, proving that for $\phi \in
  \mathcal{A}^* \setminus \mathcal{E}$ and
  $f \in \mathcal{A}$, $f \cdot \phi \in \mathcal{E} \iff f = 0$.
-/

public section

namespace Papers.arxiv_2509_24574

open scoped LaurentPolynomial

/-! ### 1. $\mathcal{A}$-Action on $\mathcal{A}^*$ and Annihilator Ideal -/

/-- The $\mathcal{A}$-action `(f • φ)(g) = φ(f * g)` on `ℂ[T;T⁻¹] →ₗ[ℂ] ℂ`. -/
@[expose] noncomputable def laurentAct (f : ℂ[T;T⁻¹]) (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :
    ℂ[T;T⁻¹] →ₗ[ℂ] ℂ where
  toFun g := φ (f * g)
  map_add' g₁ g₂ := by rw [mul_add, map_add]
  map_smul' c g := by rw [Algebra.mul_smul_comm, map_smul, RingHom.id_apply]

@[simp]
theorem laurentAct_apply (f : ℂ[T;T⁻¹]) (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) (g : ℂ[T;T⁻¹]) :
    laurentAct f φ g = φ (f * g) := rfl

@[simp]
theorem laurentAct_zero (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) : laurentAct 0 φ = 0 := by
  ext g; simp

@[simp]
theorem laurentAct_one (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) : laurentAct 1 φ = φ := by
  ext g; simp

theorem laurentAct_add (f₁ f₂ : ℂ[T;T⁻¹]) (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :
    laurentAct (f₁ + f₂) φ = laurentAct f₁ φ + laurentAct f₂ φ := by
  ext g; simp [add_mul]

theorem laurentAct_sub (f₁ f₂ : ℂ[T;T⁻¹]) (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :
    laurentAct (f₁ - f₂) φ = laurentAct f₁ φ - laurentAct f₂ φ := by
  ext g; simp [sub_mul]

theorem laurentAct_smul (c : ℂ) (f : ℂ[T;T⁻¹]) (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :
    laurentAct (c • f) φ = c • laurentAct f φ := by
  ext g; simp

theorem laurentAct_mul (f₁ f₂ : ℂ[T;T⁻¹]) (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :
    laurentAct (f₁ * f₂) φ = laurentAct f₁ (laurentAct f₂ φ) := by
  refine LinearMap.ext fun g ↦ ?_
  change φ (f₁ * f₂ * g) = φ (f₂ * (f₁ * g))
  rw [mul_comm f₁ f₂, mul_assoc]

@[simp]
theorem laurentAct_map_zero (f : ℂ[T;T⁻¹]) : laurentAct f 0 = 0 := by
  ext g; simp

theorem laurentAct_map_add (f : ℂ[T;T⁻¹]) (φ₁ φ₂ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :
    laurentAct f (φ₁ + φ₂) = laurentAct f φ₁ + laurentAct f φ₂ := by
  ext g; simp

theorem laurentAct_map_smul (f : ℂ[T;T⁻¹]) (c : ℂ) (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :
    laurentAct f (c • φ) = c • laurentAct f φ := by
  ext g; simp

theorem laurentAct_T_apply_T (m n : ℤ) (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :
    laurentAct (LaurentPolynomial.T m) φ (LaurentPolynomial.T n) =
      φ (LaurentPolynomial.T (n + m)) := by
  rw [laurentAct_apply, ← LaurentPolynomial.T_add, add_comm]

/-- The annihilator ideal $\mathrm{Ann}(\phi) = \{h \in \mathcal{A} \mid h \cdot \phi = 0\}$. -/
@[expose] noncomputable def laurentAnn (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) : Ideal ℂ[T;T⁻¹] where
  carrier := {f : ℂ[T;T⁻¹] | laurentAct f φ = 0}
  zero_mem' := laurentAct_zero φ
  add_mem' {f₁ f₂} h₁ h₂ := by
    change laurentAct (f₁ + f₂) φ = 0
    rw [laurentAct_add, h₁, h₂, add_zero]
  smul_mem' r {f} hf := by
    change laurentAct (r * f) φ = 0
    rw [laurentAct_mul, hf, laurentAct_map_zero]

@[simp]
theorem mem_laurentAnn_iff {φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ} {f : ℂ[T;T⁻¹]} :
    f ∈ laurentAnn φ ↔ laurentAct f φ = 0 := Iff.rfl

/-- Extensionality for linear functionals on `ℂ[T;T⁻¹]` on the monomial basis `{T n | n ∈ ℤ}`. -/
theorem laurent_dual_ext {φ ψ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ}
    (h : ∀ n : ℤ, φ (LaurentPolynomial.T n) = ψ (LaurentPolynomial.T n)) : φ = ψ := by
  apply (AddMonoidAlgebra.basis ℤ ℂ).ext
  intro n
  exact h n

/-- Every Laurent polynomial is the finite sum of its support monomials. -/
theorem laurent_eq_sum_coeff (f : ℂ[T;T⁻¹]) :
    f = ∑ m ∈ f.coeff.support, f.coeff m • LaurentPolynomial.T m := by
  ext n
  have hsum : ∀ s : Finset ℤ,
      (∑ m ∈ s, (f.coeff m • LaurentPolynomial.T m : ℂ[T;T⁻¹])).coeff n =
        ∑ m ∈ s, (f.coeff m • LaurentPolynomial.T m : ℂ[T;T⁻¹]).coeff n := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert m s hm ihs =>
      rw [Finset.sum_insert (s := s) (a := m) hm, Finset.sum_insert (s := s) (a := m) hm, ← ihs]
      rfl
  change f.coeff n =
    (∑ m ∈ f.coeff.support, (f.coeff m • LaurentPolynomial.T m : ℂ[T;T⁻¹])).coeff n
  rw [hsum]
  have hterm_coeff : ∀ m : ℤ,
      (f.coeff m • LaurentPolynomial.T m : ℂ[T;T⁻¹]).coeff n = if m = n then f.coeff n else 0 := by
    intro m
    change (f.coeff m • (LaurentPolynomial.T m : ℂ[T;T⁻¹]).coeff) n = _
    rw [Finsupp.smul_apply, LaurentPolynomial.T_apply, smul_eq_mul]
    split_ifs with hmn
    · subst hmn; ring
    · ring
  simp only [hterm_coeff, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq, ite_not]
  split_ifs with hn
  · exact hn
  · rfl

/-! ### 2. Exp-Polynomial Functionals $\mathcal{E}$ -/

/-- The basic exp-polynomial functional $e_{k,\lambda}(t^n) = n^k \lambda^n$ on
$\mathcal{A} = \mathbb{C}[t, t^{-1}]$ for $k \in \mathbb{N}$ and $\lambda \in \mathbb{C}^\times$. -/
@[expose] noncomputable def expPolyBasisFun (k : ℕ) (lam : ℂˣ) : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ :=
  (AddMonoidAlgebra.basis ℤ ℂ).constr ℂ fun n : ℤ ↦ (n : ℂ) ^ k * (lam : ℂ) ^ n

@[simp]
theorem expPolyBasisFun_T (k : ℕ) (lam : ℂˣ) (n : ℤ) :
    expPolyBasisFun k lam (LaurentPolynomial.T n) = (n : ℂ) ^ k * (lam : ℂ) ^ n :=
  Module.Basis.constr_basis (AddMonoidAlgebra.basis ℤ ℂ) ℂ _ n

/-- The subspace $\mathcal{E} \subseteq \mathcal{A}^*$ of exp-polynomial linear functionals. -/
@[expose] noncomputable def expPolySubmodule : Submodule ℂ (ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :=
  Submodule.span ℂ (Set.range fun p : ℕ × ℂˣ ↦ expPolyBasisFun p.1 p.2)

theorem expPolyBasisFun_mem_expPolySubmodule (k : ℕ) (lam : ℂˣ) :
    expPolyBasisFun k lam ∈ expPolySubmodule :=
  Submodule.subset_span ⟨(k, lam), rfl⟩

/-- Shift of a basic exp-polynomial functional by `T m` is a `ℂ`-linear combination of basic
exp-polynomial functionals with the same base `lam` and degree `≤ k`. -/
lemma laurentAct_T_expPolyBasisFun (m : ℤ) (k : ℕ) (lam : ℂˣ) :
    laurentAct (LaurentPolynomial.T m) (expPolyBasisFun k lam) =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℂ) * (m : ℂ) ^ (k - j) * (lam : ℂ) ^ m) • expPolyBasisFun j lam := by
  apply laurent_dual_ext
  intro n
  rw [laurentAct_T_apply_T, expPolyBasisFun_T, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, expPolyBasisFun_T]
  rw [Int.cast_add, add_pow, zpow_add₀ lam.ne_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Lemma 3.1 (submodule property)**: $\mathcal{E}$ is an
$\mathcal{A}$-submodule of $\mathcal{A}^*$. -/
theorem laurentAct_mem_expPolySubmodule (f : ℂ[T;T⁻¹]) {φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ}
    (hφ : φ ∈ expPolySubmodule) : laurentAct f φ ∈ expPolySubmodule := by
  have hT : ∀ m : ℤ, laurentAct (LaurentPolynomial.T m) φ ∈ expPolySubmodule := by
    intro m
    induction hφ using Submodule.span_induction with
    | mem _ hp =>
      rcases hp with ⟨⟨k, lam⟩, rfl⟩
      rw [laurentAct_T_expPolyBasisFun]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (expPolyBasisFun_mem_expPolySubmodule j lam)
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ =>
      rw [laurentAct_map_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih =>
      rw [laurentAct_map_smul]
      exact Submodule.smul_mem _ c ih
  rw [laurent_eq_sum_coeff f]
  induction f.coeff.support using Finset.induction_on with
  | empty => simp
  | insert m s hm ih =>
    rw [Finset.sum_insert (s := s) (a := m) hm, laurentAct_add, laurentAct_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hT m)) ih

/-! ### 3. Annihilation of Basic Exp-Polynomials and Linear Independence -/

private lemma C_mul_eq_smul (a : ℂ) (f : ℂ[T;T⁻¹]) :
    LaurentPolynomial.C a * f = a • f := by
  rw [LaurentPolynomial.C_eq_algebraMap, Algebra.smul_def]

private lemma laurentAct_T1_sub_C_expPolyBasisFun (k : ℕ) (lam : ℂˣ) :
    laurentAct (LaurentPolynomial.T 1 - LaurentPolynomial.C (lam : ℂ)) (expPolyBasisFun k lam) =
      ∑ j ∈ Finset.range k, ((k.choose j : ℂ) * (lam : ℂ)) • expPolyBasisFun j lam := by
  apply laurent_dual_ext
  intro n
  rw [laurentAct_sub]
  simp only [LinearMap.sub_apply, laurentAct_apply, C_mul_eq_smul, map_smul, smul_eq_mul,
    LinearMap.sum_apply, LinearMap.smul_apply, ← LaurentPolynomial.T_add, add_comm (1 : ℤ) n,
    expPolyBasisFun_T]
  have hpow : ((n + 1 : ℤ) : ℂ) ^ k - (n : ℂ) ^ k =
      ∑ j ∈ Finset.range k, (k.choose j : ℂ) * (n : ℂ) ^ j := by
    rw [Int.cast_add, Int.cast_one, add_pow, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, Nat.sub_self, pow_zero]
    rw [add_sub_cancel_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hzpow : (lam : ℂ) ^ (n + 1) = (lam : ℂ) ^ n * (lam : ℂ) := by
    rw [zpow_add₀ lam.ne_zero, zpow_one]
  calc
    ((n + 1 : ℤ) : ℂ) ^ k * (lam : ℂ) ^ (n + 1) -
        (lam : ℂ) * ((n : ℂ) ^ k * (lam : ℂ) ^ n) =
      (((n + 1 : ℤ) : ℂ) ^ k - (n : ℂ) ^ k) * (lam : ℂ) ^ (n + 1) := by
        rw [hzpow]; ring
    _ = (∑ j ∈ Finset.range k, (k.choose j : ℂ) * (n : ℂ) ^ j) * ((lam : ℂ) ^ n * (lam : ℂ)) := by
        rw [hpow, hzpow]
    _ = ∑ j ∈ Finset.range k, (k.choose j : ℂ) * (lam : ℂ) * ((n : ℂ) ^ j * (lam : ℂ) ^ n) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma laurentAct_T1_sub_C_expPolyBasisFun_general (k : ℕ) (lam lam₀ : ℂˣ) :
    laurentAct (LaurentPolynomial.T 1 - LaurentPolynomial.C (lam₀ : ℂ)) (expPolyBasisFun k lam) =
      ((lam : ℂ) - (lam₀ : ℂ)) • expPolyBasisFun k lam +
        ∑ j ∈ Finset.range k, ((k.choose j : ℂ) * (lam : ℂ)) • expPolyBasisFun j lam := by
  rw [laurentAct_sub, laurentAct_T_expPolyBasisFun, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, zpow_one,
    Int.cast_one, one_pow, mul_one]
  have hcmul : laurentAct (LaurentPolynomial.C (lam₀ : ℂ)) (expPolyBasisFun k lam) =
      (lam₀ : ℂ) • expPolyBasisFun k lam := by
    ext g
    simp [C_mul_eq_smul]
  rw [hcmul, sub_smul]
  abel_nf

private lemma laurentAct_T1_sub_C_pow_eq_zero (k : ℕ) (lam : ℂˣ) :
    laurentAct ((LaurentPolynomial.T 1 - LaurentPolynomial.C (lam : ℂ)) ^ (k + 1))
      (expPolyBasisFun k lam) = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [pow_succ, laurentAct_mul, laurentAct_T1_sub_C_expPolyBasisFun]
    have hlin : ∀ (s : Finset ℕ) (g : ℕ → ℂ) (v : ℕ → (ℂ[T;T⁻¹] →ₗ[ℂ] ℂ)),
        laurentAct ((LaurentPolynomial.T 1 - LaurentPolynomial.C (lam : ℂ)) ^ k)
          (∑ j ∈ s, g j • v j) =
          ∑ j ∈ s, g j •
            laurentAct ((LaurentPolynomial.T 1 - LaurentPolynomial.C (lam : ℂ)) ^ k) (v j) := by
      intro s g v
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, laurentAct_map_add, laurentAct_map_smul, ihs,
          Finset.sum_insert ha]
    rw [hlin]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hjk)
    have hpow : k = d + (j + 1) := by omega
    rw [hpow, pow_add, laurentAct_mul, ih j hjk, laurentAct_map_zero, smul_zero]

private lemma laurentAct_T1_sub_C_pow_general (r k : ℕ) (lam lam₀ : ℂˣ) :
    ∃ a : ℕ → ℂ,
      laurentAct ((LaurentPolynomial.T 1 - LaurentPolynomial.C (lam₀ : ℂ)) ^ r)
        (expPolyBasisFun k lam) =
        ((lam : ℂ) - (lam₀ : ℂ)) ^ r • expPolyBasisFun k lam +
          ∑ j ∈ Finset.range k, a j • expPolyBasisFun j lam := by
  induction r with
  | zero =>
    refine ⟨fun _ ↦ 0, by simp⟩
  | succ r ih =>
    obtain ⟨a, ha⟩ := ih
    rw [pow_succ', laurentAct_mul, ha, laurentAct_map_add, laurentAct_map_smul,
      laurentAct_T1_sub_C_expPolyBasisFun_general]
    have hlin : ∀ (s : Finset ℕ) (g : ℕ → ℂ) (v : ℕ → (ℂ[T;T⁻¹] →ₗ[ℂ] ℂ)),
        laurentAct (LaurentPolynomial.T 1 - LaurentPolynomial.C (lam₀ : ℂ))
          (∑ j ∈ s, g j • v j) =
          ∑ j ∈ s, g j •
            laurentAct (LaurentPolynomial.T 1 - LaurentPolynomial.C (lam₀ : ℂ)) (v j) := by
      intro s g v
      induction s using Finset.induction_on with
      | empty => simp
      | insert u s hu ihs =>
        rw [Finset.sum_insert hu, laurentAct_map_add, laurentAct_map_smul, ihs,
          Finset.sum_insert hu]
    rw [hlin]
    refine ⟨fun j ↦ ((lam : ℂ) - (lam₀ : ℂ)) ^ r * ((k.choose j : ℂ) * (lam : ℂ)) +
      a j * ((lam : ℂ) - (lam₀ : ℂ)) +
      ∑ i ∈ Finset.range k, if j < i then a i * ((i.choose j : ℂ) * (lam : ℂ)) else 0, ?_⟩
    rw [smul_add, smul_smul, ← pow_succ, add_assoc]
    congr 1
    have hterm :
        ∑ j ∈ Finset.range k,
            a j • laurentAct (LaurentPolynomial.T 1 - LaurentPolynomial.C (lam₀ : ℂ))
              (expPolyBasisFun j lam) =
          ∑ j ∈ Finset.range k, (a j * ((lam : ℂ) - (lam₀ : ℂ))) • expPolyBasisFun j lam +
            ∑ j ∈ Finset.range k,
              ∑ i ∈ Finset.range j,
                (a j * ((j.choose i : ℂ) * (lam : ℂ))) • expPolyBasisFun i lam := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [laurentAct_T1_sub_C_expPolyBasisFun_general, smul_add, smul_smul, Finset.smul_sum]
      simp only [smul_smul]
    rw [Finset.smul_sum, hterm]
    simp only [smul_smul]
    have hswap :
        ∑ i ∈ Finset.range k,
            ∑ j ∈ Finset.range i, (a i * ((i.choose j : ℂ) * (lam : ℂ))) • expPolyBasisFun j lam =
          ∑ j ∈ Finset.range k,
            (∑ i ∈ Finset.range k,
              if j < i then a i * ((i.choose j : ℂ) * (lam : ℂ)) else 0) •
                expPolyBasisFun j lam := by
      have hrewrite :
          ∑ i ∈ Finset.range k,
              ∑ j ∈ Finset.range i,
                (a i * ((i.choose j : ℂ) * (lam : ℂ))) • expPolyBasisFun j lam =
            ∑ i ∈ Finset.range k,
              ∑ j ∈ Finset.range k,
                (if j < i then a i * ((i.choose j : ℂ) * (lam : ℂ)) else 0) •
                  expPolyBasisFun j lam := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        symm
        calc
          ∑ j ∈ Finset.range k,
              (if j < i then a i * ((i.choose j : ℂ) * (lam : ℂ)) else 0) • expPolyBasisFun j lam =
            ∑ j ∈ (Finset.range k).filter (· < i),
              (a i * ((i.choose j : ℂ) * (lam : ℂ))) • expPolyBasisFun j lam := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                split_ifs <;> simp
          _ = ∑ j ∈ Finset.range i,
              (a i * ((i.choose j : ℂ) * (lam : ℂ))) • expPolyBasisFun j lam := by
                congr 1
                ext j
                simp only [Finset.mem_filter, Finset.mem_range]
                omega
      rw [hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_smul]
    rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_smul, add_smul]
    abel

private lemma T1_sub_C_ne_zero (μ : ℂ) :
    LaurentPolynomial.T 1 - LaurentPolynomial.C μ ≠ 0 := by
  intro h
  have hc := congrArg (fun p : ℂ[T;T⁻¹] ↦ p.coeff 1) h
  simp at hc

private lemma expPolyBasisFun_single_lam_linearIndependent (lam : ℂˣ) (s : Finset ℕ)
    (c : ℕ → ℂ) (hc : ∑ k ∈ s, c k • expPolyBasisFun k lam = 0) :
    ∀ k ∈ s, c k = 0 := by
  let P : Polynomial ℂ := ∑ k ∈ s, c k • Polynomial.X ^ k
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P ?_
    refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
    rintro _ ⟨n, rfl⟩
    change Polynomial.eval (n : ℂ) P = 0
    have hev := congrArg (fun φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ ↦ φ (LaurentPolynomial.T (n : ℤ))) hc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, expPolyBasisFun_T,
      LinearMap.zero_apply] at hev
    have hfac : (∑ k ∈ s, c k * ((n : ℤ) : ℂ) ^ k) * (lam : ℂ) ^ (n : ℤ) = 0 := by
      rw [Finset.sum_mul]
      simpa [mul_assoc] using hev
    have hsum0 : ∑ k ∈ s, c k * (n : ℂ) ^ k = 0 := by
      rcases mul_eq_zero.mp hfac with h0 | hlam0
      · simpa using h0
      · exact absurd hlam0 (zpow_ne_zero _ lam.ne_zero)
    have heval : ∀ t : Finset ℕ,
        Polynomial.eval (n : ℂ) (∑ k ∈ t, c k • Polynomial.X ^ k) =
          ∑ k ∈ t, c k * (n : ℂ) ^ k := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha iht =>
        rw [Finset.sum_insert ha, Polynomial.eval_add, iht, Finset.sum_insert ha]
        simp
    change Polynomial.eval (n : ℂ) (∑ k ∈ s, c k • Polynomial.X ^ k) = 0
    rw [heval s]
    exact hsum0
  intro k hk
  have hcoeff_sum : ∀ t : Finset ℕ,
      (∑ i ∈ t, (c i • Polynomial.X ^ i : Polynomial ℂ)).coeff k =
        ∑ i ∈ t, (c i • Polynomial.X ^ i : Polynomial ℂ).coeff k := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha iht =>
      rw [Finset.sum_insert ha, Polynomial.coeff_add, iht, Finset.sum_insert ha]
  have hcoeff : P.coeff k = 0 := by rw [hP0, Polynomial.coeff_zero]
  change (∑ i ∈ s, (c i • Polynomial.X ^ i : Polynomial ℂ)).coeff k = 0 at hcoeff
  rw [hcoeff_sum s] at hcoeff
  simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hk, ↓reduceIte] at hcoeff
  exact hcoeff

private lemma expPolyBasisFun_linearIndependent :
    LinearIndependent ℂ (fun p : ℕ × ℂˣ ↦ expPolyBasisFun p.1 p.2) := by
  rw [linearIndependent_iff']
  suffices hmain : ∀ (m : ℕ) (s : Finset (ℕ × ℂˣ)),
      (s.image Prod.snd).card ≤ m →
      ∀ (c : ℕ × ℂˣ → ℂ),
        ∑ p ∈ s, c p • expPolyBasisFun p.1 p.2 = 0 →
        ∀ p ∈ s, c p = 0 from
    fun s c hc p hp ↦ hmain _ s le_rfl c hc p hp
  intro m
  induction m with
  | zero =>
    intro s hm c _ p hp
    have hcard0 : (s.image Prod.snd).card = 0 := Nat.eq_zero_of_le_zero hm
    have hempty : s.image Prod.snd = ∅ := Finset.card_eq_zero.mp hcard0
    have hmem : p.2 ∈ s.image Prod.snd := Finset.mem_image_of_mem _ hp
    rw [hempty] at hmem
    exact absurd hmem (Finset.notMem_empty _)
  | succ m ih =>
    intro s hm c hc p hp
    let lam₀ : ℂˣ := p.2
    let s_lam := s.filter fun q ↦ q.2 = lam₀
    let s_other := s.filter fun q ↦ q.2 ≠ lam₀
    have hother_card : (s_other.image Prod.snd).card ≤ m := by
      have hsub : s_other.image Prod.snd ⊆ (s.image Prod.snd).erase lam₀ := by
        intro μ hμ
        rcases Finset.mem_image.mp hμ with ⟨q, hq, rfl⟩
        rw [Finset.mem_filter] at hq
        exact Finset.mem_erase.mpr ⟨hq.2, Finset.mem_image_of_mem _ hq.1⟩
      have hmem0 : lam₀ ∈ s.image Prod.snd := Finset.mem_image_of_mem _ hp
      have herase := Finset.card_erase_of_mem hmem0
      have hle := Finset.card_le_card hsub
      omega
    have hother_zero : ∀ q ∈ s_other, c q = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨q₀, hq₀_mem, hq₀_ne⟩ := hne
      let lam₁ : ℂˣ := q₀.2
      have hlam₁_ne : lam₁ ≠ lam₀ := (Finset.mem_filter.mp hq₀_mem).2
      let s_lam₁ := s_other.filter fun q ↦ q.2 = lam₁
      have hq₀_lam₁ : q₀ ∈ s_lam₁ := Finset.mem_filter.mpr ⟨hq₀_mem, rfl⟩
      let s_nz := s_lam₁.filter fun q ↦ c q ≠ 0
      have hnz_ne : s_nz.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨hq₀_lam₁, hq₀_ne⟩⟩
      obtain ⟨q_m, hq_m, hmax⟩ := Finset.exists_max_image s_nz Prod.fst hnz_ne
      have hq_m_f := Finset.mem_filter.mp hq_m
      have hq_m_lam₁ := Finset.mem_filter.mp hq_m_f.1
      let d_max : ℕ := q_m.1
      let K : ℕ := s_lam.sup Prod.fst
      let op : ℂ[T;T⁻¹] := (LaurentPolynomial.T 1 - LaurentPolynomial.C (lam₀ : ℂ)) ^ (K + 1)
      have hop_hc : laurentAct op (∑ q ∈ s, c q • expPolyBasisFun q.1 q.2) = 0 := by
        rw [hc, laurentAct_map_zero]
      have hlin : ∀ (t : Finset (ℕ × ℂˣ)),
          laurentAct op (∑ q ∈ t, c q • expPolyBasisFun q.1 q.2) =
            ∑ q ∈ t, c q • laurentAct op (expPolyBasisFun q.1 q.2) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha iht =>
          rw [Finset.sum_insert ha, laurentAct_map_add, laurentAct_map_smul, iht,
            Finset.sum_insert ha]
      rw [hlin, ← Finset.sum_filter_add_sum_filter_not s (fun q ↦ q.2 = lam₀)] at hop_hc
      have hkill_lam :
          ∑ q ∈ s_lam, c q • laurentAct op (expPolyBasisFun q.1 q.2) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hq_f := Finset.mem_filter.mp hq
        have hqK : q.1 ≤ K := Finset.le_sup hq
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.add_le_add_right hqK 1)
        have hpow : K + 1 = d + (q.1 + 1) := by omega
        dsimp only [op]
        rw [hpow, pow_add, laurentAct_mul, hq_f.2, laurentAct_T1_sub_C_pow_eq_zero,
          laurentAct_map_zero, smul_zero]
      change ∑ q ∈ s_lam, _ + ∑ q ∈ s_other, _ = 0 at hop_hc
      rw [hkill_lam, zero_add] at hop_hc
      choose a ha using fun q : ℕ × ℂˣ ↦
        laurentAct_T1_sub_C_pow_general (K + 1) q.1 q.2 lam₀
      let M_max : ℕ := s_other.sup Prod.fst + 1
      let T_exp : Finset (ℕ × ℂˣ) := Finset.range M_max ×ˢ s_other.image Prod.snd
      have hT_card : (T_exp.image Prod.snd).card ≤ m := by
        have hsub : T_exp.image Prod.snd ⊆ s_other.image Prod.snd := by
          intro μ hμ
          rcases Finset.mem_image.mp hμ with ⟨u, hu, rfl⟩
          exact (Finset.mem_product.mp hu).2
        exact (Finset.card_le_card hsub).trans hother_card
      let coeff_term (q : ℕ × ℂˣ) (j : ℕ) : ℂ :=
        if j = q.1 then ((q.2 : ℂ) - (lam₀ : ℂ)) ^ (K + 1)
        else if j < q.1 then a q j
        else 0
      let d_coeff (u : ℕ × ℂˣ) : ℂ :=
        ∑ q ∈ s_other, if q.2 = u.2 then c q * coeff_term q u.1 else 0
      have hexpand :
          ∑ q ∈ s_other, c q • laurentAct op (expPolyBasisFun q.1 q.2) =
            ∑ u ∈ T_exp, d_coeff u • expPolyBasisFun u.1 u.2 := by
        have hq_eq : ∀ q ∈ s_other,
            c q • laurentAct op (expPolyBasisFun q.1 q.2) =
              ∑ j ∈ Finset.range M_max, (c q * coeff_term q j) • expPolyBasisFun j q.2 := by
          intro q hq
          have hqM : q.1 < M_max := Nat.lt_succ_of_le (Finset.le_sup hq)
          dsimp only [op]
          rw [ha q, smul_add, smul_smul, Finset.smul_sum]
          simp_rw [smul_smul]
          have hsplit : Finset.range M_max =
              insert q.1 (Finset.range q.1 ∪ (Finset.range M_max).filter (fun j ↦ q.1 < j)) := by
            ext j
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
            omega
          have hnotmem :
              q.1 ∉ Finset.range q.1 ∪ (Finset.range M_max).filter (fun j ↦ q.1 < j) := by
            simp
          have hdisj :
              Disjoint (Finset.range q.1) ((Finset.range M_max).filter (fun j ↦ q.1 < j)) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [Finset.mem_range, Finset.mem_filter] at hj1 hj2
            omega
          rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
          have htop : (c q * coeff_term q q.1) • expPolyBasisFun q.1 q.2 =
              (c q * ((q.2 : ℂ) - (lam₀ : ℂ)) ^ (K + 1)) • expPolyBasisFun q.1 q.2 := by
            simp [coeff_term]
          have hlow : ∑ j ∈ Finset.range q.1, (c q * coeff_term q j) • expPolyBasisFun j q.2 =
              ∑ j ∈ Finset.range q.1, (c q * a q j) • expPolyBasisFun j q.2 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjq : j < q.1 := Finset.mem_range.mp hj
            simp [coeff_term, hjq, ne_of_lt hjq]
          have hhigh :
              ∑ j ∈ (Finset.range M_max).filter (fun j ↦ q.1 < j),
                  (c q * coeff_term q j) • expPolyBasisFun j q.2 = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjq : q.1 < j := (Finset.mem_filter.mp hj).2
            simp [coeff_term, ne_of_gt hjq, not_lt.mpr (le_of_lt hjq)]
          rw [htop, hlow, hhigh, add_zero]
        rw [Finset.sum_congr rfl hq_eq, Finset.sum_comm]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfiber :
            ∑ q ∈ s_other, (c q * coeff_term q j) • expPolyBasisFun j q.2 =
              ∑ μ ∈ s_other.image Prod.snd,
                (∑ q ∈ s_other, if q.2 = μ then c q * coeff_term q j else 0) •
                  expPolyBasisFun j μ := by
          have hpart : ∀ q ∈ s_other,
              (c q * coeff_term q j) • expPolyBasisFun j q.2 =
                ∑ μ ∈ s_other.image Prod.snd,
                  (if q.2 = μ then c q * coeff_term q j else 0) • expPolyBasisFun j μ := by
            intro q hq
            have hmemμ : q.2 ∈ s_other.image Prod.snd := Finset.mem_image_of_mem _ hq
            rw [Finset.sum_eq_single q.2]
            · simp
            · intro μ _ hneμ
              simp [hneμ.symm]
            · intro hnot; exact absurd hmemμ hnot
          rw [Finset.sum_congr rfl hpart, Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [Finset.sum_smul]
        exact hfiber
      rw [hexpand] at hop_hc
      have hqm_eq : (d_max, lam₁) = q_m := Prod.ext rfl hq_m_lam₁.2.symm
      have hum_mem : (d_max, lam₁) ∈ T_exp := by
        rw [hqm_eq]
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
          Finset.mem_image_of_mem _ hq_m_lam₁.1⟩
        exact Nat.lt_succ_of_le (Finset.le_sup hq_m_lam₁.1)
      have hdm0 : d_coeff (d_max, lam₁) = 0 := ih T_exp hT_card d_coeff hop_hc (d_max, lam₁) hum_mem
      have hdm_val : d_coeff (d_max, lam₁) = c q_m * ((lam₁ : ℂ) - (lam₀ : ℂ)) ^ (K + 1) := by
        dsimp only [d_coeff]
        rw [Finset.sum_eq_single q_m]
        · simp [coeff_term, d_max, hq_m_lam₁.2]
        · intro q hq hne_q
          split_ifs with hqlam
          · by_cases hcq : c q = 0
            · simp [hcq]
            · have hq_nz : q ∈ s_nz :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq, hqlam⟩, hcq⟩
              have hq_le : q.1 ≤ d_max := hmax q hq_nz
              have hq_lt : q.1 < d_max := by
                refine lt_of_le_of_ne hq_le fun heq ↦ hne_q ?_
                exact Prod.ext heq (hqlam.trans hq_m_lam₁.2.symm)
              simp [coeff_term, ne_of_gt hq_lt, not_lt.mpr (le_of_lt hq_lt)]
          · rfl
        · intro hnot; exact absurd hq_m_lam₁.1 hnot
      rw [hdm_val] at hdm0
      rcases mul_eq_zero.mp hdm0 with hcm0 | hpow0
      · exact hq_m_f.2 hcm0
      · exact absurd hpow0 (pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ hlam₁_ne (Units.ext h)))
    rw [← Finset.sum_filter_add_sum_filter_not s (fun q ↦ q.2 = lam₀)] at hc
    change ∑ q ∈ s_lam, _ + ∑ q ∈ s_other, _ = 0 at hc
    have hother_sum0 : ∑ q ∈ s_other, c q • expPolyBasisFun q.1 q.2 = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by rw [hother_zero q hq, zero_smul]
    rw [hother_sum0, add_zero] at hc
    let s_deg : Finset ℕ := s_lam.image Prod.fst
    have hsum_deg : ∑ k ∈ s_deg, c (k, lam₀) • expPolyBasisFun k lam₀ = 0 := by
      rw [← hc]
      symm
      refine Finset.sum_nbij Prod.fst
        (fun q hq ↦ Finset.mem_image_of_mem _ hq)
        (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
        (fun k hk ↦ ?_)
        (fun q hq ↦ ?_)
      · have h1 := (Finset.mem_filter.mp hq₁).2
        have h2 := (Finset.mem_filter.mp hq₂).2
        exact Prod.ext heq (h1.trans h2.symm)
      · rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
      · have hq_lam : q.2 = lam₀ := (Finset.mem_filter.mp hq).2
        have hpair : (q.1, lam₀) = q := Prod.ext rfl hq_lam.symm
        conv_lhs => rw [← hpair]
    have hp_lam : p ∈ s_lam := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hp_deg : p.1 ∈ s_deg := Finset.mem_image_of_mem _ hp_lam
    have hcp1 : c (p.1, lam₀) = 0 :=
      expPolyBasisFun_single_lam_linearIndependent lam₀ s_deg
        (fun k ↦ c (k, lam₀)) hsum_deg p.1 hp_deg
    simpa [lam₀] using hcp1

/-! ### 4. Finite-Dimensional Kernel Bound and Lemmas 3.1 & 3.2 -/

private lemma laurentAct_dvd_eq_zero {f g : ℂ[T;T⁻¹]} {φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ}
    (hdvd : f ∣ g) (hf : laurentAct f φ = 0) : laurentAct g φ = 0 := by
  obtain ⟨r, rfl⟩ := hdvd
  rw [mul_comm, laurentAct_mul, hf, laurentAct_map_zero]

private lemma toLaurent_monomial_int (n : ℤ) (a : ℂ) :
    Polynomial.toLaurent (Polynomial.monomial n.toNat a) =
      if 0 ≤ n then a • LaurentPolynomial.T n else a • LaurentPolynomial.T 0 := by
  split_ifs with hn
  · simp [Polynomial.toLaurent_C_mul_T, Int.toNat_of_nonneg hn, C_mul_eq_smul]
  · have h0 : n.toNat = 0 := Int.toNat_of_nonpos (le_of_not_ge hn)
    simp [h0, LaurentPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one]

private lemma expPolyBasisFun_linearIndependent_comp {ι : Type*} (f : ι → ℕ × ℂˣ)
    (hf : Function.Injective f) :
    LinearIndependent ℂ (fun i ↦ expPolyBasisFun (f i).1 (f i).2) :=
  expPolyBasisFun_linearIndependent.comp f hf

/-- **Lemma 3.1**: for any $\phi \in \mathcal{A}^*$, the annihilator ideal
$\mathrm{Ann}(\phi)$ is nonzero if and only if $\phi \in \mathcal{E}$. -/
theorem laurentAnn_ne_bot_iff_mem_expPolySubmodule (φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :
    laurentAnn φ ≠ ⊥ ↔ φ ∈ expPolySubmodule := by
  constructor
  · intro hne
    rw [Submodule.ne_bot_iff] at hne
    obtain ⟨f, hf_ann, hf0⟩ := hne
    rw [mem_laurentAnn_iff] at hf_ann
    let M : ℤ := ∑ k ∈ f.coeff.support, |k|
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ abs_nonneg k
    let P : Polynomial ℂ :=
      ∑ k ∈ f.coeff.support, Polynomial.monomial (k + M).toNat (f.coeff k)
    have hP_laurent : Polynomial.toLaurent P = LaurentPolynomial.T M * f := by
      rw [map_sum]
      conv_rhs => rw [laurent_eq_sum_coeff f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have habs : |k| ≤ M := Finset.single_le_sum (fun j _ ↦ abs_nonneg j) hk
      have hknonneg : 0 ≤ k + M := by
        have h1 : -k ≤ |k| := neg_le_abs k
        omega
      rw [toLaurent_monomial_int]
      split_ifs
      rw [Algebra.mul_smul_comm, ← LaurentPolynomial.T_add, add_comm M k]
    have hP_ne : P ≠ 0 := by
      intro hP0
      have h0 : LaurentPolynomial.T M * f = 0 := by rw [← hP_laurent, hP0, map_zero]
      have hf0' : f = 0 := by
        calc
          f = LaurentPolynomial.T (-M) * (LaurentPolynomial.T M * f) := by
                rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
                  LaurentPolynomial.T_zero, one_mul]
          _ = 0 := by rw [h0, mul_zero]
      exact hf0 hf0'
    have hP_ann : laurentAct (Polynomial.toLaurent P) φ = 0 := by
      rw [hP_laurent, laurentAct_mul, hf_ann, laurentAct_map_zero]
    have hsplit : P.Splits := IsAlgClosed.splits P
    have hprod := hsplit.eq_prod_roots
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    let nzRoots : Multiset ℂ := P.roots.filter (· ≠ 0)
    let R : Polynomial ℂ := (nzRoots.map fun a ↦ Polynomial.X - Polynomial.C a).prod
    have hR_ann : laurentAct (Polynomial.toLaurent R) φ = 0 := by
      have hroots_split : P.roots = P.roots.filter (· = 0) + nzRoots :=
        (Multiset.filter_add_not (· = 0) P.roots).symm
      have hP_factor : P = Polynomial.C P.leadingCoeff *
          Polynomial.X ^ (P.roots.filter (· = 0)).card * R := by
        conv_lhs => rw [hprod, hroots_split]
        rw [Multiset.map_add, Multiset.prod_add, mul_assoc]
        congr 1
        have hzeros : ((P.roots.filter (· = 0)).map fun a ↦ Polynomial.X - Polynomial.C a).prod =
            Polynomial.X ^ (P.roots.filter (· = 0)).card := by
          have heq : (P.roots.filter (· = 0)).map (fun a ↦ Polynomial.X - Polynomial.C a) =
              Multiset.replicate (P.roots.filter (· = 0)).card Polynomial.X := by
            refine Multiset.eq_replicate.mpr ⟨by simp, ?_⟩
            intro q hq
            rcases Multiset.mem_map.mp hq with ⟨a, ha, rfl⟩
            have ha0 : a = 0 := (Multiset.mem_filter.mp ha).2
            simp [ha0]
          rw [heq, Multiset.prod_replicate]
        rw [hzeros]
      let zCard : ℤ := ((P.roots.filter (· = 0)).card : ℤ)
      have htoL : Polynomial.toLaurent P =
          (LaurentPolynomial.C P.leadingCoeff * LaurentPolynomial.T zCard) *
            Polynomial.toLaurent R := by
        conv_lhs => rw [hP_factor]
        rw [map_mul, map_mul, map_pow, Polynomial.toLaurent_C,
          Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
      rw [htoL] at hP_ann
      have hunits : Polynomial.toLaurent R =
          (LaurentPolynomial.C P.leadingCoeff⁻¹ * LaurentPolynomial.T (-zCard)) *
            ((LaurentPolynomial.C P.leadingCoeff * LaurentPolynomial.T zCard) *
              Polynomial.toLaurent R) := by
        calc
          Polynomial.toLaurent R =
              (LaurentPolynomial.C (P.leadingCoeff⁻¹ * P.leadingCoeff) *
                LaurentPolynomial.T (-zCard + zCard)) * Polynomial.toLaurent R := by
                rw [inv_mul_cancel₀ hlc, neg_add_cancel, map_one, LaurentPolynomial.T_zero,
                  one_mul, one_mul]
          _ = _ := by
                rw [map_mul, LaurentPolynomial.T_add]
                ring
      rw [hunits, laurentAct_mul, hP_ann, laurentAct_map_zero]
    let S : Finset ℂˣ :=
      (nzRoots.toFinset).attach.image fun x ↦
        Units.mk0 x.1 (by
          have hx_nz : x.1 ∈ P.roots.filter (· ≠ 0) := Multiset.mem_toFinset.mp x.2
          exact (Multiset.mem_filter.mp hx_nz).2)
    let m (lam : ℂˣ) : ℕ := nzRoots.count (lam : ℂ)
    have hR_prod : R = ∏ lam ∈ S, (Polynomial.X - Polynomial.C (lam : ℂ)) ^ (m lam) := by
      dsimp only [R]
      have hms : nzRoots = ∑ lam ∈ S, Multiset.replicate (m lam) (lam : ℂ) := by
        ext a
        rw [Multiset.count_sum']
        by_cases ha0 : a = 0
        · subst ha0
          have hc0 : nzRoots.count 0 = 0 :=
            Multiset.count_eq_zero.mpr fun hmem ↦ (Multiset.mem_filter.mp hmem).2 rfl
          rw [hc0]
          symm
          refine Finset.sum_eq_zero fun lam _ ↦ ?_
          rw [Multiset.count_replicate, ite_eq_right fun h ↦ absurd h lam.ne_zero]
        · by_cases ha_mem : a ∈ nzRoots
          · let u : ℂˣ := Units.mk0 a ha0
            have huS : u ∈ S := by
              refine Finset.mem_image.mpr ⟨⟨a, Multiset.mem_toFinset.mpr ha_mem⟩,
                Finset.mem_attach _ _, rfl⟩
            rw [Finset.sum_eq_single u]
            · simp [m, u]
            · intro lam _ hne
              have hne' : (lam : ℂ) ≠ a := fun h ↦ hne (Units.ext (h.trans (by simp [u])))
              rw [Multiset.count_replicate, ite_eq_right fun h ↦ absurd h hne']
            · intro hnot; exact absurd huS hnot
          · have hc0 : nzRoots.count a = 0 := Multiset.count_eq_zero.mpr ha_mem
            rw [hc0]
            symm
            refine Finset.sum_eq_zero fun lam _ ↦ ?_
            by_cases hlama : (lam : ℂ) = a
            · subst hlama; simp [m, hc0]
            · rw [Multiset.count_replicate, ite_eq_right fun h ↦ absurd h hlama]
      conv_lhs => rw [hms]
      have hmap_prod :
          ((∑ lam ∈ S, Multiset.replicate (m lam) (lam : ℂ)).map
              fun a ↦ Polynomial.X - Polynomial.C a).prod =
            ∏ lam ∈ S, (Polynomial.X - Polynomial.C (lam : ℂ)) ^ (m lam) := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert u s hu ihs =>
          rw [Finset.sum_insert hu, Multiset.map_add, Multiset.prod_add, ihs,
            Multiset.map_replicate, Multiset.prod_replicate, Finset.prod_insert hu]
      exact hmap_prod
    have hR_monic : R.Monic := by
      rw [hR_prod]
      exact Polynomial.monic_prod_of_monic _ _ fun lam _ ↦
        (Polynomial.monic_X_sub_C (lam : ℂ)).pow (m lam)
    have hR_deg : R.natDegree = ∑ lam ∈ S, m lam := by
      rw [hR_prod,
        Polynomial.natDegree_prod_of_monic S
          (fun lam : ℂˣ ↦ (Polynomial.X - Polynomial.C (lam : ℂ)) ^ (m lam))
          (fun lam _ ↦ (Polynomial.monic_X_sub_C (lam : ℂ)).pow (m lam))]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hR_coeff0 : R.coeff 0 ≠ 0 := by
      intro h0
      have heval : R.eval 0 = 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero]
      rw [hR_prod, Polynomial.eval_prod] at heval
      obtain ⟨lam, _, hlam0⟩ := Finset.prod_eq_zero_iff.mp heval
      simp [lam.ne_zero] at hlam0
    let D : ℕ := R.natDegree
    let actR : (ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) :=
      { toFun := laurentAct (Polynomial.toLaurent R)
        map_add' := laurentAct_map_add _
        map_smul' := fun c ψ ↦ laurentAct_map_smul _ c ψ }
    let K_R : Submodule ℂ (ℂ[T;T⁻¹] →ₗ[ℂ] ℂ) := LinearMap.ker actR
    let ev : K_R →ₗ[ℂ] (Fin D → ℂ) :=
      { toFun := fun ψ i ↦ ψ.1 (LaurentPolynomial.T (i.1 : ℤ))
        map_add' := fun ψ₁ ψ₂ ↦ by ext i; simp
        map_smul' := fun c ψ ↦ by ext i; simp }
    have hev_inj : Function.Injective ev := by
      rw [injective_iff_map_eq_zero]
      intro ψ hψ
      ext1
      apply laurent_dual_ext
      have hrec : ∀ k : ℤ,
          ψ.1 (LaurentPolynomial.T (k + D)) +
            ∑ i ∈ Finset.range D, R.coeff i * ψ.1 (LaurentPolynomial.T (k + i)) = 0 := by
        intro k
        have hk0 : laurentAct (Polynomial.toLaurent R) ψ.1 (LaurentPolynomial.T k) = 0 :=
          LinearMap.congr_fun ψ.2 (LaurentPolynomial.T k)
        have hR_expand : R = Polynomial.X ^ D +
            ∑ i ∈ Finset.range D, Polynomial.C (R.coeff i) * Polynomial.X ^ i := by
          conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow R, Finset.sum_range_succ]
          have hlead : Polynomial.C (R.coeff D) * Polynomial.X ^ D = Polynomial.X ^ D := by
            have hm : R.coeff D = 1 := hR_monic.coeff_natDegree
            rw [hm, map_one, one_mul]
          rw [hlead, add_comm]
        rw [hR_expand, map_add, map_sum, laurentAct_add] at hk0
        simp only [LinearMap.add_apply, laurentAct_apply, Polynomial.toLaurent_X_pow,
          ← LaurentPolynomial.T_add, add_comm _ k] at hk0
        rw [← hk0]
        congr 1
        have hlin_sum :
            laurentAct
                (∑ i ∈ Finset.range D,
                  Polynomial.toLaurent (Polynomial.C (R.coeff i) * Polynomial.X ^ i)) ψ.1
                (LaurentPolynomial.T k) =
              ∑ i ∈ Finset.range D, R.coeff i * ψ.1 (LaurentPolynomial.T (k + i)) := by
          induction Finset.range D using Finset.induction_on with
          | empty => simp
          | insert i s hi ihs =>
            rw [Finset.sum_insert hi, laurentAct_add, LinearMap.add_apply, ihs,
              Finset.sum_insert hi]
            congr 1
            rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_T, C_mul_eq_smul,
              laurentAct_smul, LinearMap.smul_apply, laurentAct_T_apply_T, smul_eq_mul,
              add_comm k (i : ℤ)]
        exact hlin_sum.symm
      have hpos : ∀ n : ℕ, ψ.1 (LaurentPolynomial.T (n : ℤ)) = 0 := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          by_cases hnD : n < D
          · exact congrFun hψ ⟨n, hnD⟩
          · push Not at hnD
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnD
            have hk := hrec (k : ℤ)
            have hsum0 :
                ∑ i ∈ Finset.range D, R.coeff i * ψ.1 (LaurentPolynomial.T ((k : ℤ) + i)) = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hiD : i < D := Finset.mem_range.mp hi
              have hcast : ((k : ℤ) + (i : ℤ)) = ((k + i : ℕ) : ℤ) := by push_cast; ring
              rw [hcast, ih (k + i) (by omega), mul_zero]
            have hcastD : ((k : ℤ) + (D : ℤ)) = ((D + k : ℕ) : ℤ) := by push_cast; ring
            rw [hsum0, add_zero, hcastD] at hk
            exact hk
      have hshift_zero : ∀ (d : ℕ)
          (ih : ∀ d' < d, ψ.1 (LaurentPolynomial.T (-((d' + 1 : ℕ) : ℤ))) = 0)
          (j : ℕ), 1 ≤ j →
          ψ.1 (LaurentPolynomial.T (-((d + 1 : ℕ) : ℤ) + (j : ℤ))) = 0 := by
        intro d ih j hj1
        by_cases hnonneg : 0 ≤ -((d + 1 : ℕ) : ℤ) + (j : ℤ)
        · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hnonneg
          rw [hn, hpos n]
        · push Not at hnonneg
          have hpos_neg : 0 < -(-((d + 1 : ℕ) : ℤ) + (j : ℤ)) := by omega
          obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hpos_neg)
          have hm1 : 1 ≤ m := by omega
          obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hm1
          have hz_eq : -((d + 1 : ℕ) : ℤ) + (j : ℤ) = -((d' + 1 : ℕ) : ℤ) := by
            push_cast at hm ⊢; omega
          have hd'd : d' < d := by push_cast at hm; omega
          rw [hz_eq, ih d' hd'd]
      have hneg : ∀ d : ℕ, ψ.1 (LaurentPolynomial.T (-((d + 1 : ℕ) : ℤ))) = 0 := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          let k : ℤ := -((d + 1 : ℕ) : ℤ)
          have hk := hrec k
          by_cases hD0 : D = 0
          · simp only [hD0, Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty] at hk
            exact hk
          · obtain ⟨D', hD'⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero hD0)
            rw [hD', Nat.add_comm 1 D', Finset.sum_range_succ'] at hk
            have hlead0 : ψ.1 (LaurentPolynomial.T (k + ((D' + 1 : ℕ) : ℤ))) = 0 :=
              hshift_zero d ih (D' + 1) (by omega)
            have htail0 :
                ∑ i ∈ Finset.range D',
                    R.coeff (i + 1) * ψ.1 (LaurentPolynomial.T (k + (i + 1 : ℕ))) = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              rw [hshift_zero d ih (i + 1) (by omega), mul_zero]
            simp only [Nat.cast_zero, add_zero] at hk
            rw [hlead0, htail0, zero_add, zero_add] at hk
            rcases mul_eq_zero.mp hk with hR0 | hψ0
            · exact absurd hR0 hR_coeff0
            · exact hψ0
      intro n
      by_cases hn : 0 ≤ n
      · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hn
        exact hpos m'
      · push Not at hn
        have hpos_neg : 0 < -n := by omega
        obtain ⟨m', hm'⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hpos_neg)
        have hm1 : 1 ≤ m' := by omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm1
        have hn_eq : n = -((d + 1 : ℕ) : ℤ) := by push_cast at hm' ⊢; omega
        rw [hn_eq]
        exact hneg d
    have hfin_KR : Module.finrank ℂ K_R ≤ D := by
      have hle := LinearMap.finrank_le_finrank_of_injective hev_inj
      simpa [Module.finrank_pi, Module.finrank_self] using hle
    let Idx := Σ lam : S, Fin (m lam.1)
    have hcard_Idx : Fintype.card Idx = D := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, D, hR_deg]
      exact Finset.sum_coe_sort S m
    let v_idx (idx : Idx) : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ := expPolyBasisFun idx.2.1 idx.1.1
    have hv_li : LinearIndependent ℂ v_idx := by
      have hinj : Function.Injective (fun idx : Idx ↦ (idx.2.1, idx.1.1)) := by
        rintro ⟨⟨lam₁, h₁⟩, ⟨k₁, hk₁⟩⟩ ⟨⟨lam₂, h₂⟩, ⟨k₂, hk₂⟩⟩ heq
        obtain ⟨hk_eq, hlam_eq⟩ := Prod.mk.inj heq
        subst hk_eq hlam_eq
        rfl
      exact expPolyBasisFun_linearIndependent_comp (fun idx : Idx ↦ (idx.2.1, idx.1.1)) hinj
    have hv_mem_KR : ∀ idx : Idx, v_idx idx ∈ K_R := by
      intro idx
      rw [LinearMap.mem_ker]
      have hdvd_R : (Polynomial.X - Polynomial.C (idx.1.1 : ℂ)) ^ (m idx.1.1) ∣ R := by
        rw [hR_prod]
        exact Finset.dvd_prod_of_mem _ idx.1.2
      have hdvd_pow : (Polynomial.X - Polynomial.C (idx.1.1 : ℂ)) ^ (idx.2.1 + 1) ∣
          (Polynomial.X - Polynomial.C (idx.1.1 : ℂ)) ^ (m idx.1.1) :=
        pow_dvd_pow _ (Nat.succ_le_of_lt idx.2.2)
      have hdvd_L :
          (LaurentPolynomial.T 1 - LaurentPolynomial.C (idx.1.1 : ℂ)) ^ (idx.2.1 + 1) ∣
            Polynomial.toLaurent R := by
        have hmap := map_dvd Polynomial.toLaurent (hdvd_pow.trans hdvd_R)
        simpa [map_pow, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
          using hmap
      exact laurentAct_dvd_eq_zero hdvd_L (laurentAct_T1_sub_C_pow_eq_zero idx.2.1 idx.1.1)
    let w_idx (idx : Idx) : K_R := ⟨v_idx idx, hv_mem_KR idx⟩
    have hw_li : LinearIndependent ℂ w_idx := by
      refine LinearIndependent.of_comp K_R.subtype ?_
      exact hv_li
    let B_sub : Submodule ℂ K_R := Submodule.span ℂ (Set.range w_idx)
    have hfin_B : Module.finrank ℂ B_sub = D := by
      rw [finrank_span_eq_card hw_li, hcard_Idx]
    have : FiniteDimensional ℂ K_R := FiniteDimensional.of_injective ev hev_inj
    have hB_top : B_sub = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le B_sub)
        (hfin_B.symm ▸ hfin_KR))
    have hφ_KR : φ ∈ K_R := LinearMap.mem_ker.mpr hR_ann
    have hφ_B : (⟨φ, hφ_KR⟩ : K_R) ∈ B_sub := by
      rw [hB_top]
      trivial
    have hmap_le : Submodule.map K_R.subtype B_sub ≤ expPolySubmodule := by
      rw [Submodule.map_le_iff_le_comap]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨idx, rfl⟩
      exact expPolyBasisFun_mem_expPolySubmodule idx.2.1 idx.1.1
    exact hmap_le ⟨⟨φ, hφ_KR⟩, hφ_B, rfl⟩
  · intro hφ
    induction hφ using Submodule.span_induction with
    | mem _ hp =>
      rcases hp with ⟨⟨k, lam⟩, rfl⟩
      refine (Submodule.ne_bot_iff _).mpr
        ⟨(LaurentPolynomial.T 1 - LaurentPolynomial.C (lam : ℂ)) ^ (k + 1), ?_, ?_⟩
      · exact laurentAct_T1_sub_C_pow_eq_zero k lam
      · exact pow_ne_zero _ (T1_sub_C_ne_zero _)
    | zero =>
      refine (Submodule.ne_bot_iff _).mpr ⟨1, ?_, one_ne_zero⟩
      simp
    | add ψ₁ ψ₂ _ _ ih₁ ih₂ =>
      rw [Submodule.ne_bot_iff] at ih₁ ih₂ ⊢
      obtain ⟨f₁, hf₁, hf₁0⟩ := ih₁
      obtain ⟨f₂, hf₂, hf₂0⟩ := ih₂
      refine ⟨f₁ * f₂, ?_, mul_ne_zero hf₁0 hf₂0⟩
      rw [mem_laurentAnn_iff, laurentAct_map_add]
      have h1 : laurentAct (f₁ * f₂) ψ₁ = 0 := by
        rw [mul_comm, laurentAct_mul, hf₁, laurentAct_map_zero]
      have h2 : laurentAct (f₁ * f₂) ψ₂ = 0 := by
        rw [laurentAct_mul, hf₂, laurentAct_map_zero]
      rw [h1, h2, add_zero]
    | smul c _ _ ih =>
      rw [Submodule.ne_bot_iff] at ih ⊢
      obtain ⟨f, hf, hf0⟩ := ih
      refine ⟨f, ?_, hf0⟩
      rw [mem_laurentAnn_iff, laurentAct_map_smul, hf, smul_zero]

/-- **Lemma 3.2**: for any $\phi \in \mathcal{A}^* \setminus \mathcal{E}$
and $f \in \mathcal{A}$, we have $f \cdot \phi \in \mathcal{E} \iff f = 0$. -/
theorem laurentAct_mem_expPolySubmodule_iff_eq_zero {φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ}
    (hφ : φ ∉ expPolySubmodule) (f : ℂ[T;T⁻¹]) :
    laurentAct f φ ∈ expPolySubmodule ↔ f = 0 := by
  constructor
  · intro hf
    by_contra hf0
    have hann : laurentAnn (laurentAct f φ) ≠ ⊥ :=
      (laurentAnn_ne_bot_iff_mem_expPolySubmodule (laurentAct f φ)).mpr hf
    rw [Submodule.ne_bot_iff] at hann
    obtain ⟨g, hg, hg0⟩ := hann
    have hgf : g * f ∈ laurentAnn φ := by
      rw [mem_laurentAnn_iff, laurentAct_mul]
      exact hg
    have hgf0 : g * f ≠ 0 := mul_ne_zero hg0 hf0
    have hannφ : laurentAnn φ ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨g * f, hgf, hgf0⟩
    exact hφ ((laurentAnn_ne_bot_iff_mem_expPolySubmodule φ).mp hannφ)
  · rintro rfl
    simp

/-- If $\phi \in \mathcal{E}$, there exists a polynomial $P \in \mathbb{C}[X]$ of degree
$\ge 1$ whose image `Polynomial.toLaurent P` lies in `laurentAnn φ`. -/
theorem exists_poly_mem_laurentAnn {φ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ} (hφ : φ ∈ expPolySubmodule) :
    ∃ P : Polynomial ℂ, 1 ≤ P.natDegree ∧ Polynomial.toLaurent P ∈ laurentAnn φ := by
  have hne : laurentAnn φ ≠ ⊥ := (laurentAnn_ne_bot_iff_mem_expPolySubmodule φ).mpr hφ
  rw [Submodule.ne_bot_iff] at hne
  obtain ⟨f, hf_ann, hf0⟩ := hne
  rw [mem_laurentAnn_iff] at hf_ann
  let M : ℤ := ∑ k ∈ f.coeff.support, |k|
  let P₀ : Polynomial ℂ :=
    ∑ k ∈ f.coeff.support, Polynomial.monomial (k + M).toNat (f.coeff k)
  have hP₀_laurent : Polynomial.toLaurent P₀ = LaurentPolynomial.T M * f := by
    rw [map_sum]
    conv_rhs => rw [laurent_eq_sum_coeff f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have habs : |k| ≤ M := Finset.single_le_sum (fun j _ ↦ abs_nonneg j) hk
    have hknonneg : 0 ≤ k + M := by
      have h1 : -k ≤ |k| := neg_le_abs k
      omega
    rw [toLaurent_monomial_int]
    split_ifs
    rw [Algebra.mul_smul_comm, ← LaurentPolynomial.T_add, add_comm M k]
  have hP₀_ne : P₀ ≠ 0 := by
    intro hP0
    have h0 : LaurentPolynomial.T M * f = 0 := by rw [← hP₀_laurent, hP0, map_zero]
    have hf0' : f = 0 := by
      calc
        f = LaurentPolynomial.T (-M) * (LaurentPolynomial.T M * f) := by
              rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
                LaurentPolynomial.T_zero, one_mul]
        _ = 0 := by rw [h0, mul_zero]
    exact hf0 hf0'
  refine ⟨Polynomial.X * P₀, ?_, ?_⟩
  · rw [Polynomial.natDegree_X_mul hP₀_ne]
    omega
  · rw [mem_laurentAnn_iff, map_mul, Polynomial.toLaurent_X, hP₀_laurent,
      laurentAct_mul, laurentAct_mul, hf_ann, laurentAct_map_zero, laurentAct_map_zero]

/-- If $\psi_1, \psi_2 \in \mathcal{E}$, there exists a polynomial $P \in \mathbb{C}[X]$ of
degree $\ge 1$ whose image `Polynomial.toLaurent P` lies in `laurentAnn ψ₁ ⊓ laurentAnn ψ₂`. -/
theorem exists_poly_mem_laurentAnn_inter {ψ₁ ψ₂ : ℂ[T;T⁻¹] →ₗ[ℂ] ℂ}
    (h₁ : ψ₁ ∈ expPolySubmodule) (h₂ : ψ₂ ∈ expPolySubmodule) :
    ∃ P : Polynomial ℂ, 1 ≤ P.natDegree ∧
      Polynomial.toLaurent P ∈ laurentAnn ψ₁ ∧ Polynomial.toLaurent P ∈ laurentAnn ψ₂ := by
  obtain ⟨P₁, hdeg₁, hP₁⟩ := exists_poly_mem_laurentAnn h₁
  obtain ⟨P₂, hdeg₂, hP₂⟩ := exists_poly_mem_laurentAnn h₂
  have hP₁_ne : P₁ ≠ 0 := fun h ↦ by simp [h] at hdeg₁
  have hP₂_ne : P₂ ≠ 0 := fun h ↦ by simp [h] at hdeg₂
  refine ⟨P₁ * P₂, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_mul hP₁_ne hP₂_ne]
    omega
  · rw [mem_laurentAnn_iff, map_mul, mul_comm, laurentAct_mul,
      mem_laurentAnn_iff.mp hP₁, laurentAct_map_zero]
  · rw [mem_laurentAnn_iff, map_mul, laurentAct_mul,
      mem_laurentAnn_iff.mp hP₂, laurentAct_map_zero]

end Papers.arxiv_2509_24574
