
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akanksha, Anuj Kumar Bhagat, Ritumoni
   Sarma, "$(\Theta, \Delta_\Theta, \mathbf{a})$-cyclic codes over $\mathbb{F}_q^l$ and their
   applications in the construction of quantum codes", arXiv:2501.01708,
   https://arxiv.org/abs/2501.01708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.SigmaDerivation
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Pi

/-!
# Automorphisms and Skew Derivations of the Product Ring $\mathbb{F}_q^l$

Formalization of Sections 2–3 of Akanksha, Bhagat, and Sarma (`arXiv:2501.01708v1`):

1. Inner $\theta$-derivations `innerSigmaDeriv` ($\delta_{\theta, a}(r) = a(\theta(r) - r)$) on a
   commutative ring/field, proof that every $\theta$-derivation of a finite field $\mathbb{F}_q$
   is inner (`exists_eq_innerSigmaDeriv_of_finite`), and the Frobenius-power characterization of
   $\mathrm{Aut}(\mathbb{F}_q)$ (`exists_pow_frobenius_of_finite`).
2. The product ring $\mathcal{R} = \mathrm{Fin}\, l \to F$, product automorphisms
   `prodAlgEquiv` ($\Theta = \theta_1 \times \cdots \times \theta_l \in \mathcal{A}$), and
   product skew derivation `prodInnerSigmaDeriv`
   ($\Delta_{\Theta, \mathbf{s}}(\mathbf{r}) = \mathbf{s}(\Theta(\mathbf{r}) - \mathbf{r})$).
3. Componentwise decomposition $\Delta_{\Theta,\mathbf{s}}(\mathbf{r})_i =
   \delta_{\theta_i,s_i}(r_i)$ (Lemma 3.2), commutation $\Delta_{\Theta,\mathbf{s}} \circ \Theta =
   \Theta \circ \Delta_{\Theta,\mathbf{s}}$ whenever $\Theta(\mathbf{s}) = \mathbf{s}$ (Lemma 3.3),
   and the prime-subfield specialization (Corollary 3.4).
-/

@[expose] public section

namespace Papers.arxiv_2501_01708

open TauCeti

/-! ### Section 2: Inner Skew Derivations and Automorphisms of Finite Fields -/

section FieldDerivations

/-- The paper's inner `θ`-derivation `δ_{θ, a} : r ↦ a * (θ r - r)` on a commutative ring
`R`, constructed from `TauCeti.SigmaDerivation.inner θ (-a)`. -/
def innerSigmaDeriv {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (θ : R →ₐ[k] R) (a : R) : SigmaDerivation θ :=
  SigmaDerivation.inner θ (-a)

@[simp]
theorem innerSigmaDeriv_apply {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (θ : R →ₐ[k] R) (a r : R) :
    innerSigmaDeriv θ a r = a * (θ r - r) := by
  simp only [innerSigmaDeriv, SigmaDerivation.inner_apply]
  ring

@[simp]
theorem innerSigmaDeriv_zero {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (θ : R →ₐ[k] R) :
    innerSigmaDeriv θ 0 = 0 := by
  ext r
  simp

/-- For a field `F` and non-identity endomorphism `θ ≠ AlgHom.id k F`, every `θ`-derivation is an
inner `θ`-derivation `innerSigmaDeriv θ a` for some `a : F`. -/
theorem exists_eq_innerSigmaDeriv_of_ne_id {k F : Type*} [CommRing k] [Field F] [Algebra k F]
    {θ : F →ₐ[k] F} (hθ : θ ≠ AlgHom.id k F) (δ : SigmaDerivation θ) :
    ∃ a : F, δ = innerSigmaDeriv θ a := by
  have hne : ∃ c : F, θ c ≠ c := by
    by_contra hc
    push Not at hc
    exact hθ (AlgHom.ext hc)
  obtain ⟨c, hc⟩ := hne
  refine ⟨δ c / (θ c - c), ?_⟩
  ext r
  have h1 : δ (r * c) = θ r * δ c + δ r * c := δ.leibniz r c
  have h2 : δ (c * r) = θ c * δ r + δ c * r := δ.leibniz c r
  rw [mul_comm c r] at h2
  have heq : δ r * (θ c - c) = δ c * (θ r - r) := by
    linear_combination h1 - h2
  have hsub : θ c - c ≠ 0 := sub_ne_zero.mpr hc
  rw [innerSigmaDeriv_apply, div_mul_eq_mul_div, eq_div_iff hsub]
  simpa [mul_comm] using heq

private lemma map_pow_of_id_sigmaDeriv {k F : Type*} [CommRing k] [Field F] [Algebra k F]
    (δ : SigmaDerivation (AlgHom.id k F)) (r : F) (n : ℕ) :
    δ (r ^ n) = n * r ^ (n - 1) * δ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, δ.leibniz, ih, AlgHom.id_apply]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

/-- Every `AlgHom.id k F`-derivation of a finite field `F` vanishes identically. -/
theorem id_sigmaDeriv_eq_zero_of_finite {k F : Type*} [CommRing k] [Field F] [Finite F]
    [Algebra k F] (δ : SigmaDerivation (AlgHom.id k F)) :
    δ = 0 := by
  classical
  let _ := Fintype.ofFinite F
  let p := ringChar F
  have hp_prime : Nat.Prime p := CharP.prime_ringChar F
  have hq_div : p ∣ Fintype.card F := by
    obtain ⟨m, _, n, hm_prime, hcard⟩ := FiniteField.card' F
    have hmf : (m : F) = 0 := by
      rw [← pow_eq_zero_iff n.ne_zero, ← Nat.cast_pow, ← hcard,
        ← FiniteField.cast_card_eq_zero F]
    have hpm : p ∣ m := (ringChar.spec F m).mp hmf
    have hp_eq : p = m := (Nat.prime_dvd_prime_iff_eq hp_prime hm_prime).mp hpm
    rw [hp_eq, hcard]
    exact dvd_pow_self m n.ne_zero
  have hcard_zero : (Fintype.card F : F) = 0 :=
    (ringChar.spec F (Fintype.card F)).mpr hq_div
  ext r
  have hr : δ (r ^ Fintype.card F) = δ r := by rw [FiniteField.pow_card]
  rw [map_pow_of_id_sigmaDeriv, hcard_zero, zero_mul, zero_mul] at hr
  simp [hr.symm]

/-- Remark (Section 2): every `θ`-derivation of a finite field `F` is an inner `θ`-derivation
`innerSigmaDeriv θ a` for some `a : F`. -/
theorem exists_eq_innerSigmaDeriv_of_finite {k F : Type*} [CommRing k] [Field F] [Finite F]
    [Algebra k F] (θ : F →ₐ[k] F) (δ : SigmaDerivation θ) :
    ∃ a : F, δ = innerSigmaDeriv θ a := by
  by_cases hθ : θ = AlgHom.id k F
  · subst hθ
    exact ⟨0, by rw [id_sigmaDeriv_eq_zero_of_finite δ, innerSigmaDeriv_zero]⟩
  · exact exists_eq_innerSigmaDeriv_of_ne_id hθ δ

/-- Remark (Section 2): every ring automorphism of a finite field `F` acts as a power of
the Frobenius map `x ↦ x ^ (ringChar F) ^ i` for some `1 ≤ i`. -/
theorem exists_pow_frobenius_of_finite {F : Type*} [Field F] [Finite F]
    (θ : F ≃+* F) :
    ∃ i : ℕ, 1 ≤ i ∧ ∀ x : F, θ x = x ^ (ringChar F) ^ i := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.prime_ringChar F⟩
  have _ : CharP F p := ⟨ringChar.spec F⟩
  let _ : Algebra (ZMod p) F := _root_.ZMod.algebra F p
  have hfin : 0 < Module.finrank (ZMod p) F := Module.finrank_pos
  let θ_alg : Gal(F / ZMod p) :=
    { toRingEquiv := θ
      commutes' := fun c ↦ by
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
        simp }
  obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) F).2 θ_alg
  have hcoe_iter : ∀ k : ℕ, ∀ x : F,
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F ^ k) x = x ^ p ^ k := by
    intro k x
    have hpow_coe : ∀ y : F, ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F ^ k :
        Gal(F / ZMod p)) : F → F) y =
        (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F))^[k] y := by
      induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y
        rw [pow_succ', Function.iterate_succ_apply']
        exact congrArg (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F) (ih y)
    rw [hpow_coe x, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
    simp [← Nat.card_eq_fintype_card, Nat.card_zmod]
  dsimp only at hj
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · refine ⟨Module.finrank (ZMod p) F, hfin, fun x ↦ ?_⟩
    have hθ1 : θ_alg = 1 := by rw [← hj, hj0, pow_zero]
    have hpow_m : FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F ^
        Module.finrank (ZMod p) F = 1 := by
      rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod p) F, pow_orderOf_eq_one]
    have h1 := congrArg (fun σ : Gal(F / ZMod p) ↦ σ x) hθ1
    have h2 := congrArg (fun σ : Gal(F / ZMod p) ↦ σ x) hpow_m
    rw [hcoe_iter] at h2
    exact h1.trans h2.symm
  · refine ⟨j.1, hjpos, fun x ↦ ?_⟩
    have h1 := congrArg (fun σ : Gal(F / ZMod p) ↦ σ x) hj
    exact h1.symm.trans (hcoe_iter j.1 x)

end FieldDerivations

/-! ### Section 3: Automorphisms and Derivations of the Product Ring $\mathcal{R} = F^l$ -/

section ProductRing

variable {l : ℕ} {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]

/-- The componentwise `k`-algebra automorphism `Θ = θ₁ × ⋯ × θ_l` of `Fin l → F` associated to
a tuple `θ : Fin l → (F ≃ₐ[k] F)` (Equation `automorphisms of R`). -/
def prodAlgEquiv (θ : Fin l → (F ≃ₐ[k] F)) : (Fin l → F) ≃ₐ[k] (Fin l → F) where
  toFun r i := θ i (r i)
  invFun r i := (θ i).symm (r i)
  left_inv r := funext fun i ↦ (θ i).left_inv (r i)
  right_inv r := funext fun i ↦ (θ i).right_inv (r i)
  map_mul' r₁ r₂ := funext fun i ↦ map_mul (θ i) (r₁ i) (r₂ i)
  map_add' r₁ r₂ := funext fun i ↦ map_add (θ i) (r₁ i) (r₂ i)
  commutes' c := funext fun i ↦ (θ i).commutes c

@[simp]
theorem prodAlgEquiv_apply (θ : Fin l → (F ≃ₐ[k] F)) (r : Fin l → F) (i : Fin l) :
    prodAlgEquiv θ r i = θ i (r i) := rfl

@[simp]
theorem prodAlgEquiv_symm_apply (θ : Fin l → (F ≃ₐ[k] F)) (r : Fin l → F) (i : Fin l) :
    (prodAlgEquiv θ).symm r i = (θ i).symm (r i) := rfl

@[simp]
theorem prodAlgEquiv_pow_apply (θ : Fin l → (F ≃ₐ[k] F)) (m : ℕ) (r : Fin l → F) (i : Fin l) :
    (prodAlgEquiv θ ^ m) r i = ((θ i) ^ m) (r i) := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact ih (prodAlgEquiv θ r)

/-- The class `𝒜` of product-type automorphisms `θ₁ × ⋯ × θ_l` inside `(Fin l → F) ≃ₐ[k]
(Fin l → F)`. -/
def IsProdAut (Θ : (Fin l → F) ≃ₐ[k] (Fin l → F)) : Prop :=
  ∃ θ : Fin l → (F ≃ₐ[k] F), Θ = prodAlgEquiv θ

@[simp]
theorem isProdAut_prodAlgEquiv (θ : Fin l → (F ≃ₐ[k] F)) :
    IsProdAut (prodAlgEquiv θ) := ⟨θ, rfl⟩

/-- Lemma 3.1: for any `Θ : (Fin l → F) ≃ₐ[k] (Fin l → F)` and `s : Fin l → F`, the map
`Δ_{Θ, s}(r) = s * (Θ r - r)` is a `Θ`-derivation of `Fin l → F`. -/
def prodInnerSigmaDeriv (Θ : (Fin l → F) ≃ₐ[k] (Fin l → F)) (s : Fin l → F) :
    SigmaDerivation (Θ : (Fin l → F) →ₐ[k] (Fin l → F)) :=
  innerSigmaDeriv (Θ : (Fin l → F) →ₐ[k] (Fin l → F)) s

@[simp]
theorem prodInnerSigmaDeriv_apply (Θ : (Fin l → F) ≃ₐ[k] (Fin l → F)) (s r : Fin l → F) :
    prodInnerSigmaDeriv Θ s r = s * (Θ r - r) :=
  innerSigmaDeriv_apply _ s r

/-- Lemma 3.2 (`\label{decomposition of Delta}`): when `Θ = prodAlgEquiv θ`, the `i`-th
component of `Δ_{Θ, s}(r)` is `δ_{θ_i, s_i}(r_i)`. -/
theorem prodInnerSigmaDeriv_prodAlgEquiv_apply (θ : Fin l → (F ≃ₐ[k] F))
    (s r : Fin l → F) (i : Fin l) :
    prodInnerSigmaDeriv (prodAlgEquiv θ) s r i =
      innerSigmaDeriv (θ i : F →ₐ[k] F) (s i) (r i) := by
  simp [prodInnerSigmaDeriv, innerSigmaDeriv_apply]

/-- Lemma 3.3 (`\label{thetafixess}`): if `Θ s = s`, then `Δ_{Θ, s} ∘ Θ = Θ ∘ Δ_{Θ, s}`. -/
theorem prodInnerSigmaDeriv_comm_of_fix (Θ : (Fin l → F) ≃ₐ[k] (Fin l → F)) {s : Fin l → F}
    (hs : Θ s = s) (r : Fin l → F) :
    prodInnerSigmaDeriv Θ s (Θ r) = Θ (prodInnerSigmaDeriv Θ s r) := by
  simp only [prodInnerSigmaDeriv_apply, map_mul, map_sub, hs]

/-- Corollary 3.4: for a `k`-algebra `F` over prime field `k = ZMod p` (or any `Θ` fixing elements
in `algebraMap k (Fin l → F)`), if `s` is in the range of `algebraMap k F` at each coordinate,
then `Δ_{Θ, s}` commutes with `Θ`. -/
theorem prodInnerSigmaDeriv_comm_of_primeSubfield (θ : Fin l → (F ≃ₐ[k] F))
    (a : Fin l → k) (r : Fin l → F) :
    prodInnerSigmaDeriv (prodAlgEquiv θ) (fun i ↦ algebraMap k F (a i))
        (prodAlgEquiv θ r) =
      prodAlgEquiv θ
        (prodInnerSigmaDeriv (prodAlgEquiv θ) (fun i ↦ algebraMap k F (a i)) r) := by
  refine prodInnerSigmaDeriv_comm_of_fix (prodAlgEquiv θ) ?_ r
  ext i
  exact (θ i).commutes (a i)

end ProductRing

end Papers.arxiv_2501_01708
