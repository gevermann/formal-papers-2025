module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12537.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Co-product and $\mathbb{V}$-Form of the Generalised $q$-Oscillator Algebra

Formalization of Section 3 of Sergey Sergeev, *On algebraic structures underlying the rational
Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`):
- 3.1–3.2: Centrality of $\mathcal{K}\mathcal{K}'^{-1}$, $\mathcal{H}(\mu)$ (`HH`), Definition 3.1
  (`VDEF`), $\mathcal{G}^\pm(\mu,\xi)$ factorization (sharp $\mathcal{K}_0^2$ factor), Prop. 3.2
  (`Br`), explicit $\mathbb{V}$-form (`X1`), and `q`-Weyl correspondence (`vBasis_weyl_comm`,
  `Hom2`, `W2rep`).
- 3.3–3.4: Co-product on double states (`X3`, `X01-2`), dual operator $\mathcal{H}'(\mu) =
  \mathcal{H}(q\mu)$, dual basis action (`X1-2`), and dual intertwining (`X02-2`).
- 3.6–3.9: Difference recursions (`req`) for $\hat{V}_{\mu,\mu'}$, rapidity reparametrization
  (`oV6`), diagonal intertwiner $\hat{\overline{V}}_z$ (`oV1`–`oV9`), 3-$j$ (`S-ans1`) and box
  (`Box`) intertwiners, Star-Triangle (`ST1`, `ST2`), and box $R$-matrix Yang–Baxter (`Box2`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2508_12537

open scoped TensorProduct

/-! ### Section 3.1: Center, $\mathcal{K}_0$, $\mathcal{H}(\mu)$, and Definition 3.1 -/

section Section31
variable {R : Type*} [CommRing R] {q : Rˣ}
variable {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
private theorem unit_inv_mul_comm_smul {u a u_inv : A} {c : Rˣ}
    (hu : u * u_inv = 1) (hu' : u_inv * u = 1) (h : u * a = (c : R) • (a * u)) :
    u_inv * a = ((c⁻¹ : Rˣ) : R) • (a * u_inv) := by
  have h1 : a * u_inv = (c : R) • (u_inv * a) := by
    calc a * u_inv = u_inv * (u * a) * u_inv := by rw [← mul_assoc, hu', one_mul]
      _ = (c : R) • (u_inv * a * (u * u_inv)) := by
          rw [h]; simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
      _ = (c : R) • (u_inv * a) := by rw [hu, mul_one]
  rw [h1, smul_smul, show ((c⁻¹ : Rˣ) : R) * (c : R) = 1 by exact_mod_cast c.inv_mul, one_smul]
private theorem center_comm_of_q_rel {k x : A} (kp : Aˣ) {c : Rˣ}
    (hk : k * x = (c : R) • (x * k)) (hkp : (kp : A) * x = (c : R) • (x * (kp : A))) :
    k * (kp⁻¹ : Aˣ) * x = x * (k * (kp⁻¹ : Aˣ)) := by
  have h1 := unit_inv_mul_comm_smul (u := (kp : A)) (u_inv := (kp⁻¹ : Aˣ))
    (by exact_mod_cast kp.mul_inv) (by exact_mod_cast kp.inv_mul) hkp
  rw [mul_assoc, h1, Algebra.mul_smul_comm, ← mul_assoc, hk, Algebra.smul_mul_assoc, smul_smul,
    show ((c⁻¹ : Rˣ) : R) * (c : R) = 1 by exact_mod_cast c.inv_mul, one_smul, mul_assoc]
/-- For a representation with $\mathcal{K}'$ invertible, $\mathcal{K}\mathcal{K}'^{-1}$ commutes
with all four generators. -/
theorem center_k_mul_kp_inv_comm (t : GenQOscillator.RepTuple q A) (kp : Aˣ)
    (hkp : (kp : A) = t.kp) :
    t.k * (kp⁻¹ : Aˣ) * t.ep = t.ep * (t.k * (kp⁻¹ : Aˣ)) ∧
    t.k * (kp⁻¹ : Aˣ) * t.em = t.em * (t.k * (kp⁻¹ : Aˣ)) ∧
    t.k * (kp⁻¹ : Aˣ) * t.k = t.k * (t.k * (kp⁻¹ : Aˣ)) ∧
    t.k * (kp⁻¹ : Aˣ) * t.kp = t.kp * (t.k * (kp⁻¹ : Aˣ)) := by
  refine ⟨center_comm_of_q_rel kp t.k_ep (hkp ▸ t.kp_ep),
    center_comm_of_q_rel kp t.k_em (hkp ▸ t.kp_em),
    center_comm_of_q_rel kp (c := (1 : Rˣ)) (by simp) (by simp [hkp, t.k_kp]), ?_⟩
  rw [← hkp, mul_assoc, Units.inv_mul, mul_one, ← mul_assoc,
    ← (hkp.symm ▸ t.k_kp : t.k * (kp : A) = (kp : A) * t.k), mul_assoc, Units.mul_inv, mul_one]
/-- Operator $\mathcal{H}(\mu) = \mathcal{K}_0^{-1}(\mu^{-1}\mathcal{E}^- - \mu\mathcal{E}^+)$. -/
def opH (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (μ : Rˣ) : A :=
  (k₀⁻¹ : Aˣ) * (((μ⁻¹ : Rˣ) : R) • t.em - (μ : R) • t.ep)
theorem opH_def (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (μ : Rˣ) :
    opH t k₀ μ = (k₀⁻¹ : Aˣ) * (((μ⁻¹ : Rˣ) : R) • t.em - (μ : R) • t.ep) := by rfl
@[simp] theorem k0_mul_opH (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (μ : Rˣ) :
    (k₀ : A) * opH t k₀ μ = ((μ⁻¹ : Rˣ) : R) • t.em - (μ : R) • t.ep := by
  rw [opH_def, ← mul_assoc, Units.mul_inv, one_mul]
/-- Coproduct image $\Delta(\mathcal{K}) = \mathcal{E}^- \otimes \mathcal{K} +
\mathcal{K} \otimes \mathcal{E}^+$. -/
def coprodK (t₁ : GenQOscillator.RepTuple q A) (t₂ : GenQOscillator.RepTuple q B) : A ⊗[R] B :=
  t₁.em ⊗ₜ[R] t₂.k + t₁.k ⊗ₜ[R] t₂.ep
theorem coprodK_def (t₁ : GenQOscillator.RepTuple q A) (t₂ : GenQOscillator.RepTuple q B) :
    coprodK t₁ t₂ = t₁.em ⊗ₜ[R] t₂.k + t₁.k ⊗ₜ[R] t₂.ep := by rfl
/-- Coproduct image $\Delta(\mathcal{K}') = \mathcal{K}' \otimes \mathcal{E}^- +
\mathcal{E}^+ \otimes \mathcal{K}'$. -/
def coprodKp (t₁ : GenQOscillator.RepTuple q A) (t₂ : GenQOscillator.RepTuple q B) : A ⊗[R] B :=
  t₁.kp ⊗ₜ[R] t₂.em + t₁.ep ⊗ₜ[R] t₂.kp
theorem coprodKp_def (t₁ : GenQOscillator.RepTuple q A) (t₂ : GenQOscillator.RepTuple q B) :
    coprodKp t₁ t₂ = t₁.kp ⊗ₜ[R] t₂.em + t₁.ep ⊗ₜ[R] t₂.kp := by rfl
/-- Coproduct image $\Delta(\mathcal{E}^+) = \mathcal{E}^+ \otimes \mathcal{E}^+ -
\mathcal{K}' \otimes \mathcal{K}$. -/
def coprodEp (t₁ : GenQOscillator.RepTuple q A) (t₂ : GenQOscillator.RepTuple q B) : A ⊗[R] B :=
  t₁.ep ⊗ₜ[R] t₂.ep - t₁.kp ⊗ₜ[R] t₂.k
theorem coprodEp_def (t₁ : GenQOscillator.RepTuple q A) (t₂ : GenQOscillator.RepTuple q B) :
    coprodEp t₁ t₂ = t₁.ep ⊗ₜ[R] t₂.ep - t₁.kp ⊗ₜ[R] t₂.k := by rfl
/-- Coproduct image $\Delta(\mathcal{E}^-) = \mathcal{E}^- \otimes \mathcal{E}^- -
\mathcal{K} \otimes \mathcal{K}'$. -/
def coprodEm (t₁ : GenQOscillator.RepTuple q A) (t₂ : GenQOscillator.RepTuple q B) : A ⊗[R] B :=
  t₁.em ⊗ₜ[R] t₂.em - t₁.k ⊗ₜ[R] t₂.kp
theorem coprodEm_def (t₁ : GenQOscillator.RepTuple q A) (t₂ : GenQOscillator.RepTuple q B) :
    coprodEm t₁ t₂ = t₁.em ⊗ₜ[R] t₂.em - t₁.k ⊗ₜ[R] t₂.kp := by rfl
/-- The co-product $\omega$-condition identity (`HH`). -/
theorem coprodK_sub_coprodKp_eq_opH
    (t₁ : GenQOscillator.RepTuple q A) (t₂ : GenQOscillator.RepTuple q B)
    (k₀₁ : Aˣ) (k₀₂ : Bˣ) (ω₁ ω₂ ω : Rˣ)
    (hk₁ : t₁.k = (ω₁ : R) • (k₀₁ : A)) (hkp₁ : t₁.kp = ((ω₁⁻¹ : Rˣ) : R) • (k₀₁ : A))
    (hk₂ : t₂.k = (ω₂ : R) • (k₀₂ : B)) (hkp₂ : t₂.kp = ((ω₂⁻¹ : Rˣ) : R) • (k₀₂ : B)) :
    ((ω⁻¹ : Rˣ) : R) • coprodK t₁ t₂ - (ω : R) • coprodKp t₁ t₂ =
      ((k₀₁ : A) ⊗ₜ[R] (k₀₂ : B)) *
        (opH t₁ k₀₁ (ω * ω₂⁻¹) ⊗ₜ[R] (1 : B) - (1 : A) ⊗ₜ[R] opH t₂ k₀₂ (ω₁ * ω⁻¹)) := by
  rw [coprodK_def, coprodKp_def, hk₁, hkp₁, hk₂, hkp₂, mul_sub,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, mul_one, k0_mul_opH, k0_mul_opH]
  simp only [mul_inv_rev, inv_inv, Units.val_mul, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul]
  rw [mul_comm (ω₂ : R) ((ω⁻¹ : Rˣ) : R), mul_comm (ω₁ : R) ((ω⁻¹ : Rˣ) : R)]; abel
section FieldVBasis31
variable {K : Type*} [Field K] {q' : Kˣ} {M : Type*} [AddCommGroup M] [Module K M]
/-- A vector $v$ satisfies the $\mathbb{V}[\mu]$-basis eigenvalue equations (`VDEF`). -/
def IsVBasisState (t : GenQOscillator.RepTuple q' (Module.End K M)) (k₀ : (Module.End K M)ˣ)
    (ω μ ξ : Kˣ) (v : M) : Prop :=
  ((((ω⁻¹ : Kˣ) : K) • t.k - (ω : K) • t.kp) v = 0) ∧
  (opH t k₀ μ v = ((ξ : K) + ((ξ⁻¹ : Kˣ) : K)) • v)
theorem isVBasisState_iff (t : GenQOscillator.RepTuple q' (Module.End K M))
    (k₀ : (Module.End K M)ˣ) (ω μ ξ : Kˣ) (v : M) :
    IsVBasisState t k₀ ω μ ξ v ↔
      ((((ω⁻¹ : Kˣ) : K) • t.k - (ω : K) • t.kp) v = 0) ∧
      (opH t k₀ μ v = ((ξ : K) + ((ξ⁻¹ : Kˣ) : K)) • v) := by rfl
/-- A $\mathbb{V}[\mu]$-basis of a representation module $M$ indexed by $\xi \in S$. -/
def IsVFormBasis (t : GenQOscillator.RepTuple q' (Module.End K M)) (k₀ : (Module.End K M)ˣ)
    (ω μ : Kˣ) (S : Set Kˣ) (state : S → M) : Prop :=
  (∀ s : S, IsVBasisState t k₀ ω μ s.1 (state s)) ∧ Submodule.span K (Set.range state) = ⊤
theorem isVFormBasis_iff (t : GenQOscillator.RepTuple q' (Module.End K M))
    (k₀ : (Module.End K M)ˣ) (ω μ : Kˣ) (S : Set Kˣ) (state : S → M) :
    IsVFormBasis t k₀ ω μ S state ↔
      (∀ s : S, IsVBasisState t k₀ ω μ s.1 (state s)) ∧
      Submodule.span K (Set.range state) = ⊤ := by rfl
end FieldVBasis31
end Section31

/-! ### Section 3.2: Properties of the $\mathbb{V}$-basis and Proposition 3.2 -/

section Section32
variable {R : Type*} [CommRing R] {q : Rˣ}
variable {A : Type*} [Ring A] [Algebra R A]
/-- The operator $\mathcal{G}^-(\mu, \xi) = \mu^{-1}\mathcal{E}^- - \xi \mathcal{K}_0$. -/
def opGMinus (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (μ ξ : Rˣ) : A :=
  ((μ⁻¹ : Rˣ) : R) • t.em - (ξ : R) • (k₀ : A)
theorem opGMinus_def (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (μ ξ : Rˣ) :
    opGMinus t k₀ μ ξ = ((μ⁻¹ : Rˣ) : R) • t.em - (ξ : R) • (k₀ : A) := by rfl
/-- The operator $\mathcal{G}^+(\mu, \xi) = \mu\mathcal{E}^+ + \xi \mathcal{K}_0$. -/
def opGPlus (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (μ ξ : Rˣ) : A :=
  (μ : R) • t.ep + (ξ : R) • (k₀ : A)
theorem opGPlus_def (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (μ ξ : Rˣ) :
    opGPlus t k₀ μ ξ = (μ : R) • t.ep + (ξ : R) • (k₀ : A) := by rfl
private theorem k0_mul_of_k (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (ω c : Rˣ) {x : A}
    (hk : t.k = (ω : R) • (k₀ : A)) (hx : t.k * x = (c : R) • (x * t.k)) :
    (k₀ : A) * x = (c : R) • (x * (k₀ : A)) := by
  have h1 : (ω : R) • ((k₀ : A) * x) = (ω : R) • ((c : R) • (x * (k₀ : A))) := by
    rw [← Algebra.smul_mul_assoc, ← hk, hx, hk, Algebra.mul_smul_comm, smul_comm]
  have hω : ((ω⁻¹ : Rˣ) : R) * (ω : R) = 1 := by exact_mod_cast ω.inv_mul
  simpa [smul_smul, hω] using congr_arg (((ω⁻¹ : Rˣ) : R) • ·) h1
private theorem k_mul_kp_eq_k0_sq (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (ω : Rˣ)
    (hk : t.k = (ω : R) • (k₀ : A)) (hkp : t.kp = ((ω⁻¹ : Rˣ) : R) • (k₀ : A)) :
    t.k * t.kp = (k₀ : A) * (k₀ : A) := by
  rw [hk, hkp, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    show (ω : R) * ((ω⁻¹ : Rˣ) : R) = 1 by exact_mod_cast ω.mul_inv, one_smul]
/-- Algebraic factorization identity for $\mathcal{G}^+(\mu, q^{-1}\xi)\mathcal{G}^-(\mu, \xi)$
(sharp form with $\mathcal{K}_0^2$). -/
theorem opGPlus_mul_opGMinus (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (ω μ ξ : Rˣ)
    (hk : t.k = (ω : R) • (k₀ : A)) (hkp : t.kp = ((ω⁻¹ : Rˣ) : R) • (k₀ : A)) :
    opGPlus t k₀ μ (q⁻¹ * ξ) * opGMinus t k₀ μ ξ =
      1 + ((q⁻¹ * ξ : Rˣ) : R) •
        ((k₀ : A) * (k₀ : A) * (opH t k₀ μ - ((ξ : R) + ((ξ⁻¹ : Rˣ) : R)) • (1 : A))) := by
  have hk_ep : t.ep * (k₀ : A) = ((q⁻¹ : Rˣ) : R) • ((k₀ : A) * t.ep) := by
    simpa [smul_smul, show ((q⁻¹ : Rˣ) : R) * (q : R) = 1 by exact_mod_cast q.inv_mul] using
      (congr_arg (((q⁻¹ : Rˣ) : R) • ·) (k0_mul_of_k t k₀ ω q hk t.k_ep)).symm
  have hξ : (ξ : R) * ((ξ⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast ξ.mul_inv
  rw [opGPlus_def, opGMinus_def, add_mul, mul_sub, mul_sub]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [show ((μ⁻¹ : Rˣ) : R) * (μ : R) = 1 by exact_mod_cast μ.inv_mul, one_smul, t.ep_em,
    k_mul_kp_eq_k0_sq t k₀ ω hk hkp, hk_ep, smul_smul, mul_sub,
    mul_assoc (k₀ : A) (k₀ : A) (opH t k₀ μ), k0_mul_opH, mul_sub]
  simp only [Algebra.mul_smul_comm, mul_one, smul_sub, smul_smul, Units.val_mul]
  rw [show ((q⁻¹ : Rˣ) : R) * (ξ : R) * ((ξ : R) + ((ξ⁻¹ : Rˣ) : R)) =
      (ξ : R) * (((q⁻¹ : Rˣ) : R) * (ξ : R)) + ((q⁻¹ : Rˣ) : R) by
      linear_combination ((q⁻¹ : Rˣ) : R) * hξ, add_smul,
    show (ξ : R) * (μ : R) * ((q⁻¹ : Rˣ) : R) = ((q⁻¹ : Rˣ) : R) * (ξ : R) * (μ : R) by ring,
    show ((μ⁻¹ : Rˣ) : R) * (((q⁻¹ : Rˣ) : R) * (ξ : R)) =
      ((q⁻¹ : Rˣ) : R) * (ξ : R) * ((μ⁻¹ : Rˣ) : R) by ring]; abel
/-- Algebraic factorization identity for $\mathcal{G}^-(\mu, q\xi)\mathcal{G}^+(\mu, \xi)$
(sharp form with $\mathcal{K}_0^2$). -/
theorem opGMinus_mul_opGPlus (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (ω μ ξ : Rˣ)
    (hk : t.k = (ω : R) • (k₀ : A)) (hkp : t.kp = ((ω⁻¹ : Rˣ) : R) • (k₀ : A)) :
    opGMinus t k₀ μ (q * ξ) * opGPlus t k₀ μ ξ =
      1 + ((q * ξ : Rˣ) : R) •
        ((k₀ : A) * (k₀ : A) * (opH t k₀ μ - ((ξ : R) + ((ξ⁻¹ : Rˣ) : R)) • (1 : A))) := by
  have hk_em : t.em * (k₀ : A) = (q : R) • ((k₀ : A) * t.em) := by
    simpa [smul_smul, show (q : R) * ((q⁻¹ : Rˣ) : R) = 1 by exact_mod_cast q.mul_inv] using
      (congr_arg ((q : R) • ·) (k0_mul_of_k t k₀ ω q⁻¹ hk t.k_em)).symm
  have hξ : (ξ : R) * ((ξ⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast ξ.mul_inv
  rw [opGMinus_def, opGPlus_def, sub_mul, mul_add, mul_add]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [show (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 by exact_mod_cast μ.mul_inv, one_smul, t.em_ep,
    k_mul_kp_eq_k0_sq t k₀ ω hk hkp, hk_em, smul_smul, mul_sub,
    mul_assoc (k₀ : A) (k₀ : A) (opH t k₀ μ), k0_mul_opH, mul_sub]
  simp only [Algebra.mul_smul_comm, mul_one, smul_sub, smul_smul, Units.val_mul]
  rw [show (q : R) * (ξ : R) * ((ξ : R) + ((ξ⁻¹ : Rˣ) : R)) =
      (ξ : R) * ((q : R) * (ξ : R)) + (q : R) by linear_combination (q : R) * hξ, add_smul,
    show (ξ : R) * ((μ⁻¹ : Rˣ) : R) * (q : R) = (q : R) * (ξ : R) * ((μ⁻¹ : Rˣ) : R) by ring,
    show (μ : R) * ((q : R) * (ξ : R)) = (q : R) * (ξ : R) * (μ : R) by ring]; abel
variable {M : Type*} [AddCommGroup M] [Module R M]
/-- Left equality in Proposition 3.2 (`Br`, first line). -/
theorem opGMinus_eq_opGPlus_inv (t : GenQOscillator.RepTuple q (Module.End R M))
    (k₀ : (Module.End R M)ˣ) (μ ξ : Rˣ) {v : M}
    (hv : opH t k₀ μ v = ((ξ : R) + ((ξ⁻¹ : Rˣ) : R)) • v) :
    opGMinus t k₀ μ ξ v = opGPlus t k₀ μ ξ⁻¹ v := by
  have hk0 : ((k₀ : Module.End R M) * opH t k₀ μ) v =
      ((ξ : R) + ((ξ⁻¹ : Rˣ) : R)) • (k₀ : Module.End R M) v := by
    change (k₀ : Module.End R M) (opH t k₀ μ v) = _; rw [hv, map_smul]
  rw [k0_mul_opH] at hk0
  simp only [opGMinus_def, opGPlus_def, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, add_smul] at hk0 ⊢
  rw [← sub_eq_zero] at hk0 ⊢; rw [← hk0]; abel
/-- Left equality in Proposition 3.2 (`Br`, second line). -/
theorem opGMinus_inv_eq_opGPlus (t : GenQOscillator.RepTuple q (Module.End R M))
    (k₀ : (Module.End R M)ˣ) (μ ξ : Rˣ) {v : M}
    (hv : opH t k₀ μ v = ((ξ : R) + ((ξ⁻¹ : Rˣ) : R)) • v) :
    opGMinus t k₀ μ ξ⁻¹ v = opGPlus t k₀ μ ξ v := by
  simpa using opGMinus_eq_opGPlus_inv t k₀ μ ξ⁻¹ (by simpa [add_comm] using hv)
/-- Inversion identity on eigenvectors:
$\mathcal{G}^+(\mu, q^{-1}\xi)\mathcal{G}^-(\mu, \xi)v = v$. -/
theorem opGPlus_opGMinus_apply (t : GenQOscillator.RepTuple q (Module.End R M))
    (k₀ : (Module.End R M)ˣ) (ω μ ξ : Rˣ)
    (hk : t.k = (ω : R) • (k₀ : Module.End R M))
    (hkp : t.kp = ((ω⁻¹ : Rˣ) : R) • (k₀ : Module.End R M)) {v : M}
    (hv : opH t k₀ μ v = ((ξ : R) + ((ξ⁻¹ : Rˣ) : R)) • v) :
    opGPlus t k₀ μ (q⁻¹ * ξ) (opGMinus t k₀ μ ξ v) = v := by
  simpa [mul_apply_eq_comp, hv] using
    congr_arg (fun f : Module.End R M => f v) (opGPlus_mul_opGMinus t k₀ ω μ ξ hk hkp)
/-- Inversion identity on eigenvectors:
$\mathcal{G}^-(\mu, q\xi)\mathcal{G}^+(\mu, \xi)v = v$. -/
theorem opGMinus_opGPlus_apply (t : GenQOscillator.RepTuple q (Module.End R M))
    (k₀ : (Module.End R M)ˣ) (ω μ ξ : Rˣ)
    (hk : t.k = (ω : R) • (k₀ : Module.End R M))
    (hkp : t.kp = ((ω⁻¹ : Rˣ) : R) • (k₀ : Module.End R M)) {v : M}
    (hv : opH t k₀ μ v = ((ξ : R) + ((ξ⁻¹ : Rˣ) : R)) • v) :
    opGMinus t k₀ μ (q * ξ) (opGPlus t k₀ μ ξ v) = v := by
  simpa [mul_apply_eq_comp, hv] using
    congr_arg (fun f : Module.End R M => f v) (opGMinus_mul_opGPlus t k₀ ω μ ξ hk hkp)
private theorem cancel_unit_k0_sq (k₀ : (Module.End R M)ˣ) (ξ : Rˣ) {x : M}
    (hx : (ξ : R) • ((k₀ : Module.End R M) ((k₀ : Module.End R M) x)) = 0) : x = 0 := by
  have hk_inv : ∀ y : M, ((k₀⁻¹ : (Module.End R M)ˣ) : Module.End R M)
      ((k₀ : Module.End R M) y) = y := fun y => by
    change (((k₀⁻¹ : (Module.End R M)ˣ) : Module.End R M) * (k₀ : Module.End R M)) y = y
    rw [Units.inv_mul]; rfl
  simpa [smul_smul, show ((ξ⁻¹ : Rˣ) : R) * (ξ : R) = 1 by exact_mod_cast ξ.inv_mul,
    one_smul, hk_inv] using
    congr_arg (fun z => ((k₀⁻¹ : (Module.End R M)ˣ) : Module.End R M)
      (((k₀⁻¹ : (Module.End R M)ˣ) : Module.End R M) (((ξ⁻¹ : Rˣ) : R) • z))) hx
private theorem eigen_of_factor {op : Module.End R M} (k₀ : (Module.End R M)ˣ)
    (ξ : Rˣ) (c : R) {w : M} (h : w = (1 + (ξ : R) • ((k₀ : Module.End R M) *
      (k₀ : Module.End R M) * (op - c • (1 : Module.End R M)))) w) : op w = c • w := by
  simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply] at h
  have hs := congr_arg (· - w) h.symm; rw [add_sub_cancel_left, sub_self] at hs
  exact sub_eq_zero.mp (by simpa using cancel_unit_k0_sq k₀ ξ hs)
/-- Eigenvector shift under $\mathcal{G}^-(\mu, \xi)$ (Proposition 3.2). -/
theorem opH_opGMinus_eigen (t : GenQOscillator.RepTuple q (Module.End R M))
    (k₀ : (Module.End R M)ˣ) (ω μ ξ : Rˣ)
    (hk : t.k = (ω : R) • (k₀ : Module.End R M))
    (hkp : t.kp = ((ω⁻¹ : Rˣ) : R) • (k₀ : Module.End R M)) {v : M}
    (hv : opH t k₀ μ v = ((ξ : R) + ((ξ⁻¹ : Rˣ) : R)) • v) :
    opH t k₀ μ (opGMinus t k₀ μ ξ v) =
      (((q⁻¹ * ξ : Rˣ) : R) + (((q⁻¹ * ξ)⁻¹ : Rˣ) : R)) • opGMinus t k₀ μ ξ v := by
  have h1 := congr_arg (fun x => opGMinus t k₀ μ ξ x) (opGPlus_opGMinus_apply t k₀ ω μ ξ hk hkp hv)
  have h2 := congr_arg (fun f : Module.End R M => f (opGMinus t k₀ μ ξ v))
    (opGMinus_mul_opGPlus t k₀ ω μ (q⁻¹ * ξ) hk hkp)
  rw [mul_inv_cancel_left, mul_apply_eq_comp, h1] at h2
  exact eigen_of_factor k₀ ξ _ h2
/-- Eigenvector shift under $\mathcal{G}^+(\mu, \xi)$ (Proposition 3.2). -/
theorem opH_opGPlus_eigen (t : GenQOscillator.RepTuple q (Module.End R M))
    (k₀ : (Module.End R M)ˣ) (ω μ ξ : Rˣ)
    (hk : t.k = (ω : R) • (k₀ : Module.End R M))
    (hkp : t.kp = ((ω⁻¹ : Rˣ) : R) • (k₀ : Module.End R M)) {v : M}
    (hv : opH t k₀ μ v = ((ξ : R) + ((ξ⁻¹ : Rˣ) : R)) • v) :
    opH t k₀ μ (opGPlus t k₀ μ ξ v) =
      (((q * ξ : Rˣ) : R) + (((q * ξ)⁻¹ : Rˣ) : R)) • opGPlus t k₀ μ ξ v := by
  have h1 := congr_arg (fun x => opGPlus t k₀ μ ξ x) (opGMinus_opGPlus_apply t k₀ ω μ ξ hk hkp hv)
  have h2 := congr_arg (fun f : Module.End R M => f (opGPlus t k₀ μ ξ v))
    (opGPlus_mul_opGMinus t k₀ ω μ (q * ξ) hk hkp)
  rw [inv_mul_cancel_left, mul_apply_eq_comp, h1] at h2
  exact eigen_of_factor k₀ ξ _ h2
section FieldVBasis
variable {K : Type*} [Field K] {q' : Kˣ} {N : Type*} [AddCommGroup N] [Module K N]
/-- Second line of Proposition 3.2 (`Br`) deduced from the first line. -/
theorem opGMinus_inv_of_opGMinus (t : GenQOscillator.RepTuple q' (Module.End K N))
    (k₀ : (Module.End K N)ˣ) (ω μ : Kˣ) (hk : t.k = (ω : K) • (k₀ : Module.End K N))
    (hkp : t.kp = ((ω⁻¹ : Kˣ) : K) • (k₀ : Module.End K N))
    (state : Kˣ → N) (Afn : Kˣ → K) (ξ : Kˣ)
    (hH_ξ : opH t k₀ μ (state ξ) = ((ξ : K) + ((ξ⁻¹ : Kˣ) : K)) • state ξ)
    (hH_qξ : opH t k₀ μ (state (q' * ξ)) =
      (((q' * ξ : Kˣ) : K) + (((q' * ξ)⁻¹ : Kˣ) : K)) • state (q' * ξ))
    (hG : opGMinus t k₀ μ (q' * ξ) (state (q' * ξ)) = Afn (q' * ξ) • state ξ)
    (hA : Afn (q' * ξ) ≠ 0) :
    opGMinus t k₀ μ ξ⁻¹ (state ξ) = (Afn (q' * ξ))⁻¹ • state (q' * ξ) ∧
    opGPlus t k₀ μ ξ (state ξ) = (Afn (q' * ξ))⁻¹ • state (q' * ξ) := by
  have h1 : Afn (q' * ξ) • opGPlus t k₀ μ ξ (state ξ) = state (q' * ξ) := by
    rw [← map_smul, ← hG]; simpa [inv_mul_cancel_left] using
      opGPlus_opGMinus_apply t k₀ ω μ (q' * ξ) hk hkp hH_qξ
  have hplus : opGPlus t k₀ μ ξ (state ξ) = (Afn (q' * ξ))⁻¹ • state (q' * ξ) := by
    simpa [smul_smul, inv_mul_cancel₀ hA] using congr_arg ((Afn (q' * ξ))⁻¹ • ·) h1
  exact ⟨(opGMinus_inv_eq_opGPlus t k₀ μ ξ hH_ξ).trans hplus, hplus⟩
/-- Explicit $\mathbb{V}$-form action of $\mathcal{K}_0$ (`X1`, line 1). -/
theorem vBasis_k0_apply (t : GenQOscillator.RepTuple q' (Module.End K N)) (k₀ : (Module.End K N)ˣ)
    (μ : Kˣ) (state : Kˣ → N) (Afn : Kˣ → K) (ξ : Kˣ)
    (hbr1 : opGMinus t k₀ μ ξ (state ξ) = Afn ξ • state (q'⁻¹ * ξ))
    (hbr2 : opGMinus t k₀ μ ξ⁻¹ (state ξ) = (Afn (q' * ξ))⁻¹ • state (q' * ξ))
    (hξ : qBracket (ξ : K) ≠ 0) :
    (k₀ : Module.End K N) (state ξ) =
      (qBracket (ξ : K))⁻¹ •
        ((Afn (q' * ξ))⁻¹ • state (q' * ξ) - Afn ξ • state (q'⁻¹ * ξ)) := by
  have hdiff : qBracket (ξ : K) • (k₀ : Module.End K N) (state ξ) =
      (Afn (q' * ξ))⁻¹ • state (q' * ξ) - Afn ξ • state (q'⁻¹ * ξ) := by
    rw [← hbr1, ← hbr2, opGMinus_def, opGMinus_def, qBracket_def]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Units.val_inv_eq_inv_val, sub_smul]; abel
  simpa [smul_smul, inv_mul_cancel₀ hξ] using congr_arg ((qBracket (ξ : K))⁻¹ • ·) hdiff
/-- Explicit $\mathbb{V}$-form action of $\mathcal{E}^+$ (`X1`, line 2). -/
theorem vBasis_ep_apply (t : GenQOscillator.RepTuple q' (Module.End K N)) (k₀ : (Module.End K N)ˣ)
    (μ : Kˣ) (state : Kˣ → N) (Afn : Kˣ → K) (ξ : Kˣ)
    (hbr1 : opGPlus t k₀ μ ξ⁻¹ (state ξ) = Afn ξ • state (q'⁻¹ * ξ))
    (hbr2 : opGPlus t k₀ μ ξ (state ξ) = (Afn (q' * ξ))⁻¹ • state (q' * ξ))
    (hξ : qBracket (ξ : K) ≠ 0) :
    t.ep (state ξ) =
      (((μ⁻¹ : Kˣ) : K) * (qBracket (ξ : K))⁻¹) •
        (((ξ : K) * Afn ξ) • state (q'⁻¹ * ξ) -
          ((ξ : K)⁻¹ * (Afn (q' * ξ))⁻¹) • state (q' * ξ)) := by
  have hcomb : ((μ : K) * qBracket (ξ : K)) • t.ep (state ξ) =
      ((ξ : K) * Afn ξ) • state (q'⁻¹ * ξ) - ((ξ : K)⁻¹ * (Afn (q' * ξ))⁻¹) • state (q' * ξ) := by
    have hs := congr_arg₂ (· - ·) (congr_arg ((ξ : K) • ·) hbr1) (congr_arg ((ξ : K)⁻¹ • ·) hbr2)
    simp only [opGPlus_def, LinearMap.add_apply, LinearMap.smul_apply, Units.val_inv_eq_inv_val,
      smul_add, smul_smul, mul_inv_cancel₀ ξ.ne_zero, inv_mul_cancel₀ ξ.ne_zero, one_smul] at hs
    rw [← hs, qBracket_def, mul_sub, sub_smul, mul_comm (μ : K) (ξ : K),
      mul_comm (μ : K) (ξ : K)⁻¹]; abel
  simpa [smul_smul, Units.val_inv_eq_inv_val,
    show (μ : K)⁻¹ * (qBracket (ξ : K))⁻¹ * ((μ : K) * qBracket (ξ : K)) = 1 by
      field_simp [μ.ne_zero, hξ]] using
    congr_arg ((((μ⁻¹ : Kˣ) : K) * (qBracket (ξ : K))⁻¹) • ·) hcomb
/-- Explicit $\mathbb{V}$-form action of $\mathcal{E}^-$ (`X1`, line 3). -/
theorem vBasis_em_apply (t : GenQOscillator.RepTuple q' (Module.End K N)) (k₀ : (Module.End K N)ˣ)
    (μ : Kˣ) (state : Kˣ → N) (Afn : Kˣ → K) (ξ : Kˣ)
    (hbr1 : opGMinus t k₀ μ ξ (state ξ) = Afn ξ • state (q'⁻¹ * ξ))
    (hbr2 : opGMinus t k₀ μ ξ⁻¹ (state ξ) = (Afn (q' * ξ))⁻¹ • state (q' * ξ))
    (hξ : qBracket (ξ : K) ≠ 0) :
    t.em (state ξ) =
      ((μ : K) * (qBracket (ξ : K))⁻¹) •
        (((ξ : K) * (Afn (q' * ξ))⁻¹) • state (q' * ξ) -
          ((ξ : K)⁻¹ * Afn ξ) • state (q'⁻¹ * ξ)) := by
  have hcomb : ((μ : K)⁻¹ * qBracket (ξ : K)) • t.em (state ξ) =
      ((ξ : K) * (Afn (q' * ξ))⁻¹) • state (q' * ξ) - ((ξ : K)⁻¹ * Afn ξ) • state (q'⁻¹ * ξ) := by
    have hs := congr_arg₂ (· - ·) (congr_arg ((ξ : K) • ·) hbr2) (congr_arg ((ξ : K)⁻¹ • ·) hbr1)
    simp only [opGMinus_def, LinearMap.sub_apply, LinearMap.smul_apply, Units.val_inv_eq_inv_val,
      smul_sub, smul_smul, mul_inv_cancel₀ ξ.ne_zero, inv_mul_cancel₀ ξ.ne_zero, one_smul] at hs
    rw [← hs, qBracket_def, mul_sub, sub_smul, mul_comm (μ : K)⁻¹ (ξ : K),
      mul_comm (μ : K)⁻¹ (ξ : K)⁻¹]; abel
  simpa [smul_smul, show (μ : K) * (qBracket (ξ : K))⁻¹ * ((μ : K)⁻¹ * qBracket (ξ : K)) = 1 by
      field_simp [μ.ne_zero, hξ]] using congr_arg (((μ : K) * (qBracket (ξ : K))⁻¹) • ·) hcomb
/-- $q$-Weyl commutation relation $\boldsymbol{u}\boldsymbol{v} = q\boldsymbol{v}\boldsymbol{u}$
on $\mathbb{V}$-basis states (`W2rep`). -/
theorem vBasis_weyl_comm (u v : Module.End K N) (state : Kˣ → N) (Afn : Kˣ → K) (ξ : Kˣ)
    (hu : ∀ ζ, u (state ζ) = (ζ : K) • state ζ)
    (hv : ∀ ζ, v (state ζ) = (Afn (q' * ζ))⁻¹ • state (q' * ζ)) :
    (u * v) (state ξ) = (q' : K) • ((v * u) (state ξ)) := by
  simp only [mul_apply_eq_comp, hv, map_smul, hu, smul_smul, Units.val_mul]; congr 1; ring
/-- Correspondence between $\mathbb{V}$-form (`X1`, `W2rep`) and the homomorphism (`Hom2`). -/
theorem vBasis_hom2_relations (t : GenQOscillator.RepTuple q' (Module.End K N))
    (k₀ : (Module.End K N)ˣ) (μ : Kˣ) (u u_inv v v_inv : Module.End K N)
    (state : Kˣ → N) (Afn : Kˣ → K) (ξ : Kˣ)
    (hu : ∀ ζ, u (state ζ) = (ζ : K) • state ζ)
    (hu_inv : ∀ ζ, u_inv (state ζ) = (ζ : K)⁻¹ • state ζ)
    (hv : ∀ ζ, v (state ζ) = (Afn (q' * ζ))⁻¹ • state (q' * ζ))
    (hv_inv : ∀ ζ, v_inv (state ζ) = Afn ζ • state (q'⁻¹ * ζ))
    (hH : opH t k₀ μ (state ξ) = ((ξ : K) + ((ξ⁻¹ : Kˣ) : K)) • state ξ)
    (hbr1 : opGMinus t k₀ μ ξ (state ξ) = Afn ξ • state (q'⁻¹ * ξ))
    (hbr2 : opGMinus t k₀ μ ξ⁻¹ (state ξ) = (Afn (q' * ξ))⁻¹ • state (q' * ξ))
    (hbr3 : opGPlus t k₀ μ ξ⁻¹ (state ξ) = Afn ξ • state (q'⁻¹ * ξ))
    (hbr4 : opGPlus t k₀ μ ξ (state ξ) = (Afn (q' * ξ))⁻¹ • state (q' * ξ)) :
    opH t k₀ μ (state ξ) = (u + u_inv) (state ξ) ∧
    (((μ⁻¹ : Kˣ) : K) • t.em - (k₀ : Module.End K N) * u) (state ξ) = v_inv (state ξ) ∧
    (((μ⁻¹ : Kˣ) : K) • t.em - (k₀ : Module.End K N) * u_inv) (state ξ) = v (state ξ) ∧
    ((k₀ : Module.End K N) * (u - u_inv)) (state ξ) = (v - v_inv) (state ξ) ∧
    (t.ep * (u - u_inv)) (state ξ) = (((μ⁻¹ : Kˣ) : K) • (v_inv * u - v * u_inv)) (state ξ) ∧
    (t.em * (u - u_inv)) (state ξ) = ((μ : K) • (v * u - v_inv * u_inv)) (state ξ) := by
  have h2 : (((μ⁻¹ : Kˣ) : K) • t.em - (k₀ : Module.End K N) * u) (state ξ) = v_inv (state ξ) := by
    rw [hv_inv, ← hbr1, opGMinus_def]; simp [hu, map_smul]
  have h3 : (((μ⁻¹ : Kˣ) : K) • t.em - (k₀ : Module.End K N) * u_inv) (state ξ) = v (state ξ) := by
    rw [hv, ← hbr2, opGMinus_def]; simp [hu_inv, map_smul]
  refine ⟨by simp [hH, hu, hu_inv, add_smul], h2, h3, ?_, ?_, ?_⟩
  · rw [LinearMap.sub_apply, ← h2, ← h3]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_sub]; abel
  · simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, hu, hu_inv,
      map_sub, map_smul, hv_inv, hv, ← hbr3, ← hbr4, opGPlus_def, LinearMap.add_apply,
      Units.val_inv_eq_inv_val, smul_add, smul_sub, smul_smul,
      mul_inv_cancel₀ ξ.ne_zero, inv_mul_cancel₀ ξ.ne_zero]
    rw [show (μ : K)⁻¹ * ((ξ : K) * (μ : K)) = (ξ : K) by field_simp [μ.ne_zero],
      show (μ : K)⁻¹ * ((ξ : K)⁻¹ * (μ : K)) = (ξ : K)⁻¹ by field_simp [μ.ne_zero]]; abel
  · simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, hu, hu_inv,
      map_sub, map_smul, hv, hv_inv, ← hbr1, ← hbr2, opGMinus_def, Units.val_inv_eq_inv_val,
      smul_sub, smul_smul, mul_inv_cancel₀ ξ.ne_zero, inv_mul_cancel₀ ξ.ne_zero]
    rw [show (μ : K) * ((ξ : K) * (μ : K)⁻¹) = (ξ : K) by field_simp [μ.ne_zero],
      show (μ : K) * ((ξ : K)⁻¹ * (μ : K)⁻¹) = (ξ : K)⁻¹ by field_simp [μ.ne_zero]]; abel
end FieldVBasis
end Section32

/-! ### Section 3.3: Co-product and $\mathbb{V}$-form (`X3`, `X01`, `X01-2`) -/

section Section33
variable {K : Type*} [Field K] {q : Kˣ}
variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
/-- The double state $|\!|\xi\rangle = |\omega_1; \omega/\omega_2, \xi\rangle \otimes
|\omega_2; \omega_1/\omega, \xi\rangle$ (`X00`, `X01`). -/
def doubleState (state₁ : Kˣ → M₁) (state₂ : Kˣ → M₂) (ξ : Kˣ) : M₁ ⊗[K] M₂ :=
  state₁ ξ ⊗ₜ[K] state₂ ξ
theorem doubleState_def (state₁ : Kˣ → M₁) (state₂ : Kˣ → M₂) (ξ : Kˣ) :
    doubleState state₁ state₂ ξ = state₁ ξ ⊗ₜ[K] state₂ ξ := by rfl
/-- Explicit $\mathbb{V}$-form action hypotheses (`X1`) on `state : Kˣ → M`. -/
structure VFormAction (t : GenQOscillator.RepTuple q (Module.End K M₁))
    (ω μ : Kˣ) (state : Kˣ → M₁) (Afn : Kˣ → K) : Prop where
  k_apply : ∀ ξ : Kˣ, qBracket (ξ : K) ≠ 0 →
    t.k (state ξ) = ((ω : K) * (qBracket (ξ : K))⁻¹) •
      ((Afn (q * ξ))⁻¹ • state (q * ξ) - Afn ξ • state (q⁻¹ * ξ))
  kp_apply : ∀ ξ : Kˣ, qBracket (ξ : K) ≠ 0 →
    t.kp (state ξ) = (((ω⁻¹ : Kˣ) : K) * (qBracket (ξ : K))⁻¹) •
      ((Afn (q * ξ))⁻¹ • state (q * ξ) - Afn ξ • state (q⁻¹ * ξ))
  ep_apply : ∀ ξ : Kˣ, qBracket (ξ : K) ≠ 0 →
    t.ep (state ξ) = (((μ⁻¹ : Kˣ) : K) * (qBracket (ξ : K))⁻¹) •
      (((ξ : K) * Afn ξ) • state (q⁻¹ * ξ) - ((ξ : K)⁻¹ * (Afn (q * ξ))⁻¹) • state (q * ξ))
  em_apply : ∀ ξ : Kˣ, qBracket (ξ : K) ≠ 0 →
    t.em (state ξ) = ((μ : K) * (qBracket (ξ : K))⁻¹) •
      (((ξ : K) * (Afn (q * ξ))⁻¹) • state (q * ξ) - ((ξ : K)⁻¹ * Afn ξ) • state (q⁻¹ * ξ))
private theorem smul_tmul_smul (a b : K) (x : M₁) (y : M₂) :
    (a • x) ⊗ₜ[K] (b • y) = (a * b) • (x ⊗ₜ[K] y) := by
  rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
private theorem qBracket_inv_cancel (c : K) (ξ : Kˣ) (hξ : qBracket (ξ : K) ≠ 0) :
    c * (qBracket (ξ : K))⁻¹ * (qBracket (ξ : K))⁻¹ * ((ξ : K) - (ξ : K)⁻¹) =
      c * (qBracket (ξ : K))⁻¹ := by rw [← qBracket_def]; field_simp [hξ]
private theorem units_d_mul (a b c : Kˣ) (d : K) (h : a * b = c) :
    (a : K) * d⁻¹ * ((b : K) * d⁻¹) = (c : K) * d⁻¹ * d⁻¹ := by rw [← h, Units.val_mul]; ring
private theorem tensor_cancel_add (s a b c₁ c₂ : K) (uP uM : M₁) (vP vM : M₂) :
    s • (((a * c₁) • uP - (b * c₂) • uM) ⊗ₜ[K] (c₁ • vP - c₂ • vM) +
      (c₁ • uP - c₂ • uM) ⊗ₜ[K] ((a * c₂) • vM - (b * c₁) • vP)) =
      (s * (a - b)) • (c₁ ^ 2 • (uP ⊗ₜ[K] vP) - c₂ ^ 2 • (uM ⊗ₜ[K] vM)) := by
  simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, smul_tmul_smul, smul_add, smul_sub,
    smul_smul]
  rw [show s * (c₁ * (a * c₂)) = s * (a * c₁ * c₂) by ring,
    show s * (c₂ * (b * c₁)) = s * (b * c₂ * c₁) by ring,
    show s * (a - b) * c₁ ^ 2 = s * (a * c₁ * c₁) - s * (c₁ * (b * c₁)) by ring,
    show s * (a - b) * c₂ ^ 2 = s * (c₂ * (a * c₂)) - s * (b * c₂ * c₂) by ring]
  simp only [sub_smul]; abel
private theorem tensor_cancel_add' (s a b c₁ c₂ : K) (uP uM : M₁) (vP vM : M₂) :
    s • ((c₁ • uP - c₂ • uM) ⊗ₜ[K] ((a * c₁) • vP - (b * c₂) • vM) +
      ((a * c₂) • uM - (b * c₁) • uP) ⊗ₜ[K] (c₁ • vP - c₂ • vM)) =
      (s * (a - b)) • (c₁ ^ 2 • (uP ⊗ₜ[K] vP) - c₂ ^ 2 • (uM ⊗ₜ[K] vM)) := by
  simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, smul_tmul_smul, smul_add, smul_sub,
    smul_smul]
  rw [show s * (b * c₁ * c₂) = s * (c₁ * (b * c₂)) by ring,
    show s * (a * c₂ * c₁) = s * (c₂ * (a * c₁)) by ring,
    show s * (a - b) * c₁ ^ 2 = s * (c₁ * (a * c₁)) - s * (b * c₁ * c₁) by ring,
    show s * (a - b) * c₂ ^ 2 = s * (a * c₂ * c₂) - s * (c₂ * (b * c₂)) by ring]
  simp only [sub_smul]; abel
private theorem tensor_cancel_sub (s a c₁ c₂ : K) (ha : a ≠ 0) (u₁ u₂ : M₁) (v₁ v₂ : M₂) :
    s • (((a * c₁) • u₁ - (a⁻¹ * c₂) • u₂) ⊗ₜ[K] ((a * c₁) • v₁ - (a⁻¹ * c₂) • v₂) -
      (c₂ • u₂ - c₁ • u₁) ⊗ₜ[K] (c₂ • v₂ - c₁ • v₁)) =
      (s * (a - a⁻¹)) • ((a * c₁ ^ 2) • (u₁ ⊗ₜ[K] v₁) - (a⁻¹ * c₂ ^ 2) • (u₂ ⊗ₜ[K] v₂)) := by
  simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, smul_tmul_smul, smul_sub, smul_smul]
  rw [show s * (a * c₁ * (a⁻¹ * c₂)) = s * (c₁ * c₂) by field_simp [ha],
    show s * (a⁻¹ * c₂ * (a * c₁)) = s * (c₂ * c₁) by field_simp [ha],
    show s * (a - a⁻¹) * (a * c₁ ^ 2) = s * (a * c₁ * (a * c₁)) - s * (c₁ * c₁) by field_simp [ha],
    show s * (a - a⁻¹) * (a⁻¹ * c₂ ^ 2) =
      s * (c₂ * c₂) - s * (a⁻¹ * c₂ * (a⁻¹ * c₂)) by field_simp [ha]]
  simp only [sub_smul]; abel
/-- Action of $\Delta(\mathcal{K})$ on $|\!|\xi\rangle$ (`X3`, line 1). -/
theorem doubleState_coprodK (t₁ : GenQOscillator.RepTuple q (Module.End K M₁))
    (t₂ : GenQOscillator.RepTuple q (Module.End K M₂))
    (ω₁ ω₂ ω : Kˣ) (state₁ : Kˣ → M₁) (state₂ : Kˣ → M₂) (Afn : Kˣ → K)
    (h₁ : VFormAction t₁ ω₁ (ω * ω₂⁻¹) state₁ Afn) (h₂ : VFormAction t₂ ω₂ (ω₁ * ω⁻¹) state₂ Afn)
    (ξ : Kˣ) (hξ : qBracket (ξ : K) ≠ 0) :
    (TensorProduct.map t₁.em t₂.k + TensorProduct.map t₁.k t₂.ep) (doubleState state₁ state₂ ξ) =
      ((ω : K) * (qBracket (ξ : K))⁻¹) •
        (((Afn (q * ξ))⁻¹ ^ 2) • doubleState state₁ state₂ (q * ξ) -
          (Afn ξ ^ 2) • doubleState state₁ state₂ (q⁻¹ * ξ)) := by
  simp only [doubleState_def, LinearMap.add_apply, TensorProduct.map_tmul]
  rw [h₁.em_apply ξ hξ, h₂.k_apply ξ hξ, h₁.k_apply ξ hξ, h₂.ep_apply ξ hξ, smul_tmul_smul,
    smul_tmul_smul, units_d_mul _ _ ω _ (by simp), units_d_mul _ _ ω _ (by simp), ← smul_add,
    tensor_cancel_add, qBracket_inv_cancel _ ξ hξ]
/-- Action of $\Delta(\mathcal{K}')$ on $|\!|\xi\rangle$ (`X3`, line 2). -/
theorem doubleState_coprodKp (t₁ : GenQOscillator.RepTuple q (Module.End K M₁))
    (t₂ : GenQOscillator.RepTuple q (Module.End K M₂))
    (ω₁ ω₂ ω : Kˣ) (state₁ : Kˣ → M₁) (state₂ : Kˣ → M₂) (Afn : Kˣ → K)
    (h₁ : VFormAction t₁ ω₁ (ω * ω₂⁻¹) state₁ Afn) (h₂ : VFormAction t₂ ω₂ (ω₁ * ω⁻¹) state₂ Afn)
    (ξ : Kˣ) (hξ : qBracket (ξ : K) ≠ 0) :
    (TensorProduct.map t₁.kp t₂.em + TensorProduct.map t₁.ep t₂.kp) (doubleState state₁ state₂ ξ) =
      (((ω⁻¹ : Kˣ) : K) * (qBracket (ξ : K))⁻¹) •
        (((Afn (q * ξ))⁻¹ ^ 2) • doubleState state₁ state₂ (q * ξ) -
          (Afn ξ ^ 2) • doubleState state₁ state₂ (q⁻¹ * ξ)) := by
  simp only [doubleState_def, LinearMap.add_apply, TensorProduct.map_tmul]
  rw [h₁.kp_apply ξ hξ, h₂.em_apply ξ hξ, h₁.ep_apply ξ hξ, h₂.kp_apply ξ hξ, smul_tmul_smul,
    smul_tmul_smul, units_d_mul _ _ ω⁻¹ _ (by simp), units_d_mul _ _ ω⁻¹ _ (by simp), ← smul_add,
    tensor_cancel_add', qBracket_inv_cancel _ ξ hξ]
/-- Action of $\Delta(\mathcal{E}^+)$ on $|\!|\xi\rangle$ (`X3`, line 3). -/
theorem doubleState_coprodEp (t₁ : GenQOscillator.RepTuple q (Module.End K M₁))
    (t₂ : GenQOscillator.RepTuple q (Module.End K M₂))
    (ω₁ ω₂ ω : Kˣ) (state₁ : Kˣ → M₁) (state₂ : Kˣ → M₂) (Afn : Kˣ → K)
    (h₁ : VFormAction t₁ ω₁ (ω * ω₂⁻¹) state₁ Afn) (h₂ : VFormAction t₂ ω₂ (ω₁ * ω⁻¹) state₂ Afn)
    (ξ : Kˣ) (hξ : qBracket (ξ : K) ≠ 0) :
    (TensorProduct.map t₁.ep t₂.ep - TensorProduct.map t₁.kp t₂.k) (doubleState state₁ state₂ ξ) =
      ((((ω₁ * ω₂⁻¹)⁻¹ : Kˣ) : K) * (qBracket (ξ : K))⁻¹) •
        (((ξ : K) * (Afn ξ ^ 2)) • doubleState state₁ state₂ (q⁻¹ * ξ) -
          ((ξ : K)⁻¹ * ((Afn (q * ξ))⁻¹ ^ 2)) • doubleState state₁ state₂ (q * ξ)) := by
  simp only [doubleState_def, LinearMap.sub_apply, TensorProduct.map_tmul]
  rw [h₁.ep_apply ξ hξ, h₂.ep_apply ξ hξ, h₁.kp_apply ξ hξ, h₂.k_apply ξ hξ, smul_tmul_smul,
    smul_tmul_smul, units_d_mul _ _ (ω₁ * ω₂⁻¹)⁻¹ _ (by ext; simp),
    units_d_mul _ _ (ω₁ * ω₂⁻¹)⁻¹ _ (by ext; simp; ring), ← smul_sub,
    tensor_cancel_sub _ _ _ _ ξ.ne_zero, qBracket_inv_cancel _ ξ hξ]
/-- Action of $\Delta(\mathcal{E}^-)$ on $|\!|\xi\rangle$ (`X3`, line 4). -/
theorem doubleState_coprodEm (t₁ : GenQOscillator.RepTuple q (Module.End K M₁))
    (t₂ : GenQOscillator.RepTuple q (Module.End K M₂))
    (ω₁ ω₂ ω : Kˣ) (state₁ : Kˣ → M₁) (state₂ : Kˣ → M₂) (Afn : Kˣ → K)
    (h₁ : VFormAction t₁ ω₁ (ω * ω₂⁻¹) state₁ Afn) (h₂ : VFormAction t₂ ω₂ (ω₁ * ω⁻¹) state₂ Afn)
    (ξ : Kˣ) (hξ : qBracket (ξ : K) ≠ 0) :
    (TensorProduct.map t₁.em t₂.em - TensorProduct.map t₁.k t₂.kp) (doubleState state₁ state₂ ξ) =
      (((ω₁ * ω₂⁻¹ : Kˣ) : K) * (qBracket (ξ : K))⁻¹) •
        (((ξ : K) * ((Afn (q * ξ))⁻¹ ^ 2)) • doubleState state₁ state₂ (q * ξ) -
          ((ξ : K)⁻¹ * (Afn ξ ^ 2)) • doubleState state₁ state₂ (q⁻¹ * ξ)) := by
  simp only [doubleState_def, LinearMap.sub_apply, TensorProduct.map_tmul]
  rw [h₁.em_apply ξ hξ, h₂.em_apply ξ hξ, h₁.k_apply ξ hξ, h₂.kp_apply ξ hξ, smul_tmul_smul,
    smul_tmul_smul, units_d_mul _ _ (ω₁ * ω₂⁻¹) _ (by ext; simp; field_simp),
    units_d_mul _ _ (ω₁ * ω₂⁻¹) _ rfl, ← smul_sub]
  conv_lhs =>
    arg 2; arg 2
    rw [← neg_sub (Afn ξ • state₁ _), ← neg_sub (Afn ξ • state₂ _),
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
  rw [tensor_cancel_sub _ _ _ _ ξ.ne_zero, qBracket_inv_cancel _ ξ hξ]
/-- Clebsch–Gordan projection intertwining relation (`X01-2`) for $A(\xi) = 1$. -/
theorem cgProj_intertwines_on_state {M : Type*} [AddCommGroup M] [Module K M]
    (t : GenQOscillator.RepTuple q (Module.End K M))
    (t₁ : GenQOscillator.RepTuple q (Module.End K M₁))
    (t₂ : GenQOscillator.RepTuple q (Module.End K M₂))
    (ω₁ ω₂ ω : Kˣ) (state : Kˣ → M) (state₁ : Kˣ → M₁) (state₂ : Kˣ → M₂)
    (cgProj : M →ₗ[K] M₁ ⊗[K] M₂) (hcg : ∀ ζ, cgProj (state ζ) = doubleState state₁ state₂ ζ)
    (h : VFormAction t ω (ω₁ * ω₂⁻¹) state (fun _ => 1))
    (h₁ : VFormAction t₁ ω₁ (ω * ω₂⁻¹) state₁ (fun _ => 1))
    (h₂ : VFormAction t₂ ω₂ (ω₁ * ω⁻¹) state₂ (fun _ => 1))
    (ξ : Kˣ) (hξ : qBracket (ξ : K) ≠ 0) :
    (TensorProduct.map t₁.em t₂.k + TensorProduct.map t₁.k t₂.ep) (cgProj (state ξ)) =
      cgProj (t.k (state ξ)) ∧
    (TensorProduct.map t₁.kp t₂.em + TensorProduct.map t₁.ep t₂.kp) (cgProj (state ξ)) =
      cgProj (t.kp (state ξ)) ∧
    (TensorProduct.map t₁.ep t₂.ep - TensorProduct.map t₁.kp t₂.k) (cgProj (state ξ)) =
      cgProj (t.ep (state ξ)) ∧
    (TensorProduct.map t₁.em t₂.em - TensorProduct.map t₁.k t₂.kp) (cgProj (state ξ)) =
      cgProj (t.em (state ξ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcg, doubleState_coprodK _ _ _ _ _ _ _ _ h₁ h₂ _ hξ, h.k_apply ξ hξ]; simp [hcg]
  · rw [hcg, doubleState_coprodKp _ _ _ _ _ _ _ _ h₁ h₂ _ hξ, h.kp_apply ξ hξ]; simp [hcg]
  · rw [hcg, doubleState_coprodEp _ _ _ _ _ _ _ _ h₁ h₂ _ hξ, h.ep_apply ξ hξ]; simp [hcg]
  · rw [hcg, doubleState_coprodEm _ _ _ _ _ _ _ _ h₁ h₂ _ hξ, h.em_apply ξ hξ]; simp [hcg]
end Section33

/-! ### Section 3.4: Dual basis for $\mathbb{V}$-form (`X4`, `X5`, `S1`, `X1-2`, `qmu`, `X02-2`) -/

section Section34
section DualAlg
variable {R : Type*} [CommRing R] {q : Rˣ}
variable {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
/-- Dual operator $\mathcal{H}'(\mu) =
(\mu^{-1}\mathcal{E}^- - \mu\mathcal{E}^+)\mathcal{K}_0^{-1}$. -/
def opHPrime (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (μ : Rˣ) : A :=
  (((μ⁻¹ : Rˣ) : R) • t.em - (μ : R) • t.ep) * (k₀⁻¹ : Aˣ)
theorem opHPrime_def (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (μ : Rˣ) :
    opHPrime t k₀ μ = (((μ⁻¹ : Rˣ) : R) • t.em - (μ : R) • t.ep) * (k₀⁻¹ : Aˣ) := by rfl
/-- Conjugation and spectral-shift identity $\mathcal{H}'(\mu) = \mathcal{K}_0\mathcal{H}(\mu)
\mathcal{K}_0^{-1} = \mathcal{H}(q\mu)$. -/
theorem opHPrime_eq_conj_and_shift (t : GenQOscillator.RepTuple q A) (k₀ : Aˣ) (ω μ : Rˣ)
    (hk : t.k = (ω : R) • (k₀ : A)) :
    opHPrime t k₀ μ = (k₀ : A) * opH t k₀ μ * (k₀⁻¹ : Aˣ) ∧
    opHPrime t k₀ μ = opH t k₀ (q * μ) := by
  refine ⟨by rw [opHPrime_def, k0_mul_opH], ?_⟩
  have h1p := unit_inv_mul_comm_smul (u := (k₀ : A)) (u_inv := (k₀⁻¹ : Aˣ))
    (by exact_mod_cast k₀.mul_inv) (by exact_mod_cast k₀.inv_mul) (k0_mul_of_k t k₀ ω q hk t.k_ep)
  have h1m := unit_inv_mul_comm_smul (u := (k₀ : A)) (u_inv := (k₀⁻¹ : Aˣ))
    (by exact_mod_cast k₀.mul_inv) (by exact_mod_cast k₀.inv_mul)
    (k0_mul_of_k t k₀ ω q⁻¹ hk t.k_em)
  have hep : t.ep * (k₀⁻¹ : Aˣ) = (q : R) • ((k₀⁻¹ : Aˣ) * t.ep) := by
    simpa [smul_smul, show (q : R) * ((q⁻¹ : Rˣ) : R) = 1 by exact_mod_cast q.mul_inv] using
      (congr_arg ((q : R) • ·) h1p).symm
  have hem : t.em * (k₀⁻¹ : Aˣ) = ((q⁻¹ : Rˣ) : R) • ((k₀⁻¹ : Aˣ) * t.em) := by
    simpa [smul_smul, show ((q⁻¹ : Rˣ) : R) * (q : R) = 1 by exact_mod_cast q.inv_mul] using
      (congr_arg (((q⁻¹ : Rˣ) : R) • ·) h1m).symm
  rw [opHPrime_def, opH_def, sub_mul, mul_sub]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hep, hem, smul_smul,
    mul_inv_rev, Units.val_mul]
  rw [mul_comm ((μ⁻¹ : Rˣ) : R) ((q⁻¹ : Rˣ) : R), mul_comm (μ : R) (q : R)]
/-- Right-factored co-product identity with $\mathcal{H}'$. -/
theorem coprodK_sub_coprodKp_eq_opHPrime
    (t₁ : GenQOscillator.RepTuple q A) (t₂ : GenQOscillator.RepTuple q B)
    (k₀₁ : Aˣ) (k₀₂ : Bˣ) (ω₁ ω₂ ω : Rˣ)
    (hk₁ : t₁.k = (ω₁ : R) • (k₀₁ : A)) (hkp₁ : t₁.kp = ((ω₁⁻¹ : Rˣ) : R) • (k₀₁ : A))
    (hk₂ : t₂.k = (ω₂ : R) • (k₀₂ : B)) (hkp₂ : t₂.kp = ((ω₂⁻¹ : Rˣ) : R) • (k₀₂ : B)) :
    ((ω⁻¹ : Rˣ) : R) • coprodK t₁ t₂ - (ω : R) • coprodKp t₁ t₂ =
      (opHPrime t₁ k₀₁ (ω * ω₂⁻¹) ⊗ₜ[R] (1 : B) -
        (1 : A) ⊗ₜ[R] opHPrime t₂ k₀₂ (ω₁ * ω⁻¹)) * ((k₀₁ : A) ⊗ₜ[R] (k₀₂ : B)) := by
  rw [coprodK_def, coprodKp_def, hk₁, hkp₁, hk₂, hkp₂, sub_mul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul,
    opHPrime_def, opHPrime_def, mul_assoc, mul_assoc, Units.inv_mul, Units.inv_mul, mul_one,
    mul_one]
  simp only [mul_inv_rev, inv_inv, Units.val_mul, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul]
  rw [mul_comm (ω₂ : R) ((ω⁻¹ : Rˣ) : R), mul_comm (ω₁ : R) ((ω⁻¹ : Rˣ) : R)]; abel
end DualAlg
variable {K : Type*} [Field K] {q : Kˣ}
variable {M M₁ M₂ : Type*} [AddCommGroup M] [Module K M]
variable [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
/-- Dual $\mathbb{V}$-form action (`X1-2`) on co-states `costate : Kˣ → (M →ₗ[K] K)`. -/
structure DualVFormAction (t : GenQOscillator.RepTuple q (Module.End K M))
    (ω μ : Kˣ) (costate : Kˣ → (M →ₗ[K] K)) (Bfn : Kˣ → K) : Prop where
  k_apply : ∀ ξ : Kˣ, qBracket (ξ : K) ≠ 0 → ∀ x : M,
    costate ξ (t.k x) = ((ω : K) * (qBracket (ξ : K))⁻¹) *
      ((Bfn ξ)⁻¹ * costate (q⁻¹ * ξ) x - Bfn (q * ξ) * costate (q * ξ) x)
  kp_apply : ∀ ξ : Kˣ, qBracket (ξ : K) ≠ 0 → ∀ x : M,
    costate ξ (t.kp x) = (((ω⁻¹ : Kˣ) : K) * (qBracket (ξ : K))⁻¹) *
      ((Bfn ξ)⁻¹ * costate (q⁻¹ * ξ) x - Bfn (q * ξ) * costate (q * ξ) x)
  ep_apply : ∀ ξ : Kˣ, qBracket (ξ : K) ≠ 0 → ∀ x : M,
    costate ξ (t.ep x) = (((q : K) * (μ : K)⁻¹) * (qBracket (ξ : K))⁻¹) *
      (Bfn (q * ξ) * (ξ : K) * costate (q * ξ) x -
        (Bfn ξ)⁻¹ * (ξ : K)⁻¹ * costate (q⁻¹ * ξ) x)
  em_apply : ∀ ξ : Kˣ, qBracket (ξ : K) ≠ 0 → ∀ x : M,
    costate ξ (t.em x) = (((μ : K) * (q : K)⁻¹) * (qBracket (ξ : K))⁻¹) *
      ((Bfn ξ)⁻¹ * (ξ : K) * costate (q⁻¹ * ξ) x -
        Bfn (q * ξ) * (ξ : K)⁻¹ * costate (q * ξ) x)
/-- Derivation of the dual action (`X1-2`) on biorthogonal co-states satisfying (`X5`), (`S1`). -/
theorem dual_vFormAction_on_state (t : GenQOscillator.RepTuple q (Module.End K M)) (ω μ : Kˣ)
    (state : Kˣ → M) (costate : Kˣ → (M →ₗ[K] K)) (Afn Bfn Sfn : Kˣ → K)
    (hact : VFormAction t ω μ state Afn)
    (hpair_eq : ∀ ξ, costate ξ (state ξ) = (Sfn ξ)⁻¹)
    (hpair_ne : ∀ ξ ξ', ξ' ≠ ξ → costate ξ (state ξ') = 0)
    (hS : ∀ ξ, Sfn (q⁻¹ * ξ) =
      (qBracket ((q⁻¹ * ξ : Kˣ) : K) / qBracket (ξ : K)) * (Afn ξ / Bfn ξ) * Sfn ξ)
    (ξ ξ' : Kˣ) (hξ : qBracket (ξ : K) ≠ 0) (hξ' : qBracket (ξ' : K) ≠ 0)
    (hξp : qBracket ((q * ξ : Kˣ) : K) ≠ 0)
    (hA : Afn ξ ≠ 0) (hAp : Afn (q * ξ) ≠ 0) (hB : Bfn ξ ≠ 0) (hBp : Bfn (q * ξ) ≠ 0)
    (hS0 : Sfn ξ ≠ 0) (hSp : Sfn (q * ξ) ≠ 0) :
    costate ξ (t.k (state ξ')) = ((ω : K) * (qBracket (ξ : K))⁻¹) *
      ((Bfn ξ)⁻¹ * costate (q⁻¹ * ξ) (state ξ') - Bfn (q * ξ) * costate (q * ξ) (state ξ')) ∧
    costate ξ (t.kp (state ξ')) = (((ω⁻¹ : Kˣ) : K) * (qBracket (ξ : K))⁻¹) *
      ((Bfn ξ)⁻¹ * costate (q⁻¹ * ξ) (state ξ') - Bfn (q * ξ) * costate (q * ξ) (state ξ')) ∧
    costate ξ (t.ep (state ξ')) = (((q : K) * (μ : K)⁻¹) * (qBracket (ξ : K))⁻¹) *
      (Bfn (q * ξ) * (ξ : K) * costate (q * ξ) (state ξ') -
        (Bfn ξ)⁻¹ * (ξ : K)⁻¹ * costate (q⁻¹ * ξ) (state ξ')) ∧
    costate ξ (t.em (state ξ')) = (((μ : K) * (q : K)⁻¹) * (qBracket (ξ : K))⁻¹) *
      ((Bfn ξ)⁻¹ * (ξ : K) * costate (q⁻¹ * ξ) (state ξ') -
        Bfn (q * ξ) * (ξ : K)⁻¹ * costate (q * ξ) (state ξ')) := by
  have hrM : (qBracket ((q : K)⁻¹ * (ξ : K)))⁻¹ * (Afn ξ)⁻¹ * (Sfn ξ)⁻¹ =
      (qBracket (ξ : K))⁻¹ * (Bfn ξ)⁻¹ * (Sfn (q⁻¹ * ξ))⁻¹ := by
    have h := hS ξ; simp only [Units.val_mul, Units.val_inv_eq_inv_val] at h
    rw [h]; field_simp [hξ, hA, hB, hS0]
  have hrP : (qBracket ((q : K) * (ξ : K)))⁻¹ * Afn (q * ξ) * (Sfn ξ)⁻¹ =
      (qBracket (ξ : K))⁻¹ * Bfn (q * ξ) * (Sfn (q * ξ))⁻¹ := by
    have hS' := hS (q * ξ); rw [inv_mul_cancel_left] at hS'
    simp only [Units.val_mul] at hS' hξp; rw [hS']; field_simp [hξ, hξp, hAp, hBp, hSp]
  have hp : ∀ (r : Kˣ) (f : Kˣ → K) (c : K), f (r⁻¹ * ξ) * (Sfn ξ)⁻¹ = c * (Sfn (r⁻¹ * ξ))⁻¹ →
      f ξ' * costate ξ (state (r * ξ')) = c * costate (r⁻¹ * ξ) (state ξ') := by
    intro r f c h; by_cases hq : ξ' = r⁻¹ * ξ
    · subst hq; rw [mul_inv_cancel_left, hpair_eq, hpair_eq]; exact h
    · rw [hpair_ne _ _ (fun e => hq (by rw [← e, inv_mul_cancel_left])), hpair_ne _ _ hq]; ring
  have hM (g : Kˣ → K) (c : K) (hg : g (q⁻¹ * ξ) = c) :
      (qBracket (ξ' : K))⁻¹ * (g ξ' * (Afn (q * ξ'))⁻¹) * costate ξ (state (q * ξ')) =
        c * (qBracket (ξ : K))⁻¹ * (Bfn ξ)⁻¹ * costate (q⁻¹ * ξ) (state ξ') :=
    hp q (fun ζ => (qBracket (ζ : K))⁻¹ * (g ζ * (Afn (q * ζ))⁻¹)) _ (by
      rw [hg, mul_inv_cancel_left, Units.val_mul, Units.val_inv_eq_inv_val]
      linear_combination c * hrM)
  have hP (g : Kˣ → K) (c : K) (hg : g (q * ξ) = c) :
      (qBracket (ξ' : K))⁻¹ * (g ξ' * Afn ξ') * costate ξ (state (q⁻¹ * ξ')) =
        c * (qBracket (ξ : K))⁻¹ * Bfn (q * ξ) * costate (q * ξ) (state ξ') := by
    simpa [inv_inv] using hp q⁻¹ (fun ζ => (qBracket (ζ : K))⁻¹ * (g ζ * Afn ζ)) _ (by
      simp only [inv_inv, hg, Units.val_mul]; linear_combination c * hrP)
  have h1 := hM (fun _ => 1) 1 rfl; have h2 := hP (fun _ => 1) 1 rfl
  have h3 := hM (fun ζ => (ζ : K)⁻¹) ((q : K) * (ξ : K)⁻¹) (by simp [mul_comm])
  have h4 := hP (fun ζ => (ζ : K)) ((q : K) * (ξ : K)) (by simp)
  have h5 := hM (fun ζ => (ζ : K)) ((q : K)⁻¹ * (ξ : K)) (by simp)
  have h6 := hP (fun ζ => (ζ : K)⁻¹) ((q : K)⁻¹ * (ξ : K)⁻¹) (by simp [mul_comm])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hact.k_apply ξ' hξ', map_smul, map_sub, map_smul, map_smul]; simp only [smul_eq_mul]
    linear_combination (ω : K) * h1 - (ω : K) * h2
  · rw [hact.kp_apply ξ' hξ', map_smul, map_sub, map_smul, map_smul]; simp only [smul_eq_mul]
    linear_combination ((ω⁻¹ : Kˣ) : K) * h1 - ((ω⁻¹ : Kˣ) : K) * h2
  · rw [hact.ep_apply ξ' hξ', map_smul, map_sub, map_smul, map_smul]
    simp only [smul_eq_mul, Units.val_inv_eq_inv_val]
    linear_combination (μ : K)⁻¹ * h4 - (μ : K)⁻¹ * h3
  · rw [hact.em_apply ξ' hξ', map_smul, map_sub, map_smul, map_smul]; simp only [smul_eq_mul]
    linear_combination (μ : K) * h5 - (μ : K) * h6
/-- Tensor product of two linear functionals $f_1 \otimes f_2 : M_1 \otimes_K M_2 \to K$. -/
def dualTensor (f₁ : M₁ →ₗ[K] K) (f₂ : M₂ →ₗ[K] K) : M₁ ⊗[K] M₂ →ₗ[K] K :=
  (TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map f₁ f₂
@[simp] theorem dualTensor_tmul (f₁ : M₁ →ₗ[K] K) (f₂ : M₂ →ₗ[K] K) (x : M₁) (y : M₂) :
    dualTensor f₁ f₂ (x ⊗ₜ[K] y) = f₁ x * f₂ y := by simp [dualTensor]
/-- Dual Clebsch–Gordan co-product intertwining (`X02`, `X02-2`). -/
theorem dual_cgProj_intertwines (t : GenQOscillator.RepTuple q (Module.End K M))
    (t₁ : GenQOscillator.RepTuple q (Module.End K M₁))
    (t₂ : GenQOscillator.RepTuple q (Module.End K M₂))
    (ω₁ ω₂ ω : Kˣ) (costate : Kˣ → (M →ₗ[K] K))
    (costate₁ : Kˣ → (M₁ →ₗ[K] K)) (costate₂ : Kˣ → (M₂ →ₗ[K] K))
    (cgDual : M₁ ⊗[K] M₂ →ₗ[K] M)
    (hcg : ∀ ζ w, costate ζ (cgDual w) = dualTensor (costate₁ ζ) (costate₂ ζ) w)
    (h : DualVFormAction t ω (q * (ω₁ * ω₂⁻¹)) costate (fun _ => 1))
    (h₁ : DualVFormAction t₁ ω₁ (q * (ω * ω₂⁻¹)) costate₁ (fun _ => 1))
    (h₂ : DualVFormAction t₂ ω₂ (q * (ω₁ * ω⁻¹)) costate₂ (fun _ => 1))
    (ξ : Kˣ) (hξ : qBracket (ξ : K) ≠ 0) (x : M₁) (y : M₂) :
    costate ξ (cgDual ((TensorProduct.map t₁.em t₂.k +
        TensorProduct.map t₁.k t₂.ep) (x ⊗ₜ[K] y))) = costate ξ (t.k (cgDual (x ⊗ₜ[K] y))) ∧
    costate ξ (cgDual ((TensorProduct.map t₁.kp t₂.em +
        TensorProduct.map t₁.ep t₂.kp) (x ⊗ₜ[K] y))) = costate ξ (t.kp (cgDual (x ⊗ₜ[K] y))) ∧
    costate ξ (cgDual ((TensorProduct.map t₁.ep t₂.ep -
        TensorProduct.map t₁.kp t₂.k) (x ⊗ₜ[K] y))) = costate ξ (t.ep (cgDual (x ⊗ₜ[K] y))) ∧
    costate ξ (cgDual ((TensorProduct.map t₁.em t₂.em -
        TensorProduct.map t₁.k t₂.kp) (x ⊗ₜ[K] y))) = costate ξ (t.em (cgDual (x ⊗ₜ[K] y))) := by
  have hd : qBracket (ξ : K) = (ξ : K) - (ξ : K)⁻¹ := qBracket_def _
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [LinearMap.add_apply, LinearMap.sub_apply, TensorProduct.map_tmul, hcg, map_add,
      map_sub, dualTensor_tmul, h₁.k_apply ξ hξ, h₁.kp_apply ξ hξ, h₁.ep_apply ξ hξ,
      h₁.em_apply ξ hξ, h₂.k_apply ξ hξ, h₂.kp_apply ξ hξ, h₂.ep_apply ξ hξ, h₂.em_apply ξ hξ,
      h.k_apply ξ hξ, h.kp_apply ξ hξ, h.ep_apply ξ hξ, h.em_apply ξ hξ,
      Units.val_mul, Units.val_inv_eq_inv_val] <;>
    (field_simp [hξ, q.ne_zero, ω₁.ne_zero, ω₂.ne_zero, ω.ne_zero, ξ.ne_zero];
      rw [hd]; field_simp [ξ.ne_zero]; ring)
end Section34

/-! ### Sections 3.6–3.7: Intertwiners $\hat{V}_{\mu,\mu'}$ and $\hat{\overline{V}}_z$ -/

section Sections36_37
variable {K : Type*} [Field K]
/-- Matrix-element intertwining relations `Vpi2` on a $q$-lattice $\xi_{m+1} = q \xi_m$. -/
structure VIntertwines (q μ μ' : Kˣ) (ξ : ℤ → Kˣ) (Afn Bfn : ℤ → K)
    (V : ℤ → ℤ → K) : Prop where
  k0 : ∀ m n : ℤ,
    (qBracket (ξ m : K))⁻¹ * ((Bfn m)⁻¹ * V (m - 1) n - Bfn (m + 1) * V (m + 1) n) =
      (qBracket (ξ n : K))⁻¹ * ((Afn (n + 1))⁻¹ * V m (n + 1) - Afn n * V m (n - 1))
  ep : ∀ m n : ℤ,
    ((q : K) * (μ : K)⁻¹) * (qBracket (ξ m : K))⁻¹ *
        (Bfn (m + 1) * (ξ m : K) * V (m + 1) n - (Bfn m)⁻¹ * (ξ m : K)⁻¹ * V (m - 1) n) =
      (μ' : K)⁻¹ * (qBracket (ξ n : K))⁻¹ *
        ((ξ n : K) * Afn n * V m (n - 1) - (ξ n : K)⁻¹ * (Afn (n + 1))⁻¹ * V m (n + 1))
  em : ∀ m n : ℤ,
    ((μ : K) * (q : K)⁻¹) * (qBracket (ξ m : K))⁻¹ *
        ((Bfn m)⁻¹ * (ξ m : K) * V (m - 1) n - Bfn (m + 1) * (ξ m : K)⁻¹ * V (m + 1) n) =
      (μ' : K) * (qBracket (ξ n : K))⁻¹ *
        ((ξ n : K) * (Afn (n + 1))⁻¹ * V m (n + 1) - (ξ n : K)⁻¹ * Afn n * V m (n - 1))
/-- Difference recursion relations (`req`) for $V_{\mu/\mu'}(\xi_m, \xi_n)$ with $\lambda =
q\mu'/\mu$, written in denominator-free cross-multiplied form. -/
structure SatisfiesVReq (q μ μ' : Kˣ) (ξ : ℤ → Kˣ) (Afn Bfn : ℤ → K)
    (V : ℤ → ℤ → K) : Prop where
  req1 : ∀ m n : ℤ,
    ((ξ m : K) - (ξ n : K) * ((q : K) * (μ' : K) / (μ : K))) * V (m - 1) n =
      (-Bfn m * Afn n) *
        ((ξ n : K) - (ξ m : K) * ((q : K) * (μ' : K) / (μ : K))) * V m (n - 1)
  req2 : ∀ m n : ℤ,
    Bfn m * (1 - (ξ m : K) * (ξ n : K) * ((q : K) * (μ' : K) / (μ : K))) * V m (n + 1) =
      (-Afn (n + 1)) *
        ((ξ m : K) * (ξ n : K) - ((q : K) * (μ' : K) / (μ : K))) * V (m - 1) n
private theorem sq_sub_one_ne_zero {x : Kˣ} (hx : qBracket (x : K) ≠ 0) : (x : K) ^ 2 - 1 ≠ 0 :=
  fun h => hx (by rw [qBracket_def]; field_simp; linear_combination h)
/-- Sufficiency of the difference recursion relations (`req`) for (`Vpi2`). -/
theorem vIntertwines_of_req {q μ μ' : Kˣ} {ξ : ℤ → Kˣ} {Afn Bfn : ℤ → K} {V : ℤ → ℤ → K}
    (hstep : ∀ m, ξ (m + 1) = q * ξ m) (hbr : ∀ m, qBracket (ξ m : K) ≠ 0)
    (hA : ∀ n, Afn n ≠ 0) (hB : ∀ m, Bfn m ≠ 0)
    (hd1 : ∀ m n, (ξ n : K) - (ξ m : K) * ((q : K) * (μ' : K) / (μ : K)) ≠ 0)
    (hd2 : ∀ m n, 1 - (ξ m : K) * (ξ n : K) * ((q : K) * (μ' : K) / (μ : K)) ≠ 0)
    (hreq : SatisfiesVReq q μ μ' ξ Afn Bfn V) :
    VIntertwines q μ μ' ξ Afn Bfn V := by
  set lam : K := (q : K) * (μ' : K) / (μ : K)
  have hsol : ∀ m n,
      let r1 := ((ξ m : K) - (ξ n : K) * lam) / ((ξ n : K) - (ξ m : K) * lam)
      let r2 := ((ξ m : K) * (ξ n : K) - lam) / (1 - (ξ m : K) * (ξ n : K) * lam)
      Afn n * V m (n - 1) = -(Bfn m)⁻¹ * r1 * V (m - 1) n ∧
      (Afn (n + 1))⁻¹ * V m (n + 1) = -(Bfn m)⁻¹ * r2 * V (m - 1) n ∧
      Bfn (m + 1) * V (m + 1) n = (Bfn m)⁻¹ * r1 * r2 * V (m - 1) n := by
    intro m n; have hr1 := hreq.req1 m n; have hr2 := hreq.req2 m n
    have hr1' := hreq.req1 (m + 1) (n + 1)
    simp only [add_sub_cancel_right, hstep, Units.val_mul] at hr1'
    have := hA (n + 1); have := hB m; have := hd1 m n; have := hd2 m n
    have h1 : Afn n * V m (n - 1) = -(Bfn m)⁻¹ *
        (((ξ m : K) - (ξ n : K) * lam) / ((ξ n : K) - (ξ m : K) * lam)) * V (m - 1) n := by
      field_simp; linear_combination hr1
    have h2 : (Afn (n + 1))⁻¹ * V m (n + 1) = -(Bfn m)⁻¹ *
        (((ξ m : K) * (ξ n : K) - lam) / (1 - (ξ m : K) * (ξ n : K) * lam)) * V (m - 1) n := by
      field_simp; linear_combination hr2
    refine ⟨h1, h2, ?_⟩
    have h3a : ((ξ m : K) - (ξ n : K) * lam) * V m (n + 1) =
        (-Bfn (m + 1) * Afn (n + 1)) * ((ξ n : K) - (ξ m : K) * lam) * V (m + 1) n :=
      mul_left_cancel₀ q.ne_zero (by linear_combination hr1')
    have hVnp : V m (n + 1) = -(Afn (n + 1) * (Bfn m)⁻¹ *
        (((ξ m : K) * (ξ n : K) - lam) / (1 - (ξ m : K) * (ξ n : K) * lam)) * V (m - 1) n) := by
      have := congr_arg (Afn (n + 1) * ·) h2; field_simp at this ⊢; linear_combination this
    rw [hVnp] at h3a; field_simp at h3a ⊢; linear_combination h3a
  have hlam : lam ≠ 0 := div_ne_zero (mul_ne_zero q.ne_zero μ'.ne_zero) μ.ne_zero
  have h_ep : (q : K) * (μ : K)⁻¹ = lam * (μ' : K)⁻¹ := by simp only [lam]; field_simp
  have h_em : (μ : K) * (q : K)⁻¹ = (μ' : K) * lam⁻¹ := by simp only [lam]; field_simp
  refine ⟨?_, ?_, ?_⟩ <;> intro m n <;> obtain ⟨h1, h2, h3⟩ := hsol m n <;>
    set d1 := (ξ n : K) - (ξ m : K) * lam <;> set d2 := 1 - (ξ m : K) * (ξ n : K) * lam <;>
    have hd1' : d1 ≠ 0 := hd1 m n <;> have hd2' : d2 ≠ 0 := hd2 m n <;>
    have hxm2 := sq_sub_one_ne_zero (hbr m) <;> have hxn2 := sq_sub_one_ne_zero (hbr n)
  · rw [h1, h2, h3, qBracket_def, qBracket_def]
    field_simp [hB m, hd1', hd2', hxm2, hxn2]; dsimp [d1, d2]; ring
  · rw [h_ep, mul_assoc (ξ n : K) (Afn n), mul_assoc (ξ n : K)⁻¹ (Afn (n + 1))⁻¹,
      mul_comm (Bfn (m + 1)) (ξ m : K), mul_assoc (ξ m : K) (Bfn (m + 1)),
      h1, h2, h3, qBracket_def, qBracket_def]
    field_simp [hB m, hd1', hd2', hxm2, hxn2]; dsimp [d1, d2]; ring
  · rw [h_em, mul_assoc (ξ n : K) (Afn (n + 1))⁻¹, mul_assoc (ξ n : K)⁻¹ (Afn n),
      mul_comm (Bfn (m + 1)) (ξ m : K)⁻¹, mul_assoc (ξ m : K)⁻¹ (Bfn (m + 1)),
      h1, h2, h3, qBracket_def, qBracket_def]
    field_simp [hB m, hd1', hd2', hxm2, hxn2, hlam]; dsimp [d1, d2]; ring
/-- Necessity of the difference recursion relations (`req`) from (`Vpi2`). -/
theorem req_of_vIntertwines {q μ μ' : Kˣ} {ξ : ℤ → Kˣ} {Afn Bfn : ℤ → K} {V : ℤ → ℤ → K}
    (hbr : ∀ m, qBracket (ξ m : K) ≠ 0) (hA : ∀ n, Afn n ≠ 0) (hB : ∀ m, Bfn m ≠ 0)
    (hd1 : ∀ m n, (ξ n : K) - (ξ m : K) * ((q : K) * (μ' : K) / (μ : K)) ≠ 0)
    (hd2 : ∀ m n, 1 - (ξ m : K) * (ξ n : K) * ((q : K) * (μ' : K) / (μ : K)) ≠ 0)
    (hint : VIntertwines q μ μ' ξ Afn Bfn V) :
    SatisfiesVReq q μ μ' ξ Afn Bfn V := by
  set lam : K := (q : K) * (μ' : K) / (μ : K)
  have hlam : lam ≠ 0 := div_ne_zero (mul_ne_zero q.ne_zero μ'.ne_zero) μ.ne_zero
  have h_ep : (q : K) * (μ : K)⁻¹ = lam * (μ' : K)⁻¹ := by simp only [lam]; field_simp
  have h_em : (μ : K) * (q : K)⁻¹ = (μ' : K) * lam⁻¹ := by simp only [lam]; field_simp
  let vk (m n : ℤ) := (qBracket (ξ n : K))⁻¹ * ((Afn (n + 1))⁻¹ * V m (n + 1) - Afn n * V m (n - 1))
  have hlin : ∀ (m n : ℤ) (rhs t1 t2 : K),
      rhs + t1 * vk m n = (qBracket (ξ n : K))⁻¹ *
        ((ξ n : K) * (Afn (n + 1))⁻¹ * V m (n + 1) - (ξ n : K)⁻¹ * Afn n * V m (n - 1)) →
      rhs - t2 * vk m n = (qBracket (ξ n : K))⁻¹ *
        ((ξ n : K) * Afn n * V m (n - 1) - (ξ n : K)⁻¹ * (Afn (n + 1))⁻¹ * V m (n + 1)) →
      ((t2 - lam * (ξ m : K)) * ((Bfn m)⁻¹ * V (m - 1) n) -
        ((ξ m : K)⁻¹ - lam * t1) * (lam * ((Bfn m)⁻¹ * V (m - 1) n))) =
      ((t2 - lam * (ξ m : K)) * (lam * rhs) - ((ξ m : K)⁻¹ - lam * t1) * rhs) := by
    intro m n rhs t1 t2 hR1 hR2; have hm := sq_sub_one_ne_zero (hbr m)
    have hL1 : (Bfn m)⁻¹ * V (m - 1) n + (ξ m : K)⁻¹ * vk m n = (qBracket (ξ m : K))⁻¹ *
        ((Bfn m)⁻¹ * (ξ m : K) * V (m - 1) n - Bfn (m + 1) * (ξ m : K)⁻¹ * V (m + 1) n) := by
      dsimp only [vk]; rw [← hint.k0 m n, qBracket_def]; field_simp [hm]; ring
    have hL2 : (Bfn m)⁻¹ * V (m - 1) n - (ξ m : K) * vk m n = (qBracket (ξ m : K))⁻¹ *
        (Bfn (m + 1) * (ξ m : K) * V (m + 1) n - (Bfn m)⁻¹ * (ξ m : K)⁻¹ * V (m - 1) n) := by
      dsimp only [vk]; rw [← hint.k0 m n, qBracket_def]; field_simp [hm]; ring
    have he1 : (Bfn m)⁻¹ * V (m - 1) n + (ξ m : K)⁻¹ * vk m n = lam * (rhs + t1 * vk m n) := by
      have hem := hint.em m n
      rw [h_em, mul_assoc ((μ' : K) * lam⁻¹), ← hL1, mul_assoc (μ' : K) (qBracket (ξ n : K))⁻¹,
        ← hR1] at hem; field_simp [hlam] at hem ⊢; linear_combination hem
    have he2 : lam * ((Bfn m)⁻¹ * V (m - 1) n - (ξ m : K) * vk m n) = rhs - t2 * vk m n := by
      have hep := hint.ep m n
      rw [h_ep, mul_assoc (lam * (μ' : K)⁻¹), ← hL2, mul_assoc (μ' : K)⁻¹ (qBracket (ξ n : K))⁻¹,
        ← hR2] at hep; field_simp at hep ⊢; linear_combination hep
    linear_combination (t2 - lam * (ξ m : K)) * he1 - ((ξ m : K)⁻¹ - lam * t1) * he2
  refine ⟨fun m n => ?_, fun m n => ?_⟩ <;> have hn := sq_sub_one_ne_zero (hbr n)
  · have hc := hlin m n (Afn n * V m (n - 1)) (ξ n : K) (ξ n : K)⁻¹
      (by dsimp [vk]; rw [qBracket_def]; field_simp [hn]; ring)
      (by dsimp [vk]; rw [qBracket_def]; field_simp [hn]; ring)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (1 - (ξ m : K) * (ξ n : K) * lam) *
        (((ξ m : K) - (ξ n : K) * lam) * V (m - 1) n -
          (-Bfn m * Afn n) * ((ξ n : K) - (ξ m : K) * lam) * V m (n - 1)) = 0 by
      field_simp [hB m] at hc ⊢; linear_combination hc)).resolve_left (hd2 m n))
  · have hc := hlin m n ((Afn (n + 1))⁻¹ * V m (n + 1)) (ξ n : K)⁻¹ (ξ n : K)
      (by dsimp [vk]; rw [qBracket_def]; field_simp [hn]; ring)
      (by dsimp [vk]; rw [qBracket_def]; field_simp [hn]; ring)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show ((ξ n : K) - (ξ m : K) * lam) *
        (Bfn m * (1 - (ξ m : K) * (ξ n : K) * lam) * V m (n + 1) -
          (-Afn (n + 1)) * ((ξ m : K) * (ξ n : K) - lam) * V (m - 1) n) = 0 by
      field_simp [hB m, hA (n + 1)] at hc ⊢; linear_combination hc)).resolve_left (hd1 m n))
/-- Rapidity reparametrization `oV6` transforming `oV3`/`oV5` into `oV8` and `Vpi` into `oV9`. -/
theorem rapidity_reparam (q ε ω₁ μ₁ ω₂ μ₂ s lam : Kˣ)
    (hs : s * s = ε * q * (ω₁ * μ₁⁻¹) * (μ₂ * ω₂)⁻¹) :
    let x := μ₁ * ω₁; let x' := ω₁ * μ₁⁻¹
    let y := μ₂ * ω₂; let y' := ω₂ * μ₂⁻¹
    let z := ε * q * x' * y⁻¹
    let ω₁' := ω₁ * s⁻¹; let μ₁' := s * μ₁
    let ω₂' := ω₂ * s; let μ₂' := s * μ₂
    z = ε * q * (μ₁ * μ₂)⁻¹ * (ω₁ * ω₂⁻¹) ∧
    ω₁' = ω₁ * μ₁ * μ₁'⁻¹ ∧ ω₂' = ω₂ * μ₂' * μ₂⁻¹ ∧
    μ₁' * μ₂' = ε * q * ω₁ * ω₂⁻¹ ∧
    μ₁' * ω₁' = x ∧ ω₁' * μ₁'⁻¹ = x' * z⁻¹ ∧
    μ₂' * ω₂' = z * y ∧ ω₂' * μ₂'⁻¹ = y' ∧
    (μ₁ * lam⁻¹) * ω₁ = x * lam⁻¹ ∧ ω₁ * (μ₁ * lam⁻¹)⁻¹ = lam * x' := by
  have hsK : (s : K) * (s : K) * (μ₁ : K) * (μ₂ : K) * (ω₂ : K) =
      (ε : K) * (q : K) * (ω₁ : K) := by
    have h := congr_arg Units.val hs; simp only [Units.val_mul, Units.val_inv_eq_inv_val] at h
    field_simp at h; linear_combination h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp) <;>
    first | linear_combination hsK | linear_combination -hsK
/-- Difference relations (`oV4`) for the diagonal kernel $\overline{V}_z(\xi_m, \xi_n)$. -/
structure SatisfiesVBarReq (ε z : Kˣ) (ξ : ℤ → Kˣ) (Vbar : ℤ → ℤ → K) : Prop where
  rel1 : ∀ m n : ℤ,
    (1 - (ξ m : K) * (ξ n : K) * (ε : K) * (z : K)) * Vbar m (n + 1) =
      (-(ε : K)) * ((ξ m : K) * (ξ n : K) - (ε : K) * (z : K)) * Vbar (m - 1) n
  rel2 : ∀ m n : ℤ,
    ((ξ m : K) - (ξ n : K) * (ε : K) * (z : K)) * Vbar (m - 1) n =
      (-(ε : K)) * ((ξ n : K) - (ξ m : K) * (ε : K) * (z : K)) * Vbar m (n - 1)
/-- Correspondence between $V_w$ (`req`) and $\overline{V}_z$ (`oV4`) for $(A,B) = (1,\varepsilon)$
and $\varepsilon^2 = 1$. -/
theorem vBarReq_of_vReq {q μ μ' ε z : Kˣ} {ξ : ℤ → Kˣ} {V : ℤ → ℤ → K}
    (hε : ε * ε = 1) (hlam : (q : K) * (μ' : K) / (μ : K) = (ε : K) * (z : K))
    (hreq : SatisfiesVReq q μ μ' ξ (fun _ => 1) (fun _ => (ε : K)) V) :
    SatisfiesVBarReq ε z ξ V := by
  have hεK : (ε : K) * (ε : K) = 1 := by simpa [Units.val_mul] using congr_arg Units.val hε
  refine ⟨fun m n => ?_, fun m n => ?_⟩
  · have h2 := hreq.req2 m n; rw [hlam] at h2
    linear_combination (ε : K) * h2 -
      (1 - (ξ m : K) * (ξ n : K) * (ε : K) * (z : K)) * V m (n + 1) * hεK
  · have h1 := hreq.req1 m n; rw [hlam] at h1; linear_combination h1
/-- Lattice $\mathbb{V}$-form action on `state : ℤ → M` along $\xi_{m+1} = q \xi_m$. -/
structure LatticeVFormAction {q : Kˣ} {M : Type*} [AddCommGroup M] [Module K M]
    (t : GenQOscillator.RepTuple q (Module.End K M))
    (ω μ : Kˣ) (ξ : ℤ → Kˣ) (state : ℤ → M) (Afn : ℤ → K) : Prop where
  k_apply : ∀ m, qBracket (ξ m : K) ≠ 0 →
    t.k (state m) = ((ω : K) * (qBracket (ξ m : K))⁻¹) •
      ((Afn (m + 1))⁻¹ • state (m + 1) - Afn m • state (m - 1))
  kp_apply : ∀ m, qBracket (ξ m : K) ≠ 0 →
    t.kp (state m) = (((ω⁻¹ : Kˣ) : K) * (qBracket (ξ m : K))⁻¹) •
      ((Afn (m + 1))⁻¹ • state (m + 1) - Afn m • state (m - 1))
  ep_apply : ∀ m, qBracket (ξ m : K) ≠ 0 →
    t.ep (state m) = (((μ⁻¹ : Kˣ) : K) * (qBracket (ξ m : K))⁻¹) •
      (((ξ m : K) * Afn m) • state (m - 1) - ((ξ m : K)⁻¹ * (Afn (m + 1))⁻¹) • state (m + 1))
  em_apply : ∀ m, qBracket (ξ m : K) ≠ 0 →
    t.em (state m) = ((μ : K) * (qBracket (ξ m : K))⁻¹) •
      (((ξ m : K) * (Afn (m + 1))⁻¹) • state (m + 1) - ((ξ m : K)⁻¹ * Afn m) • state (m - 1))
private theorem tmul_sub_sub_expand {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (a b c d : K) (u₁ u₂ : M₁) (v₁ v₂ : M₂) :
    (a • u₁ - b • u₂) ⊗ₜ[K] (c • v₁ - d • v₂) =
      ((a * c) • (u₁ ⊗ₜ[K] v₁) + (-(a * d)) • (u₁ ⊗ₜ[K] v₂)) +
      ((-(b * c)) • (u₂ ⊗ₜ[K] v₁) + (b * d) • (u₂ ⊗ₜ[K] v₂)) := by
  simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, smul_tmul_smul, neg_smul]; abel
/-- Intertwining property `oV1` / `oV8` of the diagonal operator $\hat{\overline{V}}_z$
on lattice $\mathbb{V}$-basis states for all four co-product generators from `oV4` and `oV3`. -/
theorem vBar_intertwines_coprod {q ε z ω₁ μ₁ ω₂ μ₂ ω₁' μ₁' ω₂' μ₂' : Kˣ}
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (t₁ t₁' : GenQOscillator.RepTuple q (Module.End K M₁))
    (t₂ t₂' : GenQOscillator.RepTuple q (Module.End K M₂))
    (ξ : ℤ → Kˣ) (state₁ : ℤ → M₁) (state₂ : ℤ → M₂) (A₁ A₂ : ℤ → K)
    (Vbar : ℤ → ℤ → K) (diagOp : Module.End K (M₁ ⊗[K] M₂))
    (hstep : ∀ m, ξ (m + 1) = q * ξ m) (hε : ε * ε = 1)
    (hω₁' : ω₁' = ω₁ * μ₁ * μ₁'⁻¹) (hω₂' : ω₂' = ω₂ * μ₂' * μ₂⁻¹)
    (hμ' : μ₁' * μ₂' = ε * q * ω₁ * ω₂⁻¹)
    (hz : z = ε * q * (μ₁ * μ₂)⁻¹ * (ω₁ * ω₂⁻¹))
    (hdiag : ∀ m n, diagOp (state₁ m ⊗ₜ[K] state₂ n) = Vbar m n • (state₁ m ⊗ₜ[K] state₂ n))
    (hvbar : SatisfiesVBarReq ε z ξ Vbar)
    (h₁ : LatticeVFormAction t₁ ω₁ μ₁ ξ state₁ A₁)
    (h₂ : LatticeVFormAction t₂ ω₂ μ₂ ξ state₂ A₂)
    (h₁' : LatticeVFormAction t₁' ω₁' μ₁' ξ state₁ A₁)
    (h₂' : LatticeVFormAction t₂' ω₂' μ₂' ξ state₂ A₂)
    (m n : ℤ) (hm : qBracket (ξ m : K) ≠ 0) (hn : qBracket (ξ n : K) ≠ 0) :
    (TensorProduct.map t₁.em t₂.k + TensorProduct.map t₁.k t₂.ep)
        (diagOp (state₁ m ⊗ₜ[K] state₂ n)) =
      diagOp ((TensorProduct.map t₁'.em t₂'.k + TensorProduct.map t₁'.k t₂'.ep)
        (state₁ m ⊗ₜ[K] state₂ n)) ∧
    (TensorProduct.map t₁.kp t₂.em + TensorProduct.map t₁.ep t₂.kp)
        (diagOp (state₁ m ⊗ₜ[K] state₂ n)) =
      diagOp ((TensorProduct.map t₁'.kp t₂'.em + TensorProduct.map t₁'.ep t₂'.kp)
        (state₁ m ⊗ₜ[K] state₂ n)) ∧
    (TensorProduct.map t₁.ep t₂.ep - TensorProduct.map t₁.kp t₂.k)
        (diagOp (state₁ m ⊗ₜ[K] state₂ n)) =
      diagOp ((TensorProduct.map t₁'.ep t₂'.ep - TensorProduct.map t₁'.kp t₂'.k)
        (state₁ m ⊗ₜ[K] state₂ n)) ∧
    (TensorProduct.map t₁.em t₂.em - TensorProduct.map t₁.k t₂.kp)
        (diagOp (state₁ m ⊗ₜ[K] state₂ n)) =
      diagOp ((TensorProduct.map t₁'.em t₂'.em - TensorProduct.map t₁'.k t₂'.kp)
        (state₁ m ⊗ₜ[K] state₂ n)) := by
  have hεK : (ε : K) * (ε : K) = 1 := by simpa [Units.val_mul] using congr_arg Units.val hε
  have hε2 : (ε : K) ^ 2 = 1 := by linear_combination hεK
  have hstep' : ξ (n - 1) = q⁻¹ * ξ n := by
    have := hstep (n - 1); rw [sub_add_cancel] at this; rw [this, inv_mul_cancel_left]
  set r : K := (ε : K) * (z : K) / (q : K); set r' : K := (ε : K) / (q : K)
  have hr'_ne : r' ≠ 0 := div_ne_zero ε.ne_zero q.ne_zero
  have hrz : r' * (z : K) = r := by simp only [r, r']; ring
  have hR_pp : Vbar m n * ((ξ m : K) - r * (ξ n : K)⁻¹) =
      Vbar (m + 1) (n + 1) * ((z : K) * (ξ m : K) - r' * (ξ n : K)⁻¹) := by
    have h := hvbar.rel1 (m + 1) n; simp only [add_sub_cancel_right, hstep, Units.val_mul] at h
    simp only [r, r']; field_simp; linear_combination (ε : K) * h + ((q : K) * (ξ m : K) *
      (ξ n : K) * (z : K) * Vbar (m + 1) (n + 1) - ((q : K) * (ξ m : K) * (ξ n : K) -
        (ε : K) * (z : K)) * Vbar m n) * hεK
  have hR_mm : Vbar m n * ((ξ m : K)⁻¹ - r * (ξ n : K)) =
      Vbar (m - 1) (n - 1) * ((z : K) * (ξ m : K)⁻¹ - r' * (ξ n : K)) := by
    have h := hvbar.rel1 m (n - 1)
    rw [sub_add_cancel, hstep', Units.val_mul, Units.val_inv_eq_inv_val] at h
    have h' := congr_arg ((q : K) * ·) h; field_simp at h'; simp only [r, r']; field_simp
    linear_combination h' + (q : K) * (z : K) * Vbar (m - 1) (n - 1) * hεK
  have hR_pm : Vbar m n * ((ξ m : K) - r * (ξ n : K)) =
      Vbar (m + 1) (n - 1) * ((z : K) * (ξ m : K) - r' * (ξ n : K)) := by
    have h := hvbar.rel2 (m + 1) n; simp only [add_sub_cancel_right, hstep, Units.val_mul] at h
    simp only [r, r']; field_simp
    linear_combination h + (q : K) * (ξ m : K) * (z : K) * Vbar (m + 1) (n - 1) * hεK
  have hR_mp : Vbar m n * ((ξ m : K)⁻¹ - r * (ξ n : K)⁻¹) =
      Vbar (m - 1) (n + 1) * ((z : K) * (ξ m : K)⁻¹ - r' * (ξ n : K)⁻¹) := by
    have h := hvbar.rel2 m (n + 1); simp only [add_sub_cancel_right, hstep, Units.val_mul] at h
    simp only [r, r']; field_simp; linear_combination (ε : K) * h + ((q : K) * (ξ n : K) * (z : K) *
      Vbar (m - 1) (n + 1) - ((q : K) * (ξ n : K) - (ε : K) * (z : K) * (ξ m : K)) * Vbar m n) * hεK
  have hDer : ∀ {a b v' : K}, a ≠ 0 → b ≠ 0 →
      Vbar m n * (a - r * b) = v' * ((z : K) * a - r' * b) →
      (Vbar m n * (r⁻¹ * b⁻¹ - a⁻¹) = v' * (r'⁻¹ * b⁻¹ - (z : K)⁻¹ * a⁻¹)) ∧
      (Vbar m n * (r * (a⁻¹ * b) - 1) = v' * (r' * (a⁻¹ * b) - (z : K))) ∧
      (Vbar m n * (r⁻¹ * (a * b⁻¹) - 1) = v' * (r'⁻¹ * (a * b⁻¹) - (z : K)⁻¹)) := by
    intro a b v' ha hb hR; refine ⟨?_, ?_, ?_⟩
    · rw [← hrz] at hR ⊢; field_simp [hr'_ne, ha, hb]; linear_combination hR
    · field_simp [ha]; linear_combination -hR
    · rw [← hrz] at hR ⊢; field_simp [hr'_ne, hb]; linear_combination hR
  have hzK := congr_arg Units.val hz; have hω1'K := congr_arg Units.val hω₁'
  have hω2'K := congr_arg Units.val hω₂'; have hμ2'a := congr_arg Units.val hμ'
  simp only [Units.val_mul, Units.val_inv_eq_inv_val] at hzK hω1'K hω2'K hμ2'a
  have hμ2' : (μ₂' : K) = (ε : K) * (q : K) * (ω₁ : K) * (ω₂ : K)⁻¹ * (μ₁' : K)⁻¹ := by
    field_simp at hμ2'a ⊢; linear_combination hμ2'a
  set e1 := state₁ (m + 1) ⊗ₜ[K] state₂ (n + 1); set e2 := state₁ (m + 1) ⊗ₜ[K] state₂ (n - 1)
  set e3 := state₁ (m - 1) ⊗ₜ[K] state₂ (n + 1); set e4 := state₁ (m - 1) ⊗ₜ[K] state₂ (n - 1)
  have hgoal4 : ∀ (S c1L c2L c1R c2R : K) {s1 s2 s1' s2' x1 x2 y1 y2 z1 z2 w1 w2 : K},
      s1 = c1L * S → s2 = c2L * S → s1' = c1R * S → s2' = c2R * S →
      Vbar m n * (c1L * x1 + c2L * x2) = Vbar (m + 1) (n + 1) * (c1R * x1 + c2R * x2) →
      Vbar m n * (c1L * y1 + c2L * y2) = Vbar (m + 1) (n - 1) * (c1R * y1 + c2R * y2) →
      Vbar m n * (c1L * z1 + c2L * z2) = Vbar (m - 1) (n + 1) * (c1R * z1 + c2R * z2) →
      Vbar m n * (c1L * w1 + c2L * w2) = Vbar (m - 1) (n - 1) * (c1R * w1 + c2R * w2) →
      Vbar m n • (s1 • ((x1 • e1 + y1 • e2) + (z1 • e3 + w1 • e4)) +
          s2 • ((x2 • e1 + y2 • e2) + (z2 • e3 + w2 • e4))) =
      diagOp (s1' • ((x1 • e1 + y1 • e2) + (z1 • e3 + w1 • e4)) +
          s2' • ((x2 • e1 + y2 • e2) + (z2 • e3 + w2 • e4))) := by
    intro S c1L c2L c1R c2R _ _ _ _ _ _ _ _ _ _ _ _ hs1 hs2 hs1' hs2' c1 c2 c3 c4
    subst hs1 hs2 hs1' hs2'
    simp only [map_add, map_smul, e1, e2, e3, e4, hdiag, smul_add, smul_smul]
    have hL : ∀ (u₁ u₂ u₃ u₄ : M₁ ⊗[K] M₂) (p1 p2 p3 p4 q1 q2 q3 q4 : K),
        ((p1 • u₁ + p2 • u₂) + (p3 • u₃ + p4 • u₄)) + ((q1 • u₁ + q2 • u₂) + (q3 • u₃ + q4 • u₄)) =
        (p1 + q1) • u₁ + (p2 + q2) • u₂ + (p3 + q3) • u₃ + (p4 + q4) • u₄ := by
      intros; simp only [add_smul]; abel
    rw [hL, hL]; exact congr_arg₂ (· + ·) (congr_arg₂ (· + ·) (congr_arg₂ (· + ·)
      (congr_arg (· • _) (by linear_combination S * c1))
      (congr_arg (· • _) (by linear_combination S * c2)))
      (congr_arg (· • _) (by linear_combination S * c3)))
      (congr_arg (· • _) (by linear_combination S * c4))
  have hflipR (a b c d : K) : (a • state₁ (m + 1) - b • state₁ (m - 1)) ⊗ₜ[K]
      (c • state₂ (n - 1) - d • state₂ (n + 1)) = (( -(a * d)) • e1 + (a * c) • e2) +
      ((b * d) • e3 + (-(b * c)) • e4) := by rw [tmul_sub_sub_expand]; abel
  have hflipL (a b c d : K) : (a • state₁ (m - 1) - b • state₁ (m + 1)) ⊗ₜ[K]
      (c • state₂ (n + 1) - d • state₂ (n - 1)) = ((-(b * c)) • e1 + (b * d) • e2) +
      ((a * c) • e3 + (-(a * d)) • e4) := by rw [tmul_sub_sub_expand]; abel
  have hflipB (a b c d : K) : (a • state₁ (m - 1) - b • state₁ (m + 1)) ⊗ₜ[K]
      (c • state₂ (n - 1) - d • state₂ (n + 1)) = ((b * d) • e1 + (-(b * c)) • e2) +
      ((-(a * d)) • e3 + (a * c) • e4) := by rw [tmul_sub_sub_expand]; abel
  have hxm := (ξ m).ne_zero; have hxn := (ξ n).ne_zero
  obtain ⟨hKp_pp, hEp_pp, hEm_pp⟩ := hDer hxm (inv_ne_zero hxn) hR_pp
  obtain ⟨hKp_pm, hEp_pm, hEm_pm⟩ := hDer hxm hxn hR_pm
  obtain ⟨hKp_mp, hEp_mp, hEm_mp⟩ := hDer (inv_ne_zero hxm) (inv_ne_zero hxn) hR_mp
  obtain ⟨hKp_mm, hEp_mm, hEm_mm⟩ := hDer (inv_ne_zero hxm) hxn hR_mm
  simp only [inv_inv] at hKp_pp hEp_pp hEm_pp hKp_pm hEp_pm hEm_pm hKp_mp hEp_mp hEm_mp
  simp only [inv_inv] at hKp_mm hEp_mm hEm_mm
  set dm := (qBracket (ξ m : K))⁻¹; set dn := (qBracket (ξ n : K))⁻¹
  set a1 := (A₁ (m + 1))⁻¹; set a2 := A₁ m; set b1 := (A₂ (n + 1))⁻¹; set b2 := A₂ n
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [hdiag, map_smul]; simp only [LinearMap.add_apply, LinearMap.sub_apply,
      TensorProduct.map_tmul])
  · rw [h₁.em_apply m hm, h₂.k_apply n hn, h₁.k_apply m hm, h₂.ep_apply n hn,
      h₁'.em_apply m hm, h₂'.k_apply n hn, h₁'.k_apply m hm, h₂'.ep_apply n hn]
    simp only [smul_tmul_smul, Units.val_inv_eq_inv_val]; rw [tmul_sub_sub_expand, hflipR]
    refine hgoal4 ((μ₁ : K) * dm * ((ω₂ : K) * dn)) 1 r (z : K) r' (by ring) ?_ ?_ ?_
      (by linear_combination a1 * b1 * hR_pp) (by linear_combination -(a1 * b2) * hR_pm)
      (by linear_combination -(a2 * b1) * hR_mp) (by linear_combination a2 * b2 * hR_mm)
    all_goals simp only [r, r', hω1'K, hω2'K, hμ2', hzK, dm, dn]; field_simp [hm, hn]
    all_goals rw [hε2]
  · rw [h₁.kp_apply m hm, h₂.em_apply n hn, h₁.ep_apply m hm, h₂.kp_apply n hn,
      h₁'.kp_apply m hm, h₂'.em_apply n hn, h₁'.ep_apply m hm, h₂'.kp_apply n hn]
    simp only [smul_tmul_smul, Units.val_inv_eq_inv_val]; rw [tmul_sub_sub_expand, hflipL]
    refine hgoal4 ((μ₁ : K)⁻¹ * dm * ((ω₂ : K)⁻¹ * dn)) r⁻¹ 1 r'⁻¹ (z : K)⁻¹ ?_ (by ring) ?_ ?_
      (by linear_combination a1 * b1 * hKp_pp) (by linear_combination -(a1 * b2) * hKp_pm)
      (by linear_combination -(a2 * b1) * hKp_mp) (by linear_combination a2 * b2 * hKp_mm)
    all_goals simp only [r, r', hω1'K, hω2'K, hμ2', hzK, dm, dn]; field_simp [hm, hn]
    all_goals rw [hε2]
  · rw [h₁.ep_apply m hm, h₂.ep_apply n hn, h₁.kp_apply m hm, h₂.k_apply n hn,
      h₁'.ep_apply m hm, h₂'.ep_apply n hn, h₁'.kp_apply m hm, h₂'.k_apply n hn]
    simp only [smul_tmul_smul, Units.val_inv_eq_inv_val]
    rw [hflipB, tmul_sub_sub_expand]; simp only [sub_eq_add_neg, ← neg_smul]
    refine hgoal4 ((ω₁ : K)⁻¹ * dm * ((ω₂ : K) * dn)) r (-1) r' (-(z : K)) ?_ (by ring) ?_ ?_
      (by linear_combination a1 * b1 * hEp_pp) (by linear_combination -(a1 * b2) * hEp_pm)
      (by linear_combination -(a2 * b1) * hEp_mp) (by linear_combination a2 * b2 * hEp_mm)
    all_goals simp only [r, r', hω1'K, hω2'K, hμ2', hzK, dm, dn]; field_simp [hm, hn]
    all_goals rw [hε2]
  · rw [h₁.em_apply m hm, h₂.em_apply n hn, h₁.k_apply m hm, h₂.kp_apply n hn,
      h₁'.em_apply m hm, h₂'.em_apply n hn, h₁'.k_apply m hm, h₂'.kp_apply n hn]
    simp only [smul_tmul_smul, Units.val_inv_eq_inv_val]
    rw [tmul_sub_sub_expand, tmul_sub_sub_expand]; simp only [sub_eq_add_neg, ← neg_smul]
    refine hgoal4 ((ω₁ : K) * dm * ((ω₂ : K)⁻¹ * dn)) r⁻¹ (-1) r'⁻¹ (-(z : K)⁻¹) ?_ (by ring) ?_ ?_
      (by linear_combination a1 * b1 * hEm_pp) (by linear_combination -(a1 * b2) * hEm_pm)
      (by linear_combination -(a2 * b1) * hEm_mp) (by linear_combination a2 * b2 * hEm_mm)
    all_goals simp only [r, r', hω1'K, hω2'K, hμ2', hzK, dm, dn]; field_simp [hm, hn]
    all_goals rw [hε2]
end Sections36_37

/-! ### Sections 3.8–3.9: 3-$j$ Intertwiner, Box Intertwiner, Star-Triangle, and YBE -/

section Sections38_39
variable {K : Type*} [Field K]
section OpIntertwiners
variable {M M₁ M₂ Ω : Type*} [AddCommGroup M] [Module K M]
variable [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
/-- Operator-form 3-$j$ intertwiner $\check{S}$ summed over $\omega \in s$ (eq. `S-ans1`). -/
def threeJIntertwiner (s : Finset Ω) (V₁L : Ω → Module.End K M₁) (V₂L : Ω → Module.End K M₂)
    (γ : Ω → M →ₗ[K] M₁ ⊗[K] M₂) (Vm : Ω → Module.End K M)
    (γs : Ω → M₂ ⊗[K] M₁ →ₗ[K] M) (V₂R : Ω → Module.End K M₂) (V₁R : Ω → Module.End K M₁) :
    M₂ ⊗[K] M₁ →ₗ[K] M₁ ⊗[K] M₂ :=
  ∑ ω ∈ s, TensorProduct.map (V₁L ω) (V₂L ω) ∘ₗ γ ω ∘ₗ Vm ω ∘ₗ γs ω ∘ₗ
    TensorProduct.map (V₂R ω) (V₁R ω)
theorem threeJIntertwiner_def (s : Finset Ω) (V₁L : Ω → Module.End K M₁)
    (V₂L : Ω → Module.End K M₂) (γ : Ω → M →ₗ[K] M₁ ⊗[K] M₂) (Vm : Ω → Module.End K M)
    (γs : Ω → M₂ ⊗[K] M₁ →ₗ[K] M) (V₂R : Ω → Module.End K M₂) (V₁R : Ω → Module.End K M₁) :
    threeJIntertwiner s V₁L V₂L γ Vm γs V₂R V₁R =
      ∑ ω ∈ s, TensorProduct.map (V₁L ω) (V₂L ω) ∘ₗ γ ω ∘ₗ Vm ω ∘ₗ γs ω ∘ₗ
        TensorProduct.map (V₂R ω) (V₁R ω) := by rfl
/-- The 3-$j$ operator (`S-ans1`) solves the co-product intertwining equation (`SLL`) from
`Vpi`, `Cl01`, and `Cl02` (with the corrected $q$ factor in $\pi_{\omega, q\omega_2/\omega_1}$). -/
theorem threeJIntertwiner_intertwines (s : Finset Ω) (q ω₁ μ₁ ω₂ μ₂ : Kˣ) (ωVal : Ω → Kˣ)
    (Δ₁₂ : Kˣ → Kˣ → Kˣ → Kˣ → Module.End K (M₁ ⊗[K] M₂))
    (Δ₂₁ : Kˣ → Kˣ → Kˣ → Kˣ → Module.End K (M₂ ⊗[K] M₁)) (π : Kˣ → Kˣ → Module.End K M)
    (V₁L : Ω → Module.End K M₁) (V₂L : Ω → Module.End K M₂) (γ : Ω → M →ₗ[K] M₁ ⊗[K] M₂)
    (Vm : Ω → Module.End K M) (γs : Ω → M₂ ⊗[K] M₁ →ₗ[K] M)
    (V₂R : Ω → Module.End K M₂) (V₁R : Ω → Module.End K M₁)
    (hVL : ∀ ω ∈ s, Δ₁₂ ω₁ μ₁ ω₂ μ₂ ∘ₗ TensorProduct.map (V₁L ω) (V₂L ω) =
      TensorProduct.map (V₁L ω) (V₂L ω) ∘ₗ Δ₁₂ ω₁ (ωVal ω * ω₂⁻¹) ω₂ (ω₁ * (ωVal ω)⁻¹))
    (hCl1 : ∀ ω ∈ s, Δ₁₂ ω₁ (ωVal ω * ω₂⁻¹) ω₂ (ω₁ * (ωVal ω)⁻¹) ∘ₗ γ ω =
      γ ω ∘ₗ π (ωVal ω) (ω₁ * ω₂⁻¹))
    (hVm : ∀ ω ∈ s, π (ωVal ω) (ω₁ * ω₂⁻¹) ∘ₗ Vm ω = Vm ω ∘ₗ π (ωVal ω) (q * (ω₂ * ω₁⁻¹)))
    (hCl2 : ∀ ω ∈ s, π (ωVal ω) (q * (ω₂ * ω₁⁻¹)) ∘ₗ γs ω =
      γs ω ∘ₗ Δ₂₁ ω₂ (q * (ωVal ω * ω₁⁻¹)) ω₁ (q * (ω₂ * (ωVal ω)⁻¹)))
    (hVR : ∀ ω ∈ s, Δ₂₁ ω₂ (q * (ωVal ω * ω₁⁻¹)) ω₁ (q * (ω₂ * (ωVal ω)⁻¹)) ∘ₗ
        TensorProduct.map (V₂R ω) (V₁R ω) =
      TensorProduct.map (V₂R ω) (V₁R ω) ∘ₗ Δ₂₁ ω₂ μ₂ ω₁ μ₁) :
    Δ₁₂ ω₁ μ₁ ω₂ μ₂ ∘ₗ threeJIntertwiner s V₁L V₂L γ Vm γs V₂R V₁R =
      threeJIntertwiner s V₁L V₂L γ Vm γs V₂R V₁R ∘ₗ Δ₂₁ ω₂ μ₂ ω₁ μ₁ := by
  refine LinearMap.ext fun x => ?_
  simp only [threeJIntertwiner_def, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  have h1 := DFunLike.congr_fun (hVL ω hω); have h2 := DFunLike.congr_fun (hCl1 ω hω)
  have h3 := DFunLike.congr_fun (hVm ω hω); have h4 := DFunLike.congr_fun (hCl2 ω hω)
  have h5 := DFunLike.congr_fun (hVR ω hω)
  simp only [LinearMap.comp_apply] at h1 h2 h3 h4 h5; rw [h1, h2, h3, h4, h5]
/-- Factorized "box" intertwiner $\hat{S} = \hat{\overline{V}}_{\varepsilon q x'/y}
(\hat{V}_{x/y} \otimes \hat{V}_{x'/y'}) \hat{\overline{V}}_{\varepsilon q^{-1} x/y'}$ (`Box`). -/
def boxIntertwiner (q ε : Kˣ) (V₁ : Kˣ → Module.End K M₁) (V₂ : Kˣ → Module.End K M₂)
    (Vbar : Kˣ → Module.End K (M₁ ⊗[K] M₂)) (X Y : Kˣ × Kˣ) : Module.End K (M₁ ⊗[K] M₂) :=
  Vbar (ε * q * X.2 * Y.1⁻¹) ∘ₗ TensorProduct.map (V₁ (X.1 * Y.1⁻¹)) (V₂ (X.2 * Y.2⁻¹)) ∘ₗ
    Vbar (ε * q⁻¹ * X.1 * Y.2⁻¹)
theorem boxIntertwiner_def (q ε : Kˣ) (V₁ : Kˣ → Module.End K M₁) (V₂ : Kˣ → Module.End K M₂)
    (Vbar : Kˣ → Module.End K (M₁ ⊗[K] M₂)) (X Y : Kˣ × Kˣ) :
    boxIntertwiner q ε V₁ V₂ Vbar X Y =
      Vbar (ε * q * X.2 * Y.1⁻¹) ∘ₗ TensorProduct.map (V₁ (X.1 * Y.1⁻¹)) (V₂ (X.2 * Y.2⁻¹)) ∘ₗ
        Vbar (ε * q⁻¹ * X.1 * Y.2⁻¹) := by rfl
/-- The box operator (`Box`) solves the co-product intertwining equation (`SLL`). -/
theorem boxIntertwiner_intertwines (q ε : Kˣ) (hε : ε * ε = 1)
    (Δπ : (Kˣ × Kˣ) → (Kˣ × Kˣ) → Module.End K (M₁ ⊗[K] M₂))
    (V₁ : Kˣ → Module.End K M₁) (V₂ : Kˣ → Module.End K M₂)
    (Vbar : Kˣ → Module.End K (M₁ ⊗[K] M₂))
    (hoV8 : ∀ a a' b b' : Kˣ, Δπ (a, a') (b, b') ∘ₗ Vbar (ε * q * a' * b⁻¹) =
      Vbar (ε * q * a' * b⁻¹) ∘ₗ Δπ (a, (ε * q)⁻¹ * b) (ε * q * a', b'))
    (hoV9 : ∀ a a' b b' l₁ l₂ : Kˣ,
      Δπ (a, a') (b, b') ∘ₗ TensorProduct.map (V₁ l₁) (V₂ l₂) =
        TensorProduct.map (V₁ l₁) (V₂ l₂) ∘ₗ Δπ (a * l₁⁻¹, l₁ * a') (b * l₂⁻¹, l₂ * b'))
    (X Y : Kˣ × Kˣ) :
    Δπ X Y ∘ₗ boxIntertwiner q ε V₁ V₂ Vbar X Y =
      boxIntertwiner q ε V₁ V₂ Vbar X Y ∘ₗ Δπ Y X := by
  have hε2 : (ε : K) ^ 2 = 1 := by
    linear_combination (by simpa [Units.val_mul] using congr_arg Units.val hε : (ε : K) * ε = 1)
  rcases X with ⟨x, x'⟩; rcases Y with ⟨y, y'⟩
  have hz' : ε * q * ((ε * q)⁻¹ * x) * (ε * q * y')⁻¹ = ε * q⁻¹ * x * y'⁻¹ := by
    ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp; rw [hε2]
  have hp : (x * (x * y⁻¹)⁻¹, x * y⁻¹ * ((ε * q)⁻¹ * y)) = (y, (ε * q)⁻¹ * x) ∧
      (ε * q * x' * (x' * y'⁻¹)⁻¹, x' * y'⁻¹ * y') = (ε * q * y', x') ∧
      (y, (ε * q)⁻¹ * (ε * q * y')) = (y, y') ∧ (ε * q * ((ε * q)⁻¹ * x), x') = (x, x') := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
      simp only [Units.val_mul, Units.val_inv_eq_inv_val] <;> field_simp
  rw [boxIntertwiner_def]; dsimp only
  simp only [LinearMap.comp_assoc]; rw [← LinearMap.comp_assoc, hoV8, LinearMap.comp_assoc]
  congr 1; rw [← LinearMap.comp_assoc, hoV9, hp.1, hp.2.1, LinearMap.comp_assoc]
  congr 1; rw [← hz', hoV8, hp.2.2.1, hp.2.2.2]
/-- First Star-Triangle intertwiner $\hat{T}_1 = (\hat{V}_{\varepsilon\lambda y/(q x')} \otimes 1)
\hat{\overline{V}}_\lambda (\hat{V}_{\varepsilon q x'/y} \otimes 1)$. -/
def starTriangleT1 (q ε lam : Kˣ) (V₁ : Kˣ → Module.End K M₁)
    (Vbar : Kˣ → Module.End K (M₁ ⊗[K] M₂)) (X Y : Kˣ × Kˣ) : Module.End K (M₁ ⊗[K] M₂) :=
  TensorProduct.map (V₁ (ε * lam * Y.1 * (q * X.2)⁻¹)) LinearMap.id ∘ₗ
    Vbar lam ∘ₗ TensorProduct.map (V₁ (ε * q * X.2 * Y.1⁻¹)) LinearMap.id
theorem starTriangleT1_def (q ε lam : Kˣ) (V₁ : Kˣ → Module.End K M₁)
    (Vbar : Kˣ → Module.End K (M₁ ⊗[K] M₂)) (X Y : Kˣ × Kˣ) :
    starTriangleT1 q ε lam V₁ Vbar X Y =
      TensorProduct.map (V₁ (ε * lam * Y.1 * (q * X.2)⁻¹)) LinearMap.id ∘ₗ
        Vbar lam ∘ₗ TensorProduct.map (V₁ (ε * q * X.2 * Y.1⁻¹)) LinearMap.id := by rfl
/-- Second Star-Triangle intertwiner $\hat{T}_2 = \hat{\overline{V}}_{\varepsilon q x'/y}
(\hat{V}_\lambda \otimes 1) \hat{\overline{V}}_{\varepsilon\lambda y/(q x')}$. -/
def starTriangleT2 (q ε lam : Kˣ) (V₁ : Kˣ → Module.End K M₁)
    (Vbar : Kˣ → Module.End K (M₁ ⊗[K] M₂)) (X Y : Kˣ × Kˣ) : Module.End K (M₁ ⊗[K] M₂) :=
  Vbar (ε * q * X.2 * Y.1⁻¹) ∘ₗ TensorProduct.map (V₁ lam) LinearMap.id ∘ₗ
    Vbar (ε * lam * Y.1 * (q * X.2)⁻¹)
theorem starTriangleT2_def (q ε lam : Kˣ) (V₁ : Kˣ → Module.End K M₁)
    (Vbar : Kˣ → Module.End K (M₁ ⊗[K] M₂)) (X Y : Kˣ × Kˣ) :
    starTriangleT2 q ε lam V₁ Vbar X Y =
      Vbar (ε * q * X.2 * Y.1⁻¹) ∘ₗ TensorProduct.map (V₁ lam) LinearMap.id ∘ₗ
        Vbar (ε * lam * Y.1 * (q * X.2)⁻¹) := by rfl
/-- Both $\hat{T}_1$ and $\hat{T}_2$ solve the Star-Triangle intertwining equation (`ST1`). -/
theorem starTriangleT1_T2_intertwines (q ε lam : Kˣ) (hε : ε * ε = 1)
    (Δπ : (Kˣ × Kˣ) → (Kˣ × Kˣ) → Module.End K (M₁ ⊗[K] M₂))
    (V₁ : Kˣ → Module.End K M₁) (Vbar : Kˣ → Module.End K (M₁ ⊗[K] M₂))
    (hoV8 : ∀ a a' b b' : Kˣ, Δπ (a, a') (b, b') ∘ₗ Vbar (ε * q * a' * b⁻¹) =
      Vbar (ε * q * a' * b⁻¹) ∘ₗ Δπ (a, (ε * q)⁻¹ * b) (ε * q * a', b'))
    (hoV9L : ∀ a a' b b' l : Kˣ,
      Δπ (a, a') (b, b') ∘ₗ TensorProduct.map (V₁ l) LinearMap.id =
        TensorProduct.map (V₁ l) LinearMap.id ∘ₗ Δπ (a * l⁻¹, l * a') (b, b'))
    (X Y : Kˣ × Kˣ) :
    (Δπ X Y ∘ₗ starTriangleT1 q ε lam V₁ Vbar X Y =
      starTriangleT1 q ε lam V₁ Vbar X Y ∘ₗ Δπ (X.1 * lam⁻¹, X.2) (lam * Y.1, Y.2)) ∧
    (Δπ X Y ∘ₗ starTriangleT2 q ε lam V₁ Vbar X Y =
      starTriangleT2 q ε lam V₁ Vbar X Y ∘ₗ Δπ (X.1 * lam⁻¹, X.2) (lam * Y.1, Y.2)) := by
  have hε2 : (ε : K) ^ 2 = 1 := by
    linear_combination (by simpa [Units.val_mul] using congr_arg Units.val hε : (ε : K) * ε = 1)
  rcases X with ⟨x, x'⟩; rcases Y with ⟨y, y'⟩
  constructor
  · have h1 : ε * q * (ε * lam * y * (q * x')⁻¹ * x') * y⁻¹ = lam := by
      ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp; rw [hε2]
    have h2 : (x * (ε * lam * y * (q * x')⁻¹)⁻¹ * (ε * q * x' * y⁻¹)⁻¹,
        ε * q * x' * y⁻¹ * ((ε * q)⁻¹ * y)) = (x * lam⁻¹, x') := by
      ext <;> simp only [Units.val_mul, Units.val_inv_eq_inv_val] <;> field_simp
      rw [hε2]
    have h3 : ε * q * (ε * lam * y * (q * x')⁻¹ * x') = lam * y := by
      ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp; rw [hε2]
    have ho := hoV8 (x * (ε * lam * y * (q * x')⁻¹)⁻¹) (ε * lam * y * (q * x')⁻¹ * x') y y'
    rw [h1, h3] at ho; rw [starTriangleT1_def]; dsimp only
    simp only [LinearMap.comp_assoc]; rw [← LinearMap.comp_assoc, hoV9L, LinearMap.comp_assoc]
    congr 1; rw [← LinearMap.comp_assoc, ho, LinearMap.comp_assoc]; congr 1; rw [hoV9L, h2]
  · have h1 : ε * q * (lam * ((ε * q)⁻¹ * y)) * (ε * q * x')⁻¹ = ε * lam * y * (q * x')⁻¹ := by
      ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp; rw [hε2]
    have h2 : (x * lam⁻¹, (ε * q)⁻¹ * (ε * q * x')) = (x * lam⁻¹, x') ∧
        (ε * q * (lam * ((ε * q)⁻¹ * y)), y') = (lam * y, y') := by
      constructor <;> ext <;> simp only [Units.val_mul, Units.val_inv_eq_inv_val] <;> field_simp
    rw [starTriangleT2_def]; dsimp only
    simp only [LinearMap.comp_assoc]; rw [← LinearMap.comp_assoc, hoV8, LinearMap.comp_assoc]
    congr 1; rw [← LinearMap.comp_assoc, hoV9L, LinearMap.comp_assoc]
    congr 1; rw [← h1, hoV8, h2.1, h2.2]
end OpIntertwiners
/-- Factorized box $R$-matrix element (braid form, eq. `Box2`). -/
def boxR {ι : Type*} (q ε : Kˣ) (V Vbar : Kˣ → ι → ι → K) (X Y : Kˣ × Kˣ) (a b : ι × ι) : K :=
  Vbar (ε * q * X.2 * Y.1⁻¹) a.1 a.2 * V (X.1 * Y.1⁻¹) a.1 b.1 *
    V (X.2 * Y.2⁻¹) a.2 b.2 * Vbar (ε * q⁻¹ * X.1 * Y.2⁻¹) b.1 b.2
theorem boxR_def {ι : Type*} (q ε : Kˣ) (V Vbar : Kˣ → ι → ι → K) (X Y : Kˣ × Kˣ) (a b : ι × ι) :
    boxR q ε V Vbar X Y a b =
      Vbar (ε * q * X.2 * Y.1⁻¹) a.1 a.2 * V (X.1 * Y.1⁻¹) a.1 b.1 *
        V (X.2 * Y.2⁻¹) a.2 b.2 * Vbar (ε * q⁻¹ * X.1 * Y.2⁻¹) b.1 b.2 := by rfl
/-- Vertex-form box $R$-matrix $R = \hat{S} P$ obtained by permuting the output spin slots. -/
def vertexBoxR {ι : Type*} (q ε : Kˣ) (V Vbar : Kˣ → ι → ι → K) (X Y : Kˣ × Kˣ) (a b : ι × ι) :
    K := boxR q ε V Vbar X Y a (b.2, b.1)
theorem vertexBoxR_def {ι : Type*} (q ε : Kˣ) (V Vbar : Kˣ → ι → ι → K) (X Y : Kˣ × Kˣ)
    (a b : ι × ι) : vertexBoxR q ε V Vbar X Y a b = boxR q ε V Vbar X Y a (b.2, b.1) := by rfl
/-- The Star-Triangle relation (`ST2`) on a finite spin space `ι`. -/
def SatisfiesStarTriangle {ι : Type*} [Fintype ι] (S : ι → K)
    (V Vbar : Kˣ → ι → ι → K) (R : Kˣ → Kˣ → K) : Prop :=
  ∀ (u v : Kˣ) (a b c : ι),
    ∑ e : ι, V u a e * S e * Vbar (u * v) e c * V v e b =
      R u v * Vbar v a c * V (u * v) a b * Vbar u b c
theorem satisfiesStarTriangle_iff {ι : Type*} [Fintype ι] (S : ι → K)
    (V Vbar : Kˣ → ι → ι → K) (R : Kˣ → Kˣ → K) :
    SatisfiesStarTriangle S V Vbar R ↔
      ∀ (u v : Kˣ) (a b c : ι),
        ∑ e : ι, V u a e * S e * Vbar (u * v) e c * V v e b =
          R u v * Vbar v a c * V (u * v) a b * Vbar u b c := by rfl
private theorem sum3_swap_factor {ι : Type*} [Fintype ι] (A : ι → K) (f₁ f₂ f₃ : ι → ι → K) :
    ∑ c₁ : ι, ∑ c₂ : ι, ∑ c₃ : ι, ∑ e : ι, A e * f₁ c₁ e * f₂ c₂ e * f₃ c₃ e =
      ∑ e : ι, A e * (∑ c₁ : ι, f₁ c₁ e) * (∑ c₂ : ι, f₂ c₂ e) * (∑ c₃ : ι, f₃ c₃ e) := by
  conv_lhs => arg 2; ext c₁; arg 2; ext c₂; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext c₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum]
private theorem box_ybe_unit_ids (q ε : Kˣ) (hε : ε * ε = 1) (X Y Z : Kˣ × Kˣ) :
    let uL := ε * q⁻¹ * X.1 * Y.2⁻¹; let vL := ε * q * Y.2 * Z.1⁻¹
    let uR := ε * q⁻¹ * Y.1 * Z.2⁻¹; let vR := ε * q * X.2 * Y.1⁻¹
    uL * vL = X.1 * Z.1⁻¹ ∧ uR * vR = X.2 * Z.2⁻¹ ∧
    (X.1 * Y.1⁻¹) * (Y.1 * Z.1⁻¹) = X.1 * Z.1⁻¹ ∧ (X.2 * Y.2⁻¹) * vL = ε * q * X.2 * Z.1⁻¹ ∧
    uL * (Y.2 * Z.2⁻¹) = ε * q⁻¹ * X.1 * Z.2⁻¹ ∧ (X.1 * Y.1⁻¹) * uR = ε * q⁻¹ * X.1 * Z.2⁻¹ ∧
    vR * (Y.1 * Z.1⁻¹) = ε * q * X.2 * Z.1⁻¹ ∧ (X.2 * Y.2⁻¹) * (Y.2 * Z.2⁻¹) = X.2 * Z.2⁻¹ := by
  have hε2 : (ε : K) ^ 2 = 1 := by
    linear_combination (by simpa [Units.val_mul] using congr_arg Units.val hε : (ε : K) * ε = 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext; simp only [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp)
  all_goals rw [hε2]
/-- Star-Triangle implies the scaled braid Yang–Baxter relation for the box $R$-matrix (`Box2`)
via four applications of `ST2` reducing both sides to the same 6-spoke wheel sum. -/
theorem boxR_braid_ybe_scaled_of_starTriangle {ι : Type*} [Fintype ι]
    (q ε : Kˣ) (hε : ε * ε = 1) (S : ι → K) (V Vbar : Kˣ → ι → ι → K) (R : Kˣ → Kˣ → K)
    (hV : ∀ z a b, V z a b = V z b a) (hVb : ∀ z a b, Vbar z a b = Vbar z b a)
    (hST : SatisfiesStarTriangle S V Vbar R) (X Y Z : Kˣ × Kˣ) (a₁ a₂ a₃ b₁ b₂ b₃ : ι) :
    let uL := ε * q⁻¹ * X.1 * Y.2⁻¹; let vL := ε * q * Y.2 * Z.1⁻¹
    let uR := ε * q⁻¹ * Y.1 * Z.2⁻¹; let vR := ε * q * X.2 * Y.1⁻¹
    let pL := R (X.1 * Y.1⁻¹) (Y.1 * Z.1⁻¹) * R (X.2 * Y.2⁻¹) vL * R uL (Y.2 * Z.2⁻¹)
    let pR := R (X.1 * Y.1⁻¹) uR * R vR (Y.1 * Z.1⁻¹) * R (X.2 * Y.2⁻¹) (Y.2 * Z.2⁻¹)
    R uL vL * pR *
        (∑ c₁ : ι, ∑ c₂ : ι, ∑ c₃ : ι, S c₁ * S c₂ * S c₃ *
          boxR q ε V Vbar X Y (a₁, a₂) (c₁, c₂) *
          boxR q ε V Vbar X Z (c₂, a₃) (c₃, b₃) *
          boxR q ε V Vbar Y Z (c₁, c₃) (b₁, b₂)) =
      R uR vR * pL *
        (∑ d₁ : ι, ∑ d₂ : ι, ∑ d₃ : ι, S d₁ * S d₂ * S d₃ *
          boxR q ε V Vbar Y Z (a₂, a₃) (d₂, d₃) *
          boxR q ε V Vbar X Z (a₁, d₂) (b₁, d₁) *
          boxR q ε V Vbar X Y (d₁, d₃) (b₂, b₃)) := by
  set uL := ε * q⁻¹ * X.1 * Y.2⁻¹; set vL := ε * q * Y.2 * Z.1⁻¹
  set uR := ε * q⁻¹ * Y.1 * Z.2⁻¹; set vR := ε * q * X.2 * Y.1⁻¹
  set x1 := X.1 * Y.1⁻¹; set y1 := Y.1 * Z.1⁻¹; set z1 := X.1 * Z.1⁻¹
  set x2 := X.2 * Y.2⁻¹; set y2 := Y.2 * Z.2⁻¹; set z2 := X.2 * Z.2⁻¹
  set w1 := ε * q⁻¹ * X.1 * Z.2⁻¹; set w2 := ε * q * X.2 * Z.1⁻¹
  obtain ⟨hprodL, hprodR, hp1, hp2, hp3, hq1, hq2, hq3⟩ := box_ybe_unit_ids q ε hε X Y Z
  let wheel : K := Vbar vR a₁ a₂ * V z2 a₃ b₃ * Vbar uR b₁ b₂ * V z1 a₁ b₁ *
    Vbar vL a₂ a₃ * Vbar uL b₂ b₃ * ∑ e : ι, S e * Vbar y1 a₁ e * Vbar x1 b₁ e *
      V w2 a₂ e * Vbar x2 e a₃ * Vbar y2 e b₃ * V w1 e b₂
  have hLHS : R uL vL * (∑ c₁ : ι, ∑ c₂ : ι, ∑ c₃ : ι, S c₁ * S c₂ * S c₃ *
        boxR q ε V Vbar X Y (a₁, a₂) (c₁, c₂) * boxR q ε V Vbar X Z (c₂, a₃) (c₃, b₃) *
        boxR q ε V Vbar Y Z (c₁, c₃) (b₁, b₂)) = R x1 y1 * R x2 vL * R uL y2 * wheel := by
    simp only [boxR_def, Finset.mul_sum]
    trans (∑ c₁ : ι, ∑ c₂ : ι, ∑ c₃ : ι, ∑ e : ι,
      (Vbar vR a₁ a₂ * V z2 a₃ b₃ * Vbar uR b₁ b₂ * S e) *
      (V x1 a₁ c₁ * S c₁ * Vbar z1 c₁ e * V y1 c₁ b₁) *
      (V x2 a₂ c₂ * S c₂ * Vbar w2 c₂ a₃ * V vL c₂ e) *
      (V uL e c₃ * S c₃ * Vbar w1 c₃ b₃ * V y2 c₃ b₂))
    · refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ =>
        Finset.sum_congr rfl fun c₃ _ => ?_
      have htri := hST uL vL c₃ c₂ c₁
      rw [hprodL, hVb vL c₃ c₁, hV z1 c₃ c₂, hVb uL c₂ c₁] at htri
      trans ((Vbar vR a₁ a₂ * V z2 a₃ b₃ * Vbar uR b₁ b₂ * (V x1 a₁ c₁ * S c₁ * V y1 c₁ b₁) *
          (V x2 a₂ c₂ * S c₂ * Vbar w2 c₂ a₃) * (S c₃ * Vbar w1 c₃ b₃ * V y2 c₃ b₂)) *
        (R uL vL * Vbar vL c₁ c₃ * V z1 c₂ c₃ * Vbar uL c₁ c₂))
      · ring
      · rw [← htri, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        rw [hV uL c₃ e, hVb z1 e c₁, hV vL e c₂]; ring
    · rw [sum3_swap_factor]; dsimp only [wheel]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hs1 := hST x1 y1 a₁ b₁ e; rw [hp1] at hs1
      have hs2 := hST x2 vL a₂ e a₃; rw [hp2] at hs2
      have hs3 := hST uL y2 e b₂ b₃; rw [hp3] at hs3
      rw [hs1, hs2, hs3, hV w1 e b₂]; ring
  have hRHS : R uR vR * (∑ d₁ : ι, ∑ d₂ : ι, ∑ d₃ : ι, S d₁ * S d₂ * S d₃ *
        boxR q ε V Vbar Y Z (a₂, a₃) (d₂, d₃) * boxR q ε V Vbar X Z (a₁, d₂) (b₁, d₁) *
        boxR q ε V Vbar X Y (d₁, d₃) (b₂, b₃)) = R x1 uR * R vR y1 * R x2 y2 * wheel := by
    simp only [boxR_def, Finset.mul_sum]
    trans (∑ d₁ : ι, ∑ d₂ : ι, ∑ d₃ : ι, ∑ e : ι,
      (Vbar vL a₂ a₃ * V z1 a₁ b₁ * Vbar uL b₂ b₃ * S e) *
      (V x1 b₂ d₁ * S d₁ * Vbar w1 d₁ b₁ * V uR d₁ e) *
      (V vR e d₂ * S d₂ * Vbar w2 d₂ a₁ * V y1 d₂ a₂) *
      (V x2 b₃ d₃ * S d₃ * Vbar z2 d₃ e * V y2 d₃ a₃))
    · refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ =>
        Finset.sum_congr rfl fun d₃ _ => ?_
      have htri := hST uR vR d₁ d₂ d₃; rw [hprodR, hV z2 d₁ d₂] at htri
      trans ((Vbar vL a₂ a₃ * V z1 a₁ b₁ * Vbar uL b₂ b₃ * (V x1 d₁ b₂ * S d₁ * Vbar w1 b₁ d₁) *
          (V y1 a₂ d₂ * S d₂ * Vbar w2 a₁ d₂) * (V x2 d₃ b₃ * S d₃ * V y2 a₃ d₃)) *
        (R uR vR * Vbar vR d₁ d₃ * V z2 d₂ d₁ * Vbar uR d₂ d₃))
      · ring
      · rw [← htri, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        rw [hV x1 b₂ d₁, hVb w1 d₁ b₁, hV vR e d₂, hVb w2 d₂ a₁, hV y1 d₂ a₂, hV x2 b₃ d₃,
          hVb z2 d₃ e, hV y2 d₃ a₃]; ring
    · rw [sum3_swap_factor]; dsimp only [wheel]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hs1 := hST x1 uR b₂ e b₁; rw [hq1] at hs1
      have hs2 := hST vR y1 e a₂ a₁; rw [hq2] at hs2
      have hs3 := hST x2 y2 b₃ a₃ e; rw [hq3] at hs3
      rw [hs1, hs2, hs3, hVb uR b₂ b₁, hV w1 b₂ e, hVb x1 e b₁, hVb y1 e a₁, hV w2 e a₂,
        hVb vR a₂ a₁, hVb y2 b₃ e, hV z2 b₃ a₃, hVb x2 a₃ e]; ring
  dsimp only
  linear_combination (R x1 uR * R vR y1 * R x2 y2) * hLHS - (R x1 y1 * R x2 vL * R uL y2) * hRHS
/-- Exact braid Yang–Baxter equation for the box $R$-matrix (`Box2`) from Star-Triangle (`ST2`)
whenever the scalar prefactor has coboundary form $R(u, v) = \rho(u)\rho(v)/\rho(uv)$. -/
theorem boxR_braid_ybe_of_starTriangle {ι : Type*} [Fintype ι]
    (q ε : Kˣ) (hε : ε * ε = 1) (S : ι → K) (V Vbar : Kˣ → ι → ι → K) (ρ : Kˣ → K)
    (hρ : ∀ u, ρ u ≠ 0) (hV : ∀ z a b, V z a b = V z b a)
    (hVb : ∀ z a b, Vbar z a b = Vbar z b a)
    (hST : SatisfiesStarTriangle S V Vbar (fun u v => ρ u * ρ v * (ρ (u * v))⁻¹))
    (X Y Z : Kˣ × Kˣ) (a₁ a₂ a₃ b₁ b₂ b₃ : ι) :
    ∑ c₁ : ι, ∑ c₂ : ι, ∑ c₃ : ι, S c₁ * S c₂ * S c₃ *
        boxR q ε V Vbar X Y (a₁, a₂) (c₁, c₂) *
        boxR q ε V Vbar X Z (c₂, a₃) (c₃, b₃) *
        boxR q ε V Vbar Y Z (c₁, c₃) (b₁, b₂) =
      ∑ d₁ : ι, ∑ d₂ : ι, ∑ d₃ : ι, S d₁ * S d₂ * S d₃ *
        boxR q ε V Vbar Y Z (a₂, a₃) (d₂, d₃) *
        boxR q ε V Vbar X Z (a₁, d₂) (b₁, d₁) *
        boxR q ε V Vbar X Y (d₁, d₃) (b₂, b₃) := by
  have hsc := boxR_braid_ybe_scaled_of_starTriangle q ε hε S V Vbar
    (fun u v => ρ u * ρ v * (ρ (u * v))⁻¹) hV hVb hST X Y Z a₁ a₂ a₃ b₁ b₂ b₃
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := box_ybe_unit_ids q ε hε X Y Z
  dsimp only at hsc h1 h2 h3 h4 h5 h6 h7 h8; rw [h1, h2, h3, h4, h5, h6, h7, h8] at hsc
  let c := ρ (ε * q⁻¹ * X.1 * Y.2⁻¹) * ρ (ε * q * Y.2 * Z.1⁻¹) * (ρ (X.1 * Z.1⁻¹))⁻¹ *
    (ρ (X.1 * Y.1⁻¹) * ρ (ε * q⁻¹ * Y.1 * Z.2⁻¹) * (ρ (ε * q⁻¹ * X.1 * Z.2⁻¹))⁻¹ *
    (ρ (ε * q * X.2 * Y.1⁻¹) * ρ (Y.1 * Z.1⁻¹) * (ρ (ε * q * X.2 * Z.1⁻¹))⁻¹) *
    (ρ (X.2 * Y.2⁻¹) * ρ (Y.2 * Z.2⁻¹) * (ρ (X.2 * Z.2⁻¹))⁻¹))
  exact mul_left_cancel₀ (a := c) (by simp [c, hρ]) (by linear_combination hsc)
/-- Exact vertex Yang–Baxter equation $R_{12}(X,Y) R_{13}(X,Z) R_{23}(Y,Z) =
R_{23}(Y,Z) R_{13}(X,Z) R_{12}(X,Y)$ for `vertexBoxR` from Star-Triangle (`ST2`). -/
theorem vertexBoxR_ybe_of_starTriangle {ι : Type*} [Fintype ι]
    (q ε : Kˣ) (hε : ε * ε = 1) (S : ι → K) (V Vbar : Kˣ → ι → ι → K) (ρ : Kˣ → K)
    (hρ : ∀ u, ρ u ≠ 0) (hV : ∀ z a b, V z a b = V z b a)
    (hVb : ∀ z a b, Vbar z a b = Vbar z b a)
    (hST : SatisfiesStarTriangle S V Vbar (fun u v => ρ u * ρ v * (ρ (u * v))⁻¹))
    (X Y Z : Kˣ × Kˣ) (a₁ a₂ a₃ b₁ b₂ b₃ : ι) :
    ∑ c₁ : ι, ∑ c₂ : ι, ∑ c₃ : ι, S c₁ * S c₂ * S c₃ *
        vertexBoxR q ε V Vbar X Y (a₁, a₂) (c₁, c₂) *
        vertexBoxR q ε V Vbar X Z (c₁, a₃) (b₁, c₃) *
        vertexBoxR q ε V Vbar Y Z (c₂, c₃) (b₂, b₃) =
      ∑ d₁ : ι, ∑ d₂ : ι, ∑ d₃ : ι, S d₁ * S d₂ * S d₃ *
        vertexBoxR q ε V Vbar Y Z (a₂, a₃) (d₂, d₃) *
        vertexBoxR q ε V Vbar X Z (a₁, d₃) (d₁, b₃) *
        vertexBoxR q ε V Vbar X Y (d₁, d₂) (b₁, b₂) := by
  have hb := boxR_braid_ybe_of_starTriangle q ε hε S V Vbar ρ hρ hV hVb hST X Y Z
    a₁ a₂ a₃ b₃ b₂ b₁
  simp only [vertexBoxR_def]; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun c₁ _ =>
    Finset.sum_congr rfl fun c₃ _ => by ring).trans (hb.trans (Finset.sum_congr rfl fun d₁ _ => ?_))
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun d₃ _ => by ring
end Sections38_39

end Papers.arxiv_2508_12537
