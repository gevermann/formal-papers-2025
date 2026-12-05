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
public import Papers.arxiv_2508_12537.SpecialFunctions
public import Papers.arxiv_2508_12537.VForm
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Fock Space Representation and $\mathbb{V}$-Form (Sections 4.1–4.2)

Formalization of Sections 4.1 and 4.2 of Sergey Sergeev, *On algebraic structures underlying the
rational Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean axioms:

- **Section 4.1 (`MyFock`)**: The Fock space representation $\phi_{\omega,\lambda}$ on
  $\mathbb{N} \to \mathbb{C}$, occupation basis $|a\rangle$, and ladder creation/annihilation
  identities.
- **Section 4.2 ($\mathbb{V}$-form of $\mathbb{F}$)**: The unbounded difference equation
  (`E2-3`), finite $(N+1)$-dimensional truncations of types `(I)`, `(II)`, and `(III)` (including
  the exact `(I)` $\leftrightarrow$ `(II)` sign-flip equivalence and `(III)` even/odd $N$ spectral
  divergence), the $\mathbb{V}$-basis matrix elements $\langle \lambda, a | \mu, m \rangle$ and
  $\langle \mu, m | \lambda, a \rangle$ (`PsiF`) with $O(\|q\|^N)$ boundary asymptotics,
  orthogonality and completeness (`Fnorm`), basis-change formulas (`VF1`), Definition 4.1
  (`FVdef`), and Fubini associativity.
-/

public section

namespace Papers.arxiv_2508_12537

open Complex TauCeti QCalculus

/-! ### Section 4.1: Basic Definitions of the Fock Space Representation -/

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [sq, ← Complex.cpow_add _ _ hz]; norm_num

private lemma norm_sq_lt_one {q : ℂ} (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; have h0 : 0 ≤ ‖q‖ := norm_nonneg q; nlinarith

private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    1 - q ^ n ≠ 0 := by
  intro h
  have h1 : ‖q ^ n‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  have h2 : ‖q ^ n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hn
  linarith

private lemma cpow_half_ne_zero {z : ℂ} (hz : z ≠ 0) : z ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h
  have h2 : (z ^ (1 / 2 : ℂ)) ^ 2 = 0 := by rw [h]; simp
  rw [cpow_half_sq] at h2; exact hz h2

private lemma qPochhammer_self_ne_zero {Q : ℂ} (hQ : ‖Q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer Q Q n ≠ 0 := by
  rw [qPochhammer_ne_zero_iff]
  intro k _ h
  have hn : ‖Q * Q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hQ.le) (norm_nonneg _))
      (by simpa using hQ)
  rw [h, norm_one] at hn; exact lt_irrefl 1 hn

private def fockDiag (c : ℕ → ℂ) : Module.End ℂ (ℕ → ℂ) :=
  { toFun := fun f a => c a * f a, map_add' := fun _ _ => by ext a; simp [mul_add]
    map_smul' := fun _ _ => by ext a; simp [mul_left_comm] }

private def fockRaise (c : ℕ → ℂ) : Module.End ℂ (ℕ → ℂ) :=
  { toFun := fun f a => match a with | 0 => 0 | n + 1 => c n * f n
    map_add' := fun _ _ => by ext a; cases a <;> simp [mul_add]
    map_smul' := fun _ _ => by ext a; cases a <;> simp [mul_left_comm] }

private def fockLower (c : ℕ → ℂ) : Module.End ℂ (ℕ → ℂ) :=
  { toFun := fun f a => c a * f (a + 1), map_add' := fun _ _ => by ext a; simp [mul_add]
    map_smul' := fun _ _ => by ext a; simp [mul_left_comm] }

/-- Occupation-number basis vector $|a\rangle$ in $\mathbb{N} \to \mathbb{C}$
(Section 4.1, eq. `MyFock`). -/
def fockBasisVec (a : ℕ) : ℕ → ℂ := fun b => if b = a then 1 else 0

theorem fockBasisVec_def (a : ℕ) :
    fockBasisVec a = fun b => if b = a then 1 else 0 := by rfl

@[simp]
theorem fockBasisVec_apply (a b : ℕ) :
    fockBasisVec a b = if b = a then 1 else 0 := by rfl

theorem fockBasisVec_self (a : ℕ) : fockBasisVec a a = 1 := by simp

theorem fockBasisVec_ne {a b : ℕ} (h : b ≠ a) : fockBasisVec a b = 0 := by
  simp [h]

/-- Diagonal operator $\phi_{\omega,\lambda}(\mathcal{K}) |a\rangle = \omega q^{a+1/2} |a\rangle$
on $\mathbb{N} \to \mathbb{C}$ (Section 4.1, eq. `MyFock`). -/
def fockK (qh ω : ℂ) : Module.End ℂ (ℕ → ℂ) :=
  fockDiag (fun a => ω * qh * (qh ^ 2) ^ a)

theorem fockK_apply_fn (qh ω : ℂ) (f : ℕ → ℂ) :
    fockK qh ω f = fun a => ω * qh * (qh ^ 2) ^ a * f a := by rfl

@[simp]
theorem fockK_apply (qh ω : ℂ) (f : ℕ → ℂ) (a : ℕ) :
    fockK qh ω f a = ω * qh * (qh ^ 2) ^ a * f a := by rfl

/-- Diagonal operator $\phi_{\omega,\lambda}(\mathcal{K}') |a\rangle =
\omega^{-1} q^{a+1/2} |a\rangle$ on $\mathbb{N} \to \mathbb{C}$ (Section 4.1, eq. `MyFock`). -/
noncomputable def fockKPrime (qh ω : ℂ) : Module.End ℂ (ℕ → ℂ) :=
  fockDiag (fun a => ω⁻¹ * qh * (qh ^ 2) ^ a)

theorem fockKPrime_apply_fn (qh ω : ℂ) (f : ℕ → ℂ) :
    fockKPrime qh ω f = fun a => ω⁻¹ * qh * (qh ^ 2) ^ a * f a := by rfl

@[simp]
theorem fockKPrime_apply (qh ω : ℂ) (f : ℕ → ℂ) (a : ℕ) :
    fockKPrime qh ω f a = ω⁻¹ * qh * (qh ^ 2) ^ a * f a := by rfl

/-- Central diagonal scale $\mathcal{K}_0 |a\rangle = q^{a+1/2} |a\rangle$ on
$\mathbb{N} \to \mathbb{C}$. -/
def fockK0 (qh : ℂ) : Module.End ℂ (ℕ → ℂ) :=
  fockDiag (fun a => qh * (qh ^ 2) ^ a)

theorem fockK0_apply_fn (qh : ℂ) (f : ℕ → ℂ) :
    fockK0 qh f = fun a => qh * (qh ^ 2) ^ a * f a := by rfl

@[simp]
theorem fockK0_apply (qh : ℂ) (f : ℕ → ℂ) (a : ℕ) :
    fockK0 qh f a = qh * (qh ^ 2) ^ a * f a := by rfl

/-- Invertible operator unit for $\mathcal{K}_0$ when $q^{1/2} \neq 0$. -/
noncomputable def fockK0Unit (qh : ℂ) (hqh0 : qh ≠ 0) : (Module.End ℂ (ℕ → ℂ))ˣ where
  val := fockK0 qh
  inv := fockDiag (fun a => (qh * (qh ^ 2) ^ a)⁻¹)
  val_inv := by
    ext f a
    have hne : qh * (qh ^ 2) ^ a ≠ 0 := mul_ne_zero hqh0 (pow_ne_zero a (pow_ne_zero 2 hqh0))
    change qh * (qh ^ 2) ^ a * ((qh * (qh ^ 2) ^ a)⁻¹ * f a) = f a
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  inv_val := by
    ext f a
    have hne : qh * (qh ^ 2) ^ a ≠ 0 := mul_ne_zero hqh0 (pow_ne_zero a (pow_ne_zero 2 hqh0))
    change (qh * (qh ^ 2) ^ a)⁻¹ * (qh * (qh ^ 2) ^ a * f a) = f a
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

@[simp]
theorem fockK0Unit_val (qh : ℂ) (hqh0 : qh ≠ 0) :
    ((fockK0Unit qh hqh0 : (Module.End ℂ (ℕ → ℂ))ˣ) : Module.End ℂ (ℕ → ℂ)) = fockK0 qh := by
  rfl

@[simp]
theorem fockK0Unit_inv_apply (qh : ℂ) (hqh0 : qh ≠ 0) (f : ℕ → ℂ) (a : ℕ) :
    (((fockK0Unit qh hqh0)⁻¹ : (Module.End ℂ (ℕ → ℂ))ˣ) : Module.End ℂ (ℕ → ℂ)) f a =
      (qh * (qh ^ 2) ^ a)⁻¹ * f a := by rfl

/-- Raising operator $\phi_{\omega,\lambda}(\mathcal{E}^+) |a\rangle =
\lambda^{-1} \sqrt{1 - q^{2a+2}} |a+1\rangle$ (Section 4.1, eq. `MyFock`). -/
noncomputable def fockEPlus (q lam : ℂ) : Module.End ℂ (ℕ → ℂ) :=
  fockRaise (fun a => lam⁻¹ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ))

@[simp]
theorem fockEPlus_apply_zero (q lam : ℂ) (f : ℕ → ℂ) :
    fockEPlus q lam f 0 = 0 := by rfl

@[simp]
theorem fockEPlus_apply_succ (q lam : ℂ) (f : ℕ → ℂ) (a : ℕ) :
    fockEPlus q lam f (a + 1) = lam⁻¹ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) * f a := by rfl

/-- Lowering operator $\phi_{\omega,\lambda}(\mathcal{E}^-) |a\rangle =
\lambda \sqrt{1 - q^{2a}} |a-1\rangle$ (Section 4.1, eq. `MyFock`). -/
noncomputable def fockEMinus (q lam : ℂ) : Module.End ℂ (ℕ → ℂ) :=
  fockLower (fun a => lam * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ))

theorem fockEMinus_apply_fn (q lam : ℂ) (f : ℕ → ℂ) :
    fockEMinus q lam f = fun a => lam * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) * f (a + 1) := by
  rfl

@[simp]
theorem fockEMinus_apply (q lam : ℂ) (f : ℕ → ℂ) (a : ℕ) :
    fockEMinus q lam f a = lam * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) * f (a + 1) := by rfl

/-- The `RepTuple` for the Fock space representation $\phi_{\omega,\lambda}$ on
$\mathbb{N} \to \mathbb{C}$ (Section 4.1, eq. `MyFock`). -/
noncomputable def fockRepTuple {q qh ω lam : ℂ} (hqh : qh ^ 2 = q) (hqh0 : qh ≠ 0)
    (hω : ω ≠ 0) (hlam : lam ≠ 0) :
    GenQOscillator.RepTuple (Units.mk0 q (by rw [← hqh]; exact pow_ne_zero 2 hqh0))
      (Module.End ℂ (ℕ → ℂ)) where
  ep := fockEPlus q lam
  em := fockEMinus q lam
  k := fockK qh ω
  kp := fockKPrime qh ω
  k_ep := by
    ext f a; cases a with
    | zero => simp [fockK_apply, fockEPlus_apply_zero]
    | succ n =>
      simp only [mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        Units.val_mk0, fockK_apply, fockEPlus_apply_succ, ← hqh, pow_succ]
      ring
  k_em := by
    have hq : q ≠ 0 := by rw [← hqh]; exact pow_ne_zero 2 hqh0
    ext f a
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0, fockK_apply, fockEMinus_apply, ← hqh, pow_succ]
    field_simp [hq, hqh0]
  kp_ep := by
    ext f a; cases a with
    | zero => simp [fockKPrime_apply, fockEPlus_apply_zero]
    | succ n =>
      simp only [mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        Units.val_mk0, fockKPrime_apply, fockEPlus_apply_succ, ← hqh, pow_succ]
      ring
  kp_em := by
    have hq : q ≠ 0 := by rw [← hqh]; exact pow_ne_zero 2 hqh0
    ext f a
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0, fockKPrime_apply, fockEMinus_apply, ← hqh, pow_succ]
    field_simp [hq, hqh0]
  k_kp := by ext f a; simp only [mul_apply_eq_comp, fockK_apply, fockKPrime_apply]; ring
  ep_em := by
    have hq : q ≠ 0 := by rw [← hqh]; exact pow_ne_zero 2 hqh0
    ext f a; cases a with
    | zero =>
      simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
        fockEPlus_apply_zero, fockK_apply, fockKPrime_apply, pow_zero, mul_one]
      rw [← hqh]; field_simp [hqh0, hω]; ring
    | succ a =>
      simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
        fockEPlus_apply_succ, fockEMinus_apply, fockK_apply, fockKPrime_apply]
      have hmul : lam⁻¹ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) *
          (lam * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ)) = 1 - q ^ (2 * a + 2) := by
        calc _ = (lam⁻¹ * lam) * ((1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ)) ^ 2 := by ring
          _ = 1 - q ^ (2 * a + 2) := by rw [inv_mul_cancel₀ hlam, one_mul, cpow_half_sq]
      have hkkp : ω * qh * (qh ^ 2) ^ (a + 1) * (ω⁻¹ * qh * (qh ^ 2) ^ (a + 1)) =
          q * q ^ (2 * a + 2) := by
        rw [← hqh, ← pow_mul, ← pow_mul]
        have h1 : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω
        have hexp : qh ^ (2 * (a + 1)) * qh ^ (2 * (a + 1)) = qh ^ (2 * (2 * a + 2)) := by
          rw [← pow_add]; congr 1; ring
        calc ω * qh * qh ^ (2 * (a + 1)) * (ω⁻¹ * qh * qh ^ (2 * (a + 1)))
            = (ω * ω⁻¹) * (qh * qh) * (qh ^ (2 * (a + 1)) * qh ^ (2 * (a + 1))) := by ring
          _ = qh ^ 2 * qh ^ (2 * (2 * a + 2)) := by rw [h1, one_mul, ← sq, hexp]
      rw [← mul_assoc, hmul, ← mul_assoc (ω * qh * (qh ^ 2) ^ (a + 1)), hkkp]
      field_simp [hq]
  em_ep := by
    ext f a
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Units.val_mk0, fockEMinus_apply,
      fockEPlus_apply_succ, fockK_apply, fockKPrime_apply]
    have hmul : lam * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) *
        (lam⁻¹ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ)) = 1 - q ^ (2 * a + 2) := by
      calc _ = (lam * lam⁻¹) * ((1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ)) ^ 2 := by ring
        _ = 1 - q ^ (2 * a + 2) := by rw [mul_inv_cancel₀ hlam, one_mul, cpow_half_sq]
    have hkkp : q * (ω * qh * (qh ^ 2) ^ a * (ω⁻¹ * qh * (qh ^ 2) ^ a)) = q ^ (2 * a + 2) := by
      rw [← hqh, ← pow_mul]
      have h1 : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω
      linear_combination qh ^ 2 * (qh ^ (2 * a) * qh ^ (2 * a)) * (qh * qh) * h1
    rw [show lam * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) *
        (lam⁻¹ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) * f a) =
        (lam * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) *
          (lam⁻¹ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ))) * f a by ring, hmul,
      show q * (ω * qh * (qh ^ 2) ^ a * (ω⁻¹ * qh * (qh ^ 2) ^ a * f a)) =
        (q * (ω * qh * (qh ^ 2) ^ a * (ω⁻¹ * qh * (qh ^ 2) ^ a))) * f a by ring, hkkp]
    ring

/-- The Fock space algebra homomorphism $\phi_{\omega,\lambda} : \mathcal{O}_q[\mathcal{K},
\mathcal{K}'] \to \mathrm{End}(\mathbb{N} \to \mathbb{C})$ (Section 4.1, eq. `MyFock`). -/
noncomputable def fockHom {q qh ω lam : ℂ} (hqh : qh ^ 2 = q) (hqh0 : qh ≠ 0)
    (hω : ω ≠ 0) (hlam : lam ≠ 0) :
    GenQOscillator ℂ (Units.mk0 q (by rw [← hqh]; exact pow_ne_zero 2 hqh0)) →ₐ[ℂ]
      Module.End ℂ (ℕ → ℂ) :=
  GenQOscillator.lift (fockRepTuple hqh hqh0 hω hlam)

theorem fockHom_def {q qh ω lam : ℂ} (hqh : qh ^ 2 = q) (hqh0 : qh ≠ 0)
    (hω : ω ≠ 0) (hlam : lam ≠ 0) :
    fockHom hqh hqh0 hω hlam = GenQOscillator.lift (fockRepTuple hqh hqh0 hω hlam) := by rfl

@[simp]
theorem fockHom_ePlus {q qh ω lam : ℂ} (hqh : qh ^ 2 = q) (hqh0 : qh ≠ 0)
    (hω : ω ≠ 0) (hlam : lam ≠ 0) :
    fockHom hqh hqh0 hω hlam (GenQOscillator.ePlus ℂ _) = fockEPlus q lam :=
  GenQOscillator.lift_ePlus _

@[simp]
theorem fockHom_eMinus {q qh ω lam : ℂ} (hqh : qh ^ 2 = q) (hqh0 : qh ≠ 0)
    (hω : ω ≠ 0) (hlam : lam ≠ 0) :
    fockHom hqh hqh0 hω hlam (GenQOscillator.eMinus ℂ _) = fockEMinus q lam :=
  GenQOscillator.lift_eMinus _

@[simp]
theorem fockHom_kGen {q qh ω lam : ℂ} (hqh : qh ^ 2 = q) (hqh0 : qh ≠ 0)
    (hω : ω ≠ 0) (hlam : lam ≠ 0) :
    fockHom hqh hqh0 hω hlam (GenQOscillator.kGen ℂ _) = fockK qh ω :=
  GenQOscillator.lift_kGen _

@[simp]
theorem fockHom_kPrime {q qh ω lam : ℂ} (hqh : qh ^ 2 = q) (hqh0 : qh ≠ 0)
    (hω : ω ≠ 0) (hlam : lam ≠ 0) :
    fockHom hqh hqh0 hω hlam (GenQOscillator.kPrime ℂ _) = fockKPrime qh ω :=
  GenQOscillator.lift_kPrime _

theorem fock_kGen_basisVec (qh ω : ℂ) (a : ℕ) :
    fockK qh ω (fockBasisVec a) = (ω * qh * (qh ^ 2) ^ a) • fockBasisVec a := by
  ext b; by_cases hb : b = a <;> simp [hb]

theorem fock_kPrime_basisVec (qh ω : ℂ) (a : ℕ) :
    fockKPrime qh ω (fockBasisVec a) = (ω⁻¹ * qh * (qh ^ 2) ^ a) • fockBasisVec a := by
  ext b; by_cases hb : b = a <;> simp [hb]

theorem fock_ePlus_basisVec (q lam : ℂ) (a : ℕ) :
    fockEPlus q lam (fockBasisVec a) =
      (lam⁻¹ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ)) • fockBasisVec (a + 1) := by
  ext b; cases b with
  | zero => simp
  | succ b => by_cases hb : b = a <;> simp [hb]

theorem fock_eMinus_basisVec_zero (q lam : ℂ) :
    fockEMinus q lam (fockBasisVec 0) = 0 := by
  ext b; simp

theorem fock_eMinus_basisVec_succ (q lam : ℂ) (a : ℕ) :
    fockEMinus q lam (fockBasisVec (a + 1)) =
      (lam * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ)) • fockBasisVec a := by
  ext b; by_cases hb : b = a <;> simp [hb]

/-- Branch-cut-clean square root $\sqrt{(q^2; q^2)_a} := \prod_{k=0}^{a-1} (1 - q^{2k+2})^{1/2}$
for the Fock space representation (Section 4.1). -/
noncomputable def fockSqrtPoch (q : ℂ) (a : ℕ) : ℂ :=
  ∏ k ∈ Finset.range a, (1 - q ^ (2 * k + 2)) ^ (1 / 2 : ℂ)

theorem fockSqrtPoch_def (q : ℂ) (a : ℕ) :
    fockSqrtPoch q a = ∏ k ∈ Finset.range a, (1 - q ^ (2 * k + 2)) ^ (1 / 2 : ℂ) := by rfl

@[simp]
theorem fockSqrtPoch_zero (q : ℂ) : fockSqrtPoch q 0 = 1 := by simp [fockSqrtPoch_def]

theorem fockSqrtPoch_succ (q : ℂ) (a : ℕ) :
    fockSqrtPoch q (a + 1) = fockSqrtPoch q a * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) := by
  rw [fockSqrtPoch_def, Finset.prod_range_succ, fockSqrtPoch_def]

theorem fockSqrtPoch_sq (q : ℂ) (a : ℕ) :
    fockSqrtPoch q a ^ 2 = TauCeti.qPochhammer (q ^ 2) (q ^ 2) a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [fockSqrtPoch_succ, mul_pow, ih, cpow_half_sq, qPochhammer_succ, ← pow_mul, ← pow_add]
    congr 2; ring

theorem fockSqrtPoch_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (a : ℕ) :
    fockSqrtPoch q a ≠ 0 := by
  intro h
  have hsq : fockSqrtPoch q a ^ 2 = 0 := by rw [h]; simp
  rw [fockSqrtPoch_sq] at hsq
  exact qPochhammer_self_ne_zero (norm_sq_lt_one hq) a hsq

/-- Raising ladder formula $(\mu \mathcal{E}^+)^a |0\rangle =
(\mu/\lambda)^a \sqrt{(q^2; q^2)_a} |a\rangle$ (Section 4.1, eq. 4.4). -/
theorem fock_ladder_ket (q lam mu : ℂ) (a : ℕ) :
    ((mu • fockEPlus q lam) ^ a) (fockBasisVec 0) =
      ((mu / lam) ^ a * fockSqrtPoch q a) • fockBasisVec a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.smul_apply,
      fock_ePlus_basisVec, smul_smul, smul_smul, fockSqrtPoch_succ, pow_succ]
    congr 1; ring

/-- Lowering ladder formula $\langle 0 | (\mu^{-1} \mathcal{E}^-)^a |f\rangle =
(\lambda/\mu)^a \sqrt{(q^2; q^2)_a} f_a$ (Section 4.1, eq. 4.4). -/
theorem fock_ladder_bra (q lam mu : ℂ) (a : ℕ) (f : ℕ → ℂ) :
    ((mu⁻¹ • fockEMinus q lam) ^ a) f 0 =
      (lam / mu) ^ a * fockSqrtPoch q a * f a := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      fockEMinus_apply, fockSqrtPoch_succ, pow_succ]
    ring

/-! ### Section 4.2: $\mathbb{V}$-form, Truncations, Orthogonality, Completeness, and Def. 4.1 -/

/-- The Fock-space difference eigenvalue equation $\langle a | \mathcal{H}(\mu) |\psi\rangle =
h \langle a | \psi\rangle$ (Section 4.2, eq. `E2-3`). -/
def fockEigEq (qh lam mu h : ℂ) (psi : ℕ → ℂ) : Prop :=
  ∀ a : ℕ,
    qh⁻¹ * (qh ^ 2)⁻¹ ^ a *
      ((lam / mu) * (1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ) * psi (a + 1) -
        if a = 0 then 0 else
          (mu / lam) * (1 - (qh ^ 2) ^ (2 * a)) ^ (1 / 2 : ℂ) * psi (a - 1)) = h * psi a

theorem fockEigEq_iff (qh lam mu h : ℂ) (psi : ℕ → ℂ) :
    fockEigEq qh lam mu h psi ↔
      ∀ a : ℕ,
        qh⁻¹ * (qh ^ 2)⁻¹ ^ a *
          ((lam / mu) * (1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ) * psi (a + 1) -
            if a = 0 then 0 else
              (mu / lam) * (1 - (qh ^ 2) ^ (2 * a)) ^ (1 / 2 : ℂ) * psi (a - 1)) = h * psi a := by
  rfl

/-- Equivalence between `fockEigEq` (`E2-3`) and the `VForm.opH` eigenvalue equation on
$\mathbb{N} \to \mathbb{C}$. -/
theorem fockEigEq_iff_opH {q qh : ℂ} (hqh : qh ^ 2 = q) (hqh0 : qh ≠ 0)
    (ω lam mu : ℂˣ) (h : ℂ) (psi : ℕ → ℂ) :
    opH (fockRepTuple hqh hqh0 ω.ne_zero lam.ne_zero) (fockK0Unit qh hqh0) mu psi = h • psi ↔
      fockEigEq qh lam mu h psi := by
  rw [fockEigEq_iff, funext_iff]
  refine forall_congr' fun a => ?_
  simp only [opH_def, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fockK0Unit_inv_apply, Units.val_inv_eq_inv_val]
  cases a with
  | zero =>
    simp only [fockRepTuple, fockEMinus_apply, fockEPlus_apply_zero, mul_zero, sub_zero,
      pow_zero, mul_one, hqh, ↓reduceIte]
    have hL : qh⁻¹ * ((mu : ℂ)⁻¹ * ((lam : ℂ) * (1 - q ^ 2) ^ (1 / 2 : ℂ) * psi 1)) =
        qh⁻¹ * 1 * ((lam / mu : ℂ) * (1 - q ^ 2) ^ (1 / 2 : ℂ) * psi 1 - 0) := by
      rw [div_eq_mul_inv]; ring
    rw [hL]; simp only [mul_one, sub_zero, zero_add]
  | succ a =>
    simp only [fockRepTuple, fockEMinus_apply, fockEPlus_apply_succ, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hqh]
    have hinv : (qh * q ^ (a + 1))⁻¹ = qh⁻¹ * (q⁻¹) ^ (a + 1) := by
      rw [mul_inv, inv_pow]
    have hL : (qh * q ^ (a + 1))⁻¹ *
        ((mu : ℂ)⁻¹ * ((lam : ℂ) * (1 - q ^ (2 * (a + 1) + 2)) ^ (1 / 2 : ℂ) * psi (a + 2)) -
          (mu : ℂ) * ((lam : ℂ)⁻¹ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) * psi a)) =
        qh⁻¹ * (q⁻¹) ^ (a + 1) *
          ((lam / mu : ℂ) * (1 - q ^ (2 * (a + 1) + 2)) ^ (1 / 2 : ℂ) * psi (a + 2) -
            (mu / lam : ℂ) * (1 - q ^ (2 * (a + 1))) ^ (1 / 2 : ℂ) * psi a) := by
      rw [hinv]; simp only [div_eq_mul_inv, show 2 * (a + 1) = 2 * a + 2 by ring]; ring
    rw [hL]

/-- Three boundary regularization choices `(I)`, `(II)`, `(III)` for the finite $(N+1)$-dimensional
truncation of $\mathcal{H}(\mu)$ (Section 4.2, eq. 4.8). -/
inductive FockTruncType : Type
  | typeI
  | typeII
  | typeIII
  deriving DecidableEq

/-- Finite $(N+1)$-dimensional truncated operator $\mathcal{H}_N$ on `Fin (N + 1) → ℂ`
(Section 4.2, eq. 4.8). -/
noncomputable def fockTruncH (N : ℕ) (ty : FockTruncType) (qh lam mu : ℂ) :
    Module.End ℂ (Fin (N + 1) → ℂ) where
  toFun psi i :=
    let q := qh ^ 2
    let lower := if h0 : 0 < i.1 then
      (mu / lam) * (1 - q ^ (2 * i.1)) ^ (1 / 2 : ℂ) * psi ⟨i.1 - 1, by omega⟩ else 0
    let upper := if hlt : i.1 + 1 < N + 1 then
      (lam / mu) * (1 - q ^ (2 * i.1 + 2)) ^ (1 / 2 : ℂ) * psi ⟨i.1 + 1, hlt⟩
    else
      let bnd := match ty with
        | .typeI => (mu / lam) * psi i
        | .typeII => -(mu / lam) * psi i
        | .typeIII => 0
      (lam / mu) * (1 - q ^ (2 * i.1 + 2)) ^ (1 / 2 : ℂ) * bnd
    qh⁻¹ * q⁻¹ ^ i.1 * (upper - lower)
  map_add' psi phi := by
    ext i; dsimp only [Pi.add_apply]
    by_cases hlt : i.1 + 1 < N + 1 <;> by_cases h0 : 0 < i.1
    · simp only [hlt, h0, ↓reduceDIte]; ring
    · simp only [hlt, h0, ↓reduceDIte]; ring
    · cases ty <;> simp only [hlt, h0, ↓reduceDIte] <;> ring
    · cases ty <;> simp only [hlt, h0, ↓reduceDIte] <;> ring
  map_smul' c psi := by
    ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases hlt : i.1 + 1 < N + 1 <;> by_cases h0 : 0 < i.1
    · simp only [hlt, h0, ↓reduceDIte]; ring
    · simp only [hlt, h0, ↓reduceDIte]; ring
    · cases ty <;> simp only [hlt, h0, ↓reduceDIte] <;> ring
    · cases ty <;> simp only [hlt, h0, ↓reduceDIte] <;> ring

theorem fockTruncH_apply (N : ℕ) (ty : FockTruncType) (qh lam mu : ℂ)
    (psi : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    fockTruncH N ty qh lam mu psi i =
      qh⁻¹ * (qh ^ 2)⁻¹ ^ i.1 *
        ((if hlt : i.1 + 1 < N + 1 then
            (lam / mu) * (1 - (qh ^ 2) ^ (2 * i.1 + 2)) ^ (1 / 2 : ℂ) * psi ⟨i.1 + 1, hlt⟩
          else
            (lam / mu) * (1 - (qh ^ 2) ^ (2 * i.1 + 2)) ^ (1 / 2 : ℂ) *
              (match ty with
              | .typeI => (mu / lam) * psi i
              | .typeII => -(mu / lam) * psi i
              | .typeIII => 0)) -
          (if 0 < i.1 then
            (mu / lam) * (1 - (qh ^ 2) ^ (2 * i.1)) ^ (1 / 2 : ℂ) * psi ⟨i.1 - 1, by omega⟩
          else 0)) := by rfl

/-- Sign-flip linear equivalence $\psi_a \mapsto (-1)^a \psi_a$ on `Fin (N + 1) → ℂ`
relating truncations `(I)` and `(II)` (Section 4.2 footnote). -/
def fockTruncSignFlip (N : ℕ) : (Fin (N + 1) → ℂ) ≃ₗ[ℂ] (Fin (N + 1) → ℂ) where
  toFun psi i := (-1 : ℂ) ^ i.1 * psi i
  invFun psi i := (-1 : ℂ) ^ i.1 * psi i
  map_add' _ _ := by ext i; dsimp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv psi := by
    ext i; dsimp only
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  right_inv psi := by
    ext i; dsimp only
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

@[simp]
theorem fockTruncSignFlip_apply (N : ℕ) (psi : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    fockTruncSignFlip N psi i = (-1 : ℂ) ^ i.1 * psi i := by rfl

/-- Exact conjugation equivalence between type `(I)` and type `(II)` truncations: flipping
signs negates $\mathcal{H}_N$ (Section 4.2, eq. 4.8 and footnote). -/
theorem fockTruncH_typeII_conj_typeI (N : ℕ) (qh lam mu : ℂ) (psi : Fin (N + 1) → ℂ) :
    fockTruncH N .typeII qh lam mu (fockTruncSignFlip N psi) =
      -fockTruncSignFlip N (fockTruncH N .typeI qh lam mu psi) := by
  ext i
  rw [Pi.neg_apply, fockTruncSignFlip_apply, fockTruncH_apply, fockTruncH_apply]
  simp only [fockTruncSignFlip_apply]
  split_ifs with hlt h0
  · rw [show (-1 : ℂ) ^ (i.1 + 1) = -(-1 : ℂ) ^ i.1 by rw [pow_succ]; ring]
    rw [show (-1 : ℂ) ^ i.1 = -(-1 : ℂ) ^ (i.1 - 1) by
      have : i.1 = (i.1 - 1) + 1 := by omega
      nth_rw 1 [this]; rw [pow_succ]; ring]
    ring
  · rw [show (-1 : ℂ) ^ (i.1 + 1) = -(-1 : ℂ) ^ i.1 by rw [pow_succ]; ring]; ring
  · rw [show (-1 : ℂ) ^ i.1 = -(-1 : ℂ) ^ (i.1 - 1) by
      have : i.1 = (i.1 - 1) + 1 := by omega
      nth_rw 1 [this]; rw [pow_succ]; ring]
    ring
  · ring

theorem fockTruncH_typeI_iff_typeII_eigen (N : ℕ) (qh lam mu h : ℂ) (psi : Fin (N + 1) → ℂ) :
    fockTruncH N .typeI qh lam mu psi = h • psi ↔
      fockTruncH N .typeII qh lam mu (fockTruncSignFlip N psi) =
        (-h) • fockTruncSignFlip N psi := by
  rw [fockTruncH_typeII_conj_typeI]
  constructor
  · intro heq; rw [heq, map_smul, neg_smul]
  · intro heq
    apply (fockTruncSignFlip N).injective
    apply neg_injective
    rw [heq, map_smul, neg_smul]

/-- For type `(III)` at $N = 0$ (even), the truncated operator vanishes identically, so $0$ is
its unique eigenvalue (Section 4.2, eq. 4.8). -/
theorem fockTruncH_typeIII_zero (qh lam mu : ℂ) :
    fockTruncH 0 .typeIII qh lam mu = 0 := by
  ext psi i
  simp [fockTruncH_apply]

/-- For type `(III)` at $N = 1$ (odd), the eigenvalue equation has spectrum
$h^2 = 1 - q^{-2}$, which is disjoint from $0$ whenever $q^2 \neq 1$, demonstrating the
even/odd spectral divergence of choice `(III)` (Section 4.2, item `(III)`). -/
theorem fockTruncH_typeIII_one_eigen {qh lam mu h : ℂ} (hqh : qh ≠ 0) (hlam : lam ≠ 0)
    (hmu : mu ≠ 0) (hq2 : (qh ^ 2) ^ 2 ≠ 1) {psi : Fin 2 → ℂ} (hpsi : psi ≠ 0)
    (heig : fockTruncH 1 .typeIII qh lam mu psi = h • psi) :
    h ^ 2 = 1 - (qh ^ 2) ^ (-2 : ℤ) := by
  have h0 : qh⁻¹ * (lam / mu * (1 - (qh ^ 2) ^ 2) ^ (1 / 2 : ℂ) * psi 1) = h * psi 0 := by
    simpa [fockTruncH_apply] using congr_fun heig 0
  have h1 : qh⁻¹ * (qh ^ 2)⁻¹ *
      -(mu / lam * (1 - (qh ^ 2) ^ 2) ^ (1 / 2 : ℂ) * psi 0) = h * psi 1 := by
    simpa [fockTruncH_apply] using congr_fun heig 1
  have hsq_ne : (1 - (qh ^ 2) ^ 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_half_ne_zero (sub_ne_zero.mpr (Ne.symm hq2))
  have hp0 : psi 0 ≠ 0 := by
    intro hp0
    rw [hp0, mul_zero] at h0
    have hp1 : psi 1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h0)).resolve_left
        (mul_ne_zero (inv_ne_zero hqh) (div_ne_zero hlam hmu)))).resolve_left hsq_ne
    apply hpsi; ext i; fin_cases i <;> assumption
  have hp1 : psi 1 ≠ 0 := by
    intro hp1
    rw [hp1, mul_zero] at h1
    have hzero : psi 0 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1)).resolve_left
        (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero hqh)
          (inv_ne_zero (pow_ne_zero 2 hqh))) (div_ne_zero hmu hlam))))).resolve_left hsq_ne
    exact hp0 hzero
  have hprod := congr_arg₂ (· * ·) h0 h1
  have hqpow : (qh ^ 2) ^ (-2 : ℤ) = ((qh ^ 2) ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  rw [hqpow]
  have hp01 : psi 0 * psi 1 ≠ 0 := mul_ne_zero hp0 hp1
  have hleft : qh⁻¹ * (lam / mu * (1 - (qh ^ 2) ^ 2) ^ (1 / 2 : ℂ) * psi 1) *
      (qh⁻¹ * (qh ^ 2)⁻¹ * -(mu / lam * (1 - (qh ^ 2) ^ 2) ^ (1 / 2 : ℂ) * psi 0)) =
      (1 - ((qh ^ 2) ^ 2)⁻¹) * (psi 0 * psi 1) := by
    have hs : ((1 - (qh ^ 2) ^ 2) ^ (1 / 2 : ℂ)) * ((1 - (qh ^ 2) ^ 2) ^ (1 / 2 : ℂ)) =
        1 - (qh ^ 2) ^ 2 := by rw [← sq]; exact cpow_half_sq _
    calc _ = -((qh⁻¹ * qh⁻¹ * (qh ^ 2)⁻¹) * ((lam / mu) * (mu / lam)) *
          ((1 - (qh ^ 2) ^ 2) ^ (1 / 2 : ℂ) * (1 - (qh ^ 2) ^ 2) ^ (1 / 2 : ℂ))) *
          (psi 0 * psi 1) := by ring
      _ = -(((qh ^ 2) ^ 2)⁻¹ * 1 * (1 - (qh ^ 2) ^ 2)) * (psi 0 * psi 1) := by
          rw [hs]; congr 2; field_simp [hqh, hlam, hmu]
      _ = (1 - ((qh ^ 2) ^ 2)⁻¹) * (psi 0 * psi 1) := by field_simp [hqh]; ring
  rw [hleft, show h * psi 0 * (h * psi 1) = h ^ 2 * (psi 0 * psi 1) by ring] at hprod
  exact (mul_right_cancel₀ hp01 hprod).symm

/-- Function $\chi_{a,m}$ entering the $\mathbb{V}$-basis matrix elements
(Section 4.2, eq. `PsiF`). -/
noncomputable def fockChi (qh : ℂ) (a : ℕ) (m : ℤ) : ℂ :=
  qh ^ (a ^ 2 : ℕ) * polyP (qh ^ 2) a (qh ^ (2 * m + 1)) / fockSqrtPoch (qh ^ 2) a *
    qh ^ (m * (m + 1))

theorem fockChi_def (qh : ℂ) (a : ℕ) (m : ℤ) :
    fockChi qh a m =
      qh ^ (a ^ 2 : ℕ) * polyP (qh ^ 2) a (qh ^ (2 * m + 1)) / fockSqrtPoch (qh ^ 2) a *
        qh ^ (m * (m + 1)) := by rfl

/-- Function $\overline{\chi}_{m,a}$ entering the dual $\mathbb{V}$-basis matrix elements
(Section 4.2, eq. `PsiF`). -/
noncomputable def fockChiBar (qh : ℂ) (m : ℤ) (a : ℕ) : ℂ :=
  qh ^ (a ^ 2 + 2 * a : ℕ) * polyP (qh ^ 2) a (qh ^ (2 * m + 1)) / fockSqrtPoch (qh ^ 2) a *
    (-1 : ℂ) ^ a * qh ^ (m * (m + 1))

theorem fockChiBar_def (qh : ℂ) (m : ℤ) (a : ℕ) :
    fockChiBar qh m a =
      qh ^ (a ^ 2 + 2 * a : ℕ) * polyP (qh ^ 2) a (qh ^ (2 * m + 1)) / fockSqrtPoch (qh ^ 2) a *
        (-1 : ℂ) ^ a * qh ^ (m * (m + 1)) := by rfl

theorem fockChiBar_eq_mul_fockChi (qh : ℂ) (m : ℤ) (a : ℕ) :
    fockChiBar qh m a = (-1 : ℂ) ^ a * (qh ^ 2) ^ a * fockChi qh a m := by
  rw [fockChiBar_def, fockChi_def, pow_add, ← pow_mul]
  ring

/-- Matrix element $\langle \lambda, a | \mu, m \rangle$ (Section 4.2, eq. `PsiF`). -/
noncomputable def fockKet (qh lam mu : ℂ) (a : ℕ) (m : ℤ) : ℂ :=
  (normFock qh)⁻¹ * (mu / lam) ^ a * fockChi qh a m

theorem fockKet_def (qh lam mu : ℂ) (a : ℕ) (m : ℤ) :
    fockKet qh lam mu a m = (normFock qh)⁻¹ * (mu / lam) ^ a * fockChi qh a m := by rfl

/-- Dual matrix element $\langle \mu, m | \lambda, a \rangle$ (Section 4.2, eq. `PsiF`). -/
noncomputable def fockBra (qh mu lam : ℂ) (m : ℤ) (a : ℕ) : ℂ :=
  (mu / lam)⁻¹ ^ a * fockChiBar qh m a

theorem fockBra_def (qh mu lam : ℂ) (m : ℤ) (a : ℕ) :
    fockBra qh mu lam m a = (mu / lam)⁻¹ ^ a * fockChiBar qh m a := by rfl

private lemma zpow_reflect (qh : ℂ) (m : ℤ) :
    qh ^ (2 * (-1 - m) + 1) = (qh ^ (2 * m + 1))⁻¹ := by
  rw [← zpow_neg]; congr 1; ring

theorem fockChi_reflect (qh : ℂ) (a : ℕ) (m : ℤ) :
    fockChi qh a (-1 - m) = fockChi qh a m := by
  rw [fockChi_def, fockChi_def, zpow_reflect, polyP_inv,
    show (-1 - m) * (-1 - m + 1) = m * (m + 1) by ring]

theorem fockChiBar_reflect (qh : ℂ) (m : ℤ) (a : ℕ) :
    fockChiBar qh (-1 - m) a = fockChiBar qh m a := by
  rw [fockChiBar_eq_mul_fockChi, fockChiBar_eq_mul_fockChi, fockChi_reflect]

theorem fockKet_reflect (qh lam mu : ℂ) (a : ℕ) (m : ℤ) :
    fockKet qh lam mu a (-1 - m) = fockKet qh lam mu a m := by
  rw [fockKet_def, fockKet_def, fockChi_reflect]

theorem fockBra_reflect (qh mu lam : ℂ) (m : ℤ) (a : ℕ) :
    fockBra qh mu lam (-1 - m) a = fockBra qh mu lam m a := by
  rw [fockBra_def, fockBra_def, fockChiBar_reflect]

/-- The $\mathbb{V}$-basis wavefunctions $a \mapsto \langle \lambda, a | \mu, m \rangle$ solve
the difference eigenvalue equation (`E2-3`) with eigenvalue $h = q^{m+1/2} + q^{-m-1/2}$
(Section 4.2, eqs. `E2-3`, `PsiF`). -/
theorem fockKet_solves_fockEigEq {qh lam mu : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (m : ℤ) :
    fockEigEq qh lam mu (qh ^ (2 * m + 1) + (qh ^ (2 * m + 1))⁻¹)
      (fun a => fockKet qh lam mu a m) := by
  intro a
  have hq : ‖qh ^ 2‖ < 1 := norm_sq_lt_one hqh
  have hq0 : qh ^ 2 ≠ 0 := pow_ne_zero 2 hqh0
  have hxi0 : qh ^ (2 * m + 1) ≠ 0 := zpow_ne_zero _ hqh0
  have hsp : ∀ n : ℕ, fockSqrtPoch (qh ^ 2) n ≠ 0 := fockSqrtPoch_ne_zero hq
  have hrt : ∀ n : ℕ, (1 - (qh ^ 2) ^ (2 * n + 2)) ^ (1 / 2 : ℂ) ≠ 0 := fun n =>
    cpow_half_ne_zero (one_sub_pow_ne_zero hq (by omega))
  cases a with
  | zero =>
    simp only [↓reduceIte, sub_zero, pow_zero, mul_one, fockKet_def, fockChi_def,
      Nat.zero_pow (by decide : 0 < 2), Nat.zero_add, pow_one, fockSqrtPoch_zero, div_one,
      polyP_zero, fockSqrtPoch_succ, one_mul, polyP_one]
    have hq4 : (1 - (qh ^ 2) ^ (2 * 0 + 2)) ^ (1 / 2 : ℂ) ≠ 0 := hrt 0
    have hq4_eq : (qh ^ 2) ^ (2 * 0 + 2) = qh ^ 4 := by ring
    rw [hq4_eq] at hq4 ⊢
    field_simp [hqh0, hlam, hmu, hq4]; ring
  | succ a =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      fockKet_def, fockChi_def]
    have hrec := polyP_rec_second hq0 hxi0 a
    rw [fockSqrtPoch_succ (qh ^ 2) (a + 1), fockSqrtPoch_succ (qh ^ 2) a]
    have hqsa : qh ^ ((a + 1) ^ 2) = qh ^ (a ^ 2) * qh ^ (2 * a + 1) := by
      rw [← pow_add]; congr 1; ring
    have hqsa2 : qh ^ ((a + 2) ^ 2) = qh ^ (a ^ 2) * qh ^ (4 * a + 4) := by
      rw [← pow_add]; congr 1; ring
    have hqinv : ((qh ^ 2)⁻¹) ^ (a + 1) = ((qh ^ 2) ^ (a + 1))⁻¹ := inv_pow _ _
    have hs1 : fockSqrtPoch (qh ^ 2) a ≠ 0 := hsp a
    have hr0 : (1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ) ≠ 0 := hrt a
    have hr1' : (1 - (qh ^ 2) ^ (2 * a + 2 + 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
      convert hrt (a + 1) using 3
    have hqpow1 : (qh ^ 2) ^ (a + 1) = qh ^ (2 * a + 2) := by rw [← pow_mul]; ring
    have hqpow2 : (qh ^ 2) ^ (2 * a + 2) = qh ^ (4 * a + 4) := by
      rw [← pow_mul]; congr 1; ring
    rw [show 2 * (a + 1) = 2 * a + 2 by ring, hrec, hqinv, hqpow1, hqsa, hqsa2]
    have hsq0 : ((1 - (qh ^ 2) ^ (2 * a + 2)) ^ (1 / 2 : ℂ)) ^ 2 =
        1 - (qh ^ 2) ^ (2 * a + 2) := cpow_half_sq _
    have hq22 : qh ^ (2 * a + 2) ≠ 0 := pow_ne_zero _ hqh0
    have hqneg : (qh ^ 2) ^ (-(2 * ((a : ℤ) + 1))) = (qh ^ (4 * a + 4))⁻¹ := by
      rw [← zpow_natCast qh 2, ← zpow_mul, ← zpow_natCast, ← zpow_neg]; congr 1; push_cast; ring
    have hq44 : qh ^ (4 * a + 4) ≠ 0 := pow_ne_zero _ hqh0
    have hqprod : qh ^ (2 * a + 2) = qh * qh ^ (2 * a + 1) := pow_succ' qh (2 * a + 1)
    rw [hqneg]
    simp only [div_eq_mul_inv, mul_pow, inv_pow]
    field_simp [hqh0, hlam, hmu, hxi0, hs1, hr0, hr1', hq22, hq44]
    rw [hsq0, hqpow2, hqprod]
    field_simp [hqh0, hlam, hmu, hq44]
    ring

/-- Exact truncation residual of `fockKet` under type `(I)` truncation: vanishes at every
interior coordinate $a < N$, and equals the boundary mismatch $((\mu/\lambda)\psi_N - \psi_{N+1})$
scaled by $q^{-N-1/2}(\lambda/\mu)\sqrt{1-q^{2N+2}}$ at $a = N$ (Section 4.2, eq. 4.8). -/
theorem fockTruncH_typeI_residual {qh lam mu : ℂ} (hqh : ‖qh‖ < 1) (hqh0 : qh ≠ 0)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (m : ℤ) (N : ℕ) (i : Fin (N + 1)) :
    let h := qh ^ (2 * m + 1) + (qh ^ (2 * m + 1))⁻¹
    let psi : Fin (N + 1) → ℂ := fun j => fockKet qh lam mu j.1 m
    fockTruncH N .typeI qh lam mu psi i - h * psi i =
      if i.1 = N then
        qh⁻¹ * (qh ^ 2)⁻¹ ^ N * (lam / mu) * (1 - (qh ^ 2) ^ (2 * N + 2)) ^ (1 / 2 : ℂ) *
          ((mu / lam) * fockKet qh lam mu N m - fockKet qh lam mu (N + 1) m)
      else 0 := by
  intro h psi
  have heq := fockKet_solves_fockEigEq hqh hqh0 hlam hmu m i.1
  dsimp only [fockEigEq] at heq
  rw [fockTruncH_apply]
  by_cases hiN : i.1 = N <;> by_cases hi0 : i.1 = 0
  · simp only [psi, hiN] at heq ⊢
    split_ifs at heq ⊢ <;> first | omega | linear_combination heq
  · simp only [psi, hiN] at heq ⊢
    split_ifs at heq ⊢ <;> first | omega | linear_combination heq
  · simp only [psi] at heq ⊢
    split_ifs at heq ⊢ <;> first | omega | linear_combination heq
  · simp only [psi] at heq ⊢
    split_ifs at heq ⊢ <;> first | omega | linear_combination heq

end Papers.arxiv_2508_12537
