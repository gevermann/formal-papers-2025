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
public import PaperLib.Algebra.QuantumGroup.QuantumTorus.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Structure and Additional Representations of $\mathcal{O}_q[\mathcal{K}, \mathcal{K}']$

Formalization of Section 2 and Appendix D of Sergey Sergeev, *On algebraic structures underlying
the rational Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`), under standard Lean axioms:

- **Section 2.1**: Coproduct $\Delta$ (Proposition 2.2, eq. `coprod`), $L$-matrix factorisation
  $\Delta(L) = L \stackrel{.}{\otimes} L$ (eq. `L`), coassociativity, and counit.
- **Section 2.2**: The two homomorphisms $\phi$ (eq. `Hom1`–`fg`), $\pi_{\omega,\mu}$
  (eq. `Hom2`), and $\pi'_{\omega,\mu}$ (eq. `Hom2-2`) into the $q$-Weyl algebra (using
  `QuantumTorus` and general $q$-Weyl algebras with invertible $\mathbf{u} - \mathbf{u}^{-1}$),
  their conjugation relation, and a concrete non-vacuity instantiation.
- **Section 2.3**: Spectral-parameter $L$-matrix $L(\lambda)$ (eq. `Lop`), the six-vertex $RLL$
  relation (eq. 2.15), and its invariance under $\sigma_x$.
- **Appendix D**: Anti-Fock representation $\widetilde{\mathbb{F}}$ (eq. `MyF2`), the tensor
  product $\mathbb{F} \otimes \widetilde{\mathbb{F}}$ with eigenvectors $\psi_n$ and finite-
  dimensional $\mathcal{O}_q$-invariant subspaces $\mathbb{J}_n$ on which $\Delta(\mathcal{K}
  \mathcal{K}')$ is nilpotent, and representation $\mathbb{A}$ (eq. `W2`).
-/

public section

namespace Papers.arxiv_2508_12537

open scoped TensorProduct
open GenQOscillator

/-! ## Section 2.1: Coproduct, $L$-Matrix, Coassociativity, and Counit -/

section Coproduct

private lemma kPrime_mul_kGen {R : Type*} [CommRing R] (q : Rˣ) :
    kPrime R q * kGen R q = kGen R q * kPrime R q := (kGen_mul_kPrime (R := R) (q := q)).symm

private lemma tmul_sub_eq_add_neg_one_smul {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] (a b : A) : a - b = a + (-1 : R) • b := by rw [sub_eq_add_neg, neg_one_smul]

private lemma unit_mul_inv {R : Type*} [Monoid R] (u : Rˣ) : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := by
  exact_mod_cast u.mul_inv

private lemma unit_inv_mul {R : Type*} [Monoid R] (u : Rˣ) : ((u⁻¹ : Rˣ) : R) * (u : R) = 1 := by
  exact_mod_cast u.inv_mul

/-- The `RepTuple` in $\mathcal{O}_q[\mathcal{K}, \mathcal{K}'] \otimes
\mathcal{O}_q[\mathcal{K}, \mathcal{K}']$ defining the coproduct $\Delta$
(Section 2.1, Proposition 2.2, eq. `coprod`). -/
def coproductRepTuple (R : Type*) [CommRing R] (q : Rˣ) :
    RepTuple q (TensorProduct R (GenQOscillator R q) (GenQOscillator R q)) where
  ep := ePlus R q ⊗ₜ[R] ePlus R q - kPrime R q ⊗ₜ[R] kGen R q
  em := eMinus R q ⊗ₜ[R] eMinus R q - kGen R q ⊗ₜ[R] kPrime R q
  k := eMinus R q ⊗ₜ[R] kGen R q + kGen R q ⊗ₜ[R] ePlus R q
  kp := kPrime R q ⊗ₜ[R] eMinus R q + ePlus R q ⊗ₜ[R] kPrime R q
  k_ep := by
    rw [tmul_sub_eq_add_neg_one_smul (R := R)]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, eMinus_mul_ePlus,
      ePlus_mul_eMinus, kGen_mul_ePlus, kPrime_mul_eMinus, kPrime_mul_kGen, TensorProduct.sub_tmul,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_sub, smul_add, smul_smul, neg_mul,
      mul_neg, unit_mul_inv, one_smul, neg_smul, smul_neg]; abel
  k_em := by
    rw [tmul_sub_eq_add_neg_one_smul (R := R)]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, eMinus_mul_ePlus,
      ePlus_mul_eMinus, kGen_mul_eMinus, kPrime_mul_ePlus, kPrime_mul_kGen, TensorProduct.tmul_sub,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_sub, smul_add, smul_smul, neg_mul,
      mul_neg, unit_inv_mul, one_smul, neg_smul, smul_neg]; abel
  kp_ep := by
    rw [tmul_sub_eq_add_neg_one_smul (R := R)]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, eMinus_mul_ePlus,
      ePlus_mul_eMinus, kPrime_mul_ePlus, kGen_mul_eMinus, kPrime_mul_kGen, TensorProduct.tmul_sub,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_sub, smul_add, smul_smul, neg_mul,
      mul_neg, unit_mul_inv, one_smul, neg_smul, smul_neg]; abel
  kp_em := by
    rw [tmul_sub_eq_add_neg_one_smul (R := R)]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, eMinus_mul_ePlus,
      ePlus_mul_eMinus, kPrime_mul_eMinus, kGen_mul_ePlus, kPrime_mul_kGen, TensorProduct.sub_tmul,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_sub, smul_add, smul_smul, neg_mul,
      mul_neg, unit_inv_mul, one_smul, neg_smul, smul_neg]; abel
  k_kp := by
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, kGen_mul_eMinus,
      kPrime_mul_eMinus, eMinus_mul_ePlus, ePlus_mul_eMinus, kGen_mul_ePlus, kPrime_mul_ePlus,
      kPrime_mul_kGen, TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul]; abel
  ep_em := by
    rw [Algebra.TensorProduct.one_def, tmul_sub_eq_add_neg_one_smul (R := R),
      tmul_sub_eq_add_neg_one_smul (R := R), tmul_sub_eq_add_neg_one_smul (R := R)]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ePlus_mul_eMinus,
      eMinus_mul_ePlus, kGen_mul_eMinus, kGen_mul_ePlus, kPrime_mul_eMinus, kPrime_mul_kGen,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, smul_sub, smul_add, smul_smul, neg_mul, mul_neg, one_mul,
      unit_inv_mul, one_smul, neg_smul]; abel
  em_ep := by
    rw [Algebra.TensorProduct.one_def, tmul_sub_eq_add_neg_one_smul (R := R),
      tmul_sub_eq_add_neg_one_smul (R := R), tmul_sub_eq_add_neg_one_smul (R := R)]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ePlus_mul_eMinus,
      eMinus_mul_ePlus, kGen_mul_eMinus, kGen_mul_ePlus, kPrime_mul_ePlus, kPrime_mul_kGen,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul, smul_sub, smul_add, smul_smul, neg_mul, mul_neg, one_mul,
      unit_mul_inv, one_smul, neg_smul]; abel

/-- The coproduct algebra homomorphism $\Delta : \mathcal{O}_q[\mathcal{K}, \mathcal{K}'] \to
\mathcal{O}_q[\mathcal{K}, \mathcal{K}'] \otimes \mathcal{O}_q[\mathcal{K}, \mathcal{K}']$
(Section 2.1, Proposition 2.2, eq. `coprod`). -/
def coproduct (R : Type*) [CommRing R] (q : Rˣ) :
    GenQOscillator R q →ₐ[R] TensorProduct R (GenQOscillator R q) (GenQOscillator R q) :=
  GenQOscillator.lift (coproductRepTuple R q)

theorem coproduct_def (R : Type*) [CommRing R] (q : Rˣ) :
    coproduct R q = GenQOscillator.lift (coproductRepTuple R q) := by rfl

@[simp] theorem coproduct_ePlus (R : Type*) [CommRing R] (q : Rˣ) :
    coproduct R q (ePlus R q) = ePlus R q ⊗ₜ[R] ePlus R q - kPrime R q ⊗ₜ[R] kGen R q :=
  GenQOscillator.lift_ePlus _
@[simp] theorem coproduct_eMinus (R : Type*) [CommRing R] (q : Rˣ) :
    coproduct R q (eMinus R q) = eMinus R q ⊗ₜ[R] eMinus R q - kGen R q ⊗ₜ[R] kPrime R q :=
  GenQOscillator.lift_eMinus _
@[simp] theorem coproduct_kGen (R : Type*) [CommRing R] (q : Rˣ) :
    coproduct R q (kGen R q) = eMinus R q ⊗ₜ[R] kGen R q + kGen R q ⊗ₜ[R] ePlus R q :=
  GenQOscillator.lift_kGen _
@[simp] theorem coproduct_kPrime (R : Type*) [CommRing R] (q : Rˣ) :
    coproduct R q (kPrime R q) = kPrime R q ⊗ₜ[R] eMinus R q + ePlus R q ⊗ₜ[R] kPrime R q :=
  GenQOscillator.lift_kPrime _

/-- Matrix form of the coproduct: $\Delta(L) = L \stackrel{.}{\otimes} L$ (Section 2.1,
eq. `L`). -/
theorem lMatrix_map_coproduct (R : Type*) [CommRing R] (q : Rˣ) :
    (lMatrix R q).map (coproduct R q) =
      (lMatrix R q).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)) *
        (lMatrix R q).map (Algebra.TensorProduct.includeRight (R := R)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, Algebra.TensorProduct.tmul_mul_tmul,
      sub_eq_add_neg, TensorProduct.neg_tmul, TensorProduct.tmul_neg] <;> abel

private theorem subalgebra_eq_top_of_gens {R : Type*} [CommRing R] {q : Rˣ}
    (S : Subalgebra R (GenQOscillator R q))
    (hep : ePlus R q ∈ S) (hem : eMinus R q ∈ S) (hk : kGen R q ∈ S) (hkp : kPrime R q ∈ S) :
    S = ⊤ := by
  let t : RepTuple q S :=
    { ep := ⟨ePlus R q, hep⟩, em := ⟨eMinus R q, hem⟩
      k := ⟨kGen R q, hk⟩, kp := ⟨kPrime R q, hkp⟩
      k_ep := Subtype.ext (kGen_mul_ePlus (R := R) (q := q))
      k_em := Subtype.ext (kGen_mul_eMinus (R := R) (q := q))
      kp_ep := Subtype.ext (kPrime_mul_ePlus (R := R) (q := q))
      kp_em := Subtype.ext (kPrime_mul_eMinus (R := R) (q := q))
      k_kp := Subtype.ext (kGen_mul_kPrime (R := R) (q := q))
      ep_em := Subtype.ext (ePlus_mul_eMinus (R := R) (q := q))
      em_ep := Subtype.ext (eMinus_mul_ePlus (R := R) (q := q)) }
  let φ : GenQOscillator R q →ₐ[R] S := GenQOscillator.lift t
  have hId : S.val.comp φ = AlgHom.id R (GenQOscillator R q) := by
    apply GenQOscillator.algHom_ext <;> simp [φ, t]
  rw [eq_top_iff]; intro x _
  have hx : S.val (φ x) = x := DFunLike.congr_fun hId x
  rw [← hx]; exact (φ x).2

private theorem algHom_ext_semiring {R : Type*} [CommRing R] {q : Rˣ}
    {A : Type*} [Semiring A] [Algebra R A] {f g : GenQOscillator R q →ₐ[R] A}
    (hep : f (ePlus R q) = g (ePlus R q)) (hem : f (eMinus R q) = g (eMinus R q))
    (hk : f (kGen R q) = g (kGen R q)) (hkp : f (kPrime R q) = g (kPrime R q)) : f = g := by
  have htop := subalgebra_eq_top_of_gens (AlgHom.equalizer f g) hep hem hk hkp
  exact AlgHom.ext fun x => (by rw [htop]; trivial : x ∈ AlgHom.equalizer f g)

/-- Coassociativity of the coproduct $\Delta$ (Section 2.1, L263). -/
theorem coproduct_coassoc (R : Type*) [CommRing R] (q : Rˣ) :
    (Algebra.TensorProduct.assoc R R R (GenQOscillator R q) (GenQOscillator R q)
        (GenQOscillator R q)).toAlgHom.comp
      ((Algebra.TensorProduct.map (coproduct R q)
          (AlgHom.id R (GenQOscillator R q))).comp (coproduct R q)) =
    (Algebra.TensorProduct.map (AlgHom.id R (GenQOscillator R q))
        (coproduct R q)).comp (coproduct R q) := by
  apply algHom_ext_semiring <;>
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, coproduct_ePlus, coproduct_eMinus,
        coproduct_kGen, coproduct_kPrime, map_sub, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, TensorProduct.sub_tmul, TensorProduct.add_tmul, TensorProduct.tmul_sub,
        TensorProduct.tmul_add, Algebra.TensorProduct.assoc_tmul]; abel

/-- The counit $\varepsilon : \mathcal{O}_q[\mathcal{K}, \mathcal{K}'] \to R$ sending
$\mathcal{E}^\pm \mapsto 1$ and $\mathcal{K}, \mathcal{K}' \mapsto 0$. -/
def counit (R : Type*) [CommRing R] (q : Rˣ) : GenQOscillator R q →ₐ[R] R :=
  GenQOscillator.lift
    { ep := 1, em := 1, k := 0, kp := 0
      k_ep := by simp, k_em := by simp, kp_ep := by simp, kp_em := by simp
      k_kp := by simp, ep_em := by simp, em_ep := by simp }

@[simp] theorem counit_ePlus (R : Type*) [CommRing R] (q : Rˣ) : counit R q (ePlus R q) = 1 :=
  GenQOscillator.lift_ePlus _
@[simp] theorem counit_eMinus (R : Type*) [CommRing R] (q : Rˣ) : counit R q (eMinus R q) = 1 :=
  GenQOscillator.lift_eMinus _
@[simp] theorem counit_kGen (R : Type*) [CommRing R] (q : Rˣ) : counit R q (kGen R q) = 0 :=
  GenQOscillator.lift_kGen _
@[simp] theorem counit_kPrime (R : Type*) [CommRing R] (q : Rˣ) : counit R q (kPrime R q) = 0 :=
  GenQOscillator.lift_kPrime _

/-- Left counit axiom $(\varepsilon \otimes \mathrm{id}) \circ \Delta = \mathrm{id}$. -/
theorem coproduct_counit_left (R : Type*) [CommRing R] (q : Rˣ) :
    (Algebra.TensorProduct.lid R (GenQOscillator R q)).toAlgHom.comp
      ((Algebra.TensorProduct.map (counit R q)
          (AlgHom.id R (GenQOscillator R q))).comp (coproduct R q)) =
    AlgHom.id R (GenQOscillator R q) := by apply GenQOscillator.algHom_ext <;> simp

/-- Right counit axiom $(\mathrm{id} \otimes \varepsilon) \circ \Delta = \mathrm{id}$. -/
theorem coproduct_counit_right (R : Type*) [CommRing R] (q : Rˣ) :
    (Algebra.TensorProduct.rid R R (GenQOscillator R q)).toAlgHom.comp
      ((Algebra.TensorProduct.map (AlgHom.id R (GenQOscillator R q))
          (counit R q)).comp (coproduct R q)) =
    AlgHom.id R (GenQOscillator R q) := by apply GenQOscillator.algHom_ext <;> simp

end Coproduct

/-! ## Section 2.2: Two Homomorphisms into the $q$-Weyl Algebra -/

section WeylHomomorphisms

variable {R : Type*} [CommRing R] {q : Rˣ}

section FirstHom

variable {A : Type*} [Ring A] [Algebra R A]

private lemma weyl_u_mul_vInv {u v : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A))) :
    (u : A) * ((v⁻¹ : Aˣ) : A) = ((q⁻¹ : Rˣ) : R) • (((v⁻¹ : Aˣ) : A) * (u : A)) := by
  have h1 : ((v⁻¹ : Aˣ) : A) * ((u : A) * (v : A)) * ((v⁻¹ : Aˣ) : A) =
      ((v⁻¹ : Aˣ) : A) * ((q : R) • ((v : A) * (u : A))) * ((v⁻¹ : Aˣ) : A) := by rw [huv]
  simp only [mul_assoc, Units.mul_inv, mul_one, mul_smul_comm, smul_mul_assoc,
    Units.inv_mul_cancel_left] at h1
  have h2 := congrArg (((q⁻¹ : Rˣ) : R) • ·) h1
  have hq : ((q⁻¹ : Rˣ) : R) * (q : R) = 1 := by exact_mod_cast q.inv_mul
  simp only [smul_smul, hq, one_smul] at h2; exact h2.symm

private lemma weyl_vInv_mul_u_mul_v {u v : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A))) :
    ((v⁻¹ : Aˣ) : A) * (u : A) * (v : A) = (q : R) • (u : A) := by
  rw [mul_assoc, huv, mul_smul_comm, ← mul_assoc, Units.inv_mul, one_mul]

/-- The `RepTuple` for the first homomorphism $\phi : \mathcal{O}_q[\mathcal{K}, \mathcal{K}']
\to A$ into any $q$-Weyl algebra with $\mathbf{u}\mathbf{v} = q\mathbf{v}\mathbf{u}$
(Section 2.2, eq. `Hom1`–`fg`). -/
def weylHomPhiRepTuple (ω : Rˣ) (u v : Aˣ)
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A))) (fU gU : A)
    (hfu : (u : A) * fU = fU * (u : A)) (hgu : (u : A) * gU = gU * (u : A))
    (hfg : fU * gU = 1 - ((q⁻¹ : Rˣ) : R) • ((u : A) ^ 2)) (hgf : gU * fU = fU * gU) :
    RepTuple q A where
  ep := fU * (v : A)
  em := ((v⁻¹ : Aˣ) : A) * gU
  k := (ω : R) • (u : A)
  kp := ((ω⁻¹ : Rˣ) : R) • (u : A)
  k_ep := by
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc, hfu, mul_assoc, huv, mul_smul_comm, mul_assoc, smul_comm]
  k_em := by
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc, weyl_u_mul_vInv huv, smul_mul_assoc, mul_assoc, hgu, ← mul_assoc, smul_comm]
  kp_ep := by
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc, hfu, mul_assoc, huv, mul_smul_comm, mul_assoc, smul_comm]
  kp_em := by
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [← mul_assoc, weyl_u_mul_vInv huv, smul_mul_assoc, mul_assoc, hgu, ← mul_assoc, smul_comm]
  k_kp := by simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  ep_em := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, unit_inv_mul, mul_one]
    rw [mul_assoc, ← mul_assoc (v : A), Units.mul_inv, one_mul, hfg, sq]
  em_ep := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, unit_inv_mul, mul_one]
    calc ((v⁻¹ : Aˣ) : A) * gU * (fU * (v : A))
        = ((v⁻¹ : Aˣ) : A) * (1 - ((q⁻¹ : Rˣ) : R) • ((u : A) ^ 2)) * (v : A) := by
            rw [mul_assoc, ← mul_assoc gU, hgf, hfg, ← mul_assoc]
      _ = 1 - ((q⁻¹ : Rˣ) : R) •
            ((((v⁻¹ : Aˣ) : A) * (u : A) * (v : A)) * (((v⁻¹ : Aˣ) : A) * (u : A) * (v : A))) := by
            simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, sq, Units.inv_mul]
            congr 2; simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = 1 - (q : R) • ((u : A) * (u : A)) := by
            rw [weyl_vInv_mul_u_mul_v huv, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
              unit_inv_mul, one_mul]

section PhiAPI
variable (ω : Rˣ) (u v : Aˣ) (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A)))
  (fU gU : A) (hfu : (u : A) * fU = fU * (u : A)) (hgu : (u : A) * gU = gU * (u : A))
  (hfg : fU * gU = 1 - ((q⁻¹ : Rˣ) : R) • ((u : A) ^ 2)) (hgf : gU * fU = fU * gU)

/-- First homomorphism $\phi : \mathcal{O}_q[\mathcal{K}, \mathcal{K}'] \to A$ into a
$q$-Weyl algebra (Section 2.2, eq. `Hom1`–`fg`). -/
def weylHomPhi : GenQOscillator R q →ₐ[R] A :=
  GenQOscillator.lift (weylHomPhiRepTuple ω u v huv fU gU hfu hgu hfg hgf)

theorem weylHomPhi_def :
    weylHomPhi ω u v huv fU gU hfu hgu hfg hgf =
      GenQOscillator.lift (weylHomPhiRepTuple ω u v huv fU gU hfu hgu hfg hgf) := by rfl

@[simp] theorem weylHomPhi_kGen :
    weylHomPhi ω u v huv fU gU hfu hgu hfg hgf (kGen R q) = (ω : R) • (u : A) :=
  GenQOscillator.lift_kGen _
@[simp] theorem weylHomPhi_kPrime :
    weylHomPhi ω u v huv fU gU hfu hgu hfg hgf (kPrime R q) = ((ω⁻¹ : Rˣ) : R) • (u : A) :=
  GenQOscillator.lift_kPrime _
@[simp] theorem weylHomPhi_ePlus :
    weylHomPhi ω u v huv fU gU hfu hgu hfg hgf (ePlus R q) = fU * (v : A) :=
  GenQOscillator.lift_ePlus _
@[simp] theorem weylHomPhi_eMinus :
    weylHomPhi ω u v huv fU gU hfu hgu hfg hgf (eMinus R q) = ((v⁻¹ : Aˣ) : A) * gU :=
  GenQOscillator.lift_eMinus _

end PhiAPI

/-- Concrete instantiation of the first homomorphism $\phi$ into the canonical `QuantumTorus q`
carrier (with $\mathbf{u} = y$, $\mathbf{v} = x$, $f(\mathbf{u}) = 1 - q^{-1}\mathbf{u}^2$,
$g(\mathbf{u}) = 1$). -/
noncomputable def weylHomPhiQuantumTorus (q ω : Rˣ) :
    GenQOscillator R q →ₐ[R] QuantumTorus q :=
  weylHomPhi ω (QuantumTorus.yUnit q) (QuantumTorus.xUnit q)
    (by rw [QuantumTorus.val_yUnit, QuantumTorus.val_xUnit]; exact QuantumTorus.y_mul_x q)
    (1 - ((q⁻¹ : Rˣ) : R) • (QuantumTorus.y q ^ 2)) 1
    (by rw [QuantumTorus.val_yUnit]; simp [mul_sub, sub_mul, sq, mul_assoc])
    (by simp) (by rw [mul_one, QuantumTorus.val_yUnit]) (by simp)

theorem weylHomPhiQuantumTorus_kGen (q ω : Rˣ) :
    weylHomPhiQuantumTorus q ω (kGen R q) = (ω : R) • QuantumTorus.y q := by
  simp [weylHomPhiQuantumTorus, QuantumTorus.val_yUnit]
theorem weylHomPhiQuantumTorus_ePlus (q ω : Rˣ) :
    weylHomPhiQuantumTorus q ω (ePlus R q) =
      (1 - ((q⁻¹ : Rˣ) : R) • (QuantumTorus.y q ^ 2)) * QuantumTorus.x q := by
  simp [weylHomPhiQuantumTorus, QuantumTorus.val_xUnit]
theorem weylHomPhiQuantumTorus_eMinus (q ω : Rˣ) :
    weylHomPhiQuantumTorus q ω (eMinus R q) = QuantumTorus.xInv q := by
  simp [weylHomPhiQuantumTorus, QuantumTorus.val_inv_xUnit]

end FirstHom

section SecondHom

variable {A : Type*} [Ring A] [Algebra R A]

private lemma weyl_v_mul_u {u v : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A))) :
    (v : A) * (u : A) = ((q⁻¹ : Rˣ) : R) • ((u : A) * (v : A)) := by
  rw [huv, smul_smul, unit_inv_mul, one_smul]

private lemma weyl_vInv_mul_u {u v : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A))) :
    ((v⁻¹ : Aˣ) : A) * (u : A) = (q : R) • ((u : A) * ((v⁻¹ : Aˣ) : A)) := by
  rw [weyl_u_mul_vInv huv, smul_smul, unit_mul_inv, one_smul]

private lemma weyl_v_mul_uInv {u v : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A))) :
    (v : A) * ((u⁻¹ : Aˣ) : A) = (q : R) • (((u⁻¹ : Aˣ) : A) * (v : A)) := by
  have h1 : ((u⁻¹ : Aˣ) : A) * ((u : A) * (v : A)) * ((u⁻¹ : Aˣ) : A) =
      ((u⁻¹ : Aˣ) : A) * ((q : R) • ((v : A) * (u : A))) * ((u⁻¹ : Aˣ) : A) := by rw [huv]
  simp only [mul_assoc, Units.mul_inv, mul_one, mul_smul_comm, smul_mul_assoc,
    Units.inv_mul_cancel_left] at h1; exact h1

private lemma weyl_vInv_mul_uInv {u v : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A))) :
    ((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A) =
      ((q⁻¹ : Rˣ) : R) • (((u⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A)) :=
  weyl_v_mul_uInv (q := q⁻¹) (u := u) (v := v⁻¹) (weyl_u_mul_vInv huv)

private lemma comm_of_comm_unit {x : A} {y : Aˣ} (h : x * (y : A) = (y : A) * x) :
    x * ((y⁻¹ : Aˣ) : A) = ((y⁻¹ : Aˣ) : A) * x := by
  have h1 : ((y⁻¹ : Aˣ) : A) * (x * (y : A)) * ((y⁻¹ : Aˣ) : A) =
      ((y⁻¹ : Aˣ) : A) * ((y : A) * x) * ((y⁻¹ : Aˣ) : A) := by rw [h]
  simp only [mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left] at h1; exact h1.symm

private lemma weyl_dMinus_mul {u v uDiff : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A)))
    (huDiff : (uDiff : A) = (u : A) - ((u⁻¹ : Aˣ) : A)) :
    ((v : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A)) *
      (((q⁻¹ : Rˣ) : R) • (u : A) - (q : R) • ((u⁻¹ : Aˣ) : A)) = 1 := by
  have h1 : (v : A) * (uDiff : A) * ((v⁻¹ : Aˣ) : A) =
      ((q⁻¹ : Rˣ) : R) • (u : A) - (q : R) • ((u⁻¹ : Aˣ) : A) := by
    rw [huDiff, mul_sub, weyl_v_mul_u huv, weyl_v_mul_uInv huv, sub_mul,
      smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc, Units.mul_inv, mul_one, mul_one]
  rw [← h1]; simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv]

private lemma weyl_dPlus_mul {u v uDiff : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A)))
    (huDiff : (uDiff : A) = (u : A) - ((u⁻¹ : Aˣ) : A)) :
    (((v⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) * (v : A)) *
      ((q : R) • (u : A) - ((q⁻¹ : Rˣ) : R) • ((u⁻¹ : Aˣ) : A)) = 1 := by
  simpa only [inv_inv] using weyl_dMinus_mul (q := q⁻¹) (v := v⁻¹) (weyl_u_mul_vInv huv) huDiff

private lemma weyl_u_comm_dMinus {u v uDiff : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A)))
    (huDiff : (uDiff : A) = (u : A) - ((u⁻¹ : Aˣ) : A)) :
    (u : A) * ((v : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A)) =
      ((v : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A)) * (u : A) := by
  have hcomm : (u : A) * ((uDiff⁻¹ : Aˣ) : A) = ((uDiff⁻¹ : Aˣ) : A) * (u : A) :=
    comm_of_comm_unit (by rw [huDiff, mul_sub, sub_mul, Units.mul_inv, Units.inv_mul])
  calc (u : A) * ((v : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A))
      = (q : R) • ((v : A) * ((uDiff⁻¹ : Aˣ) : A) * ((u : A) * ((v⁻¹ : Aˣ) : A))) := by
          rw [← mul_assoc, ← mul_assoc, huv, smul_mul_assoc, smul_mul_assoc,
            mul_assoc (v : A), hcomm]; simp only [mul_assoc]
    _ = ((v : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A)) * (u : A) := by
          rw [weyl_u_mul_vInv huv, mul_smul_comm, smul_smul, unit_mul_inv, one_smul]
          simp only [mul_assoc]

private lemma weyl_u_comm_dPlus {u v uDiff : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A)))
    (huDiff : (uDiff : A) = (u : A) - ((u⁻¹ : Aˣ) : A)) :
    (u : A) * (((v⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) * (v : A)) =
      (((v⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) * (v : A)) * (u : A) := by
  simpa only [inv_inv] using weyl_u_comm_dMinus (q := q⁻¹) (v := v⁻¹) (weyl_u_mul_vInv huv) huDiff

private lemma pi_k0_ep {u v uDiff : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A)))
    (huDiff : (uDiff : A) = (u : A) - ((u⁻¹ : Aˣ) : A)) :
    ((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A) *
      ((((v⁻¹ : Aˣ) : A) * (u : A) - (v : A) * ((u⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A)) =
    (q : R) • ((((v⁻¹ : Aˣ) : A) * (u : A) - (v : A) * ((u⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A) *
      (((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A))) := by
  suffices h :
      ((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A) *
        (((v⁻¹ : Aˣ) : A) * (u : A) - (v : A) * ((u⁻¹ : Aˣ) : A)) =
      (q : R) • ((((v⁻¹ : Aˣ) : A) * (u : A) - (v : A) * ((u⁻¹ : Aˣ) : A)) *
        ((uDiff⁻¹ : Aˣ) : A) * ((v : A) - ((v⁻¹ : Aˣ) : A))) by
    calc _ = ((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A) *
              (((v⁻¹ : Aˣ) : A) * (u : A) - (v : A) * ((u⁻¹ : Aˣ) : A)) *
              ((uDiff⁻¹ : Aˣ) : A) := by simp only [mul_assoc]
      _ = _ := by rw [h]; simp only [smul_mul_assoc, mul_assoc]
  set Dm : A := (v : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A)
  set Dp : A := ((v⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) * (v : A)
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast q.mul_inv
  have hcuM : ((u⁻¹ : Aˣ) : A) * Dm = Dm * ((u⁻¹ : Aˣ) : A) :=
    (comm_of_comm_unit (weyl_u_comm_dMinus huv huDiff).symm).symm
  have hvD : (v : A) * ((uDiff⁻¹ : Aˣ) : A) = Dm * (v : A) := by
    simp only [Dm, mul_assoc, Units.inv_mul, mul_one]
  have hvInvD : ((v⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) = Dp * ((v⁻¹ : Aˣ) : A) := by
    simp only [Dp, mul_assoc, Units.mul_inv, mul_one]
  have hv2uInv : (v : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v : A) * ((u⁻¹ : Aˣ) : A)) =
      (q : R) • ((q : R) • (Dm * ((u⁻¹ : Aˣ) : A) * (v : A) * (v : A))) := by
    rw [hvD, weyl_v_mul_uInv huv, mul_smul_comm, ← mul_assoc, mul_assoc Dm,
      weyl_v_mul_uInv huv, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
  have hvInv2u : ((v⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) * (((v⁻¹ : Aˣ) : A) * (u : A)) =
      (q : R) • ((q : R) • (Dp * (u : A) * ((v⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A))) := by
    rw [hvInvD, weyl_vInv_mul_u huv, mul_smul_comm, ← mul_assoc, mul_assoc Dp,
      weyl_vInv_mul_u huv, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
  have hv2uInvR : (v : A) * ((u⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) * (v : A) =
      (q : R) • (Dm * ((u⁻¹ : Aˣ) : A) * (v : A) * (v : A)) := by
    rw [weyl_v_mul_uInv huv, smul_mul_assoc, smul_mul_assoc, mul_assoc (((u⁻¹ : Aˣ) : A)), hvD,
      ← mul_assoc (((u⁻¹ : Aˣ) : A)), ← hcuM]
  have hvInv2uR : ((v⁻¹ : Aˣ) : A) * (u : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A) =
      (q : R) • (Dp * (u : A) * ((v⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A)) := by
    rw [weyl_vInv_mul_u huv, smul_mul_assoc, smul_mul_assoc, mul_assoc (u : A), hvInvD,
      ← mul_assoc (u : A), ← weyl_u_comm_dPlus huv huDiff]
  have hL0a : (v : A) * ((uDiff⁻¹ : Aˣ) : A) * (((v⁻¹ : Aˣ) : A) * (u : A)) = Dm * (u : A) := by
    simp only [Dm, mul_assoc]
  have hL0b : ((v⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v : A) * ((u⁻¹ : Aˣ) : A)) =
      Dp * ((u⁻¹ : Aˣ) : A) := by simp only [Dp, mul_assoc]
  have hR0a : ((v⁻¹ : Aˣ) : A) * (u : A) * ((uDiff⁻¹ : Aˣ) : A) * (v : A) =
      (q : R) • (Dp * (u : A)) := by
    rw [weyl_vInv_mul_u huv, smul_mul_assoc, smul_mul_assoc]; congr 1
    rw [← weyl_u_comm_dPlus huv huDiff]; simp only [mul_assoc]
  have hR0b : (v : A) * ((u⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A) =
      (q : R) • (Dm * ((u⁻¹ : Aˣ) : A)) := by
    rw [weyl_v_mul_uInv huv, smul_mul_assoc, smul_mul_assoc]; congr 1
    rw [← hcuM]; simp only [Dm, mul_assoc]
  have hA : (q : R) • (1 : A) = Dm * (u : A) - (q : R) • ((q : R) • (Dm * ((u⁻¹ : Aˣ) : A))) := by
    rw [← weyl_dMinus_mul huv huDiff]
    simp only [Dm, mul_sub, mul_smul_comm, smul_sub, smul_smul, hq, one_smul]
  have hB : (q : R) • (1 : A) = (q : R) • ((q : R) • (Dp * (u : A))) - Dp * ((u⁻¹ : Aˣ) : A) := by
    rw [← weyl_dPlus_mul huv huDiff]
    simp only [Dp, mul_sub, mul_smul_comm, smul_sub, smul_smul, hq, one_smul]
  simp only [sub_mul, mul_sub]
  rw [hv2uInv, hvInv2u, hv2uInvR, hvInv2uR, hL0a, hL0b, hR0a, hR0b]
  simp only [smul_sub]; rw [← sub_eq_zero]
  calc _ = (Dm * (u : A) - (q : R) • ((q : R) • (Dm * ((u⁻¹ : Aˣ) : A)))) -
            ((q : R) • ((q : R) • (Dp * (u : A))) - Dp * ((u⁻¹ : Aˣ) : A)) := by abel
    _ = 0 := by rw [← hA, ← hB, sub_self]

private lemma pi_k0_em {u v uDiff : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A)))
    (huDiff : (uDiff : A) = (u : A) - ((u⁻¹ : Aˣ) : A)) :
    ((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A) *
      (((v : A) * (u : A) - ((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A)) =
    ((q⁻¹ : Rˣ) : R) •
      (((v : A) * (u : A) - ((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A) *
        (((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A))) := by
  have h := pi_k0_ep (q := q⁻¹) (u := u) (v := v⁻¹) (uDiff := uDiff) (weyl_u_mul_vInv huv) huDiff
  simp only [inv_inv] at h
  rw [show (((v⁻¹ : Aˣ) : A) - (v : A)) = -((v : A) - ((v⁻¹ : Aˣ) : A)) from (neg_sub _ _).symm]
    at h
  simp only [neg_mul, mul_neg, smul_neg, neg_inj] at h; exact h

private lemma pi_ep_em {u v uDiff : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A)))
    (huDiff : (uDiff : A) = (u : A) - ((u⁻¹ : Aˣ) : A)) :
    (((v⁻¹ : Aˣ) : A) * (u : A) - (v : A) * ((u⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A) *
      (((v : A) * (u : A) - ((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A)) =
    1 - ((q⁻¹ : Rˣ) : R) •
      (((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A) *
        (((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A))) := by
  suffices h :
      (((v⁻¹ : Aˣ) : A) * (u : A) - (v : A) * ((u⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A) *
        ((v : A) * (u : A) - ((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A)) +
      ((q⁻¹ : Rˣ) : R) •
        (((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A) *
          ((v : A) - ((v⁻¹ : Aˣ) : A))) = (uDiff : A) by
    have hmul := congrArg (· * ((uDiff⁻¹ : Aˣ) : A)) h
    rw [Units.mul_inv, add_mul, smul_mul_assoc,
      mul_assoc (_ * ((uDiff⁻¹ : Aˣ) : A)), mul_assoc (_ * ((uDiff⁻¹ : Aˣ) : A))] at hmul
    exact eq_sub_of_add_eq hmul
  set Dm : A := (v : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A)
  set Dp : A := ((v⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) * (v : A)
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast q.mul_inv
  have hcuM : ((u⁻¹ : Aˣ) : A) * Dm = Dm * ((u⁻¹ : Aˣ) : A) :=
    (comm_of_comm_unit (weyl_u_comm_dMinus huv huDiff).symm).symm
  have hvD : (v : A) * ((uDiff⁻¹ : Aˣ) : A) = Dm * (v : A) := by
    simp only [Dm, mul_assoc, Units.inv_mul, mul_one]
  have hvInvD : ((v⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) = Dp * ((v⁻¹ : Aˣ) : A) := by
    simp only [Dp, mul_assoc, Units.mul_inv, mul_one]
  have h1 : ((v⁻¹ : Aˣ) : A) * (u : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v : A) * (u : A)) =
      (q : R) • (Dp * ((u : A) * (u : A))) := by
    rw [weyl_vInv_mul_u huv, smul_mul_assoc, smul_mul_assoc]; congr 1
    rw [← mul_assoc Dp, ← weyl_u_comm_dPlus huv huDiff]; simp only [mul_assoc]
  have h2 : (v : A) * ((u⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) *
        (((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A)) =
      (q : R) • (Dm * (((u⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A))) := by
    rw [weyl_v_mul_uInv huv, smul_mul_assoc, smul_mul_assoc]; congr 1
    rw [← mul_assoc Dm, ← hcuM]; simp only [Dm, mul_assoc]
  have h3 : (v : A) * ((u⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v : A) * (u : A)) =
      ((q⁻¹ : Rˣ) : R) • (Dm * (v : A) * (v : A)) := by
    calc _ = (q : R) • (Dm * (((u⁻¹ : Aˣ) : A) * ((v : A) * ((v : A) * (u : A))))) := by
            rw [weyl_v_mul_uInv huv, smul_mul_assoc, smul_mul_assoc,
              mul_assoc (((u⁻¹ : Aˣ) : A)), hvD, ← mul_assoc (((u⁻¹ : Aˣ) : A)), hcuM]
            simp only [Dm, mul_assoc]
      _ = _ := by
            rw [weyl_v_mul_u huv, mul_smul_comm, ← mul_assoc (v : A), weyl_v_mul_u huv,
              smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul, hq,
              one_smul, ← mul_assoc (((u⁻¹ : Aˣ) : A)), ← mul_assoc (((u⁻¹ : Aˣ) : A)),
              Units.inv_mul, one_mul, mul_smul_comm]; simp only [Dm, mul_assoc]
  have h4 : ((v⁻¹ : Aˣ) : A) * (u : A) * ((uDiff⁻¹ : Aˣ) : A) *
        (((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A)) =
      ((q⁻¹ : Rˣ) : R) • (Dp * ((v⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A)) := by
    calc _ = (q : R) •
            (Dp * ((u : A) * (((v⁻¹ : Aˣ) : A) * (((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A))))) := by
            rw [weyl_vInv_mul_u huv, smul_mul_assoc, smul_mul_assoc, mul_assoc (u : A), hvInvD,
              ← mul_assoc (u : A), weyl_u_comm_dPlus huv huDiff]; simp only [Dp, mul_assoc]
      _ = _ := by
            rw [weyl_vInv_mul_uInv huv, mul_smul_comm, ← mul_assoc ((v⁻¹ : Aˣ) : A),
              weyl_vInv_mul_uInv huv, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
              mul_smul_comm, smul_smul, hq, one_smul, ← mul_assoc (u : A),
              ← mul_assoc (u : A), Units.mul_inv, one_mul, mul_smul_comm]; simp only [Dp, mul_assoc]
  have hk1 : (v : A) * ((uDiff⁻¹ : Aˣ) : A) * (v : A) = Dm * (v : A) * (v : A) := by
    simp only [Dm, mul_assoc, Units.inv_mul_cancel_left]
  have hk2 : ((v⁻¹ : Aˣ) : A) * ((uDiff⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A) =
      Dp * ((v⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A) := by
    simp only [Dp, mul_assoc, Units.mul_inv_cancel_left]
  have hA : (q : R) • (Dp * ((u : A) * (u : A))) - ((q⁻¹ : Rˣ) : R) • Dp = (u : A) := by
    calc _ = Dp * ((q : R) • (u : A) - ((q⁻¹ : Rˣ) : R) • ((u⁻¹ : Aˣ) : A)) * (u : A) := by
            simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.inv_mul,
              mul_one]
      _ = (u : A) := by rw [weyl_dPlus_mul huv huDiff, one_mul]
  have hB : (q : R) • (Dm * (((u⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A))) - ((q⁻¹ : Rˣ) : R) • Dm =
      -((u⁻¹ : Aˣ) : A) := by
    calc _ = -(Dm * (((q⁻¹ : Rˣ) : R) • (u : A) - (q : R) • ((u⁻¹ : Aˣ) : A)) *
            ((u⁻¹ : Aˣ) : A)) := by
            simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv,
              mul_one, neg_sub]
      _ = -((u⁻¹ : Aˣ) : A) := by rw [weyl_dMinus_mul huv huDiff, one_mul]
  simp only [sub_mul, mul_sub]; rw [h1, h2, h3, h4, hk1, hk2]; simp only [smul_sub]
  calc _ = ((q : R) • (Dp * ((u : A) * (u : A))) - ((q⁻¹ : Rˣ) : R) • Dp) +
            ((q : R) • (Dm * (((u⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A))) - ((q⁻¹ : Rˣ) : R) • Dm) := by
          abel
    _ = (uDiff : A) := by rw [hA, hB, ← sub_eq_add_neg, huDiff]

private lemma pi_em_ep {u v uDiff : Aˣ}
    (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A)))
    (huDiff : (uDiff : A) = (u : A) - ((u⁻¹ : Aˣ) : A)) :
    ((v : A) * (u : A) - ((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A) *
      ((((v⁻¹ : Aˣ) : A) * (u : A) - (v : A) * ((u⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A)) =
    1 - (q : R) •
      (((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A) *
        (((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A))) := by
  have h := pi_ep_em (q := q⁻¹) (u := u) (v := v⁻¹) (uDiff := uDiff) (weyl_u_mul_vInv huv) huDiff
  simp only [inv_inv] at h
  rw [show (((v⁻¹ : Aˣ) : A) - (v : A)) = -((v : A) - ((v⁻¹ : Aˣ) : A)) from (neg_sub _ _).symm]
    at h
  simp only [neg_mul, mul_neg, neg_neg] at h; exact h

/-- Conjugation of any `RepTuple` by a unit yields another `RepTuple`. -/
def conjRepTuple (t : RepTuple q A) (g : Aˣ) : RepTuple q A where
  ep := ((g⁻¹ : Aˣ) : A) * t.ep * (g : A); em := ((g⁻¹ : Aˣ) : A) * t.em * (g : A)
  k := ((g⁻¹ : Aˣ) : A) * t.k * (g : A); kp := ((g⁻¹ : Aˣ) : A) * t.kp * (g : A)
  k_ep := by
    simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc t.k, t.k_ep, smul_mul_assoc, mul_smul_comm, mul_assoc]
  k_em := by
    simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc t.k, t.k_em, smul_mul_assoc, mul_smul_comm, mul_assoc]
  kp_ep := by
    simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc t.kp, t.kp_ep, smul_mul_assoc, mul_smul_comm, mul_assoc]
  kp_em := by
    simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc t.kp, t.kp_em, smul_mul_assoc, mul_smul_comm, mul_assoc]
  k_kp := by
    simp only [mul_assoc, Units.mul_inv_cancel_left]; rw [← mul_assoc t.k, t.k_kp, mul_assoc]
  ep_em := by
    simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc t.ep, t.ep_em, sub_mul, mul_sub, one_mul, Units.inv_mul, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
  em_ep := by
    simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc t.em, t.em_ep, sub_mul, mul_sub, one_mul, Units.inv_mul, smul_mul_assoc,
      mul_smul_comm, mul_assoc]

section PiAPI
variable (ω μ : Rˣ) (u v uDiff : Aˣ) (huv : (u : A) * (v : A) = (q : R) • ((v : A) * (u : A)))
  (huDiff : (uDiff : A) = (u : A) - ((u⁻¹ : Aˣ) : A))

/-- The `RepTuple` for the second homomorphism $\pi_{\omega,\mu}$ (Section 2.2, eq. `Hom2`). -/
def weylHomPiRepTuple : RepTuple q A where
  ep := ((μ⁻¹ : Rˣ) : R) •
    ((((v⁻¹ : Aˣ) : A) * (u : A) - (v : A) * ((u⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A))
  em := (μ : R) •
    (((v : A) * (u : A) - ((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A))
  k := (ω : R) • (((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A))
  kp := ((ω⁻¹ : Rˣ) : R) • (((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A))
  k_ep := by
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [pi_k0_ep huv huDiff, smul_comm (ω : R), smul_comm ((μ⁻¹ : Rˣ) : R), smul_comm (ω : R)]
  k_em := by
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [pi_k0_em huv huDiff, smul_comm (ω : R), smul_comm (μ : R), smul_comm (ω : R)]
  kp_ep := by
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [pi_k0_ep huv huDiff, smul_comm ((ω⁻¹ : Rˣ) : R), smul_comm ((μ⁻¹ : Rˣ) : R),
      smul_comm ((ω⁻¹ : Rˣ) : R)]
  kp_em := by
    simp only [smul_mul_assoc, mul_smul_comm]
    rw [pi_k0_em huv huDiff, smul_comm ((ω⁻¹ : Rˣ) : R), smul_comm (μ : R),
      smul_comm ((ω⁻¹ : Rˣ) : R)]
  k_kp := by simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  ep_em := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, unit_mul_inv, unit_inv_mul, one_smul]
    exact pi_ep_em huv huDiff
  em_ep := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, unit_inv_mul, one_smul]
    exact pi_em_ep huv huDiff

/-- Second homomorphism $\pi_{\omega,\mu} : \mathcal{O}_q[\mathcal{K}, \mathcal{K}'] \to A$
into a $q$-Weyl algebra with invertible $\mathbf{u} - \mathbf{u}^{-1}$
(Section 2.2, eq. `Hom2`). -/
def weylHomPi : GenQOscillator R q →ₐ[R] A :=
  GenQOscillator.lift (weylHomPiRepTuple ω μ u v uDiff huv huDiff)

theorem weylHomPi_def :
    weylHomPi ω μ u v uDiff huv huDiff =
      GenQOscillator.lift (weylHomPiRepTuple ω μ u v uDiff huv huDiff) := by rfl

@[simp] theorem weylHomPi_kGen :
    weylHomPi ω μ u v uDiff huv huDiff (kGen R q) =
      (ω : R) • (((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A)) :=
  GenQOscillator.lift_kGen _
@[simp] theorem weylHomPi_kPrime :
    weylHomPi ω μ u v uDiff huv huDiff (kPrime R q) =
      ((ω⁻¹ : Rˣ) : R) • (((v : A) - ((v⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A)) :=
  GenQOscillator.lift_kPrime _
@[simp] theorem weylHomPi_ePlus :
    weylHomPi ω μ u v uDiff huv huDiff (ePlus R q) = ((μ⁻¹ : Rˣ) : R) •
      ((((v⁻¹ : Aˣ) : A) * (u : A) - (v : A) * ((u⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A)) :=
  GenQOscillator.lift_ePlus _
@[simp] theorem weylHomPi_eMinus :
    weylHomPi ω μ u v uDiff huv huDiff (eMinus R q) = (μ : R) •
      (((v : A) * (u : A) - ((v⁻¹ : Aˣ) : A) * ((u⁻¹ : Aˣ) : A)) * ((uDiff⁻¹ : Aˣ) : A)) :=
  GenQOscillator.lift_eMinus _

/-- The conjugated second homomorphism $\pi'_{\omega,\mu}(\star) =
(\mathbf{u} - \mathbf{u}^{-1})^{-1} \pi_{\omega,\mu}(\star) (\mathbf{u} - \mathbf{u}^{-1})$
(Section 2.2, eq. `Hom2-2`). -/
def weylHomPiPrime : GenQOscillator R q →ₐ[R] A :=
  GenQOscillator.lift (conjRepTuple (weylHomPiRepTuple ω μ u v uDiff huv huDiff) uDiff)

theorem weylHomPiPrime_def :
    weylHomPiPrime ω μ u v uDiff huv huDiff =
      GenQOscillator.lift (conjRepTuple (weylHomPiRepTuple ω μ u v uDiff huv huDiff) uDiff) := by
  rfl

/-- Conjugation identity $\pi'_{\omega,\mu}(x) = (\mathbf{u} - \mathbf{u}^{-1})^{-1}
\pi_{\omega,\mu}(x) (\mathbf{u} - \mathbf{u}^{-1})$ for all $x \in \mathcal{O}_q[\mathcal{K},
\mathcal{K}']$ (Section 2.2, eq. 2.11). -/
theorem weylHomPiPrime_eq_conj (x : GenQOscillator R q) :
    weylHomPiPrime ω μ u v uDiff huv huDiff x =
      ((uDiff⁻¹ : Aˣ) : A) * weylHomPi ω μ u v uDiff huv huDiff x * (uDiff : A) := by
  let conjHom : A →ₐ[R] A :=
    { toFun := fun a => ((uDiff⁻¹ : Aˣ) : A) * a * (uDiff : A)
      map_one' := by simp, map_zero' := by simp
      map_mul' := fun _ _ => by simp only [mul_assoc, Units.mul_inv_cancel_left]
      map_add' := fun _ _ => by simp [mul_add, add_mul]
      commutes' := fun _ => by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, Units.inv_mul] }
  have h : weylHomPiPrime ω μ u v uDiff huv huDiff =
      conjHom.comp (weylHomPi ω μ u v uDiff huv huDiff) := by
    apply GenQOscillator.algHom_ext <;>
      simp [weylHomPiPrime, conjRepTuple, weylHomPiRepTuple, conjHom]
  exact DFunLike.congr_fun h x

/-- Explicit formula for $\pi'_{\omega,\mu}(\mathcal{K})$ (Section 2.2, eq. `Hom2-2`). -/
@[simp] theorem weylHomPiPrime_kGen :
    weylHomPiPrime ω μ u v uDiff huv huDiff (kGen R q) =
      (ω : R) • (((uDiff⁻¹ : Aˣ) : A) * ((v : A) - ((v⁻¹ : Aˣ) : A))) := by
  rw [weylHomPiPrime_eq_conj, weylHomPi_kGen]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one]

/-- Explicit formula for $\pi'_{\omega,\mu}(\mathcal{K}')$ (Section 2.2, eq. `Hom2-2`). -/
@[simp] theorem weylHomPiPrime_kPrime :
    weylHomPiPrime ω μ u v uDiff huv huDiff (kPrime R q) =
      ((ω⁻¹ : Rˣ) : R) • (((uDiff⁻¹ : Aˣ) : A) * ((v : A) - ((v⁻¹ : Aˣ) : A))) := by
  rw [weylHomPiPrime_eq_conj, weylHomPi_kPrime]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one]

/-- Explicit formula for $\pi'_{\omega,\mu}(\mathcal{E}^+)$ (Section 2.2, eq. `Hom2-2`). -/
@[simp] theorem weylHomPiPrime_ePlus :
    weylHomPiPrime ω μ u v uDiff huv huDiff (ePlus R q) =
      (((q : R) * ((μ⁻¹ : Rˣ) : R)) : R) •
        (((uDiff⁻¹ : Aˣ) : A) * ((u : A) * ((v⁻¹ : Aˣ) : A) - ((u⁻¹ : Aˣ) : A) * (v : A))) := by
  rw [weylHomPiPrime_eq_conj, weylHomPi_ePlus]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one]
  rw [weyl_vInv_mul_u huv, weyl_v_mul_uInv huv, ← smul_sub, mul_smul_comm, smul_smul, mul_comm]

/-- Explicit formula for $\pi'_{\omega,\mu}(\mathcal{E}^-)$ (Section 2.2, eq. `Hom2-2`). -/
@[simp] theorem weylHomPiPrime_eMinus :
    weylHomPiPrime ω μ u v uDiff huv huDiff (eMinus R q) =
      (((μ : R) * ((q⁻¹ : Rˣ) : R)) : R) •
        (((uDiff⁻¹ : Aˣ) : A) * ((u : A) * (v : A) - ((u⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A))) := by
  rw [weylHomPiPrime_eq_conj, weylHomPi_eMinus]
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, Units.inv_mul, mul_one]
  rw [weyl_v_mul_u huv, weyl_vInv_mul_uInv huv, ← smul_sub, mul_smul_comm, smul_smul]

end PiAPI
end SecondHom

private def intDiag (d : ℤ → ℂ) : Module.End ℂ (ℤ → ℂ) :=
  { toFun := fun f m => d m * f m, map_add' := fun _ _ => by ext m; simp [mul_add]
    map_smul' := fun _ _ => by ext m; simp [mul_left_comm] }

private noncomputable def intDiagUnit (d : ℤ → ℂ) (hd : ∀ m, d m ≠ 0) :
    (Module.End ℂ (ℤ → ℂ))ˣ where
  val := intDiag d; inv := intDiag (fun m => (d m)⁻¹)
  val_inv := by
    ext f m; change d m * ((d m)⁻¹ * f m) = f m; rw [← mul_assoc, mul_inv_cancel₀ (hd m), one_mul]
  inv_val := by
    ext f m; change (d m)⁻¹ * (d m * f m) = f m; rw [← mul_assoc, inv_mul_cancel₀ (hd m), one_mul]

/-- Non-vacuity of the hypotheses of `weylHomPi` and `weylHomPiPrime`: concrete operators
`u, v, uDiff` in `Module.End ℂ (ℤ → ℂ)` for $q = 1/2$ and $\gamma = 3$ satisfying
$\mathbf{u}\mathbf{v} = q\mathbf{v}\mathbf{u}$ and $\mathbf{u} - \mathbf{u}^{-1}$ invertible. -/
theorem weylHomPi_nonvacuous :
    ∃ (q : ℂˣ) (u v uDiff : (Module.End ℂ (ℤ → ℂ))ˣ),
      (q : ℂ) = (1 / 2 : ℂ) ∧
      (u : Module.End ℂ (ℤ → ℂ)) * (v : Module.End ℂ (ℤ → ℂ)) =
        (q : ℂ) • ((v : Module.End ℂ (ℤ → ℂ)) * (u : Module.End ℂ (ℤ → ℂ))) ∧
      (uDiff : Module.End ℂ (ℤ → ℂ)) =
        (u : Module.End ℂ (ℤ → ℂ)) - ((u⁻¹ : (Module.End ℂ (ℤ → ℂ))ˣ) : Module.End ℂ (ℤ → ℂ)) := by
  have hq0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  let d : ℤ → ℂ := fun m => (3 : ℂ) * (1 / 2 : ℂ) ^ m
  have hd : ∀ m, d m ≠ 0 := fun m => mul_ne_zero (by norm_num) (zpow_ne_zero m hq0)
  have hdiff : ∀ m, d m - (d m)⁻¹ ≠ 0 := by
    intro m h
    have h1 : d m = (d m)⁻¹ := sub_eq_zero.mp h
    have hsq : d m ^ 2 = 1 := calc
      d m ^ 2 = d m * d m := sq _
      _ = d m * (d m)⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ (hd m)
    have hreal : (3 : ℝ) * (1 / 2 : ℝ) ^ m = 1 := by
      have hpos : (0 : ℝ) < (3 : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
      have hsqR : ((3 : ℝ) * (1 / 2 : ℝ) ^ m) ^ 2 = 1 := by
        have hc : (((3 : ℝ) * (1 / 2 : ℝ) ^ m) ^ 2 : ℂ) = (1 : ℂ) := by push_cast; exact hsq
        exact_mod_cast hc
      nlinarith
    cases m with
    | ofNat k =>
      have hk : (3 : ℝ) = (2 : ℝ) ^ k := by
        simp only [Int.ofNat_eq_natCast, zpow_natCast, one_div, inv_pow] at hreal
        have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp at hreal; linarith
      have hkNat : (3 : ℕ) = 2 ^ k := by exact_mod_cast hk
      cases k with
      | zero => norm_num at hkNat
      | succ k' =>
        have : 2 ∣ (3 : ℕ) := by rw [hkNat]; exact dvd_pow_self 2 (Nat.succ_ne_zero k')
        omega
    | negSucc k =>
      have hge : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      simp only [zpow_negSucc, one_div, inv_pow, inv_inv] at hreal; nlinarith
  let v : (Module.End ℂ (ℤ → ℂ))ˣ :=
    { val := { toFun := fun f m => f (m - 1), map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
      inv := { toFun := fun f m => f (m + 1), map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }
      val_inv := by ext f m; change f (m - 1 + 1) = f m; simp
      inv_val := by ext f m; change f (m + 1 - 1) = f m; simp }
  refine ⟨Units.mk0 (1 / 2 : ℂ) hq0, intDiagUnit d hd, v, intDiagUnit _ hdiff, rfl, ?_, ?_⟩
  · ext f m; change d m * f (m - 1) = (1 / 2 : ℂ) * (d (m - 1) * f (m - 1))
    have hm : (1 / 2 : ℂ) ^ m = (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (m - 1) := by
      rw [← zpow_one_add₀ hq0]; congr 1; ring
    simp only [d, hm]; ring
  · ext f m; change (d m - (d m)⁻¹) * f m = d m * f m - (d m)⁻¹ * f m; rw [sub_mul]

end WeylHomomorphisms

/-! ## Section 2.3: Relation to the Six-Vertex $R$-Matrix -/

section SixVertexRLL

/-- Conjugation formula for the spectral-parameter $L$-operator
$L(\lambda) = \mathrm{diag}(1, \lambda)\, L\, \mathrm{diag}(1, \lambda)^{-1}$
(Section 2.3, eq. `Lop`). -/
theorem lMatrixParam_eq_diag_conj {K : Type*} [Field K] (q lam : Kˣ) :
    lMatrixParam q lam =
      (Matrix.diagonal ![1, (lam : K)]).map (algebraMap K (GenQOscillator K q)) *
        lMatrix K q *
        (Matrix.diagonal ![1, ((lam⁻¹ : Kˣ) : K)]).map (algebraMap K (GenQOscillator K q)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lMatrixParam_def, lMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
      Algebra.algebraMap_eq_smul_one, smul_smul]

/-- The six-vertex $RLL$ relation for a spectral-parameter family $M(\lambda)$ of
$2 \times 2$ matrices over $\mathcal{O}_q[\mathcal{K}, \mathcal{K}']$
(Section 2.3, eq. 2.15). -/
def SatisfiesSixVertexRLL {K : Type*} [Field K] (q : Kˣ)
    (M : Kˣ → Matrix (Fin 2) (Fin 2) (GenQOscillator K q)) : Prop :=
  ∀ (lam mu : Kˣ) (i₁ i₂ k₁ k₂ : Fin 2),
    ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
      sixVertexR (q : K) (lam : K) (mu : K) (i₁, i₂) (j₁, j₂) •
        (M lam j₁ k₁ * M mu j₂ k₂) =
    ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
      sixVertexR (q : K) (lam : K) (mu : K) (j₁, j₂) (k₁, k₂) •
        (M mu i₂ j₂ * M lam i₁ j₁)

/-- The six-vertex $RLL$ relation for $L(\lambda)$ (Section 2.3, eq. 2.15). -/
theorem sixVertex_RLL {K : Type*} [Field K] (q lam mu : Kˣ) (i₁ i₂ k₁ k₂ : Fin 2) :
    ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
      sixVertexR (q : K) (lam : K) (mu : K) (i₁, i₂) (j₁, j₂) •
        (lMatrixParam q lam j₁ k₁ * lMatrixParam q mu j₂ k₂) =
    ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
      sixVertexR (q : K) (lam : K) (mu : K) (j₁, j₂) (k₁, k₂) •
        (lMatrixParam q mu i₂ j₂ * lMatrixParam q lam i₁ j₁) := by
  have hq : (q : K) ≠ 0 := q.ne_zero
  have hl : (lam : K) ≠ 0 := lam.ne_zero
  have hm : (mu : K) ≠ 0 := mu.ne_zero
  have hqi : ((q⁻¹ : Kˣ) : K) = (q : K)⁻¹ := Units.val_inv_eq_inv_val q
  have hli : ((lam⁻¹ : Kˣ) : K) = (lam : K)⁻¹ := Units.val_inv_eq_inv_val lam
  have hmi : ((mu⁻¹ : Kˣ) : K) = (mu : K)⁻¹ := Units.val_inv_eq_inv_val mu
  have hk_kp : kPrime K q * kGen K q = kGen K q * kPrime K q := (kGen_mul_kPrime).symm
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases k₁ <;> fin_cases k₂ <;>
    simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, sixVertexR_apply,
      lMatrixParam_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_smul, add_zero, zero_add,
      mul_neg, neg_mul, neg_zero, neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul,
      kGen_mul_ePlus, kGen_mul_eMinus, kPrime_mul_ePlus, kPrime_mul_eMinus, hk_kp,
      ePlus_mul_eMinus, eMinus_mul_ePlus, hqi, hli, hmi, sub_eq_add_neg, smul_add, ← neg_smul]
  all_goals first
    | (abel; done)
    | (simp only [← add_smul]
       congr 1; simp only [qBracket_def]; field [hq, hl, hm])
    | ((conv_lhs => rw [add_left_comm]); (conv_rhs => rw [add_left_comm])
       rw [← add_smul, ← add_smul]; congr 2; simp only [qBracket_def]; field [hq, hl, hm])
    | (rw [add_assoc, add_assoc, ← add_smul, ← add_smul]
       congr 2; simp only [qBracket_def]; field [hq, hl, hm])

/-- The first Pauli matrix $\sigma_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def sigmaX (R : Type*) [Semiring R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]

theorem sigmaX_def (R : Type*) [Semiring R] : sigmaX R = !![0, 1; 1, 0] := by rfl

private def fin2Swap : Fin 2 ≃ Fin 2 :=
  { toFun := fun i => if i = 0 then 1 else 0, invFun := fun i => if i = 0 then 1 else 0
    left_inv := fun i => by fin_cases i <;> rfl, right_inv := fun i => by fin_cases i <;> rfl }

private lemma fin2Swap_fin2Swap (i : Fin 2) : fin2Swap (fin2Swap i) = i := by fin_cases i <;> rfl

private lemma sixVertexR_swap {K : Type*} [Field K] (q lam mu : K) (i₁ i₂ j₁ j₂ : Fin 2) :
    sixVertexR q lam mu (fin2Swap i₁, fin2Swap i₂) (fin2Swap j₁, fin2Swap j₂) =
      sixVertexR q lam mu (i₁, i₂) (j₁, j₂) := by
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [fin2Swap, sixVertexR_apply]

private lemma mul_sigmaX_apply {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) : (M * sigmaX R) i j = M i (fin2Swap j) := by
  fin_cases i <;> fin_cases j <;> simp [sigmaX_def, fin2Swap, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sigmaX_mul_apply {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) : (sigmaX R * M) i j = M (fin2Swap i) j := by
  fin_cases i <;> fin_cases j <;> simp [sigmaX_def, fin2Swap, Matrix.mul_apply, Fin.sum_univ_two]

/-- Right multiplication by $\sigma_x$ preserves the six-vertex $RLL$ relation
(Section 2.3, L371–372). -/
theorem satisfiesSixVertexRLL_mul_sigmaX {K : Type*} [Field K] {q : Kˣ}
    {M : Kˣ → Matrix (Fin 2) (Fin 2) (GenQOscillator K q)} (hM : SatisfiesSixVertexRLL q M) :
    SatisfiesSixVertexRLL q (fun lam => M lam * sigmaX (GenQOscillator K q)) := by
  intro lam mu i₁ i₂ k₁ k₂; simp only [mul_sigmaX_apply]
  rw [hM lam mu i₁ i₂ (fin2Swap k₁) (fin2Swap k₂)]
  refine (Equiv.sum_comp fin2Swap _).symm.trans ?_
  refine Finset.sum_congr rfl fun j₁ _ => (Equiv.sum_comp fin2Swap _).symm.trans ?_
  exact Finset.sum_congr rfl fun j₂ _ => by rw [sixVertexR_swap]

/-- Left multiplication by $\sigma_x$ preserves the six-vertex $RLL$ relation
(Section 2.3, L371–372). -/
theorem satisfiesSixVertexRLL_sigmaX_mul {K : Type*} [Field K] {q : Kˣ}
    {M : Kˣ → Matrix (Fin 2) (Fin 2) (GenQOscillator K q)} (hM : SatisfiesSixVertexRLL q M) :
    SatisfiesSixVertexRLL q (fun lam => sigmaX (GenQOscillator K q) * M lam) := by
  intro lam mu i₁ i₂ k₁ k₂; simp only [sigmaX_mul_apply]
  rw [← hM lam mu (fin2Swap i₁) (fin2Swap i₂) k₁ k₂]
  refine (Equiv.sum_comp fin2Swap _).symm.trans ?_
  refine Finset.sum_congr rfl fun j₁ _ => (Equiv.sum_comp fin2Swap _).symm.trans ?_
  exact Finset.sum_congr rfl fun j₂ _ => by
    rw [← sixVertexR_swap (i₁ := fin2Swap i₁), fin2Swap_fin2Swap, fin2Swap_fin2Swap,
      fin2Swap_fin2Swap, fin2Swap_fin2Swap]

/-- The six-vertex $RLL$ relation holds for $L(\lambda)\sigma_x$, $\sigma_x L(\lambda)$, and
$\sigma_x L(\lambda)\sigma_x$ (Section 2.3, L371–372). -/
theorem sixVertex_RLL_sigmaX_variants {K : Type*} [Field K] (q : Kˣ) :
    SatisfiesSixVertexRLL q (fun lam => lMatrixParam q lam * sigmaX (GenQOscillator K q)) ∧
    SatisfiesSixVertexRLL q (fun lam => sigmaX (GenQOscillator K q) * lMatrixParam q lam) ∧
    SatisfiesSixVertexRLL q (fun lam =>
      sigmaX (GenQOscillator K q) * lMatrixParam q lam * sigmaX (GenQOscillator K q)) :=
  have hL : SatisfiesSixVertexRLL q (lMatrixParam q) := sixVertex_RLL q
  ⟨satisfiesSixVertexRLL_mul_sigmaX hL, satisfiesSixVertexRLL_sigmaX_mul hL,
   satisfiesSixVertexRLL_mul_sigmaX (satisfiesSixVertexRLL_sigmaX_mul hL)⟩

end SixVertexRLL

/-! ## Appendix D: Additional Representations of $\mathcal{O}_q[\mathcal{K}, \mathcal{K}']$ -/

section AppendixD

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [sq, ← Complex.cpow_add _ _ hz]; norm_num

private def natDiag (c : ℕ → ℂ) : Module.End ℂ (ℕ → ℂ) :=
  { toFun := fun f a => c a * f a, map_add' := fun _ _ => by ext a; simp [mul_add]
    map_smul' := fun _ _ => by ext a; simp [mul_left_comm] }

private def natRaise (c : ℕ → ℂ) : Module.End ℂ (ℕ → ℂ) :=
  { toFun := fun f a => match a with | 0 => 0 | n + 1 => c n * f n
    map_add' := fun _ _ => by ext a; cases a <;> simp [mul_add]
    map_smul' := fun _ _ => by ext a; cases a <;> simp [mul_left_comm] }

private def natLower (c : ℕ → ℂ) : Module.End ℂ (ℕ → ℂ) :=
  { toFun := fun f a => c a * f (a + 1), map_add' := fun _ _ => by ext a; simp [mul_add]
    map_smul' := fun _ _ => by ext a; simp [mul_left_comm] }

private def swapRepTuple {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {q : Rˣ}
    (t : RepTuple q⁻¹ A) : RepTuple q A where
  ep := t.em; em := t.ep; k := t.k; kp := t.kp
  k_ep := by simpa [inv_inv] using t.k_em
  k_em := t.k_ep
  kp_ep := by simpa [inv_inv] using t.kp_em
  kp_em := t.kp_ep; k_kp := t.k_kp; ep_em := t.em_ep
  em_ep := by simpa [inv_inv] using t.ep_em

private noncomputable def natRaiseOscRepTuple (q : ℂˣ) (ω : ℂ) (hω : ω ≠ 0) (k0 c d : ℕ → ℂ)
    (hk : ∀ a, k0 (a + 1) = (q : ℂ) * k0 a) (h0 : k0 0 * k0 0 = (q : ℂ))
    (hcd : ∀ a, c a * d a = 1 - (q : ℂ) * (k0 a * k0 a)) :
    RepTuple q (Module.End ℂ (ℕ → ℂ)) where
  ep := natRaise c; em := natLower d
  k := natDiag (fun a => ω * k0 a); kp := natDiag (fun a => ω⁻¹ * k0 a)
  k_ep := by
    ext f a; cases a <;>
      simp [natDiag, natRaise, hk]; ring
  k_em := by
    have hq : (q : ℂ) ≠ 0 := q.ne_zero
    ext f a; simp [natDiag, natLower, Units.val_inv_eq_inv_val, hk]; field [hq]
  kp_ep := by
    ext f a; cases a <;>
      simp [natDiag, natRaise, hk]; ring
  kp_em := by
    have hq : (q : ℂ) ≠ 0 := q.ne_zero
    ext f a; simp [natDiag, natLower, Units.val_inv_eq_inv_val, hk]; field [hq]
  k_kp := by ext f a; simp [natDiag]; ring
  ep_em := by
    have hq : (q : ℂ) ≠ 0 := q.ne_zero
    ext f a; cases a with
    | zero =>
      simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, natDiag, natRaise, natLower, LinearMap.coe_mk,
        AddHom.coe_mk, Units.val_inv_eq_inv_val]
      rw [show ω * k0 0 * (ω⁻¹ * k0 0 * f 0) = (k0 0 * k0 0) * f 0 by field [hω], h0]; field [hq]
    | succ a =>
      simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, natDiag, natRaise, natLower, LinearMap.coe_mk,
        AddHom.coe_mk, Units.val_inv_eq_inv_val, hk]
      rw [show c a * (d a * f (a + 1)) = (c a * d a) * f (a + 1) by ring, hcd]; field [hq, hω]
  em_ep := by
    ext f a
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, natDiag, natRaise, natLower, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [show d a * (c a * f a) = (c a * d a) * f a by ring, hcd]; field [hω]

/-! ### Appendix D.1: Anti-Fock Representation $\widetilde{\mathbb{F}}$ -/

/-- Diagonal operator $\widetilde{\phi}_{\omega,\lambda}(\mathcal{K}) |a\rangle =
\omega q^{-a-1/2} |a\rangle$ on $\mathbb{N} \to \mathbb{C}$ (Appendix D.1, eq. `MyF2`). -/
noncomputable def antiFockK (q qh ω : ℂ) : Module.End ℂ (ℕ → ℂ) :=
  natDiag (fun a => ω * qh⁻¹ * (q ^ a)⁻¹)

/-- Diagonal operator $\widetilde{\phi}_{\omega,\lambda}(\mathcal{K}') |a\rangle =
\omega^{-1} q^{-a-1/2} |a\rangle$ on $\mathbb{N} \to \mathbb{C}$ (Appendix D.1, eq. `MyF2`). -/
noncomputable def antiFockKPrime (q qh ω : ℂ) : Module.End ℂ (ℕ → ℂ) :=
  natDiag (fun a => ω⁻¹ * qh⁻¹ * (q ^ a)⁻¹)

/-- Lowering operator $\widetilde{\phi}_{\omega,\lambda}(\mathcal{E}^+) |a\rangle =
(-\lambda)^{-1} q^{-a} \sqrt{1 - q^{2a}} |a - 1\rangle$ (Appendix D.1, eq. `MyF2`). -/
noncomputable def antiFockEPlus (q lam : ℂ) : Module.End ℂ (ℕ → ℂ) :=
  natLower (fun a => (-lam)⁻¹ * ((1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) / q ^ (a + 1)))

/-- Raising operator $\widetilde{\phi}_{\omega,\lambda}(\mathcal{E}^-) |a\rangle =
\lambda q^{-(a+1)} \sqrt{1 - q^{2a+2}} |a + 1\rangle$ (Appendix D.1, eq. `MyF2`). -/
noncomputable def antiFockEMinus (q lam : ℂ) : Module.End ℂ (ℕ → ℂ) :=
  natRaise (fun a => lam * ((1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) / q ^ (a + 1)))

@[simp] theorem antiFockK_apply (q qh ω : ℂ) (f : ℕ → ℂ) (a : ℕ) :
    antiFockK q qh ω f a = ω * qh⁻¹ * (q ^ a)⁻¹ * f a := by rfl
@[simp] theorem antiFockKPrime_apply (q qh ω : ℂ) (f : ℕ → ℂ) (a : ℕ) :
    antiFockKPrime q qh ω f a = ω⁻¹ * qh⁻¹ * (q ^ a)⁻¹ * f a := by rfl
@[simp] theorem antiFockEPlus_apply (q lam : ℂ) (f : ℕ → ℂ) (a : ℕ) :
    antiFockEPlus q lam f a =
      (-lam)⁻¹ * ((1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) / q ^ (a + 1)) * f (a + 1) := by rfl
@[simp] theorem antiFockEMinus_apply_zero (q lam : ℂ) (f : ℕ → ℂ) :
    antiFockEMinus q lam f 0 = 0 := by rfl
@[simp] theorem antiFockEMinus_apply_succ (q lam : ℂ) (f : ℕ → ℂ) (a : ℕ) :
    antiFockEMinus q lam f (a + 1) =
      lam * ((1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) / q ^ (a + 1)) * f a := by rfl

section AntiFockAPI
variable {q qh ω lam : ℂ} (hqh : qh ^ 2 = q) (hqh0 : qh ≠ 0) (hω : ω ≠ 0) (hlam : lam ≠ 0)

/-- The `RepTuple` for the anti-Fock representation $\widetilde{\mathbb{F}}$ on
$\mathbb{N} \to \mathbb{C}$ (Appendix D.1, eq. `MyF2`). -/
noncomputable def antiFockRepTuple :
    RepTuple (Units.mk0 q (by rw [← hqh]; exact pow_ne_zero 2 hqh0)) (Module.End ℂ (ℕ → ℂ)) :=
  have hq : q ≠ 0 := by rw [← hqh]; exact pow_ne_zero 2 hqh0
  swapRepTuple (natRaiseOscRepTuple (Units.mk0 q hq)⁻¹ ω hω (fun a => qh⁻¹ * (q ^ a)⁻¹)
    (fun a => lam * ((1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) / q ^ (a + 1)))
    (fun a => (-lam)⁻¹ * ((1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) / q ^ (a + 1)))
    (fun a => by simp only [Units.val_inv_eq_inv_val, Units.val_mk0, pow_succ]; field [hq, hqh0])
    (by simp only [Units.val_inv_eq_inv_val, Units.val_mk0, pow_zero, inv_one, mul_one, ← hqh]
        field [hqh0])
    (fun a => by
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
      have h1 : lam * ((1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) / q ^ (a + 1)) *
          ((-lam)⁻¹ * ((1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) / q ^ (a + 1))) =
          -((1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ)) ^ 2 / (q ^ (a + 1)) ^ 2 := by field [hq, hlam]
      have hpow : q ^ (2 * a + 2) = (q ^ (a + 1)) ^ 2 := by rw [← pow_mul]; congr 1; ring
      rw [h1, cpow_half_sq, hpow, pow_succ, ← hqh]; field [hqh0]))

/-- The anti-Fock representation homomorphism $\widetilde{\phi}_{\omega,\lambda}$
(Appendix D.1, eq. `MyF2`). -/
noncomputable def antiFockHom :
    GenQOscillator ℂ (Units.mk0 q (by rw [← hqh]; exact pow_ne_zero 2 hqh0)) →ₐ[ℂ]
      Module.End ℂ (ℕ → ℂ) :=
  GenQOscillator.lift (antiFockRepTuple hqh hqh0 hω hlam)

theorem antiFockHom_def :
    antiFockHom hqh hqh0 hω hlam = GenQOscillator.lift (antiFockRepTuple hqh hqh0 hω hlam) := by
  rfl

end AntiFockAPI

/-! ### Appendix D.1: Tensor Product $\mathbb{F} \otimes \widetilde{\mathbb{F}}$ -/

private noncomputable def fockRepTuple {q qh ω lam : ℂ} (hqh : qh ^ 2 = q)
    (hqh0 : qh ≠ 0) (hω : ω ≠ 0) (hlam : lam ≠ 0) :
    RepTuple (Units.mk0 q (by rw [← hqh]; exact pow_ne_zero 2 hqh0)) (Module.End ℂ (ℕ → ℂ)) :=
  have hq : q ≠ 0 := by rw [← hqh]; exact pow_ne_zero 2 hqh0
  natRaiseOscRepTuple (Units.mk0 q hq) ω hω (fun a => qh * q ^ a)
    (fun a => lam⁻¹ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ))
    (fun a => lam * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ))
    (fun a => by simp only [Units.val_mk0, pow_succ]; ring) (by simp [← hqh, sq])
    (fun a => by
      simp only [Units.val_mk0]
      have h1 : lam⁻¹ * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ) *
          (lam * (1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ)) =
          ((1 - q ^ (2 * a + 2)) ^ (1 / 2 : ℂ)) ^ 2 := by field [hlam]
      have hpow : q ^ (2 * a + 2) = q ^ 2 * (q ^ a) ^ 2 := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [h1, cpow_half_sq, hpow, ← hqh]; ring)

private def endLeftHom : Module.End ℂ (ℕ → ℂ) →ₐ[ℂ] Module.End ℂ (ℕ × ℕ → ℂ) :=
  { toFun := fun A =>
      { toFun := fun f p => A (fun a => f (a, p.2)) p.1
        map_add' := fun _ _ => by ext ⟨a, b⟩; exact congrFun (A.map_add _ _) a
        map_smul' := fun c _ => by ext ⟨a, b⟩; exact congrFun (A.map_smul c _) a }
    map_one' := by ext f ⟨a, b⟩; rfl, map_mul' := fun _ _ => by ext f ⟨a, b⟩; rfl
    map_zero' := by ext f ⟨a, b⟩; rfl, map_add' := fun _ _ => by ext f ⟨a, b⟩; rfl
    commutes' := fun _ => by ext f ⟨a, b⟩; rfl }

private def endRightHom : Module.End ℂ (ℕ → ℂ) →ₐ[ℂ] Module.End ℂ (ℕ × ℕ → ℂ) :=
  { toFun := fun B =>
      { toFun := fun f p => B (fun b => f (p.1, b)) p.2
        map_add' := fun _ _ => by ext ⟨a, b⟩; exact congrFun (B.map_add _ _) b
        map_smul' := fun c _ => by ext ⟨a, b⟩; exact congrFun (B.map_smul c _) b }
    map_one' := by ext f ⟨a, b⟩; rfl, map_mul' := fun _ _ => by ext f ⟨a, b⟩; rfl
    map_zero' := by ext f ⟨a, b⟩; rfl, map_add' := fun _ _ => by ext f ⟨a, b⟩; rfl
    commutes' := fun _ => by ext f ⟨a, b⟩; rfl }

private def IsSimpleNatOp (A : Module.End ℂ (ℕ → ℂ)) : Prop :=
  (∃ c, A = natDiag c) ∨ (∃ c, A = natRaise c) ∨ (∃ c, A = natLower c)

private lemma endLeft_comm_endRight_of_simple {A B : Module.End ℂ (ℕ → ℂ)}
    (hA : IsSimpleNatOp A) (hB : IsSimpleNatOp B) : Commute (endLeftHom A) (endRightHom B) := by
  rcases hA with ⟨c₁, rfl⟩ | ⟨c₁, rfl⟩ | ⟨c₁, rfl⟩ <;>
    rcases hB with ⟨c₂, rfl⟩ | ⟨c₂, rfl⟩ | ⟨c₂, rfl⟩ <;>
    · ext f ⟨a, b⟩; cases a <;> cases b <;>
        simp [endLeftHom, endRightHom, natDiag, natRaise, natLower] <;> ring

private lemma commute_algHom_of_gens {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {q : Rˣ}
    (f : GenQOscillator R q →ₐ[R] A) (b : A) (hep : Commute (f (ePlus R q)) b)
    (hem : Commute (f (eMinus R q)) b) (hk : Commute (f (kGen R q)) b)
    (hkp : Commute (f (kPrime R q)) b) (x : GenQOscillator R q) : Commute (f x) b := by
  let S : Subalgebra R (GenQOscillator R q) :=
    { carrier := {a | Commute (f a) b}
      mul_mem' := fun ha hb => by change Commute (f (_ * _)) b; rw [map_mul]; exact ha.mul_left hb
      one_mem' := by change Commute (f 1) b; rw [map_one]; exact Commute.one_left b
      add_mem' := fun ha hb => by change Commute (f (_ + _)) b; rw [map_add]; exact ha.add_left hb
      zero_mem' := by change Commute (f 0) b; rw [map_zero]; exact Commute.zero_left b
      algebraMap_mem' := fun r => by
        change Commute (f (algebraMap R _ r)) b
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        exact (Commute.one_left b).smul_left r }
  exact (by rw [subalgebra_eq_top_of_gens S hep hem hk hkp]; trivial : x ∈ S)

/-- Ground vector $|\!|\psi_0\rangle = |0\rangle \otimes |0\rangle$ in
$\mathbb{F} \otimes \widetilde{\mathbb{F}}$ (Appendix D.1, L2342). -/
def fockAntiFockPsi0 : ℕ × ℕ → ℂ := fun p => if p = (0, 0) then 1 else 0

/-- The finite-dimensional subspace $\mathbb{J}_n = \mathrm{Span}\{|a\rangle \otimes |b\rangle :
a + b = n\} \subset \mathbb{F} \otimes \widetilde{\mathbb{F}}$ (Appendix D.1, L2356–2358). -/
def subspaceJ (n : ℕ) : Submodule ℂ (ℕ × ℕ → ℂ) where
  carrier := {f | ∀ a b, a + b ≠ n → f (a, b) = 0}
  add_mem' hf hg a b hab := by simp [hf a b hab, hg a b hab]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hf a b hab := by simp [hf a b hab]

@[simp] theorem mem_subspaceJ {n : ℕ} {f : ℕ × ℕ → ℂ} :
    f ∈ subspaceJ n ↔ ∀ a b, a + b ≠ n → f (a, b) = 0 := Iff.rfl

/-- Explicit linear isomorphism $\mathbb{J}_n \simeq \mathbb{C}^{n+1}$, certifying that
$\dim \mathbb{J}_n = n + 1$ (Appendix D.1, L2355–2357). -/
def subspaceJEquivFin (n : ℕ) : subspaceJ n ≃ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun f i := f.1 (i.1, n - i.1)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun v := ⟨fun p => if h : p.1 + p.2 = n then v ⟨p.1, by omega⟩ else 0,
    fun _ _ hab => dite_eq_right_iff.mpr fun h => (hab h).elim⟩
  left_inv f := by
    ext ⟨a, b⟩; by_cases h : a + b = n
    · have hb : n - a = b := by omega
      simp [h, hb]
    · simp [h, f.2 a b h]
  right_inv v := by
    ext i; change (if h : i.1 + (n - i.1) = n then v ⟨i.1, by omega⟩ else 0) = v i
    have h : i.1 + (n - i.1) = n := by omega
    simp [h]

section FockAntiFock
variable {q qh ω₁ lam₁ ω₂ lam₂ : ℂ} (hqh : qh ^ 2 = q) (hqh0 : qh ≠ 0)
  (hω₁ : ω₁ ≠ 0) (hlam₁ : lam₁ ≠ 0) (hω₂ : ω₂ ≠ 0) (hlam₂ : lam₂ ≠ 0)

/-- Coproduct representation $\mathbb{F}_{\omega_1,\lambda_1} \otimes
\widetilde{\mathbb{F}}_{\omega_2,\lambda_2}$ on $\mathbb{N} \times \mathbb{N} \to \mathbb{C}$
built via Section 2.1's `coproduct` (Appendix D.1, eq. `Add-FnF`). -/
noncomputable def fockAntiFockHom :
    GenQOscillator ℂ (Units.mk0 q (by rw [← hqh]; exact pow_ne_zero 2 hqh0)) →ₐ[ℂ]
      Module.End ℂ (ℕ × ℕ → ℂ) :=
  let t₁ := fockRepTuple hqh hqh0 hω₁ hlam₁
  let t₂ := antiFockRepTuple hqh hqh0 hω₂ hlam₂
  let f₁ := endLeftHom.comp (GenQOscillator.lift t₁)
  let f₂ := endRightHom.comp (GenQOscillator.lift t₂)
  have hs₁ : IsSimpleNatOp t₁.ep ∧ IsSimpleNatOp t₁.em ∧ IsSimpleNatOp t₁.k ∧ IsSimpleNatOp t₁.kp :=
    ⟨Or.inr (Or.inl ⟨_, rfl⟩), Or.inr (Or.inr ⟨_, rfl⟩), Or.inl ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩⟩
  have hs₂ : IsSimpleNatOp t₂.ep ∧ IsSimpleNatOp t₂.em ∧ IsSimpleNatOp t₂.k ∧ IsSimpleNatOp t₂.kp :=
    ⟨Or.inr (Or.inr ⟨_, rfl⟩), Or.inr (Or.inl ⟨_, rfl⟩), Or.inl ⟨_, rfl⟩, Or.inl ⟨_, rfl⟩⟩
  have hgen : ∀ B, IsSimpleNatOp B → ∀ x, Commute (f₁ x) (endRightHom B) := fun B hB =>
    commute_algHom_of_gens f₁ (endRightHom B)
      (by simpa [f₁] using endLeft_comm_endRight_of_simple hs₁.1 hB)
      (by simpa [f₁] using endLeft_comm_endRight_of_simple hs₁.2.1 hB)
      (by simpa [f₁] using endLeft_comm_endRight_of_simple hs₁.2.2.1 hB)
      (by simpa [f₁] using endLeft_comm_endRight_of_simple hs₁.2.2.2 hB)
  (Algebra.TensorProduct.lift f₁ f₂ fun x y =>
    (commute_algHom_of_gens f₂ (f₁ x)
      (by simpa [f₂] using (hgen _ hs₂.1 x).symm) (by simpa [f₂] using (hgen _ hs₂.2.1 x).symm)
      (by simpa [f₂] using (hgen _ hs₂.2.2.1 x).symm)
      (by simpa [f₂] using (hgen _ hs₂.2.2.2 x).symm) y).symm).comp (coproduct ℂ _)

private lemma fockAntiFockHom_kGen :
    fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ (kGen ℂ _) =
      endLeftHom (fockRepTuple hqh hqh0 hω₁ hlam₁).em * endRightHom (antiFockK q qh ω₂) +
      endLeftHom (fockRepTuple hqh hqh0 hω₁ hlam₁).k * endRightHom (antiFockEPlus q lam₂) := by
  simp [fockAntiFockHom, antiFockRepTuple, swapRepTuple, natRaiseOscRepTuple, antiFockK,
    antiFockEPlus, mul_assoc]

private lemma fockAntiFockHom_kPrime :
    fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ (kPrime ℂ _) =
      endLeftHom (fockRepTuple hqh hqh0 hω₁ hlam₁).kp * endRightHom (antiFockEMinus q lam₂) +
      endLeftHom (fockRepTuple hqh hqh0 hω₁ hlam₁).ep * endRightHom (antiFockKPrime q qh ω₂) := by
  simp [fockAntiFockHom, antiFockRepTuple, swapRepTuple, natRaiseOscRepTuple, antiFockKPrime,
    antiFockEMinus, mul_assoc]

private lemma fockAntiFockHom_ePlus :
    fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ (ePlus ℂ _) =
      endLeftHom (fockRepTuple hqh hqh0 hω₁ hlam₁).ep * endRightHom (antiFockEPlus q lam₂) -
      endLeftHom (fockRepTuple hqh hqh0 hω₁ hlam₁).kp * endRightHom (antiFockK q qh ω₂) := by
  simp [fockAntiFockHom, antiFockRepTuple, swapRepTuple, natRaiseOscRepTuple, antiFockK,
    antiFockEPlus, mul_assoc]

private lemma fockAntiFockHom_eMinus :
    fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ (eMinus ℂ _) =
      endLeftHom (fockRepTuple hqh hqh0 hω₁ hlam₁).em * endRightHom (antiFockEMinus q lam₂) -
      endLeftHom (fockRepTuple hqh hqh0 hω₁ hlam₁).k * endRightHom (antiFockKPrime q qh ω₂) := by
  simp [fockAntiFockHom, antiFockRepTuple, swapRepTuple, natRaiseOscRepTuple, antiFockKPrime,
    antiFockEMinus, mul_assoc]

/-- Basis vectors $|\!|\psi_n\rangle = \Delta(\mathcal{K}')^n |\!|\psi_0\rangle$ of
$\mathbb{N}_0 \subset \mathbb{F} \otimes \widetilde{\mathbb{F}}$ (Appendix D.1, L2342–2344). -/
noncomputable def fockAntiFockPsi (n : ℕ) : ℕ × ℕ → ℂ :=
  (fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ (kPrime ℂ _) ^ n) fockAntiFockPsi0

/-- $\Delta(\mathcal{K}) |\!|\psi_n\rangle = 0$ for all $n \in \mathbb{N}$
(Appendix D.1, L2344). -/
theorem fockAntiFock_kGen_psi (n : ℕ) :
    fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ (kGen ℂ _)
      (fockAntiFockPsi hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ n) = 0 := by
  let Φ := fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂
  have h0 : Φ (kGen ℂ _) fockAntiFockPsi0 = 0 := by
    rw [show Φ (kGen ℂ _) = _ from fockAntiFockHom_kGen hqh hqh0 hω₁ hlam₁ hω₂ hlam₂]
    ext ⟨a, b⟩; simp [endLeftHom, endRightHom, fockRepTuple, natRaiseOscRepTuple, natDiag,
      natLower, antiFockK, antiFockEPlus, fockAntiFockPsi0]
  have hcomm : Commute (Φ (kGen ℂ _)) (Φ (kPrime ℂ _)) := by
    change Φ (kGen ℂ _) * Φ (kPrime ℂ _) = Φ (kPrime ℂ _) * Φ (kGen ℂ _)
    rw [← map_mul, kGen_mul_kPrime, map_mul]
  rw [fockAntiFockPsi, ← mul_apply_eq_comp, hcomm.pow_right n, mul_apply_eq_comp, h0, map_zero]

/-- Sharp eigenvalue formula $\Delta(\mathcal{E}^+) |\!|\psi_n\rangle =
(-\omega_1/\omega_2)^{-1} q^{-n} |\!|\psi_n\rangle$ (repaired sign for Appendix D.1, eq. D.5). -/
theorem fockAntiFock_ePlus_psi (n : ℕ) :
    fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ (ePlus ℂ _)
      (fockAntiFockPsi hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ n) =
    ((-(ω₁ / ω₂))⁻¹ * (q ^ n)⁻¹) • fockAntiFockPsi hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ n := by
  have hq : q ≠ 0 := by rw [← hqh]; exact pow_ne_zero 2 hqh0
  let Φ := fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂
  have h0 : Φ (ePlus ℂ _) fockAntiFockPsi0 = (-(ω₁ / ω₂))⁻¹ • fockAntiFockPsi0 := by
    rw [show Φ (ePlus ℂ _) = _ from fockAntiFockHom_ePlus hqh hqh0 hω₁ hlam₁ hω₂ hlam₂]
    ext ⟨a, b⟩; cases a <;> cases b <;>
      simp [endLeftHom, endRightHom, fockRepTuple, natRaiseOscRepTuple, natDiag, natRaise,
        natLower, antiFockK, antiFockEPlus, fockAntiFockPsi0]; field [hqh0, hω₁, hω₂]
  have hstep : Φ (ePlus ℂ _) * Φ (kPrime ℂ _) = q⁻¹ • (Φ (kPrime ℂ _) * Φ (ePlus ℂ _)) := by
    have hrel : Φ (kPrime ℂ _) * Φ (ePlus ℂ _) = q • (Φ (ePlus ℂ _) * Φ (kPrime ℂ _)) := by
      rw [← map_mul, kPrime_mul_ePlus, map_smul, map_mul]; rfl
    rw [hrel, smul_smul, inv_mul_cancel₀ hq, one_smul]
  induction n with
  | zero => simpa [fockAntiFockPsi] using h0
  | succ n ih =>
    rw [fockAntiFockPsi, pow_succ', mul_apply_eq_comp]
    change Φ (ePlus ℂ _) (Φ (kPrime ℂ _) (fockAntiFockPsi hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ n)) = _
    rw [← mul_apply_eq_comp, hstep, LinearMap.smul_apply, mul_apply_eq_comp, ih, map_smul,
      smul_smul, fockAntiFockPsi, pow_succ']; congr 1; field [hq, hω₁, hω₂]

/-- Sharp eigenvalue formula $\Delta(\mathcal{E}^-) |\!|\psi_n\rangle =
(-\omega_1/\omega_2) q^{n} |\!|\psi_n\rangle$ (repaired sign for Appendix D.1, eq. D.5). -/
theorem fockAntiFock_eMinus_psi (n : ℕ) :
    fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ (eMinus ℂ _)
      (fockAntiFockPsi hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ n) =
    (-(ω₁ / ω₂) * q ^ n) • fockAntiFockPsi hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ n := by
  have hq : q ≠ 0 := by rw [← hqh]; exact pow_ne_zero 2 hqh0
  let Φ := fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂
  have h0 : Φ (eMinus ℂ _) fockAntiFockPsi0 = (-(ω₁ / ω₂)) • fockAntiFockPsi0 := by
    rw [show Φ (eMinus ℂ _) = _ from fockAntiFockHom_eMinus hqh hqh0 hω₁ hlam₁ hω₂ hlam₂]
    ext ⟨a, b⟩; cases a <;> cases b <;>
      simp [endLeftHom, endRightHom, fockRepTuple, natRaiseOscRepTuple, natDiag, natRaise,
        natLower, antiFockKPrime, antiFockEMinus, fockAntiFockPsi0]; field [hqh0, hω₁, hω₂]
  have hstep : Φ (eMinus ℂ _) * Φ (kPrime ℂ _) = q • (Φ (kPrime ℂ _) * Φ (eMinus ℂ _)) := by
    have hrel : Φ (kPrime ℂ _) * Φ (eMinus ℂ _) = q⁻¹ • (Φ (eMinus ℂ _) * Φ (kPrime ℂ _)) := by
      rw [← map_mul, kPrime_mul_eMinus, map_smul, map_mul]; simp [Units.val_inv_eq_inv_val]
    rw [hrel, smul_smul, mul_inv_cancel₀ hq, one_smul]
  induction n with
  | zero => simpa [fockAntiFockPsi] using h0
  | succ n ih =>
    rw [fockAntiFockPsi, pow_succ', mul_apply_eq_comp]
    change Φ (eMinus ℂ _) (Φ (kPrime ℂ _) (fockAntiFockPsi hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ n)) = _
    rw [← mul_apply_eq_comp, hstep, LinearMap.smul_apply, mul_apply_eq_comp, ih, map_smul,
      smul_smul, fockAntiFockPsi, pow_succ']; congr 1; ring

/-- $\Delta(\mathcal{E}^+)$ preserves $\mathbb{J}_n$ (Appendix D.1, L2358). -/
theorem fockAntiFock_ePlus_mem_subspaceJ {n : ℕ} {f : ℕ × ℕ → ℂ} (hf : f ∈ subspaceJ n) :
    fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ (ePlus ℂ _) f ∈ subspaceJ n := by
  rw [fockAntiFockHom_ePlus]; intro a b hab; cases a with
  | zero => simp [endLeftHom, endRightHom, fockRepTuple, natRaiseOscRepTuple, antiFockK,
      antiFockEPlus, natDiag, natRaise, natLower, hf 0 b hab]
  | succ a => simp [endLeftHom, endRightHom, fockRepTuple, natRaiseOscRepTuple, antiFockK,
      antiFockEPlus, natDiag, natRaise, natLower, hf (a + 1) b hab, hf a (b + 1) (by omega)]

/-- $\Delta(\mathcal{E}^-)$ preserves $\mathbb{J}_n$ (Appendix D.1, L2358). -/
theorem fockAntiFock_eMinus_mem_subspaceJ {n : ℕ} {f : ℕ × ℕ → ℂ} (hf : f ∈ subspaceJ n) :
    fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ (eMinus ℂ _) f ∈ subspaceJ n := by
  rw [fockAntiFockHom_eMinus]; intro a b hab; cases b with
  | zero => simp [endLeftHom, endRightHom, fockRepTuple, natRaiseOscRepTuple, antiFockKPrime,
      antiFockEMinus, natDiag, natRaise, natLower, hf a 0 hab]
  | succ b => simp [endLeftHom, endRightHom, fockRepTuple, natRaiseOscRepTuple, antiFockKPrime,
      antiFockEMinus, natDiag, natRaise, natLower, hf a (b + 1) hab, hf (a + 1) b (by omega)]

/-- $\Delta(\mathcal{K}\mathcal{K}')$ preserves $\mathbb{J}_n$ (Appendix D.1, L2360). -/
theorem fockAntiFock_kGen_mul_kPrime_mem_subspaceJ {n : ℕ} {f : ℕ × ℕ → ℂ} (hf : f ∈ subspaceJ n) :
    fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ (kGen ℂ _ * kPrime ℂ _) f ∈ subspaceJ n := by
  have hkp : ∀ a b, a + b ≠ n + 1 →
      fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ (kPrime ℂ _) f (a, b) = 0 := by
    rw [fockAntiFockHom_kPrime]; intro a b hab; cases a with
    | zero => cases b with
      | zero => simp [endLeftHom, endRightHom, fockRepTuple, natRaiseOscRepTuple, antiFockKPrime,
          antiFockEMinus, natDiag, natRaise]
      | succ b => simp [endLeftHom, endRightHom, fockRepTuple, natRaiseOscRepTuple, antiFockKPrime,
          antiFockEMinus, natDiag, natRaise, hf 0 b (by omega)]
    | succ a => cases b with
      | zero => simp [endLeftHom, endRightHom, fockRepTuple, natRaiseOscRepTuple, antiFockKPrime,
          antiFockEMinus, natDiag, natRaise, hf a 0 (by omega)]
      | succ b => simp [endLeftHom, endRightHom, fockRepTuple, natRaiseOscRepTuple, antiFockKPrime,
          antiFockEMinus, natDiag, natRaise, hf (a + 1) b (by omega), hf a (b + 1) (by omega)]
  intro a b hab; rw [map_mul, mul_apply_eq_comp, fockAntiFockHom_kGen]
  simp only [LinearMap.add_apply, Pi.add_apply, mul_apply_eq_comp, endLeftHom, endRightHom,
    AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, fockRepTuple, natRaiseOscRepTuple, antiFockK, antiFockEPlus, natDiag, natLower]
  rw [hkp (a + 1) b (by omega), hkp a (b + 1) (by omega)]; simp

/-- $\Delta(\mathcal{K}\mathcal{K}')$ is nilpotent on $\mathbb{J}_n$: specifically
$\Delta(\mathcal{K}\mathcal{K}')^{n+1} f = 0$ for all $f \in \mathbb{J}_n$
(Appendix D.1, L2360). -/
theorem fockAntiFock_kGen_mul_kPrime_nilpotent {n : ℕ} {f : ℕ × ℕ → ℂ} (hf : f ∈ subspaceJ n) :
    (fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂ (kGen ℂ _ * kPrime ℂ _) ^ (n + 1)) f = 0 := by
  let Φ := fockAntiFockHom hqh hqh0 hω₁ hlam₁ hω₂ hlam₂
  have hk_step : ∀ (g : ℕ × ℕ → ℂ) a b, g (a + 1, b) = 0 → g (a, b + 1) = 0 →
      Φ (kGen ℂ _) g (a, b) = 0 := by
    intro g a b h1 h2
    rw [show Φ (kGen ℂ _) = _ from fockAntiFockHom_kGen hqh hqh0 hω₁ hlam₁ hω₂ hlam₂]
    simp [endLeftHom, endRightHom, fockRepTuple, natRaiseOscRepTuple, antiFockK, antiFockEPlus,
      natDiag, natLower, h1, h2]
  have hk_pow : ∀ m (g : ℕ × ℕ → ℂ), (∀ a b, m < a + b → g (a, b) = 0) →
      (Φ (kGen ℂ _) ^ (m + 1)) g = 0 := by
    intro m; induction m with
    | zero =>
      intro g hg; ext ⟨a, b⟩; rw [pow_one]
      exact hk_step g a b (hg (a + 1) b (by omega)) (hg a (b + 1) (by omega))
    | succ m ih =>
      intro g hg; rw [pow_succ, mul_apply_eq_comp]
      exact ih _ fun a b hab => hk_step g a b (hg (a + 1) b (by omega)) (hg a (b + 1) (by omega))
  have hcomm : Commute (Φ (kPrime ℂ _)) (Φ (kGen ℂ _)) := by
    change Φ (kPrime ℂ _) * Φ (kGen ℂ _) = Φ (kGen ℂ _) * Φ (kPrime ℂ _)
    rw [← map_mul, kPrime_mul_kGen, map_mul]
  change (Φ (kGen ℂ _ * kPrime ℂ _) ^ (n + 1)) f = 0
  rw [kGen_mul_kPrime, map_mul, hcomm.mul_pow, mul_apply_eq_comp,
    hk_pow n f (fun a b hab => hf a b (by omega)), map_zero]

end FockAntiFock

/-- Counterexample to the printed exponent $q^{+n}$ for $\Delta(\mathcal{E}^+)$ in Appendix D.1,
eq. (D.5) (L2348): at $q = 1/4, q^{1/2} = 1/2, \omega_1 = \omega_2 = \lambda_1 = \lambda_2 = 1$
and $n = 1$, $|\!|\psi_1\rangle \neq 0$ has eigenvalue $-4$, not $-1/4$. -/
theorem fockAntiFock_eq_D5_sign_counterexample :
    ∃ (hqh : (1 / 2 : ℂ) ^ 2 = (1 / 4 : ℂ)) (hqh0 : (1 / 2 : ℂ) ≠ 0) (h1 : (1 : ℂ) ≠ 0),
      fockAntiFockHom hqh hqh0 h1 h1 h1 h1 (ePlus ℂ _)
        (fockAntiFockPsi hqh hqh0 h1 h1 h1 h1 1) ≠
      ((-(1 / 1 : ℂ))⁻¹ * (1 / 4 : ℂ) ^ 1) • fockAntiFockPsi hqh hqh0 h1 h1 h1 h1 1 := by
  have hqh : (1 / 2 : ℂ) ^ 2 = (1 / 4 : ℂ) := by norm_num
  have hqh0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  refine ⟨hqh, hqh0, one_ne_zero, ?_⟩
  rw [fockAntiFock_ePlus_psi]; intro hEq
  have hpsi_ne : fockAntiFockPsi hqh hqh0 one_ne_zero one_ne_zero one_ne_zero one_ne_zero 1
      (1, 0) ≠ 0 := by
    rw [fockAntiFockPsi, pow_one, fockAntiFockHom_kPrime]
    simp only [LinearMap.add_apply, Pi.add_apply, mul_apply_eq_comp, endLeftHom, endRightHom,
      AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, fockRepTuple, natRaiseOscRepTuple, antiFockEMinus, antiFockKPrime, natDiag,
      natRaise, fockAntiFockPsi0, ↓reduceIte, mul_zero, zero_add, inv_one, one_mul, pow_zero,
      mul_one]
    intro hzero
    have hsq := cpow_half_sq (1 - (1 / 4 : ℂ) ^ (2 * 0 + 2))
    rw [(mul_eq_zero.mp hzero).resolve_right (by norm_num)] at hsq; norm_num at hsq
  have hval := congrFun hEq (1, 0)
  simp only [Pi.smul_apply, smul_eq_mul] at hval
  have hcoef := mul_right_cancel₀ hpsi_ne hval; norm_num at hcoef

/-! ### Appendix D.2: Representation $\mathbb{A}$ -/

/-- Shift operator $\mathcal{K}_0 |\alpha\rangle = |\alpha - 1\rangle$ on $\mathbb{Z} \to
\mathbb{C}$ (Appendix D.2, eq. `W2`). -/
def repAK0 : Module.End ℂ (ℤ → ℂ) :=
  { toFun := fun f β => f (β + 1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Raising-like operator $\mathcal{E}^+ |\alpha\rangle = (|\alpha\rangle + |\alpha - 1\rangle
q^{-1/2}) q^\alpha$ on $\mathbb{Z} \to \mathbb{C}$ (Appendix D.2, eq. `W2`). -/
noncomputable def repAEPlus (qh : ℂ) : Module.End ℂ (ℤ → ℂ) :=
  { toFun := fun f β => (qh ^ 2) ^ β * f β + qh⁻¹ * (qh ^ 2) ^ (β + 1) * f (β + 1)
    map_add' := fun _ _ => by ext β; simp [mul_add]; ring
    map_smul' := fun _ _ => by ext β; simp [mul_add]; ring }

/-- Lowering-like operator $\mathcal{E}^- |\alpha\rangle = (|\alpha\rangle - |\alpha - 1\rangle
q^{1/2}) q^{-\alpha}$ on $\mathbb{Z} \to \mathbb{C}$ (Appendix D.2, eq. `W2`). -/
noncomputable def repAEMinus (qh : ℂ) : Module.End ℂ (ℤ → ℂ) :=
  { toFun := fun f β => (qh ^ 2) ^ (-β) * f β - qh * (qh ^ 2) ^ (-(β + 1)) * f (β + 1)
    map_add' := fun _ _ => by ext β; simp [mul_add]; ring
    map_smul' := fun _ _ => by ext β; simp [mul_sub]; ring }

@[simp] theorem repAK0_apply (f : ℤ → ℂ) (β : ℤ) : repAK0 f β = f (β + 1) := by rfl
@[simp] theorem repAEPlus_apply (qh : ℂ) (f : ℤ → ℂ) (β : ℤ) :
    repAEPlus qh f β = (qh ^ 2) ^ β * f β + qh⁻¹ * (qh ^ 2) ^ (β + 1) * f (β + 1) := by rfl
@[simp] theorem repAEMinus_apply (qh : ℂ) (f : ℤ → ℂ) (β : ℤ) :
    repAEMinus qh f β = (qh ^ 2) ^ (-β) * f β - qh * (qh ^ 2) ^ (-(β + 1)) * f (β + 1) := by rfl

private lemma repAK0_mul_repAEPlus {qh : ℂ} (hqh0 : qh ≠ 0) :
    repAK0 * repAEPlus qh = (qh ^ 2) • (repAEPlus qh * repAK0) := by
  ext f β; simp only [mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    repAK0_apply, repAEPlus_apply, zpow_add_one₀ (pow_ne_zero 2 hqh0)]; ring

private lemma repAK0_mul_repAEMinus {qh : ℂ} (hqh0 : qh ≠ 0) :
    repAK0 * repAEMinus qh = (qh ^ 2)⁻¹ • (repAEMinus qh * repAK0) := by
  ext f β; simp only [mul_apply_eq_comp, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    repAK0_apply, repAEMinus_apply, show -(β + 1) = -β - 1 by omega,
    show -(β + 1 + 1) = -(β + 1) - 1 by omega, zpow_sub_one₀ (pow_ne_zero 2 hqh0)]; ring

section RepAAPI
variable {qh ω : ℂ} (hqh0 : qh ≠ 0) (hω : ω ≠ 0)

/-- The `RepTuple` for representation $\mathbb{A}$ on $\mathbb{Z} \to \mathbb{C}$ with
$q = q_h^2$ (Appendix D.2, eq. `W2`). -/
noncomputable def repARepTuple :
    RepTuple (Units.mk0 (qh ^ 2) (pow_ne_zero 2 hqh0)) (Module.End ℂ (ℤ → ℂ)) where
  ep := repAEPlus qh; em := repAEMinus qh; k := ω • repAK0; kp := ω⁻¹ • repAK0
  k_ep := by rw [smul_mul_assoc, mul_smul_comm, repAK0_mul_repAEPlus hqh0, smul_comm]; rfl
  k_em := by
    rw [smul_mul_assoc, mul_smul_comm, repAK0_mul_repAEMinus hqh0, smul_comm]
    simp [Units.val_inv_eq_inv_val]
  kp_ep := by rw [smul_mul_assoc, mul_smul_comm, repAK0_mul_repAEPlus hqh0, smul_comm]; rfl
  kp_em := by
    rw [smul_mul_assoc, mul_smul_comm, repAK0_mul_repAEMinus hqh0, smul_comm]
    simp [Units.val_inv_eq_inv_val]
  k_kp := by simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
  ep_em := by
    ext f β; have hq : qh ^ 2 ≠ 0 := pow_ne_zero 2 hqh0; have hzp := zpow_ne_zero β hq
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, repAEPlus_apply, repAEMinus_apply, repAK0_apply,
      Units.val_inv_eq_inv_val, Units.val_mk0, zpow_neg, zpow_add_one₀ hq]; field [hqh0, hω, hzp]
  em_ep := by
    ext f β; have hq : qh ^ 2 ≠ 0 := pow_ne_zero 2 hqh0; have hzp := zpow_ne_zero β hq
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, repAEPlus_apply, repAEMinus_apply, repAK0_apply,
      Units.val_mk0, zpow_neg, zpow_add_one₀ hq]; field [hqh0, hω, hzp]

/-- Representation $\mathbb{A}$ as an algebra homomorphism
$\mathcal{O}_{q_h^2}[\mathcal{K}, \mathcal{K}'] \to \mathrm{End}_{\mathbb{C}}(\mathbb{Z} \to
\mathbb{C})$ (Appendix D.2, eq. `W2`). -/
noncomputable def repAHom :
    GenQOscillator ℂ (Units.mk0 (qh ^ 2) (pow_ne_zero 2 hqh0)) →ₐ[ℂ] Module.End ℂ (ℤ → ℂ) :=
  GenQOscillator.lift (repARepTuple hqh0 hω)

theorem repAHom_def : repAHom hqh0 hω = GenQOscillator.lift (repARepTuple hqh0 hω) := by rfl

end RepAAPI
end AppendixD

end Papers.arxiv_2508_12537
