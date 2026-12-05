module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, "Finite groupoids of
   configurations of lines in $\mathbb{P}^{3}_{\mathbb{C}}$", arXiv:2511.05454,
   https://arxiv.org/abs/2511.05454. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_05454/README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2511_05454.HigherDimL25Base

import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.OrderOfElement

/-!
# The 25-Line Configuration $\mathcal{L}_{25} \subseteq \mathbb{P}^4_{\mathbb{C}}$ (Section 6.2)

First part of Section 6.2 of Kettinger (arXiv:2511.05454) under standard Lean axioms (the quintic
ideal and hyperplane groupoid are formalized in `HigherDimL25Groupoid`):

* **Automorphism group $G \cong C_5^2$**: the cyclic coordinate shift $\sigma$ and diagonal
  scaling $\tau$ with $t^4 + t^3 + t^2 + t + 1 = 0$, generating $G \le \mathrm{PGL}(5, \mathbb{C})$
  isomorphic to `Multiplicative (ZMod 5) × Multiplicative (ZMod 5)` of order $25$.
* **Configuration $\mathcal{L}_{25}$ and $(25_6, 30_5)$ incidence**: the $G$-orbit of
  $\mathbf{L}_{0,0}$ forms $25$ pairwise skew lines lying in $30$ three-dimensional hyperplanes,
  each hyperplane containing $5$ lines and each line lying in $6$ hyperplanes, with any two
  distinct lines lying in a unique configuration hyperplane.
-/

public section

namespace Papers.arxiv_2511_05454

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix OnePoint
open CategoryTheory

/-! ### Primitive Fifth Roots of Unity -/

section FifthRoot

/-- Existence of a primitive fifth root of unity `t : ℂ` with `t^4 + t^3 + t^2 + t + 1 = 0`. -/
theorem exists_l25_root : ∃ t : ℂ, t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0 := by
  let a : ℝ := (Real.sqrt 5 - 1) / 4; let b : ℝ := Real.sqrt (10 + 2 * Real.sqrt 5) / 4
  refine ⟨⟨a, b⟩, ?_⟩
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hb2 : b ^ 2 = (10 + 2 * Real.sqrt 5) / 16 := by
      dsimp [b]; rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    dsimp [a]; linarith [hb2, h5, show ((Real.sqrt 5 - 1) / 4) ^ 2 +
      (10 + 2 * Real.sqrt 5) / 16 = (Real.sqrt 5 ^ 2 + 11) / 16 by ring]
  have hquad : (⟨a, b⟩ : ℂ) ^ 2 - (2 * (a : ℂ)) * ⟨a, b⟩ + 1 = 0 := by
    apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
      show (2 : ℂ) = (2 : ℝ) from rfl, sq] <;> linarith [hab]
  have ha4c : 4 * (a : ℂ) ^ 2 + 2 * (a : ℂ) - 1 = 0 := by
    exact_mod_cast (by dsimp [a]; linarith [h5, show 4 * ((Real.sqrt 5 - 1) / 4) ^ 2 +
      2 * ((Real.sqrt 5 - 1) / 4) - 1 = (Real.sqrt 5 ^ 2 - 5) / 4 by ring] :
      4 * a ^ 2 + 2 * a - 1 = 0)
  linear_combination ((⟨a, b⟩ : ℂ) ^ 2 + (2 * (a : ℂ) + 1) * ⟨a, b⟩ + 1) * hquad +
    (⟨a, b⟩ : ℂ) ^ 2 * ha4c

private lemma l25_root_pow_five {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) : t ^ 5 = 1 := by
  linear_combination (t - 1) * ht
private lemma l25_root_ne_zero {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) : t ≠ 0 :=
  fun h ↦ by rw [h] at ht; norm_num at ht
private lemma l25_root_ne_one {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) : t ≠ 1 :=
  fun h ↦ by rw [h] at ht; norm_num at ht
private lemma l25_pow_nat_eq_zmod {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) (n : ℕ) :
    t ^ n = t ^ (n : ZMod 5).val := by
  conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, l25_root_pow_five ht, one_pow, one_mul]
  rw [ZMod.val_natCast]
private lemma l25_pow_zmod_add {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) (a b : ZMod 5) :
    t ^ (a + b).val = t ^ a.val * t ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 5, pow_add, pow_mul, l25_root_pow_five ht,
    one_pow, one_mul]
private lemma l25_pow_zmod_eq_one_iff {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    (a : ZMod 5) : t ^ a.val = 1 ↔ a = 0 := by
  have ht5 := l25_root_pow_five ht; have ht1 := l25_root_ne_one ht
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hlt := ZMod.val_lt a
  rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4) with
    h0 | h0 | h0 | h0 | h0 <;> rw [h0] at h
  · exact (ZMod.val_eq_zero a).mp h0
  · exact absurd (by simpa using h) ht1
  · exact absurd (by linear_combination ht5 - t * (t ^ 2 + 1) * h) ht1
  · exact absurd (by linear_combination (t ^ 3 + 1) * h - t * ht5) ht1
  · exact absurd (by linear_combination ht5 - t * h) ht1
private lemma l25_pow_zmod_inj {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) {a b : ZMod 5} :
    t ^ a.val = t ^ b.val ↔ a = b := by
  refine ⟨fun h ↦ sub_eq_zero.mp ((l25_pow_zmod_eq_one_iff ht (a - b)).mp ?_), by rintro rfl; rfl⟩
  have hm := l25_pow_zmod_add ht (a - b) b; rw [sub_add_cancel, h] at hm
  exact mul_right_cancel₀ (pow_ne_zero _ (l25_root_ne_zero ht)) (by simpa using hm.symm)
private lemma l25_pow_zmod_ne_zero {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) (a : ZMod 5) :
    t ^ a.val ≠ 0 := pow_ne_zero _ (l25_root_ne_zero ht)
private lemma zmod5_mul_inv {a : ZMod 5} (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  rw [ZMod.mul_inv_eq_gcd]; fin_cases a
  · exact absurd rfl ha
  all_goals decide

end FifthRoot

/-! ### Automorphisms $\sigma, \tau \in \mathrm{PGL}(5, \mathbb{C})$ and $G \cong C_5^2$ -/

section L25Group

/-- Matrix representative of $\sigma(p_0, p_1, p_2, p_3, p_4) = (p_4, p_0, p_1, p_2, p_3)$. -/
def l25SigmaMat : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j : Fin 5 ↦ if i - 1 = j then 1 else 0
/-- Definitional unfolding of `l25SigmaMat`. -/
theorem l25SigmaMat_def :
    l25SigmaMat = Matrix.of fun i j : Fin 5 ↦ if i - 1 = j then 1 else 0 := by rfl
/-- Applying `l25SigmaMat` shifts vector coordinates cyclically by `-1`. -/
@[simp] theorem l25SigmaMat_mulVec (p : Fin 5 → ℂ) (i : Fin 5) :
    (l25SigmaMat *ᵥ p) i = p (i - 1) := by simp [l25SigmaMat_def, Matrix.mulVec, dotProduct]
private lemma fin5_ofNat_succ (k : ℕ) : Fin.ofNat 5 (k + 1) = Fin.ofNat 5 k + 1 :=
  Fin.ext (by rw [Fin.val_add]; simp [Nat.add_mod])
/-- Applying `l25SigmaMat ^ k` shifts vector coordinates cyclically by `-k`. -/
@[simp] theorem l25SigmaMat_pow_mulVec (k : ℕ) (p : Fin 5 → ℂ) (i : Fin 5) :
    (l25SigmaMat ^ k *ᵥ p) i = p (i - Fin.ofNat 5 k) := by
  induction k generalizing p i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ih, l25SigmaMat_mulVec, fin5_ofNat_succ, sub_sub,
      add_comm]
/-- `l25SigmaMat ^ 5 = 1`. -/
@[simp] theorem l25SigmaMat_pow_five : l25SigmaMat ^ 5 = 1 := by
  ext i j; have hv := l25SigmaMat_pow_mulVec 5 (Pi.single j (1 : ℂ)) i
  rw [Matrix.mulVec_single, show Fin.ofNat 5 5 = 0 from rfl, sub_zero] at hv
  simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using hv
/-- `l25SigmaMat` has nonzero determinant. -/
theorem l25SigmaMat_det_ne_zero : l25SigmaMat.det ≠ 0 := fun h ↦ by
  have hd : (l25SigmaMat ^ 5).det = 0 := by rw [Matrix.det_pow, h]; norm_num
  rw [l25SigmaMat_pow_five, Matrix.det_one] at hd; exact one_ne_zero hd

/-- Matrix representative of $\tau(p_0, p_1, p_2, p_3, p_4) = (p_0, t p_1, t^2 p_2, t^3 p_3,
t^4 p_4)$. -/
def l25TauMat (t : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal fun i : Fin 5 ↦ t ^ (i : ℕ)
/-- Definitional unfolding of `l25TauMat`. -/
theorem l25TauMat_def (t : ℂ) :
    l25TauMat t = Matrix.diagonal fun i : Fin 5 ↦ t ^ (i : ℕ) := by rfl
/-- Applying `l25TauMat t` scales coordinate `i` by `t ^ i.val`. -/
@[simp] theorem l25TauMat_mulVec (t : ℂ) (p : Fin 5 → ℂ) (i : Fin 5) :
    (l25TauMat t *ᵥ p) i = t ^ (i : ℕ) * p i := by simp [l25TauMat_def, Matrix.mulVec_diagonal]
/-- Applying `(l25TauMat t) ^ k` scales coordinate `i` by `t ^ (k * i.val)`. -/
@[simp] theorem l25TauMat_pow_mulVec (t : ℂ) (k : ℕ) (p : Fin 5 → ℂ) (i : Fin 5) :
    ((l25TauMat t) ^ k *ᵥ p) i = t ^ (k * (i : ℕ)) * p i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, l25TauMat_mulVec, ih, ← mul_assoc, ← pow_add,
      add_mul, one_mul, add_comm]
/-- `(l25TauMat t) ^ 5 = 1` when `t^4 + t^3 + t^2 + t + 1 = 0`. -/
@[simp] theorem l25TauMat_pow_five {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    (l25TauMat t) ^ 5 = 1 := by
  ext i j; have hv := l25TauMat_pow_mulVec t 5 (Pi.single j (1 : ℂ)) i
  rw [Matrix.mulVec_single, pow_mul, l25_root_pow_five ht, one_pow, one_mul] at hv
  simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using hv
/-- `l25TauMat t` has nonzero determinant when `t^4 + t^3 + t^2 + t + 1 = 0`. -/
theorem l25TauMat_det_ne_zero {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    (l25TauMat t).det ≠ 0 := fun h ↦ by
  have hd : ((l25TauMat t) ^ 5).det = 0 := by rw [Matrix.det_pow, h]; norm_num
  rw [l25TauMat_pow_five ht, Matrix.det_one] at hd; exact one_ne_zero hd
/-- Matrix commutation relation `l25TauMat t * l25SigmaMat = t • (l25SigmaMat * l25TauMat t)`. -/
theorem l25TauMat_mul_l25SigmaMat {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    l25TauMat t * l25SigmaMat = t • (l25SigmaMat * l25TauMat t) := by
  have ht5 := l25_root_pow_five ht; ext i j
  simp only [l25TauMat_def, l25SigmaMat_def, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp),
    Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp only [ite_true]; split_ifs with h
  · subst h; fin_cases i
    · change 1 * 1 = t * (1 * t ^ 4); linear_combination -ht5
    · simp
    · simp; ring
    · simp; ring
    · simp; ring
  · simp only [mul_zero, zero_mul]

/-- `GL (Fin 5) ℂ` lift of `l25SigmaMat`. -/
noncomputable def l25SigmaGL : GL (Fin 5) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero l25SigmaMat l25SigmaMat_det_ne_zero
/-- `PGL(5, ℂ)` automorphism `σ`. -/
noncomputable def l25Sigma : PGL(5, ℂ) := Matrix.ProjGenLinGroup.mk l25SigmaGL
/-- Definitional unfolding of `l25Sigma`. -/
theorem l25Sigma_def : l25Sigma = Matrix.ProjGenLinGroup.mk l25SigmaGL := by rfl
/-- `GL (Fin 5) ℂ` lift of `l25TauMat t`. -/
noncomputable def l25TauGL (t : ℂ) (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) : GL (Fin 5) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (l25TauMat t) (l25TauMat_det_ne_zero ht)
/-- `PGL(5, ℂ)` automorphism `τ`. -/
noncomputable def l25Tau (t : ℂ) (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) : PGL(5, ℂ) :=
  Matrix.ProjGenLinGroup.mk (l25TauGL t ht)
/-- Definitional unfolding of `l25Tau`. -/
theorem l25Tau_def (t : ℂ) (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    l25Tau t ht = Matrix.ProjGenLinGroup.mk (l25TauGL t ht) := by rfl
/-- `l25Sigma ^ 5 = 1` in `PGL(5, ℂ)`. -/
@[simp] theorem l25Sigma_pow_five : l25Sigma ^ 5 = 1 := by
  rw [l25Sigma_def, ← map_pow, show l25SigmaGL ^ 5 = 1 from Units.ext l25SigmaMat_pow_five, map_one]
/-- `l25Tau t ht ^ 5 = 1` in `PGL(5, ℂ)`. -/
@[simp] theorem l25Tau_pow_five {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    l25Tau t ht ^ 5 = 1 := by
  rw [l25Tau_def, ← map_pow, show l25TauGL t ht ^ 5 = 1 from Units.ext (l25TauMat_pow_five ht),
    map_one]
/-- `σ` and `τ` commute in `PGL(5, ℂ)`. -/
theorem l25Sigma_comm_l25Tau {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    l25Sigma * l25Tau t ht = l25Tau t ht * l25Sigma := by
  let u : ℂˣ := Units.mk0 t (l25_root_ne_zero ht)
  have hgl : l25TauGL t ht * l25SigmaGL =
      Matrix.GeneralLinearGroup.scalar (Fin 5) u * (l25SigmaGL * l25TauGL t ht) :=
    Units.ext (by simpa [l25TauGL, l25SigmaGL, u, Matrix.smul_eq_diagonal_mul] using
      l25TauMat_mul_l25SigmaMat ht)
  rw [l25Sigma_def, l25Tau_def]; symm
  rw [← map_mul, hgl, map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul, map_mul]

/-- The group $G = \langle \sigma, \tau \rangle \le \mathrm{PGL}(5, \mathbb{C})$. -/
noncomputable def l25Group (t : ℂ) (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    Subgroup PGL(5, ℂ) := Subgroup.closure {l25Sigma, l25Tau t ht}
/-- Definitional unfolding of `l25Group`. -/
theorem l25Group_def (t : ℂ) (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    l25Group t ht = Subgroup.closure {l25Sigma, l25Tau t ht} := by rfl
/-- The group element $\sigma^u \tau^v \in \mathrm{PGL}(5, \mathbb{C})$. -/
noncomputable def l25Elem (t : ℂ) (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) (u v : ZMod 5) :
    PGL(5, ℂ) := l25Sigma ^ u.val * l25Tau t ht ^ v.val
/-- Definitional unfolding of `l25Elem`. -/
theorem l25Elem_def (t : ℂ) (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) (u v : ZMod 5) :
    l25Elem t ht u v = l25Sigma ^ u.val * l25Tau t ht ^ v.val := by rfl
private lemma pow_zmod_add_of_pow_five {G : Type*} [Monoid G] {x : G} (hx : x ^ 5 = 1)
    (a b : ZMod 5) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) 5, pow_add, pow_mul, hx, one_pow, one_mul]
private lemma l25Elem_mul {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) (u₁ v₁ u₂ v₂ : ZMod 5) :
    l25Elem t ht u₁ v₁ * l25Elem t ht u₂ v₂ = l25Elem t ht (u₁ + u₂) (v₁ + v₂) := by
  have hc := ((Commute.symm (l25Sigma_comm_l25Tau ht)).pow_pow v₁.val u₂.val).eq
  rw [l25Elem_def, l25Elem_def, l25Elem_def, pow_zmod_add_of_pow_five l25Sigma_pow_five,
    pow_zmod_add_of_pow_five (l25Tau_pow_five ht), mul_assoc, ← mul_assoc (l25Tau t ht ^ v₁.val),
    hc, ← mul_assoc, ← mul_assoc, mul_assoc]
private lemma l25Elem_zero {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    l25Elem t ht 0 0 = 1 := by simp [l25Elem_def]
private lemma l25Elem_inv {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) (u v : ZMod 5) :
    (l25Elem t ht u v)⁻¹ = l25Elem t ht (-u) (-v) :=
  inv_eq_of_mul_eq_one_right (by rw [l25Elem_mul, add_neg_cancel, add_neg_cancel, l25Elem_zero])
private lemma l25Elem_mem_l25Group {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    (u v : ZMod 5) : l25Elem t ht u v ∈ l25Group t ht :=
  (l25Group t ht).mul_mem ((l25Group t ht).pow_mem (Subgroup.subset_closure (by simp)) _)
    ((l25Group t ht).pow_mem (Subgroup.subset_closure (by simp)) _)

/-- The map `(u, v) ↦ σ^u τ^v` from `ZMod 5 × ZMod 5` to `PGL(5, ℂ)` is injective. -/
theorem l25Elem_injective {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    Function.Injective fun p : ZMod 5 × ZMod 5 ↦ l25Elem t ht p.1 p.2 := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h; dsimp only at h
  have h1 : l25Elem t ht (u₁ - u₂) (v₁ - v₂) = 1 := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← l25Elem_mul, ← l25Elem_inv, h, mul_inv_cancel]
  rw [l25Elem_def, l25Sigma_def, l25Tau_def, ← map_pow, ← map_pow, ← map_mul,
    Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar,
    MonoidHom.mem_range] at h1
  obtain ⟨c, hc⟩ := h1
  have hm : (Matrix.GeneralLinearGroup.scalar (Fin 5) c : Matrix (Fin 5) (Fin 5) ℂ) =
      l25SigmaMat ^ (u₁ - u₂).val * l25TauMat t ^ (v₁ - v₂).val := congrArg Units.val hc
  let u' : Fin 5 := ⟨(u₁ - u₂).val, ZMod.val_lt _⟩
  have hu'val : u' = Fin.ofNat 5 (u₁ - u₂).val :=
    Fin.ext (by simp [u', Nat.mod_eq_of_lt (ZMod.val_lt _)])
  have h0 := congrFun (congrArg (· *ᵥ Pi.single 0 (1 : ℂ)) hm) u'
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_mulVec_single, ← Matrix.mulVec_mulVec, l25TauMat_pow_mulVec,
    l25SigmaMat_pow_mulVec, ← hu'val, sub_self, Pi.single_eq_same, mul_one, Pi.single_apply] at h0
  have hu0 : u₁ - u₂ = 0 := (ZMod.val_eq_zero _).mp (congrArg Fin.val
    (by by_contra hne; simp [hne] at h0 : u' = 0))
  have hc1 : (c : ℂ) = 1 := by
    simpa [hu0] using congrFun (congrArg (· *ᵥ Pi.single 0 (1 : ℂ)) hm) 0
  have h1' := congrFun (congrArg (· *ᵥ Pi.single 1 (1 : ℂ)) hm) 1
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hu0,
    Matrix.diagonal_mulVec_single, Pi.single_eq_same, mul_one, ZMod.val_zero, pow_zero, one_mul,
    l25TauMat_pow_mulVec, Fin.val_one] at h1'
  have hv0 : v₁ - v₂ = 0 :=
    (l25_pow_zmod_eq_one_iff ht _).mp (by rw [hc1] at h1'; simpa using h1'.symm)
  exact Prod.ext (sub_eq_zero.mp hu0) (sub_eq_zero.mp hv0)
private lemma mem_l25Group_exists {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    {g : PGL(5, ℂ)} (hg : g ∈ l25Group t ht) : ∃ u v : ZMod 5, l25Elem t ht u v = g :=
  (show l25Group t ht ≤
      { carrier := {x | ∃ u v : ZMod 5, l25Elem t ht u v = x}
        mul_mem' := by rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩; exact ⟨_, _, (l25Elem_mul ..).symm⟩
        one_mem' := ⟨0, 0, l25Elem_zero ht⟩
        inv_mem' := by rintro _ ⟨u, v, rfl⟩; exact ⟨-u, -v, (l25Elem_inv ht u v).symm⟩ } by
    rw [l25Group_def, Subgroup.closure_le]; rintro x (rfl | rfl)
    · exact ⟨1, 0, by simp [l25Elem_def, show (1 : ZMod 5).val = 1 from rfl]⟩
    · exact ⟨0, 1, by simp [l25Elem_def, show (1 : ZMod 5).val = 1 from rfl]⟩) hg

/-- Isomorphism `Multiplicative (ZMod 5) × Multiplicative (ZMod 5) ≃* l25Group t ht`
establishing $G \cong C_5^2$. -/
noncomputable def l25Group_mulEquiv {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    Multiplicative (ZMod 5) × Multiplicative (ZMod 5) ≃* l25Group t ht :=
  MulEquiv.ofBijective
    ({ toFun := fun p ↦ ⟨l25Elem t ht (Multiplicative.toAdd p.1) (Multiplicative.toAdd p.2),
         l25Elem_mem_l25Group ht _ _⟩
       map_one' := Subtype.ext (l25Elem_zero ht)
       map_mul' := fun _ _ ↦ Subtype.ext (l25Elem_mul ht _ _ _ _).symm } :
      Multiplicative (ZMod 5) × Multiplicative (ZMod 5) →* l25Group t ht)
    ⟨fun _ _ h ↦ let hij := Prod.mk.inj (l25Elem_injective ht (congrArg Subtype.val h))
      Prod.ext (Multiplicative.toAdd.injective hij.1) (Multiplicative.toAdd.injective hij.2),
    fun ⟨_, hg⟩ ↦ let ⟨u, v, huv⟩ := mem_l25Group_exists ht hg
      ⟨(Multiplicative.ofAdd u, Multiplicative.ofAdd v), Subtype.ext huv⟩⟩
/-- The group `l25Group t ht` has cardinality $25$. -/
theorem l25Group_card {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    Nat.card (l25Group t ht) = 25 := by
  rw [← Nat.card_congr (l25Group_mulEquiv ht).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

end L25Group

/-! ### The 25 Lines $\mathcal{L}_{25}$ and Pairwise Skewness -/

section L25Lines

/-- First spanning vector `(0, 1, 0, 0, -1)` of $\mathbf{L}_{0,0}$. -/
@[expose] def l25BaseP₀ : Fin 5 → ℂ := ![0, 1, 0, 0, -1]
/-- Second spanning vector `(0, 0, 1, -1, 0)` of $\mathbf{L}_{0,0}$. -/
@[expose] def l25BaseP₁ : Fin 5 → ℂ := ![0, 0, 1, -1, 0]
private lemma l25Base_linIndep : LinearIndependent ℂ ![l25BaseP₀, l25BaseP₁] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h1 := congrFun hc 1; have h2 := congrFun hc 2
  simp [Fin.sum_univ_two, l25BaseP₀, l25BaseP₁] at h1 h2; fin_cases i <;> simp [h1, h2]

/-- The parametrized line `l25ParamLine t ht u v` obtained by acting on $\mathbf{L}_{0,0}$ with
`σ^u * τ^v`. -/
noncomputable def l25ParamLine (t : ℂ) (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) (u v : ZMod 5) :
    ParamLineP4 ℂ where
  p₀ := (l25SigmaGL ^ u.val * l25TauGL t ht ^ v.val) • l25BaseP₀
  p₁ := (l25SigmaGL ^ u.val * l25TauGL t ht ^ v.val) • l25BaseP₁
  linIndep := by
    let e := (Matrix.GeneralLinearGroup.toLin
      (l25SigmaGL ^ u.val * l25TauGL t ht ^ v.val)).toLinearEquiv
    rw [show ![_, _] = e ∘ ![l25BaseP₀, l25BaseP₁] by ext i j; fin_cases i <;> rfl]
    exact ((e : (Fin 5 → ℂ) →ₗ[ℂ] Fin 5 → ℂ).linearIndependent_iff (LinearEquiv.ker e)).mpr
      l25Base_linIndep
private lemma l25Action_vec {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    (u v : ZMod 5) (b : Fin 5 → ℂ) (i : Fin 5) :
    ((l25SigmaGL ^ u.val * l25TauGL t ht ^ v.val) • b) i =
      t ^ (v.val * (i - ⟨u.val, ZMod.val_lt u⟩).val) * b (i - ⟨u.val, ZMod.val_lt u⟩) := by
  change ((l25SigmaMat ^ u.val * l25TauMat t ^ v.val) *ᵥ b) i = _
  rw [← Matrix.mulVec_mulVec, l25SigmaMat_pow_mulVec, l25TauMat_pow_mulVec,
    show Fin.ofNat 5 u.val = ⟨u.val, ZMod.val_lt u⟩ from
      Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt u))]
/-- Coordinate formula for `(l25ParamLine t ht u v).p₀`. -/
theorem l25ParamLine_p₀ {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) (u v : ZMod 5)
    (i : Fin 5) : (l25ParamLine t ht u v).p₀ i = t ^ (v.val * (i - ⟨u.val, ZMod.val_lt u⟩).val) *
      l25BaseP₀ (i - ⟨u.val, ZMod.val_lt u⟩) := l25Action_vec ht u v l25BaseP₀ i
/-- Coordinate formula for `(l25ParamLine t ht u v).p₁`. -/
theorem l25ParamLine_p₁ {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) (u v : ZMod 5)
    (i : Fin 5) : (l25ParamLine t ht u v).p₁ i = t ^ (v.val * (i - ⟨u.val, ZMod.val_lt u⟩).val) *
      l25BaseP₁ (i - ⟨u.val, ZMod.val_lt u⟩) := l25Action_vec ht u v l25BaseP₁ i
/-- Explicit coordinate evaluation for `(l25ParamLine t ht ((u : ℕ) : ZMod 5) v).p₀`. -/
theorem l25ParamLine_p₀_cast {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    (u : Fin 5) (v : ZMod 5) (i : Fin 5) :
    (l25ParamLine t ht ((u : ℕ) : ZMod 5) v).p₀ i =
      if i - u = 1 then t ^ v.val else if i - u = 4 then -t ^ (4 * v).val else 0 := by
  rw [l25ParamLine_p₀, show (⟨(((u : ℕ) : ZMod 5)).val, ZMod.val_lt _⟩ : Fin 5) = u from
    Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt u.isLt])]
  generalize i - u = j; fin_cases j <;> simp [l25BaseP₀, mul_comm v.val 4, l25_pow_nat_eq_zmod ht]
/-- Explicit coordinate evaluation for `(l25ParamLine t ht ((u : ℕ) : ZMod 5) v).p₁`. -/
theorem l25ParamLine_p₁_cast {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    (u : Fin 5) (v : ZMod 5) (i : Fin 5) :
    (l25ParamLine t ht ((u : ℕ) : ZMod 5) v).p₁ i =
      if i - u = 2 then t ^ (2 * v).val else if i - u = 3 then -t ^ (3 * v).val else 0 := by
  rw [l25ParamLine_p₁, show (⟨(((u : ℕ) : ZMod 5)).val, ZMod.val_lt _⟩ : Fin 5) = u from
    Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt u.isLt])]
  generalize i - u = j
  fin_cases j <;> simp [l25BaseP₁, mul_comm v.val 2, mul_comm v.val 3, l25_pow_nat_eq_zmod ht]

/-- The projective line $\mathbf{L}_{u,v} \in \mathcal{L}_{25}$ in $\mathbb{P}^4_{\mathbb{C}}$. -/
noncomputable def l25Line (t : ℂ) (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) (u v : ZMod 5) :
    ProjLineP4 ℂ := (l25ParamLine t ht u v).line
/-- Definitional unfolding of `l25Line`. -/
theorem l25Line_def (t : ℂ) (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) (u v : ZMod 5) :
    l25Line t ht u v = (l25ParamLine t ht u v).line := by rfl
/-- The base line $\mathbf{L}_{0,0}$ of the configuration. -/
noncomputable def l25BaseLine (t : ℂ) (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) : ProjLineP4 ℂ :=
  l25Line t ht 0 0
/-- Definitional unfolding of `l25BaseLine`. -/
theorem l25BaseLine_def (t : ℂ) (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    l25BaseLine t ht = l25Line t ht 0 0 := by rfl
/-- The configuration $\mathcal{L}_{25}$ of $25$ projective lines in $\mathbb{P}^4_{\mathbb{C}}$.
-/
noncomputable def l25LineSet (t : ℂ) (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    Set (ProjLineP4 ℂ) := Set.range fun uv : ZMod 5 × ZMod 5 ↦ l25Line t ht uv.1 uv.2
/-- Membership in `l25LineSet t ht`. -/
@[simp] theorem mem_l25LineSet_iff {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    (L : ProjLineP4 ℂ) : L ∈ l25LineSet t ht ↔ ∃ u v : ZMod 5, l25Line t ht u v = L := by
  simp [l25LineSet]
/-- Each line $\mathbf{L}_{u,v}$ is the pushforward of $\mathbf{L}_{0,0}$ by `l25Elem t ht u v`.
-/
theorem l25Line_eq_smul {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) (u v : ZMod 5) :
    l25Line t ht u v = l25Elem t ht u v • l25BaseLine t ht := by
  ext1; apply Projectivization.Subspace.submodule.injective
  let g := l25SigmaGL ^ u.val * l25TauGL t ht ^ v.val
  have hmk : l25Elem t ht u v = Matrix.ProjGenLinGroup.mk g := by
    rw [l25Elem_def, l25Sigma_def, l25Tau_def, ← map_pow, ← map_pow, ← map_mul]
  change (l25ParamLine t ht u v).line.coe.submodule =
    (l25Elem t ht u v • l25BaseLine t ht).coe.submodule
  rw [l25BaseLine_def, l25Line_def, ParamLine.line_submodule, pgl_smul_projLineP4_coe, hmk,
    pglSubspaceMap_mk_submodule]
  change Submodule.span ℂ {(l25ParamLine t ht u v).p₀, (l25ParamLine t ht u v).p₁} =
    Submodule.map (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.toLinearMap
      (l25ParamLine t ht 0 0).line.coe.submodule
  rw [ParamLine.line_submodule, Submodule.map_span,
    show (l25ParamLine t ht 0 0).p₀ = l25BaseP₀ by ext i; simp [l25ParamLine_p₀],
    show (l25ParamLine t ht 0 0).p₁ = l25BaseP₁ by ext i; simp [l25ParamLine_p₁], Set.image_pair]
  rfl
/-- $\mathcal{L}_{25}$ coincides with the $G$-orbit of $\mathbf{L}_{0,0}$. -/
theorem l25LineSet_eq_orbit {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    l25LineSet t ht = MulAction.orbit (l25Group t ht) (l25BaseLine t ht) := by
  ext L; simp only [mem_l25LineSet_iff, MulAction.mem_orbit_iff]; constructor
  · rintro ⟨u, v, rfl⟩
    exact ⟨⟨l25Elem t ht u v, l25Elem_mem_l25Group ht u v⟩, (l25Line_eq_smul ht u v).symm⟩
  · rintro ⟨g, rfl⟩; obtain ⟨p, rfl⟩ := (l25Group_mulEquiv ht).surjective g
    exact ⟨Multiplicative.toAdd p.1, Multiplicative.toAdd p.2, by rw [l25Line_eq_smul]; rfl⟩

private lemma det4_l25Base_succ (a b : Fin 4 → ℂ) :
    det4 (l25BaseP₀ ∘ Fin.succ) (l25BaseP₁ ∘ Fin.succ) a b =
      (a 1 + a 2) * (b 0 + b 3) - (a 0 + a 3) * (b 1 + b 2) := by
  simp only [det4_eq, Function.comp_def, l25BaseP₀, l25BaseP₁]; norm_num; ring
private lemma l25Lines_skew_base {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    {u v : ZMod 5} (huv : (u, v) ≠ (0, 0)) :
    AreSkew (l25BaseLine t ht) (l25Line t ht u v) := by
  obtain ⟨uk, rfl⟩ : ∃ uk : Fin 5, ((uk : ℕ) : ZMod 5) = u :=
    ⟨⟨u.val, ZMod.val_lt u⟩, ZMod.natCast_zmod_val u⟩
  refine areSkew_span_of_det4_ne_zero_p4 (l25ParamLine t ht 0 0).line_submodule.symm
    (l25ParamLine t ht ((uk : ℕ) : ZMod 5) v).line_submodule.symm 0 ?_
  rw [show (l25ParamLine t ht 0 0).p₀ ∘ (0 : Fin 5).succAbove = l25BaseP₀ ∘ Fin.succ by
      ext i; simp [l25ParamLine_p₀],
    show (l25ParamLine t ht 0 0).p₁ ∘ (0 : Fin 5).succAbove = l25BaseP₁ ∘ Fin.succ by
      ext i; simp [l25ParamLine_p₁], det4_l25Base_succ]
  simp only [Function.comp_def, l25ParamLine_p₀_cast ht, l25ParamLine_p₁_cast ht]
  fin_cases uk
  · have hv0 : v ≠ 0 := fun hv ↦ huv (Prod.ext rfl hv)
    have hd1 : t ^ v.val ≠ t ^ (4 * v).val := fun h ↦ hv0 (by
      have heq := (l25_pow_zmod_inj ht).mp h
      have h6 : (6 : ZMod 5) = 1 := rfl; linear_combination -2 * heq - v * h6)
    have hd2 : t ^ (2 * v).val ≠ t ^ (3 * v).val := fun h ↦
      hv0 (by linear_combination -((l25_pow_zmod_inj ht).mp h))
    convert neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hd1) (sub_ne_zero.mpr hd2)) using 2
    simp; ring
  all_goals simpa [← l25_pow_zmod_add ht] using l25_pow_zmod_ne_zero ht _
/-- Any two distinct lines of $\mathcal{L}_{25}$ are skew in $\mathbb{P}^4_{\mathbb{C}}$. -/
theorem l25Lines_pairwise_skew {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    {u₁ v₁ u₂ v₂ : ZMod 5} (hne : (u₁, v₁) ≠ (u₂, v₂)) :
    AreSkew (l25Line t ht u₁ v₁) (l25Line t ht u₂ v₂) := by
  rw [l25Line_eq_smul, l25Line_eq_smul, ← areSkew_pgl_smul_iff_p4 (l25Elem t ht u₁ v₁)⁻¹,
    inv_smul_smul, smul_smul, l25Elem_inv, l25Elem_mul, ← sub_eq_neg_add, ← sub_eq_neg_add,
    ← l25Line_eq_smul]
  exact l25Lines_skew_base ht fun h ↦ hne (Prod.ext
    (sub_eq_zero.mp (congrArg Prod.fst h)).symm (sub_eq_zero.mp (congrArg Prod.snd h)).symm)
/-- The $25$ lines $\mathbf{L}_{u,v}$ are pairwise distinct. -/
theorem l25Line_injective {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    Function.Injective fun uv : ZMod 5 × ZMod 5 ↦ l25Line t ht uv.1 uv.2 := fun _ _ hab ↦ by
  by_contra hne; exact (l25Lines_pairwise_skew ht hne).ne hab
/-- The configuration $\mathcal{L}_{25}$ has cardinality $25$. -/
theorem l25LineSet_ncard {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    (l25LineSet t ht).ncard = 25 := by
  rw [l25LineSet, Set.ncard_range_of_injective (l25Line_injective ht), Nat.card_eq_fintype_card,
    Fintype.card_prod, ZMod.card]

end L25Lines

/-! ### 30 Three-Dimensional Hyperplanes and $(25_6, 30_5)$ Incidence -/

section L25Hyperplanes

/-- Index type for the $30$ three-dimensional hyperplanes: $5$ coordinate hyperplanes `(none, c)`
($p_c = 0$) and $25$ sloped hyperplanes `(some μ, c)`. -/
abbrev L25HyperplaneIdx := Option (ZMod 5) × ZMod 5
/-- Normal vector `Fin 5 → ℂ` defining the hyperplane `l25Hyperplane t idx`. -/
def l25HyperplaneNormal (t : ℂ) : L25HyperplaneIdx → Fin 5 → ℂ
  | (none, c) => Pi.single ⟨c.val, ZMod.val_lt c⟩ 1
  | (some μ, c) => fun i : Fin 5 ↦
      t ^ ((2 * μ * ((i : ℕ) : ZMod 5) ^ 2 - c * ((i : ℕ) : ZMod 5)).val)
/-- Linear functional `(Fin 5 → ℂ) →ₗ[ℂ] ℂ` cutting out `l25Hyperplane t idx`. -/
def l25HyperplaneFun (t : ℂ) (idx : L25HyperplaneIdx) : (Fin 5 → ℂ) →ₗ[ℂ] ℂ where
  toFun p := ∑ i : Fin 5, l25HyperplaneNormal t idx i * p i
  map_add' p q := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a p := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; congr 1; ext i; ring
/-- One of the $30$ three-dimensional projective hyperplanes in $\mathbb{P}^4_{\mathbb{C}}$. -/
noncomputable def l25Hyperplane (t : ℂ) (idx : L25HyperplaneIdx) :
    Projectivization.Subspace ℂ (Fin 5 → ℂ) :=
  (LinearMap.ker (l25HyperplaneFun t idx)).projectivization
/-- Definitional unfolding of `l25Hyperplane`. -/
theorem l25Hyperplane_def (t : ℂ) (idx : L25HyperplaneIdx) :
    l25Hyperplane t idx = (LinearMap.ker (l25HyperplaneFun t idx)).projectivization := by rfl
/-- The set of all $30$ hyperplanes associated with $\mathcal{L}_{25}$. -/
noncomputable def l25HyperplaneSet (t : ℂ) : Set (Projectivization.Subspace ℂ (Fin 5 → ℂ)) :=
  Set.range (l25Hyperplane t)
/-- Definitional unfolding of `l25HyperplaneSet`. -/
theorem l25HyperplaneSet_def (t : ℂ) :
    l25HyperplaneSet t = Set.range (l25Hyperplane t) := by rfl
/-- Membership in `l25HyperplaneSet t`. -/
@[simp] theorem mem_l25HyperplaneSet_iff (t : ℂ)
    (H : Projectivization.Subspace ℂ (Fin 5 → ℂ)) :
    H ∈ l25HyperplaneSet t ↔ ∃ idx : L25HyperplaneIdx, l25Hyperplane t idx = H := by
  simp [l25HyperplaneSet_def]
/-- Each `l25Hyperplane t idx` has vector-space dimension $4$ (projective dimension $3$). -/
theorem finrank_l25Hyperplane (t : ℂ) (idx : L25HyperplaneIdx) :
    Module.finrank ℂ (l25Hyperplane t idx).submodule = 4 := by
  have hrange : LinearMap.range (l25HyperplaneFun t idx) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro r; rcases idx with ⟨_ | μ, c⟩
    · exact ⟨r • Pi.single ⟨c.val, ZMod.val_lt c⟩ 1,
        by simp [l25HyperplaneFun, l25HyperplaneNormal, Pi.single_apply]⟩
    · exact ⟨r • Pi.single 0 1,
        by simp [l25HyperplaneFun, l25HyperplaneNormal, Pi.single_apply]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (l25HyperplaneFun t idx)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  rw [l25Hyperplane_def, Projectivization.Subspace.submodule.apply_symm_apply]; omega
private lemma l25HyperplaneFun_shift (idx : L25HyperplaneIdx) (u v : ZMod 5) (t : ℂ)
    (b : Fin 5 → ℂ) :
    ∑ i : Fin 5, l25HyperplaneNormal t idx i *
      (t ^ (v.val * (i - ⟨u.val, ZMod.val_lt u⟩).val) * b (i - ⟨u.val, ZMod.val_lt u⟩)) =
      ∑ i : Fin 5, l25HyperplaneNormal t idx (i + ⟨u.val, ZMod.val_lt u⟩) *
        (t ^ (v.val * i.val) * b i) :=
  (Fintype.sum_equiv (Equiv.addRight ⟨u.val, ZMod.val_lt u⟩)
    (fun i ↦ l25HyperplaneNormal t idx (i + ⟨u.val, ZMod.val_lt u⟩) *
      (t ^ (v.val * i.val) * b i))
    (fun j ↦ l25HyperplaneNormal t idx j *
      (t ^ (v.val * (j - ⟨u.val, ZMod.val_lt u⟩).val) * b (j - ⟨u.val, ZMod.val_lt u⟩)))
    fun i ↦ by simp [Equiv.addRight]).symm
private lemma l25HyperplaneFun_p₀ {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    (u v : ZMod 5) (idx : L25HyperplaneIdx) :
    l25HyperplaneFun t idx (l25ParamLine t ht u v).p₀ =
      l25HyperplaneNormal t idx (1 + ⟨u.val, ZMod.val_lt u⟩) * t ^ v.val -
        l25HyperplaneNormal t idx (4 + ⟨u.val, ZMod.val_lt u⟩) * t ^ (4 * v).val := by
  dsimp only [l25HyperplaneFun, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [l25ParamLine_p₀ ht u v]; rw [l25HyperplaneFun_shift, Fin.sum_univ_five]
  rw [show l25BaseP₀ 0 = 0 from rfl, show l25BaseP₀ 1 = 1 from rfl, show l25BaseP₀ 2 = 0 from rfl,
    show l25BaseP₀ 3 = 0 from rfl, show l25BaseP₀ 4 = -1 from rfl, Fin.val_one,
    show (4 : Fin 5).val = 4 from rfl, mul_comm v.val 4, l25_pow_nat_eq_zmod ht (4 * v.val)]
  simp; ring
private lemma l25HyperplaneFun_p₁ {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    (u v : ZMod 5) (idx : L25HyperplaneIdx) :
    l25HyperplaneFun t idx (l25ParamLine t ht u v).p₁ =
      l25HyperplaneNormal t idx (2 + ⟨u.val, ZMod.val_lt u⟩) * t ^ (2 * v).val -
        l25HyperplaneNormal t idx (3 + ⟨u.val, ZMod.val_lt u⟩) * t ^ (3 * v).val := by
  dsimp only [l25HyperplaneFun, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [l25ParamLine_p₁ ht u v]; rw [l25HyperplaneFun_shift, Fin.sum_univ_five]
  rw [show l25BaseP₁ 0 = 0 from rfl, show l25BaseP₁ 1 = 0 from rfl, show l25BaseP₁ 2 = 1 from rfl,
    show l25BaseP₁ 3 = -1 from rfl, show l25BaseP₁ 4 = 0 from rfl, Fin.val_two,
    show (3 : Fin 5).val = 3 from rfl, mul_comm v.val 2, mul_comm v.val 3,
    l25_pow_nat_eq_zmod ht (2 * v.val), l25_pow_nat_eq_zmod ht (3 * v.val)]
  simp; ring

/-- Explicit incidence criterion: $\mathbf{L}_{u,v} \subseteq H_{\mu,c}$ holds iff
`u = c` (when `idx = (none, c)`) or `v = μ * u + c` (when `idx = (some μ, c)`). -/
theorem l25Line_le_l25Hyperplane_iff {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    (u v : ZMod 5) (idx : L25HyperplaneIdx) :
    (l25Line t ht u v).coe ≤ l25Hyperplane t idx ↔
      match idx with | (none, c) => u = c | (some μ, c) => v = μ * u + c := by
  rw [← Projectivization.Subspace.submodule.map_rel_iff, l25Hyperplane_def,
    Projectivization.Subspace.submodule.apply_symm_apply]
  change (l25ParamLine t ht u v).line.coe.submodule ≤ LinearMap.ker (l25HyperplaneFun t idx) ↔ _
  rw [ParamLine.line_submodule, Submodule.span_le, Set.pair_subset_iff]
  simp only [SetLike.mem_coe, LinearMap.mem_ker, l25HyperplaneFun_p₀, l25HyperplaneFun_p₁]
  set u' : Fin 5 := ⟨u.val, ZMod.val_lt u⟩
  rcases idx with ⟨_ | μ, c⟩
  · simp only [l25HyperplaneNormal, Pi.single_apply]; set c' : Fin 5 := ⟨c.val, ZMod.val_lt c⟩
    rw [show u = c ↔ u' = c' by simp [u', c', Fin.ext_iff, (ZMod.val_injective 5).eq_iff]]
    obtain ⟨k, hk⟩ : ∃ k : Fin 5, c' = k + u' := ⟨c' - u', (sub_add_cancel c' u').symm⟩
    simp only [hk, add_right_cancel_iff, show u' = k + u' ↔ k = 0 by rw [eq_comm, add_eq_right]]
    fin_cases k <;> simp [l25_pow_zmod_ne_zero ht]
  · simp only [l25HyperplaneNormal, ← l25_pow_zmod_add ht, sub_eq_zero, l25_pow_zmod_inj ht]
    have hcast : ∀ k : Fin 5, (((k + u' : Fin 5) : ℕ) : ZMod 5) = ((k : ℕ) : ZMod 5) + u :=
      fun k ↦ by rw [Fin.val_add, ZMod.natCast_mod]; simp [u']
    simp only [hcast, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
      show (4 : Fin 5).val = 4 from rfl, Nat.cast_one, Nat.cast_ofNat]
    have h1 : ∀ μ c u v : ZMod 5, (2 * μ * (1 + u) ^ 2 - c * (1 + u) + v) -
        (2 * μ * (4 + u) ^ 2 - c * (4 + u) + 4 * v) = 2 * (v - (μ * u + c)) := by decide
    have h2 : ∀ μ c u v : ZMod 5, (2 * μ * (2 + u) ^ 2 - c * (2 + u) + 2 * v) -
        (2 * μ * (3 + u) ^ 2 - c * (3 + u) + 3 * v) = -(v - (μ * u + c)) := by decide
    exact ⟨fun ⟨_, h⟩ ↦ sub_eq_zero.mp (neg_eq_zero.mp ((h2 μ c u v).symm.trans
      (sub_eq_zero.mpr h))), by rintro rfl; exact ⟨sub_eq_zero.mp (by rw [h1]; simp),
        sub_eq_zero.mp (by rw [h2]; simp)⟩⟩
/-- All $30$ hyperplanes `l25Hyperplane t idx` are pairwise distinct. -/
theorem l25Hyperplane_injective {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    Function.Injective (l25Hyperplane t) := by
  intro i₁ i₂ h
  have hm : ∀ u v, ((l25Line t ht u v).coe ≤ l25Hyperplane t i₁) ↔
      ((l25Line t ht u v).coe ≤ l25Hyperplane t i₂) := fun u v ↦ by rw [h]
  rcases i₁ with ⟨_ | μ₁, c₁⟩ <;> rcases i₂ with ⟨_ | μ₂, c₂⟩
  · have h1 := (hm c₁ 0).mp ((l25Line_le_l25Hyperplane_iff ht c₁ 0 (none, c₁)).mpr rfl)
    rw [l25Line_le_l25Hyperplane_iff ht] at h1; exact Prod.ext rfl h1
  · have h1 := (hm c₁ (μ₂ * c₁ + c₂ + 1)).mp
      ((l25Line_le_l25Hyperplane_iff ht c₁ _ (none, c₁)).mpr rfl)
    rw [l25Line_le_l25Hyperplane_iff ht] at h1
    exact absurd (add_left_cancel (by simpa using h1 : μ₂ * c₁ + c₂ + 1 = μ₂ * c₁ + c₂ + 0))
      (by decide)
  · have h1 := (hm c₂ (μ₁ * c₂ + c₁ + 1)).mpr
      ((l25Line_le_l25Hyperplane_iff ht c₂ _ (none, c₂)).mpr rfl)
    rw [l25Line_le_l25Hyperplane_iff ht] at h1
    exact absurd (add_left_cancel (by simpa using h1 : μ₁ * c₂ + c₁ + 1 = μ₁ * c₂ + c₁ + 0))
      (by decide)
  · have h0 := (hm 0 c₁).mp ((l25Line_le_l25Hyperplane_iff ht 0 c₁ (some μ₁, c₁)).mpr (by ring))
    have h1 := (hm 1 (μ₁ + c₁)).mp
      ((l25Line_le_l25Hyperplane_iff ht 1 (μ₁ + c₁) (some μ₁, c₁)).mpr (by ring))
    rw [l25Line_le_l25Hyperplane_iff ht] at h0 h1
    have hc : c₁ = c₂ := by simpa using h0
    subst hc; rw [show μ₁ = μ₂ by linear_combination h1]
/-- There are $30$ hyperplanes in `l25HyperplaneSet t`. -/
theorem l25HyperplaneSet_ncard {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0) :
    (l25HyperplaneSet t).ncard = 30 := by
  rw [l25HyperplaneSet, Set.ncard_range_of_injective (l25Hyperplane_injective ht),
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_option, ZMod.card]
/-- Each of the $30$ hyperplanes contains exactly $5$ lines of $\mathcal{L}_{25}$ (`30_5`). -/
theorem l25_incidence_thirty_five {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    {H : Projectivization.Subspace ℂ (Fin 5 → ℂ)} (hH : H ∈ l25HyperplaneSet t) :
    {L : ProjLineP4 ℂ | L ∈ l25LineSet t ht ∧ L.coe ≤ H}.ncard = 5 := by
  obtain ⟨idx, rfl⟩ := hH
  let g : ZMod 5 → ProjLineP4 ℂ := fun k ↦ match idx with
    | (none, c) => l25Line t ht c k | (some μ, c) => l25Line t ht k (μ * k + c)
  have hginj : Function.Injective g := fun a b hab ↦ by
    rcases idx with ⟨_ | μ, c⟩ <;> [exact (Prod.mk.inj (l25Line_injective ht hab)).2;
      exact (Prod.mk.inj (l25Line_injective ht hab)).1]
  have hrange : {L : ProjLineP4 ℂ | L ∈ l25LineSet t ht ∧ L.coe ≤ l25Hyperplane t idx} =
      Set.range g := by
    ext L; simp only [Set.mem_ofPred_eq, mem_l25LineSet_iff, Set.mem_range]; constructor
    · rintro ⟨⟨u, v, rfl⟩, hle⟩; rw [l25Line_le_l25Hyperplane_iff ht] at hle
      rcases idx with ⟨_ | μ, c⟩ <;>
        [exact ⟨v, by dsimp [g]; rw [hle]⟩; exact ⟨u, by dsimp [g]; rw [hle]⟩]
    · rintro ⟨k, rfl⟩; rcases idx with ⟨_ | μ, c⟩
      · exact ⟨⟨c, k, rfl⟩, (l25Line_le_l25Hyperplane_iff ht c k (none, c)).mpr rfl⟩
      · exact ⟨⟨k, μ * k + c, rfl⟩,
          (l25Line_le_l25Hyperplane_iff ht k (μ * k + c) (some μ, c)).mpr rfl⟩
  rw [hrange, Set.ncard_range_of_injective hginj, Nat.card_eq_fintype_card, ZMod.card]
/-- Each of the $25$ lines of $\mathcal{L}_{25}$ lies in exactly $6$ of the $30$ hyperplanes
(`25_6`). -/
theorem l25_incidence_twentyfive_six {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    {L : ProjLineP4 ℂ} (hL : L ∈ l25LineSet t ht) :
    {H : Projectivization.Subspace ℂ (Fin 5 → ℂ) |
      H ∈ l25HyperplaneSet t ∧ L.coe ≤ H}.ncard = 6 := by
  obtain ⟨u, v, rfl⟩ := (mem_l25LineSet_iff ht L).mp hL
  let g : Option (ZMod 5) → Projectivization.Subspace ℂ (Fin 5 → ℂ) := fun o ↦ match o with
    | none => l25Hyperplane t (none, u) | some μ => l25Hyperplane t (some μ, v - μ * u)
  have hginj : Function.Injective g := fun a b hab ↦ by
    rcases a with _ | μ₁ <;> rcases b with _ | μ₂
    · rfl
    · exact absurd (l25Hyperplane_injective ht hab) (by simp)
    · exact absurd (l25Hyperplane_injective ht hab) (by simp)
    · exact congrArg some (Option.some.inj (Prod.mk.inj (l25Hyperplane_injective ht hab)).1)
  have hrange : {H : Projectivization.Subspace ℂ (Fin 5 → ℂ) |
      H ∈ l25HyperplaneSet t ∧ (l25Line t ht u v).coe ≤ H} = Set.range g := by
    ext H; simp only [Set.mem_ofPred_eq, l25HyperplaneSet, Set.mem_range]; constructor
    · rintro ⟨⟨⟨_ | μ, c⟩, rfl⟩, hle⟩
      · rw [l25Line_le_l25Hyperplane_iff ht] at hle; exact ⟨none, by dsimp [g]; rw [hle]⟩
      · rw [l25Line_le_l25Hyperplane_iff ht] at hle
        exact ⟨some μ, by dsimp [g]; rw [show v - μ * u = c by linear_combination hle]⟩
    · rintro ⟨_ | μ, rfl⟩
      · exact ⟨⟨(none, u), rfl⟩, (l25Line_le_l25Hyperplane_iff ht u v (none, u)).mpr rfl⟩
      · exact ⟨⟨(some μ, v - μ * u), rfl⟩,
          (l25Line_le_l25Hyperplane_iff ht u v (some μ, v - μ * u)).mpr (by ring)⟩
  rw [hrange, Set.ncard_range_of_injective hginj, Nat.card_eq_fintype_card, Fintype.card_option,
    ZMod.card]
private lemma zmod5_unique_line (u₁ v₁ u₂ v₂ : ZMod 5) (hu : u₁ ≠ u₂) :
    ∃ μ c : ZMod 5, v₁ = μ * u₁ + c ∧ v₂ = μ * u₂ + c ∧
      ∀ μ' c' : ZMod 5, v₁ = μ' * u₁ + c' → v₂ = μ' * u₂ + c' → μ' = μ ∧ c' = c := by
  let μ : ZMod 5 := (v₂ - v₁) * (u₂ - u₁)⁻¹; let c : ZMod 5 := v₁ - μ * u₁
  have hinv := zmod5_mul_inv (sub_ne_zero.mpr (Ne.symm hu))
  refine ⟨μ, c, by dsimp [c]; ring, by dsimp [μ, c]; linear_combination -(v₂ - v₁) * hinv, ?_⟩
  intro μ' c' h₁ h₂
  have hμ : μ' = μ := by dsimp [μ]; linear_combination (u₂ - u₁)⁻¹ * (h₁ - h₂) - μ' * hinv
  exact ⟨hμ, by dsimp [c]; rw [← hμ, h₁]; ring⟩
/-- Any two distinct lines of $\mathcal{L}_{25}$ lie in a unique hyperplane among the $30$
hyperplanes. -/
theorem existsUnique_l25Hyperplane_of_ne {t : ℂ} (ht : t ^ 4 + t ^ 3 + t ^ 2 + t + 1 = 0)
    {L₁ L₂ : ProjLineP4 ℂ} (h₁ : L₁ ∈ l25LineSet t ht) (h₂ : L₂ ∈ l25LineSet t ht)
    (hne : L₁ ≠ L₂) :
    ∃! H : Projectivization.Subspace ℂ (Fin 5 → ℂ),
      H ∈ l25HyperplaneSet t ∧ L₁.coe ≤ H ∧ L₂.coe ≤ H := by
  obtain ⟨u₁, v₁, rfl⟩ := (mem_l25LineSet_iff ht L₁).mp h₁
  obtain ⟨u₂, v₂, rfl⟩ := (mem_l25LineSet_iff ht L₂).mp h₂
  have huv : (u₁, v₁) ≠ (u₂, v₂) := fun h ↦ hne (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
  by_cases hu : u₁ = u₂
  · subst hu; refine ⟨l25Hyperplane t (none, u₁), ⟨⟨(none, u₁), rfl⟩,
      (l25Line_le_l25Hyperplane_iff ht u₁ v₁ (none, u₁)).mpr rfl,
      (l25Line_le_l25Hyperplane_iff ht u₁ v₂ (none, u₁)).mpr rfl⟩, ?_⟩
    rintro H ⟨⟨idx, rfl⟩, hL₁, hL₂⟩
    rw [l25Line_le_l25Hyperplane_iff ht] at hL₁ hL₂; rcases idx with ⟨_ | μ, c⟩
    · rw [hL₁]
    · exact False.elim (huv (Prod.ext rfl (hL₁.trans hL₂.symm)))
  · obtain ⟨μ, c, hv₁, hv₂, huniq⟩ := zmod5_unique_line u₁ v₁ u₂ v₂ hu
    refine ⟨l25Hyperplane t (some μ, c), ⟨⟨(some μ, c), rfl⟩,
      (l25Line_le_l25Hyperplane_iff ht u₁ v₁ (some μ, c)).mpr hv₁,
      (l25Line_le_l25Hyperplane_iff ht u₂ v₂ (some μ, c)).mpr hv₂⟩, ?_⟩
    rintro H ⟨⟨idx, rfl⟩, hL₁, hL₂⟩
    rw [l25Line_le_l25Hyperplane_iff ht] at hL₁ hL₂; rcases idx with ⟨_ | μ', c'⟩
    · exact absurd (hL₁.trans hL₂.symm) hu
    · obtain ⟨rfl, rfl⟩ := huniq μ' c' hL₁ hL₂; rfl

end L25Hyperplanes

end Papers.arxiv_2511_05454
