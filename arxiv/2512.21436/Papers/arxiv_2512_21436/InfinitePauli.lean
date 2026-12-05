module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Giridhar, Philipp Vojta, Zohar
   Nussinov, Gerardo Ortiz, Andriy H. Nevidomskyy, "Algebraic Fusion in a (2+1)-dimensional
   Lattice Model with Generalized Symmetries", arXiv:2512.21436 (v1),
   https://arxiv.org/abs/2512.21436. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21436.PauliWord
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Infinite-Lattice Qubit Hilbert Space and Pauli Conjugation Calculus

This module constructs the universe-polymorphic infinite-lattice qubit Hilbert space
`lpQubitSpace Λ := lp (fun _ : (Λ → Bool) ↦ ℂ) 2` on `Λ : Type*`, computational basis kets
(`lpKet`), infinite-support Pauli-$X$ set unitaries (`lpPauliXSetUnitary`), diagonal unitaries
(`lpDiagUnitary`, `lpPauliZUnitary`, `lpPauliZProdUnitary`), local Clifford gates
(`lpHadamardUnitary`, `lpCzUnitary`, `lpCxUnitary`), exact `Unitary.conjStarAlgAut` conjugation
rules, and normal-form injectivity (`lpPauliWord_inj`).
-/

public section

open QuantumInformation
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2512_21436

variable {Λ : Type*}

private lemma two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma star_symm_linearIsometryEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (e : H ≃ₗᵢ[ℂ] H) :
    star (Unitary.linearIsometryEquiv.symm e) = Unitary.linearIsometryEquiv.symm e.symm := by
  ext1; rw [Unitary.coe_star, Unitary.coe_symm_linearIsometryEquiv_apply,
    Unitary.coe_symm_linearIsometryEquiv_apply, ContinuousLinearMap.star_eq_adjoint,
    LinearIsometryEquiv.adjoint_eq_symm]

private lemma conjStarAlgAut_unitary_eq_mul_of_star_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (u : unitary (H →L[ℂ] H)) (hstar : star u = u)
    (A : H →L[ℂ] H) :
    Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) u A = (u : H →L[ℂ] H) * A * (u : H →L[ℂ] H) := by
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, hstar]

section ComputationalBasis

/-- Infinite-lattice qubit Hilbert space $\ell^2(\Lambda \to \mathrm{Bool}, \mathbb{C})$. -/
noncomputable abbrev lpQubitSpace (Λ : Type*) := lp (fun _ : (Λ → Bool) ↦ ℂ) 2

/-- Computational basis ket $|x\rangle$ in `lpQubitSpace Λ`. -/
noncomputable def lpKet (x : Λ → Bool) : lpQubitSpace Λ :=
  let _ := Classical.decEq (Λ → Bool)
  lp.single 2 x (1 : ℂ)

lemma lpKet_def [DecidableEq (Λ → Bool)] (x : Λ → Bool) :
    lpKet x = (lp.single 2 x (1 : ℂ) : lpQubitSpace Λ) := by
  rw [lpKet, Subsingleton.elim (Classical.decEq (Λ → Bool)) ‹_›]
@[simp, grind =] lemma lpKet_apply [DecidableEq (Λ → Bool)] (x y : Λ → Bool) :
    lpKet x y = if y = x then (1 : ℂ) else 0 := by rw [lpKet_def, lp.single_apply, Pi.single_apply]
@[simp] lemma lpKet_apply_self (x : Λ → Bool) : lpKet x x = 1 := by classical simp
lemma lpKet_apply_of_ne {x y : Λ → Bool} (h : y ≠ x) : lpKet x y = 0 := by classical simp [h]
lemma inner_lpKet_left (x : Λ → Bool) (ψ : lpQubitSpace Λ) : ⟪lpKet x, ψ⟫_ℂ = ψ x := by
  classical (rw [lpKet_def, lp.inner_single_left]; simp)
lemma inner_lpKet_right (ψ : lpQubitSpace Λ) (x : Λ → Bool) :
    ⟪ψ, lpKet x⟫_ℂ = starRingEnd ℂ (ψ x) := by
  classical (rw [lpKet_def, lp.inner_single_right]; simp)
@[simp] lemma norm_lpKet (x : Λ → Bool) : ‖lpKet x‖ = 1 := by
  classical (rw [lpKet_def, lp.norm_single (by norm_num)]; simp)
lemma lpKet_orthonormal : Orthonormal ℂ (lpKet (Λ := Λ)) := by
  classical (rw [orthonormal_iff_ite]; intro x y; rw [inner_lpKet_left, lpKet_apply])
lemma lpKet_injective : Function.Injective (lpKet (Λ := Λ)) := by
  intro x y h; have hxy : lpKet x x = lpKet y x := congr_arg (fun ψ : lpQubitSpace Λ ↦ ψ x) h
  by_contra hne; rw [lpKet_apply_self, lpKet_apply_of_ne hne] at hxy; exact one_ne_zero hxy
@[simp] lemma lpKet_inj {x y : Λ → Bool} : lpKet x = lpKet y ↔ x = y := lpKet_injective.eq_iff

end ComputationalBasis

section PermutationsAndPauliXSet

private lemma memℓp_comp_perm (σ : Equiv.Perm (Λ → Bool)) (ψ : lpQubitSpace Λ) :
    Memℓp (fun x ↦ ψ (σ x)) 2 :=
  (memℓp_gen_iff two_toReal_pos).mpr <|
    (σ.summable_iff (f := fun y ↦ ‖ψ y‖ ^ _)).mpr ((lp.memℓp ψ).summable two_toReal_pos)

/-- Reindexing `lpQubitSpace Λ` along a bitstring permutation `σ : Equiv.Perm (Λ → Bool)`. -/
noncomputable def lpPermEquiv (σ : Equiv.Perm (Λ → Bool)) :
    lpQubitSpace Λ ≃ₗᵢ[ℂ] lpQubitSpace Λ where
  toFun ψ := ⟨fun x ↦ ψ (σ x), memℓp_comp_perm σ ψ⟩
  invFun ψ := ⟨fun x ↦ ψ (σ.symm x), memℓp_comp_perm σ.symm ψ⟩
  left_inv ψ := by ext x; simp
  right_inv ψ := by ext x; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    change ‖(⟨fun x ↦ ψ (σ x), _⟩ : lpQubitSpace Λ)‖ = ‖ψ‖
    rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
    congr 1; exact σ.tsum_eq fun y ↦ ‖ψ y‖ ^ (2 : ℝ≥0∞).toReal

@[simp, grind =] lemma lpPermEquiv_apply (σ : Equiv.Perm (Λ → Bool))
    (ψ : lpQubitSpace Λ) (x : Λ → Bool) : lpPermEquiv σ ψ x = ψ (σ x) := by rfl
@[simp] lemma lpPermEquiv_symm (σ : Equiv.Perm (Λ → Bool)) :
    (lpPermEquiv σ).symm = lpPermEquiv σ.symm := by ext ψ x; rfl

/-- Bitstring involution flipping every coordinate in an arbitrary subset `S : Set Λ`. -/
noncomputable def lpFlipSet (S : Set Λ) (x : Λ → Bool) : Λ → Bool :=
  let _ := Classical.propDecidable
  fun i ↦ if i ∈ S then !x i else x i

lemma lpFlipSet_def (S : Set Λ) [DecidablePred (· ∈ S)] (x : Λ → Bool) :
    lpFlipSet S x = fun i ↦ if i ∈ S then !x i else x i := by
  ext i; exact congrArg (fun d ↦ @ite _ (i ∈ S) d (!x i) (x i)) (Subsingleton.elim _ _)
@[simp, grind =] lemma lpFlipSet_apply (S : Set Λ) [DecidablePred (· ∈ S)]
    (x : Λ → Bool) (i : Λ) : lpFlipSet S x i = if i ∈ S then !x i else x i := by rw [lpFlipSet_def]
@[simp] lemma lpFlipSet_empty (x : Λ → Bool) : lpFlipSet (∅ : Set Λ) x = x := by
  classical (ext i; rw [lpFlipSet_apply]; simp)
@[simp] lemma lpFlipSet_singleton [DecidableEq Λ] (q : Λ) (x : Λ → Bool) :
    lpFlipSet ({q} : Set Λ) x = Function.update x q (!x q) := by
  ext j; by_cases hj : j = q <;> simp [hj]
lemma lpFlipSet_lpFlipSet (S T : Set Λ) (x : Λ → Bool) :
    lpFlipSet S (lpFlipSet T x) = lpFlipSet (symmDiff S T) x := by
  classical (ext i; by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [Set.mem_symmDiff, hs, ht])
lemma lpFlipSet_involutive (S : Set Λ) : Function.Involutive (lpFlipSet S) := fun x ↦ by
  rw [lpFlipSet_lpFlipSet, symmDiff_self, Set.bot_eq_empty, lpFlipSet_empty]
@[simp] lemma lpFlipSet_self (S : Set Λ) (x : Λ → Bool) :
    lpFlipSet S (lpFlipSet S x) = x := lpFlipSet_involutive S x

/-- Linear isometric equivalence implementing $\prod_{i \in S} X_i$ on `lpQubitSpace Λ`. -/
noncomputable def lpPauliXSetEquiv (S : Set Λ) : lpQubitSpace Λ ≃ₗᵢ[ℂ] lpQubitSpace Λ :=
  lpPermEquiv (lpFlipSet_involutive S).toPerm
@[simp] lemma lpPauliXSetEquiv_symm (S : Set Λ) :
    (lpPauliXSetEquiv S).symm = lpPauliXSetEquiv S := by
  ext ψ x; exact congrArg (fun f ↦ ψ (f x)) (lpFlipSet_involutive S).toPerm_symm

/-- Unitary Pauli-$X$ product $\prod_{i \in S} X_i$ on `lpQubitSpace Λ` for any `S : Set Λ`. -/
noncomputable def lpPauliXSetUnitary (S : Set Λ) :
    unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  Unitary.linearIsometryEquiv.symm (lpPauliXSetEquiv S)
/-- Bounded Pauli-$X$ operator $\prod_{i \in S} X_i$ on `lpQubitSpace Λ`. -/
noncomputable def lpPauliXSetOp (S : Set Λ) : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ :=
  (lpPauliXSetUnitary S : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)

lemma lpPauliXSetUnitary_def (S : Set Λ) :
    lpPauliXSetUnitary S = Unitary.linearIsometryEquiv.symm (lpPauliXSetEquiv S) := by rfl
@[simp] lemma coe_lpPauliXSetUnitary (S : Set Λ) :
    (lpPauliXSetUnitary S : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) = lpPauliXSetOp S := by rfl
@[simp, grind =] lemma lpPauliXSetOp_apply (S : Set Λ) (ψ : lpQubitSpace Λ) (x : Λ → Bool) :
    lpPauliXSetOp S ψ x = ψ (lpFlipSet S x) := by rfl
@[simp] lemma star_lpPauliXSetUnitary (S : Set Λ) :
    star (lpPauliXSetUnitary S) = lpPauliXSetUnitary S := by
  rw [lpPauliXSetUnitary_def, star_symm_linearIsometryEquiv, lpPauliXSetEquiv_symm]
@[simp] lemma lpPauliXSetUnitary_empty :
    lpPauliXSetUnitary (∅ : Set Λ) = 1 := by ext1; ext ψ x; simp
lemma lpPauliXSetUnitary_mul (S T : Set Λ) :
    lpPauliXSetUnitary S * lpPauliXSetUnitary T = lpPauliXSetUnitary (symmDiff S T) := by
  ext1; ext ψ x; simp [lpFlipSet_lpFlipSet, symmDiff_comm]
lemma lpPauliXSetOp_mul (S T : Set Λ) :
    lpPauliXSetOp S * lpPauliXSetOp T = lpPauliXSetOp (symmDiff S T) :=
  congrArg Subtype.val (lpPauliXSetUnitary_mul S T)
@[simp] lemma lpPauliXSetUnitary_mul_self (S : Set Λ) :
    lpPauliXSetUnitary S * lpPauliXSetUnitary S = 1 := by
  rw [lpPauliXSetUnitary_mul, symmDiff_self, Set.bot_eq_empty, lpPauliXSetUnitary_empty]
@[simp] lemma lpPauliXSetOp_mul_self (S : Set Λ) : lpPauliXSetOp S * lpPauliXSetOp S = 1 :=
  congrArg Subtype.val (lpPauliXSetUnitary_mul_self S)
lemma lpPauliXSetOp_comm (S T : Set Λ) :
    lpPauliXSetOp S * lpPauliXSetOp T = lpPauliXSetOp T * lpPauliXSetOp S := by
  rw [lpPauliXSetOp_mul, lpPauliXSetOp_mul, symmDiff_comm]
lemma lpPauliXSetOp_ket (S : Set Λ) (x : Λ → Bool) :
    lpPauliXSetOp S (lpKet x) = lpKet (lpFlipSet S x) := by
  classical (ext y; simp [lpKet_apply, (lpFlipSet_involutive S).eq_iff])

/-- Single-site Pauli-$X_q$ unitary on `lpQubitSpace Λ`. -/
noncomputable def lpPauliXUnitary (q : Λ) : unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  lpPauliXSetUnitary {q}
/-- Single-site Pauli-$X_q$ bounded operator on `lpQubitSpace Λ`. -/
noncomputable def lpPauliXOp (q : Λ) : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ :=
  (lpPauliXUnitary q : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)

lemma lpPauliXUnitary_def (q : Λ) : lpPauliXUnitary q = lpPauliXSetUnitary {q} := by rfl
@[simp] lemma coe_lpPauliXUnitary (q : Λ) :
    (lpPauliXUnitary q : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) = lpPauliXOp q := by rfl
@[simp, grind =] lemma lpPauliXOp_apply (q : Λ) (ψ : lpQubitSpace Λ) (x : Λ → Bool) :
    lpPauliXOp q ψ x = ψ (lpFlipSet {q} x) := by rfl
@[simp] lemma star_lpPauliXUnitary (q : Λ) : star (lpPauliXUnitary q) = lpPauliXUnitary q :=
  star_lpPauliXSetUnitary {q}
@[simp] lemma lpPauliXOp_mul_self (q : Λ) : lpPauliXOp q * lpPauliXOp q = 1 :=
  lpPauliXSetOp_mul_self {q}

/-- Finite-support Pauli-$X$ unitary $\prod_{q \in s} X_q$ on `lpQubitSpace Λ`. -/
noncomputable def lpPauliXProd (s : Finset Λ) : unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  lpPauliXSetUnitary (↑s : Set Λ)
/-- Finite-support Pauli-$X$ bounded operator $\prod_{q \in s} X_q$ on `lpQubitSpace Λ`. -/
noncomputable def lpPauliXProdOp (s : Finset Λ) : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ :=
  (lpPauliXProd s : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)

lemma lpPauliXProd_def (s : Finset Λ) : lpPauliXProd s = lpPauliXSetUnitary (↑s : Set Λ) := by rfl
@[simp] lemma coe_lpPauliXProd (s : Finset Λ) :
    (lpPauliXProd s : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) = lpPauliXProdOp s := by rfl
@[simp, grind =] lemma lpPauliXProdOp_apply (s : Finset Λ) (ψ : lpQubitSpace Λ) (x : Λ → Bool) :
    lpPauliXProdOp s ψ x = ψ (lpFlipSet (↑s : Set Λ) x) := by rfl
@[simp] lemma star_lpPauliXProd (s : Finset Λ) : star (lpPauliXProd s) = lpPauliXProd s :=
  star_lpPauliXSetUnitary (↑s : Set Λ)
@[simp] lemma lpPauliXProdOp_empty : lpPauliXProdOp (∅ : Finset Λ) = 1 := by ext ψ x; simp
@[simp] lemma lpPauliXProdOp_singleton (q : Λ) :
    lpPauliXProdOp ({q} : Finset Λ) = lpPauliXOp q := by ext ψ x; simp
lemma lpPauliXProdOp_mul [DecidableEq Λ] (s t : Finset Λ) :
    lpPauliXProdOp s * lpPauliXProdOp t = lpPauliXProdOp (symmDiff s t) := by
  ext ψ x; simp [lpFlipSet_lpFlipSet, Finset.coe_symmDiff, symmDiff_comm]
@[simp] lemma lpPauliXProdOp_mul_self (s : Finset Λ) : lpPauliXProdOp s * lpPauliXProdOp s = 1 :=
  lpPauliXSetOp_mul_self (↑s : Set Λ)
lemma lpPauliXProdOp_comm (s t : Finset Λ) :
    lpPauliXProdOp s * lpPauliXProdOp t = lpPauliXProdOp t * lpPauliXProdOp s :=
  lpPauliXSetOp_comm (↑s : Set Λ) (↑t : Set Λ)
lemma lpPauliXProdOp_ket (s : Finset Λ) (x : Λ → Bool) :
    lpPauliXProdOp s (lpKet x) = lpKet (lpFlipSet (↑s : Set Λ) x) :=
  lpPauliXSetOp_ket (↑s : Set Λ) x

end PermutationsAndPauliXSet

section DiagonalAndPauliZ

private lemma bitSpin_xor (a b : Bool) : bitSpin (xor a b) = bitSpin a * bitSpin b := by
  cases a <;> cases b <;> simp

private lemma star_mul_self_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num

/-- Linear isometric equivalence acting diagonally on `lpQubitSpace Λ` by unit-modulus phases. -/
noncomputable def lpDiagEquiv (f : (Λ → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    lpQubitSpace Λ ≃ₗᵢ[ℂ] lpQubitSpace Λ where
  toFun ψ := ⟨fun x ↦ f x * ψ x, (lp.memℓp ψ).mono' fun x ↦ by simp [hf x]⟩
  invFun ψ := ⟨fun x ↦ star (f x) * ψ x, (lp.memℓp ψ).mono' fun x ↦ by simp [hf x]⟩
  left_inv ψ := by
    ext x; change star (f x) * (f x * ψ x) = ψ x
    rw [← mul_assoc, star_mul_self_of_norm_one (hf x), one_mul]
  right_inv ψ := by
    ext x; change f x * (star (f x) * ψ x) = ψ x
    rw [← mul_assoc, mul_comm (f x), star_mul_self_of_norm_one (hf x), one_mul]
  map_add' _ _ := by ext x; exact mul_add _ _ _
  map_smul' _ _ := by ext x; exact mul_left_comm _ _ _
  norm_map' ψ := by
    change ‖(⟨fun x ↦ f x * ψ x, _⟩ : lpQubitSpace Λ)‖ = ‖ψ‖
    simp [lp.norm_eq_tsum_rpow two_toReal_pos, hf]

/-- Diagonal unitary operator on `lpQubitSpace Λ` determined by unit-modulus phases `f`. -/
noncomputable def lpDiagUnitary (f : (Λ → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  Unitary.linearIsometryEquiv.symm (lpDiagEquiv f hf)
/-- Bounded diagonal operator on `lpQubitSpace Λ` determined by unit-modulus phases `f`. -/
noncomputable def lpDiagOp (f : (Λ → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ :=
  (lpDiagUnitary f hf : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)

lemma lpDiagUnitary_def (f : (Λ → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    lpDiagUnitary f hf = Unitary.linearIsometryEquiv.symm (lpDiagEquiv f hf) := by rfl
@[simp] lemma coe_lpDiagUnitary (f : (Λ → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    (lpDiagUnitary f hf : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) = lpDiagOp f hf := by rfl
@[simp, grind =] lemma lpDiagOp_apply (f : (Λ → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1)
    (ψ : lpQubitSpace Λ) (x : Λ → Bool) : lpDiagOp f hf ψ x = f x * ψ x := by rfl
@[simp] lemma star_lpDiagUnitary (f : (Λ → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    star (lpDiagUnitary f hf) = lpDiagUnitary (fun x ↦ star (f x)) (fun x ↦ by simp [hf x]) := by
  ext1; rw [lpDiagUnitary_def, star_symm_linearIsometryEquiv]; ext ψ x; rfl
lemma lpDiagOp_comm (f g : (Λ → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ x, ‖g x‖ = 1) :
    lpDiagOp f hf * lpDiagOp g hg = lpDiagOp g hg * lpDiagOp f hf := by
  ext ψ x; simp only [mul_apply_eq_comp, lpDiagOp_apply, mul_left_comm]
lemma lpDiagOp_ket (f : (Λ → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) (x : Λ → Bool) :
    lpDiagOp f hf (lpKet x) = f x • lpKet x := by
  classical (ext y; by_cases hy : y = x <;> simp [hy])

/-- Single-site Pauli-$Z_q$ unitary on `lpQubitSpace Λ`. -/
noncomputable def lpPauliZUnitary (q : Λ) : unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  lpDiagUnitary (fun x ↦ (bitSpin (x q) : ℂ)) fun x ↦ by cases x q <;> simp
/-- Single-site Pauli-$Z_q$ bounded operator on `lpQubitSpace Λ`. -/
noncomputable def lpPauliZOp (q : Λ) : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ :=
  (lpPauliZUnitary q : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)

lemma lpPauliZUnitary_def (q : Λ) :
    lpPauliZUnitary q = lpDiagUnitary (fun x ↦ (bitSpin (x q) : ℂ))
      (fun x ↦ by cases x q <;> simp) := by rfl
@[simp] lemma coe_lpPauliZUnitary (q : Λ) :
    (lpPauliZUnitary q : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) = lpPauliZOp q := by rfl
@[simp, grind =] lemma lpPauliZOp_apply (q : Λ) (ψ : lpQubitSpace Λ) (x : Λ → Bool) :
    lpPauliZOp q ψ x = (bitSpin (x q) : ℂ) * ψ x := by rfl
@[simp] lemma star_lpPauliZUnitary (q : Λ) : star (lpPauliZUnitary q) = lpPauliZUnitary q := by
  rw [lpPauliZUnitary_def, star_lpDiagUnitary]; ext1; ext ψ x; simp
@[simp] lemma lpPauliZOp_mul_self (q : Λ) : lpPauliZOp q * lpPauliZOp q = 1 := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
lemma lpPauliZOp_comm (q r : Λ) : lpPauliZOp q * lpPauliZOp r = lpPauliZOp r * lpPauliZOp q :=
  lpDiagOp_comm _ _ _ _

/-- Finite-support Pauli-$Z$ unitary $\prod_{q \in s} Z_q$ on `lpQubitSpace Λ`. -/
noncomputable def lpPauliZProdUnitary (s : Finset Λ) :
    unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  lpDiagUnitary (fun x ↦ ∏ q ∈ s, (bitSpin (x q) : ℂ))
    (fun x ↦ by rw [norm_prod]; exact Finset.prod_eq_one fun q _ ↦ by cases x q <;> simp)
/-- Finite-support Pauli-$Z$ bounded operator $\prod_{q \in s} Z_q$ on `lpQubitSpace Λ`. -/
noncomputable def lpPauliZProdOp (s : Finset Λ) : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ :=
  (lpPauliZProdUnitary s : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)

lemma lpPauliZProdUnitary_def (s : Finset Λ) :
    lpPauliZProdUnitary s = lpDiagUnitary (fun x ↦ ∏ q ∈ s, (bitSpin (x q) : ℂ))
      (fun x ↦ by rw [norm_prod]; exact Finset.prod_eq_one fun q _ ↦ by cases x q <;> simp) := by
  rfl
@[simp] lemma coe_lpPauliZProdUnitary (s : Finset Λ) :
    (lpPauliZProdUnitary s : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) = lpPauliZProdOp s := by rfl
@[simp, grind =] lemma lpPauliZProdOp_apply (s : Finset Λ) (ψ : lpQubitSpace Λ) (x : Λ → Bool) :
    lpPauliZProdOp s ψ x = (∏ q ∈ s, (bitSpin (x q) : ℂ)) * ψ x := by rfl
@[simp] lemma star_lpPauliZProdUnitary (s : Finset Λ) :
    star (lpPauliZProdUnitary s) = lpPauliZProdUnitary s := by
  rw [lpPauliZProdUnitary_def, star_lpDiagUnitary]; ext1; ext ψ x; simp [Complex.conj_ofReal]
@[simp] lemma lpPauliZProdOp_empty : lpPauliZProdOp (∅ : Finset Λ) = 1 := by ext ψ x; simp
@[simp] lemma lpPauliZProdOp_singleton (q : Λ) :
    lpPauliZProdOp ({q} : Finset Λ) = lpPauliZOp q := by ext ψ x; simp
lemma lpPauliZProdOp_mul [DecidableEq Λ] (s t : Finset Λ) :
    lpPauliZProdOp s * lpPauliZProdOp t = lpPauliZProdOp (symmDiff s t) := by
  ext ψ x; simp only [mul_apply_eq_comp, lpPauliZProdOp_apply, ← mul_assoc]; congr 1
  have hsub (u : Finset Λ) (hu : u ⊆ s ∪ t) : (∏ q ∈ u, (bitSpin (x q) : ℂ)) =
      ∏ q ∈ s ∪ t, if q ∈ u then (bitSpin (x q) : ℂ) else 1 := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hu]
  rw [hsub s Finset.subset_union_left, hsub t Finset.subset_union_right,
    hsub (symmDiff s t) Finset.symmDiff_subset_union, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ ↦ by by_cases hs : q ∈ s <;> by_cases ht : q ∈ t <;>
    simp [Finset.mem_symmDiff, hs, ht, ← Complex.ofReal_mul]
@[simp] lemma lpPauliZProdOp_mul_self (s : Finset Λ) : lpPauliZProdOp s * lpPauliZProdOp s = 1 := by
  classical (rw [lpPauliZProdOp_mul, symmDiff_self, Finset.bot_eq_empty, lpPauliZProdOp_empty])
lemma lpPauliZProdOp_comm (s t : Finset Λ) :
    lpPauliZProdOp s * lpPauliZProdOp t = lpPauliZProdOp t * lpPauliZProdOp s :=
  lpDiagOp_comm _ _ _ _
lemma lpPauliZProdOp_ket (s : Finset Λ) (x : Λ → Bool) :
    lpPauliZProdOp s (lpKet x) = (∏ q ∈ s, (bitSpin (x q) : ℂ)) • lpKet x := lpDiagOp_ket _ _ x

/-- Commutation relation between an arbitrary Pauli-$X$ string `lpPauliXSetOp S` and a finite
Pauli-$Z$ word `lpPauliZProdOp sz`: the sign tracks the cardinality of `(↑sz) ∩ S`. -/
theorem lpPauliXSetOp_mul_lpPauliZProdOp (S : Set Λ) (sz : Finset Λ) :
    lpPauliXSetOp S * lpPauliZProdOp sz =
      ((-1 : ℂ) ^ ((↑sz : Set Λ) ∩ S).ncard) • (lpPauliZProdOp sz * lpPauliXSetOp S) := by
  classical
  ext ψ x; simp only [mul_apply_eq_comp, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lpPauliXSetOp_apply, lpPauliZProdOp_apply, ← mul_assoc]; congr 1
  rw [Finset.prod_congr rfl fun q _ ↦ show (bitSpin (lpFlipSet S x q) : ℂ) =
      (if q ∈ S then (-1 : ℂ) else 1) * bitSpin (x q) from by
      by_cases hq : q ∈ S <;> simp [hq, bitSpin_not],
    Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1; rw [← Set.ncard_coe_finset, Finset.coe_filter]; rfl

/-- Conjugation of `lpPauliZProdOp sz` by an arbitrary Pauli-$X$ unitary `lpPauliXSetUnitary S`. -/
theorem conjStarAlgAut_lpPauliXSetUnitary_lpPauliZProd (S : Set Λ) (sz : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpPauliXSetUnitary S) (lpPauliZProdOp sz) =
      ((-1 : ℂ) ^ ((↑sz : Set Λ) ∩ S).ncard) • lpPauliZProdOp sz := by
  rw [conjStarAlgAut_unitary_eq_mul_of_star_eq _ (star_lpPauliXSetUnitary S),
    coe_lpPauliXSetUnitary, lpPauliXSetOp_mul_lpPauliZProdOp, smul_mul_assoc, mul_assoc,
    lpPauliXSetOp_mul_self, mul_one]

/-- Conjugation of `lpPauliXProdOp sx * lpPauliZProdOp sz` by `lpPauliXSetUnitary S`. -/
theorem conjStarAlgAut_lpPauliXSetUnitary_lpPauliWord (S : Set Λ) (sx sz : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpPauliXSetUnitary S) (lpPauliXProdOp sx * lpPauliZProdOp sz) =
      ((-1 : ℂ) ^ ((↑sz : Set Λ) ∩ S).ncard) • (lpPauliXProdOp sx * lpPauliZProdOp sz) := by
  have hx : Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpPauliXSetUnitary S) (lpPauliXProdOp sx) = lpPauliXProdOp sx := by
    rw [conjStarAlgAut_unitary_eq_mul_of_star_eq _ (star_lpPauliXSetUnitary S),
      coe_lpPauliXSetUnitary, ← coe_lpPauliXProd, lpPauliXProd_def, coe_lpPauliXSetUnitary,
      lpPauliXSetOp_comm, mul_assoc, lpPauliXSetOp_mul_self, mul_one]
  rw [map_mul, hx, conjStarAlgAut_lpPauliXSetUnitary_lpPauliZProd, mul_smul_comm]

end DiagonalAndPauliZ

section InfiniteCliffordGates

private lemma inv_sqrt_two_sq_complex :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma lpPauliZOp_mul_lpPauliXOp_same (q : Λ) :
    lpPauliZOp q * lpPauliXOp q = - (lpPauliXOp q * lpPauliZOp q) := by
  have h := lpPauliXSetOp_mul_lpPauliZProdOp ({q} : Set Λ) {q}
  simp only [Finset.coe_singleton, Set.inter_self, Set.ncard_singleton, pow_one, neg_one_smul,
    lpPauliZProdOp_singleton] at h
  rw [show lpPauliXOp q = lpPauliXSetOp {q} from rfl, h, neg_neg]

/-- Sitewise Hadamard bounded operator $H_q = \frac{1}{\sqrt{2}}(X_q + Z_q)$ on `lpQubitSpace Λ`. -/
noncomputable def lpHadamardOp (q : Λ) : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (lpPauliXOp q + lpPauliZOp q)

lemma lpHadamardOp_def (q : Λ) :
    lpHadamardOp q = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (lpPauliXOp q + lpPauliZOp q) := by rfl

private lemma star_lpHadamardOp (q : Λ) : star (lpHadamardOp q) = lpHadamardOp q := by
  rw [lpHadamardOp_def, star_smul, star_add, ← coe_lpPauliXUnitary, ← coe_lpPauliZUnitary,
    ← Unitary.coe_star, ← Unitary.coe_star, star_lpPauliXUnitary, star_lpPauliZUnitary,
    Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv]

@[simp] lemma lpHadamardOp_mul_self (q : Λ) : lpHadamardOp q * lpHadamardOp q = 1 := by
  rw [lpHadamardOp_def, smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_two_sq_complex,
    add_mul, mul_add, mul_add, lpPauliXOp_mul_self, lpPauliZOp_mul_self,
    lpPauliZOp_mul_lpPauliXOp_same, add_assoc (1 : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ),
    ← add_assoc (_ * _), add_neg_cancel, zero_add, ← two_smul ℂ, smul_smul]; norm_num

/-- Sitewise Hadamard unitary on `lpQubitSpace Λ`. -/
noncomputable def lpHadamardUnitary (q : Λ) : unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  ⟨lpHadamardOp q, Unitary.mem_iff.mpr
    ⟨by rw [star_lpHadamardOp, lpHadamardOp_mul_self], by simp [star_lpHadamardOp]⟩⟩

@[simp] lemma coe_lpHadamardUnitary (q : Λ) :
    (lpHadamardUnitary q : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) = lpHadamardOp q := by rfl
@[simp] lemma star_lpHadamardUnitary (q : Λ) :
    star (lpHadamardUnitary q) = lpHadamardUnitary q := by
  ext1; rw [Unitary.coe_star, coe_lpHadamardUnitary, star_lpHadamardOp]
@[simp] lemma lpHadamardUnitary_mul_self (q : Λ) :
    lpHadamardUnitary q * lpHadamardUnitary q = 1 := by ext1; simp
@[simp, grind =] lemma lpHadamardOp_apply [DecidableEq Λ] (q : Λ)
    (ψ : lpQubitSpace Λ) (x : Λ → Bool) : lpHadamardOp q ψ x = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (ψ (Function.update x q false) + (bitSpin (x q) : ℂ) * ψ (Function.update x q true)) := by
  rw [lpHadamardOp_def]; simp only [smul_apply, add_apply, lp.coeFn_smul, lp.coeFn_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, lpPauliXOp_apply, lpPauliZOp_apply,
    lpFlipSet_singleton]
  cases hx : x q
  · rw [show Function.update x q false = x by rw [← hx, Function.update_eq_self]]; simp; ring
  · rw [show Function.update x q true = x by rw [← hx, Function.update_eq_self]]; simp

/-- Controlled-$Z$ unitary `lpCzUnitary a b` on `lpQubitSpace Λ`. -/
noncomputable def lpCzUnitary (a b : Λ) : unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  lpDiagUnitary (fun x ↦ if x a && x b then (-1 : ℂ) else 1) fun x ↦ by
    cases x a <;> cases x b <;> simp
/-- Controlled-$Z$ bounded operator `lpCzOp a b` on `lpQubitSpace Λ`. -/
noncomputable def lpCzOp (a b : Λ) : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ :=
  (lpCzUnitary a b : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)

lemma lpCzUnitary_def (a b : Λ) :
    lpCzUnitary a b = lpDiagUnitary (fun x ↦ if x a && x b then (-1 : ℂ) else 1)
      (fun x ↦ by cases x a <;> cases x b <;> simp) := by rfl
@[simp] lemma coe_lpCzUnitary (a b : Λ) :
    (lpCzUnitary a b : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) = lpCzOp a b := by rfl
@[simp, grind =] lemma lpCzOp_apply (a b : Λ) (ψ : lpQubitSpace Λ) (x : Λ → Bool) :
    lpCzOp a b ψ x = (if x a && x b then (-1 : ℂ) else 1) * ψ x := by rfl
lemma lpCzUnitary_comm (a b : Λ) : lpCzUnitary a b = lpCzUnitary b a := by
  ext1; ext ψ x; simp [Bool.and_comm]
@[simp] lemma lpCzUnitary_same (a : Λ) : lpCzUnitary a a = lpPauliZUnitary a := by
  ext1; ext ψ x; cases h : x a <;> simp [h]
@[simp] lemma star_lpCzUnitary (a b : Λ) : star (lpCzUnitary a b) = lpCzUnitary a b := by
  rw [lpCzUnitary_def, star_lpDiagUnitary]
  ext1; ext ψ x; cases h1 : x a <;> cases h2 : x b <;> simp [h1, h2]
@[simp] lemma lpCzUnitary_mul_self (a b : Λ) : lpCzUnitary a b * lpCzUnitary a b = 1 := by
  ext1; ext ψ x; change lpCzOp a b (lpCzOp a b ψ) x = ψ x
  cases h1 : x a <;> cases h2 : x b <;> simp [h1, h2]
@[simp] lemma lpCzOp_mul_self (a b : Λ) : lpCzOp a b * lpCzOp a b = 1 :=
  congrArg Subtype.val (lpCzUnitary_mul_self a b)

/-- Bitstring involution underlying controlled-$X$ (`CNOT`) on `Λ → Bool`. -/
noncomputable def lpCnotBit (c t : Λ) (x : Λ → Bool) : Λ → Bool :=
  let _ := Classical.decEq Λ
  if c = t then x else if x c then lpFlipSet {t} x else x

lemma lpCnotBit_def [DecidableEq Λ] (c t : Λ) (x : Λ → Bool) :
    lpCnotBit c t x = if c = t then x else if x c then lpFlipSet {t} x else x := by
  rw [lpCnotBit, Subsingleton.elim (Classical.decEq Λ) ‹_›]
@[simp] lemma lpCnotBit_same (q : Λ) (x : Λ → Bool) : lpCnotBit q q x = x := by
  classical (simp [lpCnotBit_def])
lemma lpCnotBit_eval [DecidableEq Λ] {c t : Λ} (hct : c ≠ t) (x : Λ → Bool) (j : Λ) :
    lpCnotBit c t x j = if j = t then xor (x t) (x c) else x j := by
  simp only [lpCnotBit_def, hct, ↓reduceIte]
  by_cases hxc : x c <;> by_cases hjt : j = t <;> simp [hxc, hjt]
@[simp, grind =] lemma lpCnotBit_cnotBit (c t : Λ) (x : Λ → Bool) :
    lpCnotBit c t (lpCnotBit c t x) = x := by
  classical
  by_cases hct : c = t
  · subst hct; simp
  · ext j; simp only [lpCnotBit_eval hct]; by_cases hj : j = t <;> simp [hj, hct]
lemma lpCnotBit_involutive (c t : Λ) : Function.Involutive (lpCnotBit c t) := lpCnotBit_cnotBit c t

/-- Controlled-$X$ (`CNOT`) gate on `lpQubitSpace Λ` as a linear isometric equivalence. -/
noncomputable def lpCxEquiv (c t : Λ) : lpQubitSpace Λ ≃ₗᵢ[ℂ] lpQubitSpace Λ :=
  lpPermEquiv (lpCnotBit_involutive c t).toPerm
/-- Controlled-$X$ (`CNOT`) unitary `lpCxUnitary c t` on `lpQubitSpace Λ`. -/
noncomputable def lpCxUnitary (c t : Λ) : unitary (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :=
  Unitary.linearIsometryEquiv.symm (lpCxEquiv c t)
/-- Controlled-$X$ (`CNOT`) bounded operator `lpCxOp c t` on `lpQubitSpace Λ`. -/
noncomputable def lpCxOp (c t : Λ) : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ :=
  (lpCxUnitary c t : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)

lemma lpCxUnitary_def (c t : Λ) :
    lpCxUnitary c t = Unitary.linearIsometryEquiv.symm (lpCxEquiv c t) := by rfl
@[simp] lemma coe_lpCxUnitary (c t : Λ) :
    (lpCxUnitary c t : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) = lpCxOp c t := by rfl
@[simp, grind =] lemma lpCxOp_apply (c t : Λ) (ψ : lpQubitSpace Λ) (x : Λ → Bool) :
    lpCxOp c t ψ x = ψ (lpCnotBit c t x) := by rfl
@[simp] lemma lpCxOp_same (q : Λ) : lpCxOp q q = 1 := by ext ψ x; simp
@[simp] lemma lpCxEquiv_symm (c t : Λ) : (lpCxEquiv c t).symm = lpCxEquiv c t := by
  ext ψ x; exact congrArg (fun f ↦ ψ (f x)) (lpCnotBit_involutive c t).toPerm_symm
@[simp] lemma star_lpCxUnitary (c t : Λ) : star (lpCxUnitary c t) = lpCxUnitary c t := by
  rw [lpCxUnitary_def, star_symm_linearIsometryEquiv, lpCxEquiv_symm]
@[simp] lemma lpCxUnitary_mul_self (c t : Λ) : lpCxUnitary c t * lpCxUnitary c t = 1 := by
  ext1; ext ψ x; simp

end InfiniteCliffordGates

section CliffordConjugationCalculus

private lemma symmDiff_empty_right {α : Type*} [DecidableEq α] (s : Finset α) :
    symmDiff s ∅ = s := by rw [← Finset.bot_eq_empty, symmDiff_bot]

lemma lpPauliXProdOp_mul_lpPauliZProdOp_comm [DecidableEq Λ] (sx sz : Finset Λ) :
    lpPauliXProdOp sx * lpPauliZProdOp sz =
      ((-1 : ℂ) ^ (sx ∩ sz).card) • (lpPauliZProdOp sz * lpPauliXProdOp sx) := by
  rw [← coe_lpPauliXProd, lpPauliXProd_def, coe_lpPauliXSetUnitary,
    lpPauliXSetOp_mul_lpPauliZProdOp]
  congr 2; rw [← Finset.coe_inter, Set.ncard_coe_finset, Finset.inter_comm]

private lemma lpPauliZOp_mul_lpPauliXProdOp [DecidableEq Λ] (q : Λ) (sx : Finset Λ) :
    lpPauliZOp q * lpPauliXProdOp sx =
      (if q ∈ sx then (-1 : ℂ) else 1) • (lpPauliXProdOp sx * lpPauliZOp q) := by
  have h := lpPauliXProdOp_mul_lpPauliZProdOp_comm sx {q}
  by_cases hq : q ∈ sx
  · simpa [hq, neg_eq_iff_eq_neg] using h.symm
  · simpa [hq] using h.symm

private lemma lpPauliXOp_mul_lpPauliZProdOp [DecidableEq Λ] (q : Λ) (sz : Finset Λ) :
    lpPauliXOp q * lpPauliZProdOp sz =
      (if q ∈ sz then (-1 : ℂ) else 1) • (lpPauliZProdOp sz * lpPauliXOp q) := by
  have h := lpPauliXProdOp_mul_lpPauliZProdOp_comm {q} sz
  by_cases hq : q ∈ sz <;> simpa [hq] using h

private lemma hadamard_sub_add_sq (q : Λ) :
    (lpPauliXOp q - lpPauliZOp q) * (lpPauliXOp q + lpPauliZOp q) =
      (2 : ℂ) • (lpPauliXOp q * lpPauliZOp q) := by
  rw [sub_mul, mul_add, mul_add, lpPauliXOp_mul_self, lpPauliZOp_mul_lpPauliXOp_same,
    lpPauliZOp_mul_self, two_smul]; abel

private lemma conj_lpHadamard_eq (q : Λ) (A : lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ) (lpHadamardUnitary q) A =
      (1 / 2 : ℂ) • ((lpPauliXOp q + lpPauliZOp q) * A * (lpPauliXOp q + lpPauliZOp q)) := by
  rw [conjStarAlgAut_unitary_eq_mul_of_star_eq _ (star_lpHadamardUnitary q), coe_lpHadamardUnitary,
    lpHadamardOp_def, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
    inv_sqrt_two_sq_complex]

private lemma add_hz_sq (q : Λ) :
    (1 / 2 : ℂ) • ((lpPauliXOp q + lpPauliZOp q) * (lpPauliXOp q + lpPauliZOp q)) = 1 := by
  have h := lpHadamardOp_mul_self q
  rwa [lpHadamardOp_def, smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_two_sq_complex] at h

private lemma lpHadamardUnitary_conj_lpPauliXProd [DecidableEq Λ] (q : Λ) (sx : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpHadamardUnitary q) (lpPauliXProdOp sx) =
      if q ∈ sx then lpPauliXProdOp (symmDiff sx {q}) * lpPauliZOp q else lpPauliXProdOp sx := by
  have hc : lpPauliXOp q * lpPauliXProdOp sx = lpPauliXProdOp sx * lpPauliXOp q := by
    rw [← lpPauliXProdOp_singleton q, lpPauliXProdOp_comm]
  rw [conj_lpHadamard_eq, add_mul, hc, lpPauliZOp_mul_lpPauliXProdOp]
  by_cases hq : q ∈ sx
  · simp only [hq, ↓reduceIte, neg_one_smul]
    rw [show lpPauliXProdOp sx * lpPauliXOp q + -(lpPauliXProdOp sx * lpPauliZOp q) =
        lpPauliXProdOp sx * (lpPauliXOp q - lpPauliZOp q) by rw [mul_sub, sub_eq_add_neg],
      mul_assoc (lpPauliXProdOp sx), hadamard_sub_add_sq, mul_smul_comm, smul_smul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, ← mul_assoc,
      ← lpPauliXProdOp_singleton q, lpPauliXProdOp_mul]
  · simp only [hq, ↓reduceIte, one_smul, ← mul_add, mul_assoc]
    rw [← mul_smul_comm, add_hz_sq, mul_one]

private lemma lpHadamardUnitary_conj_lpPauliZProd [DecidableEq Λ] (q : Λ) (sz : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpHadamardUnitary q) (lpPauliZProdOp sz) =
      if q ∈ sz then lpPauliXOp q * lpPauliZProdOp (symmDiff sz {q}) else lpPauliZProdOp sz := by
  have hc : lpPauliZOp q * lpPauliZProdOp sz = lpPauliZProdOp sz * lpPauliZOp q := by
    rw [← lpPauliZProdOp_singleton q, lpPauliZProdOp_comm]
  rw [conj_lpHadamard_eq, add_mul, lpPauliXOp_mul_lpPauliZProdOp, hc]
  by_cases hq : q ∈ sz
  · have hxz : lpPauliXOp q * lpPauliZProdOp sz = -(lpPauliZProdOp sz * lpPauliXOp q) := by
      rw [lpPauliXOp_mul_lpPauliZProdOp]; simp [hq]
    simp only [hq, ↓reduceIte, neg_one_smul]
    rw [show -(lpPauliZProdOp sz * lpPauliXOp q) + lpPauliZProdOp sz * lpPauliZOp q =
        -(lpPauliZProdOp sz * (lpPauliXOp q - lpPauliZOp q)) by rw [mul_sub]; abel,
      neg_mul, mul_assoc (lpPauliZProdOp sz), hadamard_sub_add_sq, mul_smul_comm, smul_neg,
      smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, ← mul_assoc, ← neg_mul, ← hxz,
      mul_assoc, ← lpPauliZProdOp_singleton q, lpPauliZProdOp_mul]
  · simp only [hq, ↓reduceIte, one_smul, ← mul_add, mul_assoc]
    rw [← mul_smul_comm, add_hz_sq, mul_one]

theorem conjStarAlgAut_lpHadamardUnitary_lpPauliXOp (q : Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpHadamardUnitary q) (lpPauliXOp q) = lpPauliZOp q := by
  classical (simpa using lpHadamardUnitary_conj_lpPauliXProd q {q})

theorem conjStarAlgAut_lpHadamardUnitary_lpPauliZOp (q : Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpHadamardUnitary q) (lpPauliZOp q) = lpPauliXOp q := by
  classical (simpa using lpHadamardUnitary_conj_lpPauliZProd q {q})

/-- Conjugation of `lpPauliXProdOp sx * lpPauliZProdOp sz` by `lpHadamardUnitary q`. -/
theorem conjStarAlgAut_lpHadamardUnitary_lpPauliWord [DecidableEq Λ] (q : Λ) (sx sz : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpHadamardUnitary q) (lpPauliXProdOp sx * lpPauliZProdOp sz) =
      (if q ∈ sx ∧ q ∈ sz then (-1 : ℂ) else 1) •
        (lpPauliXProdOp (if (q ∈ sx) ≠ (q ∈ sz) then symmDiff sx {q} else sx) *
          lpPauliZProdOp (if (q ∈ sx) ≠ (q ∈ sz) then symmDiff sz {q} else sz)) := by
  rw [map_mul, lpHadamardUnitary_conj_lpPauliXProd, lpHadamardUnitary_conj_lpPauliZProd]
  by_cases hx : q ∈ sx <;> by_cases hz : q ∈ sz <;> simp only [hx, hz, ↓reduceIte, and_self,
    and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true, true_ne_false,
    false_ne_true, neg_smul, one_smul]
  · rw [mul_assoc (lpPauliXProdOp _), ← mul_assoc (lpPauliZOp q), lpPauliZOp_mul_lpPauliXOp_same,
      neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, ← lpPauliXProdOp_singleton q,
      lpPauliXProdOp_mul, symmDiff_symmDiff_cancel_right, mul_assoc, ← lpPauliZProdOp_singleton q,
      lpPauliZProdOp_mul, symmDiff_comm {q} (symmDiff sz {q}), symmDiff_symmDiff_cancel_right]
  · rw [mul_assoc, ← lpPauliZProdOp_singleton q, lpPauliZProdOp_mul, symmDiff_comm {q} sz]
  · rw [← mul_assoc, ← lpPauliXProdOp_singleton q, lpPauliXProdOp_mul]

private lemma lpCzUnitary_comm_lpPauliZProd (a b : Λ) (sz : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCzUnitary a b) (lpPauliZProdOp sz) = lpPauliZProdOp sz := by
  rw [conjStarAlgAut_unitary_eq_mul_of_star_eq _ (star_lpCzUnitary a b), coe_lpCzUnitary]
  ext ψ x; simp only [mul_apply_eq_comp, lpCzOp_apply, lpPauliZProdOp_apply]
  cases x a <;> cases x b <;> simp

private lemma lpCzUnitary_conj_lpPauliXProd [DecidableEq Λ] {a b : Λ} (hab : a ≠ b)
    (sx : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCzUnitary a b) (lpPauliXProdOp sx) =
      (if a ∈ sx ∧ b ∈ sx then (-1 : ℂ) else 1) • (lpPauliXProdOp sx * lpPauliZProdOp
        (symmDiff (if a ∈ sx then {b} else ∅) (if b ∈ sx then {a} else ∅))) := by
  rw [conjStarAlgAut_unitary_eq_mul_of_star_eq _ (star_lpCzUnitary a b), coe_lpCzUnitary]
  ext ψ x; simp only [mul_apply_eq_comp, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lpCzOp_apply, lpPauliXProdOp_apply, lpPauliZProdOp_apply, ← mul_assoc]
  congr 1; by_cases ha : a ∈ sx <;> by_cases hb : b ∈ sx
  · have hsym : symmDiff ({b} : Finset Λ) {a} = {b, a} := by
      ext j; by_cases hjb : j = b <;> by_cases hja : j = a <;>
        simp [Finset.mem_symmDiff, hjb, hja, hab, hab.symm]
    simp only [ha, hb, and_self, ↓reduceIte, hsym, Finset.prod_pair hab.symm, lpFlipSet_apply,
      Finset.mem_coe]
    cases x a <;> cases x b <;> simp
  · simp [ha, hb, symmDiff_empty_right]; cases x a <;> cases x b <;> simp
  · simp [ha, hb, ← Finset.bot_eq_empty, bot_symmDiff]; cases x a <;> cases x b <;> simp
  · simp [ha, hb]; cases x a <;> cases x b <;> simp

lemma conjStarAlgAut_lpCzUnitary_lpPauliXOp_left {a b : Λ} (hab : a ≠ b) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCzUnitary a b) (lpPauliXOp a) = lpPauliXOp a * lpPauliZOp b := by
  classical (simpa [hab.symm, symmDiff_empty_right] using lpCzUnitary_conj_lpPauliXProd hab {a})

lemma conjStarAlgAut_lpCzUnitary_lpPauliXOp_right {a b : Λ} (hab : a ≠ b) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCzUnitary a b) (lpPauliXOp b) = lpPauliZOp a * lpPauliXOp b := by
  classical (rw [lpCzUnitary_comm, conjStarAlgAut_lpCzUnitary_lpPauliXOp_left hab.symm,
    ← lpPauliXProdOp_singleton b, lpPauliZOp_mul_lpPauliXProdOp]; simp [hab])

/-- Conjugation of `lpPauliXProdOp sx * lpPauliZProdOp sz` by `lpCzUnitary a b` for `a ≠ b`. -/
theorem conjStarAlgAut_lpCzUnitary_lpPauliWord [DecidableEq Λ]
    {a b : Λ} (hab : a ≠ b) (sx sz : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCzUnitary a b) (lpPauliXProdOp sx * lpPauliZProdOp sz) =
      (if a ∈ sx ∧ b ∈ sx then (-1 : ℂ) else 1) •
        (lpPauliXProdOp sx * lpPauliZProdOp (symmDiff
          (symmDiff sz (if a ∈ sx then {b} else ∅)) (if b ∈ sx then {a} else ∅))) := by
  rw [map_mul, lpCzUnitary_conj_lpPauliXProd hab sx, lpCzUnitary_comm_lpPauliZProd,
    smul_mul_assoc, mul_assoc, lpPauliZProdOp_mul, symmDiff_comm _ sz, symmDiff_assoc]

private lemma lpCxUnitary_conj_lpPauliXProd [DecidableEq Λ] {c t : Λ} (hct : c ≠ t)
    (sx : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCxUnitary c t) (lpPauliXProdOp sx) =
      lpPauliXProdOp (symmDiff sx (if c ∈ sx then {t} else ∅)) := by
  classical
  rw [conjStarAlgAut_unitary_eq_mul_of_star_eq _ (star_lpCxUnitary c t), coe_lpCxUnitary]
  ext ψ x; simp only [mul_apply_eq_comp, lpCxOp_apply, lpPauliXProdOp_apply]
  refine congrArg ψ ?_; ext j; by_cases hj : j = t
  · subst hj; by_cases hc : c ∈ sx <;> by_cases ht : j ∈ sx <;>
      simp [lpCnotBit_eval hct, hc, ht, lpFlipSet_apply, Set.mem_symmDiff, hct]
  · by_cases hc : c ∈ sx <;>
      simp [lpCnotBit_eval hct, hc, hj, lpFlipSet_apply, Set.mem_symmDiff]

private lemma lpCxUnitary_conj_lpPauliZProd [DecidableEq Λ] {c t : Λ} (hct : c ≠ t)
    (sz : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCxUnitary c t) (lpPauliZProdOp sz) =
      lpPauliZProdOp (symmDiff sz (if t ∈ sz then {c} else ∅)) := by
  rw [conjStarAlgAut_unitary_eq_mul_of_star_eq _ (star_lpCxUnitary c t), coe_lpCxUnitary]
  have hmul : lpCxOp c t * lpPauliZProdOp sz * lpCxOp c t =
      lpPauliZProdOp sz * if t ∈ sz then lpPauliZOp c else 1 := by
    ext ψ x; simp only [mul_apply_eq_comp, lpCxOp_apply, lpPauliZProdOp_apply, lpCnotBit_cnotBit]
    have hprod : (∏ q ∈ sz, (bitSpin (lpCnotBit c t x q) : ℂ)) =
        (if t ∈ sz then (bitSpin (x c) : ℂ) else 1) * ∏ q ∈ sz, (bitSpin (x q) : ℂ) := by
      rw [Finset.prod_congr rfl fun q _ ↦ show (bitSpin (lpCnotBit c t x q) : ℂ) =
          (if q = t then (bitSpin (x c) : ℂ) else 1) * bitSpin (x q) from by
          rw [lpCnotBit_eval hct]; by_cases hq : q = t <;> simp [hq, bitSpin_xor, mul_comm],
        Finset.prod_mul_distrib, Finset.prod_ite_eq']
    by_cases ht : t ∈ sz <;> simp [ht, hprod, mul_assoc]; ring
  rw [hmul]; by_cases ht : t ∈ sz <;> [simp only [ht, ↓reduceIte,
    ← lpPauliZProdOp_singleton c, lpPauliZProdOp_mul]; simp [ht, symmDiff_empty_right]]

theorem conjStarAlgAut_lpCxUnitary_lpPauliXOp_left {c t : Λ} (hct : c ≠ t) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCxUnitary c t) (lpPauliXOp c) = lpPauliXOp c * lpPauliXOp t := by
  classical (simpa [← lpPauliXProdOp_singleton, lpPauliXProdOp_mul] using
    lpCxUnitary_conj_lpPauliXProd hct {c})

theorem conjStarAlgAut_lpCxUnitary_lpPauliZOp_right {c t : Λ} (hct : c ≠ t) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCxUnitary c t) (lpPauliZOp t) = lpPauliZOp c * lpPauliZOp t := by
  classical (simpa [← lpPauliZProdOp_singleton, lpPauliZProdOp_mul, symmDiff_comm] using
    lpCxUnitary_conj_lpPauliZProd hct {t})

/-- Conjugation of `lpPauliXProdOp sx * lpPauliZProdOp sz` by `lpCxUnitary c t` for `c ≠ t`. -/
theorem conjStarAlgAut_lpCxUnitary_lpPauliWord [DecidableEq Λ]
    {c t : Λ} (hct : c ≠ t) (sx sz : Finset Λ) :
    Unitary.conjStarAlgAut ℂ (lpQubitSpace Λ →L[ℂ] lpQubitSpace Λ)
      (lpCxUnitary c t) (lpPauliXProdOp sx * lpPauliZProdOp sz) =
      lpPauliXProdOp (symmDiff sx (if c ∈ sx then {t} else ∅)) *
        lpPauliZProdOp (symmDiff sz (if t ∈ sz then {c} else ∅)) := by
  rw [map_mul, lpCxUnitary_conj_lpPauliXProd hct sx, lpCxUnitary_conj_lpPauliZProd hct sz]

/-- Uniqueness of `(sx, sz)` representation for `lpPauliXProdOp sx * lpPauliZProdOp sz`. -/
theorem lpPauliWord_inj {sx₁ sx₂ sz₁ sz₂ : Finset Λ}
    (h : lpPauliXProdOp sx₁ * lpPauliZProdOp sz₁ = lpPauliXProdOp sx₂ * lpPauliZProdOp sz₂) :
    sx₁ = sx₂ ∧ sz₁ = sz₂ := by
  classical
  have hx : sx₁ = sx₂ := by
    have h0 := DFunLike.congr_fun h (lpKet (fun _ ↦ false))
    simp only [mul_apply_eq_comp, lpPauliZProdOp_ket, bitSpin_false, Complex.ofReal_one,
      Finset.prod_const_one, one_smul, lpPauliXProdOp_ket, lpKet_inj] at h0
    ext q; have := congr_fun h0 q; by_cases h1 : q ∈ sx₁ <;> by_cases h2 : q ∈ sx₂ <;> simp_all
  refine ⟨hx, ?_⟩; subst hx
  have hz := congr_arg (lpPauliXProdOp sx₁ * ·) h
  simp only [← mul_assoc, lpPauliXProdOp_mul_self, one_mul] at hz
  ext q; let eq_q : Λ → Bool := fun j ↦ decide (j = q)
  have hsc := congr_arg (fun v : lpQubitSpace Λ ↦ v eq_q) (DFunLike.congr_fun hz (lpKet eq_q))
  simp only [lpPauliZProdOp_ket, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpKet_apply_self,
    mul_one] at hsc
  have heval (s : Finset Λ) : (∏ j ∈ s, (bitSpin (eq_q j) : ℂ)) = if q ∈ s then -1 else 1 := by
    rw [Finset.prod_congr rfl fun j _ ↦ show (bitSpin (eq_q j) : ℂ) = if j = q then -1 else 1
      from by by_cases hj : j = q <;> simp [eq_q, hj], Finset.prod_ite_eq']
  rw [heval sz₁, heval sz₂] at hsc
  by_cases h1 : q ∈ sz₁ <;> by_cases h2 : q ∈ sz₂ <;> simp [h1, h2] at hsc ⊢ <;> norm_num at hsc

end CliffordConjugationCalculus

end Papers.arxiv_2512_21436
