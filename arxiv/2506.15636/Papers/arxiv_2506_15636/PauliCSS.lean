module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Multi-Qubit Pauli Group, Quantum CSS Codes, and Degenerate Stabilizer Recovery

Section VI.A–B of Kenta Kasai, *Quantum Error Correction Exploiting Degeneracy to Approach the
Hashing Bound* (`arXiv:2506.15636`, `main.tex` lines 1713–1840):
`pauliStringOp`, `pauliStringUnit`, `pauliGroup`, `globalPhaseSubgroup`, `pauliQuotientMulEquiv`,
`cssCheckMatrix`, `cssCodeSpace`, `finrank_cssCodeSpace`, `finrank_cssCodeSpace_of_equiv`,
`css_syndrome_swapped_erratum_counterexample` (`\eqref{030159_23Jan25}` erratum),
`css_degenerate_recovery_tfae`, `cssCodeSpace_state_restoration`,
`cssCodeSpace_state_restoration_of_equiv`, `IsLogicalCSSResidual`, and `blockQubitEquiv`.
-/

public section
namespace Papers.arxiv_2506_15636
open QuantumInformation
open scoped Matrix InnerProductSpace

section CSSCheckMatrix
variable {m_X m_Z ι : Type*} (H_X : Matrix m_X ι (ZMod 2)) (H_Z : Matrix m_Z ι (ZMod 2))
/-- Block-diagonal binary parity-check matrix $\begin{pmatrix} H_X & 0 \\ 0 & H_Z \end{pmatrix}$. -/
def cssCheckMatrix : Matrix (m_X ⊕ m_Z) (ι ⊕ ι) (ZMod 2) := Matrix.fromBlocks H_X 0 0 H_Z
lemma cssCheckMatrix_def : cssCheckMatrix H_X H_Z = Matrix.fromBlocks H_X 0 0 H_Z := by rfl
@[simp, grind =] lemma cssCheckMatrix_inl_inl (i : m_X) (j : ι) :
    cssCheckMatrix H_X H_Z (Sum.inl i) (Sum.inl j) = H_X i j := by rfl
@[simp, grind =] lemma cssCheckMatrix_inl_inr (i : m_X) (j : ι) :
    cssCheckMatrix H_X H_Z (Sum.inl i) (Sum.inr j) = 0 := by rfl
@[simp, grind =] lemma cssCheckMatrix_inr_inl (i : m_Z) (j : ι) :
    cssCheckMatrix H_X H_Z (Sum.inr i) (Sum.inl j) = 0 := by rfl
@[simp, grind =] lemma cssCheckMatrix_inr_inr (i : m_Z) (j : ι) :
    cssCheckMatrix H_X H_Z (Sum.inr i) (Sum.inr j) = H_Z i j := by rfl
/-- Transpose of `cssCheckMatrix` distributes into the transposed diagonal blocks. -/
@[simp] lemma cssCheckMatrix_transpose :
    (cssCheckMatrix H_X H_Z)ᵀ = Matrix.fromBlocks H_Xᵀ 0 0 H_Zᵀ := by ext (_ | _) (_ | _) <;> rfl
end CSSCheckMatrix
private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod4_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
private lemma zmod2_pi_add_self {ι : Type*} (u : ι → ZMod 2) : u + u = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (u i)
private lemma zmod2_pi_add_eq_zero {ι : Type*} {u v : ι → ZMod 2} : u + v = 0 ↔ u = v :=
  ⟨fun h ↦ funext fun i ↦ CharTwo.add_eq_zero.mp (congr_fun h i), fun h ↦ h ▸ zmod2_pi_add_self u⟩
private lemma zmod2_pi_add_cancel_left {ι : Type*} (u v : ι → ZMod 2) : u + (u + v) = v :=
  funext fun i ↦ CharTwo.add_cancel_left (u i) (v i)
private def zmod2SubmoduleOfAdd {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (P : M → Prop)
    (h0 : P 0) (hadd : ∀ {a b}, P a → P b → P (a + b)) : Submodule (ZMod 2) M :=
  ⟨⟨⟨{v | P v}, fun ha hb ↦ hadd ha hb⟩, h0⟩,
    fun r {_} hv ↦ by rcases zmod2_cases r with rfl | rfl <;> simp [h0, hv]⟩
private def twoMulZMod4 : ZMod 2 →+ ZMod 4 :=
  ⟨⟨fun a ↦ if a = 0 then 0 else 2, rfl⟩, fun a b ↦ by fin_cases a <;> fin_cases b <;> decide⟩
private lemma twoMulZMod4_injective : Function.Injective twoMulZMod4 := by decide
private lemma pow_I_zmod4_add (k₁ k₂ : ZMod 4) :
    (Complex.I : ℂ) ^ (k₁ + k₂).val = (Complex.I : ℂ) ^ k₁.val * (Complex.I : ℂ) ^ k₂.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (k₁.val + k₂.val) 4, pow_add, pow_mul]
  norm_num
private lemma star_pow_I_zmod4 (k : ZMod 4) :
    star ((Complex.I : ℂ) ^ k.val) = (Complex.I : ℂ) ^ (-k).val := by
  rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
    [change star ((Complex.I : ℂ) ^ 0) = _ ^ 0; change star ((Complex.I : ℂ) ^ 1) = _ ^ 3;
     change star ((Complex.I : ℂ) ^ 2) = _ ^ 2; change star ((Complex.I : ℂ) ^ 3) = _ ^ 1] <;>
    norm_num [pow_succ]
private lemma pow_I_twoMulZMod4 (a : ZMod 2) :
    (Complex.I : ℂ) ^ (twoMulZMod4 a).val = if a = 0 then (1 : ℂ) else -1 := by
  rcases zmod2_cases a with rfl | rfl <;>
    [change (Complex.I : ℂ) ^ 0 = _; change (Complex.I : ℂ) ^ 2 = _] <;> simp
private lemma list_prod_mul_eq_prod_mul {α R : Type*} [Ring R] (l : List α) (f g : α → R)
    (hcomm : l.Pairwise fun i j ↦ Commute (g i) (f j)) :
    (l.map f).prod * (l.map g).prod = (l.map fun a ↦ f a * g a).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.pairwise_cons] at hcomm
    have hcp : Commute (g a) (tl.map f).prod := Commute.list_prod_right _ _ fun _ hx ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx; exact hcomm.1 j hj
    simp only [List.map_cons, List.prod_cons]; rw [mul_assoc (f a), ← mul_assoc (tl.map f).prod,
      hcp.symm.eq, mul_assoc (g a), ← ih hcomm.2, mul_assoc]
variable {n : ℕ}
/-- Coordinatewise conversion from an $n$-bit string `Fin n → Bool` to `Fin n → ZMod 2`. -/
def bitstringToZMod2 (b : Fin n → Bool) : Fin n → ZMod 2 := fun j ↦ if b j then 1 else 0
lemma bitstringToZMod2_def (b : Fin n → Bool) :
    bitstringToZMod2 b = fun j ↦ if b j then 1 else 0 := by rfl
@[simp, grind =] lemma bitstringToZMod2_apply (b : Fin n → Bool) (j : Fin n) :
    bitstringToZMod2 b j = if b j then 1 else 0 := by rfl
private def bitstringEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  ⟨bitstringToZMod2, fun v j ↦ decide (v j = 1), fun b ↦ by ext j; cases h : b j <;> simp [h],
    fun v ↦ by ext j; rcases zmod2_cases (v j) with h | h <;> simp [h]⟩
private lemma bitstringToZMod2_symm (v : Fin n → ZMod 2) :
    bitstringToZMod2 ((bitstringEquiv n).symm v) = v := (bitstringEquiv n).apply_symm_apply v
/-- Coordinatewise bit shift on `Fin n → Bool` by $x : \mathrm{Fin}\,n \to \mathrm{ZMod}\,2$. -/
def bitstringShift (x : Fin n → ZMod 2) (b : Fin n → Bool) : Fin n → Bool :=
  fun j ↦ if x j = 1 then !b j else b j
lemma bitstringShift_def (x : Fin n → ZMod 2) (b : Fin n → Bool) :
    bitstringShift x b = fun j ↦ if x j = 1 then !b j else b j := by rfl
@[simp, grind =] lemma bitstringShift_apply (x : Fin n → ZMod 2) (b : Fin n → Bool) (j : Fin n) :
    bitstringShift x b j = if x j = 1 then !b j else b j := by rfl
@[simp] lemma bitstringShift_zero (b : Fin n → Bool) : bitstringShift 0 b = b := by ext j; simp
lemma bitstringShift_add (x₁ x₂ : Fin n → ZMod 2) (b : Fin n → Bool) :
    bitstringShift (x₁ + x₂) b = bitstringShift x₁ (bitstringShift x₂ b) := funext fun j ↦ by
  cases b j <;> rcases zmod2_cases (x₁ j) with h1 | h1 <;>
    rcases zmod2_cases (x₂ j) with h2 | h2 <;> simp [h1, h2]
@[simp] lemma bitstringShift_self (x : Fin n → ZMod 2) (b : Fin n → Bool) :
    bitstringShift x (bitstringShift x b) = b := by
  rw [← bitstringShift_add, zmod2_pi_add_self, bitstringShift_zero]
@[simp] lemma bitstringToZMod2_bitstringShift (x : Fin n → ZMod 2) (b : Fin n → Bool) :
    bitstringToZMod2 (bitstringShift x b) = x + bitstringToZMod2 b := funext fun j ↦ by
  cases hbj : b j <;> rcases zmod2_cases (x j) with hx | hx <;>
    simp [hbj, hx, show (1 : ZMod 2) + 1 = 0 from rfl]
/-- The $n$-qubit Pauli string operator $i^k \bigotimes_{j=0}^{n-1} X_j^{x_j} Z_j^{z_j}$. -/
noncomputable def pauliStringOp (k : ZMod 4) (x z : Fin n → ZMod 2) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  ⟨⟨fun ψ ↦ WithLp.toLp 2 fun b ↦ (Complex.I : ℂ) ^ k.val *
      (if z ⬝ᵥ (x + bitstringToZMod2 b) = 0 then (1 : ℂ) else -1) * ψ.ofLp (bitstringShift x b),
    fun _ _ ↦ by ext; simp [mul_add]⟩, fun _ _ ↦ by ext; simp [mul_left_comm]⟩
@[simp, grind =] lemma pauliStringOp_apply (k : ZMod 4) (x z : Fin n → ZMod 2) (ψ : QubitSpace n)
    (b : Fin n → Bool) : (pauliStringOp k x z ψ).ofLp b = (Complex.I : ℂ) ^ k.val *
      (if z ⬝ᵥ (x + bitstringToZMod2 b) = 0 then (1 : ℂ) else -1) *
      ψ.ofLp (bitstringShift x b) := by rfl
@[simp] lemma pauliStringOp_zero : pauliStringOp 0 (0 : Fin n → ZMod 2) 0 = 1 := by ext ψ b; simp
lemma pauliStringOp_def (k : ZMod 4) (x z : Fin n → ZMod 2) :
    pauliStringOp k x z = ((Complex.I : ℂ) ^ k.val) • pauliStringOp 0 x z := by ext ψ b; simp
private lemma twoMulZMod4_dotProduct (u v : Fin n → ZMod 2) :
    twoMulZMod4 (u ⬝ᵥ v) = 2 * ∑ j : Fin n, if u j = 1 ∧ v j = 1 then (1 : ZMod 4) else 0 := by
  change twoMulZMod4 (∑ j : Fin n, u j * v j) = _; rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rcases zmod2_cases (u j) with hu | hu <;> rcases zmod2_cases (v j) with hv | hv <;>
      rw [hu, hv] <;> decide
/-- Exact multiplication law of $n$-qubit Pauli string operators on `QubitSpace n`. -/
theorem pauliStringOp_mul (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → ZMod 2) :
    pauliStringOp k₁ x₁ z₁ * pauliStringOp k₂ x₂ z₂ =
      pauliStringOp (k₁ + k₂ + 2 * (∑ j : Fin n, if z₁ j = 1 ∧ x₂ j = 1 then 1 else 0))
        (x₁ + x₂) (z₁ + z₂) := by
  rw [← twoMulZMod4_dotProduct]; ext ψ b
  rw [mul_apply_eq_comp, pauliStringOp_apply, pauliStringOp_apply, pauliStringOp_apply,
    bitstringToZMod2_bitstringShift, ← bitstringShift_add, ← add_assoc x₂ x₁, add_comm x₂ x₁,
    pow_I_zmod4_add, pow_I_zmod4_add, pow_I_twoMulZMod4, show (z₁ + z₂) ⬝ᵥ
      (x₁ + x₂ + bitstringToZMod2 b) = z₁ ⬝ᵥ x₂ + (z₁ ⬝ᵥ (x₁ + bitstringToZMod2 b) +
        z₂ ⬝ᵥ (x₁ + x₂ + bitstringToZMod2 b)) by simp only [add_dotProduct, dotProduct_add]; abel]
  rcases zmod2_cases (z₁ ⬝ᵥ x₂) with ha | ha <;>
    rcases zmod2_cases (z₁ ⬝ᵥ (x₁ + bitstringToZMod2 b)) with hb1 | hb1 <;>
    rcases zmod2_cases (z₂ ⬝ᵥ (x₁ + x₂ + bitstringToZMod2 b)) with hb2 | hb2 <;>
    simp [ha, hb1, hb2, show (1 : ZMod 2) + 1 = 0 from rfl] <;> ring
private lemma prod_finRange_pauli (F : (Fin n → ZMod 2) → QubitSpace n →ₗ[ℂ] QubitSpace n)
    (G : Fin n → QubitSpace n →ₗ[ℂ] QubitSpace n) (h0 : F 0 = 1)
    (hmul : ∀ a b, F (a + b) = F a * F b) (h1 : ∀ j, F (Pi.single j 1) = G j) (v : Fin n → ZMod 2) :
    ((List.finRange n).map fun j ↦ if v j = 1 then G j else 1).prod = F v := by
  have hhom (l : List (Fin n)) : (l.map fun j ↦ F (if v j = 1 then Pi.single j 1 else 0)).prod =
      F (l.map fun j ↦ if v j = 1 then Pi.single j (1 : ZMod 2) else 0).sum := by
    induction l with | nil => simp [h0] | cons _ _ ih => simp [hmul, ih]
  rw [List.map_congr_left (g := fun j ↦ F (if v j = 1 then Pi.single j 1 else 0))
    (fun _ _ ↦ by split_ifs <;> simp [h1, h0]), hhom]; congr 1; ext i
  rw [← Fin.sum_univ_def, Finset.sum_apply, Finset.sum_eq_single i
    (fun _ _ hji ↦ by split_ifs <;> simp [Ne.symm hji]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  rcases zmod2_cases (v i) with hvi | hvi <;> simp [hvi]
/-- Factored sitewise product identity for `pauliStringOp` in terms of `pauliXOp` and `pauliZOp`. -/
theorem pauliStringOp_eq_list_prod_mul (k : ZMod 4) (x z : Fin n → ZMod 2) :
    pauliStringOp k x z = ((Complex.I : ℂ) ^ k.val) •
      (((List.finRange n).map fun j ↦ if x j = 1 then pauliXOp j else 1).prod *
        ((List.finRange n).map fun j ↦ if z j = 1 then pauliZOp j else 1).prod) := by
  rw [prod_finRange_pauli (fun u ↦ pauliStringOp 0 u 0) pauliXOp pauliStringOp_zero
    (fun a b ↦ by simpa using (pauliStringOp_mul 0 0 a 0 b 0).symm) (fun j ↦ by
      ext ψ b; simp only [pauliStringOp_apply, pauliXOp_apply, ZMod.val_zero, pow_zero,
        zero_dotProduct, ↓reduceIte, one_mul]; exact congr_arg ψ.ofLp (funext fun i ↦ by
        rw [bitstringShift_apply, bitFlip_eval]; by_cases hij : i = j <;> [subst hij; skip] <;>
          simp_all)),
    prod_finRange_pauli (fun u ↦ pauliStringOp 0 0 u) pauliZOp pauliStringOp_zero
      (fun a b ↦ by simpa using (pauliStringOp_mul 0 0 0 a 0 b).symm) (fun j ↦ by
        ext ψ b; rw [pauliStringOp_apply, pauliZOp_apply]; cases hbj : b j <;>
          simp [single_dotProduct, hbj]), pauliStringOp_mul, pauliStringOp_def]; simp
/-- Sitewise product representation $E = i^k \prod_{j=0}^{n-1} X_j^{x_j} Z_j^{z_j}$. -/
theorem pauliStringOp_eq_sitewise_list_prod (k : ZMod 4) (x z : Fin n → ZMod 2) :
    pauliStringOp k x z = ((Complex.I : ℂ) ^ k.val) • ((List.finRange n).map fun j ↦
      (if x j = 1 then pauliXOp j else 1) * (if z j = 1 then pauliZOp j else 1)).prod := by
  rw [pauliStringOp_eq_list_prod_mul, list_prod_mul_eq_prod_mul]
  refine (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ hij ↦ ?_
  split_ifs
  · rw [commute_iff_eq]; exact sub_eq_zero.mp
      (commutatorOp_eq_mul_sub_mul (pauliZOp i) (pauliXOp j) ▸
        commutatorOp_pauliZOp_pauliXOp_of_ne hij)
  all_goals simp [Commute.one_left, Commute.one_right]
/-- Adjoint formula for $n$-qubit Pauli string operators on `QubitSpace n`. -/
theorem pauliStringOp_adjoint (k : ZMod 4) (x z : Fin n → ZMod 2) : (pauliStringOp k x z).adjoint =
    pauliStringOp (-k + 2 * (∑ j : Fin n, if x j = 1 ∧ z j = 1 then 1 else 0)) x z := by
  have hsX : (pauliStringOp 0 x 0).IsSymmetric := fun ψ φ ↦ by
    simp only [PiLp.inner_apply, pauliStringOp_apply, ZMod.val_zero, pow_zero, zero_dotProduct,
      ↓reduceIte, mul_one, RCLike.inner_apply]
    exact Finset.sum_equiv ⟨bitstringShift x, bitstringShift x, bitstringShift_self x,
      bitstringShift_self x⟩ (fun _ ↦ by simp) fun _ _ ↦ by simp
  have hsZ : (pauliStringOp 0 0 z).IsSymmetric := fun ψ φ ↦ by
    simp only [PiLp.inner_apply, pauliStringOp_apply, ZMod.val_zero, pow_zero, one_mul, zero_add,
      bitstringShift_zero, RCLike.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hadj : (pauliStringOp 0 x 0 * pauliStringOp 0 0 z).adjoint =
      (pauliStringOp 0 0 z).adjoint * (pauliStringOp 0 x 0).adjoint := LinearMap.adjoint_comp _ _
  have hfac : pauliStringOp k x z = ((Complex.I : ℂ) ^ k.val) •
      (pauliStringOp 0 x 0 * pauliStringOp 0 0 z) := by
    rw [pauliStringOp_mul, pauliStringOp_def]; simp
  rw [hfac, map_smulₛₗ, starRingEnd_apply, hadj, star_pow_I_zmod4, hsZ.adjoint_eq, hsX.adjoint_eq,
    ← smul_mul_assoc, ← pauliStringOp_def, pauliStringOp_mul,
    Finset.sum_congr rfl (g := fun j ↦ if x j = 1 ∧ z j = 1 then (1 : ZMod 4) else 0)
      fun _ _ ↦ by simp [and_comm]]; simp
/-- Left-unitarity of `pauliStringOp`: $E^\dagger E = I$. -/
@[simp] theorem pauliStringOp_adjoint_mul_self (k : ZMod 4) (x z : Fin n → ZMod 2) :
    (pauliStringOp k x z).adjoint * pauliStringOp k x z = 1 := by
  have hs : (∑ j : Fin n, if z j = 1 ∧ x j = 1 then (1 : ZMod 4) else 0) =
      ∑ j : Fin n, if x j = 1 ∧ z j = 1 then 1 else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by simp only [and_comm]
  rw [pauliStringOp_adjoint, pauliStringOp_mul, zmod2_pi_add_self, zmod2_pi_add_self, hs,
    show ∀ s : ZMod 4, -k + 2 * s + k + 2 * s = 0 from fun s ↦
      (by ring : -k + 2 * s + k + 2 * s = (4 : ZMod 4) * s).trans (zero_mul s), pauliStringOp_zero]
/-- Right-unitarity of `pauliStringOp`: $E E^\dagger = I$. -/
@[simp] theorem pauliStringOp_mul_adjoint_self (k : ZMod 4) (x z : Fin n → ZMod 2) :
    pauliStringOp k x z * (pauliStringOp k x z).adjoint = 1 := by
  conv_lhs => arg 1; rw [← LinearMap.adjoint_adjoint (pauliStringOp k x z)]
  rw [pauliStringOp_adjoint]; exact pauliStringOp_adjoint_mul_self _ _ _
/-- Every $n$-qubit Pauli string operator preserves the $\ell^2$ norm on `QubitSpace n`. -/
@[simp] lemma norm_pauliStringOp (k : ZMod 4) (x z : Fin n → ZMod 2) (ψ : QubitSpace n) :
    ‖pauliStringOp k x z ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← LinearMap.adjoint_inner_right, ← mul_apply_eq_comp,
    pauliStringOp_adjoint_mul_self]; exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) ψ).symm
private lemma pauliStringOp_eq_one_iff {k : ZMod 4} {x z : Fin n → ZMod 2} :
    pauliStringOp k x z = 1 ↔ k = 0 ∧ x = 0 ∧ z = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hk, hx, hz⟩ ↦ by subst hk hx hz; exact pauliStringOp_zero⟩
  have hev (b₀ b₁ : Fin n → Bool) : (pauliStringOp k x z (ket b₀)).ofLp b₁ = (ket b₀).ofLp b₁ :=
    congr_arg (fun T : QubitSpace n →ₗ[ℂ] QubitSpace n ↦ (T _).ofLp _) h
  have hz0 : bitstringToZMod2 (fun _ : Fin n ↦ false) = 0 := by ext; simp
  have h00 := hev (fun _ ↦ false) (fun _ ↦ false)
  rw [pauliStringOp_apply, ket_apply, ket_apply] at h00; simp only [↓reduceIte] at h00
  obtain rfl : x = 0 := by
    by_contra hne; simp [show bitstringShift x (fun _ ↦ false) ≠ fun _ ↦ false from fun heq ↦
      hne (by simpa [hz0] using congr_arg bitstringToZMod2 heq)] at h00
  simp only [bitstringShift_zero, hz0, add_zero, dotProduct_zero, ↓reduceIte, mul_one] at h00
  obtain rfl : k = 0 := by
    fin_cases k <;> [rfl; skip; skip; skip] <;>
      exfalso <;> norm_num [ZMod.val, pow_succ, Complex.ext_iff] at h00
  refine ⟨rfl, rfl, funext fun j ↦ ?_⟩
  have hj := hev ((bitstringEquiv n).symm (Pi.single j 1)) ((bitstringEquiv n).symm (Pi.single j 1))
  rw [pauliStringOp_apply, bitstringShift_zero, ket_apply, zero_add, bitstringToZMod2_symm,
    dotProduct_single] at hj
  rcases zmod2_cases (z j) with hz | hz <;> simp [hz] at hj ⊢; norm_num at hj
/-- Injectivity of the parameterization $(k, x, z) \mapsto \mathrm{pauliStringOp}\,k\,x\,z$. -/
theorem pauliStringOp_inj {k₁ k₂ : ZMod 4} {x₁ z₁ x₂ z₂ : Fin n → ZMod 2} :
    pauliStringOp k₁ x₁ z₁ = pauliStringOp k₂ x₂ z₂ ↔ k₁ = k₂ ∧ x₁ = x₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hk, hx, hz⟩ ↦ by rw [hk, hx, hz]⟩
  have hmul : (pauliStringOp k₂ x₂ z₂).adjoint * pauliStringOp k₁ x₁ z₁ = 1 := by
    rw [h, pauliStringOp_adjoint_mul_self]
  rw [pauliStringOp_adjoint, pauliStringOp_mul, pauliStringOp_eq_one_iff] at hmul
  obtain ⟨rfl, rfl⟩ : x₁ = x₂ ∧ z₁ = z₂ :=
    ⟨(zmod2_pi_add_eq_zero.mp hmul.2.1).symm, (zmod2_pi_add_eq_zero.mp hmul.2.2).symm⟩
  have hself := pauliStringOp_adjoint_mul_self k₂ x₁ z₁
  rw [pauliStringOp_adjoint, pauliStringOp_mul, pauliStringOp_eq_one_iff] at hself
  exact ⟨by linear_combination hmul.1 - hself.1, rfl, rfl⟩
/-- Symplectic commutation criterion: $x_1 \cdot z_2 + z_1 \cdot x_2 = 0$. -/
theorem commute_pauliStringOp_iff (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → ZMod 2) :
    Commute (pauliStringOp k₁ x₁ z₁) (pauliStringOp k₂ x₂ z₂) ↔ x₁ ⬝ᵥ z₂ + z₁ ⬝ᵥ x₂ = 0 := by
  rw [commute_iff_eq, pauliStringOp_mul, pauliStringOp_mul, ← twoMulZMod4_dotProduct,
    ← twoMulZMod4_dotProduct, pauliStringOp_inj, add_comm k₂ k₁, add_comm x₂ x₁, add_comm z₂ z₁]
  simp only [and_true, add_right_inj, twoMulZMod4_injective.eq_iff, dotProduct_comm z₂ x₁]
  rw [eq_comm, ← CharTwo.add_eq_zero]
/-- `pauliStringOp k x z` bundled as an invertible unit in `(QubitSpace n →ₗ[ℂ] QubitSpace n)ˣ`. -/
noncomputable def pauliStringUnit (k : ZMod 4) (x z : Fin n → ZMod 2) :
    (QubitSpace n →ₗ[ℂ] QubitSpace n)ˣ :=
  ⟨pauliStringOp k x z, (pauliStringOp k x z).adjoint, pauliStringOp_mul_adjoint_self k x z,
    pauliStringOp_adjoint_mul_self k x z⟩
lemma pauliStringUnit_def (k : ZMod 4) (x z : Fin n → ZMod 2) :
    (pauliStringUnit k x z : QubitSpace n →ₗ[ℂ] QubitSpace n) = pauliStringOp k x z := by rfl
@[simp, grind =] lemma val_pauliStringUnit (k : ZMod 4) (x z : Fin n → ZMod 2) :
    (pauliStringUnit k x z).val = pauliStringOp k x z := by rfl
@[simp] lemma val_inv_pauliStringUnit (k : ZMod 4) (x z : Fin n → ZMod 2) :
    ((pauliStringUnit k x z)⁻¹).val = (pauliStringOp k x z).adjoint := by rfl
@[simp] lemma pauliStringUnit_zero : pauliStringUnit 0 (0 : Fin n → ZMod 2) 0 = 1 := by ext; simp
/-- Multiplication law for `pauliStringUnit` in `(QubitSpace n →ₗ[ℂ] QubitSpace n)ˣ`. -/
theorem pauliStringUnit_mul (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → ZMod 2) :
    pauliStringUnit k₁ x₁ z₁ * pauliStringUnit k₂ x₂ z₂ =
      pauliStringUnit (k₁ + k₂ + 2 * (∑ j : Fin n, if z₁ j = 1 ∧ x₂ j = 1 then 1 else 0))
        (x₁ + x₂) (z₁ + z₂) := by ext1; exact pauliStringOp_mul k₁ k₂ x₁ z₁ x₂ z₂
/-- Inverse formula for `pauliStringUnit` in `(QubitSpace n →ₗ[ℂ] QubitSpace n)ˣ`. -/
theorem pauliStringUnit_inv (k : ZMod 4) (x z : Fin n → ZMod 2) : (pauliStringUnit k x z)⁻¹ =
    pauliStringUnit (-k + 2 * (∑ j : Fin n, if x j = 1 ∧ z j = 1 then 1 else 0)) x z := by
  ext1; exact pauliStringOp_adjoint k x z
@[simp] theorem pauliStringUnit_inj {k₁ k₂ : ZMod 4} {x₁ z₁ x₂ z₂ : Fin n → ZMod 2} :
    pauliStringUnit k₁ x₁ z₁ = pauliStringUnit k₂ x₂ z₂ ↔ k₁ = k₂ ∧ x₁ = x₂ ∧ z₁ = z₂ := by
  rw [Units.ext_iff, val_pauliStringUnit, val_pauliStringUnit, pauliStringOp_inj]
/-- The $n$-qubit Pauli group $\mathcal{P}_n$ on `QubitSpace n`. -/
def pauliGroup (n : ℕ) : Subgroup (QubitSpace n →ₗ[ℂ] QubitSpace n)ˣ :=
  { carrier := {u | ∃ (k : ZMod 4) (x z : Fin n → ZMod 2), pauliStringUnit k x z = u}
    one_mem' := ⟨0, 0, 0, pauliStringUnit_zero⟩
    mul_mem' := fun ⟨k₁, x₁, z₁, hk₁⟩ ⟨k₂, x₂, z₂, hk₂⟩ ↦
      hk₁ ▸ hk₂ ▸ ⟨_, _, _, (pauliStringUnit_mul k₁ k₂ x₁ z₁ x₂ z₂).symm⟩
    inv_mem' := fun ⟨k, x, z, hk⟩ ↦ hk ▸ ⟨_, _, _, (pauliStringUnit_inv k x z).symm⟩ }
@[simp, grind =] lemma mem_pauliGroup_iff {u : (QubitSpace n →ₗ[ℂ] QubitSpace n)ˣ} :
    u ∈ pauliGroup n ↔ ∃ (k : ZMod 4) (x z : Fin n → ZMod 2), pauliStringUnit k x z = u := by rfl
lemma pauliStringUnit_mem_pauliGroup (k : ZMod 4) (x z : Fin n → ZMod 2) :
    pauliStringUnit k x z ∈ pauliGroup n := ⟨k, x, z, rfl⟩
/-- Canonical bijection from `ZMod 4 × (Fin n → ZMod 2) × (Fin n → ZMod 2)` onto `pauliGroup n`. -/
noncomputable def pauliGroupEquiv (n : ℕ) :
    ZMod 4 × (Fin n → ZMod 2) × (Fin n → ZMod 2) ≃ pauliGroup n :=
  Equiv.ofBijective (fun ⟨k, x, z⟩ ↦ ⟨pauliStringUnit k x z, pauliStringUnit_mem_pauliGroup k x z⟩)
    ⟨fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
      obtain ⟨rfl, rfl, rfl⟩ := pauliStringUnit_inj.mp (Subtype.ext_iff.mp h); rfl,
      fun ⟨_, k, x, z, rfl⟩ ↦ ⟨⟨k, x, z⟩, rfl⟩⟩
@[simp, grind =] lemma coe_pauliGroupEquiv_apply (k : ZMod 4) (x z : Fin n → ZMod 2) :
    ((pauliGroupEquiv n ⟨k, x, z⟩ : pauliGroup n) : (QubitSpace n →ₗ[ℂ] QubitSpace n)ˣ) =
      pauliStringUnit k x z := by rfl
@[simp] lemma pauliGroupEquiv_symm_mk (k : ZMod 4) (x z : Fin n → ZMod 2) :
    (pauliGroupEquiv n).symm ⟨pauliStringUnit k x z, pauliStringUnit_mem_pauliGroup k x z⟩ =
      ⟨k, x, z⟩ := (pauliGroupEquiv n).symm_apply_apply ⟨k, x, z⟩
/-- Surjective symplectic projection homomorphism forgetting the global phase $i^k$. -/
noncomputable def pauliSymplecticHom (n : ℕ) :
    pauliGroup n →* Multiplicative ((Fin n → ZMod 2) × (Fin n → ZMod 2)) where
  toFun g := Multiplicative.ofAdd ((pauliGroupEquiv n).symm g).2
  map_one' := by
    rw [show (1 : pauliGroup n) = ⟨pauliStringUnit 0 0 0, pauliStringUnit_mem_pauliGroup 0 0 0⟩ by
      ext; simp, pauliGroupEquiv_symm_mk]; rfl
  map_mul' g₁ g₂ := by
    obtain ⟨⟨k₁, x₁, z₁⟩, rfl⟩ := (pauliGroupEquiv n).surjective g₁
    obtain ⟨⟨k₂, x₂, z₂⟩, rfl⟩ := (pauliGroupEquiv n).surjective g₂
    rw [show pauliGroupEquiv n ⟨k₁, x₁, z₁⟩ * pauliGroupEquiv n ⟨k₂, x₂, z₂⟩ = pauliGroupEquiv n
      ⟨_, x₁ + x₂, z₁ + z₂⟩ by ext1; exact pauliStringUnit_mul k₁ k₂ x₁ z₁ x₂ z₂,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← ofAdd_add]; rfl
@[simp, grind =] lemma pauliSymplecticHom_apply (k : ZMod 4) (x z : Fin n → ZMod 2) :
    pauliSymplecticHom n ⟨pauliStringUnit k x z, pauliStringUnit_mem_pauliGroup k x z⟩ =
      Multiplicative.ofAdd (x, z) := by
  change Multiplicative.ofAdd ((pauliGroupEquiv n).symm _).2 = _; rw [pauliGroupEquiv_symm_mk]
lemma pauliSymplecticHom_surjective (n : ℕ) : Function.Surjective (pauliSymplecticHom n) := fun y ↦
  ⟨⟨pauliStringUnit 0 (Multiplicative.toAdd y).1 (Multiplicative.toAdd y).2,
    pauliStringUnit_mem_pauliGroup _ _ _⟩, by simp⟩
/-- Normal global-phase subgroup $\{\pm I, \pm i I\} \le \mathcal{P}_n$. -/
noncomputable def globalPhaseSubgroup (n : ℕ) : Subgroup (pauliGroup n) :=
  (pauliSymplecticHom n).ker
lemma globalPhaseSubgroup_def (n : ℕ) : globalPhaseSubgroup n = (pauliSymplecticHom n).ker := by rfl
/-- The global-phase subgroup $\{\pm I, \pm i I\}$ is normal in `pauliGroup n`. -/
instance instNormalGlobalPhaseSubgroup (n : ℕ) : Subgroup.Normal (globalPhaseSubgroup n) := by
  rw [globalPhaseSubgroup_def]; infer_instance
/-- Membership in `globalPhaseSubgroup n` characterizes pure-phase Pauli units `(x, z) = (0, 0)`. -/
@[simp, grind =] theorem mem_globalPhaseSubgroup_iff {g : pauliGroup n} :
    g ∈ globalPhaseSubgroup n ↔
      ∃ k : ZMod 4, (g : (QubitSpace n →ₗ[ℂ] QubitSpace n)ˣ) = pauliStringUnit k 0 0 := by
  obtain ⟨⟨k, x, z⟩, rfl⟩ := (pauliGroupEquiv n).surjective g
  rw [globalPhaseSubgroup_def, MonoidHom.mem_ker, show pauliGroupEquiv n ⟨k, x, z⟩ =
    ⟨pauliStringUnit k x z, pauliStringUnit_mem_pauliGroup k x z⟩ from rfl,
    pauliSymplecticHom_apply, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
  exact ⟨fun h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨k, rfl⟩,
    fun ⟨_, hk'⟩ ↦ by simp only [pauliStringUnit_inj] at hk'; exact Prod.ext hk'.2.1 hk'.2.2⟩
/-- Canonical group isomorphism $\mathcal{P}_n / \{\pm I, \pm i I\} \simeq^* \mathbb{F}_2^{2n}$. -/
noncomputable def pauliQuotientMulEquiv (n : ℕ) : (pauliGroup n ⧸ globalPhaseSubgroup n) ≃*
    Multiplicative ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  (QuotientGroup.quotientMulEquivOfEq (globalPhaseSubgroup_def n)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (pauliSymplecticHom_surjective n))
lemma pauliQuotientMulEquiv_def (n : ℕ) : pauliQuotientMulEquiv n =
    (QuotientGroup.quotientMulEquivOfEq (globalPhaseSubgroup_def n)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (pauliSymplecticHom_surjective n)) := by rfl
@[simp, grind =] lemma pauliQuotientMulEquiv_mk (k : ZMod 4) (x z : Fin n → ZMod 2) :
    pauliQuotientMulEquiv n
      (QuotientGroup.mk ⟨pauliStringUnit k x z, pauliStringUnit_mem_pauliGroup k x z⟩) =
      Multiplicative.ofAdd (x, z) := by
  rw [pauliQuotientMulEquiv_def, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  exact (QuotientGroup.kerLift_mk (pauliSymplecticHom n) _).trans (pauliSymplecticHom_apply k x z)
@[simp] lemma pauliQuotientMulEquiv_symm_ofAdd (x z : Fin n → ZMod 2) :
    (pauliQuotientMulEquiv n).symm (Multiplicative.ofAdd (x, z)) =
      QuotientGroup.mk ⟨pauliStringUnit 0 x z, pauliStringUnit_mem_pauliGroup 0 x z⟩ :=
  (pauliQuotientMulEquiv n).injective (by simp)
variable {n : ℕ} {m_X m_Z : Type*}
/-- Orthogonality $H_X H_Z^{\mathsf{T}} = 0$ iff $C_Z^\perp \le C_X \land C_X^\perp \le C_Z$. -/
theorem css_mul_transpose_eq_zero_iff_euclideanDual_le {ι : Type*} [Fintype ι] [Finite m_X]
    [Finite m_Z] (H_X : Matrix m_X ι (ZMod 2)) (H_Z : Matrix m_Z ι (ZMod 2)) : H_X * H_Zᵀ = 0 ↔
      H_Z.checkedBy.euclideanDual ≤ H_X.checkedBy ∧ H_X.checkedBy.euclideanDual ≤ H_Z.checkedBy :=
  by
    cases nonempty_fintype m_X; cases nonempty_fintype m_Z
    rw [Matrix.checkedBy_eq_euclideanDual_generatedBy H_Z, Submodule.euclideanDual_euclideanDual,
      Matrix.checkedBy_eq_euclideanDual_generatedBy H_X, Submodule.euclideanDual_euclideanDual,
      ← Matrix.checkedBy_eq_euclideanDual_generatedBy H_X, Matrix.generatedBy_le_checkedBy_iff,
      ← Matrix.checkedBy_eq_euclideanDual_generatedBy H_Z, Matrix.generatedBy_le_checkedBy_iff]
    exact ⟨fun h ↦ ⟨h, by rw [← Matrix.transpose_inj, Matrix.transpose_mul,
      Matrix.transpose_transpose, h, Matrix.transpose_zero]⟩, And.left⟩
/-- Pairwise commutativity of all CSS stabilizer generators holds iff $H_X H_Z^{\mathsf{T}} = 0$. -/
theorem css_stabilizerGenerators_pairwise_commute_iff (H_X : Matrix m_X (Fin n) (ZMod 2))
    (H_Z : Matrix m_Z (Fin n) (ZMod 2)) : ({pauliStringOp 0 (H_X i) 0 | i : m_X} ∪
      {pauliStringOp 0 0 (H_Z j) | j : m_Z}).Pairwise Commute ↔ H_X * H_Zᵀ = 0 := by
  refine ⟨fun hpair ↦ Matrix.ext fun i j ↦ ?_, fun horth ↦ ?_⟩
  · have hc : Commute (pauliStringOp 0 (H_X i) 0) (pauliStringOp 0 0 (H_Z j)) := by
      by_cases h : pauliStringOp 0 (H_X i) 0 = pauliStringOp 0 0 (H_Z j)
      · exact h ▸ Commute.refl _
      · exact hpair (Or.inl ⟨i, rfl⟩) (Or.inr ⟨j, rfl⟩) h
    simpa [commute_pauliStringOp_iff, Matrix.mul_apply, dotProduct] using hc
  · rintro _ (⟨i₁, rfl⟩ | ⟨j₁, rfl⟩) _ (⟨i₂, rfl⟩ | ⟨j₂, rfl⟩) _ <;> rw [commute_pauliStringOp_iff]
    · simp
    · simpa [Matrix.mul_apply, dotProduct] using congr_fun (congr_fun horth i₁) j₂
    · rw [dotProduct_zero, zero_add, dotProduct_comm]
      simpa [Matrix.mul_apply, dotProduct] using congr_fun (congr_fun horth i₂) j₁
    · simp
/-- Hilbert-space CSS stabilizer code subspace inside `QubitSpace n`. -/
noncomputable def cssCodeSpace (H_X : Matrix m_X (Fin n) (ZMod 2))
    (H_Z : Matrix m_Z (Fin n) (ZMod 2)) : Submodule ℂ (QubitSpace n) where
  carrier := {ψ | (∀ i, pauliStringOp 0 (H_X i) 0 ψ = ψ) ∧ ∀ j, pauliStringOp 0 0 (H_Z j) ψ = ψ}
  add_mem' hψ hφ := ⟨fun i ↦ by rw [map_add, hψ.1 i, hφ.1 i],
    fun j ↦ by rw [map_add, hψ.2 j, hφ.2 j]⟩
  zero_mem' := ⟨fun _ ↦ map_zero _, fun _ ↦ map_zero _⟩
  smul_mem' _ {_} hψ := ⟨fun i ↦ by rw [map_smul, hψ.1 i], fun j ↦ by rw [map_smul, hψ.2 j]⟩
@[simp, grind =] lemma mem_cssCodeSpace_iff (H_X : Matrix m_X (Fin n) (ZMod 2))
    (H_Z : Matrix m_Z (Fin n) (ZMod 2)) (ψ : QubitSpace n) : ψ ∈ cssCodeSpace H_X H_Z ↔
      (∀ i, pauliStringOp 0 (H_X i) 0 ψ = ψ) ∧ ∀ j, pauliStringOp 0 0 (H_Z j) ψ = ψ := by rfl
private noncomputable def pauliFixedSubmodule (ψ : QubitSpace n)
    (F : (Fin n → ZMod 2) → QubitSpace n →ₗ[ℂ] QubitSpace n) (h0 : F 0 = 1)
    (hmul : ∀ a b, F a * F b = F (a + b)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  zmod2SubmoduleOfAdd (fun v ↦ F v ψ = ψ) (by simp [h0]) fun {a b} ha hb ↦ by
    rw [← hmul, mul_apply_eq_comp, hb, ha]
private lemma pauliStringOp_zero_mem_generatedBy_eq_self [Fintype m_X] [Fintype m_Z]
    {H_X : Matrix m_X (Fin n) (ZMod 2)} {H_Z : Matrix m_Z (Fin n) (ZMod 2)} {ψ : QubitSpace n}
    (hψ : ψ ∈ cssCodeSpace H_X H_Z) {c d : Fin n → ZMod 2} (hc : c ∈ H_X.generatedBy)
    (hd : d ∈ H_Z.generatedBy) : pauliStringOp 0 c d ψ = ψ := by
  have hx : pauliStringOp 0 c 0 ψ = ψ := (Matrix.generatedBy_le_iff.mpr hψ.1 : H_X.generatedBy ≤
    pauliFixedSubmodule ψ (fun u ↦ pauliStringOp 0 u 0) pauliStringOp_zero
      fun a b ↦ by simpa using pauliStringOp_mul 0 0 a 0 b 0) hc
  have hz : pauliStringOp 0 0 d ψ = ψ := (Matrix.generatedBy_le_iff.mpr hψ.2 : H_Z.generatedBy ≤
    pauliFixedSubmodule ψ (fun u ↦ pauliStringOp 0 0 u) pauliStringOp_zero
      fun a b ↦ by simpa using pauliStringOp_mul 0 0 0 a 0 b) hd
  rw [← show pauliStringOp 0 c 0 * pauliStringOp 0 0 d = pauliStringOp 0 c d by
    simpa using pauliStringOp_mul 0 0 c 0 0 d, mul_apply_eq_comp, hz, hx]
/-- Computational-basis characterization of `cssCodeSpace H_X H_Z`. -/
theorem mem_cssCodeSpace_iff_ofLp [Fintype m_X] (H_X : Matrix m_X (Fin n) (ZMod 2))
    (H_Z : Matrix m_Z (Fin n) (ZMod 2)) (ψ : QubitSpace n) : ψ ∈ cssCodeSpace H_X H_Z ↔
      (∀ c ∈ H_X.generatedBy, ∀ b : Fin n → Bool, ψ.ofLp (bitstringShift c b) = ψ.ofLp b) ∧
        (∀ b : Fin n → Bool, bitstringToZMod2 b ∉ H_Z.checkedBy → ψ.ofLp b = 0) := by
  let xSub := pauliFixedSubmodule ψ (fun u ↦ pauliStringOp 0 u 0) pauliStringOp_zero
    fun a b ↦ by simpa using pauliStringOp_mul 0 0 a 0 b 0
  have hgen : H_X.generatedBy ≤ xSub ↔ ∀ i : m_X, pauliStringOp 0 (H_X i) 0 ψ = ψ :=
    Matrix.generatedBy_le_iff
  rw [mem_cssCodeSpace_iff, ← hgen]
  refine and_congr ⟨fun hle c hc b ↦ by
    simpa using congr_arg (fun φ : QubitSpace n ↦ φ.ofLp b) (hle hc : pauliStringOp 0 c 0 ψ = ψ),
    fun h c hc ↦ by ext b; simpa using h c hc b⟩ ⟨fun hz b hb ↦ ?_, fun hb j ↦ ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, (H_Z *ᵥ bitstringToZMod2 b) j ≠ 0 := by
      by_contra hall; push Not at hall; exact hb (Matrix.mem_checkedBy_iff.mpr (funext hall))
    have hjb := congr_arg (fun φ : QubitSpace n ↦ φ.ofLp b) (hz j)
    simp only [pauliStringOp_apply, ZMod.val_zero, pow_zero, one_mul, zero_add, bitstringShift_zero,
      show H_Z j ⬝ᵥ bitstringToZMod2 b ≠ 0 from hj, ↓reduceIte] at hjb
    linear_combination (-(1 / 2 : ℂ)) * hjb
  · ext b; simp only [pauliStringOp_apply, ZMod.val_zero, pow_zero, one_mul, zero_add,
      bitstringShift_zero]
    by_cases hmem : bitstringToZMod2 b ∈ H_Z.checkedBy
    · have h0 : H_Z j ⬝ᵥ bitstringToZMod2 b = 0 := congr_fun (Matrix.mem_checkedBy_iff.mp hmem) j
      simp [h0]
    · rw [hb b hmem, mul_zero]
section Dimension
variable {H_X : Matrix m_X (Fin n) (ZMod 2)} {H_Z : Matrix m_Z (Fin n) (ZMod 2)}
private lemma generatedBy_le_checkedBy [Fintype m_X] [Finite m_Z] (h_orth : H_X * H_Zᵀ = 0) :
    H_X.generatedBy ≤ H_Z.checkedBy := by
  simpa [Matrix.checkedBy_eq_euclideanDual_generatedBy H_X] using
    ((css_mul_transpose_eq_zero_iff_euclideanDual_le H_X H_Z).mp h_orth).2
/-- Orthogonal CSS check matrices satisfy $\mathrm{rank}\,H_X + \mathrm{rank}\,H_Z \le n$. -/
theorem css_rank_add_rank_le [Finite m_X] [Finite m_Z] (h_orth : H_X * H_Zᵀ = 0) :
    H_X.rank + H_Z.rank ≤ n := by
  cases nonempty_fintype m_X; cases nonempty_fintype m_Z
  have hfin := Submodule.finrank_mono (generatedBy_le_checkedBy h_orth)
  rw [Matrix.finrank_generatedBy, Matrix.finrank_checkedBy, Fintype.card_fin] at hfin
  have := Matrix.rank_le_card_width H_Z; rw [Fintype.card_fin] at this; omega
/-- Classical $Z$-code logical quotient dimension $n - \mathrm{rank}\,H_X - \mathrm{rank}\,H_Z$. -/
theorem finrank_cssLogicalZQuotient [Fintype m_X] [Finite m_Z] (h_orth : H_X * H_Zᵀ = 0) :
    Module.finrank (ZMod 2) (H_Z.checkedBy ⧸ H_X.generatedBy.comap H_Z.checkedBy.subtype) =
      n - H_X.rank - H_Z.rank := by
  set W := H_X.generatedBy.comap H_Z.checkedBy.subtype
  have heq := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective H_Z.checkedBy.subtype
    (Submodule.injective_subtype H_Z.checkedBy) W)
  rw [Submodule.map_comap_eq, Submodule.range_subtype,
    inf_of_le_right (generatedBy_le_checkedBy h_orth), Matrix.finrank_generatedBy] at heq
  have hquot := Submodule.finrank_quotient_add_finrank W
  rw [heq, Matrix.finrank_checkedBy, Fintype.card_fin] at hquot
  have := css_rank_add_rank_le h_orth; omega
/-- Symmetric $X$-code logical quotient dimension $n - \mathrm{rank}\,H_X - \mathrm{rank}\,H_Z$. -/
theorem finrank_cssLogicalXQuotient [Finite m_X] [Fintype m_Z] (h_orth : H_X * H_Zᵀ = 0) :
    Module.finrank (ZMod 2) (H_X.checkedBy ⧸ H_Z.generatedBy.comap H_X.checkedBy.subtype) =
      n - H_X.rank - H_Z.rank := by
  have := finrank_cssLogicalZQuotient (H_X := H_Z) (H_Z := H_X) (by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose, h_orth,
      Matrix.transpose_zero]); omega
private noncomputable def cssCodeSpaceLinearEquiv [Fintype m_X] [Finite m_Z]
    (h_orth : H_X * H_Zᵀ = 0) :
    ((H_Z.checkedBy ⧸ H_X.generatedBy.comap H_Z.checkedBy.subtype) → ℂ) ≃ₗ[ℂ]
      cssCodeSpace H_X H_Z := by
  classical
  have hle := generatedBy_le_checkedBy h_orth
  exact
    { toFun := fun f ↦ ⟨WithLp.toLp 2 fun b ↦ if hb : bitstringToZMod2 b ∈ H_Z.checkedBy then
          f (Submodule.Quotient.mk ⟨bitstringToZMod2 b, hb⟩) else 0, by
        rw [mem_cssCodeSpace_iff_ofLp]; refine ⟨fun c hc b ↦ ?_, fun b hb ↦ by simp [hb]⟩
        simp only [bitstringToZMod2_bitstringShift]
        by_cases hb : bitstringToZMod2 b ∈ H_Z.checkedBy
        · simp only [add_mem (hle hc) hb, hb, ↓reduceDIte]; congr 1; rw [Submodule.Quotient.eq]
          change (c + bitstringToZMod2 b) - bitstringToZMod2 b ∈ H_X.generatedBy; simpa using hc
        · simp [show c + bitstringToZMod2 b ∉ H_Z.checkedBy from fun hm ↦
            hb (by simpa [zmod2_pi_add_cancel_left] using add_mem (hle hc) hm), hb]⟩
      map_add' := fun _ _ ↦ by
        ext; simp only [Submodule.coe_add, PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext; simp only [RingHom.id_apply, SetLike.val_smul, PiLp.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      invFun := fun ψ q ↦ Quotient.liftOn' q
        (fun u : H_Z.checkedBy ↦ ψ.1.ofLp ((bitstringEquiv n).symm u.1)) fun u₁ u₂ hu ↦ by
          have hc : u₁.1 - u₂.1 ∈ H_X.generatedBy :=
            (Submodule.quotientRel_def (H_X.generatedBy.comap H_Z.checkedBy.subtype)).mp hu
          have hsh : bitstringShift (u₁.1 - u₂.1) ((bitstringEquiv n).symm u₂.1) =
              (bitstringEquiv n).symm u₁.1 := (bitstringEquiv n).injective <| by
            change bitstringToZMod2 _ = bitstringToZMod2 _
            rw [bitstringToZMod2_bitstringShift, bitstringToZMod2_symm, bitstringToZMod2_symm,
              sub_add_cancel]
          simpa [hsh] using
            ((mem_cssCodeSpace_iff_ofLp H_X H_Z ψ.1).mp ψ.2).1 _ hc ((bitstringEquiv n).symm u₂.1)
      left_inv := fun f ↦ funext fun q ↦ Submodule.Quotient.induction_on _ q fun u ↦ by
        change (if hb : bitstringToZMod2 ((bitstringEquiv n).symm u.1) ∈ H_Z.checkedBy then
          f (Submodule.Quotient.mk ⟨_, hb⟩) else 0) = f (Submodule.Quotient.mk u)
        simp only [(bitstringToZMod2_symm u.1).symm ▸ u.2, ↓reduceDIte]
        exact congr_arg (f ∘ Submodule.Quotient.mk) (Subtype.ext (bitstringToZMod2_symm u.1))
      right_inv := fun ψ ↦ by
        ext b; dsimp only [WithLp.ofLp_toLp]; split_ifs with hb
        · exact congr_arg ψ.1.ofLp ((bitstringEquiv n).symm_apply_apply b)
        · exact (((mem_cssCodeSpace_iff_ofLp H_X H_Z ψ.1).mp ψ.2).2 b hb).symm }
/-- **Hilbert-Space CSS Dimension**: $2^{n - \mathrm{rank}\,H_X - \mathrm{rank}\,H_Z}$. -/
theorem finrank_cssCodeSpace [Finite m_X] [Finite m_Z] (h_orth : H_X * H_Zᵀ = 0) :
    Module.finrank ℂ (cssCodeSpace H_X H_Z) = 2 ^ (n - H_X.rank - H_Z.rank) := by
  classical
  cases nonempty_fintype m_X
  rw [← (cssCodeSpaceLinearEquiv h_orth).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    finrank_cssLogicalZQuotient h_orth]
end Dimension
/-- Orthogonal CSS counterexample refuting swapped syndromes in `\eqref{030159_23Jan25}`. -/
theorem css_syndrome_swapped_erratum_counterexample :
    ∃ (n m : ℕ) (H_X H_Z : Matrix (Fin m) (Fin n) (ZMod 2)) (x z x_hat z_hat : Fin n → ZMod 2),
      0 < n ∧ 0 < m ∧ H_X * H_Zᵀ = 0 ∧ (H_X.mulVec (z + z_hat) = 0 ∧ H_Z.mulVec (x + x_hat) = 0) ∧
      ¬ (H_X.mulVec z_hat = H_Z.mulVec x ∧ H_Z.mulVec x_hat = H_X.mulVec z) := by
  let H : Matrix (Fin 1) (Fin 3) (ZMod 2) := Matrix.of fun _ j ↦ if j = 0 ∨ j = 1 then 1 else 0
  refine ⟨3, 1, H, H, fun j ↦ if j = 0 then 1 else 0, 0, fun j ↦ if j = 0 then 1 else 0, 0,
    by decide, by decide, by decide, by decide, fun h ↦ ?_⟩
  have h0 := congr_fun h.1 0; revert h0; decide
section SyndromesGeneral
variable {m_X m_Z ι : Type*} [Fintype ι]
/-- CSS $X$-error syndrome $\underline{s} = H_Z \underline{x}$. -/
def cssXErrorSyndrome (H_Z : Matrix m_Z ι (ZMod 2)) (x : ι → ZMod 2) : m_Z → ZMod 2 := H_Z.mulVec x
lemma cssXErrorSyndrome_def (H_Z : Matrix m_Z ι (ZMod 2)) (x : ι → ZMod 2) :
    cssXErrorSyndrome H_Z x = H_Z.mulVec x := by rfl
@[simp, grind =] lemma cssXErrorSyndrome_apply (H_Z : Matrix m_Z ι (ZMod 2)) (x : ι → ZMod 2)
    (j : m_Z) : cssXErrorSyndrome H_Z x j = H_Z.mulVec x j := by rfl
/-- CSS $Z$-error syndrome $\underline{t} = H_X \underline{z}$. -/
def cssZErrorSyndrome (H_X : Matrix m_X ι (ZMod 2)) (z : ι → ZMod 2) : m_X → ZMod 2 := H_X.mulVec z
lemma cssZErrorSyndrome_def (H_X : Matrix m_X ι (ZMod 2)) (z : ι → ZMod 2) :
    cssZErrorSyndrome H_X z = H_X.mulVec z := by rfl
@[simp, grind =] lemma cssZErrorSyndrome_apply (H_X : Matrix m_X ι (ZMod 2)) (z : ι → ZMod 2)
    (i : m_X) : cssZErrorSyndrome H_X z i = H_X.mulVec z i := by rfl
/-- **Repaired Syndrome Consistency**: matching syndromes iff vanishing residual syndromes. -/
theorem css_syndrome_eq_iff_mulVec_add_eq_zero (H_X : Matrix m_X ι (ZMod 2))
    (H_Z : Matrix m_Z ι (ZMod 2)) (x z x_hat z_hat : ι → ZMod 2) :
    (H_Z.mulVec x_hat = H_Z.mulVec x ∧ H_X.mulVec z_hat = H_X.mulVec z) ↔
      (H_X.mulVec (z + z_hat) = 0 ∧ H_Z.mulVec (x + x_hat) = 0) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_add, zmod2_pi_add_eq_zero, zmod2_pi_add_eq_zero,
    eq_comm (a := H_X.mulVec z), eq_comm (a := H_Z.mulVec x), and_comm]
/-- **Syndrome Code Membership**: matching syndromes iff $x+\hat{x}\in C_Z, z+\hat{z}\in C_X$. -/
theorem css_syndrome_eq_iff_add_mem_checkedBy (H_X : Matrix m_X ι (ZMod 2))
    (H_Z : Matrix m_Z ι (ZMod 2)) (x z x_hat z_hat : ι → ZMod 2) :
    (H_Z.mulVec x_hat = H_Z.mulVec x ∧ H_X.mulVec z_hat = H_X.mulVec z) ↔
      (x + x_hat ∈ H_Z.checkedBy ∧ z + z_hat ∈ H_X.checkedBy) := by
  rw [css_syndrome_eq_iff_mulVec_add_eq_zero, Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff,
    and_comm]
/-- The set of all noise estimates $\hat{x}$ matching $H_Z x$ equals the affine coset $x + C_Z$. -/
theorem css_syndrome_solution_set_eq_coset (H_Z : Matrix m_Z ι (ZMod 2)) (x : ι → ZMod 2) :
    {x_hat : ι → ZMod 2 | H_Z.mulVec x_hat = H_Z.mulVec x} =
      (fun c ↦ x + c) '' (H_Z.checkedBy : Set (ι → ZMod 2)) := by
  ext x_hat; simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, Matrix.mem_checkedBy_iff]
  exact ⟨fun h ↦ ⟨x + x_hat, by rw [Matrix.mulVec_add, h, zmod2_pi_add_self],
    zmod2_pi_add_cancel_left x x_hat⟩, fun ⟨c, hc, hxc⟩ ↦ by
      rw [← hxc, Matrix.mulVec_add, hc, add_zero]⟩
/-- Exact `Fintype.card` of the syndrome solution set $\{\hat{x} \mid H_Z \hat{x} = H_Z x\}$. -/
theorem card_css_syndrome_solution_set (H_Z : Matrix m_Z ι (ZMod 2)) (x : ι → ZMod 2)
    [Fintype {x_hat : ι → ZMod 2 | H_Z.mulVec x_hat = H_Z.mulVec x}] [Fintype H_Z.checkedBy] :
    Fintype.card {x_hat : ι → ZMod 2 | H_Z.mulVec x_hat = H_Z.mulVec x} =
      Fintype.card H_Z.checkedBy := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, css_syndrome_solution_set_eq_coset]
  exact Nat.card_image_of_injective (add_right_injective x) _
private lemma euclideanDual_checkedBy {m : Type*} [Fintype m] (H : Matrix m ι (ZMod 2)) :
    H.checkedBy.euclideanDual = H.generatedBy := by
  rw [Matrix.checkedBy_eq_euclideanDual_generatedBy H, Submodule.euclideanDual_euclideanDual]
/-- Predicate asserting that $(\hat{x}, \hat{z})$ is a logical CSS residual error for $(x, z)$. -/
def IsLogicalCSSResidual (H_X : Matrix m_X ι (ZMod 2)) (H_Z : Matrix m_Z ι (ZMod 2))
    (x z x_hat z_hat : ι → ZMod 2) : Prop :=
  (x + x_hat ∈ H_Z.checkedBy ∧ z + z_hat ∈ H_X.checkedBy) ∧
    ¬ (x + x_hat ∈ H_X.checkedBy.euclideanDual ∧ z + z_hat ∈ H_Z.checkedBy.euclideanDual)
@[simp, grind =] lemma isLogicalCSSResidual_iff (H_X : Matrix m_X ι (ZMod 2))
    (H_Z : Matrix m_Z ι (ZMod 2)) (x z x_hat z_hat : ι → ZMod 2) :
    IsLogicalCSSResidual H_X H_Z x z x_hat z_hat ↔
      (x + x_hat ∈ H_Z.checkedBy ∧ z + z_hat ∈ H_X.checkedBy) ∧
        ¬ (x + x_hat ∈ H_X.checkedBy.euclideanDual ∧
          z + z_hat ∈ H_Z.checkedBy.euclideanDual) := by rfl
/-- Under $H_X H_Z^{\mathsf{T}} = 0$, dual-code recovery implies vanishing residual syndromes. -/
theorem css_mulVec_add_eq_zero_of_mem_euclideanDual [Finite m_X] [Finite m_Z]
    {H_X : Matrix m_X ι (ZMod 2)} {H_Z : Matrix m_Z ι (ZMod 2)} (h_orth : H_X * H_Zᵀ = 0)
    {x z x_hat z_hat : ι → ZMod 2}
    (hdeg : x_hat + x ∈ H_X.checkedBy.euclideanDual ∧ z_hat + z ∈ H_Z.checkedBy.euclideanDual) :
    H_X.mulVec (z + z_hat) = 0 ∧ H_Z.mulVec (x + x_hat) = 0 := by
  obtain ⟨hleZ, hleX⟩ := (css_mul_transpose_eq_zero_iff_euclideanDual_le H_X H_Z).mp h_orth
  rw [← Matrix.mem_checkedBy_iff, ← Matrix.mem_checkedBy_iff, add_comm z z_hat, add_comm x x_hat]
  exact ⟨hleZ hdeg.2, hleX hdeg.1⟩
end SyndromesGeneral
section DegenerateQubitSpace
variable {n : ℕ} {m_X m_Z : Type*} {H_X : Matrix m_X (Fin n) (ZMod 2)}
  {H_Z : Matrix m_Z (Fin n) (ZMod 2)}
private lemma exists_pauliStringUnit_mem_closure_iff [Fintype m_X] [Fintype m_Z]
    (u_x u_z : Fin n → ZMod 2) : (∃ k : ZMod 4, pauliStringUnit k u_x u_z ∈ Subgroup.closure
      ({pauliStringUnit 0 (H_X i) 0 | i : m_X} ∪ {pauliStringUnit 0 0 (H_Z j) | j : m_Z})) ↔
      (u_x ∈ H_X.generatedBy ∧ u_z ∈ H_Z.generatedBy) := by
  let S_gen : Set (QubitSpace n →ₗ[ℂ] QubitSpace n)ˣ :=
    {pauliStringUnit 0 (H_X i) 0 | i : m_X} ∪ {pauliStringUnit 0 0 (H_Z j) | j : m_Z}
  let P_grp : Subgroup (QubitSpace n →ₗ[ℂ] QubitSpace n)ˣ :=
    { carrier := {u | ∃ (k : ZMod 4) (x z : Fin n → ZMod 2),
        x ∈ H_X.generatedBy ∧ z ∈ H_Z.generatedBy ∧ pauliStringUnit k x z = u}
      one_mem' := ⟨0, 0, 0, zero_mem _, zero_mem _, pauliStringUnit_zero⟩
      mul_mem' := fun ⟨k₁, x₁, z₁, hx₁, hz₁, hk₁⟩ ⟨k₂, x₂, z₂, hx₂, hz₂, hk₂⟩ ↦ hk₁ ▸ hk₂ ▸
        ⟨_, _, _, add_mem hx₁ hx₂, add_mem hz₁ hz₂, (pauliStringUnit_mul k₁ k₂ x₁ z₁ x₂ z₂).symm⟩
      inv_mem' := fun ⟨k, x, z, hx, hz, hk⟩ ↦
        hk ▸ ⟨_, _, _, hx, hz, (pauliStringUnit_inv k x z).symm⟩ }
  refine ⟨fun ⟨_, hk⟩ ↦ ?_, fun ⟨hx, hz⟩ ↦ ?_⟩
  · obtain ⟨_, _, _, hx', hz', heq⟩ := (Subgroup.closure_le _ |>.mpr (fun _ h ↦ h.elim
      (fun ⟨i, hi⟩ ↦ hi ▸ ⟨0, H_X i, 0, H_X.row_mem_generatedBy i, zero_mem _, rfl⟩)
      (fun ⟨j, hj⟩ ↦ hj ▸ ⟨0, 0, H_Z j, zero_mem _, H_Z.row_mem_generatedBy j, rfl⟩)) :
        Subgroup.closure S_gen ≤ P_grp) hk
    rw [pauliStringUnit_inj] at heq; exact ⟨heq.2.1 ▸ hx', heq.2.2 ▸ hz'⟩
  · let sub (F : (Fin n → ZMod 2) → _) (h0 : F 0 = 1) (hm : ∀ a b, F a * F b = F (a + b)) :=
      zmod2SubmoduleOfAdd (fun v ↦ F v ∈ Subgroup.closure S_gen) (h0.symm ▸ one_mem _)
        fun ha hb ↦ hm _ _ ▸ mul_mem ha hb
    exact ⟨0, (show pauliStringUnit 0 u_x 0 * pauliStringUnit 0 0 u_z = pauliStringUnit 0 u_x u_z
      by simpa using pauliStringUnit_mul 0 0 u_x 0 0 u_z) ▸ mul_mem
      ((Matrix.generatedBy_le_iff.mpr fun i ↦ Subgroup.subset_closure (Or.inl ⟨i, rfl⟩) :
        H_X.generatedBy ≤ sub (fun c ↦ pauliStringUnit 0 c 0) pauliStringUnit_zero
          fun a b ↦ by simpa using pauliStringUnit_mul 0 0 a 0 b 0) hx)
      ((Matrix.generatedBy_le_iff.mpr fun j ↦ Subgroup.subset_closure (Or.inr ⟨j, rfl⟩) :
        H_Z.generatedBy ≤ sub (fun d ↦ pauliStringUnit 0 0 d) pauliStringUnit_zero
          fun a b ↦ by simpa using pauliStringUnit_mul 0 0 0 a 0 b) hz)⟩
/-- **Four-Way Degenerate Stabilizer Recovery Equivalence** for generator matrices $G_X, G_Z$. -/
theorem css_degenerate_recovery_tfae {k_X k_Z : Type*} [Fintype m_X] [Fintype m_Z] [Fintype k_X]
    [Fintype k_Z] {G_X : Matrix k_X (Fin n) (ZMod 2)} {G_Z : Matrix k_Z (Fin n) (ZMod 2)}
    (hG_X : H_X.checkedBy.IsGeneratorMatrix G_X) (hG_Z : H_Z.checkedBy.IsGeneratorMatrix G_Z)
    (x z x_hat z_hat : Fin n → ZMod 2) :
    [∃ (a_X : m_X → ZMod 2) (a_Z : m_Z → ZMod 2),
        H_Xᵀ.mulVec a_X = x + x_hat ∧ H_Zᵀ.mulVec a_Z = z + z_hat,
      G_X.mulVec (x + x_hat) = 0 ∧ G_Z.mulVec (z + z_hat) = 0,
      x_hat + x ∈ H_X.checkedBy.euclideanDual ∧ z_hat + z ∈ H_Z.checkedBy.euclideanDual,
      ∃ k : ZMod 4, pauliStringUnit k (x + x_hat) (z + z_hat) ∈ Subgroup.closure
        ({pauliStringUnit 0 (H_X i) 0 | i : m_X} ∪
          {pauliStringUnit 0 0 (H_Z j) | j : m_Z})].TFAE := by
  have hpX := TauCeti.LinearCode.isParityCheckMatrix_def _ _ |>.mp
    (TauCeti.LinearCode.isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual.mp hG_X)
  have hpZ := TauCeti.LinearCode.isParityCheckMatrix_def _ _ |>.mp
    (TauCeti.LinearCode.isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual.mp hG_Z)
  tfae_have 1 ↔ 3 := by
    simp only [euclideanDual_checkedBy, add_comm x_hat x, add_comm z_hat z,
      Matrix.mem_generatedBy_iff, Matrix.mulVec_transpose, exists_and_left, exists_and_right]
  tfae_have 2 ↔ 3 := by
    rw [← Matrix.mem_checkedBy_iff, ← Matrix.mem_checkedBy_iff, hpX, hpZ, add_comm x_hat x,
      add_comm z_hat z]
  tfae_have 4 ↔ 3 := by
    rw [exists_pauliStringUnit_mem_closure_iff, euclideanDual_checkedBy, euclideanDual_checkedBy,
      add_comm x_hat x, add_comm z_hat z]
  tfae_finish
/-- **Hilbert-Space Quantum State Restoration** up to unit-modulus global phase. -/
theorem cssCodeSpace_state_restoration [Finite m_X] [Finite m_Z] {x z x_hat z_hat : Fin n → ZMod 2}
    (hdeg : x + x_hat ∈ H_X.checkedBy.euclideanDual ∧ z + z_hat ∈ H_Z.checkedBy.euclideanDual)
    {ψ : QubitSpace n} (hψ : ψ ∈ cssCodeSpace H_X H_Z) (k k_hat : ZMod 4) :
    ∃ k_res : ZMod 4, (pauliStringOp k_hat x_hat z_hat).adjoint (pauliStringOp k x z ψ) =
      ((Complex.I : ℂ) ^ k_res.val) • ψ ∧ ‖(Complex.I : ℂ) ^ k_res.val‖ = 1 := by
  cases nonempty_fintype m_X; cases nonempty_fintype m_Z
  rw [euclideanDual_checkedBy, euclideanDual_checkedBy] at hdeg
  rw [← mul_apply_eq_comp, pauliStringOp_adjoint, pauliStringOp_mul, add_comm x_hat x,
    add_comm z_hat z, pauliStringOp_def, LinearMap.smul_apply,
    pauliStringOp_zero_mem_generatedBy_eq_self hψ hdeg.1 hdeg.2]
  exact ⟨_, rfl, by simp⟩
/-- Under $H_X H_Z^{\mathsf{T}} = 0$, a logical residual exists iff $\mathrm{rank}\,H_X +
\mathrm{rank}\,H_Z < n$. -/
theorem exists_isLogicalCSSResidual_iff_rank_lt [Finite m_X] [Finite m_Z]
    (h_orth : H_X * H_Zᵀ = 0) (x z : Fin n → ZMod 2) :
    (∃ x_hat z_hat : Fin n → ZMod 2, IsLogicalCSSResidual H_X H_Z x z x_hat z_hat) ↔
      H_X.rank + H_Z.rank < n := by
  cases nonempty_fintype m_X; cases nonempty_fintype m_Z
  obtain ⟨hleZ, hleX⟩ := (css_mul_transpose_eq_zero_iff_euclideanDual_le H_X H_Z).mp h_orth
  have := css_rank_add_rank_le h_orth
  refine ⟨fun ⟨_, _, ⟨hcz, hcx⟩, hnot⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge
    exact hnot ⟨Submodule.eq_of_le_of_finrank_eq hleX (by
      rw [euclideanDual_checkedBy, Matrix.finrank_generatedBy, Matrix.finrank_checkedBy,
        Fintype.card_fin]; omega) |>.symm ▸ hcz, Submodule.eq_of_le_of_finrank_eq hleZ (by
      rw [euclideanDual_checkedBy, Matrix.finrank_generatedBy, Matrix.finrank_checkedBy,
        Fintype.card_fin]; omega) |>.symm ▸ hcx⟩
  · obtain ⟨c, hcZ, hcX⟩ := IsConcreteLE.not_le_iff_exists.mp fun hsub :
        H_Z.checkedBy ≤ H_X.checkedBy.euclideanDual ↦ by
      have hf := Submodule.finrank_mono hsub
      rw [euclideanDual_checkedBy, Matrix.finrank_generatedBy, Matrix.finrank_checkedBy,
        Fintype.card_fin] at hf; omega
    exact ⟨x + c, z, by rw [isLogicalCSSResidual_iff, zmod2_pi_add_cancel_left, zmod2_pi_add_self]
                        exact ⟨⟨hcZ, zero_mem _⟩, fun h ↦ hcX h.1⟩⟩
end DegenerateQubitSpace
section ReindexBridge
/-- Qubit-index bijection flattening `N` blocks of `d` bits into `Fin (Fintype.card N * d)`. -/
noncomputable def blockQubitEquiv (N : Type*) [Fintype N] (d : ℕ) :
    N × Fin d ≃ Fin (Fintype.card N * d) :=
  ((Fintype.equivFin N).prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv
lemma blockQubitEquiv_def (N : Type*) [Fintype N] (d : ℕ) : blockQubitEquiv N d =
    ((Fintype.equivFin N).prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv := by rfl
variable {m m_X m_Z ι ι' : Type*} [Fintype ι] [Fintype ι']
/-- Column reindexing along `e.symm` transports parity-check code membership via `v ∘ e.symm`. -/
theorem comp_symm_mem_checkedBy_submatrix_iff (e : ι ≃ ι')
    (H : Matrix m ι (ZMod 2)) (v : ι → ZMod 2) :
    v ∘ e.symm ∈ (H.submatrix id e.symm).checkedBy ↔ v ∈ H.checkedBy := by
  simp only [Matrix.mem_checkedBy_iff, funext_iff, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply, id_eq, Function.comp_apply, Pi.zero_apply]
  exact forall_congr' fun i ↦ by rw [e.symm.sum_comp (fun q ↦ H i q * v q)]
/-- Column reindexing along `e.symm` transports Euclidean-dual code membership via `v ∘ e.symm`. -/
theorem comp_symm_mem_euclideanDual_checkedBy_submatrix_iff (e : ι ≃ ι')
    (H : Matrix m ι (ZMod 2)) (v : ι → ZMod 2) :
    v ∘ e.symm ∈ (H.submatrix id e.symm).checkedBy.euclideanDual ↔
      v ∈ H.checkedBy.euclideanDual := by
  rw [Submodule.mem_euclideanDual, Submodule.mem_euclideanDual]
  exact ⟨fun h w hw ↦ by
    simpa only [dotProduct, Function.comp_apply, e.symm.sum_comp (fun q ↦ w q * v q)] using
      h (w ∘ e.symm) ((comp_symm_mem_checkedBy_submatrix_iff e H w).mpr hw),
    fun h w' hw' ↦ by
      rw [dotProduct, ← e.sum_comp]
      simpa only [dotProduct, Function.comp_apply, Equiv.symm_apply_apply] using h (w' ∘ e)
        ((comp_symm_mem_checkedBy_submatrix_iff e H (w' ∘ e)).mp
          (by simpa [Function.comp_def] using hw'))⟩
private lemma rank_submatrix_symm [Finite m] (e : ι ≃ ι') (H : Matrix m ι (ZMod 2)) :
    (H.submatrix id e.symm).rank = H.rank := by
  cases nonempty_fintype m; rw [← Matrix.finrank_generatedBy, ← Matrix.finrank_generatedBy,
    Matrix.generatedBy_submatrix_equiv H e.symm]; exact LinearEquiv.finrank_map_eq _ _
/-- Reindexed CSS code-space dimension $2^{n - \mathrm{rank}\,H_X - \mathrm{rank}\,H_Z}$. -/
theorem finrank_cssCodeSpace_of_equiv [Finite m_X] [Finite m_Z] {n : ℕ} (e : ι ≃ Fin n)
    {H_X : Matrix m_X ι (ZMod 2)} {H_Z : Matrix m_Z ι (ZMod 2)} (h_orth : H_X * H_Zᵀ = 0) :
    Module.finrank ℂ (cssCodeSpace (H_X.submatrix id e.symm) (H_Z.submatrix id e.symm)) =
      2 ^ (n - H_X.rank - H_Z.rank) := by
  rw [finrank_cssCodeSpace
      (by simp [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, h_orth]),
    rank_submatrix_symm, rank_submatrix_symm]
/-- Hilbert-space CSS state restoration on `QubitSpace n` along `e : ι ≃ Fin n`. -/
theorem cssCodeSpace_state_restoration_of_equiv [Finite m_X] [Finite m_Z] {n : ℕ} (e : ι ≃ Fin n)
    {H_X : Matrix m_X ι (ZMod 2)} {H_Z : Matrix m_Z ι (ZMod 2)} {x z x_hat z_hat : ι → ZMod 2}
    (hdeg : x + x_hat ∈ H_X.checkedBy.euclideanDual ∧ z + z_hat ∈ H_Z.checkedBy.euclideanDual)
    {ψ : QubitSpace n} (hψ : ψ ∈ cssCodeSpace (H_X.submatrix id e.symm) (H_Z.submatrix id e.symm))
    (k k_hat : ZMod 4) : ∃ k_res : ZMod 4,
      (pauliStringOp k_hat (x_hat ∘ e.symm) (z_hat ∘ e.symm)).adjoint
          (pauliStringOp k (x ∘ e.symm) (z ∘ e.symm) ψ) =
        ((Complex.I : ℂ) ^ k_res.val) • ψ ∧ ‖(Complex.I : ℂ) ^ k_res.val‖ = 1 :=
  cssCodeSpace_state_restoration
    ⟨(comp_symm_mem_euclideanDual_checkedBy_submatrix_iff e H_X (x + x_hat)).mpr hdeg.1,
      (comp_symm_mem_euclideanDual_checkedBy_submatrix_iff e H_Z (z + z_hat)).mpr hdeg.2⟩ hψ k k_hat
end ReindexBridge
end Papers.arxiv_2506_15636
