module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Ramón Pareja Monturiol, Alejandro Pozas-Kerstjens, and David Pérez-García,
"Tensorization of neural networks for improved privacy and interpretability",
arXiv:2501.06300 (v3; SciPost Phys. Core 8, 095 (2025), DOI: 10.21468/SciPostPhysCore.8.4.095),
https://arxiv.org/abs/2501.06300. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2501_06300.AKLTModel
public import Papers.arxiv_2501_06300.GaugeAndPrivacy

/-!
# Symmetry-Twisted AKLT Transfer Matrices and the Haegeman SPT Order Parameter

This module formalizes the renormalization-group transfer-matrix theory and the Haegeman–Pérez-
García–Cirac–Schuch symmetry-protected topological (SPT) order parameter for the AKLT spin-$1$
matrix product state, proved under standard Lean axioms:
1. **Symmetry-twisted AKLT transfer matrices (`akltTransferMat`)**: exact spectral decomposition
   into the rank-$1$ maximally entangled projector `akltFixedProj` (eigenvalue $1$) and its
   $3$-dimensional complement (eigenvalue $-1/3$), intertwining under virtual Pauli unitaries
   `akltVirtRep`, closed-form $L$-th power `akltTransferMat_pow`, exponential convergence at rate
   $(1/3)^L$, and the exact $3^L$-configuration multi-site contraction bridge
   `sum_mpsChain_mul_star_eq_transferMat_pow` (yielding `akltPbcNormSq`).
2. **Haegeman SPT order parameter (`haegemanPbcNumer`, `haegemanPbcOrder`, `haegemanFixedVal`)**:
   exact many-body swap-and-symmetry expectation value on $3L + M$ sites, exact reduction to the
   $4$-block transfer-matrix network `haegemanPbcNumer_eq_transferContraction`, asymptotic
   fixed-point evaluation $\pm (\mathrm{Tr}[\Lambda^4])^2 = \mp 1/4$ separating anticommuting
   nontrivial SPT phases from commuting trivial phases, and exact convergence
   `tendsto_haegemanPbcOrder` ($\mathcal{E}_{L,L}^{\mathrm{PBC}} \to -1/4$, hence
   $4\mathcal{E}_{L,L}^{\mathrm{PBC}} \to -1$).
3. **Prefactor analysis (`erratum5_haegeman_prefactor_four_vs_sixteen`)**: with normalized AKLT
   Schmidt values $\lambda_i = 1/\sqrt{2}$ ($\Lambda = \frac{1}{\sqrt{2}} I_2$),
   $\mathrm{Tr}[\Lambda^4] = 1/2$ and $(\mathrm{Tr}[\Lambda^4])^2 = 1/4$, so the unit-rescaled
   order parameter is $4\mathcal{E}_L \to -1$ whereas $16\mathcal{E}_L \to -4 \ne -1$ (including
   at finite block length $L = M = 10$).
4. **Gauge invariance under non-translationally-invariant $U(2)$ gauges**: exact invariance of the
   many-body Haegeman SPT order parameter under arbitrary site-dependent virtual $U(2)$ gauge
   transformations on both periodic (`haegemanPbcOrder_gauge_invariant`) and open
   (`haegemanObcOrder_gauge_invariant`) tensor-train representations.

## Main declarations

* `Papers.«arxiv-2501.06300».akltTransferMat`, `Papers.«arxiv-2501.06300».akltFixedProj`,
  `Papers.«arxiv-2501.06300».akltSymFixedProj`, `Papers.«arxiv-2501.06300».akltSymSubProj`,
  `Papers.«arxiv-2501.06300».akltTransferMat_one_eq`,
  `Papers.«arxiv-2501.06300».akltTransferMat_one_pow`,
  `Papers.«arxiv-2501.06300».akltTransferMat_eq_conj_one`,
  `Papers.«arxiv-2501.06300».akltTransferMat_pow`,
  `Papers.«arxiv-2501.06300».norm_akltTransferMat_pow_sub_le`,
  `Papers.«arxiv-2501.06300».tendsto_akltTransferMat_pow`.
* `Papers.«arxiv-2501.06300».sum_mpsChain_mul_star_eq_transferMat_pow`,
  `Papers.«arxiv-2501.06300».akltPbcNormSq`,
  `Papers.«arxiv-2501.06300».akltPbcNormSq_eq_trace_transferMat_pow`,
  `Papers.«arxiv-2501.06300».akltPbcNormSq_eq`.
* `Papers.«arxiv-2501.06300».haegemanFixedVal`,
  `Papers.«arxiv-2501.06300».haegemanFixedVal_of_comm_sign`,
  `Papers.«arxiv-2501.06300».akltSchmidt`, `Papers.«arxiv-2501.06300».trace_akltSchmidt_pow_four`,
  `Papers.«arxiv-2501.06300».haegemanFixedVal_aklt_eq_neg_one_fourth`,
  `Papers.«arxiv-2501.06300».haegemanFixedVal_trivial_eq_one_fourth`.
* `Papers.«arxiv-2501.06300».haegemanSwap31`, `Papers.«arxiv-2501.06300».haegemanPbcNumer`,
  `Papers.«arxiv-2501.06300».haegemanPbcOrder`,
  `Papers.«arxiv-2501.06300».haegemanPbcNumer_eq_transferContraction`,
  `Papers.«arxiv-2501.06300».tendsto_haegemanPbcOrder`,
  `Papers.«arxiv-2501.06300».tendsto_four_mul_haegemanPbcOrder`,
  `Papers.«arxiv-2501.06300».erratum5_haegeman_prefactor_four_vs_sixteen`.
* `Papers.«arxiv-2501.06300».haegemanGenOrder`, `Papers.«arxiv-2501.06300».akltPbcUniformTT`,
  `Papers.«arxiv-2501.06300».haegemanPbcOrder_gauge_invariant`,
  `Papers.«arxiv-2501.06300».haegemanObcOrder_gauge_invariant`.

## Source correspondence

Corresponds to `tensorization.tex` (`arXiv:2501.06300v3`, SciPost
Phys. Core 8, 095 (2025)):
* Section 4.2.3 (blocking renormalization, transfer-matrix fixed point, and
  Haegeman SPT order parameter): `akltTransferMat`, `akltFixedProj`, `akltSymFixedProj`,
  `akltTransferMat_pow`, `tendsto_akltTransferMat_pow`,
  `sum_mpsChain_mul_star_eq_transferMat_pow`, `haegemanPbcNumer`, `haegemanPbcOrder`,
  `haegemanPbcNumer_eq_transferContraction`, `haegemanFixedVal`,
  `haegemanFixedVal_of_comm_sign`, `haegemanFixedVal_aklt_eq_neg_one_fourth`,
  `tendsto_haegemanPbcOrder`, `tendsto_four_mul_haegemanPbcOrder`, and
  `erratum5_haegeman_prefactor_four_vs_sixteen`.
* Section 4.2.3, Remark 4.3 on non-TI $U(2)$ gauge cancellation:
  `haegemanGenOrder`, `haegemanPbcOrder_gauge_invariant`, `haegemanObcOrder_gauge_invariant`.
-/

@[expose] public section

namespace Papers.arxiv_2501_06300

open QuantumInformation TensorTrain
open scoped Matrix Kronecker

/-! ### 1. Symmetry-Twisted AKLT Transfer Matrices and Spectral Decomposition -/

section TransferMatrix

/-- The $4 \times 4$ symmetry-twisted AKLT transfer matrix
$T_g = \sum_{x=0}^2 u_g(x, x)\, G^x \otimes \overline{G^x}$ indexed by `Fin 2 × Fin 2`. -/
noncomputable def akltTransferMat (g : TauCeti.KleinFour) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ x : Fin 3, akltPhysDiag g x •
    Matrix.kroneckerMap (· * ·) (akltPauliCore x) ((akltPauliCore x).map (starRingEnd ℂ))

/-- Definitional expansion of `akltTransferMat`. -/
lemma akltTransferMat_def (g : TauCeti.KleinFour) :
    akltTransferMat g =
      ∑ x : Fin 3, akltPhysDiag g x •
        Matrix.kroneckerMap (· * ·) (akltPauliCore x) ((akltPauliCore x).map (starRingEnd ℂ)) :=
  rfl

/-- Entrywise evaluation of `akltTransferMat g`. -/
@[simp, grind =] lemma akltTransferMat_apply (g : TauCeti.KleinFour) (p q : Fin 2 × Fin 2) :
    akltTransferMat g p q =
      ∑ x : Fin 3, akltPhysDiag g x *
        (akltPauliCore x p.1 q.1 * star (akltPauliCore x p.2 q.2)) := by
  simp [akltTransferMat_def, Matrix.sum_apply]

/-- Maximally entangled rank-$1$ projector $|\Phi^+\rangle\langle\Phi^+|$ on
$\mathbb{C}^2 \otimes \mathbb{C}^2$ with Schmidt values $\lambda_i = 1/\sqrt{2}$. -/
noncomputable def akltFixedProj : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    (1 / 2 : ℂ) * (if p.1 = p.2 then 1 else 0) * (if q.1 = q.2 then 1 else 0)

/-- Definitional expansion of `akltFixedProj`. -/
lemma akltFixedProj_def :
    akltFixedProj = Matrix.of fun p q ↦
      (1 / 2 : ℂ) * (if p.1 = p.2 then 1 else 0) * (if q.1 = q.2 then 1 else 0) := rfl

/-- Entrywise evaluation of `akltFixedProj`. -/
@[simp, grind =] lemma akltFixedProj_apply (a r b s : Fin 2) :
    akltFixedProj (a, r) (b, s) =
      (1 / 2 : ℂ) * (if a = r then 1 else 0) * (if b = s then 1 else 0) := rfl

/-- `akltFixedProj` is idempotent:
$|\Phi^+\rangle\langle\Phi^+|^2 = |\Phi^+\rangle\langle\Phi^+|$. -/
@[simp, grind =] theorem akltFixedProj_mul_self :
    akltFixedProj * akltFixedProj = akltFixedProj := by
  ext ⟨a, r⟩ ⟨b, s⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  fin_cases a <;> fin_cases r <;> fin_cases b <;> fin_cases s <;> simp

/-- Orthogonality of `1 - akltFixedProj` and `akltFixedProj` on the right. -/
@[simp] theorem one_sub_akltFixedProj_mul_akltFixedProj :
    (1 - akltFixedProj) * akltFixedProj = 0 := by
  rw [sub_mul, Matrix.one_mul, akltFixedProj_mul_self, sub_self]

/-- Orthogonality of `akltFixedProj` and `1 - akltFixedProj` on the left. -/
@[simp] theorem akltFixedProj_mul_one_sub_akltFixedProj :
    akltFixedProj * (1 - akltFixedProj) = 0 := by
  rw [mul_sub, Matrix.mul_one, akltFixedProj_mul_self, sub_self]

/-- Idempotence of the complementary rank-$3$ projector `1 - akltFixedProj`. -/
@[simp] theorem one_sub_akltFixedProj_mul_self :
    (1 - akltFixedProj) * (1 - akltFixedProj) = 1 - akltFixedProj := by
  rw [mul_sub, Matrix.mul_one, one_sub_akltFixedProj_mul_akltFixedProj, sub_zero]

/-- Trace of `akltFixedProj` equals $1$. -/
@[simp] theorem trace_akltFixedProj : akltFixedProj.trace = 1 := by
  rw [Matrix.trace, Fintype.sum_prod_type]; simp

/-- Trace of `1 - akltFixedProj` equals $3$. -/
theorem trace_one_sub_akltFixedProj : (1 - akltFixedProj).trace = 3 := by
  rw [Matrix.trace_sub, Matrix.trace_one, trace_akltFixedProj, Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- **Exact spectral decomposition of the untwisted AKLT transfer matrix $T_1$:**
$T_1 = |\Phi^+\rangle\langle\Phi^+| + (-\frac{1}{3})(I_4 - |\Phi^+\rangle\langle\Phi^+|)$. -/
theorem akltTransferMat_one_eq :
    akltTransferMat 1 = akltFixedProj + (-1 / 3 : ℂ) • (1 - akltFixedProj) := by
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by norm_cast; positivity
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  ext ⟨a, r⟩ ⟨b, s⟩
  fin_cases a <;> fin_cases r <;> fin_cases b <;> fin_cases s <;>
    simp [Fin.sum_univ_three, Prod.mk.injEq] <;>
    field_simp [hs3]
  all_goals norm_num [hsq3]

/-- **Closed-form $L$-th power of the untwisted AKLT transfer matrix $T_1$:**
for every $L \in \mathbb{N}$, $T_1^L = P_{\Phi^+} + (-1/3)^L (I_4 - P_{\Phi^+})$. -/
theorem akltTransferMat_one_pow (L : ℕ) :
    akltTransferMat 1 ^ L = akltFixedProj + ((-1 / 3 : ℂ) ^ L) • (1 - akltFixedProj) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, ih, akltTransferMat_one_eq, add_mul, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, akltFixedProj_mul_self,
      akltFixedProj_mul_one_sub_akltFixedProj, one_sub_akltFixedProj_mul_akltFixedProj,
      one_sub_akltFixedProj_mul_self, smul_zero, add_zero, zero_add, smul_smul, pow_succ]
    rw [mul_comm ((-1 / 3 : ℂ) ^ L) (-1 / 3 : ℂ)]

/-- Symmetry-twisted fixed-point operator
$P_g = (V_g \otimes I_2) |\Phi^+\rangle\langle\Phi^+| (V_g^\dagger \otimes I_2) =
(\Lambda V_g) \otimes (\Lambda \overline{V_g})$ (viewed in the transfer-matrix index pairing
`((a, r), (b, s))`), with entries $\frac{1}{2} (V_g)_{a, r} \overline{(V_g)_{b, s}}$. -/
noncomputable def akltSymFixedProj (g : TauCeti.KleinFour) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    (1 / 2 : ℂ) * (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2 *
      star ((akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) q.1 q.2)

/-- Definitional expansion of `akltSymFixedProj`. -/
lemma akltSymFixedProj_def (g : TauCeti.KleinFour) :
    akltSymFixedProj g = Matrix.of fun p q ↦
      (1 / 2 : ℂ) * (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2 *
        star ((akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) q.1 q.2) := rfl

/-- Entrywise evaluation of `akltSymFixedProj g`. -/
@[simp, grind =] lemma akltSymFixedProj_apply (g : TauCeti.KleinFour) (a r b s : Fin 2) :
    akltSymFixedProj g (a, r) (b, s) =
      (1 / 2 : ℂ) * (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) a r *
        star ((akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) b s) := rfl

/-- At the identity element $g = 1$, `akltSymFixedProj 1` equals `akltFixedProj`. -/
@[simp] lemma akltSymFixedProj_one : akltSymFixedProj 1 = akltFixedProj := by
  ext ⟨a, r⟩ ⟨b, s⟩
  fin_cases a <;> fin_cases r <;> fin_cases b <;> fin_cases s <;> simp

/-- Subleading rank-$3$ eigenspace operator $Q_g = I_4 - P_g$ of `akltTransferMat g`. -/
noncomputable def akltSymSubProj (g : TauCeti.KleinFour) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  1 - akltSymFixedProj g

/-- Definitional expansion of `akltSymSubProj`. -/
lemma akltSymSubProj_def (g : TauCeti.KleinFour) :
    akltSymSubProj g = 1 - akltSymFixedProj g := rfl

/-- Entrywise evaluation of `akltSymSubProj g`. -/
@[simp, grind =] lemma akltSymSubProj_apply (g : TauCeti.KleinFour) (p q : Fin 2 × Fin 2) :
    akltSymSubProj g p q = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) p q -
      akltSymFixedProj g p q := rfl

private lemma kronecker_virt_conj_one (g : TauCeti.KleinFour) :
    Matrix.kroneckerMap (· * ·) (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)
        (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.kroneckerMap (· * ·) (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
        (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [← Matrix.mul_kronecker_mul, akltVirtRep_conjTranspose, akltVirtRep_mul_self, Matrix.mul_one,
    Matrix.one_kronecker_one]

private lemma kronecker_virt_conj_akltFixedProj (g : TauCeti.KleinFour) :
    Matrix.kroneckerMap (· * ·) (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)
        (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      akltFixedProj *
      Matrix.kroneckerMap (· * ·) (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
        (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      akltSymFixedProj g := by
  ext ⟨a, r⟩ ⟨b, s⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    akltFixedProj_apply, akltSymFixedProj_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.one_apply]
  have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 r with rfl | rfl <;>
    rcases h2 b with rfl | rfl <;> rcases h2 s with rfl | rfl <;>
    simp only [↓reduceIte, (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)),
      mul_zero, zero_mul, add_zero, zero_add, mul_one] <;>
    ring

/-- **Symmetry-twisted transfer matrix intertwining:** for every $g \in \mathbb{Z}_2 \times
\mathbb{Z}_2$, $T_g = (V_g \otimes I_2)\, T_1\, (V_g^\dagger \otimes I_2)$. -/
theorem akltTransferMat_eq_conj_one (g : TauCeti.KleinFour) :
    akltTransferMat g =
      Matrix.kroneckerMap (· * ·) (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 1 *
        akltTransferMat 1 *
        Matrix.kroneckerMap (· * ·) (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ 1 := by
  rw [akltTransferMat_def, akltTransferMat_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [akltPhysDiag_one, one_smul, ← Matrix.smul_kronecker, aklt_local_symmetry g x,
    akltVirtRep_conjTranspose]
  have hr :
      Matrix.kroneckerMap (· * ·) (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 1 *
        Matrix.kroneckerMap (· * ·) (akltPauliCore x) ((akltPauliCore x).map (starRingEnd ℂ)) *
        Matrix.kroneckerMap (· * ·) (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 1 =
      Matrix.kroneckerMap (· * ·)
        ((akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) * akltPauliCore x *
          (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ))
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) * (akltPauliCore x).map (starRingEnd ℂ) * 1) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [hr, Matrix.one_mul, Matrix.mul_one]

/-- **Closed-form $L$-th power of the symmetry-twisted transfer matrix `akltTransferMat g`:**
for every $g \in \mathbb{Z}_2 \times \mathbb{Z}_2$ and every $L \in \mathbb{N}$,
$(T_g)^L = P_g + (-1/3)^L Q_g$. -/
theorem akltTransferMat_pow (g : TauCeti.KleinFour) (L : ℕ) :
    akltTransferMat g ^ L = akltSymFixedProj g + ((-1 / 3 : ℂ) ^ L) • akltSymSubProj g := by
  let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.kroneckerMap (· * ·) (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) 1
  let Udag : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.kroneckerMap (· * ·) (akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ 1
  have hU : Udag * U = 1 := by
    dsimp only [U, Udag]
    rw [← Matrix.mul_kronecker_mul, akltVirtRep_conjTranspose, akltVirtRep_mul_self,
      Matrix.mul_one, Matrix.one_kronecker_one]
  have hU' : U * Udag = 1 := kronecker_virt_conj_one g
  have hconj_pow : ∀ m : ℕ, akltTransferMat g ^ m = U * (akltTransferMat 1 ^ m) * Udag := by
    intro m; induction m with
    | zero => simp [hU']
    | succ m ih =>
      rw [pow_succ, ih, akltTransferMat_eq_conj_one g]
      change (U * akltTransferMat 1 ^ m * Udag) * (U * akltTransferMat 1 * Udag) =
        U * (akltTransferMat 1 ^ (m + 1)) * Udag
      calc (U * akltTransferMat 1 ^ m * Udag) * (U * akltTransferMat 1 * Udag)
          = U * akltTransferMat 1 ^ m * (Udag * U) * akltTransferMat 1 * Udag := by
            simp only [Matrix.mul_assoc]
        _ = U * (akltTransferMat 1 ^ (m + 1)) * Udag := by
            rw [hU, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]
  rw [hconj_pow L, akltTransferMat_one_pow L, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, kronecker_virt_conj_akltFixedProj g]
  congr 2
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU', kronecker_virt_conj_akltFixedProj g,
    akltSymSubProj_def]

private lemma norm_akltSymFixedProj_le (g : TauCeti.KleinFour) (p q : Fin 2 × Fin 2) :
    ‖akltSymFixedProj g p q‖ ≤ 1 / 2 := by
  obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases p with ⟨a, r⟩; rcases q with ⟨b, s⟩
  rcases h2 a₁ with rfl | rfl <;> rcases h2 b₁ with rfl | rfl <;>
    fin_cases a <;> fin_cases r <;> fin_cases b <;> fin_cases s <;>
    simp +decide [akltVirtRep_def]

private lemma akltSymFixedProj_diag (g : TauCeti.KleinFour) (p : Fin 2 × Fin 2) :
    akltSymFixedProj g p p =
      (1 / 2 : ℂ) * ((Complex.normSq ((akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2) : ℝ) :
        ℂ) := by
  rcases p with ⟨a, r⟩
  rw [akltSymFixedProj_apply, mul_assoc, Complex.star_def, mul_comm _ (starRingEnd ℂ _),
    Complex.normSq_eq_conj_mul_self]

private lemma norm_akltSymSubProj_entry_le_one (g : TauCeti.KleinFour)
    (p q : Fin 2 × Fin 2) : ‖akltSymSubProj g p q‖ ≤ 1 := by
  by_cases hpq : p = q
  · subst hpq
    rw [akltSymSubProj_apply, Matrix.one_apply_eq, akltSymFixedProj_diag]
    have hnsq : Complex.normSq ((akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2) = 0 ∨
        Complex.normSq ((akltVirtRep g : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2) = 1 := by
      obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
      have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases p with ⟨a, r⟩
      rcases h2 a₁ with rfl | rfl <;> rcases h2 b₁ with rfl | rfl <;>
        fin_cases a <;> fin_cases r <;>
        simp +decide [akltVirtRep_def]
    rcases hnsq with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  · rw [akltSymSubProj_apply, Matrix.one_apply_ne hpq, zero_sub, norm_neg]
    exact (norm_akltSymFixedProj_le g p q).trans (by norm_num)

/-- **Explicit exponential renormalization bound:** every entry of $(T_g)^L - P_g$ is bounded in
norm by $(1/3)^L$. -/
theorem norm_akltTransferMat_pow_sub_le (g : TauCeti.KleinFour) (L : ℕ)
    (p q : Fin 2 × Fin 2) :
    ‖(akltTransferMat g ^ L - akltSymFixedProj g) p q‖ ≤ (1 / 3 : ℝ) ^ L := by
  rw [akltTransferMat_pow, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, norm_mul,
    norm_pow]
  have hn : ‖(-1 / 3 : ℂ)‖ = (1 / 3 : ℝ) := by norm_num
  rw [hn]
  exact mul_le_of_le_one_right (by positivity) (norm_akltSymSubProj_entry_le_one g p q)

/-- **Exponential convergence of blocked AKLT symmetry transfer matrices:** as the block size
$L \to \infty$, $(T_g)^L \to P_g$ entrywise. -/
theorem tendsto_akltTransferMat_pow (g : TauCeti.KleinFour) (p q : Fin 2 × Fin 2) :
    Filter.Tendsto (fun L ↦ (akltTransferMat g ^ L) p q) Filter.atTop
      (nhds (akltSymFixedProj g p q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun L ↦ norm_akltTransferMat_pow_sub_le g L p q) ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

/-! ### 2. Multi-Site MPS Contraction Bridge and PBC Norm Formula -/

/-- **Exact $3^L$-configuration contraction bridge:** summing the symmetry-weighted bilinear product
of `mpsChain akltPauliCore L` and its complex conjugate over all $3^L$ spin configurations equals
the $((a, r), (b, s))$ entry of `(akltTransferMat g) ^ L`. -/
theorem sum_mpsChain_mul_star_eq_transferMat_pow (g : TauCeti.KleinFour) (L : ℕ)
    (a b r s : Fin 2) :
    (∑ x : Fin L → Fin 3,
      (∏ k : Fin L, akltPhysDiag g (x k)) *
        mpsChain akltPauliCore L x a b * star (mpsChain akltPauliCore L x r s)) =
      (akltTransferMat g ^ L) (a, r) (b, s) := by
  induction L generalizing b s with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mpsChain_zero, pow_zero, one_mul,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hab : a = b <;> by_cases hrs : r = s <;> simp [hab, hrs]
  | succ L ih =>
    let F : (Fin (L + 1) → Fin 3) → ℂ := fun x ↦
      (∏ k : Fin (L + 1), akltPhysDiag g (x k)) *
        mpsChain akltPauliCore (L + 1) x a b * star (mpsChain akltPauliCore (L + 1) x r s)
    let e : (Fin 3 × (Fin L → Fin 3)) ≃ (Fin (L + 1) → Fin 3) :=
      Fin.snocEquiv (fun _ : Fin (L + 1) ↦ Fin 3)
    have hsplit : ∑ x : Fin (L + 1) → Fin 3, F x =
        ∑ p : Fin 3 × (Fin L → Fin 3), F (e p) := (e.sum_comp F).symm
    change ∑ x : Fin (L + 1) → Fin 3, F x = _
    rw [hsplit, Fintype.sum_prod_type]
    have hterm (y : Fin 3) (x₀ : Fin L → Fin 3) :
        F (e (y, x₀)) =
        ∑ c : Fin 2, ∑ d : Fin 2,
          ((∏ k : Fin L, akltPhysDiag g (x₀ k)) *
            mpsChain akltPauliCore L x₀ a c * star (mpsChain akltPauliCore L x₀ r d)) *
          (akltPhysDiag g y * (akltPauliCore y c b * star (akltPauliCore y d s))) := by
      dsimp only [F, e]
      rw [Fin.snocEquiv_apply, Fin.prod_univ_castSucc]
      simp only [Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last, mpsChain_succ, Matrix.mul_apply,
        star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    trans ∑ c : Fin 2, ∑ d : Fin 2,
        (∑ x₀ : Fin L → Fin 3,
          (∏ k : Fin L, akltPhysDiag g (x₀ k)) *
            mpsChain akltPauliCore L x₀ a c * star (mpsChain akltPauliCore L x₀ r d)) *
        (∑ y : Fin 3, akltPhysDiag g y * (akltPauliCore y c b * star (akltPauliCore y d s)))
    · trans ∑ x₀ : Fin L → Fin 3, ∑ c : Fin 2, ∑ d : Fin 2,
          ((∏ k : Fin L, akltPhysDiag g (x₀ k)) *
            mpsChain akltPauliCore L x₀ a c * star (mpsChain akltPauliCore L x₀ r d)) *
          (∑ y : Fin 3, akltPhysDiag g y * (akltPauliCore y c b * star (akltPauliCore y d s)))
      · refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ ↦ (Finset.mul_sum _ _ _).symm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ ↦ (Finset.sum_mul _ _ _).symm
    · rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [ih]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [akltTransferMat_apply]

/-- Squared $\ell^2$ norm $\langle \Psi_{\mathrm{PBC}} \mid \Psi_{\mathrm{PBC}} \rangle =
\sum_x |\Psi_{\mathrm{PBC}}(x)|^2$ of the $n$-site periodic AKLT state (valued in $\mathbb{C}$). -/
noncomputable def akltPbcNormSq (n : ℕ) : ℂ :=
  ∑ x : Fin n → Fin 3, star (akltPbcAmp n x) * akltPbcAmp n x

/-- Definitional expansion of `akltPbcNormSq`. -/
lemma akltPbcNormSq_def (n : ℕ) :
    akltPbcNormSq n = ∑ x : Fin n → Fin 3, star (akltPbcAmp n x) * akltPbcAmp n x := rfl

/-- Evaluation of `akltPbcNormSq`. -/
@[simp, grind =] lemma akltPbcNormSq_apply (n : ℕ) :
    akltPbcNormSq n = ∑ x : Fin n → Fin 3, star (akltPbcAmp n x) * akltPbcAmp n x := rfl

/-- The squared norm of the $n$-site PBC AKLT state equals $\mathrm{Tr}(T_1^n)$. -/
theorem akltPbcNormSq_eq_trace_transferMat_pow (n : ℕ) :
    akltPbcNormSq n = (akltTransferMat 1 ^ n).trace := by
  rw [akltPbcNormSq_def, Matrix.trace, Fintype.sum_prod_type]
  simp only [akltPbcAmp_apply, Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h := sum_mpsChain_mul_star_eq_transferMat_pow 1 n a a r r
  simp only [akltPhysDiag_one, Finset.prod_const_one, one_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- **Closed-form PBC AKLT norm:** $\langle \Psi_{\mathrm{PBC}} \mid \Psi_{\mathrm{PBC}} \rangle =
1 + 3 (-1/3)^n$ for every $n \in \mathbb{N}$. -/
theorem akltPbcNormSq_eq (n : ℕ) :
    akltPbcNormSq n = 1 + 3 * (-1 / 3 : ℂ) ^ n := by
  rw [akltPbcNormSq_eq_trace_transferMat_pow, akltTransferMat_one_pow, Matrix.trace_add,
    Matrix.trace_smul, trace_akltFixedProj, trace_one_sub_akltFixedProj, smul_eq_mul, mul_comm]

/-- For every chain length $n \ge 2$, the PBC AKLT state has strictly nonzero norm
(`akltPbcNormSq n ≠ 0`; note at $n = 1$ all Pauli matrices are traceless so the $1$-site PBC loop
vanishes). -/
theorem akltPbcNormSq_ne_zero {n : ℕ} (hn : 2 ≤ n) : akltPbcNormSq n ≠ 0 := by
  rw [akltPbcNormSq_eq]
  intro h
  have hnorm : ‖(3 : ℂ) * (-1 / 3 : ℂ) ^ n‖ = 1 := by
    have heq : (3 : ℂ) * (-1 / 3 : ℂ) ^ n = -1 := by linear_combination h
    rw [heq]; simp
  have hlt : ‖(3 : ℂ) * (-1 / 3 : ℂ) ^ n‖ < 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [norm_mul, norm_pow]
    have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    have h13 : ‖(-1 / 3 : ℂ)‖ = (1 / 3 : ℝ) := by norm_num
    rw [h3, h13, pow_add]
    have hk : (1 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have h2 : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
    rw [h2]; linarith
  linarith

end TransferMatrix

/-! ### 3. Asymptotic Haegeman Fixed-Point Formula and Schmidt Spectrum -/

section FixedPointFormula

/-- Asymptotic fixed-point Haegeman SPT contraction:
$\mathcal{E}_{\infty}(V_1, V_3, \Lambda) = \mathrm{Tr}[V_3 V_1 V_3^\dagger V_1^\dagger \Lambda^4]
\mathrm{Tr}[\Lambda^4]$. -/
def haegemanFixedVal (V₁ V₃ Λ : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (V₃ * V₁ * V₃ᴴ * V₁ᴴ * Λ ^ 4).trace * (Λ ^ 4).trace

/-- Definitional expansion of `haegemanFixedVal`. -/
lemma haegemanFixedVal_def (V₁ V₃ Λ : Matrix (Fin 2) (Fin 2) ℂ) :
    haegemanFixedVal V₁ V₃ Λ = (V₃ * V₁ * V₃ᴴ * V₁ᴴ * Λ ^ 4).trace * (Λ ^ 4).trace := rfl

/-- Evaluation of `haegemanFixedVal`. -/
@[simp, grind =] lemma haegemanFixedVal_apply (V₁ V₃ Λ : Matrix (Fin 2) (Fin 2) ℂ) :
    haegemanFixedVal V₁ V₃ Λ = (V₃ * V₁ * V₃ᴴ * V₁ᴴ * Λ ^ 4).trace * (Λ ^ 4).trace := rfl

/-- **Commutation-sign Dichotomy:** if $V_1, V_3 \in U(2)$ satisfy
$V_3 V_1 = s \cdot V_1 V_3$ ($s \in \{+1, -1\}$), then
$\mathrm{Tr}[V_3 V_1 V_3^\dagger V_1^\dagger \Lambda^4]\, \mathrm{Tr}[\Lambda^4] =
s\, (\mathrm{Tr}[\Lambda^4])^2$. -/
theorem haegemanFixedVal_of_comm_sign {V₁ V₃ : Matrix (Fin 2) (Fin 2) ℂ}
    (hV₁ : V₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV₃ : V₃ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) (hcomm : V₃ * V₁ = s • (V₁ * V₃)) :
    haegemanFixedVal V₁ V₃ Λ = s * (Λ ^ 4).trace ^ 2 := by
  have h1 : V₁ * V₁ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV₁
  have h3 : V₃ * V₃ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV₃
  have hprod : V₃ * V₁ * V₃ᴴ * V₁ᴴ = s • 1 := by
    calc V₃ * V₁ * V₃ᴴ * V₁ᴴ
        = (s • (V₁ * V₃)) * V₃ᴴ * V₁ᴴ := by rw [hcomm]
      _ = s • (V₁ * (V₃ * V₃ᴴ) * V₁ᴴ) := by simp [Matrix.mul_assoc]
      _ = s • 1 := by rw [h3, Matrix.mul_one, h1]
  rw [haegemanFixedVal_def, hprod, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, sq]
  ring

/-- AKLT virtual Schmidt diagonal matrix $\Lambda = \frac{1}{\sqrt{2}} I_2$ ($\lambda_i =
1/\sqrt{2}$ for $i \in \{0, 1\}$). -/
noncomputable def akltSchmidt : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Definitional expansion of `akltSchmidt`. -/
lemma akltSchmidt_def :
    akltSchmidt = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- Fourth power of `akltSchmidt`: $\Lambda^4 = \frac{1}{4} I_2$. -/
@[simp] theorem akltSchmidt_pow_four :
    akltSchmidt ^ 4 = (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [akltSchmidt_def, smul_pow, one_pow]
  congr 1
  have hsq : (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  calc (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 4
      = ((((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2) ^ 2 := by ring
    _ = 1 / 4 := by rw [hsq]; norm_num

/-- Trace of $\Lambda^4$ for the AKLT Schmidt matrix equals $1/2$. -/
theorem trace_akltSchmidt_pow_four : (akltSchmidt ^ 4).trace = 1 / 2 := by
  rw [akltSchmidt_pow_four, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- For the AKLT virtual projective representation ($V_1 = \sigma_1$, $V_3 = \sigma_3$,
anticommuting with $s = -1$), the asymptotic Haegeman order parameter equals $-1/4$. -/
theorem haegemanFixedVal_aklt_eq_neg_one_fourth :
    haegemanFixedVal
      (akltVirtRep (Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2))) : Matrix (Fin 2) (Fin 2) ℂ)
      (akltVirtRep (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) : Matrix (Fin 2) (Fin 2) ℂ)
      akltSchmidt = -1 / 4 := by
  rw [haegemanFixedVal_of_comm_sign (akltVirtRep _).2 (akltVirtRep _).2 akltSchmidt (-1)]
  · rw [trace_akltSchmidt_pow_four]; norm_num
  · rw [neg_one_smul]; exact akltVirtRep_ofAdd_one_zero_mul_one_one

/-- For a trivial commuting symmetry phase ($V_1 = I_2$, $V_3 = I_2$, $s = +1$) with the same
Schmidt spectrum `akltSchmidt`, the asymptotic Haegeman order parameter equals $+1/4$. -/
theorem haegemanFixedVal_trivial_eq_one_fourth :
    haegemanFixedVal 1 1 akltSchmidt = 1 / 4 := by
  rw [haegemanFixedVal_of_comm_sign (Submonoid.one_mem _) (Submonoid.one_mem _) akltSchmidt 1]
  · rw [trace_akltSchmidt_pow_four]; norm_num
  · simp

end FixedPointFormula

/-! ### 4. Many-Body Blocked Haegeman SPT Order Parameter and Exact Transfer Contraction -/

section HaegemanManyBody

/-- Group element $g_1 = (1, 1) \in \mathbb{Z}_2 \times \mathbb{Z}_2$ ($V_1 = \sigma_1$). -/
abbrev akltG1 : TauCeti.KleinFour := Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2))

/-- Group element $g_2 = (0, 1) \in \mathbb{Z}_2 \times \mathbb{Z}_2$ ($V_2 = \sigma_2$). -/
abbrev akltG2 : TauCeti.KleinFour := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))

/-- Group element $g_3 = (1, 0) \in \mathbb{Z}_2 \times \mathbb{Z}_2$ ($V_3 = \sigma_3$). -/
abbrev akltG3 : TauCeti.KleinFour := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))

private lemma akltG3_mul_akltG1 : akltG3 * akltG1 = akltG2 := by decide

/-- Four-block concatenation `(x₁, x₂, x₃, x₄)` into a spin configuration on
`((L + L) + L) + M` sites. -/
def fourBlockConfig {L M : ℕ} (x₁ x₂ x₃ : Fin L → Fin 3) (x₄ : Fin M → Fin 3) :
    Fin (((L + L) + L) + M) → Fin 3 :=
  Fin.append (Fin.append (Fin.append x₁ x₂) x₃) x₄

/-- Definitional expansion of `fourBlockConfig`. -/
lemma fourBlockConfig_def {L M : ℕ} (x₁ x₂ x₃ : Fin L → Fin 3) (x₄ : Fin M → Fin 3) :
    fourBlockConfig x₁ x₂ x₃ x₄ = Fin.append (Fin.append (Fin.append x₁ x₂) x₃) x₄ := rfl

/-- Bijection between `((Fin L → Fin 3) × (Fin L → Fin 3) × (Fin L → Fin 3) × (Fin M → Fin 3))`
and `Fin (((L + L) + L) + M) → Fin 3` splitting a chain into three $L$-blocks and an $M$-site
buffer. -/
def fourBlockEquiv (L M : ℕ) :
    ((Fin L → Fin 3) × (Fin L → Fin 3) × (Fin L → Fin 3) × (Fin M → Fin 3)) ≃
      (Fin (((L + L) + L) + M) → Fin 3) where
  toFun q := fourBlockConfig q.1 q.2.1 q.2.2.1 q.2.2.2
  invFun x :=
    (fun i ↦ x (Fin.castAdd M (Fin.castAdd L (Fin.castAdd L i))),
     fun i ↦ x (Fin.castAdd M (Fin.castAdd L (Fin.natAdd L i))),
     fun i ↦ x (Fin.castAdd M (Fin.natAdd (L + L) i)),
     fun j ↦ x (Fin.natAdd ((L + L) + L) j))
  left_inv := by
    rintro ⟨x₁, x₂, x₃, x₄⟩
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_)
      (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)))
    · dsimp only [fourBlockConfig]; rw [Fin.append_left, Fin.append_left, Fin.append_left]
    · dsimp only [fourBlockConfig]; rw [Fin.append_left, Fin.append_left, Fin.append_right]
    · dsimp only [fourBlockConfig]; rw [Fin.append_left, Fin.append_right]
    · dsimp only [fourBlockConfig]; rw [Fin.append_right]
  right_inv x := by
    funext k
    dsimp only [fourBlockConfig]
    refine Fin.addCases (fun k₃ ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left]
      refine Fin.addCases (fun k₂ ↦ ?_) (fun i₃ ↦ ?_) k₃
      · rw [Fin.append_left]
        refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) k₂
        · rw [Fin.append_left]
        · rw [Fin.append_right]
      · rw [Fin.append_right]
    · rw [Fin.append_right]

/-- Coordinate swap $\mathbb{F}_{13}$ exchanging the first and third $L$-blocks on
`((L + L) + L) + M` sites while keeping the second $L$-block and $M$-site buffer fixed. -/
def haegemanSwap31 {L M : ℕ} (x : Fin (((L + L) + L) + M) → Fin 3) :
    Fin (((L + L) + L) + M) → Fin 3 :=
  let q := (fourBlockEquiv L M).symm x
  fourBlockConfig q.2.2.1 q.2.1 q.1 q.2.2.2

/-- Definitional expansion of `haegemanSwap31`. -/
lemma haegemanSwap31_def {L M : ℕ} (x : Fin (((L + L) + L) + M) → Fin 3) :
    haegemanSwap31 x =
      let q := (fourBlockEquiv L M).symm x
      fourBlockConfig q.2.2.1 q.2.1 q.1 q.2.2.2 := rfl

/-- Applying `haegemanSwap31` to `fourBlockConfig x₁ x₂ x₃ x₄` swaps `x₁` and `x₃`. -/
@[simp, grind =] lemma haegemanSwap31_fourBlockConfig {L M : ℕ}
    (x₁ x₂ x₃ : Fin L → Fin 3) (x₄ : Fin M → Fin 3) :
    haegemanSwap31 (fourBlockConfig x₁ x₂ x₃ x₄) = fourBlockConfig x₃ x₂ x₁ x₄ := by
  rw [haegemanSwap31_def]
  have h := (fourBlockEquiv L M).symm_apply_apply (x₁, x₂, x₃, x₄)
  change fourBlockConfig ((fourBlockEquiv L M).symm ((fourBlockEquiv L M) (x₁, x₂, x₃, x₄))).2.2.1
    ((fourBlockEquiv L M).symm ((fourBlockEquiv L M) (x₁, x₂, x₃, x₄))).2.1
    ((fourBlockEquiv L M).symm ((fourBlockEquiv L M) (x₁, x₂, x₃, x₄))).1
    ((fourBlockEquiv L M).symm ((fourBlockEquiv L M) (x₁, x₂, x₃, x₄))).2.2.2 = _
  rw [h]

/-- Many-body Haegeman SPT numerator $\langle \Psi \mid (U_3 \otimes U_3 \otimes I \otimes I)\,
\mathbb{F}_{13}\, (U_1 \otimes U_1 \otimes I \otimes I) \mid \Psi \rangle$ for an arbitrary state
amplitude $\Psi : (\mathrm{Fin}\,(((L + L) + L) + M) \to \mathrm{Fin}\,3) \to \mathbb{C}$. -/
def haegemanGenNumer (L M : ℕ) (Ψ : (Fin (((L + L) + L) + M) → Fin 3) → ℂ) : ℂ :=
  ∑ x₁ : Fin L → Fin 3, ∑ x₂ : Fin L → Fin 3, ∑ x₃ : Fin L → Fin 3, ∑ x₄ : Fin M → Fin 3,
    star (Ψ (fourBlockConfig x₃ x₂ x₁ x₄)) *
      ((∏ k : Fin L, akltPhysDiag akltG3 (x₃ k)) *
        (∏ k : Fin L, akltPhysDiag akltG3 (x₂ k)) *
        (∏ k : Fin L, akltPhysDiag akltG1 (x₁ k)) *
        (∏ k : Fin L, akltPhysDiag akltG1 (x₂ k))) *
      Ψ (fourBlockConfig x₁ x₂ x₃ x₄)

/-- Definitional expansion of `haegemanGenNumer`. -/
lemma haegemanGenNumer_def (L M : ℕ) (Ψ : (Fin (((L + L) + L) + M) → Fin 3) → ℂ) :
    haegemanGenNumer L M Ψ =
      ∑ x₁ : Fin L → Fin 3, ∑ x₂ : Fin L → Fin 3, ∑ x₃ : Fin L → Fin 3, ∑ x₄ : Fin M → Fin 3,
        star (Ψ (fourBlockConfig x₃ x₂ x₁ x₄)) *
          ((∏ k : Fin L, akltPhysDiag akltG3 (x₃ k)) *
            (∏ k : Fin L, akltPhysDiag akltG3 (x₂ k)) *
            (∏ k : Fin L, akltPhysDiag akltG1 (x₁ k)) *
            (∏ k : Fin L, akltPhysDiag akltG1 (x₂ k))) *
          Ψ (fourBlockConfig x₁ x₂ x₃ x₄) := rfl

/-- Normalized Haegeman SPT order parameter $\mathcal{E}_{L, M}(\Psi) =
\frac{\langle \Psi \mid (U_3 \otimes U_3 \otimes I \otimes I)\,\mathbb{F}_{13}\,
(U_1 \otimes U_1 \otimes I \otimes I) \mid \Psi \rangle}{\langle \Psi \mid \Psi \rangle}$ for a
general many-body amplitude $\Psi$. -/
noncomputable def haegemanGenOrder (L M : ℕ)
    (Ψ : (Fin (((L + L) + L) + M) → Fin 3) → ℂ) : ℂ :=
  haegemanGenNumer L M Ψ / ∑ x : Fin (((L + L) + L) + M) → Fin 3, star (Ψ x) * Ψ x

/-- Definitional expansion of `haegemanGenOrder`. -/
lemma haegemanGenOrder_def (L M : ℕ) (Ψ : (Fin (((L + L) + L) + M) → Fin 3) → ℂ) :
    haegemanGenOrder L M Ψ =
      haegemanGenNumer L M Ψ / ∑ x : Fin (((L + L) + L) + M) → Fin 3, star (Ψ x) * Ψ x := rfl

/-- Evaluation of `haegemanGenOrder`. -/
@[simp, grind =] lemma haegemanGenOrder_apply (L M : ℕ)
    (Ψ : (Fin (((L + L) + L) + M) → Fin 3) → ℂ) :
    haegemanGenOrder L M Ψ =
      haegemanGenNumer L M Ψ / ∑ x : Fin (((L + L) + L) + M) → Fin 3, star (Ψ x) * Ψ x := rfl

/-- Exact many-body Haegeman SPT numerator on the $((L + L) + L) + M$-site PBC AKLT state. -/
noncomputable def haegemanPbcNumer (L M : ℕ) : ℂ :=
  haegemanGenNumer L M (akltPbcAmp (((L + L) + L) + M))

/-- Definitional expansion of `haegemanPbcNumer`. -/
lemma haegemanPbcNumer_def (L M : ℕ) :
    haegemanPbcNumer L M = haegemanGenNumer L M (akltPbcAmp (((L + L) + L) + M)) := rfl

/-- Normalized many-body Haegeman SPT order parameter $\mathcal{E}_{L, M}^{\mathrm{PBC}}$ on the
$((L + L) + L) + M$-site periodic AKLT state. -/
noncomputable def haegemanPbcOrder (L M : ℕ) : ℂ :=
  haegemanGenOrder L M (akltPbcAmp (((L + L) + L) + M))

/-- Definitional expansion of `haegemanPbcOrder`. -/
lemma haegemanPbcOrder_def (L M : ℕ) :
    haegemanPbcOrder L M = haegemanGenOrder L M (akltPbcAmp (((L + L) + L) + M)) := rfl

/-- Explicit quotient formula `haegemanPbcOrder L M = haegemanPbcNumer L M / akltPbcNormSq _`. -/
@[simp, grind =] lemma haegemanPbcOrder_eq_div (L M : ℕ) :
    haegemanPbcOrder L M = haegemanPbcNumer L M / akltPbcNormSq (((L + L) + L) + M) := rfl

/-- Four-tensor contraction functional mapping four $4 \times 4$ transfer matrices
$(A_1, A_2, A_3, A_4)$ to the scalar network contraction induced by $\mathbb{F}_{13}$ and periodic
trace closure. -/
def fourBlockContract (A₁ A₂ A₃ A₄ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℂ :=
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
    ∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2,
      A₁ (a, r) (b, s) * A₂ (b, q) (c, r) * A₃ (c, p) (d, q) * A₄ (d, s) (a, p)

/-- Definitional expansion of `fourBlockContract`. -/
lemma fourBlockContract_def (A₁ A₂ A₃ A₄ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    fourBlockContract A₁ A₂ A₃ A₄ =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        ∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2,
          A₁ (a, r) (b, s) * A₂ (b, q) (c, r) * A₃ (c, p) (d, q) * A₄ (d, s) (a, p) := rfl

private lemma trace_mul_four {R : Type*} [CommSemiring R]
    (M₁ M₂ M₃ M₄ : Matrix (Fin 2) (Fin 2) R) :
    (M₁ * M₂ * M₃ * M₄).trace =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        M₁ a b * M₂ b c * M₃ c d * M₄ d a := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  trans ∑ c : Fin 2, ∑ d : Fin 2, ∑ b : Fin 2, M₁ a b * M₂ b c * M₃ c d * M₄ d a
  · rw [Finset.sum_comm]
  · trans ∑ c : Fin 2, ∑ b : Fin 2, ∑ d : Fin 2, M₁ a b * M₂ b c * M₃ c d * M₄ d a
    · refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
    · exact Finset.sum_comm

private lemma sum_four_factor {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype ι₃] [Fintype ι₄]
    (f₁ : ι₁ → ℂ) (f₂ : ι₂ → ℂ) (f₃ : ι₃ → ℂ) (f₄ : ι₄ → ℂ) :
    (∑ x₁ : ι₁, ∑ x₂ : ι₂, ∑ x₃ : ι₃, ∑ x₄ : ι₄, f₁ x₁ * f₂ x₂ * f₃ x₃ * f₄ x₄) =
      (∑ x₁ : ι₁, f₁ x₁) * (∑ x₂ : ι₂, f₂ x₂) * (∑ x₃ : ι₃, f₃ x₃) * (∑ x₄ : ι₄, f₄ x₄) := by
  calc (∑ x₁ : ι₁, ∑ x₂ : ι₂, ∑ x₃ : ι₃, ∑ x₄ : ι₄, (f₁ x₁ * f₂ x₂ * f₃ x₃) * f₄ x₄)
      = ∑ x₁ : ι₁, ∑ x₂ : ι₂, ∑ x₃ : ι₃, (f₁ x₁ * f₂ x₂ * f₃ x₃) * (∑ x₄ : ι₄, f₄ x₄) := by
        refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
          Finset.sum_congr rfl fun x₃ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ x₁ : ι₁, ∑ x₂ : ι₂, ∑ x₃ : ι₃, (f₁ x₁ * f₂ x₂) * f₃ x₃) * (∑ x₄ : ι₄, f₄ x₄) := by
        simp_rw [← Finset.sum_mul]
    _ = ((∑ x₁ : ι₁, ∑ x₂ : ι₂, f₁ x₁ * f₂ x₂) * (∑ x₃ : ι₃, f₃ x₃)) * (∑ x₄ : ι₄, f₄ x₄) := by
        congr 1
        trans ∑ x₁ : ι₁, ∑ x₂ : ι₂, (f₁ x₁ * f₂ x₂) * (∑ x₃ : ι₃, f₃ x₃)
        · exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
            (Finset.mul_sum _ _ _).symm
        · simp_rw [← Finset.sum_mul]
    _ = (((∑ x₁ : ι₁, f₁ x₁) * (∑ x₂ : ι₂, f₂ x₂)) * (∑ x₃ : ι₃, f₃ x₃)) *
          (∑ x₄ : ι₄, f₄ x₄) := by
        congr 2
        trans ∑ x₁ : ι₁, f₁ x₁ * (∑ x₂ : ι₂, f₂ x₂)
        · exact Finset.sum_congr rfl fun x₁ _ ↦ (Finset.mul_sum _ _ _).symm
        · exact (Finset.sum_mul _ _ _).symm

/-- **Exact Transfer-Matrix Contraction Theorem:** the many-body Haegeman SPT numerator on all
$3^{3L + M}$ spin configurations equals `fourBlockContract` applied to
`((T_{g₁})^L, (T_{g₂})^L, (T_{g₃})^L, (T_1)^M)`. -/
theorem haegemanPbcNumer_eq_transferContraction (L M : ℕ) :
    haegemanPbcNumer L M =
      fourBlockContract
        (akltTransferMat akltG1 ^ L)
        (akltTransferMat akltG2 ^ L)
        (akltTransferMat akltG3 ^ L)
        (akltTransferMat 1 ^ M) := by
  rw [haegemanPbcNumer_def, haegemanGenNumer_def, fourBlockContract_def]
  have hchain {x₁ x₂ x₃ : Fin L → Fin 3} {x₄ : Fin M → Fin 3} :
      akltPbcAmp (((L + L) + L) + M) (fourBlockConfig x₁ x₂ x₃ x₄) =
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
          mpsChain akltPauliCore L x₁ a b * mpsChain akltPauliCore L x₂ b c *
            mpsChain akltPauliCore L x₃ c d * mpsChain akltPauliCore M x₄ d a := by
    rw [akltPbcAmp_apply, fourBlockConfig_def, mpsChain_append, mpsChain_append, mpsChain_append]
    exact trace_mul_four _ _ _ _
  have hg2 (x₂ : Fin L → Fin 3) :
      (∏ k : Fin L, akltPhysDiag akltG3 (x₂ k)) * (∏ k : Fin L, akltPhysDiag akltG1 (x₂ k)) =
        ∏ k : Fin L, akltPhysDiag akltG2 (x₂ k) := by
    rw [← Finset.prod_mul_distrib, ← akltG3_mul_akltG1]
    exact Finset.prod_congr rfl fun k _ ↦ (akltPhysDiag_mul akltG3 akltG1 (x₂ k)).symm
  have h1 (x₄ : Fin M → Fin 3) : (∏ k : Fin M, akltPhysDiag 1 (x₄ k)) = 1 := by simp
  let G (x₁ x₂ x₃ : Fin L → Fin 3) (x₄ : Fin M → Fin 3)
      (u : (Fin 2 × Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2 × Fin 2)) : ℂ :=
    ((∏ k : Fin L, akltPhysDiag akltG1 (x₁ k)) *
      mpsChain akltPauliCore L x₁ u.2.1 u.2.2.1 *
      star (mpsChain akltPauliCore L x₁ u.1.2.2.1 u.1.2.2.2)) *
    ((∏ k : Fin L, akltPhysDiag akltG2 (x₂ k)) *
      mpsChain akltPauliCore L x₂ u.2.2.1 u.2.2.2.1 *
      star (mpsChain akltPauliCore L x₂ u.1.2.1 u.1.2.2.1)) *
    ((∏ k : Fin L, akltPhysDiag akltG3 (x₃ k)) *
      mpsChain akltPauliCore L x₃ u.2.2.2.1 u.2.2.2.2 *
      star (mpsChain akltPauliCore L x₃ u.1.1 u.1.2.1)) *
    ((∏ k : Fin M, akltPhysDiag 1 (x₄ k)) *
      mpsChain akltPauliCore M x₄ u.2.2.2.2 u.2.1 *
      star (mpsChain akltPauliCore M x₄ u.1.2.2.2 u.1.1))
  have hPointwise (x₁ x₂ x₃ : Fin L → Fin 3) (x₄ : Fin M → Fin 3) :
      star (akltPbcAmp (((L + L) + L) + M) (fourBlockConfig x₃ x₂ x₁ x₄)) *
        ((∏ k : Fin L, akltPhysDiag akltG3 (x₃ k)) *
          (∏ k : Fin L, akltPhysDiag akltG3 (x₂ k)) *
          (∏ k : Fin L, akltPhysDiag akltG1 (x₁ k)) *
          (∏ k : Fin L, akltPhysDiag akltG1 (x₂ k))) *
        akltPbcAmp (((L + L) + L) + M) (fourBlockConfig x₁ x₂ x₃ x₄) =
      ∑ u, G x₁ x₂ x₃ x₄ u := by
    dsimp only [G]
    have hprod2 : (∏ k : Fin L, akltPhysDiag akltG3 (x₃ k)) *
        (∏ k : Fin L, akltPhysDiag akltG3 (x₂ k)) *
        (∏ k : Fin L, akltPhysDiag akltG1 (x₁ k)) *
        (∏ k : Fin L, akltPhysDiag akltG1 (x₂ k)) =
      (∏ k : Fin L, akltPhysDiag akltG3 (x₃ k)) *
        (∏ k : Fin L, akltPhysDiag akltG2 (x₂ k)) *
        (∏ k : Fin L, akltPhysDiag akltG1 (x₁ k)) := by
      rw [← hg2 x₂]; ring
    rw [hprod2, hchain, hchain, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Fintype.sum_prod_type, h1 x₄, one_mul, star_sum, star_mul', Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  simp_rw [hPointwise]
  have hcomm4 :
      (∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, ∑ u, G x₁ x₂ x₃ x₄ u) =
        ∑ u, ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, G x₁ x₂ x₃ x₄ u := by
    trans ∑ x₁, ∑ x₂, ∑ x₃, ∑ u, ∑ x₄, G x₁ x₂ x₃ x₄ u
    · refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
        Finset.sum_congr rfl fun x₃ _ ↦ Finset.sum_comm
    trans ∑ x₁, ∑ x₂, ∑ u, ∑ x₃, ∑ x₄, G x₁ x₂ x₃ x₄ u
    · refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_comm
    trans ∑ x₁, ∑ u, ∑ x₂, ∑ x₃, ∑ x₄, G x₁ x₂ x₃ x₄ u
    · refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_comm
    exact Finset.sum_comm
  rw [hcomm4]
  dsimp only [G]
  simp_rw [sum_four_factor, sum_mpsChain_mul_star_eq_transferMat_pow]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_prod_type]

/-- Algebraic expansion of `fourBlockContract` when each argument is decomposed as `P + R`. -/
private lemma fourBlockContract_akltTransferMat_pow_eq (L M : ℕ) :
    fourBlockContract
        (akltTransferMat akltG1 ^ L)
        (akltTransferMat akltG2 ^ L)
        (akltTransferMat akltG3 ^ L)
        (akltTransferMat 1 ^ M) =
      -1 / 4 + (3 / 4 : ℂ) * (-1 / 3 : ℂ) ^ (L + M) +
        (3 / 4 : ℂ) * (-1 / 3 : ℂ) ^ (L + L) +
        (3 / 2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + M) +
        (1 / 2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + L) +
        (3 / 4 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + L + M) := by
  let x : ℂ := (-1 / 3 : ℂ) ^ L
  let y : ℂ := (-1 / 3 : ℂ) ^ M
  have hx2 : x * x = (-1 / 3 : ℂ) ^ (L + L) := (pow_add _ L L).symm
  have hxy : x * y = (-1 / 3 : ℂ) ^ (L + M) := (pow_add _ L M).symm
  have hx2y : x ^ 2 * y = (-1 / 3 : ℂ) ^ (L + L + M) := by
    rw [sq, hx2, ← pow_add]
  have hx3 : x ^ 3 = (-1 / 3 : ℂ) ^ (L + L + L) := by
    calc x ^ 3 = (x * x) * x := by ring
      _ = (-1 / 3 : ℂ) ^ (L + L + L) := by rw [hx2, ← pow_add]
  have hx3y : x ^ 3 * y = (-1 / 3 : ℂ) ^ (L + L + L + M) := by
    calc x ^ 3 * y = (x * x) * x * y := by ring
      _ = (-1 / 3 : ℂ) ^ (L + L + L + M) := by rw [hx2, ← pow_add, ← pow_add]
  rw [akltTransferMat_pow, akltTransferMat_pow, akltTransferMat_pow, akltTransferMat_one_pow,
    fourBlockContract_def]
  change (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
      ∑ p : Fin 2, ∑ q : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2,
        (akltSymFixedProj akltG1 + x • akltSymSubProj akltG1) (a, r) (b, s) *
          (akltSymFixedProj akltG2 + x • akltSymSubProj akltG2) (b, q) (c, r) *
          (akltSymFixedProj akltG3 + x • akltSymSubProj akltG3) (c, p) (d, q) *
          (akltFixedProj + y • (1 - akltFixedProj)) (d, s) (a, p)) = _
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, Prod.mk.injEq, akltSymSubProj_apply, akltSymFixedProj_apply,
    akltFixedProj_apply, akltVirtRep_ofAdd_one_one, akltVirtRep_ofAdd_zero_one,
    akltVirtRep_ofAdd_one_zero, pauliMat_apply, pauliXMat_apply_zero_zero,
    pauliXMat_apply_zero_one, pauliXMat_apply_one_zero, pauliXMat_apply_one_one,
    pauliYMat_apply_zero_zero, pauliYMat_apply_zero_one, pauliYMat_apply_one_zero,
    pauliYMat_apply_one_one, pauliZMat_apply_zero_zero, pauliZMat_apply_zero_one,
    pauliZMat_apply_one_zero, pauliZMat_apply_one_one, Complex.ofReal_zero, Complex.ofReal_one,
    Complex.ofReal_neg, Complex.star_def, Complex.conj_I, map_zero, map_one, map_neg,
    smul_eq_mul, and_self, and_false, false_and, ↓reduceIte,
    (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0))]
  rw [← hx2, ← hxy, ← hx2y, ← hx3, ← hx3y]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI2]
  ring

/-- **Closed-form polynomial formula for `haegemanPbcNumer L M`:** -/
theorem haegemanPbcNumer_eq (L M : ℕ) :
    haegemanPbcNumer L M =
      -1 / 4 + (3 / 4 : ℂ) * (-1 / 3 : ℂ) ^ (L + M) +
        (3 / 4 : ℂ) * (-1 / 3 : ℂ) ^ (L + L) +
        (3 / 2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + M) +
        (1 / 2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + L) +
        (3 / 4 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + L + M) := by
  rw [haegemanPbcNumer_eq_transferContraction, fourBlockContract_akltTransferMat_pow_eq]

/-- Evaluating `fourBlockContract` at the four asymptotic symmetry fixed points
`(akltSymFixedProj akltG1, akltSymFixedProj akltG2, akltSymFixedProj akltG3, akltFixedProj)`
yields $-1/4$ (matching `haegemanFixedVal_aklt_eq_neg_one_fourth`). -/
theorem fourBlockContract_akltSymFixedProj :
    fourBlockContract
      (akltSymFixedProj akltG1) (akltSymFixedProj akltG2) (akltSymFixedProj akltG3)
      akltFixedProj = -1 / 4 := by
  rw [fourBlockContract_def]
  simp only [Fin.sum_univ_two, akltSymFixedProj_apply, akltFixedProj_apply,
    akltVirtRep_ofAdd_one_one, akltVirtRep_ofAdd_zero_one, akltVirtRep_ofAdd_one_zero,
    pauliMat_apply]
  have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  norm_num
  linear_combination (1 / 4 : ℂ) * hI2

private lemma norm_haegemanPbcNumer_sub_le (L : ℕ) :
    ‖haegemanPbcNumer L L - (-1 / 4 : ℂ)‖ ≤ 5 * (1 / 3 : ℝ) ^ (L + L) := by
  have hsub : haegemanPbcNumer L L - (-1 / 4 : ℂ) =
      (3 / 2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L) + (2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + L) +
        (3 / 4 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + L + L) := by
    rw [haegemanPbcNumer_eq]; ring
  rw [hsub]
  have ht : ‖(3 / 2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L) + (2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + L) +
        (3 / 4 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + L + L)‖ ≤
      ‖(3 / 2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L)‖ + ‖(2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + L)‖ +
        ‖(3 / 4 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + L + L)‖ := by
    refine (norm_add_le _ _).trans ?_
    linarith [norm_add_le ((3 / 2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L))
      ((2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + L))]
  have hn1 : ‖(3 / 2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L)‖ = (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ (L + L) := by
    rw [norm_mul, norm_pow]; norm_num
  have hn2 : ‖(2 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + L)‖ ≤ 2 * (1 / 3 : ℝ) ^ (L + L) := by
    rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
      show ‖(-1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num, pow_add]
    have hle : (1 / 3 : ℝ) ^ L ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hpos : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (L + L) := by positivity
    nlinarith
  have hn3 : ‖(3 / 4 : ℂ) * (-1 / 3 : ℂ) ^ (L + L + L + L)‖ ≤
      (3 / 4 : ℝ) * (1 / 3 : ℝ) ^ (L + L) := by
    rw [norm_mul, norm_pow, show ‖(3 / 4 : ℂ)‖ = 3 / 4 by norm_num,
      show ‖(-1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num,
      show L + L + L + L = (L + L) + (L + L) by omega, pow_add]
    have hle : (1 / 3 : ℝ) ^ (L + L) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hpos : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (L + L) := by positivity
    nlinarith
  have hpos : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (L + L) := by positivity
  linarith

/-- **Asymptotic convergence of the Haegeman SPT numerator (`haegemanPbcNumer L L → -1/4`):** -/
theorem tendsto_haegemanPbcNumer :
    Filter.Tendsto (fun L ↦ haegemanPbcNumer L L) Filter.atTop (nhds (-1 / 4 : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) norm_haegemanPbcNumer_sub_le ?_
  have hsub : Filter.Tendsto (fun L : ℕ ↦ L + L) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun L hL ↦ by omega⟩
  have hpow : Filter.Tendsto (fun L : ℕ ↦ (1 / 3 : ℝ) ^ (L + L)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp hsub
  simpa using tendsto_const_nhds.mul hpow

/-- **Exact many-body convergence of the Haegeman SPT order parameter (`haegemanPbcOrder L L →
-1/4`):** as block size $L \to \infty$, the normalized many-body expectation value
$\mathcal{E}_{L,L}^{\mathrm{PBC}}$ converges to $-1/4$. -/
theorem tendsto_haegemanPbcOrder :
    Filter.Tendsto (fun L ↦ haegemanPbcOrder L L) Filter.atTop (nhds (-1 / 4 : ℂ)) := by
  have hden : Filter.Tendsto (fun L ↦ akltPbcNormSq (((L + L) + L) + L)) Filter.atTop
      (nhds (1 : ℂ)) := by
    have hpow : Filter.Tendsto (fun L : ℕ ↦ (-1 / 3 : ℂ) ^ (((L + L) + L) + L))
        Filter.atTop (nhds (0 : ℂ)) := by
      have hsub : Filter.Tendsto (fun L : ℕ ↦ ((L + L) + L) + L) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun L hL ↦ by omega⟩
      exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)).comp hsub
    have hmul : Filter.Tendsto (fun L : ℕ ↦ (3 : ℂ) * (-1 / 3 : ℂ) ^ (((L + L) + L) + L))
        Filter.atTop (nhds ((3 : ℂ) * 0)) := tendsto_const_nhds.mul hpow
    have hadd : Filter.Tendsto (fun L : ℕ ↦ (1 : ℂ) + (3 : ℂ) * (-1 / 3 : ℂ) ^ (((L + L) + L) + L))
        Filter.atTop (nhds ((1 : ℂ) + (3 : ℂ) * 0)) := tendsto_const_nhds.add hmul
    simp only [mul_zero, add_zero] at hadd
    exact hadd.congr fun L ↦ (akltPbcNormSq_eq (((L + L) + L) + L)).symm
  have hquot := tendsto_haegemanPbcNumer.div hden one_ne_zero
  simp only [div_one] at hquot
  exact hquot.congr fun L ↦ (haegemanPbcOrder_eq_div L L).symm

/-- **Correctly rescaled Haegeman SPT order parameter (`4 * haegemanPbcOrder L L → -1`):**
multiplying $\mathcal{E}_{L,L}^{\mathrm{PBC}}$ by $4 = (\mathrm{Tr}[\Lambda^4])^{-2}$ converges
to $-1$. -/
theorem tendsto_four_mul_haegemanPbcOrder :
    Filter.Tendsto (fun L ↦ (4 : ℂ) * haegemanPbcOrder L L) Filter.atTop (nhds (-1 : ℂ)) := by
  have h : Filter.Tendsto (fun L ↦ (4 : ℂ) * haegemanPbcOrder L L) Filter.atTop
      (nhds ((4 : ℂ) * (-1 / 4 : ℂ))) := tendsto_const_nhds.mul tendsto_haegemanPbcOrder
  simpa [show (4 : ℂ) * (-1 / 4 : ℂ) = -1 by norm_num] using h

/-- **Prefactor comparison ($4$ vs. $16$) for the Haegeman SPT order parameter:**
1. With the AKLT Schmidt matrix $\Lambda = \frac{1}{\sqrt{2}} I_2$, $\mathrm{Tr}[\Lambda^4] = 1/2$
   and $(\mathrm{Tr}[\Lambda^4])^2 = 1/4$, so $4\,\mathcal{E}_\infty = -1$ whereas
   $16\,\mathcal{E}_\infty = -4 \ne -1$;
2. At finite block length $L = M = 10$ ($40$ sites), $\|(16 : \mathbb{C}) \cdot
   \mathcal{E}_{10, 10}^{\mathrm{PBC}} - (-4)\| < 1/100$, hence
   $|(16 \cdot \mathcal{E}_{10, 10}^{\mathrm{PBC}}).re - (-1)| > 2$ and
   $(16 : \mathbb{C}) \cdot \mathcal{E}_{10, 10}^{\mathrm{PBC}} \ne -1$. -/
theorem erratum5_haegeman_prefactor_four_vs_sixteen :
    ((akltSchmidt ^ 4).trace = 1 / 2 ∧ (akltSchmidt ^ 4).trace ^ 2 = 1 / 4) ∧
    ((4 : ℂ) * haegemanFixedVal
        (akltVirtRep akltG1 : Matrix (Fin 2) (Fin 2) ℂ)
        (akltVirtRep akltG3 : Matrix (Fin 2) (Fin 2) ℂ) akltSchmidt = -1 ∧
      (16 : ℂ) * haegemanFixedVal
        (akltVirtRep akltG1 : Matrix (Fin 2) (Fin 2) ℂ)
        (akltVirtRep akltG3 : Matrix (Fin 2) (Fin 2) ℂ) akltSchmidt = -4 ∧
      (16 : ℂ) * haegemanFixedVal
        (akltVirtRep akltG1 : Matrix (Fin 2) (Fin 2) ℂ)
        (akltVirtRep akltG3 : Matrix (Fin 2) (Fin 2) ℂ) akltSchmidt ≠ -1) ∧
    (‖(16 : ℂ) * haegemanPbcOrder 10 10 - (-4 : ℂ)‖ < 1 / 100 ∧
      |((16 : ℂ) * haegemanPbcOrder 10 10).re - (-1 : ℝ)| > 2 ∧
      (16 : ℂ) * haegemanPbcOrder 10 10 ≠ -1) := by
  have htr : (akltSchmidt ^ 4).trace = 1 / 2 := trace_akltSchmidt_pow_four
  have htr2 : (akltSchmidt ^ 4).trace ^ 2 = 1 / 4 := by rw [htr]; norm_num
  have hfix : haegemanFixedVal
      (akltVirtRep akltG1 : Matrix (Fin 2) (Fin 2) ℂ)
      (akltVirtRep akltG3 : Matrix (Fin 2) (Fin 2) ℂ) akltSchmidt = -1 / 4 :=
    haegemanFixedVal_aklt_eq_neg_one_fourth
  have hnum10_err : ‖haegemanPbcNumer 10 10 - (-1 / 4 : ℂ)‖ ≤ 5 * (1 / 3 : ℝ) ^ 20 :=
    norm_haegemanPbcNumer_sub_le 10
  have hp20 : (1 / 3 : ℝ) ^ 20 ≤ 1 / 100000 := by
    have h4 : (1 / 3 : ℝ) ^ 4 = 1 / 81 := by norm_num
    calc (1 / 3 : ℝ) ^ 20 = ((1 / 3 : ℝ) ^ 4) ^ 5 := by ring
      _ = (1 / 81 : ℝ) ^ 5 := by rw [h4]
      _ ≤ 1 / 100000 := by norm_num
  have hp40 : (1 / 3 : ℝ) ^ 40 ≤ 1 / 100000 := by
    calc (1 / 3 : ℝ) ^ 40 = ((1 / 3 : ℝ) ^ 20) * ((1 / 3 : ℝ) ^ 20) := by ring
      _ ≤ (1 / 100000 : ℝ) * 1 := by
        gcongr; exact hp20.trans (by norm_num)
      _ = 1 / 100000 := by norm_num
  let D : ℂ := akltPbcNormSq (((10 + 10) + 10) + 10)
  have hD_err : ‖D - 1‖ = 3 * (1 / 3 : ℝ) ^ 40 := by
    have hD_sub : D - 1 = 3 * (-1 / 3 : ℂ) ^ 40 := by
      dsimp only [D]; rw [akltPbcNormSq_eq 40]; ring
    rw [hD_sub, norm_mul, norm_pow]; norm_num
  have hD_lb : (1 / 2 : ℝ) ≤ ‖D‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖D‖ ≤ ‖(1 : ℂ) - D‖ := norm_sub_norm_le (1 : ℂ) D
    rw [norm_one, norm_sub_rev, hD_err] at htri
    linarith
  have hD_ne : D ≠ 0 := by intro h0; rw [h0, norm_zero] at hD_lb; linarith
  have herr10 : ‖(16 : ℂ) * haegemanPbcOrder 10 10 - (-4 : ℂ)‖ < 1 / 100 := by
    have hdiff_eq : (16 : ℂ) * haegemanPbcOrder 10 10 - (-4 : ℂ) =
        ((16 : ℂ) * (haegemanPbcNumer 10 10 - (-1 / 4 : ℂ)) + (4 : ℂ) * (D - 1)) / D := by
      rw [haegemanPbcOrder_eq_div]
      change (16 : ℂ) * (haegemanPbcNumer 10 10 / D) - (-4 : ℂ) = _
      field_simp [hD_ne]; ring
    rw [hdiff_eq, norm_div]
    have hnum_le : ‖(16 : ℂ) * (haegemanPbcNumer 10 10 - (-1 / 4 : ℂ)) + (4 : ℂ) * (D - 1)‖ ≤
        16 * (5 * (1 / 3 : ℝ) ^ 20) + 4 * (3 * (1 / 3 : ℝ) ^ 40) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hD_err]
      have h16 : ‖(16 : ℂ)‖ = 16 := by norm_num
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [h16, h4]; linarith
    have hdiv_le :
        ‖(16 : ℂ) * (haegemanPbcNumer 10 10 - (-1 / 4 : ℂ)) + (4 : ℂ) * (D - 1)‖ / ‖D‖ ≤
          2 * (16 * (5 * (1 / 3 : ℝ) ^ 20) + 4 * (3 * (1 / 3 : ℝ) ^ 40)) := by
      rw [div_le_iff₀ (by linarith : 0 < ‖D‖)]
      have hpos : 0 ≤ 16 * (5 * (1 / 3 : ℝ) ^ 20) + 4 * (3 * (1 / 3 : ℝ) ^ 40) := by positivity
      nlinarith
    linarith
  have hre10 : |((16 : ℂ) * haegemanPbcOrder 10 10).re - (-1 : ℝ)| > 2 := by
    have hre_diff : |((16 : ℂ) * haegemanPbcOrder 10 10).re - (-4 : ℝ)| < 1 / 100 := by
      have hle : |((16 : ℂ) * haegemanPbcOrder 10 10 - (-4 : ℂ)).re| ≤
          ‖(16 : ℂ) * haegemanPbcOrder 10 10 - (-4 : ℂ)‖ := Complex.abs_re_le_norm _
      simpa using hle.trans_lt herr10
    rw [abs_lt] at hre_diff
    rw [gt_iff_lt, lt_abs]
    right; linarith
  have hne10 : (16 : ℂ) * haegemanPbcOrder 10 10 ≠ -1 := by
    intro heq; rw [heq] at hre10; norm_num at hre10
  refine ⟨⟨htr, htr2⟩, ⟨by rw [hfix]; norm_num, by rw [hfix]; norm_num, by rw [hfix]; norm_num⟩,
    ⟨herr10, hre10, hne10⟩⟩

end HaegemanManyBody

/-! ### 5. Gauge Invariance under Non-TI $U(2)$ Gauge Freedom -/

section GaugeInvariance

/-- Uniform bond-rank-$2$ tensor-train decomposition built from the translationally invariant
Pauli-basis AKLT cores `akltPauliCore`, whose `uniformTraceEval` reproduces `akltPbcAmp n`. -/
noncomputable def akltPbcUniformTT (n : ℕ) :
    TensorTrain.TTDecomposition n (fun _ ↦ 3) (fun _ ↦ 2) ℂ where
  cores _ α s β := akltPauliCore s α β

/-- Definitional expansion of `akltPbcUniformTT`. -/
lemma akltPbcUniformTT_def (n : ℕ) :
    akltPbcUniformTT n = ⟨fun _ α s β ↦ akltPauliCore s α β⟩ := rfl

/-- Entrywise evaluation of `akltPbcUniformTT`. -/
@[simp, grind =] lemma cores_akltPbcUniformTT (n : ℕ) (p : Fin n) (α : Fin 2) (s : Fin 3)
    (β : Fin 2) : (akltPbcUniformTT n).cores p α s β = akltPauliCore s α β := rfl

private lemma prefixMat_akltPbcUniformTT (n : ℕ) (k : ℕ) (hk : k ≤ n) (x : Fin n → Fin 3) :
    (akltPbcUniformTT n).prefixMat k hk x =
      mpsChain akltPauliCore k (fun j ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [TensorTrain.TTDecomposition.prefixMat_succ, ih (Nat.le_of_succ_le hk), mpsChain_succ]
    have hinit : Fin.init (fun j : Fin (k + 1) ↦ x ⟨j.1, lt_of_lt_of_le j.2 hk⟩) =
        fun j : Fin k ↦ x ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ := rfl
    have hslice : (akltPbcUniformTT n).slice ⟨k, hk⟩ (x ⟨k, hk⟩) =
        akltPauliCore (x ⟨k, hk⟩) := by
      ext α β
      rw [TensorTrain.TTDecomposition.slice_apply, cores_akltPbcUniformTT]
    rw [hinit, hslice]; rfl

/-- Periodic trace evaluation `uniformTraceEval` of `akltPbcUniformTT n` coincides with
`akltPbcAmp n`. -/
theorem uniformTraceEval_akltPbcUniformTT (n : ℕ) :
    uniformTraceEval (akltPbcUniformTT n) = akltPbcAmp n := by
  funext x
  rw [uniformTraceEval_def, prefixMat_akltPbcUniformTT, akltPbcAmp_def]

/-- **Gauge Invariance of the Haegeman SPT Order Parameter (PBC):**
for any non-translationally-invariant $U(2)$ gauge transformation
$\widehat{G}_k^{x_k} = W_k^\dagger G^{x_k} W_{k+1}$ with periodic boundary condition
$W_{3L + M} = W_0$, the Haegeman SPT order parameter computed from the gauge-transformed tensor
train `gaugeTransform (akltPbcUniformTT _) W` is identically equal to `haegemanPbcOrder L M`. -/
theorem haegemanPbcOrder_gauge_invariant (L M : ℕ)
    (W : Fin ((((L + L) + L) + M) + 1) → Matrix.unitaryGroup (Fin 2) ℂ)
    (hW : W (Fin.last (((L + L) + L) + M)) = W 0) :
    haegemanGenOrder L M
        (uniformTraceEval (gaugeTransform (akltPbcUniformTT (((L + L) + L) + M)) W)) =
      haegemanPbcOrder L M := by
  rw [uniformTraceEval_gaugeTransform (akltPbcUniformTT (((L + L) + L) + M)) W hW,
    uniformTraceEval_akltPbcUniformTT, haegemanPbcOrder_def]

/-- **Gauge Invariance of the Haegeman SPT Order Parameter (OBC):**
for any site-dependent interior unitary gauge `W` on `akltObcTT` with trivial boundary unitaries
`W 0 = 1` and `W (Fin.last _) = 1` (e.g. any $W_k \in U(2)$ on the interior bonds
$1 \le k \le 3L + M - 1$), the Haegeman SPT order parameter computed from
`(gaugeTransform (akltObcTT _) W).eval` equals that of `akltObcAmp`. -/
theorem haegemanObcOrder_gauge_invariant (L M : ℕ)
    (W : (k : Fin ((((L + L) + L) + M) + 1)) →
      Matrix.unitaryGroup (Fin (akltObcRank (((L + L) + L) + M) k)) ℂ)
    (h0 : W 0 = 1) (hd : W (Fin.last (((L + L) + L) + M)) = 1) :
    haegemanGenOrder L M (gaugeTransform (akltObcTT (((L + L) + L) + M)) W).eval =
      haegemanGenOrder L M (akltObcAmp (((L + L) + L) + M)) := by
  rw [eval_gaugeTransform (akltObcTT (((L + L) + L) + M)) W h0 hd, eval_akltObcTT]

end GaugeInvariance

end Papers.arxiv_2501_06300
