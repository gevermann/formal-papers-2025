module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xun Tang, Yuehaw Khoo, and Lexing Ying, "Initialization and training of matrix product state
probabilistic models", arXiv:2505.06419 (v1), https://arxiv.org/abs/2505.06419.
Original paper copyright (c) 2025 Xun Tang, Yuehaw Khoo, and Lexing Ying, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2505_06419.BornMachine
public import Papers.arxiv_2505_06419.QuantumTomography

/-!
# Direct MPS Expressiveness Hierarchy and TT-Cross Warm-Start Initialization

This module formalizes Section V (`\label{sec: TTNS initialization}`) and Appendix E
(`\label{appendix: BM is MPS}`) of Xun Tang, Yuehaw Khoo, and Lexing Ying, *Initialization and
training of matrix product state probabilistic models* (`arXiv:2505.06419v1`):
1. **Direct MPS ansatz (`\label{eq: TTNS-Sketch equation}`)**: unnormalized MPS contraction `q_ι(x)`
   normalized linearly by `W_ι = ∑_z q_ι(z)`, `p_ι(x) = q_ι(x) / W_ι`, together with global scale
   invariance and an explicit witness showing direct MPS models can take negative values.
2. **Lemma 3 (`\label{lem: Direct MPS covers BM}`, Proposition 2 of Glasser et al., NeurIPS 2019)**:
   constructive proofs that every rank-`r` real Born machine (`bornToDirectMPS`), complex Born
   machine (`complexBornToDirectCplxMPS`), and locally purified state (`lpsToDirectCplxMPS`) is
   representable as a direct MPS with internal bond dimension at most `r^2`.
3. **Algorithm 3 (`\label{alg: TT-cross fitting}`)**: positive-part square-root target
   `q_{>0}(z) = √(max(0, p_{TS}(z)))` for TT-cross interpolation followed by rank-constrained
   Frobenius post-processing `argmin_θ ‖q_θ - q_{θ_DMRG}‖_F^2`, with exact Born-machine recovery
   when `p_{TS}` is nonnegative.

## Main declarations

- `directMPSNormConst`, `directMPSDist`, `sum_directMPSDist_eq_one`, `directMPSDist_smul`,
  `IsDirectMPSRepresentable`, `directMPS_can_have_negative_entries`: direct MPS ansatz and
  properties (`\label{eq: TTNS-Sketch equation}`).
- `bornToDirectMPS`, `eval_bornToDirectMPS`, `directMPSDist_bornToDirectMPS`,
  `isDirectMPSRepresentable_of_isBornMachineRepresentable`: real Born machine embedding into
  direct MPS of internal bond rank `≤ r^2` (`\label{lem: Direct MPS covers BM}`).
- `complexBornToDirectCplxMPS`, `eval_complexBornToDirectCplxMPS`, `LPSDecomposition`,
  `lpsProb`, `lpsToDirectCplxMPS`, `eval_lpsToDirectCplxMPS`: complex Born machine and locally
  purified state (LPS) embeddings into direct MPS of internal bond rank `≤ r^2`.
- `ttCrossTarget`, `sq_ttCrossTarget_eq_max`, `ttCrossWarmStartInit`,
  `bornMachineDist_ttCrossWarmStart_eq`: Algorithm 3 (`\label{alg: TT-cross fitting}`) warm-start
  pipeline and exact recovery guarantee.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.06419v1`):
- `\label{sec: TTNS initialization}` and `\label{eq: TTNS-Sketch equation}` (Section V, lines
  436–451): `directMPSNormConst`, `directMPSDist`, `sum_directMPSDist_eq_one`,
  `directMPSDist_smul`, `IsDirectMPSRepresentable`, `directMPS_can_have_negative_entries`.
- `\label{alg: TT-cross fitting}` (Section V.A, lines 453–474): `ttCrossTarget`,
  `sq_ttCrossTarget_eq_max`, `ttCrossWarmStartInit`, `bornMachineDist_ttCrossWarmStart_eq`.
- `\label{appendix: BM is MPS}` and `\label{lem: Direct MPS covers BM}` (Appendix E, lines
  681–692): `bornToDirectMPS`, `eval_bornToDirectMPS`, `directMPSDist_bornToDirectMPS`,
  `isDirectMPSRepresentable_of_isBornMachineRepresentable`, `complexBornToDirectCplxMPS`,
  `eval_complexBornToDirectCplxMPS`, `LPSDecomposition`, `lpsProb`, `lpsToDirectCplxMPS`,
  `eval_lpsToDirectCplxMPS`.
-/

@[expose] public section

namespace Papers.arxiv_2505_06419

open scoped BigOperators Matrix
open TensorTrain

/-! ### 1. Direct MPS probabilistic ansatz (`\label{eq: TTNS-Sketch equation}`) -/

section DirectMPSAnsatz

/-- Direct MPS normalization constant `W_ι = ∑_{z ∈ {0, 1}^n} q_ι(z)` (`Eq. (443)`). -/
def directMPSNormConst {n : ℕ} {r : Fin (n + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) : ℝ :=
  ∑ z : Fin n → Fin 2, T.eval z

theorem directMPSNormConst_def {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    directMPSNormConst T = ∑ z : Fin n → Fin 2, T.eval z := rfl

/-- Direct MPS probability model `p_ι(x) = q_ι(x) / W_ι` (`\label{eq: TTNS-Sketch equation}`,
line 441). -/
noncomputable def directMPSDist {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (x : Fin n → Fin 2) : ℝ :=
  T.eval x / directMPSNormConst T

theorem directMPSDist_def {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (x : Fin n → Fin 2) :
    directMPSDist T x = T.eval x / directMPSNormConst T := rfl

/-- Whenever `W_ι ≠ 0`, `directMPSDist T` sums to `1` over `{0, 1}^n`. -/
theorem sum_directMPSDist_eq_one {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    {T : TTDecomposition n (fun _ ↦ 2) r ℝ} (hW : directMPSNormConst T ≠ 0) :
    (∑ x : Fin n → Fin 2, directMPSDist T x) = 1 := by
  simp only [directMPSDist_def, ← Finset.sum_div, ← directMPSNormConst_def]
  exact div_self hW

/-- Global scale invariance of `directMPSDist` under `T.smul c` for `c ≠ 0` and `0 < n`. -/
theorem directMPSDist_smul {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    {c : ℝ} (hc : c ≠ 0) (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (hn : 0 < n) :
    directMPSDist (T.smul c) = directMPSDist T := by
  funext x
  have heval : ∀ z : Fin n → Fin 2, (T.smul c).eval z = c * T.eval z :=
    fun z ↦ congr_fun (T.eval_smul c hn) z
  have hW : directMPSNormConst (T.smul c) = c * directMPSNormConst T := by
    simp only [directMPSNormConst_def, heval, ← Finset.mul_sum]
  rw [directMPSDist_def, directMPSDist_def, heval x, hW, mul_div_mul_left _ _ hc]

/-- Representability of a discrete function `p : (Fin n → Fin 2) → ℝ` by a direct MPS of maximal
internal bond dimension at most `rmax`. -/
def IsDirectMPSRepresentable {n : ℕ} (p : (Fin n → Fin 2) → ℝ) (rmax : ℕ) : Prop :=
  ∃ (r : Fin (n + 1) → ℕ) (hr : IsOpenBoundaryRank r)
    (_ : maxInternalRank r ≤ rmax)
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ),
    have : NeZero (r 0) := ⟨by have h := hr.1; omega⟩
    have : NeZero (r (Fin.last n)) := ⟨by have h := hr.2; omega⟩
    directMPSNormConst T ≠ 0 ∧ directMPSDist T = p

/-- **Non-Positivity Caveat of Direct MPS (Section V, line 449)**: unlike the Born machine ansatz,
a normalized direct MPS model (`W_ι = 1`) can assign strictly negative values on some inputs. -/
theorem directMPS_can_have_negative_entries :
    ∃ (T : TTDecomposition 1 (fun _ ↦ 2) ![1, 1] ℝ),
      have : NeZero (![1, 1] 0) := ⟨by decide⟩
      have : NeZero (![1, 1] (Fin.last 1)) := ⟨by decide⟩
      directMPSNormConst T = 1 ∧ directMPSDist T ![1] < 0 := by
  have : NeZero (![1, 1] 0) := ⟨by decide⟩
  have : NeZero (![1, 1] (Fin.last 1)) := ⟨by decide⟩
  let T : TTDecomposition 1 (fun _ ↦ 2) ![1, 1] ℝ :=
    { cores := fun _ _ s _ ↦ if s = 0 then 2 else -1 }
  have heval : ∀ z : Fin 1 → Fin 2, T.eval z = if z 0 = 0 then 2 else -1 := by
    intro z
    rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_zero,
      Matrix.one_mul, TTDecomposition.slice_apply]
    simp [T]
  let e1 : Fin 2 ≃ (Fin 1 → Fin 2) := (Equiv.funUnique (Fin 1) (Fin 2)).symm
  refine ⟨T, ?_, ?_⟩
  · rw [directMPSNormConst_def, ← e1.sum_comp, Fin.sum_univ_two]
    simp only [e1, Equiv.funUnique_symm_apply, heval]
    norm_num
  · rw [directMPSDist_def, directMPSNormConst_def, ← e1.sum_comp, Fin.sum_univ_two]
    simp only [e1, Equiv.funUnique_symm_apply, heval]
    norm_num

end DirectMPSAnsatz

/-! ### 2. Lemma 3 (`\label{lem: Direct MPS covers BM}`): Born machines & LPS ⊂ Direct MPS -/

section ExpressivenessHierarchy

private lemma eval_kroneckerSq_eq_prefixMat {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    {α : Type*} [CommRing α]
    (T2 : TTDecomposition n (fun _ ↦ 2) (fun k ↦ r k * r k) α)
    (x : Fin n → Fin 2) :
    have : NeZero (r 0 * r 0) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    have : NeZero (r (Fin.last n) * r (Fin.last n)) :=
      ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    T2.eval x = T2.prefixMat n le_rfl x
      (finProdFinEquiv (⟨0, NeZero.pos (r 0)⟩, ⟨0, NeZero.pos (r 0)⟩))
      (finProdFinEquiv (⟨0, NeZero.pos (r (Fin.last n))⟩,
        ⟨0, NeZero.pos (r (Fin.last n))⟩)) := by
  intro _h0 _hn
  have h0 : (⟨0, NeZero.pos (r 0 * r 0)⟩ :
      Fin (r ⟨0, Nat.zero_lt_succ n⟩ * r ⟨0, Nat.zero_lt_succ n⟩)) =
      finProdFinEquiv
        (⟨0, show 0 < r ⟨0, Nat.zero_lt_succ n⟩ from NeZero.pos (r 0)⟩,
         ⟨0, show 0 < r ⟨0, Nat.zero_lt_succ n⟩ from NeZero.pos (r 0)⟩) := by
    ext; rfl
  have hn : (⟨0, NeZero.pos (r (Fin.last n) * r (Fin.last n))⟩ :
      Fin (r ⟨n, Nat.lt_succ_self n⟩ * r ⟨n, Nat.lt_succ_self n⟩)) =
      finProdFinEquiv
        (⟨0, show 0 < r ⟨n, Nat.lt_succ_self n⟩ from NeZero.pos (r (Fin.last n))⟩,
         ⟨0, show 0 < r ⟨n, Nat.lt_succ_self n⟩ from NeZero.pos (r (Fin.last n))⟩) := by
    ext; rfl
  rw [TTDecomposition.eval_def, h0, hn]

/-- Kronecker-squared real MPS `bornToDirectMPS T` of bond-rank profile `k ↦ r k * r k` whose
contraction equals `(T.eval x)^2`. -/
def bornToDirectMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    TTDecomposition n (fun _ ↦ 2) (fun k ↦ r k * r k) ℝ where
  cores p α s β :=
    let a := finProdFinEquiv.symm α
    let b := finProdFinEquiv.symm β
    T.cores p a.1 s b.1 * T.cores p a.2 s b.2

private lemma prefixMat_bornToDirectMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (k : ℕ) (hk : k ≤ n) (x : Fin n → Fin 2)
    (a a' : Fin (r ⟨0, Nat.zero_lt_succ n⟩))
    (b b' : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    (bornToDirectMPS T).prefixMat k hk x (finProdFinEquiv (a, a')) (finProdFinEquiv (b, b')) =
      T.prefixMat k hk x a b * T.prefixMat k hk x a' b' := by
  induction k with
  | zero =>
    simp only [TTDecomposition.prefixMat_zero, Matrix.one_apply]
    have hiff : (finProdFinEquiv (a, a') = finProdFinEquiv (b, b')) ↔ (a = b ∧ a' = b') := by
      rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    simp only [hiff]; split_ifs <;> grind
  | succ k ih =>
    simp only [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ ↦ ?_
    rw [ih (Nat.le_of_succ_le hk) g g']
    simp only [TTDecomposition.slice_apply, bornToDirectMPS, Equiv.symm_apply_apply]
    ring

/-- **Exact Amplitude-Squaring Identity**: `(bornToDirectMPS T).eval x = (T.eval x)^2`. -/
theorem eval_bornToDirectMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) (x : Fin n → Fin 2) :
    have : NeZero (r 0 * r 0) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    have : NeZero (r (Fin.last n) * r (Fin.last n)) :=
      ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    (bornToDirectMPS T).eval x = (T.eval x) ^ 2 := by
  intro _h0 _hn
  rw [eval_kroneckerSq_eq_prefixMat, prefixMat_bornToDirectMPS, ← TTDecomposition.eval_def, sq]

theorem directMPSNormConst_bornToDirectMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    have : NeZero (r 0 * r 0) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    have : NeZero (r (Fin.last n) * r (Fin.last n)) :=
      ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    directMPSNormConst (bornToDirectMPS T) = bornNormConst T := by
  simp only [directMPSNormConst_def, bornNormConst_def, eval_bornToDirectMPS]

theorem directMPSDist_bornToDirectMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℝ) :
    have : NeZero (r 0 * r 0) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    have : NeZero (r (Fin.last n) * r (Fin.last n)) :=
      ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    directMPSDist (bornToDirectMPS T) = bornMachineDist T := by
  funext x
  simp only [directMPSDist_def, bornMachineDist_def, eval_bornToDirectMPS,
    directMPSNormConst_bornToDirectMPS]

theorem maxInternalRank_sq_le {n : ℕ} (r : Fin (n + 1) → ℕ) :
    maxInternalRank (fun k ↦ r k * r k) ≤ (maxInternalRank r) ^ 2 := by
  rw [maxInternalRank_le_iff]
  intro k hk0 hkn
  have hle := le_maxInternalRank r hk0 hkn
  rw [sq]
  exact Nat.mul_le_mul hle hle

/-- **Lemma 3 (`\label{lem: Direct MPS covers BM}`, Real Born Machine Case)**:
every discrete probability distribution representable by a Born machine of maximal internal
bond dimension at most `rmax` is representable by a direct MPS of maximal internal bond dimension
at most `rmax^2`. -/
theorem isDirectMPSRepresentable_of_isBornMachineRepresentable {n : ℕ}
    {p : (Fin n → Fin 2) → ℝ} {rmax : ℕ}
    (hbm : IsBornMachineRepresentable n rmax p) :
    IsDirectMPSRepresentable p (rmax ^ 2) := by
  rcases hbm with ⟨r, h0, hn, T, hr0, hrn, hrmax, hZ, hp⟩
  refine ⟨fun k ↦ r k * r k, ⟨by simp [hr0], by simp [hrn]⟩,
    (maxInternalRank_sq_le r).trans (Nat.pow_le_pow_left hrmax 2), bornToDirectMPS T, ?_, ?_⟩
  · rw [directMPSNormConst_bornToDirectMPS]; exact hZ.ne'
  · rw [directMPSDist_bornToDirectMPS]; exact hp

/-- Complex conjugate-Kronecker-squared MPS `complexBornToDirectCplxMPS T` of bond-rank profile
`k ↦ r k * r k` whose contraction equals `(‖T.eval x‖^2 : ℂ)` (`\label{lem: Direct MPS covers BM}`,
complex Born machine case). -/
def complexBornToDirectCplxMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) :
    TTDecomposition n (fun _ ↦ 2) (fun k ↦ r k * r k) ℂ where
  cores p α s β :=
    let a := finProdFinEquiv.symm α
    let b := finProdFinEquiv.symm β
    T.cores p a.1 s b.1 * star (T.cores p a.2 s b.2)

private lemma prefixMat_complexBornToDirectCplxMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (k : ℕ) (hk : k ≤ n) (x : Fin n → Fin 2)
    (a a' : Fin (r ⟨0, Nat.zero_lt_succ n⟩))
    (b b' : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    (complexBornToDirectCplxMPS T).prefixMat k hk x
        (finProdFinEquiv (a, a')) (finProdFinEquiv (b, b')) =
      T.prefixMat k hk x a b * star (T.prefixMat k hk x a' b') := by
  induction k with
  | zero =>
    simp only [TTDecomposition.prefixMat_zero, Matrix.one_apply]
    have hiff : (finProdFinEquiv (a, a') = finProdFinEquiv (b, b')) ↔ (a = b ∧ a' = b') := by
      rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    simp only [hiff]; split_ifs <;> grind
  | succ k ih =>
    simp only [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ ↦ ?_
    rw [ih (Nat.le_of_succ_le hk) g g']
    simp only [TTDecomposition.slice_apply, complexBornToDirectCplxMPS, Equiv.symm_apply_apply,
      star_mul']
    ring

/-- **Lemma 3 (`\label{lem: Direct MPS covers BM}`, Complex Born Machine Case)**:
for any complex MPS `T` of bond ranks `r`, `complexBornToDirectCplxMPS T` has bond ranks `r^2`
and contracts to `(‖T.eval x‖^2 : ℂ)`. -/
theorem eval_complexBornToDirectCplxMPS {n : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (T : TTDecomposition n (fun _ ↦ 2) r ℂ) (x : Fin n → Fin 2) :
    have : NeZero (r 0 * r 0) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    have : NeZero (r (Fin.last n) * r (Fin.last n)) :=
      ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    (complexBornToDirectCplxMPS T).eval x = ((‖T.eval x‖ ^ 2 : ℝ) : ℂ) := by
  intro _h0 _hn
  have hz : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.ofReal_pow, Complex.star_def]; exact Complex.mul_conj' z
  rw [eval_kroneckerSq_eq_prefixMat, prefixMat_complexBornToDirectCplxMPS,
    ← TTDecomposition.eval_def]
  exact hz _

/-- Locally purified state (LPS) tensor network (`\label{lem: Direct MPS covers BM}`, Glasser et
al., NeurIPS 2019): cores `A_p(α, s, μ, β)` carry both physical index `s : Fin 2` and local
purification index `μ : Fin dPur`. -/
structure LPSDecomposition (n dPur : ℕ) (r : Fin (n + 1) → ℕ) where
  /-- Site-`p` 4-index tensor core `A_p(α, s, μ, β)` with bond indices `α, β`, physical spin `s`,
  and local purification index `μ`. -/
  cores : (p : Fin n) → Fin (r p.castSucc) → Fin 2 → Fin dPur → Fin (r p.succ) → ℂ

/-- MPS obtained by fixing the purification configuration `μ : Fin n → Fin dPur` in an LPS. -/
def LPSDecomposition.fixPurification {n dPur : ℕ} {r : Fin (n + 1) → ℕ}
    (L : LPSDecomposition n dPur r) (μ : Fin n → Fin dPur) :
    TTDecomposition n (fun _ ↦ 2) r ℂ where
  cores p α s β := L.cores p α s (μ p) β

/-- Unnormalized LPS density
`p_LPS(x) = ∑_{μ : Fin n → Fin dPur} ‖(L.fixPurification μ).eval x‖^2`. -/
noncomputable def lpsProb {n dPur : ℕ} {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (L : LPSDecomposition n dPur r) (x : Fin n → Fin 2) : ℝ :=
  ∑ μ : Fin n → Fin dPur, ‖(L.fixPurification μ).eval x‖ ^ 2

/-- Direct MPS of bond-rank profile `k ↦ r k * r k` obtained by tracing out each site's
purification index `μ_p : Fin dPur` (`\label{lem: Direct MPS covers BM}`). -/
def lpsToDirectCplxMPS {n dPur : ℕ} {r : Fin (n + 1) → ℕ}
    (L : LPSDecomposition n dPur r) :
    TTDecomposition n (fun _ ↦ 2) (fun k ↦ r k * r k) ℂ where
  cores p α s β :=
    let a := finProdFinEquiv.symm α
    let b := finProdFinEquiv.symm β
    ∑ m : Fin dPur, L.cores p a.1 s m b.1 * star (L.cores p a.2 s m b.2)

private def padPurification {n dPur : ℕ} [NeZero dPur] (k : ℕ) (w : Fin k → Fin dPur)
    (p : Fin n) : Fin dPur :=
  if hpk : p.1 < k then w ⟨p.1, hpk⟩ else ⟨0, NeZero.pos dPur⟩

private lemma prefixMat_lpsToDirectCplxMPS {n dPur : ℕ} [NeZero dPur] {r : Fin (n + 1) → ℕ}
    (L : LPSDecomposition n dPur r) (k : ℕ) (hk : k ≤ n) (x : Fin n → Fin 2)
    (a a' : Fin (r ⟨0, Nat.zero_lt_succ n⟩))
    (b b' : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    (lpsToDirectCplxMPS L).prefixMat k hk x
        (finProdFinEquiv (a, a')) (finProdFinEquiv (b, b')) =
      ∑ w : Fin k → Fin dPur,
        (L.fixPurification (padPurification k w)).prefixMat k hk x a b *
        star ((L.fixPurification (padPurification k w)).prefixMat k hk x a' b') := by
  induction k with
  | zero =>
    have huniq : Unique (Fin 0 → Fin dPur) := inferInstance
    rw [Fintype.sum_unique]
    simp only [TTDecomposition.prefixMat_zero, Matrix.one_apply]
    have hiff : (finProdFinEquiv (a, a') = finProdFinEquiv (b, b')) ↔ (a = b ∧ a' = b') := by
      rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    simp only [hiff]; split_ifs <;> grind
  | succ k ih =>
    let e : (Fin dPur × (Fin k → Fin dPur)) ≃ (Fin (k + 1) → Fin dPur) :=
      Fin.snocEquiv (fun _ ↦ Fin dPur)
    have hm_eq : ∀ (w : Fin k → Fin dPur) (m : Fin dPur),
        (L.fixPurification (padPurification (k + 1) (e (m, w)))).prefixMat k
          (Nat.le_of_succ_le hk) x =
        (L.fixPurification (padPurification k w)).prefixMat k (Nat.le_of_succ_le hk) x := by
      intro w m
      have hrec : ∀ (j : ℕ) (hj : j ≤ k),
          (L.fixPurification (padPurification (k + 1) (e (m, w)))).prefixMat j
            (Nat.le_trans hj (Nat.le_of_succ_le hk)) x =
          (L.fixPurification (padPurification k w)).prefixMat j
            (Nat.le_trans hj (Nat.le_of_succ_le hk)) x := by
        intro j hj; induction j with
        | zero => rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
        | succ j ihj =>
          rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
            ihj (Nat.le_of_succ_le hj)]
          congr 1; ext u v
          simp only [TTDecomposition.slice_apply, LPSDecomposition.fixPurification,
            padPurification, Nat.lt_succ_of_lt hj, ↓reduceDIte]
          have hjk : j < k := hj
          rw [dite_eq_left hjk]
          have hmw : (e (m, w)) ⟨j, Nat.lt_succ_of_lt hj⟩ = w ⟨j, hj⟩ := by
            have hinit : Fin.init (e (m, w)) = w := @Fin.init_snoc k (fun _ ↦ Fin dPur) m w
            exact congr_fun hinit ⟨j, hj⟩
          exact congr_arg (L.cores ⟨j, _⟩ u (x ⟨j, _⟩) · v) hmw
      exact hrec k le_rfl
    have hinner : ∀ (w : Fin k → Fin dPur),
        (∑ m : Fin dPur,
          (L.fixPurification (padPurification (k + 1) (e (m, w)))).prefixMat (k + 1) hk x a b *
          star ((L.fixPurification (padPurification (k + 1) (e (m, w)))).prefixMat
            (k + 1) hk x a' b')) =
        ∑ g : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
          ∑ g' : Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩),
            (L.fixPurification (padPurification k w)).prefixMat k
              (Nat.le_of_succ_le hk) x a g *
            star ((L.fixPurification (padPurification k w)).prefixMat k
              (Nat.le_of_succ_le hk) x a' g') *
            (lpsToDirectCplxMPS L).slice ⟨k, hk⟩ (x ⟨k, hk⟩)
              (finProdFinEquiv (g, g')) (finProdFinEquiv (b, b')) := by
      intro w
      simp_rw [TTDecomposition.prefixMat_succ, hm_eq w, Matrix.mul_apply, star_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g' _ ↦ ?_
      simp only [TTDecomposition.slice_apply, LPSDecomposition.fixPurification, padPurification,
        Nat.lt_succ_self, ↓reduceDIte, lpsToDirectCplxMPS, Equiv.symm_apply_apply, star_mul',
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hlast : e (m, w) (Fin.last k) = m := @Fin.snoc_last k (fun _ ↦ Fin dPur) m w
      have hlast_eq : (e (m, w) ⟨k, Nat.lt_succ_self k⟩) = m := hlast
      rw [hlast_eq]
      ring
    rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type]
    symm
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g' _ ↦ ?_
    rw [ih (Nat.le_of_succ_le hk) g g', Finset.sum_mul]

/-- **Lemma 3 (`\label{lem: Direct MPS covers BM}`, Locally Purified State Case)**:
for any locally purified state `L` of bond ranks `r`, `lpsToDirectCplxMPS L` is an exact direct
MPS of bond ranks `r^2` whose contraction equals `(lpsProb L x : ℂ)`. -/
theorem eval_lpsToDirectCplxMPS {n dPur : ℕ} [NeZero dPur] {r : Fin (n + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))]
    (L : LPSDecomposition n dPur r) (x : Fin n → Fin 2) :
    have : NeZero (r 0 * r 0) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    have : NeZero (r (Fin.last n) * r (Fin.last n)) :=
      ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    (lpsToDirectCplxMPS L).eval x = ((lpsProb L x : ℝ) : ℂ) := by
  intro _h0 _hn
  have hz : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.ofReal_pow, Complex.star_def]; exact Complex.mul_conj' z
  rw [eval_kroneckerSq_eq_prefixMat]
  refine (prefixMat_lpsToDirectCplxMPS L n le_rfl x
    ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r 0)⟩
    ⟨0, NeZero.pos (r (Fin.last n))⟩ ⟨0, NeZero.pos (r (Fin.last n))⟩).trans ?_
  rw [lpsProb, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hμ : padPurification n μ = μ := by
    funext p; simp [padPurification, p.2]
  rw [hμ, TTDecomposition.eval_def]
  exact hz _

end ExpressivenessHierarchy

/-! ### 3. Algorithm 3 (`\label{alg: TT-cross fitting}`): Warm start with TT-cross interpolation -/

section TTCrossWarmStart

/-- Positive-part square-root interpolation target `q_{>0}(z) = √(max(0, p_{TS}(z)))`
(`\label{alg: TT-cross fitting}`, line 456 / line 468). -/
noncomputable def ttCrossTarget {n : ℕ} (pTS : (Fin n → Fin 2) → ℝ) (z : Fin n → Fin 2) : ℝ :=
  Real.sqrt (max 0 (pTS z))

theorem ttCrossTarget_nonneg {n : ℕ} (pTS : (Fin n → Fin 2) → ℝ) (z : Fin n → Fin 2) :
    0 ≤ ttCrossTarget pTS z :=
  Real.sqrt_nonneg _

theorem sq_ttCrossTarget_eq_max {n : ℕ} (pTS : (Fin n → Fin 2) → ℝ) (z : Fin n → Fin 2) :
    (ttCrossTarget pTS z) ^ 2 = max 0 (pTS z) :=
  Real.sq_sqrt (le_max_left 0 (pTS z))

theorem sq_ttCrossTarget_eq_of_nonneg {n : ℕ} {pTS : (Fin n → Fin 2) → ℝ}
    (hnonneg : ∀ z, 0 ≤ pTS z) (z : Fin n → Fin 2) :
    (ttCrossTarget pTS z) ^ 2 = pTS z := by
  rw [sq_ttCrossTarget_eq_max, max_eq_right (hnonneg z)]

/-- Algorithm 3 (`\label{alg: TT-cross fitting}`): given a TTNS-Sketch density `pTS`, a TT-cross
interpolation subroutine `ttCrossInterp`, and an ALS rank-fitting post-processor `alsRankFit`,
returns the warm-start Born machine MPS `θ_init`. -/
noncomputable def ttCrossWarmStartInit {n : ℕ} {rDMRG rInit : Fin (n + 1) → ℕ}
    (ttCrossInterp : ((Fin n → Fin 2) → ℝ) → TTDecomposition n (fun _ ↦ 2) rDMRG ℝ)
    (alsRankFit : TTDecomposition n (fun _ ↦ 2) rDMRG ℝ → TTDecomposition n (fun _ ↦ 2) rInit ℝ)
    (pTS : (Fin n → Fin 2) → ℝ) :
    TTDecomposition n (fun _ ↦ 2) rInit ℝ :=
  alsRankFit (ttCrossInterp (ttCrossTarget pTS))

/-- **Exact Born-Machine Recovery of Algorithm 3**: if `pTS` is a nonnegative normalized
distribution (`∑ z, pTS z = 1`) and the two-stage TT-cross + ALS pipeline recovers
`(θ_init).eval = ttCrossTarget pTS`, then `bornMachineDist θ_init = pTS`. -/
theorem bornMachineDist_ttCrossWarmStart_eq {n : ℕ} {rDMRG rInit : Fin (n + 1) → ℕ}
    [NeZero (rInit 0)] [NeZero (rInit (Fin.last n))]
    (ttCrossInterp : ((Fin n → Fin 2) → ℝ) → TTDecomposition n (fun _ ↦ 2) rDMRG ℝ)
    (alsRankFit : TTDecomposition n (fun _ ↦ 2) rDMRG ℝ → TTDecomposition n (fun _ ↦ 2) rInit ℝ)
    {pTS : (Fin n → Fin 2) → ℝ}
    (hnonneg : ∀ z, 0 ≤ pTS z) (hsum : (∑ z : Fin n → Fin 2, pTS z) = 1)
    (hfit : (ttCrossWarmStartInit ttCrossInterp alsRankFit pTS).eval = ttCrossTarget pTS) :
    bornMachineDist (ttCrossWarmStartInit ttCrossInterp alsRankFit pTS) = pTS := by
  funext x
  have hZ : bornNormConst (ttCrossWarmStartInit ttCrossInterp alsRankFit pTS) = 1 := by
    rw [bornNormConst_def]
    simp_rw [hfit, sq_ttCrossTarget_eq_of_nonneg hnonneg]
    exact hsum
  rw [bornMachineDist_def, hfit]
  dsimp only
  rw [sq_ttCrossTarget_eq_of_nonneg hnonneg x, hZ, div_one]

end TTCrossWarmStart

end Papers.arxiv_2505_06419
