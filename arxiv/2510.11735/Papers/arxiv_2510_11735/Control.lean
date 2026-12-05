module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Fedin, A. A. Morozov, "Mathematical
   aspects of the decomposition of diagonal U(N) operators", arXiv:2510.11735 (v1),
   https://arxiv.org/abs/2510.11735. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2510_11735.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates
import Mathlib.Data.Matrix.Block

/-!
# Control Operators $L(k)$, Commutativity, and Tail Products $U_{\mathrm{tail}}$

This module formalizes the single-qubit projectors $\pi_0, \pi_1$, the multi-qubit control
operators $L(k)$ (`def:Lk`, `eq:Lclose`, `eq:l_k_throw_pi`) and their qubit-permuted normal form
$\widetilde{L}$ (`eq. (6)`), pairwise commutativity $[L(k), L(m)] = 0$ (`prop:L_commut`),
control sequences $A_n$, the recurrent tail operator $U_{\mathrm{tail}}$ (`eq:U_tail_def`), and
the CNOT bridge to `QuantumInformation.cnotOp` from
`PaperLib.LinearAlgebra.QuantumInformation.QuantumGates` for M. M. Fedin and A. A. Morozov,
`arXiv:2510.11735v1`.

## Main declarations

- `Papers.«arxiv-2510.11735».proj0`, `Papers.«arxiv-2510.11735».proj1`: projectors $\pi_0, \pi_1$.
- `Papers.«arxiv-2510.11735».controlMatrix`: control matrix $L(k)$ on $n$ qubits.
- `Papers.«arxiv-2510.11735».tildeControlMatrix`: permuted gate $\widetilde{L}$ (`eq. (6)`).
- `Papers.«arxiv-2510.11735».controlMatrix_reindex_swap`: equivalence of $L(k)$ and $\widetilde{L}$
  under swapping control wires.
- `Papers.«arxiv-2510.11735».controlMatrix_commute`: pairwise commutativity $[L(k), L(m)] = 0$.
- `Papers.«arxiv-2510.11735».finTwoBoolEquiv`, `Papers.«arxiv-2510.11735».qubitBoolEquiv`,
  `Papers.«arxiv-2510.11735».controlMatrix_pauliX_eq_cnotOp_inner`: bridge between
  `controlMatrix (m + 1) pauliX k` and `QuantumInformation.cnotOp`.
- `Papers.«arxiv-2510.11735».ControlSeq`: control-index sequence $A_n$.
- `Papers.«arxiv-2510.11735».uTail`: ordered tail operator $U_{\mathrm{tail}}$.

## Source correspondence

- `def:Lk`, `eq:Lclose`, `eq:l_k_throw_pi` (`parts/Chapter0.tex:76-123`):
  `proj0`, `proj1`, `controlMatrix`, `controlMatrix_eq_finKronecker`, `tildeControlMatrix`,
  `tildeControlMatrix_eq_finKronecker_twoQubitCore`, `controlMatrix_reindex_swap`,
  `twoQubitCore_mem_unitaryGroup`, `det_twoQubitCore_of_isXMatrix`,
  `controlMatrix_pauliX_eq_cnotOp_inner`.
- `prop:L_commut` (`parts/Chapter0.tex:125-168`): `controlMatrix_commute`,
  `controlMatrix_commutator_eq_zero`.
- Sequence $A_n$ (`parts/Chapter0.tex:171-173`) and `eq:U_tail_def` (`parts/Chapter5.tex:82-85`):
  `ControlSeq`, `uTailStep`, `uTail`.

## Formalization notes

In `parts/Chapter0.tex:123` (prose remark), the two-qubit core $\pi_0 \otimes I + \pi_1 \otimes X$
of $\widetilde{L}$ is described as lying in $\mathbf{SU}(4)$, whereas for every $X$ satisfying
`def:X` it lies in $\mathbf{U}(4)$ (`twoQubitCore_mem_unitaryGroup`) with determinant
$\det(I_2)\det(X) = -1$ (`det_twoQubitCore_of_isXMatrix`,
`twoQubitCore_not_mem_specialUnitaryGroup`). All numbered claims remain valid.
-/

public section

namespace Papers.arxiv_2510_11735

open Matrix Complex
open scoped Kronecker BigOperators InnerProductSpace

/-! ### Projectors $\pi_0, \pi_1$ -/

/-- Single-qubit projector $\pi_0 = |0\rangle\langle 0| =
\begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$. -/
def proj0 : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal (fun b ↦ if b = 0 then 1 else 0)

/-- Single-qubit projector $\pi_1 = |1\rangle\langle 1| =
\begin{bmatrix} 0 & 0 \\ 0 & 1 \end{bmatrix}$. -/
def proj1 : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal (fun b ↦ if b = 1 then 1 else 0)

@[simp] theorem proj0_zero_zero : proj0 0 0 = 1 := by rfl
@[simp] theorem proj0_one_one : proj0 1 1 = 0 := by rfl
@[simp] theorem proj0_zero_one : proj0 0 1 = 0 := by rfl
@[simp] theorem proj0_one_zero : proj0 1 0 = 0 := by rfl

@[simp] theorem proj1_zero_zero : proj1 0 0 = 0 := by rfl
@[simp] theorem proj1_one_one : proj1 1 1 = 1 := by rfl
@[simp] theorem proj1_zero_one : proj1 0 1 = 0 := by rfl
@[simp] theorem proj1_one_zero : proj1 1 0 = 0 := by rfl

/-- Indexed projector $\pi_b$ for $b \in \{0, 1\}$. -/
def qubitProj (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b = 0 then proj0 else proj1

@[simp] theorem qubitProj_zero : qubitProj 0 = proj0 := by rfl
@[simp] theorem qubitProj_one : qubitProj 1 = proj1 := by rfl

@[simp]
theorem qubitProj_apply (b i j : Fin 2) :
    qubitProj b i j = if i = b ∧ j = b then 1 else 0 := by
  fin_cases b <;> fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem proj0_add_proj1 : proj0 + proj1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem proj0_mul_proj0 : proj0 * proj0 = proj0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp] theorem proj1_mul_proj1 : proj1 * proj1 = proj1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp] theorem proj0_mul_proj1 : proj0 * proj1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp] theorem proj1_mul_proj0 : proj1 * proj0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp] theorem qubitProj_mul (b₁ b₂ : Fin 2) :
    qubitProj b₁ * qubitProj b₂ = if b₁ = b₂ then qubitProj b₁ else 0 := by
  fin_cases b₁ <;> fin_cases b₂ <;> simp

@[simp] theorem proj0_conjTranspose : proj0ᴴ = proj0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]

@[simp] theorem proj1_conjTranspose : proj1ᴴ = proj1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]

/-! ### Control matrices $L(k)$ (`def:Lk`, `prop:L_commut`) -/

/-- First tensor summand $I^{\otimes (k-1)} \otimes \pi_0 \otimes I^{\otimes (n-k)}$ of $L(k)$
(with 0-based `k : Fin (n - 1)` corresponding to 1-based qubit $k + 1$). -/
def controlTerm0 (n : ℕ) (k : Fin (n - 1)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  qubitTensor n (fun q ↦ if q.1 = k.1 then proj0 else 1)

/-- Second tensor summand $I^{\otimes (k-1)} \otimes \pi_1 \otimes I^{\otimes (n-k-1)} \otimes X$
of $L(k)$. -/
def controlTerm1 (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin (n - 1)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  qubitTensor n (fun q ↦ if q.1 = k.1 then proj1 else if q.1 = n - 1 then X else 1)

/-- Control matrix $L(k) \in \mathbf{U}(2^n)$ from Definition `def:Lk`:
$I^{\otimes (k-1)} \otimes \pi_0 \otimes I^{\otimes (n-k)} +
I^{\otimes (k-1)} \otimes \pi_1 \otimes I^{\otimes (n-k-1)} \otimes X$. -/
def controlMatrix (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin (n - 1)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  controlTerm0 n k + controlTerm1 n X k

theorem controlMatrix_def (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin (n - 1)) :
    controlMatrix n X k = controlTerm0 n k + controlTerm1 n X k := by
  rfl

private theorem qubitTensor_append_eq {a b : ℕ}
    (F₁ : Fin a → Matrix (Fin 2) (Fin 2) ℂ) (F₂ : Fin b → Matrix (Fin 2) (Fin 2) ℂ) :
    (finKronecker (qubitTensor a F₁) (qubitTensor b F₂)).submatrix
      (finCongr (by rw [← pow_add])) (finCongr (by rw [← pow_add])) =
      qubitTensor (a + b) (Fin.append F₁ F₂) := by
  induction b with
  | zero =>
    ext p q
    obtain ⟨ρ, rfl⟩ := (bitsEquiv (a + 0)).surjective p
    obtain ⟨σ, rfl⟩ := (bitsEquiv (a + 0)).surjective q
    have hcast : ∀ f : Fin (a + 0) → Fin 2,
        finCongr (by rw [← pow_add] : 2 ^ (a + 0) = 2 ^ a * 2 ^ 0) (bitsEquiv (a + 0) f) =
          finProdFinEquiv (bitsEquiv a f, 0) := by
      intro f
      ext
      simp
    simp only [Matrix.submatrix_apply, hcast, finKronecker_apply_finProdFinEquiv,
      qubitTensor_zero, Matrix.one_apply_eq, mul_one, qubitTensor_bitsEquiv_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact congr_fun (congr_fun (Fin.append_left F₁ F₂ i).symm (ρ i)) (σ i)
  | succ b ih =>
    ext p q
    obtain ⟨⟨j₁, b₁⟩, rfl⟩ := (qubitSplitEquiv (a + b)).surjective p
    obtain ⟨⟨j₂, b₂⟩, rfl⟩ := (qubitSplitEquiv (a + b)).surjective q
    let eab : Fin (2 ^ (a + b)) ≃ Fin (2 ^ a * 2 ^ b) :=
      finCongr (by rw [pow_add] : 2 ^ (a + b) = 2 ^ a * 2 ^ b)
    have hsplit : ∀ (j : Fin (2 ^ (a + b))) (bit : Fin 2),
        finCongr (by rw [pow_add] : 2 ^ (a + (b + 1)) = 2 ^ a * 2 ^ (b + 1))
            (qubitSplitEquiv (a + b) (j, bit)) =
          finProdFinEquiv
            ((finProdFinEquiv.symm (eab j)).1,
             qubitSplitEquiv b ((finProdFinEquiv.symm (eab j)).2, bit)) := by
      intro j bit
      let u := finProdFinEquiv.symm (eab j)
      have hu : u.2.1 + 2 ^ b * u.1.1 = j.1 := by
        simpa [u, eab] using congr_arg Fin.val (finProdFinEquiv.apply_symm_apply (eab j))
      ext
      simp only [finCongr_apply, Fin.val_cast, qubitSplitEquiv_val, finProdFinEquiv_apply_val]
      change bit.1 + 2 * j.1 = (bit.1 + 2 * u.2.1) + 2 ^ (b + 1) * u.1.1
      rw [← hu, Nat.pow_succ]
      ring
    simp only [Matrix.submatrix_apply, hsplit, finKronecker_apply_finProdFinEquiv]
    change _ = qubitTensor ((a + b) + 1) (Fin.append (m := a) (n := b + 1) F₁ F₂) _ _
    rw [qubitTensor_succ (m := a + b) (Fin.append (m := a) (n := b + 1) F₁ F₂),
      qubitKronecker_apply_split]
    have hlast : Fin.append (m := a) (n := b + 1) F₁ F₂ (Fin.last (a + b)) = F₂ (Fin.last b) := by
      have hl : Fin.last (a + b) = Fin.natAdd a (Fin.last b) := Fin.ext (by simp)
      rw [hl, Fin.append_right]
    have hinit : Fin.append (m := a) (n := b + 1) F₁ F₂ ∘ Fin.castSucc =
        Fin.append F₁ (F₂ ∘ Fin.castSucc) := by
      funext i
      exact Fin.addCases (m := a) (n := b)
        (motive := fun x ↦ Fin.append (m := a) (n := b + 1) F₁ F₂ x.castSucc =
          Fin.append F₁ (F₂ ∘ Fin.castSucc) x)
        (fun x ↦ by
          have hc : (Fin.castAdd b x).castSucc = Fin.castAdd (b + 1) x := Fin.ext rfl
          rw [hc, Fin.append_left, Fin.append_left])
        (fun x ↦ by
          have hc : (Fin.natAdd a x).castSucc = Fin.natAdd a x.castSucc := Fin.ext rfl
          rw [hc, Fin.append_right, Fin.append_right]; rfl) i
    rw [hlast, hinit, ← ih (F₂ ∘ Fin.castSucc)]
    simp only [Matrix.submatrix_apply, qubitTensor_succ F₂, qubitKronecker_apply_split,
      finKronecker_apply, mul_assoc]
    rfl

private theorem finKronecker_qubitTensor_submatrix {a b n : ℕ} (hsum : a + b = n)
    (hn : 2 ^ n = 2 ^ a * 2 ^ b)
    (F₁ : Fin a → Matrix (Fin 2) (Fin 2) ℂ) (F₂ : Fin b → Matrix (Fin 2) (Fin 2) ℂ)
    (F : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hF : ∀ x : Fin (a + b), Fin.append F₁ F₂ x = F (finCongr hsum x)) :
    (finKronecker (qubitTensor a F₁) (qubitTensor b F₂)).submatrix (finCongr hn) (finCongr hn) =
      qubitTensor n F := by
  subst hsum
  rw [qubitTensor_append_eq F₁ F₂]
  congr 1
  funext x
  simpa using hF x

/-- Exact 3-factor / 4-factor block-Kronecker identity (`eq:Lclose` / `eq:l_k_throw_pi`):
$L(k) = (I^{\otimes (k-1)} \otimes \pi_0 \otimes I^{\otimes (n-k)}) +
(I^{\otimes (k-1)} \otimes \pi_1 \otimes I^{\otimes (n-k-1)} \otimes X)$. -/
theorem controlMatrix_eq_finKronecker (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin (n - 1)) :
    let m : ℕ := n - 2 - k.1
    have hn : 2 ^ n = 2 ^ (k.1 + 1) * 2 ^ (m + 1) := by
      have hk := k.isLt
      rw [← pow_add]
      congr 1
      omega
    controlMatrix n X k =
      (finKronecker (qubitKronecker (1 : Matrix (Fin (2 ^ k.1)) (Fin (2 ^ k.1)) ℂ) proj0)
        (1 : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ)).submatrix
        (finCongr hn) (finCongr hn) +
      (finKronecker (qubitKronecker (1 : Matrix (Fin (2 ^ k.1)) (Fin (2 ^ k.1)) ℂ) proj1)
        (qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) X)).submatrix
        (finCongr hn) (finCongr hn) := by
  intro m hn
  have hsum : (k.1 + 1) + (m + 1) = n := by have := k.isLt; omega
  have hL0 : qubitKronecker (1 : Matrix (Fin (2 ^ k.1)) (Fin (2 ^ k.1)) ℂ) proj0 =
      qubitTensor (k.1 + 1) (fun q ↦ if q.1 = k.1 then proj0 else 1) := by
    rw [qubitTensor_succ]
    have hinit : ((fun q : Fin (k.1 + 1) ↦ if q.1 = k.1 then proj0 else 1) ∘ Fin.castSucc) =
        fun _ ↦ 1 := by
      funext q; simp [ne_of_lt q.isLt]
    rw [hinit, qubitTensor_one]
    simp
  have hR0 : (1 : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ) =
      qubitTensor (m + 1) (fun _ ↦ 1) := (qubitTensor_one (m + 1)).symm
  have hL1 : qubitKronecker (1 : Matrix (Fin (2 ^ k.1)) (Fin (2 ^ k.1)) ℂ) proj1 =
      qubitTensor (k.1 + 1) (fun q ↦ if q.1 = k.1 then proj1 else 1) := by
    rw [qubitTensor_succ]
    have hinit : ((fun q : Fin (k.1 + 1) ↦ if q.1 = k.1 then proj1 else 1) ∘ Fin.castSucc) =
        fun _ ↦ 1 := by
      funext q; simp [ne_of_lt q.isLt]
    rw [hinit, qubitTensor_one]
    simp
  have hR1 : qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) X =
      qubitTensor (m + 1) (fun q ↦ if q.1 = m then X else 1) := by
    rw [qubitTensor_succ]
    have hinit : ((fun q : Fin (m + 1) ↦ if q.1 = m then X else 1) ∘ Fin.castSucc) =
        fun _ ↦ 1 := by
      funext q; simp [ne_of_lt q.isLt]
    rw [hinit, qubitTensor_one]
    simp
  rw [hL0, hR0, hL1, hR1, controlMatrix]
  congr 1
  · symm
    refine finKronecker_qubitTensor_submatrix hsum hn _ _ _ fun x ↦ ?_
    exact Fin.addCases (m := k.1 + 1) (n := m + 1)
      (motive := fun x ↦
        Fin.append (fun q : Fin (k.1 + 1) ↦ if q.1 = k.1 then proj0 else 1)
          (fun _ : Fin (m + 1) ↦ 1) x = (if (finCongr hsum x).1 = k.1 then proj0 else 1))
      (fun x ↦ by simp [Fin.append_left])
      (fun x ↦ by
        have hx : k.1 + 1 + x.1 ≠ k.1 := by omega
        simp [Fin.append_right, hx]) x
  · symm
    refine finKronecker_qubitTensor_submatrix hsum hn _ _ _ fun x ↦ ?_
    exact Fin.addCases (m := k.1 + 1) (n := m + 1)
      (motive := fun x ↦
        Fin.append (fun q : Fin (k.1 + 1) ↦ if q.1 = k.1 then proj1 else 1)
          (fun q : Fin (m + 1) ↦ if q.1 = m then X else 1) x =
          (if (finCongr hsum x).1 = k.1 then proj1
            else if (finCongr hsum x).1 = n - 1 then X else 1))
      (fun x ↦ by
        have hlast : x.1 ≠ n - 1 := by have := x.isLt; omega
        simp [Fin.append_left, hlast])
      (fun x ↦ by
        have hkx : k.1 + 1 + x.1 ≠ k.1 := by omega
        have hmx : (k.1 + 1 + x.1 = n - 1) ↔ (x.1 = m) := by omega
        simp [Fin.append_right, hkx, hmx]) x

/-- Explicit action of `controlMatrix (m + 1) X k` on `qubitSplitEquiv m (bitsEquiv m ρ, b)`:
it preserves the control bit tuple `ρ` and acts on the target qubit as `1` when `ρ k = 0` and
as `X` when `ρ k = 1`. -/
theorem controlMatrix_succ_apply_split {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin m)
    (ρ σ : Fin m → Fin 2) (b₁ b₂ : Fin 2) :
    controlMatrix (m + 1) X k
      (qubitSplitEquiv m (bitsEquiv m ρ, b₁))
      (qubitSplitEquiv m (bitsEquiv m σ, b₂)) =
      (if ρ = σ then (1 : ℂ) else 0) * (X ^ (ρ k).1) b₁ b₂ := by
  rw [← bitsEquiv_succ_snoc, ← bitsEquiv_succ_snoc, controlMatrix, controlTerm0, controlTerm1,
    Matrix.add_apply, qubitTensor_bitsEquiv_apply, qubitTensor_bitsEquiv_apply,
    Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have hmk : m ≠ k.1 := ne_of_gt k.isLt
  have hlast1 : (Fin.snoc ρ b₁ : Fin (m + 1) → Fin 2) (Fin.last m) = b₁ := by simp
  have hlast2 : (Fin.snoc σ b₂ : Fin (m + 1) → Fin 2) (Fin.last m) = b₂ := by simp
  simp only [Fin.snoc_castSucc, hlast1, hlast2, Fin.val_castSucc, Fin.val_last,
    Nat.add_sub_cancel, hmk, ↓reduceIte]
  have hprod0 : (∏ i : Fin m,
        (if i.1 = k.1 then proj0 else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (ρ i) (σ i)) =
      (if ρ k = 0 then 1 else 0) * (if ρ = σ then 1 else 0) := by
    by_cases hρσ : ρ = σ
    · subst hρσ
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
      have hrest : ∏ x ∈ Finset.univ.erase k,
          (if x.1 = k.1 then proj0 else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (ρ x) (ρ x) = 1 := by
        refine Finset.prod_eq_one fun x hx ↦ ?_
        have hne : x.1 ≠ k.1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hx)
        simp [hne]
      rw [hrest, one_mul]
      generalize ρ k = bk
      fin_cases bk <;> simp
    · have hex : ∃ i : Fin m, ρ i ≠ σ i := Function.ne_iff.mp hρσ
      rcases hex with ⟨i, hi⟩
      simp only [hρσ, ↓reduceIte, mul_zero]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases hik : i.1 = k.1
      · simp [hik, proj0, diagonal_apply_ne _ hi]
      · simp [hik, Matrix.one_apply_ne hi]
  have hprod1 : (∏ i : Fin m,
        (if i.1 = k.1 then proj1 else if i.1 = m then X else (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (ρ i) (σ i)) =
      (if ρ k = 1 then 1 else 0) * (if ρ = σ then 1 else 0) := by
    by_cases hρσ : ρ = σ
    · subst hρσ
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
      have hrest : ∏ x ∈ Finset.univ.erase k,
          (if x.1 = k.1 then proj1 else if x.1 = m then X else (1 : Matrix (Fin 2) (Fin 2) ℂ))
            (ρ x) (ρ x) = 1 := by
        refine Finset.prod_eq_one fun x hx ↦ ?_
        have hne : x.1 ≠ k.1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hx)
        have hxm : x.1 ≠ m := ne_of_lt x.isLt
        simp [hne, hxm]
      rw [hrest, one_mul]
      generalize ρ k = bk
      fin_cases bk <;> simp
    · have hex : ∃ i : Fin m, ρ i ≠ σ i := Function.ne_iff.mp hρσ
      rcases hex with ⟨i, hi⟩
      simp only [hρσ, ↓reduceIte, mul_zero]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_cases hik : i.1 = k.1
      · simp [hik, proj1, diagonal_apply_ne _ hi]
      · have him : i.1 ≠ m := ne_of_lt i.isLt
        simp [hik, him, Matrix.one_apply_ne hi]
  rw [hprod0, hprod1, hlast1, hlast2]
  generalize ρ k = bk
  by_cases hρσ : ρ = σ <;> fin_cases bk <;> simp [hρσ]

/-- Two-qubit controlled-$X$ core $\pi_0 \otimes I + \pi_1 \otimes X \in \mathbf{U}(4)$ from
equation `(6)`. -/
def twoQubitCore (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  qubitKronecker (m := 1) proj0 1 + qubitKronecker (m := 1) proj1 X

/-- For every $X$ satisfying Definition `def:X`, the two-qubit core
$\pi_0 \otimes I + \pi_1 \otimes X$ is unitary with determinant $-1$ (hence lies in
$\mathbf{U}(4) \setminus \mathbf{SU}(4)$). -/
theorem det_twoQubitCore_of_isXMatrix {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) :
    (twoQubitCore X).det = -1 := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin (2 ^ 2) :=
    finSumFinEquiv.trans (finCongr (by decide : 2 + 2 = 2 ^ 2))
  have heq : twoQubitCore X =
      (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 X).submatrix e.symm e.symm := by
    ext p q
    obtain ⟨s₁, rfl⟩ := e.surjective p
    obtain ⟨s₂, rfl⟩ := e.surjective q
    let j0 : Fin (2 ^ 1) := ⟨0, by decide⟩
    let j1 : Fin (2 ^ 1) := ⟨1, by decide⟩
    have he : ∀ s : Fin 2 ⊕ Fin 2,
        e s = qubitSplitEquiv 1 (match s with | Sum.inl b => (j0, b) | Sum.inr b => (j1, b)) := by
      rintro (b | b) <;> fin_cases b <;> apply Fin.ext <;>
        (simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, qubitSplitEquiv_val];
          decide)
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases s₁ with b₁ | b₁ <;> rcases s₂ with b₂ | b₂ <;>
      (simp only [twoQubitCore, he, Matrix.add_apply, qubitKronecker_apply_split,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂];
        fin_cases b₁ <;> fin_cases b₂ <;> simp [j0, j1])
  rw [heq, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    one_mul, det_of_isXMatrix hX]

theorem twoQubitCore_not_mem_specialUnitaryGroup {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) :
    twoQubitCore X ∉ Matrix.specialUnitaryGroup (Fin (2 ^ 2)) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, det_twoQubitCore_of_isXMatrix hX]
  intro h
  norm_num at h

theorem twoQubitCore_mem_unitaryGroup {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) :
    twoQubitCore X ∈ Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, twoQubitCore]
  have hzero : ∀ B : Matrix (Fin 2) (Fin 2) ℂ, qubitKronecker (m := 1) 0 B = 0 := fun B ↦ by
    ext p q; simp [qubitKronecker_apply]
  rw [conjTranspose_add, qubitKronecker_conjTranspose, qubitKronecker_conjTranspose,
    proj0_conjTranspose, proj1_conjTranspose, conjTranspose_one, hX.conjTranspose_eq_self,
    add_mul, mul_add, mul_add, qubitKronecker_mul, qubitKronecker_mul, qubitKronecker_mul,
    qubitKronecker_mul, proj0_mul_proj0, proj0_mul_proj1, proj1_mul_proj0, proj1_mul_proj1,
    one_mul, mul_one, hX.mul_self, hzero, hzero, add_zero, zero_add, ← qubitKronecker_add_left,
    proj0_add_proj1, qubitKronecker_one]

/-- Qubit-renumbered canonical two-qubit gate $\widetilde{L} =
I^{\otimes (n-2)} \otimes (\pi_0 \otimes I + \pi_1 \otimes X)$ from equation `(6)`. -/
def tildeControlMatrix (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  qubitTensor n (fun q ↦ if q.1 = n - 2 then proj0 else 1) +
    qubitTensor n (fun q ↦ if q.1 = n - 2 then proj1 else if q.1 = n - 1 then X else 1)

theorem tildeControlMatrix_eq_qubitKronecker {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ) :
    tildeControlMatrix (m + 2) X =
      qubitKronecker
        (qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) proj0) 1 +
      qubitKronecker
        (qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) proj1) X := by
  let F0 : Fin (m + 2) → Matrix (Fin 2) (Fin 2) ℂ := fun q ↦ if q.1 = m then proj0 else 1
  let F1 : Fin (m + 2) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun q ↦ if q.1 = m then proj1 else if q.1 = m + 1 then X else 1
  change qubitTensor (m + 2) F0 + qubitTensor (m + 2) F1 = _
  rw [qubitTensor_succ, qubitTensor_succ, qubitTensor_succ, qubitTensor_succ]
  have hF0_init : (F0 ∘ Fin.castSucc) ∘ Fin.castSucc = fun _ ↦ 1 := by
    ext q i j
    simp [F0, ne_of_lt q.isLt]
  have hF1_init : (F1 ∘ Fin.castSucc) ∘ Fin.castSucc = fun _ ↦ 1 := by
    ext q i j
    have h1 : q.1 ≠ m := ne_of_lt q.isLt
    have h2 : q.1 ≠ m + 1 := by omega
    simp [F1, h1, h2]
  have hF0_mid : (F0 ∘ Fin.castSucc) (Fin.last m) = proj0 := by simp [F0]
  have hF0_last : F0 (Fin.last (m + 1)) = 1 := by simp [F0]
  have hF1_mid : (F1 ∘ Fin.castSucc) (Fin.last m) = proj1 := by simp [F1]
  have hF1_last : F1 (Fin.last (m + 1)) = X := by simp [F1]
  rw [hF0_init, hF1_init, qubitTensor_one, hF0_mid, hF0_last, hF1_mid, hF1_last]

theorem tildeControlMatrix_eq_finKronecker_twoQubitCore (m : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    tildeControlMatrix (m + 2) X =
      (finKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (twoQubitCore X)).submatrix
        (finCongr (by rw [← pow_add])) (finCongr (by rw [← pow_add])) := by
  rw [tildeControlMatrix_eq_qubitKronecker]
  ext p q
  obtain ⟨⟨j₁', b₁⟩, rfl⟩ := (qubitSplitEquiv (m + 1)).surjective p
  obtain ⟨⟨j₂', b₂⟩, rfl⟩ := (qubitSplitEquiv (m + 1)).surjective q
  obtain ⟨⟨j₁, c₁⟩, rfl⟩ := (qubitSplitEquiv m).surjective j₁'
  obtain ⟨⟨j₂, c₂⟩, rfl⟩ := (qubitSplitEquiv m).surjective j₂'
  have hidx : ∀ (j : Fin (2 ^ m)) (c b : Fin 2),
      finCongr (by rw [← pow_add] : 2 ^ (m + 2) = 2 ^ m * 2 ^ 2)
        (qubitSplitEquiv (m + 1) (qubitSplitEquiv m (j, c), b)) =
      finProdFinEquiv (j, qubitSplitEquiv 1 (c, b)) := fun j c b ↦ by
    apply Fin.ext
    simp only [finCongr_apply, Fin.val_cast, qubitSplitEquiv_val, finProdFinEquiv_apply_val]
    ring
  simp only [Matrix.submatrix_apply, hidx, finKronecker_apply_finProdFinEquiv, Matrix.add_apply,
    twoQubitCore, qubitKronecker_apply_split]
  ring

/-- Renumbering control qubit `k` and control qubit `m` transforms `controlMatrix (m + 2) X k`
into `tildeControlMatrix (m + 2) X`. -/
theorem controlMatrix_reindex_swap {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin (m + 1)) :
    let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap k.castSucc (Fin.last m).castSucc
    let perm : Equiv.Perm (Fin (2 ^ (m + 2))) :=
      (bitsEquiv (m + 2)).symm.trans ((Equiv.arrowCongr τ (Equiv.refl (Fin 2))).trans
        (bitsEquiv (m + 2)))
    (controlMatrix (m + 2) X k).submatrix perm perm = tildeControlMatrix (m + 2) X := by
  intro τ perm
  have htilde : tildeControlMatrix (m + 2) X = controlMatrix (m + 2) X (Fin.last m) := by rfl
  rw [htilde]
  ext p q
  obtain ⟨⟨j₁, b₁⟩, rfl⟩ := (qubitSplitEquiv (m + 1)).surjective p
  obtain ⟨⟨j₂, b₂⟩, rfl⟩ := (qubitSplitEquiv (m + 1)).surjective q
  obtain ⟨ρ, rfl⟩ := (bitsEquiv (m + 1)).surjective j₁
  obtain ⟨σ, rfl⟩ := (bitsEquiv (m + 1)).surjective j₂
  let τ₀ : Equiv.Perm (Fin (m + 1)) := Equiv.swap k (Fin.last m)
  have hτ_snoc : ∀ (f : Fin (m + 1) → Fin 2) (b : Fin 2),
      Fin.snoc f b ∘ τ.symm = Fin.snoc (f ∘ τ₀.symm) b := by
    intro f b
    funext q
    refine Fin.lastCases ?_ ?_ q
    · simp only [Function.comp_apply, Fin.snoc_last]
      have hlast1 : Fin.last (m + 1) ≠ k.castSucc := by
        intro heq; exact absurd (congr_arg Fin.val heq) (ne_of_gt k.isLt)
      have hlast2 : Fin.last (m + 1) ≠ (Fin.last m).castSucc := by
        intro heq; exact absurd (congr_arg Fin.val heq) (by simp)
      have hfix : τ.symm (Fin.last (m + 1)) = Fin.last (m + 1) := by
        simp [τ, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hlast1 hlast2]
      rw [hfix, Fin.snoc_last]
    · intro i
      simp only [Function.comp_apply, Fin.snoc_castSucc]
      have hcast : τ.symm i.castSucc = (τ₀.symm i).castSucc := by
        simp only [τ, τ₀, Equiv.symm_swap]
        by_cases hik : i = k
        · subst hik; simp
        · by_cases him : i = Fin.last m
          · subst him; simp
          · have h1 : i.castSucc ≠ k.castSucc := fun h ↦ hik (Fin.castSucc_inj.mp h)
            have h2 : i.castSucc ≠ (Fin.last m).castSucc := fun h ↦ him (Fin.castSucc_inj.mp h)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hik him]
      rw [hcast, Fin.snoc_castSucc]
  have hperm_split : ∀ (f : Fin (m + 1) → Fin 2) (b : Fin 2),
      perm (qubitSplitEquiv (m + 1) (bitsEquiv (m + 1) f, b)) =
        qubitSplitEquiv (m + 1) (bitsEquiv (m + 1) (f ∘ τ₀.symm), b) := by
    intro f b
    rw [← bitsEquiv_succ_snoc, ← bitsEquiv_succ_snoc]
    simp only [perm, Equiv.trans_apply, Equiv.symm_apply_apply]
    congr 1
    exact hτ_snoc f b
  simp only [Matrix.submatrix_apply, hperm_split, controlMatrix_succ_apply_split]
  have heq : (ρ ∘ τ₀.symm = σ ∘ τ₀.symm) ↔ (ρ = σ) :=
    ⟨fun h ↦ funext fun i ↦ by simpa using congr_fun h (τ₀ i), fun h ↦ h ▸ rfl⟩
  have hbit : (ρ ∘ τ₀.symm) k = ρ (Fin.last m) := by
    simp [τ₀, Equiv.symm_swap]
  simp only [heq, hbit]

/-- Pairwise commutativity of control operators: $\forall k, m \in \{1, \dots, n-1\}$,
$L(k) L(m) = L(m) L(k)$ (`prop:L_commut`). -/
theorem controlMatrix_commute (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (k m : Fin (n - 1)) :
    Commute (controlMatrix n X k) (controlMatrix n X m) := by
  rw [Commute, SemiconjBy]
  by_cases hkm : k = m
  · subst hkm; rfl
  · have hk_lt : k.1 < n - 1 := k.isLt
    have hm_lt : m.1 < n - 1 := m.isLt
    have hval_ne : k.1 ≠ m.1 := Fin.val_ne_of_ne hkm
    simp only [controlMatrix, controlTerm0, controlTerm1]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
    simp only [qubitTensor_mul]
    have h00 : (fun q : Fin n ↦
          (if q.1 = k.1 then proj0 else 1) * (if q.1 = m.1 then proj0 else 1)) =
        (fun q : Fin n ↦
          (if q.1 = m.1 then proj0 else 1) * (if q.1 = k.1 then proj0 else 1)) := by
      ext q i j; by_cases hqk : q.1 = k.1
      · simp [hqk, hval_ne]
      · by_cases hqm : q.1 = m.1 <;> simp [hqk, hqm]
    have h01 : (fun q : Fin n ↦
          (if q.1 = k.1 then proj0 else 1) *
            (if q.1 = m.1 then proj1 else if q.1 = n - 1 then X else 1)) =
        (fun q : Fin n ↦
          (if q.1 = m.1 then proj1 else if q.1 = n - 1 then X else 1) *
            (if q.1 = k.1 then proj0 else 1)) := by
      ext q i j; by_cases hqk : q.1 = k.1
      · simp [hqk, hval_ne, ne_of_lt hk_lt]
      · by_cases hqm : q.1 = m.1 <;> simp [hqk, hqm]
    have h10 : (fun q : Fin n ↦
          (if q.1 = k.1 then proj1 else if q.1 = n - 1 then X else 1) *
            (if q.1 = m.1 then proj0 else 1)) =
        (fun q : Fin n ↦
          (if q.1 = m.1 then proj0 else 1) *
            (if q.1 = k.1 then proj1 else if q.1 = n - 1 then X else 1)) := by
      ext q i j; by_cases hqm : q.1 = m.1
      · simp [hqm, hval_ne.symm, ne_of_lt hm_lt]
      · by_cases hqk : q.1 = k.1 <;> simp [hqk, hqm]
    have h11 : (fun q : Fin n ↦
          (if q.1 = k.1 then proj1 else if q.1 = n - 1 then X else 1) *
            (if q.1 = m.1 then proj1 else if q.1 = n - 1 then X else 1)) =
        (fun q : Fin n ↦
          (if q.1 = m.1 then proj1 else if q.1 = n - 1 then X else 1) *
            (if q.1 = k.1 then proj1 else if q.1 = n - 1 then X else 1)) := by
      ext q i j; by_cases hqk : q.1 = k.1
      · simp [hqk, hval_ne, ne_of_lt hk_lt]
      · by_cases hqm : q.1 = m.1
        · simp [hqm, ne_of_lt hm_lt]
        · simp [hqk, hqm]
    rw [h00, h01, h10, h11]; abel

/-- Commutator form $[L(k), L(m)] = L(k) L(m) - L(m) L(k) = 0$ of Proposition `prop:L_commut`. -/
theorem controlMatrix_commutator_eq_zero (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (k m : Fin (n - 1)) :
    controlMatrix n X k * controlMatrix n X m -
      controlMatrix n X m * controlMatrix n X k = 0 :=
  sub_eq_zero.mpr (controlMatrix_commute n X k m).eq

theorem controlMatrix_mul_self_of_sq_eq_one (n : ℕ) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ^ 2 = 1) (k : Fin (n - 1)) :
    controlMatrix n X k * controlMatrix n X k = 1 := by
  have hk_lt : k.1 < n - 1 := k.isLt
  have hkn : n - 1 ≠ k.1 := ne_of_gt hk_lt
  simp only [controlMatrix, controlTerm0, controlTerm1]
  rw [add_mul, mul_add, mul_add]
  simp only [qubitTensor_mul]
  have hcross1 : qubitTensor n (fun q : Fin n ↦
      (if q.1 = k.1 then proj0 else 1) *
        (if q.1 = k.1 then proj1 else if q.1 = n - 1 then X else 1)) = 0 := by
    ext p r; obtain ⟨ρ, rfl⟩ := (bitsEquiv n).surjective p
    obtain ⟨σ, rfl⟩ := (bitsEquiv n).surjective r
    rw [qubitTensor_bitsEquiv_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨k.1, by omega⟩) (by simp)
  have hcross2 : qubitTensor n (fun q : Fin n ↦
      (if q.1 = k.1 then proj1 else if q.1 = n - 1 then X else 1) *
        (if q.1 = k.1 then proj0 else 1)) = 0 := by
    ext p r; obtain ⟨ρ, rfl⟩ := (bitsEquiv n).surjective p
    obtain ⟨σ, rfl⟩ := (bitsEquiv n).surjective r
    rw [qubitTensor_bitsEquiv_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨k.1, by omega⟩) (by simp)
  rw [hcross1, hcross2, add_zero, zero_add]
  have h00 : (fun q : Fin n ↦
      (if q.1 = k.1 then proj0 else 1) * (if q.1 = k.1 then proj0 else 1)) =
      (fun q : Fin n ↦ if q.1 = k.1 then proj0 else 1) := by
    ext q i j; by_cases hq : q.1 = k.1 <;> simp [hq]
  have h11 : (fun q : Fin n ↦
      (if q.1 = k.1 then proj1 else if q.1 = n - 1 then X else 1) *
        (if q.1 = k.1 then proj1 else if q.1 = n - 1 then X else 1)) =
      (fun q : Fin n ↦ if q.1 = k.1 then proj1 else 1) := by
    ext q i j; by_cases hqk : q.1 = k.1
    · simp [hqk]
    · by_cases hqn : q.1 = n - 1
      · have hX' : X * X = 1 := by simpa [sq] using hX
        simp [hqn, hkn, hX']
      · simp [hqk, hqn]
  rw [h00, h11]
  ext p r
  obtain ⟨ρ, rfl⟩ := (bitsEquiv n).surjective p
  obtain ⟨σ, rfl⟩ := (bitsEquiv n).surjective r
  simp only [Matrix.add_apply, qubitTensor_bitsEquiv_apply]
  let kFin : Fin n := ⟨k.1, by omega⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ kFin),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ kFin)]
  have hsum : (if kFin.1 = k.1 then proj0 else 1) (ρ kFin) (σ kFin) +
      (if kFin.1 = k.1 then proj1 else 1) (ρ kFin) (σ kFin) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (ρ kFin) (σ kFin) := by
    have hk : kFin.1 = k.1 := rfl
    simp only [hk, ↓reduceIte, ← Matrix.add_apply, proj0_add_proj1]
  have hrest : (∏ x ∈ Finset.univ.erase kFin,
      (if x.1 = k.1 then proj1 else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (ρ x) (σ x)) =
      ∏ x ∈ Finset.univ.erase kFin,
      (if x.1 = k.1 then proj0 else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (ρ x) (σ x) :=
    Finset.prod_congr rfl fun x hx ↦ by
      simp [show x.1 ≠ k.1 from fun h ↦ Finset.ne_of_mem_erase hx (Fin.ext h)]
  rw [hrest, ← mul_add, hsum]
  have hone : ∏ x ∈ Finset.univ.erase kFin,
      (if x.1 = k.1 then proj0 else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (ρ x) (σ x) =
      ∏ x ∈ Finset.univ.erase kFin, (1 : Matrix (Fin 2) (Fin 2) ℂ) (ρ x) (σ x) :=
    Finset.prod_congr rfl fun x hx ↦ by
      simp [show x.1 ≠ k.1 from fun h ↦ Finset.ne_of_mem_erase hx (Fin.ext h)]
  rw [hone, Finset.prod_erase_mul _ _ (Finset.mem_univ kFin), ← qubitTensor_bitsEquiv_apply,
    qubitTensor_one]

theorem controlMatrix_mem_unitaryGroup (n : ℕ) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) (k : Fin (n - 1)) :
    controlMatrix n X k ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  have hkn : n - 1 ≠ k.1 := ne_of_gt k.isLt
  have hself : (controlMatrix n X k)ᴴ = controlMatrix n X k := by
    have hXH := hX.conjTranspose_eq_self
    simp only [controlMatrix, controlTerm0, controlTerm1, conjTranspose_add,
      qubitTensor_conjTranspose]
    congr 2 <;> ext q i j
    · by_cases hq : q.1 = k.1
      · simp only [hq, ↓reduceIte, proj0_conjTranspose]
      · simp only [hq, ↓reduceIte, conjTranspose_one]
    · by_cases hqk : q.1 = k.1
      · simp only [hqk, ↓reduceIte, proj1_conjTranspose]
      · by_cases hqn : q.1 = n - 1
        · simp only [hqn, hkn, ↓reduceIte, hXH]
        · simp only [hqk, hqn, ↓reduceIte, conjTranspose_one]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hself]
  exact controlMatrix_mul_self_of_sq_eq_one n hX.sq_eq_one k

/-- Canonical bijection `Fin 2 ≃ Bool` sending `0 ↦ false` and `1 ↦ true`. -/
def finTwoBoolEquiv : Fin 2 ≃ Bool where
  toFun b := decide (b = 1)
  invFun b := if b then 1 else 0
  left_inv b := by fin_cases b <;> rfl
  right_inv b := by cases b <;> rfl

@[simp] theorem finTwoBoolEquiv_zero : finTwoBoolEquiv 0 = false := by rfl
@[simp] theorem finTwoBoolEquiv_one : finTwoBoolEquiv 1 = true := by rfl
@[simp] theorem finTwoBoolEquiv_symm_false : finTwoBoolEquiv.symm false = 0 := by rfl
@[simp] theorem finTwoBoolEquiv_symm_true : finTwoBoolEquiv.symm true = 1 := by rfl

/-- Big-endian bijection `(Fin n → Bool) ≃ Fin (2 ^ n)` via `finTwoBoolEquiv` and `bitsEquiv`. -/
def qubitBoolEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Equiv.piCongrRight fun _ ↦ finTwoBoolEquiv.symm).trans (bitsEquiv n)

@[simp] theorem qubitBoolEquiv_apply (n : ℕ) (x : Fin n → Bool) :
    qubitBoolEquiv n x = bitsEquiv n (fun i ↦ finTwoBoolEquiv.symm (x i)) := by rfl

/-- Matrix-entry equivalence between `controlMatrix (m + 1) pauliX k` and
`QuantumInformation.cnotOp` with control `k.castSucc` and target `Fin.last m`. -/
theorem controlMatrix_pauliX_eq_cnotOp_inner {m : ℕ} (k : Fin m) (x y : Fin (m + 1) → Bool) :
    controlMatrix (m + 1) pauliX k (qubitBoolEquiv (m + 1) x) (qubitBoolEquiv (m + 1) y) =
      ⟪QuantumInformation.ket x,
        QuantumInformation.cnotOp (Fin.castSucc_ne_last k) (QuantumInformation.ket y)⟫_ℂ := by
  let x' : Fin m → Fin 2 := fun i ↦ finTwoBoolEquiv.symm (x i.castSucc)
  let y' : Fin m → Fin 2 := fun i ↦ finTwoBoolEquiv.symm (y i.castSucc)
  have hx : qubitBoolEquiv (m + 1) x =
      qubitSplitEquiv m (bitsEquiv m x', finTwoBoolEquiv.symm (x (Fin.last m))) := by
    rw [qubitBoolEquiv_apply, ← bitsEquiv_succ_snoc]
    congr 1; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [x']
  have hy : qubitBoolEquiv (m + 1) y =
      qubitSplitEquiv m (bitsEquiv m y', finTwoBoolEquiv.symm (y (Fin.last m))) := by
    rw [qubitBoolEquiv_apply, ← bitsEquiv_succ_snoc]
    congr 1; funext i; refine Fin.lastCases ?_ ?_ i <;> simp [y']
  rw [hx, hy, controlMatrix_succ_apply_split, QuantumInformation.cnotOp_ket,
    QuantumInformation.inner_ket_left, QuantumInformation.ket_apply]
  by_cases hxy : x' = y'
  · have hcast : ∀ i : Fin m, x i.castSucc = y i.castSucc := fun i ↦
      finTwoBoolEquiv.symm.injective (congr_fun hxy i)
    simp only [hxy, ↓reduceIte, one_mul]
    have hfun : ∀ z : Fin (m + 1) → Bool, (∀ i : Fin m, z i.castSucc = y i.castSucc) →
        (x = z ↔ x (Fin.last m) = z (Fin.last m)) := fun z hz ↦
      ⟨fun h ↦ h ▸ rfl, fun h ↦ funext (Fin.lastCases h (fun i ↦ by rw [hcast i, hz i]))⟩
    cases hyk : y k.castSucc
    · have hiff := hfun y (fun _ ↦ rfl)
      simp only [Bool.false_eq_true, ↓reduceIte, hiff]
      cases x (Fin.last m) <;> cases y (Fin.last m) <;> simp [y', hyk]
    · have hiff := hfun (QuantumInformation.bitFlip (Fin.last m) y)
        (fun i ↦ QuantumInformation.bitFlip_ne y (Fin.castSucc_ne_last i))
      simp only [↓reduceIte, hiff, QuantumInformation.bitFlip_same]
      cases x (Fin.last m) <;> cases y (Fin.last m) <;> simp [y', hyk]
  · have hne : ∃ i : Fin m, x i.castSucc ≠ y i.castSucc := by
      by_contra h
      push Not at h
      exact hxy (funext fun i ↦ congr_arg finTwoBoolEquiv.symm (h i))
    rcases hne with ⟨i, hi⟩
    have hneq : x ≠ if y k.castSucc then QuantumInformation.bitFlip (Fin.last m) y else y := by
      intro heq
      have := congr_fun heq i.castSucc
      split_ifs at this
      · rw [QuantumInformation.bitFlip_ne y (Fin.castSucc_ne_last i)] at this; exact hi this
      · exact hi this
    simp [hxy, hneq]

/-! ### Control sequences $A_n$ and tail operator $U_{\mathrm{tail}}$ (`eq:U_tail_def`) -/

/-- Sequence $A_n$ of $2^{n-1}$ control-qubit indices in $\{1, \dots, n-1\}$
(represented 0-based as `Fin (n - 1)`). -/
abbrev ControlSeq (n : ℕ) : Type :=
  Fin (2 ^ (n - 1)) → Fin (n - 1)

/-- Single recurrent factor $(I_{2^{n-1}} \otimes D_1(\beta_i)) \cdot L(A_n(i))$ on $n$ qubits. -/
noncomputable def uTailStep (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin (n - 1)) (β : ℝ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  have hn : (n - 1) + 1 = n := by have := k.isLt; omega
  (qubitKronecker (1 : Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) ℂ) (diagSU2 β)).submatrix
    (finCongr (congr_arg (2 ^ ·) hn.symm)) (finCongr (congr_arg (2 ^ ·) hn.symm)) *
    controlMatrix n X k

@[simp]
theorem uTailStep_succ {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin m) (β : ℝ) :
    uTailStep (m + 1) X k β =
      qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (diagSU2 β) *
        controlMatrix (m + 1) X k := by
  simp [uTailStep]

/-- Recurrent tail product
$U_{\mathrm{tail}} = \prod_{i=1}^{2^{n-1}} \bigl((I_{2^{n-1}} \otimes D_1(\beta_i)) \cdot
L(A_n(i))\bigr)$ (`eq:U_tail_def`), multiplied in left-to-right index order. -/
noncomputable def uTail (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (A : ControlSeq n)
    (β : Fin (2 ^ (n - 1)) → ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (List.ofFn fun i : Fin (2 ^ (n - 1)) ↦ uTailStep n X (A i) (β i)).prod

theorem uTail_def (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (A : ControlSeq n)
    (β : Fin (2 ^ (n - 1)) → ℝ) :
    uTail n X A β =
      (List.ofFn fun i : Fin (2 ^ (n - 1)) ↦ uTailStep n X (A i) (β i)).prod := by
  rfl

end Papers.arxiv_2510_11735
