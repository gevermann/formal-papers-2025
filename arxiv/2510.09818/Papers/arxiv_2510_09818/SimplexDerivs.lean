module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Yin Lee, Samy Tindel, "On the Fourier
   dimension of fractional Brownian graphs", arXiv:2510.09818, https://arxiv.org/abs/2510.09818v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09818.Defs
public import Papers.arxiv_2510_09818.VarianceDerivatives
public import Papers.arxiv_2510_09818.SimplexIndices

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multivariate Partial Derivatives and Variable Projection (`lem:variables`)

This module develops iterated coordinate partial derivatives and the prefix induction proving
Lemma `lem:variables` (`\eqref{E:sigmaG}`, `\eqref{E:sigmaG:s}`) from `arXiv:2510.09818v1`:

- `iteratedPartialDeriv`: folded coordinate differentiation along `L : List (Fin n)`, symmetry of
  mixed partials (`partialDeriv_comm_of_isOpen`, `iteratedPartialDeriv_perm_of_isOpen`), and
  chain-rule helper `hasDerivAt_update_partialDeriv`.
- `prefixSigns`, `prefixFun`, `extendSigmaChoice`, `nonZeroInActiveEmb`, `prefixNonZeroDiffList`:
  the prefix stages of `applySigmaSigns` and `applySigmaFun` used for inductive integration by
  parts and integrability proofs.
- `applySigmaFun_fbmGaussianExp_eq` (`lem:variables`): variable-projection identity reducing
  `applySigmaFun T σ (fbmGaussianExp H ε) (extendVar α u)` to `iteratedPartialDeriv` along
  `sigmaDiffList σ ε`.
-/

public section

open Finset

namespace Papers.arxiv_2510_09818

section MultivariatePartialDerivs

/-- Iterated partial derivative `∂_{i₁} ⋯ ∂_{i_k} F` applied along `L : List (Fin n)`. -/
noncomputable def iteratedPartialDeriv {n : ℕ} (L : List (Fin n)) (F : (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ℝ := L.foldr partialDeriv F

theorem iteratedPartialDeriv_def {n : ℕ} (L : List (Fin n)) (F : (Fin n → ℝ) → ℝ) :
    iteratedPartialDeriv L F = L.foldr partialDeriv F := by rfl

@[simp]
theorem iteratedPartialDeriv_nil {n : ℕ} (F : (Fin n → ℝ) → ℝ) :
    iteratedPartialDeriv [] F = F := by rfl

@[simp]
theorem iteratedPartialDeriv_cons {n : ℕ} (i : Fin n) (L : List (Fin n))
    (F : (Fin n → ℝ) → ℝ) :
    iteratedPartialDeriv (i :: L) F = partialDeriv i (iteratedPartialDeriv L F) := by rfl

/-- Coordinate update curve `t ↦ Function.update x i t` has derivative `Pi.single i 1`. -/
theorem hasDerivAt_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
  have heq : (fun t : ℝ ↦ Function.update x i t) =
      fun t ↦ x + (t - x i) • Pi.single i (1 : ℝ) :=
    funext fun t ↦ funext fun j ↦ by by_cases hji : j = i <;> simp [hji]
  have h1 := ((by simpa using (hasDerivAt_id (x i)).sub_const (x i) :
    HasDerivAt (fun t ↦ t - x i) 1 (x i))).smul_const (Pi.single i (1 : ℝ) : Fin n → ℝ)
  rw [heq]; exact ((hasDerivAt_const (x i) x).fun_add h1).congr_deriv (by simp)

theorem iteratedPartialDeriv_append {n : ℕ} (L₁ L₂ : List (Fin n)) (F : (Fin n → ℝ) → ℝ) :
    iteratedPartialDeriv (L₁ ++ L₂) F = iteratedPartialDeriv L₁ (iteratedPartialDeriv L₂ F) := by
  induction L₁ <;> simp [iteratedPartialDeriv_cons, *]

theorem partialDeriv_congr_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {F G : (Fin n → ℝ) → ℝ} (hFG : ∀ x ∈ U, F x = G x) {x : Fin n → ℝ} (hx : x ∈ U)
    (i : Fin n) : partialDeriv i F x = partialDeriv i G x := by
  have hcont : Continuous fun t : ℝ ↦ Function.update x i t :=
    continuous_const.update i continuous_id
  have hx' : Function.update x i (x i) ∈ U := by simpa using hx
  rw [partialDeriv_apply, partialDeriv_apply]
  exact Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono
    ((hcont.continuousAt (x := x i)).preimage_mem_nhds (hU.mem_nhds hx')) fun t ht ↦ hFG _ ht)

theorem iteratedPartialDeriv_congr_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {F G : (Fin n → ℝ) → ℝ} (hFG : ∀ x ∈ U, F x = G x) (L : List (Fin n))
    {x : Fin n → ℝ} (hx : x ∈ U) :
    iteratedPartialDeriv L F x = iteratedPartialDeriv L G x := by
  induction L generalizing x with
  | nil => exact hFG x hx
  | cons i L ih => exact partialDeriv_congr_isOpen hU (fun _ hy ↦ ih hy) hx i

theorem partialDeriv_eq_fderiv_of_differentiableAt {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hF : DifferentiableAt ℝ F x) (i : Fin n) :
    partialDeriv i F x = fderiv ℝ F x (Pi.single i (1 : ℝ)) := by
  have hF' : HasFDerivAt F (fderiv ℝ F x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hF.hasFDerivAt
  rw [partialDeriv_apply]; exact (hF'.comp_hasDerivAt (x i) (hasDerivAt_update x i)).deriv

theorem hasDerivAt_update_partialDeriv {I : ℕ} {U : Set (Fin I → ℝ)} (hU : IsOpen U)
    {F : (Fin I → ℝ) → ℝ} (hF : ContDiffOn ℝ ⊤ F U) {s : Fin I → ℝ} (hs : s ∈ U) (i : Fin I) :
    HasDerivAt (fun t : ℝ ↦ F (Function.update s i t)) (partialDeriv i F s) (s i) := by
  have hF' : DifferentiableAt ℝ F s := (hF.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)
  have hF_upd : HasFDerivAt F (fderiv ℝ F s) (Function.update s i (s i)) := by
    simpa [Function.update_eq_self] using hF'.hasFDerivAt
  rw [partialDeriv_eq_fderiv_of_differentiableAt hF' i]
  exact hF_upd.comp_hasDerivAt (s i) (hasDerivAt_update s i)

theorem contDiffOn_partialDeriv_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ⊤ F U) (i : Fin n) :
    ContDiffOn ℝ ⊤ (partialDeriv i F) U := by
  let ev : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
  exact (ev.contDiff.comp_contDiffOn (hF.fderiv_of_isOpen hU le_top)).congr fun _ hx ↦
    partialDeriv_eq_fderiv_of_differentiableAt
      ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) i

theorem contDiffOn_iteratedPartialDeriv_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ⊤ F U) (L : List (Fin n)) :
    ContDiffOn ℝ ⊤ (iteratedPartialDeriv L F) U := by
  induction L with
  | nil => exact hF
  | cons i _ ih => exact contDiffOn_partialDeriv_of_isOpen hU ih i

theorem partialDeriv_comm_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ⊤ F U) {x : Fin n → ℝ} (hx : x ∈ U)
    (i j : Fin n) :
    partialDeriv i (partialDeriv j F) x = partialDeriv j (partialDeriv i F) x := by
  have hfd : ContDiffOn ℝ ⊤ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU le_top
  have hdiff_fd := (hfd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have heval : ∀ a b : Fin n, partialDeriv a (partialDeriv b F) x =
      fderiv ℝ (fderiv ℝ F) x (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) := fun a b ↦ by
    let evb : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))
    rw [partialDeriv_congr_isOpen hU (fun y hy ↦ partialDeriv_eq_fderiv_of_differentiableAt
      ((hF.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) b) hx a]
    have hcomp : HasFDerivAt (fun y ↦ evb (fderiv ℝ F y))
        (evb.comp (fderiv ℝ (fderiv ℝ F) x)) x := evb.hasFDerivAt.comp x hdiff_fd.hasFDerivAt
    change partialDeriv a (fun y ↦ evb (fderiv ℝ F y)) x = _
    rw [partialDeriv_eq_fderiv_of_differentiableAt hcomp.differentiableAt a, hcomp.fderiv]; rfl
  rw [heval i j, heval j i]
  exact ((hF.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt le_top).eq _ _

theorem iteratedPartialDeriv_perm_of_isOpen {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {F : (Fin n → ℝ) → ℝ} (hF : ContDiffOn ℝ ⊤ F U) {L₁ L₂ : List (Fin n)}
    (hperm : L₁.Perm L₂) {x : Fin n → ℝ} (hx : x ∈ U) :
    iteratedPartialDeriv L₁ F x = iteratedPartialDeriv L₂ F x := by
  induction hperm generalizing x with
  | nil => rfl
  | cons a _ ih => exact partialDeriv_congr_isOpen hU (fun _ hy ↦ ih hy) hx a
  | swap a b l =>
    exact partialDeriv_comm_of_isOpen hU (contDiffOn_iteratedPartialDeriv_of_isOpen hU hF l) hx b a
  | trans _ _ ih₁ ih₂ => exact (ih₁ hx).trans (ih₂ hx)

private lemma phiMinusFun_partialDeriv_comm {n : ℕ} {k k' : Fin n} (hk : k' ≠ k)
    (hkprev : ∀ hk0 : 0 < k.1, k' ≠ ⟨k.1 - 1, by omega⟩) (F : (Fin n → ℝ) → ℝ) :
    phiMinusFun k (partialDeriv k' F) = partialDeriv k' (phiMinusFun k F) := by
  funext u; by_cases hk0 : 0 < k.1
  · rw [phiMinusFun_apply_pos hk0, partialDeriv_apply, partialDeriv_apply,
      Function.update_of_ne hk]
    exact congrArg (deriv · (u k')) (funext fun t ↦ by
      rw [phiMinusFun_apply_pos hk0, Function.update_of_ne (hkprev hk0).symm,
        Function.update_comm hk.symm])
  · have hkz := Nat.eq_zero_of_not_pos hk0
    rw [phiMinusFun_apply_zero hkz, partialDeriv_apply, partialDeriv_apply,
      Function.update_of_ne hk]
    exact congrArg (deriv · (u k')) (funext fun t ↦ by
      rw [phiMinusFun_apply_zero hkz, Function.update_comm hk.symm])

private lemma phiPlusFun_partialDeriv_comm {n : ℕ} (T : ℝ) {k k' : Fin n} (hk : k' ≠ k)
    (hknext : ∀ hkn : k.1 + 1 < n, k' ≠ ⟨k.1 + 1, hkn⟩) (F : (Fin n → ℝ) → ℝ) :
    phiPlusFun T k (partialDeriv k' F) = partialDeriv k' (phiPlusFun T k F) := by
  funext u; by_cases hkn : k.1 + 1 < n
  · rw [phiPlusFun_apply_lt T hkn, partialDeriv_apply, partialDeriv_apply,
      Function.update_of_ne hk]
    exact congrArg (deriv · (u k')) (funext fun t ↦ by
      rw [phiPlusFun_apply_lt T hkn, Function.update_of_ne (hknext hkn).symm,
        Function.update_comm hk.symm])
  · rw [phiPlusFun_apply_last T hkn, partialDeriv_apply, partialDeriv_apply,
      Function.update_of_ne hk]
    exact congrArg (deriv · (u k')) (funext fun t ↦ by
      rw [phiPlusFun_apply_last T hkn, Function.update_comm hk.symm])

private lemma phiMinusFun_iteratedPartialDeriv_comm {n : ℕ} {k : Fin n} (L : List (Fin n))
    (hk : ∀ k' ∈ L, k' ≠ k ∧ (∀ hk0 : 0 < k.1, k' ≠ ⟨k.1 - 1, by omega⟩))
    (F : (Fin n → ℝ) → ℝ) :
    phiMinusFun k (iteratedPartialDeriv L F) = iteratedPartialDeriv L (phiMinusFun k F) := by
  induction L with | nil => rfl | cons k' L ih =>
    have hk' := hk k' (by simp)
    rw [iteratedPartialDeriv_cons, phiMinusFun_partialDeriv_comm hk'.1 hk'.2,
      ih (fun r hr ↦ hk r (by simp [hr])), iteratedPartialDeriv_cons]

private lemma phiPlusFun_iteratedPartialDeriv_comm {n : ℕ} (T : ℝ) {k : Fin n} (L : List (Fin n))
    (hk : ∀ k' ∈ L, k' ≠ k ∧ (∀ hkn : k.1 + 1 < n, k' ≠ ⟨k.1 + 1, hkn⟩))
    (F : (Fin n → ℝ) → ℝ) :
    phiPlusFun T k (iteratedPartialDeriv L F) = iteratedPartialDeriv L (phiPlusFun T k F) := by
  induction L with | nil => rfl | cons k' L ih =>
    have hk' := hk k' (by simp)
    rw [iteratedPartialDeriv_cons, phiPlusFun_partialDeriv_comm T hk'.1 hk'.2,
      ih (fun r hr ↦ hk r (by simp [hr])), iteratedPartialDeriv_cons]

/-- Sign sequence after applying the first `m ≤ q` operations `τ : SigmaChoice m` to `ε`. -/
def prefixSigns {q : ℕ} (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m)
    (ε : Fin (2 * q) → ℤ) : Fin (2 * q) → Option ℤ :=
  (List.finRange m).foldl (fun α j ↦ let k : Fin (2 * q) := ⟨2 * j.1, by omega⟩
    match τ j with
    | .phiMinus => phiMinusSign k α | .phiPlus => phiPlusSign k α | .deriv => α)
    (fun i ↦ some (ε i))

theorem prefixSigns_def {q : ℕ} (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m)
    (ε : Fin (2 * q) → ℤ) :
    prefixSigns m hm τ ε =
      (List.finRange m).foldl (fun α j ↦ let k : Fin (2 * q) := ⟨2 * j.1, by omega⟩
        match τ j with
        | .phiMinus => phiMinusSign k α | .phiPlus => phiPlusSign k α | .deriv => α)
        (fun i ↦ some (ε i)) := by rfl

/-- Function after applying the first `m ≤ q` operations `τ : SigmaChoice m` to `G`. -/
noncomputable def prefixFun {q : ℕ} (T : ℝ) (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m)
    (G : (Fin (2 * q) → ℝ) → ℝ) : (Fin (2 * q) → ℝ) → ℝ :=
  (List.finRange m).foldl (fun F j ↦ let k : Fin (2 * q) := ⟨2 * j.1, by omega⟩
    match τ j with
    | .phiMinus => phiMinusFun k F | .phiPlus => phiPlusFun T k F | .deriv => partialDeriv k F) G

theorem prefixFun_def {q : ℕ} (T : ℝ) (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m)
    (G : (Fin (2 * q) → ℝ) → ℝ) :
    prefixFun T m hm τ G =
      (List.finRange m).foldl (fun F j ↦ let k : Fin (2 * q) := ⟨2 * j.1, by omega⟩
        match τ j with
        | .phiMinus => phiMinusFun k F | .phiPlus => phiPlusFun T k F
        | .deriv => partialDeriv k F) G := by rfl

@[simp]
theorem prefixSigns_zero {q : ℕ} (hm : 0 ≤ q) (τ : SigmaChoice 0) (ε : Fin (2 * q) → ℤ) :
    prefixSigns 0 hm τ ε = fun i ↦ some (ε i) := by
  rw [prefixSigns_def, List.finRange_zero, List.foldl_nil]

@[simp]
theorem prefixFun_zero {q : ℕ} (T : ℝ) (hm : 0 ≤ q) (τ : SigmaChoice 0)
    (G : (Fin (2 * q) → ℝ) → ℝ) :
    prefixFun T 0 hm τ G = G := by
  rw [prefixFun_def, List.finRange_zero, List.foldl_nil]

theorem prefixSigns_top {q : ℕ} (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) :
    prefixSigns q le_rfl σ ε = applySigmaSigns σ ε := by
  rw [prefixSigns_def, applySigmaSigns_def]; congr 1

theorem prefixFun_top {q : ℕ} (T : ℝ) (σ : SigmaChoice q) (G : (Fin (2 * q) → ℝ) → ℝ) :
    prefixFun T q le_rfl σ G = applySigmaFun T σ G := by
  rw [prefixFun_def, applySigmaFun_def]; congr 1

/-- List of even variable indices `2 * j` whose choice in `τ` is `.deriv`, in reverse order
matching the iterated partial derivative ordering of `prefixFun`. -/
def prefixDerivList {q : ℕ} (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m) :
    List (Fin (2 * q)) :=
  (((List.finRange m).filter fun j ↦ τ j = .deriv).reverse).map fun j ↦ ⟨2 * j.1, by omega⟩

theorem prefixDerivList_def {q : ℕ} (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m) :
    prefixDerivList m hm τ =
      (((List.finRange m).filter fun j ↦ τ j = .deriv).reverse).map
        fun j ↦ ⟨2 * j.1, by omega⟩ := by rfl

private lemma list_finRange_succ_eq_append (m : ℕ) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  by_cases him : i < m
  · simp [List.getElem_append_left, him]
  · have : i = m := by simp only [List.length_finRange] at hi; omega
    subst this; simp [Fin.ext_iff]

private lemma foldl_finRange_succ {m : ℕ} {α : Type*} (f : α → Fin (m + 1) → α) (x : α) :
    (List.finRange (m + 1)).foldl f x =
      f ((List.finRange m).foldl (fun a j ↦ f a j.castSucc) x) (Fin.last m) := by
  rw [list_finRange_succ_eq_append, List.foldl_append, List.foldl_map, List.foldl_cons,
    List.foldl_nil]

theorem prefixSigns_succ {q : ℕ} (m : ℕ) (hm : m + 1 ≤ q) (τ : SigmaChoice (m + 1))
    (ε : Fin (2 * q) → ℤ) : prefixSigns (m + 1) hm τ ε =
      let α' := prefixSigns m (Nat.le_of_succ_le hm) (fun j ↦ τ j.castSucc) ε
      let k : Fin (2 * q) := ⟨2 * m, by omega⟩
      match τ (Fin.last m) with
      | .phiMinus => phiMinusSign k α' | .phiPlus => phiPlusSign k α' | .deriv => α' := by
  rw [prefixSigns_def, foldl_finRange_succ]; rfl

theorem prefixFun_succ {q : ℕ} (T : ℝ) (m : ℕ) (hm : m + 1 ≤ q) (τ : SigmaChoice (m + 1))
    (G : (Fin (2 * q) → ℝ) → ℝ) : prefixFun T (m + 1) hm τ G =
      let F' := prefixFun T m (Nat.le_of_succ_le hm) (fun j ↦ τ j.castSucc) G
      let k : Fin (2 * q) := ⟨2 * m, by omega⟩
      match τ (Fin.last m) with
      | .phiMinus => phiMinusFun k F' | .phiPlus => phiPlusFun T k F'
      | .deriv => partialDeriv k F' := by rw [prefixFun_def, foldl_finRange_succ]; rfl

private lemma sum_collapse_pair {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Fin n → M) {k kKeep : Fin n} (hne : k ≠ kKeep) (g : Fin n → M)
    (hg_keep : g kKeep = f kKeep + f k) (hg_k : g k = 0)
    (hg_other : ∀ i, i ≠ k → i ≠ kKeep → g i = f i) : ∑ i : Fin n, f i = ∑ i : Fin n, g i := by
  have hk2 : k ∈ Finset.univ.erase kKeep := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ kKeep), ← Finset.add_sum_erase _ f hk2,
    ← Finset.add_sum_erase _ g (Finset.mem_univ kKeep), ← Finset.add_sum_erase _ g hk2,
    hg_keep, hg_k, zero_add, ← add_assoc]
  exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ (hg_other i (Finset.mem_erase.mp hi).1
    (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1).symm)

private lemma fbmGaussianExp_update_collapse {H : ℝ} {n : ℕ} {k kKeep : Fin n} (hne : k ≠ kKeep)
    {α β : Fin n → Option ℤ} (h_keep : (β kKeep).getD 0 = (α kKeep).getD 0 + (α k).getD 0)
    (h_k : (β k).getD 0 = 0) (h_other : ∀ i, i ≠ k → i ≠ kKeep → β i = α i) (u : Fin n → ℝ) :
    fbmGaussianExp H α (Function.update u k (u kKeep)) = fbmGaussianExp H β u := by
  rw [fbmGaussianExp_apply, fbmGaussianExp_apply, fbmVarKernel_apply, fbmVarKernel_apply]
  congr 2; rw [neg_inj]; set v := Function.update u k (u kKeep)
  let a : Fin n → ℝ := fun i ↦ ((α i).getD 0 : ℝ)
  let b : Fin n → ℝ := fun i ↦ ((β i).getD 0 : ℝ)
  have hak : b kKeep = a kKeep + a k := by dsimp [a, b]; exact_mod_cast h_keep
  have haz : b k = 0 := by dsimp [b]; exact_mod_cast h_k
  have hao : ∀ i, i ≠ k → i ≠ kKeep → b i = a i := fun i h1 h2 ↦ by simp [a, b, h_other i h1 h2]
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, a i * a j * ProbabilityTheory.fbmCov H (v i).toNNReal (v j).toNNReal) =
      ∑ j : Fin n, a i * b j * ProbabilityTheory.fbmCov H (v i).toNNReal (u j).toNNReal :=
    fun i ↦ sum_collapse_pair _ hne _
      (by simp only [v, Function.update_of_ne hne.symm, Function.update_self, hak]; ring)
      (by rw [haz]; ring) (fun j h1 _ ↦ by simp [v, Function.update_of_ne h1, hao j h1 ‹_›])
  change (∑ i, ∑ j, a i * a j * ProbabilityTheory.fbmCov H (v i).toNNReal (v j).toNNReal) =
    ∑ i, ∑ j, b i * b j * ProbabilityTheory.fbmCov H (u i).toNNReal (u j).toNNReal
  simp_rw [hrow]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ sum_collapse_pair _ hne _
    (by simp only [v, Function.update_of_ne hne.symm, Function.update_self, hak]; ring)
    (by rw [haz]; ring) (fun i h1 _ ↦ by simp [v, Function.update_of_ne h1, hao i h1 ‹_›])

private lemma phiMinusFun_fbmGaussianExp_zero {H : ℝ} (hH : 0 < H) {n : ℕ}
    {k : Fin n} (hk : k.1 = 0) (α : Fin n → Option ℤ) (u : Fin n → ℝ) :
    phiMinusFun k (fbmGaussianExp H α) u = fbmGaussianExp H (phiMinusSign k α) u := by
  rw [phiMinusFun_apply_zero hk, fbmGaussianExp_apply, fbmGaussianExp_apply,
    fbmVarKernel_apply, fbmVarKernel_apply]; congr 2; rw [neg_inj]
  have hc0 : ∀ x, ProbabilityTheory.fbmCov H 0 x = 0 := fun x ↦ by
    rw [ProbabilityTheory.fbmCov_apply, NNReal.coe_zero]
    simp [Real.zero_rpow (by linarith : 2 * H ≠ 0)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hik : i = k <;> by_cases hjk : j = k
  · subst hik hjk; simp [Function.update_self, hc0]
  · subst hik; simp [Function.update_self, hc0]
  · subst hjk; simp [Function.update_self, ProbabilityTheory.fbmCov_symm, hc0]
  · rw [Function.update_of_ne hik, Function.update_of_ne hjk,
      phiMinusSign_of_ne α hik (fun h ↦ by omega), phiMinusSign_of_ne α hjk (fun h ↦ by omega)]

/-- Extend a prefix choice `τ : SigmaChoice m` (`m ≤ q`) by `.deriv` on remaining indices. -/
def extendSigmaChoice {q : ℕ} (m : ℕ) (_hm : m ≤ q) (τ : SigmaChoice m) :
    SigmaChoice q := fun j ↦ if hj : j.1 < m then τ ⟨j.1, hj⟩ else .deriv

theorem extendSigmaChoice_def {q : ℕ} (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m) :
    extendSigmaChoice m hm τ = fun j ↦ if hj : j.1 < m then τ ⟨j.1, hj⟩ else .deriv := by rfl

theorem prefixSigns_eq_applySigmaSigns {q : ℕ} (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m)
    (ε : Fin (2 * q) → ℤ) :
    prefixSigns m hm τ ε = applySigmaSigns (extendSigmaChoice m hm τ) ε := by
  let σ := extendSigmaChoice m hm τ
  let step (α : Fin (2 * q) → Option ℤ) (j : Fin q) :=
    let k : Fin (2 * q) := ⟨2 * j.1, by omega⟩
    match σ j with | .phiMinus => phiMinusSign k α | .phiPlus => phiPlusSign k α | .deriv => α
  have htake : ∀ k (hk : k ≤ q), ((List.finRange q).take k).foldl step (fun i ↦ some (ε i)) =
      prefixSigns k hk (fun j : Fin k ↦ σ ⟨j.1, by omega⟩) ε := fun k hk ↦ by
    induction k with | zero => simp [prefixSigns_def] | succ k ih =>
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk), Option.toList_some,
        List.getElem_finRange, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hk), prefixSigns_succ]; rfl
  have hdrop : ∀ (l : List (Fin q)) α, (∀ j ∈ l, σ j = .deriv) → l.foldl step α = α := fun l ↦ by
    induction l with | nil => simp | cons j l ih =>
      intro α hl; rw [List.foldl_cons, show step α j = α by simp [step, hl j (by simp)]]
      exact ih α fun x hx ↦ hl x (by simp [hx])
  rw [applySigmaSigns_def, ← List.take_append_drop m (List.finRange q), List.foldl_append]
  change _ = ((List.finRange q).drop m).foldl step
    (((List.finRange q).take m).foldl step (fun i ↦ some (ε i)))
  rw [hdrop ((List.finRange q).drop m) _ fun j hj ↦ by
    obtain ⟨i, _, hij⟩ := List.mem_iff_getElem.mp hj
    have := congrArg Fin.val hij; rw [List.getElem_drop, List.getElem_finRange] at this
    simp [σ, extendSigmaChoice_def, show ¬ j.1 < m by simp at this; omega], htake m hm]
  congr 1; funext j; simp [σ, extendSigmaChoice_def, j.2]

theorem prefixSigns_isSome {q : ℕ} (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m)
    (ε : Fin (2 * q) → ℤ) :
    (∀ i : Fin (2 * q), i.1 % 2 = 1 → (prefixSigns m hm τ ε i).isSome) ∧
      (∀ j : Fin q, m ≤ j.1 →
        prefixSigns m hm τ ε ⟨2 * j.1, by omega⟩ = some (ε ⟨2 * j.1, by omega⟩)) ∧
      (∀ j : Fin m, τ j = .deriv →
        prefixSigns m hm τ ε ⟨2 * j.1, by omega⟩ = some (ε ⟨2 * j.1, by omega⟩)) := by
  rw [prefixSigns_eq_applySigmaSigns]; refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [show i = ⟨2 * (⟨i.1 / 2, by omega⟩ : Fin q).1 + 1, by omega⟩ from Fin.ext (by dsimp; omega),
      applySigmaSigns_odd]; rfl
  · rw [applySigmaSigns_even]; simp [extendSigmaChoice_def, show ¬ j.1 < m by omega]
  · rw [show (⟨2 * j.1, by omega⟩ : Fin (2 * q)) = ⟨2 * (⟨j.1, by omega⟩ : Fin q).1, by omega⟩
        from rfl, applySigmaSigns_even]; simp [extendSigmaChoice_def, j.2, hj]

private lemma prefixFun_fbmGaussianExp_eq_deriv {q : ℕ} (T : ℝ) {H : ℝ} (hH : 0 < H)
    (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m) (ε : Fin (2 * q) → ℤ) :
    prefixFun T m hm τ (fbmGaussianExp H (fun i ↦ some (ε i))) =
      iteratedPartialDeriv (prefixDerivList m hm τ) (fbmGaussianExp H (prefixSigns m hm τ ε)) := by
  induction m with | zero => simp [prefixFun_zero, prefixSigns_zero, prefixDerivList] | succ m ih =>
    rw [prefixFun_succ, prefixSigns_succ, ih (Nat.le_of_succ_le hm) (fun j ↦ τ j.castSucc)]
    let τ' : SigmaChoice m := fun j ↦ τ j.castSucc
    let L' := prefixDerivList m (Nat.le_of_succ_le hm) τ'
    let α' := prefixSigns m (Nat.le_of_succ_le hm) τ' ε; let k : Fin (2 * q) := ⟨2 * m, by omega⟩
    obtain ⟨h_odd, h_even, _⟩ := prefixSigns_isSome m (Nat.le_of_succ_le hm) τ' ε
    have hk_eq : α' k = some (ε k) := h_even ⟨m, hm⟩ le_rfl
    have hL'_sep : ∀ k' ∈ L', k' ≠ k ∧ (∀ hk0 : 0 < k.1, k' ≠ ⟨k.1 - 1, by omega⟩) ∧
        (∀ hkn : k.1 + 1 < 2 * q, k' ≠ ⟨k.1 + 1, hkn⟩) := fun k' hk' ↦ by
      simp only [L', prefixDerivList, List.mem_map, List.mem_reverse, List.mem_filter,
        List.mem_finRange, true_and] at hk'; obtain ⟨j, _, rfl⟩ := hk'
      refine ⟨fun h ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_⟩ <;>
        have hv := congrArg Fin.val h <;> dsimp [k] at hv <;> omega
    have hfilt : (List.finRange (m + 1)).filter (fun j ↦ τ j = .deriv) =
        ((List.finRange m).filter (fun j ↦ τ' j = .deriv)).map Fin.castSucc ++
          (if τ (Fin.last m) = .deriv then [Fin.last m] else []) := by
      rw [list_finRange_succ_eq_append, List.filter_append, List.filter_map]; congr 1
      by_cases h : τ (Fin.last m) = .deriv <;> simp [h]
    have hL_map : (((List.finRange m).filter (fun j ↦ τ' j = .deriv)).map
        Fin.castSucc).reverse.map (fun j : Fin (m + 1) ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * q))) =
        L' := by rw [List.map_reverse, List.map_map, ← List.map_reverse]; rfl
    cases hτ : τ (Fin.last m) <;> dsimp only
    · rw [phiMinusFun_iteratedPartialDeriv_comm L'
          (fun k' hk' ↦ ⟨(hL'_sep k' hk').1, (hL'_sep k' hk').2.1⟩)]
      have hpm : phiMinusFun k (fbmGaussianExp H α') = fbmGaussianExp H (phiMinusSign k α') := by
        funext w; by_cases hk0 : 0 < k.1
        · have hk0' : 0 < 2 * m := hk0; let kPrev : Fin (2 * q) := ⟨k.1 - 1, by omega⟩
          obtain ⟨z₁, hz₁⟩ := Option.isSome_iff_exists.mp (h_odd kPrev (by dsimp [kPrev, k]; omega))
          have hz₁' : α' kPrev = some z₁ := hz₁; rw [phiMinusFun_apply_pos hk0]
          refine fbmGaussianExp_update_collapse (k := k) (kKeep := kPrev)
            (fun h ↦ by simp [kPrev, Fin.ext_iff] at h; omega) ?_ (by simp)
            (fun i h1 h2 ↦ phiMinusSign_of_ne α' h1 (fun _ ↦ h2)) w
          rw [phiMinusSign_prev hk0 α']; dsimp only [kPrev]; rw [hz₁', hk_eq]; simp [Option.map₂]
        · exact phiMinusFun_fbmGaussianExp_zero hH (Nat.eq_zero_of_not_pos hk0) α' w
      rw [hpm]; congr 1; simp [prefixDerivList, hfilt, hτ, hL_map]
    · rw [phiPlusFun_iteratedPartialDeriv_comm T L'
          (fun k' hk' ↦ ⟨(hL'_sep k' hk').1, (hL'_sep k' hk').2.2⟩)]
      have hpp : phiPlusFun T k (fbmGaussianExp H α') = fbmGaussianExp H (phiPlusSign k α') := by
        funext w; have hkn : k.1 + 1 < 2 * q := by dsimp [k]; omega
        let kNext : Fin (2 * q) := ⟨k.1 + 1, hkn⟩
        obtain ⟨z₁, hz₁⟩ := Option.isSome_iff_exists.mp (h_odd kNext (by dsimp [kNext, k]; omega))
        have hz₁' : α' kNext = some z₁ := hz₁; rw [phiPlusFun_apply_lt T hkn]
        refine fbmGaussianExp_update_collapse (k := k) (kKeep := kNext)
          (fun h ↦ by simp [kNext, Fin.ext_iff] at h) ?_ (by simp)
          (fun i h1 h2 ↦ phiPlusSign_of_ne α' h1 (fun _ ↦ h2)) w
        rw [phiPlusSign_next hkn α']; dsimp only [kNext]; rw [hz₁', hk_eq]; simp [Option.map₂]
      rw [hpp]; congr 1; simp [prefixDerivList, hfilt, hτ, hL_map]
    · rw [show prefixDerivList (m + 1) hm τ = k :: L' by
        simp [prefixDerivList, hfilt, hτ, hL_map]; rfl, iteratedPartialDeriv_cons]

theorem fbmVarKernel_eq_restrictNonZero {H : ℝ} {n : ℕ} (α : Fin n → Option ℤ)
    (w : Fin n → ℝ) : fbmVarKernel H (fun i ↦ ((α i).getD 0 : ℝ)) w =
      fbmVarKernel H (fun k ↦ (nonZeroCoeffs α k : ℝ)) (restrictNonZero α w) := by
  rw [fbmVarKernel_apply, fbmVarKernel_apply, neg_inj]
  have hsum_nz : ∀ f : Fin n → ℝ, (∀ i, i ∉ nonZeroPositions α → f i = 0) →
      (∑ i : Fin n, f i) = ∑ k : Fin (nonZeroPositions α).card, f (nonZeroEmb α k) :=
    fun f hf ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ hf i hi)]
      exact (Finset.sum_bij (fun k _ ↦ nonZeroEmb α k) (fun k _ ↦ nonZeroEmb_mem α k)
        (fun _ _ _ _ h ↦ (nonZeroEmb α).injective h) (fun i hi ↦ by
          obtain ⟨k, rfl⟩ : i ∈ Set.range (nonZeroEmb α) := by
            rw [nonZeroEmb_def, Finset.range_orderEmbOfFin]; exact hi
          exact ⟨k, Finset.mem_univ k, rfl⟩) (fun _ _ ↦ rfl)).symm
  have hzero : ∀ i : Fin n, i ∉ nonZeroPositions α → ((α i).getD 0 : ℝ) = 0 := fun i hi ↦ by
    rw [mem_nonZeroPositions_iff] at hi; cases h : α i <;> simp_all
  rw [hsum_nz _ (fun i hi ↦ by simp [hzero i hi])]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [hsum_nz _ (fun j hj ↦ by simp [hzero j hj])]; simp

private lemma partialDeriv_comp_restrictNonZero {n : ℕ} (α : Fin n → Option ℤ)
    (p : Fin (nonZeroPositions α).card) (F : (Fin (nonZeroPositions α).card → ℝ) → ℝ)
    (w : Fin n → ℝ) : partialDeriv (nonZeroEmb α p) (fun v ↦ F (restrictNonZero α v)) w =
      partialDeriv p F (restrictNonZero α w) := by
  have hupd : ∀ t, restrictNonZero α (Function.update w (nonZeroEmb α p) t) =
      Function.update (restrictNonZero α w) p t := fun t ↦ by
    ext r; by_cases hrp : r = p
    · subst hrp; simp
    · simp [restrictNonZero_apply, Function.update_of_ne (fun h ↦ hrp ((nonZeroEmb α).injective h)),
        Function.update_of_ne hrp]
  simp only [partialDeriv_apply, restrictNonZero_apply, hupd]

private lemma iteratedPartialDeriv_comp_restrictNonZero {n : ℕ} (α : Fin n → Option ℤ)
    (L : List (Fin (nonZeroPositions α).card)) (F : (Fin (nonZeroPositions α).card → ℝ) → ℝ)
    (w : Fin n → ℝ) : iteratedPartialDeriv (L.map (nonZeroEmb α))
      (fun v ↦ F (restrictNonZero α v)) w = iteratedPartialDeriv L F (restrictNonZero α w) := by
  induction L generalizing w with | nil => rfl | cons p L ih =>
    simp only [List.map_cons, iteratedPartialDeriv_cons]
    rw [show iteratedPartialDeriv (L.map (nonZeroEmb α)) (fun v ↦ F (restrictNonZero α v)) =
        fun v ↦ iteratedPartialDeriv L F (restrictNonZero α v) from funext ih,
      partialDeriv_comp_restrictNonZero]

/-- Order embedding of `nonZeroPositions α` into `activePositions α`. -/
def nonZeroInActiveEmb {n : ℕ} (α : Fin n → Option ℤ) :
    Fin (nonZeroPositions α).card ↪o Fin (activePositions α).card :=
  let f : Fin (nonZeroPositions α).card → Fin (activePositions α).card := fun p ↦
    ((activePositions α).orderIsoOfFin rfl).symm
      ⟨nonZeroEmb α p, nonZeroPositions_subset_activePositions α (nonZeroEmb_mem α p)⟩
  OrderEmbedding.ofStrictMono f fun _ _ h ↦ by
    have hf : ∀ p, activeEmb α (f p) = nonZeroEmb α p := fun p ↦ by
      rw [activeEmb_def, ← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)
    rw [← (activeEmb α).lt_iff_lt, hf, hf]; exact (nonZeroEmb α).strictMono h

theorem activeEmb_nonZeroInActiveEmb {n : ℕ} (α : Fin n → Option ℤ)
    (p : Fin (nonZeroPositions α).card) :
    activeEmb α (nonZeroInActiveEmb α p) = nonZeroEmb α p := by
  have hcoe : nonZeroInActiveEmb α p = ((activePositions α).orderIsoOfFin rfl).symm
      ⟨nonZeroEmb α p, nonZeroPositions_subset_activePositions α (nonZeroEmb_mem α p)⟩ := rfl
  rw [hcoe, activeEmb_def, ← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)

theorem restrictNonZero_extendVar_apply {n : ℕ} (α : Fin n → Option ℤ)
    (u : Fin (activePositions α).card → ℝ) (p : Fin (nonZeroPositions α).card) :
    restrictNonZero α (extendVar α u) p = u (nonZeroInActiveEmb α p) := by
  rw [restrictNonZero_apply, ← activeEmb_nonZeroInActiveEmb α p, extendVar_activeEmb]

theorem restrictNonZero_extendVar_mem_simplexDelta {n : ℕ} (α : Fin n → Option ℤ)
    {T : ℝ} {u : Fin (activePositions α).card → ℝ}
    (hu : u ∈ simplexDelta (activePositions α).card T) :
    restrictNonZero α (extendVar α u) ∈ simplexDelta (nonZeroPositions α).card T := by
  rw [mem_simplexDelta_iff] at hu ⊢
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p₁ p₂ hp ↦ ?_⟩ <;> simp only [restrictNonZero_extendVar_apply]
  exacts [hu.1 _, hu.2.1 _, hu.2.2 ((nonZeroInActiveEmb α).strictMono hp)]

/-- Nonzero-coordinate index corresponding to a derivative operation at step `j : Fin m`. -/
def prefixNonZeroDiffIdx {q : ℕ} (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q)) (j : Fin m) (hj : τ j = .deriv) :
    Fin (nonZeroPositions (prefixSigns m hm τ ε)).card :=
  ((nonZeroPositions (prefixSigns m hm τ ε)).orderIsoOfFin rfl).symm ⟨⟨2 * j.1, by omega⟩,
    mem_nonZeroPositions_iff.mpr ⟨ε ⟨2 * j.1, by omega⟩,
      (prefixSigns_isSome m hm τ ε).2.2 j hj, rademacherSet_ne_zero hε _⟩⟩

@[simp]
theorem nonZeroEmb_prefixNonZeroDiffIdx {q : ℕ} (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q)) (j : Fin m) (hj : τ j = .deriv) :
    nonZeroEmb (prefixSigns m hm τ ε) (prefixNonZeroDiffIdx m hm τ hε j hj) =
      ⟨2 * j.1, by omega⟩ := by
  rw [nonZeroEmb_def, ← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val (OrderIso.apply_symm_apply _ _)

/-- List of differentiation indices inside `Fin (nonZeroPositions (prefixSigns m hm τ ε)).card`. -/
def prefixNonZeroDiffList {q : ℕ} (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q)) :
    List (Fin (nonZeroPositions (prefixSigns m hm τ ε)).card) :=
  (List.finRange m).reverse.filterMap fun j ↦
    if hj : τ j = .deriv then some (prefixNonZeroDiffIdx m hm τ hε j hj) else none

theorem prefixNonZeroDiffList_def {q : ℕ} (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q)) :
    prefixNonZeroDiffList m hm τ hε = (List.finRange m).reverse.filterMap fun j ↦
      if hj : τ j = .deriv then some (prefixNonZeroDiffIdx m hm τ hε j hj) else none := by rfl

theorem prefixNonZeroDiffList_nodup {q : ℕ} (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q)) :
    (prefixNonZeroDiffList m hm τ hε).Nodup := by
  rw [prefixNonZeroDiffList_def]
  refine ((List.nodup_finRange m).reverse).filterMap _ fun a a' hne _ h1 _ h2 heq ↦ ?_
  subst heq; split_ifs at h1 h2
  have h := congrArg (nonZeroEmb (prefixSigns m hm τ ε)) (Option.some.inj (h1.trans h2.symm))
  rw [nonZeroEmb_prefixNonZeroDiffIdx, nonZeroEmb_prefixNonZeroDiffIdx] at h
  exact hne (Fin.ext (by simpa [Fin.ext_iff] using h.symm))

theorem nonZeroEmb_mem_prefixNonZeroDiffList {q : ℕ} {m : ℕ} (hm : m ≤ q) (τ : SigmaChoice m)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q))
    {p : Fin (nonZeroPositions (prefixSigns m hm τ ε)).card}
    (hp : p ∈ prefixNonZeroDiffList m hm τ hε) :
    ∃ j : Fin m, τ j = .deriv ∧ nonZeroEmb (prefixSigns m hm τ ε) p = ⟨2 * j.1, by omega⟩ := by
  rw [prefixNonZeroDiffList_def, List.mem_filterMap] at hp
  obtain ⟨j, _, hj⟩ := hp; split_ifs at hj with hτ
  exact ⟨j, hτ, by rw [← Option.some.inj hj, nonZeroEmb_prefixNonZeroDiffIdx]⟩

theorem mem_prefixNonZeroDiffList_iff {q m : ℕ} (hm : m ≤ q) (τ : SigmaChoice m)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q))
    {p : Fin (nonZeroPositions (prefixSigns m hm τ ε)).card} :
    p ∈ prefixNonZeroDiffList m hm τ hε ↔
      ∃ j : Fin m, τ j = .deriv ∧ (nonZeroEmb (prefixSigns m hm τ ε) p).1 = 2 * j.1 := by
  refine ⟨fun hp ↦ ?_, fun ⟨j, hτ, hpj⟩ ↦ ?_⟩
  · obtain ⟨j, hτ, he⟩ := nonZeroEmb_mem_prefixNonZeroDiffList hm τ hε hp
    exact ⟨j, hτ, by simpa using congrArg Fin.val he⟩
  · rw [prefixNonZeroDiffList_def, List.mem_filterMap]
    refine ⟨j, List.mem_reverse.mpr (List.mem_finRange j), ?_⟩
    simp only [hτ, ↓reduceDIte, Option.some.injEq]
    exact (nonZeroEmb _).injective
      (Fin.ext (by rw [nonZeroEmb_prefixNonZeroDiffIdx]; exact hpj.symm))

private lemma prefixNonZeroDiffList_map {q : ℕ} (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q)) :
    (prefixNonZeroDiffList m hm τ hε).map (nonZeroEmb (prefixSigns m hm τ ε)) =
      prefixDerivList m hm τ := by
  have hgen : ∀ l : List (Fin m), (l.filterMap fun j ↦ if hj : τ j = .deriv then
      some (prefixNonZeroDiffIdx m hm τ hε j hj) else none).map (nonZeroEmb _) =
      (l.filter fun j ↦ τ j = .deriv).map fun j ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * q)) := by
    intro l; induction l with | nil => rfl | cons j l ih =>
      by_cases hτ : τ j = .deriv <;> simp [hτ, ih, nonZeroEmb_prefixNonZeroDiffIdx]
  rw [prefixNonZeroDiffList_def, prefixDerivList, ← List.filter_reverse]
  exact hgen (List.finRange m).reverse

theorem prefixFun_fbmGaussianExp_eq_iteratedPartialDeriv {q : ℕ} (T : ℝ) {H : ℝ}
    (hH0 : 0 < H) (m : ℕ) (hm : m ≤ q) (τ : SigmaChoice m) {ε : Fin (2 * q) → ℤ}
    (hε : ε ∈ rademacherSet (2 * q)) (w : Fin (2 * q) → ℝ) :
    let α := prefixSigns m hm τ ε
    let a : Fin (nonZeroPositions α).card → ℝ := fun i ↦ (nonZeroCoeffs α i : ℝ)
    prefixFun T m hm τ (fbmGaussianExp H (fun i ↦ some (ε i))) w =
      iteratedPartialDeriv (prefixNonZeroDiffList m hm τ hε)
        (fun s ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s)) (restrictNonZero α w) := by
  intro α a
  rw [prefixFun_fbmGaussianExp_eq_deriv T hH0 m hm τ ε,
    show fbmGaussianExp H α = fun v ↦ Real.exp (2 * Real.pi ^ 2 *
      fbmVarKernel H a (restrictNonZero α v)) from funext fun v ↦ by
      rw [fbmGaussianExp_apply, fbmVarKernel_eq_restrictNonZero],
    ← prefixNonZeroDiffList_map m hm τ hε]
  exact iteratedPartialDeriv_comp_restrictNonZero (prefixSigns m hm τ ε)
    (prefixNonZeroDiffList m hm τ hε)
    (fun s ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s)) w

/-- **Lemma (`lem:variables`, `\eqref{E:sigmaG}`, `\eqref{E:sigmaG:s}`)**:
applying `applySigmaFun T σ` to `fbmGaussianExp H (fun i ↦ some (ε i))` at `extendVar α u`
equals the iterated partial derivative along `sigmaDiffList σ ε` of the reduced variance
Gaussian at `restrictNonZero α (extendVar α u)`. -/
theorem applySigmaFun_fbmGaussianExp_eq {q : ℕ} {H : ℝ} (hH0 : 0 < H) (_hH1 : H < 1)
    {ε : Fin (2 * q) → ℤ} (hε : ε ∈ rademacherSet (2 * q)) (σ : SigmaChoice q)
    {T : ℝ} (_hT : 0 < T) {u : Fin (activePositions (applySigmaSigns σ ε)).card → ℝ}
    (hu : u ∈ simplexDelta (activePositions (applySigmaSigns σ ε)).card T) :
    let α := applySigmaSigns σ ε
    let a : Fin (nonZeroPositions α).card → ℝ := fun i ↦ (nonZeroCoeffs α i : ℝ)
    applySigmaFun T σ (fbmGaussianExp H (fun i ↦ some (ε i))) (extendVar α u) =
      iteratedPartialDeriv (sigmaDiffList σ ε)
        (fun s ↦ Real.exp (2 * Real.pi ^ 2 * fbmVarKernel H a s))
        (restrictNonZero α (extendVar α u)) := by
  have hgoal : ∀ (α : Fin (2 * q) → Option ℤ) (_hα : α = prefixSigns q le_rfl σ ε)
      (L : List (Fin (nonZeroPositions α).card)), L.Nodup →
      (∀ p, p ∈ L ↔ ∃ j ∈ J3 σ, (nonZeroEmb α p).1 = 2 * j.1) →
      ∀ w, restrictNonZero α w ∈ positiveSimplex (nonZeroPositions α).card →
        prefixFun T q le_rfl σ (fbmGaussianExp H (fun i ↦ some (ε i))) w =
          iteratedPartialDeriv L (fun s ↦ Real.exp (2 * Real.pi ^ 2 *
            fbmVarKernel H (fun i ↦ (nonZeroCoeffs α i : ℝ)) s)) (restrictNonZero α w) := by
    rintro α rfl L hL_nd hL_mem w hs
    rw [prefixFun_fbmGaussianExp_eq_iteratedPartialDeriv T hH0 q le_rfl σ hε w]
    refine iteratedPartialDeriv_perm_of_isOpen (isOpen_positiveSimplex _)
      (contDiffOn_fbmGaussianExp H _)
      ((List.perm_ext_iff_of_nodup (prefixNonZeroDiffList_nodup q le_rfl σ hε) hL_nd).mpr
        fun p ↦ ?_) hs
    rw [hL_mem p, mem_prefixNonZeroDiffList_iff le_rfl σ hε]
    refine ⟨fun ⟨j, hτ, he⟩ ↦ ⟨j, mem_J3_iff.mpr hτ, he⟩,
      fun ⟨j, hσ, hpj⟩ ↦ ⟨j, mem_J3_iff.mp hσ, hpj⟩⟩
  rw [← prefixFun_top T σ]
  exact hgoal (applySigmaSigns σ ε) (prefixSigns_top σ ε).symm (sigmaDiffList σ ε)
    (sigmaDiffList_nodup σ ε)
    (fun p ↦ by rw [← List.mem_toFinset, sigmaDiffList_toFinset, mem_sigmaDiffSet_iff])
    (extendVar (applySigmaSigns σ ε) u)
    (simplexDelta_subset_positiveSimplex (restrictNonZero_extendVar_mem_simplexDelta _ hu))

/-- **Lemma (`lem:variables`, `\eqref{E:sigmaG}`)**: applying `applySigmaFun T σ` to
`fbmGaussianExp H (fun i ↦ some (ε i))` equals the iterated partial derivative along
`prefixDerivList q le_rfl σ` of `fbmGaussianExp H (applySigmaSigns σ ε)`. -/
theorem applySigmaFun_fbmGaussianExp_eq_iteratedPartialDeriv {q : ℕ} (T : ℝ) {H : ℝ}
    (hH0 : 0 < H) (σ : SigmaChoice q) (ε : Fin (2 * q) → ℤ) :
    applySigmaFun T σ (fbmGaussianExp H (fun i ↦ some (ε i))) =
      iteratedPartialDeriv (prefixDerivList q le_rfl σ)
        (fbmGaussianExp H (applySigmaSigns σ ε)) := by
  rw [← prefixFun_top T σ, ← prefixSigns_top σ ε]
  exact prefixFun_fbmGaussianExp_eq_deriv T hH0 q le_rfl σ ε

private lemma iteratedPartialDeriv_zero {n : ℕ} (L : List (Fin n)) (x : Fin n → ℝ) :
    iteratedPartialDeriv L (fun _ ↦ (0 : ℝ)) x = 0 := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    rw [iteratedPartialDeriv_cons,
      show iteratedPartialDeriv L (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext ih,
      partialDeriv_apply, deriv_const]

/-- Higher-order (`3 ≤ L.length`, `L.Nodup`) mixed partial derivatives (`\eqref{E:d...dg}`) of
`fbmVarKernel H a` vanish identically on `positiveSimplex I`. -/
theorem iteratedPartialDeriv_fbmVarKernel_eq_zero_of_three_le {I : ℕ} (H : ℝ) (a : Fin I → ℝ)
    {L : List (Fin I)} (hL_len : 3 ≤ L.length) (hL_nd : L.Nodup)
    {s : Fin I → ℝ} (hs : s ∈ positiveSimplex I) :
    iteratedPartialDeriv L (fbmVarKernel H a) s = 0 := by
  have hrev_len : 3 ≤ L.reverse.length := by simpa using hL_len
  rcases hrev : L.reverse with _ | ⟨c, _ | ⟨b, _ | ⟨a', rest⟩⟩⟩
  · simp [hrev] at hrev_len
  · simp [hrev] at hrev_len
  · simp [hrev] at hrev_len
  · have hL_eq : L = rest.reverse ++ [a', b, c] := by
      simpa [hrev, List.reverse_cons] using (List.reverse_reverse L).symm
    have hnd3 : ([a', b, c] : List (Fin I)).Nodup := by
      have hnd := hL_nd
      rw [hL_eq, List.nodup_append] at hnd
      exact hnd.2.1
    have hab : a' ≠ b := by
      rw [List.nodup_cons] at hnd3; exact fun h ↦ hnd3.1 (by simp [h])
    have hac : a' ≠ c := by
      rw [List.nodup_cons] at hnd3; exact fun h ↦ hnd3.1 (by simp [h])
    have hbc : b ≠ c := by
      rw [List.nodup_cons, List.nodup_cons] at hnd3; exact fun h ↦ hnd3.2.1 (by simp [h])
    have hperm_mk : ∀ (i₁ i₂ i₃ : Fin I), i₁ < i₂ → i₂ < i₃ →
        (∀ x, x ∈ ([a', b, c] : List (Fin I)) ↔ x ∈ ([i₁, i₂, i₃] : List (Fin I))) →
        ([a', b, c] : List (Fin I)).Perm [i₁, i₂, i₃] := fun i₁ i₂ i₃ h12 h23 hmem ↦ by
      have hnd' : ([i₁, i₂, i₃] : List (Fin I)).Nodup :=
        List.nodup_cons.mpr ⟨by simp [h12.ne, (h12.trans h23).ne],
          List.nodup_cons.mpr ⟨by simp [h23.ne], List.nodup_singleton _⟩⟩
      exact (List.perm_ext_iff_of_nodup hnd3 hnd').mpr hmem
    have hsort3 : ∃ i₁ i₂ i₃ : Fin I,
        ([a', b, c] : List (Fin I)).Perm [i₁, i₂, i₃] ∧ i₁ < i₂ ∧ i₂ < i₃ := by
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
        rcases lt_or_gt_of_ne hac with h2 | h2 <;>
        rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨a', b, c, List.Perm.refl _, h1, h3⟩
      · exact ⟨a', c, b, hperm_mk a' c b h2 h3
          (fun x ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto), h2, h3⟩
      · exact absurd (h1.trans h3) h2.asymm
      · exact ⟨c, a', b, hperm_mk c a' b h2 h1
          (fun x ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto), h2, h1⟩
      · exact ⟨b, a', c, hperm_mk b a' c h1 h2
          (fun x ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto), h1, h2⟩
      · exact absurd (h2.trans h3) h1.asymm
      · exact ⟨b, c, a', hperm_mk b c a' h3 h2
          (fun x ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto), h3, h2⟩
      · exact ⟨c, b, a', hperm_mk c b a' h3 h1
          (fun x ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto), h3, h1⟩
    obtain ⟨i₁, i₂, i₃, hperm3, h12, h23⟩ := hsort3
    have hpermL : L.Perm (rest.reverse ++ [i₁, i₂, i₃]) :=
      hL_eq ▸ (List.Perm.refl _).append hperm3
    rw [iteratedPartialDeriv_perm_of_isOpen (isOpen_positiveSimplex I) (contDiffOn_fbmVarKernel H a)
        hpermL hs, iteratedPartialDeriv_append]
    have hzero3 : ∀ x ∈ positiveSimplex I,
        iteratedPartialDeriv [i₁, i₂, i₃] (fbmVarKernel H a) x = 0 :=
      fun x hx ↦ partialDeriv3_fbmVarKernel_eq_zero H a hx h12 h23
    rw [iteratedPartialDeriv_congr_isOpen (isOpen_positiveSimplex I) hzero3 rest.reverse hs]
    exact iteratedPartialDeriv_zero rest.reverse s

end MultivariatePartialDerivs

end Papers.arxiv_2510_09818
