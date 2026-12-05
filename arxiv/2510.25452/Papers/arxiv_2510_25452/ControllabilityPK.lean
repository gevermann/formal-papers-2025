module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, Tren M.
   J. T. Baltussen, W. P. M. H. Heemels, "Data-Driven Stabilization Using Prior Knowledge on
   Stabilizability and Controllability", arXiv:2510.25452 (v1),
   https://arxiv.org/abs/2510.25452, DOI: https://doi.org/10.1109/TAC.2026.3740618. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25452.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Complex.UnitDiskStability
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Controllability as Prior Knowledge for Data-Driven Stabilization

This module formalizes Section III of `arXiv:2510.25452v1` (*Data-Driven Stabilization Using
Prior Knowledge on Stabilizability and Controllability*), proving that prior knowledge of
controllability (`SigmaCont`) provides no advantage over no prior knowledge for data-driven
state-feedback stabilization under standard Lean axioms:

* **Generic controllability along matrix pencils**: `isControllable_add_smul_except_finite` and
  `finite_not_isControllable_add_smul` show that if $(M, N) \in \Sigma_{\mathrm{cont}}$, then
  $(M + \alpha M_0, N + \alpha N_0) \in \Sigma_{\mathrm{cont}}$ for all but at most $n^2$
  values of $\alpha \in \mathbb{R}$.
* **Trace-power eigenvalue equivalence**: `charpoly_eq_iff_trace_pow_eq_le` and
  `roots_charpoly_eq_iff_trace_pow_eq` characterize equality of characteristic polynomials and
  complex eigenvalue multisets via $\mathrm{tr}(M^k) = \mathrm{tr}(N^k)$ for $1 \le k \le n$.
* **Schur-stable matrix rays**: `isNilpotent_and_forall_isSchurStable_add_smul` proves that if
  $M + \delta N$ is Schur stable for all sufficiently large $\delta$ outside a finite set, then
  $N$ is nilpotent and $M + \delta N$ is Schur stable for all $\delta \in \mathbb{R}$.
* **Equivalence of $\Sigma_{\mathrm{cont}}$-informativity and informativity**:
  `isSchurStable_of_forall_mem_sigmaD_inter_sigmaCont` and `isPkInformative_sigmaCont_iff`.
* **Scalar two-input counterexample**: explicit data matrices `ex2Xminus`, `ex2Uminus`,
  `ex2Xplus`, the data-consistent plane `ex2_mem_sigmaD_iff`, the uncontrollable line
  `ex2_not_mem_sigmaCont_iff`, the unique uncontrollable data-consistent point `(1, 0)`
  (`ex2_sigmaD_sdiff_sigmaCont`), non-informativity, and stabilization of `(1, 0)`.

## Main declarations

* `isControllable_add_smul_except_finite`, `finite_not_isControllable_add_smul`.
* `charpoly_eq_iff_trace_pow_eq_le`, `roots_charpoly_eq_iff_trace_pow_eq`.
* `isNilpotent_and_forall_isSchurStable_add_smul`.
* `isSchurStable_of_forall_mem_sigmaD_inter_sigmaCont`, `isPkInformative_sigmaCont_iff`.
* `ex2Xminus`, `ex2Uminus`, `ex2Xplus`, `ex2_mem_sigmaD_iff`, `ex2_mem_sigmaCont_iff`,
  `ex2_not_mem_sigmaCont_iff`, `ex2_sigmaD_sdiff_sigmaCont`, `ex2_not_isInformative`,
  `ex2_not_isPkInformative`, `ex2_isSchurStable_red_point_of_forall_mem_sigmaD_inter_sigmaCont`.

## Source correspondence

Corresponds to `controllability.tex`:
* `\label{lem:cont_direct}` (`controllability.tex:40-53`):
  `isControllable_add_smul_except_finite`, `finite_not_isControllable_add_smul`.
* `\label{lem:horn_2.4.P10}` (`controllability.tex:57-60`):
  `charpoly_eq_iff_trace_pow_eq_le`, `roots_charpoly_eq_iff_trace_pow_eq`.
* `\label{lem:A+delta*B}` (`controllability.tex:64-79`):
  `isNilpotent_and_forall_isSchurStable_add_smul`.
* `\label{th:1}` (`controllability.tex:5-13, 87-103`):
  `isSchurStable_of_forall_mem_sigmaD_inter_sigmaCont`, `isPkInformative_sigmaCont_iff`.
* `\label{ex:2}`, `\label{fig:1}` (`controllability.tex:18-36`):
  `ex2Xminus`, `ex2Uminus`, `ex2Xplus`, `ex2_mem_sigmaD_iff`, `ex2_mem_sigmaCont_iff`,
  `ex2_not_mem_sigmaCont_iff`, `ex2_sigmaD_sdiff_sigmaCont`, `ex2_not_isInformative`,
  `ex2_not_isPkInformative`, `ex2_isSchurStable_red_point_of_forall_mem_sigmaD_inter_sigmaCont`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2510_25452

/-! ### 1. Generic controllability along matrix pencils -/

section PencilControllability

private noncomputable def polyPencil {m₁ m₂ : Type*}
    (A A₀ : Matrix m₁ m₂ ℝ) : Matrix m₁ m₂ ℝ[X] :=
  Matrix.of fun i j ↦ Polynomial.C (A i j) + Polynomial.C (A₀ i j) * Polynomial.X

private lemma map_evalRingHom_polyPencil {m₁ m₂ : Type*}
    (A A₀ : Matrix m₁ m₂ ℝ) (α : ℝ) :
    (polyPencil A A₀).map (Polynomial.evalRingHom α) = A + α • A₀ := by
  ext i j
  simp [polyPencil]
  ring

private lemma map_pow_ringHom {m : Type*} [Fintype m] [DecidableEq m]
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix m m R) (k : ℕ) :
    (A ^ k).map f = (A.map f) ^ k := by
  induction k with
  | zero => simp [Matrix.map_one f (map_zero f) (map_one f)]
  | succ k ih => rw [pow_succ, Matrix.map_mul, ih, pow_succ]

private lemma natDegree_polyPencil_pow_le {n : ℕ}
    (M M₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i j : Fin n) :
    ((polyPencil M M₀ ^ k) i j).natDegree ≤ k := by
  have hdeg1 : ∀ a b : Fin n, (polyPencil M M₀ a b).natDegree ≤ 1 := by
    intro a b
    have hX : (Polynomial.C (M₀ a b) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) hX)
  induction k generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (ih i l) (hdeg1 l j))

private lemma natDegree_controllability_entry_le {n m : ℕ}
    (M M₀ : Matrix (Fin n) (Fin n) ℝ) (N N₀ : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (p : Fin (Fintype.card (Fin n)) × Fin m) :
    (Matrix.controllabilityMatrix (polyPencil M M₀) (polyPencil N N₀) i p).natDegree ≤ n := by
  rw [Matrix.controllabilityMatrix_apply, Matrix.mul_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_
  have hN : (polyPencil N N₀ l p.2).natDegree ≤ 1 := by
    have hX : (Polynomial.C (N₀ l p.2) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_mul_le).trans (by simp)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) hX)
  have hk : (p.1 : ℕ) + 1 ≤ n := by
    have hp : (p.1 : ℕ) < n := by simpa using p.1.isLt
    omega
  exact ((Polynomial.natDegree_mul_le).trans
    (Nat.add_le_add (natDegree_polyPencil_pow_le M M₀ (p.1 : ℕ) i l) hN)).trans hk

private lemma natDegree_det_le_of_entry_le {n d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : ∀ i j, (A i j).natDegree ≤ d) :
    A.det.natDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  have hsign : ((Equiv.Perm.sign σ : ℤˣ) • ∏ i : Fin n, A (σ i) i).natDegree ≤
      (∏ i : Fin n, A (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  refine hsign.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i : Fin n, (A (σ i) i).natDegree
      ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ ↦ hA (σ i) i
    _ = n * d := by simp [Finset.sum_const]

/-- If `(M, N)` is controllable and `(M₀, N₀)` is any perturbation pair of matching dimensions,
then `(M + α • M₀, N + α • N₀)` is controllable for all `α ∈ ℝ` outside a finite set `S` of
cardinality at most `n ^ 2`. -/
theorem isControllable_add_smul_except_finite {n m : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {N : Matrix (Fin n) (Fin m) ℝ}
    (hMN : (M, N) ∈ SigmaCont n m)
    (M₀ : Matrix (Fin n) (Fin n) ℝ) (N₀ : Matrix (Fin n) (Fin m) ℝ) :
    ∃ S : Finset ℝ, S.card ≤ n ^ 2 ∧
      ∀ α : ℝ, α ∉ S → (M + α • M₀, N + α • N₀) ∈ SigmaCont n m := by
  have hrank : n ≤ (Matrix.controllabilityMatrix M N).rank := by
    have hctrl : Matrix.IsControllable M N := mem_sigmaCont_iff.mp hMN
    have hcard := (Matrix.controllabilityRank_eq_card_iff_isControllable M N).mpr hctrl
    rw [Matrix.controllabilityRank_eq_rank] at hcard
    exact (hcard.trans (Fintype.card_fin n)).ge
  obtain ⟨r, c, hdet0⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank
  let CX := Matrix.controllabilityMatrix (polyPencil M M₀) (polyPencil N N₀)
  let p : ℝ[X] := (CX.submatrix r c).det
  have heval : ∀ α : ℝ, p.eval α =
      ((Matrix.controllabilityMatrix (M + α • M₀) (N + α • N₀)).submatrix r c).det := by
    intro α
    let φ := Polynomial.evalRingHom α
    have hCX : CX.map φ = Matrix.controllabilityMatrix (M + α • M₀) (N + α • N₀) := by
      ext i q
      simp only [CX, Matrix.map_apply, Matrix.controllabilityMatrix_apply]
      have hmul : (polyPencil M M₀ ^ (q.1 : ℕ) * polyPencil N N₀).map φ =
          (M + α • M₀) ^ (q.1 : ℕ) * (N + α • N₀) := by
        rw [Matrix.map_mul, map_pow_ringHom, map_evalRingHom_polyPencil,
          map_evalRingHom_polyPencil]
      exact congrFun (congrFun hmul i) q.2
    change φ (CX.submatrix r c).det = _
    rw [RingHom.map_det, ← hCX]
    rfl
  have hp0 : p ≠ 0 := by
    intro hp
    have h0 := heval 0
    simp only [hp, Polynomial.eval_zero, zero_smul, add_zero] at h0
    exact hdet0 h0.symm
  have hdeg : p.natDegree ≤ n ^ 2 := by
    simpa [sq] using natDegree_det_le_of_entry_le (CX.submatrix r c) fun i j ↦
      natDegree_controllability_entry_le M M₀ N N₀ (r i) (c j)
  refine ⟨p.roots.toFinset, ?_, ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hdeg)
  · intro α hα
    have hroot : p.eval α ≠ 0 := by
      intro hpe
      exact hα (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr hpe))
    have hdetα : ((Matrix.controllabilityMatrix (M + α • M₀) (N + α • N₀)).submatrix
        r c).det ≠ 0 := (heval α) ▸ hroot
    have hle : Fintype.card (Fin n) ≤
        Matrix.controllabilityRank (M + α • M₀) (N + α • N₀) := by
      rw [Matrix.controllabilityRank_eq_rank]
      exact (Fintype.card_fin n).le.trans
        (Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r, c, hdetα⟩)
    have heq := le_antisymm (Matrix.controllabilityRank_le _ _) hle
    exact mem_sigmaCont_iff.mpr
      ((Matrix.controllabilityRank_eq_card_iff_isControllable _ _).mp heq)

/-- Along any matrix pencil `(M + α • M₀, N + α • N₀)` through a controllable pair `(M, N)`,
the set of parameters `α ∈ ℝ` failing controllability is finite. -/
theorem finite_not_isControllable_add_smul {n m : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {N : Matrix (Fin n) (Fin m) ℝ}
    (hMN : (M, N) ∈ SigmaCont n m)
    (M₀ : Matrix (Fin n) (Fin n) ℝ) (N₀ : Matrix (Fin n) (Fin m) ℝ) :
    {α : ℝ | (M + α • M₀, N + α • N₀) ∉ SigmaCont n m}.Finite := by
  obtain ⟨S, _, hS⟩ := isControllable_add_smul_except_finite hMN M₀ N₀
  refine S.finite_toSet.subset fun α hα ↦ ?_
  by_contra hnot
  exact hα (hS α hnot)

end PencilControllability

/-! ### 2. Characteristic polynomials, trace powers, and Schur stability on matrix rays -/

section TraceAndMatrixRays

/-- Two `n × n` real matrices have the same characteristic polynomial if and only if the traces of
their first `n` positive powers agree. -/
theorem charpoly_eq_iff_trace_pow_eq_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    M.charpoly = N.charpoly ↔ ∀ k : ℕ, 1 ≤ k → k ≤ n → (M ^ k).trace = (N ^ k).trace := by
  constructor
  · intro h k hk _
    exact (Matrix.charpoly_eq_iff_trace_pow_eq rfl).mp h k (by omega)
  · intro h
    exact Matrix.charpoly_eq_of_trace_pow_eq rfl fun k hk hkn ↦
      h k (by omega) (by simpa using hkn)

/-- Two `n × n` real matrices share the same complex eigenvalues with algebraic multiplicities if
and only if the traces of their first `n` positive powers agree. -/
theorem roots_charpoly_eq_iff_trace_pow_eq {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    (M.charpoly.map (algebraMap ℝ ℂ)).roots = (N.charpoly.map (algebraMap ℝ ℂ)).roots ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n → (M ^ k).trace = (N ^ k).trace := by
  rw [← charpoly_eq_iff_trace_pow_eq_le M N]
  constructor
  · intro hroots
    have hsplitsM := IsAlgClosed.splits (M.charpoly.map (algebraMap ℝ ℂ))
    have hsplitsN := IsAlgClosed.splits (N.charpoly.map (algebraMap ℝ ℂ))
    have hmonicM : (M.charpoly.map (algebraMap ℝ ℂ)).Monic :=
      (Matrix.charpoly_monic M).map (algebraMap ℝ ℂ)
    have hmonicN : (N.charpoly.map (algebraMap ℝ ℂ)).Monic :=
      (Matrix.charpoly_monic N).map (algebraMap ℝ ℂ)
    have heqM := hsplitsM.eq_prod_roots_of_monic hmonicM
    have heqN := hsplitsN.eq_prod_roots_of_monic hmonicN
    have hmap : M.charpoly.map (algebraMap ℝ ℂ) = N.charpoly.map (algebraMap ℝ ℂ) := by
      rw [heqM, heqN, hroots]
    exact Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective hmap
  · intro h
    rw [h]

private lemma trace_pow_fromBlocks_zero₂₁ {n₁ n₂ : ℕ} {R : Type*} [CommRing R]
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) R) (A₁₂ : Matrix (Fin n₁) (Fin n₂) R)
    (A₂₂ : Matrix (Fin n₂) (Fin n₂) R) (k : ℕ) :
    ((Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂) ^ k).trace = (A₁₁ ^ k).trace + (A₂₂ ^ k).trace := by
  have hpow : ∀ t : ℕ, ∃ U : Matrix (Fin n₁) (Fin n₂) R,
      (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂) ^ t = Matrix.fromBlocks (A₁₁ ^ t) U 0 (A₂₂ ^ t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨0, ?_⟩
      simp [Matrix.fromBlocks_one]
    | succ t ih =>
      obtain ⟨U, hU⟩ := ih
      refine ⟨A₁₁ ^ t * A₁₂ + U * A₂₂, ?_⟩
      rw [pow_succ, hU, Matrix.fromBlocks_multiply]
      simp [pow_succ]
  obtain ⟨U, hU⟩ := hpow k
  rw [hU]
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma norm_trace_pow_le_of_forall_charpoly_root_norm_le :
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℂ),
      (∀ μ : ℂ, B.charpoly.IsRoot μ → ‖μ‖ ≤ 1) →
      ∀ k : ℕ, ‖(B ^ k).trace‖ ≤ n
  | 0, B, _, k => by simp [Matrix.trace]
  | n + 1, B, hB, k => by
    classical
    let f : Module.End ℂ (Fin (n + 1) → ℂ) := B.mulVecLin
    obtain ⟨μ, hμ⟩ := f.exists_eigenvalue
    obtain ⟨v₀, hvec⟩ := hμ.exists_hasEigenvector
    have hv₀ : v₀ ≠ 0 := hvec.2
    have hfv₀ : f v₀ = μ • v₀ := Module.End.mem_eigenspace_iff.mp hvec.1
    have hμroot : B.charpoly.IsRoot μ := by
      have hscal : Matrix.scalar (Fin (n + 1)) μ *ᵥ v₀ = μ • v₀ := by
        rw [Matrix.scalar_apply]
        ext i
        rw [Matrix.mulVec_diagonal]
        rfl
      have hmul : (Matrix.scalar (Fin (n + 1)) μ - B) *ᵥ v₀ = 0 := by
        rw [Matrix.sub_mulVec, hscal]
        have hBv₀ : B *ᵥ v₀ = μ • v₀ := hfv₀
        rw [hBv₀, sub_self]
      have hdet : (Matrix.scalar (Fin (n + 1)) μ - B).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₀, hv₀, hmul⟩
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
      exact hdet
    have hμnorm : ‖μ‖ ≤ 1 := hB μ hμroot
    let S₁ : Submodule ℂ (Fin (n + 1) → ℂ) := ℂ ∙ v₀
    have hS₁ : Module.finrank ℂ S₁ = 1 := finrank_span_singleton hv₀
    obtain ⟨S₂, hS⟩ := Submodule.exists_isCompl S₁
    have hS₂ : Module.finrank ℂ S₂ = n := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hS
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hS₁] at hsum
      omega
    let b₁ : Module.Basis (Fin 1) ℂ S₁ := (Module.finBasis ℂ S₁).reindex (finCongr hS₁)
    let b₂ : Module.Basis (Fin n) ℂ S₂ := (Module.finBasis ℂ S₂).reindex (finCongr hS₂)
    let e₁₂ := Submodule.prodEquivOfIsCompl S₁ S₂ hS
    let b : Module.Basis (Fin 1 ⊕ Fin n) ℂ (Fin (n + 1) → ℂ) := (b₁.prod b₂).map e₁₂
    have hb0 : b (Sum.inl 0) ∈ S₁ := by
      change e₁₂ ((b₁.prod b₂) (Sum.inl 0)) ∈ S₁
      simp [e₁₂, Module.Basis.prod, Submodule.coe_prodEquivOfIsCompl']
    have hfb0 : f (b (Sum.inl 0)) = μ • b (Sum.inl 0) := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb0
      rw [← hc, map_smul, hfv₀, smul_comm]
    let T : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ := LinearMap.toMatrix b b f
    let T₁₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ μ
    have hTblk : T = Matrix.fromBlocks T₁₁ T.toBlocks₁₂ 0 T.toBlocks₂₂ := by
      ext (i | j) (i' | j')
      · rw [Fin.eq_zero i, Fin.eq_zero i']
        simp only [T, LinearMap.toMatrix_apply, hfb0, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one,
          Matrix.fromBlocks_apply₁₁, T₁₁, Matrix.of_apply]
      · rfl
      · rw [Fin.eq_zero i']
        simp only [T, LinearMap.toMatrix_apply, hfb0, map_smul, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
          reduceCtorEq, ↓reduceIte, mul_zero, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      · rfl
    let hbStd := Pi.basisFun ℂ (Fin (n + 1))
    have hBmat : LinearMap.toMatrix hbStd hbStd f = B := by
      ext i j; simp [f, hbStd]
    have hcharT : T.charpoly = B.charpoly := by
      rw [← hBmat, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
    have hT22roots : ∀ ν : ℂ, T.toBlocks₂₂.charpoly.IsRoot ν → ‖ν‖ ≤ 1 := by
      intro ν hν
      refine hB ν ?_
      rw [← hcharT, hTblk, Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.IsRoot.def,
        Polynomial.eval_mul, hν, mul_zero]
    have hIH := norm_trace_pow_le_of_forall_charpoly_root_norm_le n T.toBlocks₂₂ hT22roots k
    have htrace_eq : (B ^ k).trace = (T ^ k).trace := by
      rw [← hBmat, LinearMap.toMatrix_pow, ← LinearMap.trace_eq_matrix_trace ℂ hbStd,
        LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.toMatrix_pow]
    have hT11pow : ∀ t : ℕ, T₁₁ ^ t = Matrix.of fun _ _ ↦ μ ^ t := by
      intro t
      induction t with
      | zero => ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [pow_zero]
      | succ t iht =>
        rw [pow_succ, iht]
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [T₁₁, Matrix.mul_apply, pow_succ]
    have htrace_blk : (T ^ k).trace = μ ^ k + (T.toBlocks₂₂ ^ k).trace := by
      rw [hTblk, trace_pow_fromBlocks_zero₂₁, hT11pow k]
      simp [Matrix.trace]
    rw [htrace_eq, htrace_blk]
    calc ‖μ ^ k + (T.toBlocks₂₂ ^ k).trace‖
        ≤ ‖μ ^ k‖ + ‖(T.toBlocks₂₂ ^ k).trace‖ := norm_add_le _ _
      _ = ‖μ‖ ^ k + ‖(T.toBlocks₂₂ ^ k).trace‖ := by rw [norm_pow]
      _ ≤ 1 + (n : ℝ) := add_le_add (pow_le_one₀ (norm_nonneg μ) hμnorm) hIH
      _ = ((n + 1 : ℕ) : ℝ) := by simp [add_comm]

private lemma abs_trace_pow_le_of_isSchurStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSchurStable) (k : ℕ) : |(A ^ k).trace| ≤ n := by
  have hroots : ∀ μ : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → ‖μ‖ ≤ 1 := by
    intro μ hμ
    have hspec := (Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk.mp hA)
    rw [Polynomial.hasRootsInUnitDisk_iff] at hspec
    rw [Polynomial.IsRoot.def, Matrix.charpoly_map] at hμ
    have haeval : Polynomial.aeval μ A.charpoly = 0 := by
      change (A.charpoly.map (algebraMap ℝ ℂ)).eval μ = 0 at hμ
      rwa [Polynomial.eval_map_algebraMap] at hμ
    exact (hspec μ haeval).le
  have hnorm := norm_trace_pow_le_of_forall_charpoly_root_norm_le n
    (A.map (algebraMap ℝ ℂ)) hroots k
  have htr : ((A.map (algebraMap ℝ ℂ)) ^ k).trace = ((A ^ k).trace : ℂ) := by
    rw [← map_pow_ringHom]
    simp [Matrix.trace]
  rwa [htr, Complex.norm_real, Real.norm_eq_abs] at hnorm

private lemma coeff_polyPencil_pow {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (i j : Fin n),
      ((polyPencil M N ^ k) i j).natDegree ≤ k ∧
      ((polyPencil M N ^ k) i j).coeff k = (N ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    intro i j
    refine ⟨natDegree_polyPencil_pow_le M N (k + 1) i j, ?_⟩
    rw [pow_succ, Matrix.mul_apply, pow_succ, Matrix.mul_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hAX : polyPencil M N l j =
        Polynomial.C (M l j) + Polynomial.C (N l j) * Polynomial.X := rfl
    rw [hAX, mul_add, Polynomial.coeff_add]
    have hlt : ((polyPencil M N ^ k) i l * Polynomial.C (M l j)).natDegree < k + 1 := by
      have h1 := (ih i l).1
      exact ((Polynomial.natDegree_mul_le).trans (by simp [h1])).trans_lt (Nat.lt_succ_self k)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_add, ← mul_assoc,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, (ih i l).2]

private lemma natDegree_eq_zero_of_forall_ge_abs_eval_le (p : ℝ[X]) (δ₀ C : ℝ)
    (h : ∀ δ ≥ δ₀, |p.eval δ| ≤ C) : p.natDegree = 0 := by
  by_contra hdeg
  have hpos : 0 < p.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
  have htend := p.tendsto_abv_atTop abs hpos Filter.tendsto_abs_atTop_atTop
  obtain ⟨δ, hδ0, hδC⟩ :=
    ((Filter.eventually_ge_atTop δ₀).and (htend.eventually (Filter.eventually_gt_atTop C))).exists
  exact (h δ hδ0).not_gt hδC

/-- If `M + δ • N` is Schur stable for all sufficiently large `δ ≥ ε` outside a finite set `F`,
then `N` is nilpotent and `M + δ • N` is Schur stable for all `δ ∈ ℝ`. -/
theorem isNilpotent_and_forall_isSchurStable_add_smul {n : ℕ} {ε : ℝ} {F : Set ℝ}
    (hF : F.Finite) (M N : Matrix (Fin n) (Fin n) ℝ)
    (hschur : ∀ δ : ℝ, ε ≤ δ → δ ∉ F → (M + δ • N).IsSchurStable) :
    IsNilpotent N ∧ ∀ δ : ℝ, (M + δ • N).IsSchurStable := by
  obtain ⟨B, hB⟩ := hF.bddAbove
  let δ₀ : ℝ := max ε (B + 1)
  have hlarge : ∀ δ ≥ δ₀, (M + δ • N).IsSchurStable := by
    intro δ hδ
    have hε : ε ≤ δ := (le_max_left _ _).trans hδ
    have hnotF : δ ∉ F := by
      intro hmem
      have hleB : δ ≤ B := hB hmem
      have hlt : B + 1 ≤ δ := (le_max_right _ _).trans hδ
      linarith
    exact hschur δ hε hnotF
  let AX := polyPencil M N
  let P : ℕ → ℝ[X] := fun k ↦ (AX ^ k).trace
  have hPeval : ∀ (k : ℕ) (δ : ℝ), (P k).eval δ = ((M + δ • N) ^ k).trace := by
    intro k δ
    let φ := Polynomial.evalRingHom δ
    change φ (AX ^ k).trace = _
    rw [AddMonoidHom.map_trace, map_pow_ringHom, map_evalRingHom_polyPencil]
  have hPconst : ∀ k ≥ 1, P k = Polynomial.C ((P k).eval 0) := by
    intro k _
    have hdeg0 : (P k).natDegree = 0 := by
      refine natDegree_eq_zero_of_forall_ge_abs_eval_le (P k) δ₀ n fun δ hδ ↦ ?_
      rw [hPeval k δ]
      exact abs_trace_pow_le_of_isSchurStable (hlarge δ hδ) k
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.eval_C]
  have hNtr : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      (N ^ k).trace = ((0 : Matrix (Fin n) (Fin n) ℝ) ^ k).trace := by
    intro k hk _
    have hcoeff : (P k).coeff k = (N ^ k).trace := by
      simp only [P, Matrix.trace, Matrix.diag_apply, Polynomial.finsetSum_coeff]
      exact Finset.sum_congr rfl fun i _ ↦ (coeff_polyPencil_pow M N k i i).2
    have hP0 : (P k).coeff k = 0 := by
      rw [hPconst k hk, Polynomial.coeff_C, ite_eq_right (by omega)]
    rw [← hcoeff, hP0, zero_pow (by omega), Matrix.trace_zero]
  have hNchar : N.charpoly = Polynomial.X ^ n := by
    have hzero : (0 : Matrix (Fin n) (Fin n) ℝ).charpoly = Polynomial.X ^ n := by
      simp [Matrix.charpoly_zero]
    rw [← hzero]
    exact (charpoly_eq_iff_trace_pow_eq_le N 0).mpr hNtr
  have hNnil : IsNilpotent N := by
    refine ⟨n, ?_⟩
    have hch := Matrix.aeval_self_charpoly N
    rwa [hNchar, map_pow, Polynomial.aeval_X] at hch
  refine ⟨hNnil, fun δ ↦ ?_⟩
  have htr_eq : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ((M + δ • N) ^ k).trace = ((M + δ₀ • N) ^ k).trace := by
    intro k hk _
    rw [← hPeval k δ, ← hPeval k δ₀, hPconst k hk, Polynomial.eval_C, Polynomial.eval_C]
  have hchar_eq : (M + δ • N).charpoly = (M + δ₀ • N).charpoly :=
    (charpoly_eq_iff_trace_pow_eq_le (M + δ • N) (M + δ₀ • N)).mpr htr_eq
  rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, hchar_eq,
    ← Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk]
  exact hlarge δ₀ le_rfl

end TraceAndMatrixRays

/-! ### 3. Controllability prior knowledge does not enlarge informativity -/

section MainTheorem

/-- If `(Atrue, Btrue) ∈ SigmaD ∩ SigmaCont` and `K` stabilizes all pairs in `SigmaD ∩ SigmaCont`,
then `K` stabilizes all pairs in `SigmaD`. -/
theorem isSchurStable_of_forall_mem_sigmaD_inter_sigmaCont {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ}
    {Atrue : Matrix (Fin n) (Fin n) ℝ} {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (htrueD : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus)
    (htrueCont : (Atrue, Btrue) ∈ SigmaCont n m)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : ∀ p ∈ SigmaD Xminus Uminus Xplus ∩ SigmaCont n m, (p.1 + p.2 * K).IsSchurStable) :
    ∀ p ∈ SigmaD Xminus Uminus Xplus, (p.1 + p.2 * K).IsSchurStable := by
  rintro ⟨Abar, Bbar⟩ hp
  by_cases hpCont : (Abar, Bbar) ∈ SigmaCont n m
  · exact hK (Abar, Bbar) ⟨hp, hpCont⟩
  · let A₀ := Abar - Atrue
    let B₀ := Bbar - Btrue
    have h0 : (A₀, B₀) ∈ SigmaDZero Xminus Uminus := sub_mem_sigmaDZero hp htrueD
    have hlineD : ∀ α : ℝ, (Atrue + α • A₀, Btrue + α • B₀) ∈ SigmaD Xminus Uminus Xplus :=
      fun α ↦ (add_mem_sigmaD_iff htrueD).mpr (smul_mem_sigmaDZero α h0)
    obtain ⟨S, _, hS⟩ := isControllable_add_smul_except_finite htrueCont A₀ B₀
    have hray : ∀ δ : ℝ, 0 ≤ δ → δ ∉ (S : Set ℝ) →
        ((Atrue + Btrue * K) + δ • (A₀ + B₀ * K)).IsSchurStable := by
      intro δ _ hδ
      have hmem : (Atrue + δ • A₀, Btrue + δ • B₀) ∈
          SigmaD Xminus Uminus Xplus ∩ SigmaCont n m :=
        ⟨hlineD δ, hS δ (Finset.mem_coe.not.mp hδ)⟩
      have hst := hK _ hmem
      have heq : (Atrue + Btrue * K) + δ • (A₀ + B₀ * K) =
          (Atrue + δ • A₀) + (Btrue + δ • B₀) * K := by
        rw [Matrix.add_mul, Matrix.smul_mul, smul_add]
        abel
      rwa [heq]
    have hall := (isNilpotent_and_forall_isSchurStable_add_smul S.finite_toSet
      (Atrue + Btrue * K) (A₀ + B₀ * K) hray).2 1
    have h1 : (Atrue + Btrue * K) + (1 : ℝ) • (A₀ + B₀ * K) = Abar + Bbar * K := by
      simp only [one_smul, A₀, B₀]
      rw [Matrix.sub_mul]
      abel
    rwa [h1] at hall

/-- Under the standing hypothesis `(Atrue, Btrue) ∈ SigmaD ∩ SigmaCont`, data are
`SigmaCont`-informative for stabilization if and only if they are informative for stabilization. -/
theorem isPkInformative_sigmaCont_iff {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ}
    {Atrue : Matrix (Fin n) (Fin n) ℝ} {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (htrueD : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus)
    (htrueCont : (Atrue, Btrue) ∈ SigmaCont n m) :
    IsPkInformativeForStabilization Xminus Uminus Xplus (SigmaCont n m) ↔
      IsInformativeForStabilization Xminus Uminus Xplus := by
  constructor
  · rw [isPkInformativeForStabilization_def, isInformativeForStabilization_def]
    rintro ⟨K, hK⟩
    exact ⟨K, isSchurStable_of_forall_mem_sigmaD_inter_sigmaCont htrueD htrueCont K hK⟩
  · intro h
    exact h.isPkInformative (SigmaCont n m)

end MainTheorem

/-! ### 4. Scalar two-input example and geometric illustration -/

section ScalarTwoInputExample

/-- Past state data matrix `X₋ = [-1]` for the scalar two-input example (`n = 1`, `T = 1`). -/
def ex2Xminus : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ -1

/-- Definitional unfolding of `ex2Xminus`. -/
theorem ex2Xminus_def : ex2Xminus = Matrix.of fun _ _ ↦ (-1 : ℝ) := by rfl

/-- Entrywise evaluation of `ex2Xminus`. -/
@[simp, grind =]
theorem ex2Xminus_apply (i j : Fin 1) : ex2Xminus i j = -1 := by rfl

/-- Input data matrix `U₋ = [1, -1]ᵀ` for the scalar two-input example (`m = 2`, `T = 1`). -/
def ex2Uminus : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else -1

/-- Definitional unfolding of `ex2Uminus`. -/
theorem ex2Uminus_def : ex2Uminus = Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else -1 := by rfl

/-- Entrywise evaluation of `ex2Uminus` at row `0`. -/
@[simp, grind =]
theorem ex2Uminus_apply_zero (j : Fin 1) : ex2Uminus 0 j = 1 := by rfl

/-- Entrywise evaluation of `ex2Uminus` at row `1`. -/
@[simp, grind =]
theorem ex2Uminus_apply_one (j : Fin 1) : ex2Uminus 1 j = -1 := by rfl

/-- Future state data matrix `X₊ = [-1]` for the scalar two-input example (`n = 1`, `T = 1`). -/
def ex2Xplus : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ -1

/-- Definitional unfolding of `ex2Xplus`. -/
theorem ex2Xplus_def : ex2Xplus = Matrix.of fun _ _ ↦ (-1 : ℝ) := by rfl

/-- Entrywise evaluation of `ex2Xplus`. -/
@[simp, grind =]
theorem ex2Xplus_apply (i j : Fin 1) : ex2Xplus i j = -1 := by rfl

/-- Data-consistent pairs `(A, B)` for `(ex2Xminus, ex2Uminus, ex2Xplus)` form the affine plane
`a - b₁ + b₂ = 1`. -/
theorem ex2_mem_sigmaD_iff (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ) :
    (A, B) ∈ SigmaD ex2Xminus ex2Uminus ex2Xplus ↔ A 0 0 - B 0 0 + B 0 1 = 1 := by
  rw [mem_sigmaD_iff]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [ex2Xplus_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Fin.sum_univ_two, ex2Xminus_apply, ex2Uminus_apply_zero, ex2Uminus_apply_one] at h00
    linarith
  · intro h
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [ex2Xplus_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Fin.sum_univ_two, ex2Xminus_apply, ex2Uminus_apply_zero, ex2Uminus_apply_one]
    linarith

/-- A scalar two-input system `(A, B)` is controllable if and only if `b₁ ≠ 0 ∨ b₂ ≠ 0`. -/
theorem ex2_mem_sigmaCont_iff (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ) :
    (A, B) ∈ SigmaCont 1 2 ↔ B 0 0 ≠ 0 ∨ B 0 1 ≠ 0 := by
  rw [mem_sigmaCont_iff, Matrix.isControllable_iff]
  constructor
  · intro htop
    by_contra hzero
    push Not at hzero
    have hB0 : B = 0 := by
      ext i j; fin_cases i; fin_cases j <;> simp [hzero.1, hzero.2]
    have hbot : Matrix.reachableSubmodule A B = ⊥ := by
      rw [Matrix.reachableSubmodule_def, hB0]
      simp [Matrix.mul_zero]
    rw [hbot] at htop
    exact bot_ne_top htop
  · intro hne
    rw [Submodule.eq_top_iff']
    intro v
    rcases hne with h0 | h1
    · have hv : v = (v 0 / B 0 0) • (B *ᵥ Pi.single 0 (1 : ℝ)) := by
        ext i; rw [Fin.eq_zero i]
        simp [div_mul_cancel₀ _ h0]
      rw [hv]
      exact Submodule.smul_mem _ _ (Matrix.mulVec_mem_reachableSubmodule A B _)
    · have hv : v = (v 0 / B 0 1) • (B *ᵥ Pi.single 1 (1 : ℝ)) := by
        ext i; rw [Fin.eq_zero i]
        simp [div_mul_cancel₀ _ h1]
      rw [hv]
      exact Submodule.smul_mem _ _ (Matrix.mulVec_mem_reachableSubmodule A B _)

/-- The uncontrollable line `M \ SigmaCont 1 2` consists precisely of pairs `(A, B)` with
`B = 0` (`b₁ = b₂ = 0`). -/
theorem ex2_not_mem_sigmaCont_iff (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ) :
    (A, B) ∉ SigmaCont 1 2 ↔ B = 0 := by
  rw [ex2_mem_sigmaCont_iff]
  constructor
  · intro h
    push Not at h
    ext i j; fin_cases i; fin_cases j <;> simp [h.1, h.2]
  · intro h hne
    rcases hne with h0 | h0 <;> simp [h] at h0

/-- The unique uncontrollable data-consistent system on the plane is `(1, 0)`. -/
theorem ex2_sigmaD_sdiff_sigmaCont :
    SigmaD ex2Xminus ex2Uminus ex2Xplus \ SigmaCont 1 2 =
      {((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 2) ℝ))} := by
  ext ⟨A, B⟩
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Prod.mk.injEq, ex2_mem_sigmaD_iff,
    ex2_not_mem_sigmaCont_iff]
  constructor
  · rintro ⟨hplane, rfl⟩
    refine ⟨?_, rfl⟩
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [Matrix.zero_apply, sub_zero, add_zero] at hplane
    simpa using hplane
  · rintro ⟨rfl, rfl⟩
    simp

/-- The example data are not informative for stabilization, because `(1, 0) ∈ SigmaD` cannot be
stabilized by any state-feedback gain. -/
theorem ex2_not_isInformative :
    ¬ IsInformativeForStabilization ex2Xminus ex2Uminus ex2Xplus := by
  rw [isInformativeForStabilization_def]
  rintro ⟨K, hK⟩
  have h10 : ((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 2) ℝ)) ∈
      SigmaD ex2Xminus ex2Uminus ex2Xplus := by
    rw [ex2_mem_sigmaD_iff]
    norm_num
  have hst := hK _ h10
  simp only [Matrix.zero_mul, add_zero, Matrix.isSchurStable_fin_one_iff,
    Matrix.one_apply_eq, abs_one] at hst
  exact lt_irrefl (1 : ℝ) hst

/-- The example data are not `SigmaCont`-informative for stabilization, illustrating that
controllability prior knowledge does not make uninformative data informative. -/
theorem ex2_not_isPkInformative :
    ¬ IsPkInformativeForStabilization ex2Xminus ex2Uminus ex2Xplus (SigmaCont 1 2) := by
  let Atrue : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Btrue : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 0 else 1
  have hD : (Atrue, Btrue) ∈ SigmaD ex2Xminus ex2Uminus ex2Xplus := by
    rw [ex2_mem_sigmaD_iff]
    simp [Atrue, Btrue]
  have hC : (Atrue, Btrue) ∈ SigmaCont 1 2 := by
    rw [ex2_mem_sigmaCont_iff]
    right
    simp [Btrue]
  rw [isPkInformative_sigmaCont_iff hD hC]
  exact ex2_not_isInformative

/-- Any gain `K` stabilizing all controllable data-consistent pairs in `SigmaD ∩ SigmaCont 1 2`
also stabilizes the unique uncontrollable point `(1, 0)` on the plane. -/
theorem ex2_isSchurStable_red_point_of_forall_mem_sigmaD_inter_sigmaCont
    (K : Matrix (Fin 2) (Fin 1) ℝ)
    (hK : ∀ p ∈ SigmaD ex2Xminus ex2Uminus ex2Xplus ∩ SigmaCont 1 2,
      (p.1 + p.2 * K).IsSchurStable) :
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (0 : Matrix (Fin 1) (Fin 2) ℝ) * K).IsSchurStable := by
  let Atrue : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Btrue : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 0 else 1
  have hD : (Atrue, Btrue) ∈ SigmaD ex2Xminus ex2Uminus ex2Xplus := by
    rw [ex2_mem_sigmaD_iff]
    simp [Atrue, Btrue]
  have hC : (Atrue, Btrue) ∈ SigmaCont 1 2 := by
    rw [ex2_mem_sigmaCont_iff]
    right
    simp [Btrue]
  have h10 : ((1 : Matrix (Fin 1) (Fin 1) ℝ), (0 : Matrix (Fin 1) (Fin 2) ℝ)) ∈
      SigmaD ex2Xminus ex2Uminus ex2Xplus := by
    rw [ex2_mem_sigmaD_iff]
    norm_num
  exact isSchurStable_of_forall_mem_sigmaD_inter_sigmaCont hD hC K hK _ h10

end ScalarTwoInputExample

end Papers.arxiv_2510_25452
