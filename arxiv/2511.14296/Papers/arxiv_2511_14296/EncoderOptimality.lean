module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2511_14296.StatePrep

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear-Array Gate-Count Optimality and Block-Parallel Fixed Circuit Depth

Formalizes the bipartite Schmidt-rank calculus, the $n - 1$ two-qubit gate lower and upper bounds
for $W_n$ preparation on a linear array, crossing-gate Schmidt-rank bounds, and the block-parallel
fixed-depth scaling of multi-block CE-QAOA state preparation and XY mixers (`arXiv:2511.14296v1`,
Sections 2.2, 2.4, and Appendix B.3) under standard Lean axioms. In `main-ce-qaoa.tex:455`,
controlled gates (`cnotOp`, `cryOp`) and crossing gates on $u_L \otimes |0\dots 0\rangle_R$ obey the
factor-of-$2$ Schmidt-rank bound, whereas $\mathrm{SWAP}_{1, 2}$ on
$|\Phi^+\rangle_{0, 1} \otimes |\Phi^+\rangle_{2, 3}$ increases cut-$2$ Schmidt rank from $1$ to $4$
(`exists_linearArrayGate_cutSchmidtRank_eq_four`), matching
`cutSchmidtRank_applyLinearGate_le_four_mul`; non-crossing invariance gives the $n - 1$ bound.
-/

@[expose] public section

namespace Papers.arxiv_2511_14296

open QuantumInformation
open scoped BigOperators InnerProductSpace Matrix MatrixGroups

private lemma ofLp_sum {ι α : Type*} (s : Finset α) (f : α → EuclideanSpace ℂ ι) (x : ι) :
    (∑ a ∈ s, f a).ofLp x = ∑ a ∈ s, (f a).ofLp x := by
  classical induction s using Finset.induction_on with
  | empty => rfl | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
private lemma matrix_rank_add_le {R C : Type*} [Fintype C] (A B : Matrix R C ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩; have hadd : (A + B) *ᵥ x = A *ᵥ x + B *ᵥ x := by
      ext r; simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
    change (A + B) *ᵥ x ∈ _; rw [hadd]; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have := Submodule.finrank_mono hsub; have := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  change Module.finrank ℂ (LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank ℂ (LinearMap.range A.mulVecLin) + Module.finrank ℂ (LinearMap.range B.mulVecLin)
  omega
private lemma matrix_rank_sum_le {α R C : Type*} [Fintype C] (s : Finset α)
    (F : α → Matrix R C ℂ) : (∑ a ∈ s, F a).rank ≤ ∑ a ∈ s, (F a).rank := by
  classical induction s using Finset.induction_on with | empty => simp | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-! ### 1. Bipartite Schmidt decomposition and Schmidt rank across linear cuts -/
section SchmidtRankPrimer

/-- Concatenation of left and right bitstrings across cut $i$. -/
def cutJoinBitstring {n : ℕ} (i : ℕ) (u : Fin i → Bool) (v : Fin (n - i) → Bool) : Fin n → Bool :=
  fun j ↦ if h : j.1 < i then u ⟨j.1, h⟩ else v ⟨j.1 - i, by omega⟩
@[simp] private lemma cutJoin_left {n i : ℕ} (u : Fin i → Bool) (v : Fin (n - i) → Bool)
    (j : Fin n) (hj : j.1 < i) : cutJoinBitstring i u v j = u ⟨j.1, hj⟩ := by
  simp [cutJoinBitstring, hj]
private lemma cutJoin_right {n i : ℕ} (u : Fin i → Bool) (v : Fin (n - i) → Bool)
    (j : Fin n) (hj : i ≤ j.1) : cutJoinBitstring i u v j = v ⟨j.1 - i, by omega⟩ := by
  simp [cutJoinBitstring, show ¬ j.1 < i by omega]
private def cutSplitEquiv {n i : ℕ} (hi : i ≤ n) :
    ((Fin i → Bool) × (Fin (n - i) → Bool)) ≃ (Fin n → Bool) where
  toFun p := cutJoinBitstring i p.1 p.2
  invFun x := (fun a ↦ x ⟨a.1, a.2.trans_le hi⟩, fun b ↦ x ⟨i + b.1, by omega⟩)
  left_inv := fun ⟨u, v⟩ ↦ by
    ext a
    · exact cutJoin_left u v ⟨a.1, a.2.trans_le hi⟩ a.2
    · dsimp; rw [cutJoin_right u v ⟨i + a.1, by omega⟩ (by dsimp; omega)]
      exact congrArg v (Fin.ext (by dsimp; omega))
  right_inv x := by
    ext j; dsimp; by_cases hj : j.1 < i
    · exact cutJoin_left _ _ j hj
    · rw [cutJoin_right _ _ j (by omega)]; exact congrArg x (Fin.ext (by dsimp; omega))
private lemma cutJoin_eq_iff {n i : ℕ} (hi : i ≤ n) {u₁ u₂ : Fin i → Bool}
    {v₁ v₂ : Fin (n - i) → Bool} :
    cutJoinBitstring i u₁ v₁ = cutJoinBitstring i u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨fun h ↦ Prod.mk.inj ((cutSplitEquiv hi).injective h), fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩

/-- Reshaped amplitude matrix $M_{u, v} = \psi(u \Vert v)$ across cut $i$. -/
noncomputable def cutAmplitudeMatrix {n : ℕ} (i : ℕ) (ψ : QubitSpace n) :
    Matrix (Fin i → Bool) (Fin (n - i) → Bool) ℂ :=
  Matrix.of fun u v ↦ ψ.ofLp (cutJoinBitstring i u v)
private lemma cutAmplitudeMatrix_smul {n : ℕ} (i : ℕ) (c : ℂ) (ψ : QubitSpace n) :
    cutAmplitudeMatrix i (c • ψ) = c • cutAmplitudeMatrix i ψ := rfl
private lemma cutAmplitudeMatrix_sum {α : Type*} {n i : ℕ} (s : Finset α) (f : α → QubitSpace n) :
    cutAmplitudeMatrix i (∑ a ∈ s, f a) = ∑ a ∈ s, cutAmplitudeMatrix i (f a) := by
  ext u v; simp [cutAmplitudeMatrix, ofLp_sum, Matrix.sum_apply]
private lemma cutAmplitudeMatrix_inj {n i : ℕ} (hi : i ≤ n) {ψ₁ ψ₂ : QubitSpace n} :
    cutAmplitudeMatrix i ψ₁ = cutAmplitudeMatrix i ψ₂ ↔ ψ₁ = ψ₂ :=
  ⟨fun h ↦ PiLp.ext fun x ↦ by
    obtain ⟨⟨u, v⟩, rfl⟩ := (cutSplitEquiv hi).surjective x; exact congrFun (congrFun h u) v,
   fun h ↦ h ▸ rfl⟩

/-- Bipartite Schmidt rank $\mathrm{SR}_i(\psi) = \mathrm{rank}(M)$ across cut $i$. -/
noncomputable def cutSchmidtRank {n : ℕ} (i : ℕ) (ψ : QubitSpace n) : ℕ :=
  (cutAmplitudeMatrix i ψ).rank
private lemma card_le_cutSchmidtRank_of_submatrix {n i : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ψ : QubitSpace n} {rSel : κ → Fin i → Bool} {cSel : κ → Fin (n - i) → Bool} {α : ℂ}
    (hα : α ≠ 0) (h : (cutAmplitudeMatrix i ψ).submatrix rSel cSel = α • (1 : Matrix κ κ ℂ)) :
    Fintype.card κ ≤ cutSchmidtRank i ψ := by
  have hrk : ((cutAmplitudeMatrix i ψ).submatrix rSel cSel).rank = Fintype.card κ := by
    rw [h, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hα),
      Matrix.rank_one]
  exact hrk ▸ Matrix.rank_submatrix_le _ _ _

/-- Bipartite product state $\varphi_L \otimes \varphi_R$ across cut $i$. -/
noncomputable def cutProductState {n : ℕ} (i : ℕ) (φL : QubitSpace i)
    (φR : QubitSpace (n - i)) : QubitSpace n :=
  WithLp.toLp 2 fun x ↦ φL.ofLp (fun a ↦ if ha : a.1 < n then x ⟨a.1, ha⟩ else false) *
    φR.ofLp (fun b ↦ x ⟨i + b.1, by omega⟩)
@[simp] lemma cutAmplitudeMatrix_cutProductState {n i : ℕ} (hi : i ≤ n) (φL : QubitSpace i)
    (φR : QubitSpace (n - i)) :
    cutAmplitudeMatrix i (cutProductState i φL φR) = Matrix.vecMulVec φL.ofLp φR.ofLp := by
  ext u v; simp only [cutAmplitudeMatrix, Matrix.of_apply, cutProductState, WithLp.ofLp_toLp,
    Matrix.vecMulVec_apply]
  rw [show (fun a : Fin i ↦ if ha : a.1 < n then cutJoinBitstring i u v ⟨a.1, ha⟩ else false) = u
      by ext a; simp [a.2.trans_le hi, a.2],
    show (fun b : Fin (n - i) ↦ cutJoinBitstring i u v ⟨i + b.1, by omega⟩) = v by
      ext b; rw [cutJoin_right u v ⟨i + b.1, by omega⟩ (by dsimp; omega)]
      exact congrArg v (Fin.ext (by dsimp; omega))]
@[simp] private lemma cutProductState_ofLp_cutJoin {n i : ℕ} (hi : i ≤ n) (u : QubitSpace i)
    (v : QubitSpace (n - i)) (x : Fin i → Bool) (y : Fin (n - i) → Bool) :
    (cutProductState i u v).ofLp (cutJoinBitstring i x y) = u.ofLp x * v.ofLp y :=
  congrFun (congrFun (cutAmplitudeMatrix_cutProductState hi u v) x) y
private lemma cutProductState_smul_left {n i : ℕ} (c : ℂ) (u : QubitSpace i)
    (v : QubitSpace (n - i)) : cutProductState i (c • u) v = c • cutProductState i u v := by
  ext x; simp [cutProductState, mul_assoc]
private lemma cutProductState_smul_right {n i : ℕ} (u : QubitSpace i) (c : ℂ)
    (v : QubitSpace (n - i)) : cutProductState i u (c • v) = c • cutProductState i u v := by
  ext x; simp [cutProductState, mul_left_comm]
private lemma cutProductState_sum_left {α : Type*} {n i : ℕ} (s : Finset α)
    (u : α → QubitSpace i) (v : QubitSpace (n - i)) :
    cutProductState i (∑ a ∈ s, u a) v = ∑ a ∈ s, cutProductState i (u a) v := by
  ext x; simp [cutProductState, ofLp_sum, Finset.sum_mul]
private lemma cutProductState_sum_right {α : Type*} {n i : ℕ} (u : QubitSpace i) (s : Finset α)
    (v : α → QubitSpace (n - i)) :
    cutProductState i u (∑ a ∈ s, v a) = ∑ a ∈ s, cutProductState i u (v a) := by
  ext x; simp [cutProductState, ofLp_sum, Finset.mul_sum]

/-- Any sum of $m$ bipartite product states across cut $i \le n$ has Schmidt rank at most $m$. -/
theorem cutSchmidtRank_le_of_eq_sum_cutProductState {n i m : ℕ} (hi : i ≤ n) {ψ : QubitSpace n}
    {u : Fin m → QubitSpace i} {v : Fin m → QubitSpace (n - i)}
    (hψ : ψ = ∑ k : Fin m, cutProductState i (u k) (v k)) : cutSchmidtRank i ψ ≤ m := by
  rw [cutSchmidtRank, hψ, cutAmplitudeMatrix_sum]; refine (matrix_rank_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ 1) fun k _ ↦ ?_).trans (by simp))
  rw [cutAmplitudeMatrix_cutProductState hi]; exact Matrix.rank_vecMulVec_le _ _

/-- Compact Schmidt decomposition across cut $i \le n$ into positive singular values and
orthonormal left and right Schmidt vectors. -/
theorem exists_schmidtDecomposition {n i : ℕ} (hi : i ≤ n) (ψ : QubitSpace n) :
    ∃ (lam : Fin (cutSchmidtRank i ψ) → ℝ) (uL : Fin (cutSchmidtRank i ψ) → QubitSpace i)
      (vR : Fin (cutSchmidtRank i ψ) → QubitSpace (n - i)),
      (∀ k, 0 < lam k) ∧ Orthonormal ℂ uL ∧ Orthonormal ℂ vR ∧
      ψ = ∑ k : Fin (cutSchmidtRank i ψ), (lam k : ℂ) • cutProductState i (uL k) (vR k) := by
  let M := cutAmplitudeMatrix i ψ; let A : QubitSpace (n - i) →ₗ[ℂ] QubitSpace i := M.toEuclideanLin
  have hr_eq : Module.finrank ℂ (LinearMap.range A) = cutSchmidtRank i ψ :=
    (Matrix.rank_eq_finrank_range_toEuclideanLin M).symm
  have hr_le :=
    le_min (hr_eq ▸ A.finrank_range_le) (hr_eq ▸ Submodule.finrank_le (LinearMap.range A))
  obtain ⟨v, w, hv, hw, hA⟩ := A.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  let idx := Fin.castLE hr_le; let lam (k : Fin (cutSchmidtRank i ψ)) : ℝ := A.singularValues k.1
  let uL (k : Fin (cutSchmidtRank i ψ)) := w (idx k)
  let vR (k : Fin (cutSchmidtRank i ψ)) : QubitSpace (n - i) :=
    WithLp.toLp 2 fun y ↦ star ((v (idx k)).ofLp y)
  have hvR : Orthonormal ℂ vR := by
    rw [orthonormal_iff_ite]; intro a b
    have hab := orthonormal_iff_ite.mp (hv.comp _ (Fin.castLE_injective hr_le)) b a
    rw [PiLp.inner_apply] at hab ⊢; convert hab using 1
    · exact Finset.sum_congr rfl fun y _ ↦ by simp [vR, idx, RCLike.inner_apply, mul_comm]
    · by_cases h : a = b <;> simp [h, eq_comm]
  refine ⟨lam, uL, vR, fun k ↦ A.singularValues_pos_iff_lt_finrank_range.mpr (hr_eq.symm ▸ k.2),
    hw.comp _ (Fin.castLE_injective hr_le), hvR, (cutAmplitudeMatrix_inj hi).mp ?_⟩
  ext x y; have hAy : (A (ket y)).ofLp x = M x y := by
    change (M *ᵥ (ket y).ofLp) x = M x y; simp [Matrix.mulVec, dotProduct, ket_apply]
  rw [show cutAmplitudeMatrix i ψ x y = M x y from rfl, ← hAy, hA]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, ofLp_sum, PiLp.smul_apply, smul_eq_mul,
    cutAmplitudeMatrix_sum, cutAmplitudeMatrix_smul, cutAmplitudeMatrix_cutProductState hi,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
  simp_rw [show ∀ q, ⟪v q, ket y⟫_ℂ = star ((v q).ofLp y) from fun q ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single y (fun z _ hz ↦ by simp [ket_apply, hz])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [ket_apply]]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hr_le)))]
  · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun k _ ↦ by
      simp [lam, uL, vR, idx, mul_assoc, mul_comm]
  · intro q _ hq; have hge : cutSchmidtRank i ψ ≤ q.1 := by
      by_contra hlt; exact hq (Finset.mem_map.mpr ⟨⟨q.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [A.singularValues_eq_zero_iff_le_finrank_range.mpr (hr_eq.symm ▸ hge)]

/-- Across cut $i \le n$, $\mathrm{SR}_i(\psi) \le m$ iff $\psi$ is a sum of $m$ product states. -/
theorem cutSchmidtRank_le_iff_exists_sum_cutProductState {n i m : ℕ} (hi : i ≤ n)
    (ψ : QubitSpace n) :
    cutSchmidtRank i ψ ≤ m ↔ ∃ (u : Fin m → QubitSpace i) (v : Fin m → QubitSpace (n - i)),
      ψ = ∑ k : Fin m, cutProductState i (u k) (v k) := by
  refine ⟨fun hrm ↦ ?_, fun ⟨u, v, hψ⟩ ↦ cutSchmidtRank_le_of_eq_sum_cutProductState hi hψ⟩
  obtain ⟨lam, uL, vR, _, _, _, hψ⟩ := exists_schmidtDecomposition hi ψ
  refine ⟨fun k ↦ if hk : k.1 < cutSchmidtRank i ψ then (lam ⟨k.1, hk⟩ : ℂ) • uL ⟨k.1, hk⟩ else 0,
    fun k ↦ if hk : k.1 < cutSchmidtRank i ψ then vR ⟨k.1, hk⟩ else 0, ?_⟩
  conv_lhs => rw [hψ]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hrm))),
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fin.castLEEmb_apply, Fin.val_castLE, k.2, ↓reduceDIte, Fin.eta]
    exact (cutProductState_smul_left (lam k : ℂ) (uL k) (vR k)).symm
  · intro q _ hq; ext x; simp [show ¬ q.1 < cutSchmidtRank i ψ from fun hlt ↦
      hq (Finset.mem_map.mpr ⟨⟨q.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩), cutProductState]

/-- Variational characterization of `cutSchmidtRank` as an infimum over product decompositions. -/
theorem cutSchmidtRank_eq_sInf {n i : ℕ} (hi : i ≤ n) (ψ : QubitSpace n) :
    cutSchmidtRank i ψ = sInf {m : ℕ | ∃ (u : Fin m → QubitSpace i)
      (v : Fin m → QubitSpace (n - i)), ψ = ∑ k : Fin m, cutProductState i (u k) (v k)} := by
  have hmem := (cutSchmidtRank_le_iff_exists_sum_cutProductState hi ψ).mp le_rfl
  exact le_antisymm (le_csInf ⟨cutSchmidtRank i ψ, hmem⟩
    fun m hm ↦ (cutSchmidtRank_le_iff_exists_sum_cutProductState hi ψ).mpr hm) (Nat.sInf_le hmem)

/-- Nonzero scalar multiplication preserves `cutSchmidtRank`. -/
theorem cutSchmidtRank_smul_of_ne_zero {n : ℕ} (i : ℕ) {c : ℂ} (hc : c ≠ 0) (ψ : QubitSpace n) :
    cutSchmidtRank i (c • ψ) = cutSchmidtRank i ψ :=
  Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)
private lemma cutJoin_false_false (n i : ℕ) :
    cutJoinBitstring (n := n) i (fun _ ↦ false) (fun _ ↦ false) = fun _ ↦ false := by
  ext j; by_cases hj : j.1 < i <;> simp [cutJoinBitstring, hj]
private lemma oneHotBitstring_eq_cutJoin_left {n i : ℕ} (hi : i ≤ n) (a : Fin i) :
    oneHotBitstring ⟨a.1, a.2.trans_le hi⟩ =
      cutJoinBitstring i (oneHotBitstring a) (fun _ ↦ false) := by
  ext j; by_cases hj : j.1 < i
  · simp [hj, oneHotBitstring_apply, Fin.ext_iff]
  · rw [cutJoin_right _ _ j (by omega)]
    simp [oneHotBitstring_apply, Fin.ext_iff, show j.1 ≠ a.1 by omega]
private lemma oneHotBitstring_eq_cutJoin_right {n i : ℕ} (hi : i ≤ n) (b : Fin (n - i)) :
    oneHotBitstring (n := n) ⟨i + b.1, by omega⟩ =
      cutJoinBitstring i (fun _ ↦ false) (oneHotBitstring b) := by
  ext j; by_cases hj : j.1 < i
  · simp [hj, oneHotBitstring_apply, Fin.ext_iff, show j.1 ≠ i + b.1 by omega]
  · rw [cutJoin_right _ _ j (by omega)]
    simp [oneHotBitstring_apply, Fin.ext_iff, show (j.1 = i + b.1) ↔ j.1 - i = b.1 by omega]

/-- Across any cut $i \le n$, $|0\rangle^{\otimes n}$ has Schmidt rank $1$. -/
@[simp] theorem cutSchmidtRank_ket_false {n i : ℕ} (hi : i ≤ n) :
    cutSchmidtRank i (ket (fun _ : Fin n ↦ false)) = 1 := by
  have hprod : ket (fun _ : Fin n ↦ false) =
      cutProductState i (ket (fun _ : Fin i ↦ false)) (ket (fun _ : Fin (n - i) ↦ false)) := by
    rw [← cutAmplitudeMatrix_inj hi, cutAmplitudeMatrix_cutProductState hi]; ext u v
    simp only [cutAmplitudeMatrix, Matrix.of_apply, ket_apply, Matrix.vecMulVec_apply]
    conv_lhs => rw [← cutJoin_false_false n i]
    by_cases hu : u = (fun _ ↦ false) <;> by_cases hv : v = (fun _ ↦ false) <;>
      simp [cutJoin_eq_iff hi, hu, hv]
  exact le_antisymm ((cutSchmidtRank_le_iff_exists_sum_cutProductState hi _).mpr
      ⟨fun _ ↦ ket (fun _ ↦ false), fun _ ↦ ket (fun _ ↦ false), by simp [hprod]⟩)
    (card_le_cutSchmidtRank_of_submatrix (κ := Unit) (rSel := fun _ _ ↦ false)
      (cSel := fun _ _ ↦ false) one_ne_zero
      (by ext ⟨⟩ ⟨⟩; simp [cutAmplitudeMatrix, ket_apply, cutJoin_false_false]))
private lemma cutProductState_oneHotKet_left {n i : ℕ} (hi : i ≤ n) (a : Fin i) :
    cutProductState i (oneHotKet a) (ket (fun _ : Fin (n - i) ↦ false)) =
      oneHotKet ⟨a.1, a.2.trans_le hi⟩ := by
  rw [← cutAmplitudeMatrix_inj hi, cutAmplitudeMatrix_cutProductState hi]; ext u v
  simp only [cutAmplitudeMatrix, Matrix.of_apply, Matrix.vecMulVec_apply, oneHotKet_apply,
    ket_apply, oneHotBitstring_eq_cutJoin_left hi a, cutJoin_eq_iff hi]
  by_cases hu : u = oneHotBitstring a <;> by_cases hv : v = (fun _ ↦ false) <;> simp [hu, hv]
private lemma cutProductState_oneHotKet_right {n i : ℕ} (hi : i ≤ n) (b : Fin (n - i)) :
    cutProductState i (ket (fun _ : Fin i ↦ false)) (oneHotKet b) =
      oneHotKet ⟨i + b.1, by omega⟩ := by
  rw [← cutAmplitudeMatrix_inj hi, cutAmplitudeMatrix_cutProductState hi]; ext u v
  simp only [cutAmplitudeMatrix, Matrix.of_apply, Matrix.vecMulVec_apply, oneHotKet_apply,
    ket_apply, oneHotBitstring_eq_cutJoin_right hi b, cutJoin_eq_iff hi]
  by_cases hu : u = (fun _ ↦ false) <;> by_cases hv : v = oneHotBitstring b <;> simp [hu, hv]

/-- Bipartite decomposition of $|W_n\rangle$ across a nontrivial cut $1 \le i < n$. -/
theorem wState_eq_cutProductState_add {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) : wState n =
    ((Real.sqrt ((i : ℝ) / n) : ℝ) : ℂ) • cutProductState i (wState i) (ket (fun _ ↦ false)) +
    ((Real.sqrt (((n - i : ℕ) : ℝ) / n) : ℝ) : ℂ) •
      cutProductState i (ket (fun _ ↦ false)) (wState (n - i)) := by
  have hcw (m : ℕ) (hm : 0 < m) : ((Real.sqrt ((m : ℝ) / n) : ℝ) : ℂ) * ((Real.sqrt m : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt n : ℝ) : ℂ)⁻¹ := by
    have hpos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [Real.sqrt_div hpos.le, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne']
  rw [wState_def (n := i), wState_def (n := n - i), cutProductState_smul_left,
    cutProductState_smul_right, smul_smul, hcw i (by omega), smul_smul, hcw (n - i) (by omega),
    cutProductState_sum_left, cutProductState_sum_right, ← smul_add, wState_def (n := n)]
  congr 1; simp_rw [cutProductState_oneHotKet_left hin.le, cutProductState_oneHotKet_right hin.le]
  let eSplit : Fin i ⊕ Fin (n - i) ≃ Fin n :=
    (finSumFinEquiv (m := i) (n := n - i)).trans (finCongr (by omega))
  rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]; refine congrArg₂ (· + ·) ?_ ?_ <;>
    exact Finset.sum_congr rfl fun a _ ↦ congrArg oneHotKet (Fin.ext (by simp [eSplit]))

/-- Across every nontrivial single-edge cut $1 \le i < n$, $|W_n\rangle$ has Schmidt rank $2$. -/
theorem cutSchmidtRank_wState {n i : ℕ} (hi1 : 1 ≤ i) (hin : i < n) :
    cutSchmidtRank i (wState n) = 2 := by
  have hle : cutSchmidtRank i (wState n) ≤ 2 :=
    (cutSchmidtRank_le_iff_exists_sum_cutProductState hin.le _).mpr
      ⟨![((Real.sqrt ((i : ℝ) / n) : ℝ) : ℂ) • wState i, ket (fun _ ↦ false)],
       ![ket (fun _ ↦ false), ((Real.sqrt (((n - i : ℕ) : ℝ) / n) : ℝ) : ℂ) • wState (n - i)],
       by simp [Fin.sum_univ_two, wState_eq_cutProductState_add hi1 hin, cutProductState_smul_left,
            cutProductState_smul_right]⟩
  let rSel (b : Bool) : Fin i → Bool := if b then oneHotBitstring ⟨0, hi1⟩ else fun _ ↦ false
  let cSel (b : Bool) : Fin (n - i) → Bool :=
    if b then fun _ ↦ false else oneHotBitstring ⟨0, by omega⟩
  let α : ℂ := ((Real.sqrt n : ℝ) : ℂ)⁻¹; have hα : α ≠ 0 := inv_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))).ne')
  have hamp_oh (k : Fin n) : (wState n).ofLp (oneHotBitstring k) = α := by
    rw [wState_apply, Finset.sum_eq_single k (fun m _ hm ↦ by
      simp [show oneHotBitstring k ≠ oneHotBitstring m from
        fun h ↦ hm (oneHotBitstring_injective h).symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [α]
  have hamp_zero := (mem_oneHotSubspace_iff _).mp (wState_mem_oneHotSubspace n)
  refine le_antisymm hle (card_le_cutSchmidtRank_of_submatrix (κ := Bool) (rSel := rSel)
    (cSel := cSel) hα (by
      ext b₁ b₂; cases b₁ <;> cases b₂ <;> dsimp [rSel, cSel, cutAmplitudeMatrix]
      · have hj := (oneHotBitstring_eq_cutJoin_right hin.le ⟨0, by omega⟩).symm
        simp only [Nat.add_zero] at hj; rw [hj, hamp_oh]; simp
      · rw [hamp_zero _ fun k hk ↦ by
          have := congrFun (hk.symm.trans (cutJoin_false_false n i)) k; simp at this]; simp
      · rw [hamp_zero _ fun k hk ↦ by
          have h0 := congrFun hk ⟨0, by omega⟩; have hi := congrFun hk ⟨i, hin⟩
          rw [cutJoin_left _ _ ⟨0, by omega⟩ hi1] at h0
          rw [cutJoin_right _ _ ⟨i, hin⟩ le_rfl] at hi
          simp [oneHotBitstring_apply, Fin.ext_iff] at h0 hi; omega]; simp
      · rw [← oneHotBitstring_eq_cutJoin_left hin.le ⟨0, hi1⟩, hamp_oh]; simp))
end SchmidtRankPrimer

/-! ### 2. Elementary circuit gates and linear-array gate-count optimality -/
section LinearArrayOptimality

private noncomputable def singleWireMap {N : ℕ} (w : Fin N) (F : Matrix Bool Bool ℂ) :
    QubitSpace N →ₗ[ℂ] QubitSpace N where
  toFun ψ := WithLp.toLp 2 fun x ↦ ∑ d : Bool, F (x w) d * ψ.ofLp (Function.update x w d)
  map_add' _ _ := by ext x; dsimp; simp only [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext x; dsimp; simp only [Finset.mul_sum, mul_left_comm]
private lemma cutSchmidtRank_linearMap_le_mul {n i c : ℕ} (hi : i ≤ n)
    (T : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hT : ∀ u v, cutSchmidtRank i (T (cutProductState i u v)) ≤ c) (ψ : QubitSpace n) :
    cutSchmidtRank i (T ψ) ≤ c * cutSchmidtRank i ψ := by
  set r := cutSchmidtRank i ψ
  obtain ⟨u, v, hψ⟩ := (cutSchmidtRank_le_iff_exists_sum_cutProductState hi ψ).mp le_rfl
  rw [cutSchmidtRank, hψ, map_sum, cutAmplitudeMatrix_sum]; exact (matrix_rank_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ c) fun l _ ↦ hT (u l) (v l)).trans (by simp [r, mul_comm]))

/-- Elementary $1$-qubit or $2$-qubit unitary gate on an $N$-qubit register. -/
inductive CircuitGate (N : ℕ) where
  | oneQubit (w : Fin N) (U : Matrix.unitaryGroup Bool ℂ)
  | twoQubit (w₁ w₂ : Fin N) (hne : w₁ ≠ w₂) (U : Matrix.unitaryGroup (Bool × Bool) ℂ)

/-- Linear action of `g : CircuitGate N` on `QubitSpace N`. -/
noncomputable def evalCircuitGate {N : ℕ} : CircuitGate N → QubitSpace N →ₗ[ℂ] QubitSpace N
  | .oneQubit w U =>
    { toFun := fun ψ ↦ WithLp.toLp 2 fun x ↦ ∑ b, U.1 (x w) b * ψ.ofLp (Function.update x w b)
      map_add' := fun _ _ ↦ by ext x; dsimp; simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext x; dsimp; simp only [Finset.mul_sum, mul_left_comm] }
  | .twoQubit w₁ w₂ _ U =>
    { toFun := fun ψ ↦ WithLp.toLp 2 fun x ↦ ∑ p : Bool × Bool, U.1 (x w₁, x w₂) p *
        ψ.ofLp (Function.update (Function.update x w₁ p.1) w₂ p.2)
      map_add' := fun _ _ ↦ by ext x; dsimp; simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext x; dsimp; simp only [Finset.mul_sum, mul_left_comm] }
private def circuitGateInv {N : ℕ} : CircuitGate N → CircuitGate N
  | .oneQubit w U => .oneQubit w (star U) | .twoQubit w₁ w₂ hne U => .twoQubit w₁ w₂ hne (star U)
private lemma unitary_sum_cancel {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix.unitaryGroup α ℂ} (a : α) (f : α → ℂ) :
    (∑ b : α, (star U).1 a b * ∑ c : α, U.1 b c * f c) = f a := by
  have hU : (star U.1) * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [show (star U).1 = star U.1 from rfl]; simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, show ∀ c : α,
    (∑ b : α, (star U.1) a b * U.1 b c) = (1 : Matrix α α ℂ) a c from
      fun c ↦ by rw [← Matrix.mul_apply, hU]]
  rw [Finset.sum_eq_single a (fun c _ hc ↦ by simp [Matrix.one_apply_ne hc.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
private lemma evalCircuitGate_inv {N : ℕ} (g : CircuitGate N) (ψ : QubitSpace N) :
    evalCircuitGate (circuitGateInv g) (evalCircuitGate g ψ) = ψ := by
  cases g with
  | oneQubit w U =>
    ext x; simp only [evalCircuitGate, circuitGateInv, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Function.update_self, Function.update_idem]
    simpa only [Function.update_eq_self] using
      unitary_sum_cancel (U := U) (x w) (fun c ↦ ψ.ofLp (Function.update x w c))
  | twoQubit w₁ w₂ hne U =>
    ext x; simp only [evalCircuitGate, circuitGateInv, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp]
    have hg1 (q : Bool × Bool) : Function.update (Function.update x w₁ q.1) w₂ q.2 w₁ = q.1 := by
      rw [Function.update_of_ne hne, Function.update_self]
    have hupd (q p : Bool × Bool) :
        Function.update (Function.update (Function.update (Function.update x w₁ q.1) w₂ q.2)
          w₁ p.1) w₂ p.2 = Function.update (Function.update x w₁ p.1) w₂ p.2 := by
      ext m; by_cases hm2 : m = w₂ <;> by_cases hm1 : m = w₁ <;> simp_all
    simp_rw [hg1, Function.update_self, hupd]; have h := unitary_sum_cancel (U := U)
      (x w₁, x w₂) (fun p ↦ ψ.ofLp (Function.update (Function.update x w₁ p.1) w₂ p.2))
    simpa only [Function.update_eq_self] using h

/-- Elementary ancilla-free unitary gate on a 1D linear array of $n$ qubits. -/
inductive LinearArrayGate (n : ℕ) where
  | singleQubit (j : Fin n) (U : Matrix.unitaryGroup Bool ℂ)
  | adjTwoQubit (k : ℕ) (hk : k + 1 < n) (U : Matrix.unitaryGroup (Bool × Bool) ℂ)

/-- Embedding of `g : LinearArrayGate n` as a `CircuitGate n`. -/
def linearGateToCircuitGate {n : ℕ} : LinearArrayGate n → CircuitGate n
  | .singleQubit j U => .oneQubit j U
  | .adjTwoQubit k hk U => .twoQubit ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp [Fin.ext_iff]) U

/-- Linear operator of `g : LinearArrayGate n` on `QubitSpace n`. -/
noncomputable def applyLinearGate {n : ℕ} (g : LinearArrayGate n) :
    QubitSpace n →ₗ[ℂ] QubitSpace n := evalCircuitGate (linearGateToCircuitGate g)
private def linearGateInv {n : ℕ} : LinearArrayGate n → LinearArrayGate n
  | .singleQubit j U => .singleQubit j (star U) | .adjTwoQubit k hk U => .adjTwoQubit k hk (star U)
private lemma applyLinearGate_inv {n : ℕ} (g : LinearArrayGate n) (ψ : QubitSpace n) :
    applyLinearGate (linearGateInv g) (applyLinearGate g ψ) = ψ := by
  cases g with
  | singleQubit j U => exact evalCircuitGate_inv (.oneQubit j U) ψ
  | adjTwoQubit k hk U => exact evalCircuitGate_inv (.twoQubit _ _ _ U) ψ

/-- Sequential evaluation of a linear-array circuit from head to tail. -/
noncomputable def evalLinearCircuit {n : ℕ} (C : List (LinearArrayGate n))
    (ψ : QubitSpace n) : QubitSpace n := C.foldl (fun φ g ↦ applyLinearGate g φ) ψ
@[simp] lemma evalLinearCircuit_nil {n : ℕ} (ψ : QubitSpace n) : evalLinearCircuit [] ψ = ψ := rfl
@[simp] lemma evalLinearCircuit_cons {n : ℕ} (g : LinearArrayGate n)
    (gs : List (LinearArrayGate n)) (ψ : QubitSpace n) :
    evalLinearCircuit (g :: gs) ψ = evalLinearCircuit gs (applyLinearGate g ψ) := rfl
@[simp] lemma evalLinearCircuit_append {n : ℕ} (c₁ c₂ : List (LinearArrayGate n))
    (ψ : QubitSpace n) :
    evalLinearCircuit (c₁ ++ c₂) ψ = evalLinearCircuit c₂ (evalLinearCircuit c₁ ψ) :=
  List.foldl_append

/-- Number of adjacent two-qubit gates in a linear-array circuit. -/
def twoQubitGateCount {n : ℕ} : List (LinearArrayGate n) → ℕ
  | [] => 0 | .singleQubit _ _ :: gs => twoQubitGateCount gs
  | .adjTwoQubit _ _ _ :: gs => 1 + twoQubitGateCount gs
@[simp] lemma twoQubitGateCount_append {n : ℕ} (c₁ c₂ : List (LinearArrayGate n)) :
    twoQubitGateCount (c₁ ++ c₂) = twoQubitGateCount c₁ + twoQubitGateCount c₂ := by
  induction c₁ with | nil => simp [twoQubitGateCount] | cons g gs ih =>
    cases g <;> simp [twoQubitGateCount, ih, Nat.add_assoc]

/-- Predicate testing whether `g : LinearArrayGate n` crosses cut $i$ ($k + 1 = i$). -/
def gateCrossesCut {n : ℕ} (i : ℕ) : LinearArrayGate n → Bool
  | .singleQubit _ _ => false | .adjTwoQubit k _ _ => decide (k + 1 = i)
private lemma cutJoin_update_left {n i : ℕ} (j : Fin n) (hj : j.1 < i)
    (u : Fin i → Bool) (v : Fin (n - i) → Bool) (b : Bool) :
    Function.update (cutJoinBitstring i u v) j b =
      cutJoinBitstring i (Function.update u ⟨j.1, hj⟩ b) v := by
  ext m; by_cases hmj : m = j
  · subst hmj; simp [hj]
  · by_cases hmi : m.1 < i
    · simp [hmj, hmi, show (⟨m.1, hmi⟩ : Fin i) ≠ ⟨j.1, hj⟩ from fun h ↦
        hmj (Fin.ext (by simpa using congrArg Fin.val h))]
    · simp [hmj, cutJoinBitstring, hmi]
private lemma cutJoin_update_right {n i : ℕ} (j : Fin n) (hj : i ≤ j.1)
    (u : Fin i → Bool) (v : Fin (n - i) → Bool) (b : Bool) :
    Function.update (cutJoinBitstring i u v) j b =
      cutJoinBitstring i u (Function.update v ⟨j.1 - i, by omega⟩ b) := by
  ext m; by_cases hmj : m = j
  · subst hmj; rw [Function.update_self, cutJoin_right _ _ m hj, Function.update_self]
  · by_cases hmi : m.1 < i
    · simp [hmj, hmi]
    · rw [Function.update_of_ne hmj, cutJoin_right _ _ m (by omega),
        cutJoin_right _ _ m (by omega), Function.update_of_ne (fun h ↦ hmj (Fin.ext (by
          have hv := congrArg Fin.val h; dsimp at hv; omega)))]
private lemma exists_cutProductState_singleWireMap {n i : ℕ} (hi : i ≤ n) (w : Fin n)
    (F : Matrix Bool Bool ℂ) (u : QubitSpace i) (v : QubitSpace (n - i)) :
    ∃ u' v', singleWireMap w F (cutProductState i u v) = cutProductState i u' v' := by
  by_cases hw : w.1 < i
  · refine ⟨singleWireMap ⟨w.1, hw⟩ F u, v, (cutAmplitudeMatrix_inj hi).mp ?_⟩
    rw [cutAmplitudeMatrix_cutProductState hi]; ext x y
    simp only [cutAmplitudeMatrix, Matrix.of_apply, singleWireMap, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.vecMulVec_apply, Finset.sum_mul, cutJoin_left x y w hw]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [cutJoin_update_left w hw, cutProductState_ofLp_cutJoin hi, mul_assoc]
  · have hwi : i ≤ w.1 := by omega
    refine ⟨u, singleWireMap ⟨w.1 - i, by omega⟩ F v, (cutAmplitudeMatrix_inj hi).mp ?_⟩
    rw [cutAmplitudeMatrix_cutProductState hi]; ext x y
    simp only [cutAmplitudeMatrix, Matrix.of_apply, singleWireMap, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.vecMulVec_apply, Finset.mul_sum, cutJoin_right x y w hwi]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [cutJoin_update_right w hwi, cutProductState_ofLp_cutJoin hi]; ring
private lemma exists_cutProductState_of_not_cross {n i : ℕ} (hi : i ≤ n) {g : LinearArrayGate n}
    (hg : gateCrossesCut i g = false) (u : QubitSpace i) (v : QubitSpace (n - i)) :
    ∃ u' v', applyLinearGate g (cutProductState i u v) = cutProductState i u' v' := by
  cases g with
  | singleQubit j U => exact exists_cutProductState_singleWireMap hi j U.1 u v
  | adjTwoQubit k hk U =>
    simp only [gateCrossesCut, decide_eq_false_iff_not] at hg; by_cases hki : k + 1 < i
    · have hk0 : k < i := by omega
      refine ⟨applyLinearGate (.adjTwoQubit k hki U) u, v, (cutAmplitudeMatrix_inj hi).mp ?_⟩
      rw [cutAmplitudeMatrix_cutProductState hi]; ext x y
      simp only [cutAmplitudeMatrix, Matrix.of_apply, applyLinearGate, linearGateToCircuitGate,
        evalCircuitGate, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.vecMulVec_apply,
        Finset.sum_mul, cutJoin_left x y ⟨k, by omega⟩ hk0, cutJoin_left x y ⟨k + 1, hk⟩ hki]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [cutJoin_update_left ⟨k, by omega⟩ hk0, cutJoin_update_left ⟨k + 1, hk⟩ hki,
          cutProductState_ofLp_cutJoin hi, mul_assoc]
    · obtain ⟨hik, hik1, hsub_lt⟩ : i ≤ k ∧ i ≤ k + 1 ∧ (k - i) + 1 < n - i :=
        ⟨by omega, by omega, by omega⟩
      have hidx : (⟨k + 1 - i, by omega⟩ : Fin (n - i)) = ⟨(k - i) + 1, hsub_lt⟩ :=
        Fin.ext (by dsimp; omega)
      refine ⟨u, applyLinearGate (.adjTwoQubit (k - i) hsub_lt U) v,
        (cutAmplitudeMatrix_inj hi).mp ?_⟩; rw [cutAmplitudeMatrix_cutProductState hi]; ext x y
      simp only [cutAmplitudeMatrix, Matrix.of_apply, applyLinearGate, linearGateToCircuitGate,
        evalCircuitGate, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.vecMulVec_apply,
        Finset.mul_sum, cutJoin_right x y ⟨k, by omega⟩ hik, cutJoin_right x y ⟨k + 1, hk⟩ hik1,
        hidx]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [cutJoin_update_right ⟨k, by omega⟩ hik, cutJoin_update_right ⟨k + 1, hk⟩ hik1, hidx,
          cutProductState_ofLp_cutJoin hi]; ring
private lemma cutSchmidtRank_applyLinearGate_le_of_not_cross {n i : ℕ} (hi : i ≤ n)
    {g : LinearArrayGate n} (hg : gateCrossesCut i g = false) (ψ : QubitSpace n) :
    cutSchmidtRank i (applyLinearGate g ψ) ≤ cutSchmidtRank i ψ := by
  simpa using cutSchmidtRank_linearMap_le_mul (c := 1) hi (applyLinearGate g) (fun u v ↦ by
    obtain ⟨u', v', huv⟩ := exists_cutProductState_of_not_cross hi hg u v
    rw [huv, cutSchmidtRank, cutAmplitudeMatrix_cutProductState hi]
    exact Matrix.rank_vecMulVec_le _ _) ψ

/-- Any linear-array gate that does not cross cut $i \le n$ preserves `cutSchmidtRank i`. -/
theorem cutSchmidtRank_applyLinearGate_eq_of_not_cross {n i : ℕ} (hi : i ≤ n)
    {g : LinearArrayGate n} (hg : gateCrossesCut i g = false) (ψ : QubitSpace n) :
    cutSchmidtRank i (applyLinearGate g ψ) = cutSchmidtRank i ψ := by
  have hinv : gateCrossesCut i (linearGateInv g) = false := by cases g <;> exact hg
  exact le_antisymm (cutSchmidtRank_applyLinearGate_le_of_not_cross hi hg ψ)
    (by simpa [applyLinearGate_inv] using
      cutSchmidtRank_applyLinearGate_le_of_not_cross hi hinv (applyLinearGate g ψ))

/-- If no gate in `C` crosses cut $i \le n$, `evalLinearCircuit C |0...0⟩` has Schmidt rank $1$. -/
theorem cutSchmidtRank_evalLinearCircuit_eq_one_of_forall_not_cross {n i : ℕ} (hi : i ≤ n)
    (C : List (LinearArrayGate n)) (hC : ∀ g ∈ C, gateCrossesCut i g = false) :
    cutSchmidtRank i (evalLinearCircuit C (ket (fun _ ↦ false))) = 1 := by
  have hpres (ψ : QubitSpace n) :
      cutSchmidtRank i (evalLinearCircuit C ψ) = cutSchmidtRank i ψ := by
    induction C generalizing ψ with | nil => rfl | cons g gs ih =>
      rw [evalLinearCircuit_cons, ih (fun g' hg' ↦ hC g' (List.mem_cons_of_mem g hg')),
        cutSchmidtRank_applyLinearGate_eq_of_not_cross hi (hC g List.mem_cons_self)]
  rw [hpres, cutSchmidtRank_ket_false hi]
private lemma cutAmplitudeMatrix_adjTwoQubit_cross {n i k : ℕ} (hi : i ≤ n) (hk : k + 1 < n)
    (hki : k + 1 = i) (U : Matrix.unitaryGroup (Bool × Bool) ℂ) (u : QubitSpace i)
    (v : QubitSpace (n - i)) :
    cutAmplitudeMatrix i (applyLinearGate (.adjTwoQubit k hk U) (cutProductState i u v)) =
      ∑ q : Bool × Bool, Matrix.vecMulVec
        (fun x : Fin i → Bool ↦
          if x ⟨k, by omega⟩ = q.1 then u.ofLp (Function.update x ⟨k, by omega⟩ q.2) else 0)
        (fun y : Fin (n - i) → Bool ↦ ∑ p2 : Bool, U.1 (q.1, y ⟨0, by omega⟩) (q.2, p2) *
          v.ofLp (Function.update y ⟨0, by omega⟩ p2)) := by
  obtain ⟨hk0, hr0, hik1⟩ : k < i ∧ 0 < n - i ∧ i ≤ k + 1 := ⟨by omega, by omega, by omega⟩
  have hidx : (⟨k + 1 - i, by omega⟩ : Fin (n - i)) = ⟨0, hr0⟩ := Fin.ext (by dsimp; omega)
  ext x y; simp only [cutAmplitudeMatrix, Matrix.of_apply, applyLinearGate,
    linearGateToCircuitGate, evalCircuitGate, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    cutJoin_left x y ⟨k, by omega⟩ hk0, cutJoin_right x y ⟨k + 1, hk⟩ hik1, hidx,
    Matrix.sum_apply, Matrix.vecMulVec_apply]
  simp_rw [show ∀ p : Bool × Bool, (cutProductState i u v).ofLp
      (Function.update (Function.update (cutJoinBitstring i x y) ⟨k, by omega⟩ p.1) ⟨k + 1, hk⟩ p.2)
      = u.ofLp (Function.update x ⟨k, hk0⟩ p.1) * v.ofLp (Function.update y ⟨0, hr0⟩ p.2) from
    fun p ↦ by rw [cutJoin_update_left ⟨k, by omega⟩ hk0, cutJoin_update_right ⟨k + 1, hk⟩ hik1,
      hidx, cutProductState_ofLp_cutJoin hi]]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_eq_single (x ⟨k, hk0⟩)
    (fun bL _ hbL ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hbL])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Sharp universal crossing bound: any linear-array gate increases `cutSchmidtRank i` ($i \le n$)
by at most a factor of $4$. -/
theorem cutSchmidtRank_applyLinearGate_le_four_mul {n i : ℕ} (hi : i ≤ n) (g : LinearArrayGate n)
    (ψ : QubitSpace n) : cutSchmidtRank i (applyLinearGate g ψ) ≤ 4 * cutSchmidtRank i ψ := by
  by_cases hcross : gateCrossesCut i g = false
  · rw [cutSchmidtRank_applyLinearGate_eq_of_not_cross hi hcross]; omega
  · cases g with | singleQubit _ _ => simp [gateCrossesCut] at hcross | adjTwoQubit k hk U =>
      refine cutSchmidtRank_linearMap_le_mul hi _ (fun u v ↦ ?_) ψ
      rw [cutSchmidtRank, cutAmplitudeMatrix_adjTwoQubit_cross hi hk
        (of_decide_eq_true (Bool.eq_true_of_not_eq_false hcross)) U u v]
      exact (matrix_rank_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ 1) fun _ _ ↦ Matrix.rank_vecMulVec_le _ _).trans
          (by simp))

/-- Normalized $4$-qubit counterexample: $\mathrm{SWAP}_{1, 2}$ on $|\Phi^+\rangle_{0, 1} \otimes
|\Phi^+\rangle_{2, 3}$ increases `cutSchmidtRank 2` from $1$ to $4$. -/
theorem exists_linearArrayGate_cutSchmidtRank_eq_four :
    ∃ (g : LinearArrayGate 4) (ψ : QubitSpace 4), IsNormalizedState ψ ∧
      gateCrossesCut 2 g = true ∧ cutSchmidtRank 2 ψ = 1 ∧
      cutSchmidtRank 2 (applyLinearGate g ψ) = 4 := by
  let swapMat : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    Matrix.of fun p q ↦ if p = q.swap then 1 else 0
  have hswapU : swapMat ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext p r; rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    rcases p with ⟨_ | _, _ | _⟩ <;> rcases r with ⟨_ | _, _ | _⟩ <;> simp [swapMat]
  let g : LinearArrayGate 4 := .adjTwoQubit 1 (by omega) ⟨swapMat, hswapU⟩
  let uB : QubitSpace 2 := WithLp.toLp 2 fun u : Fin 2 → Bool ↦ if u 0 = u 1 then (2 : ℂ)⁻¹ else 0
  let vB : QubitSpace 2 := WithLp.toLp 2 fun v : Fin 2 → Bool ↦ if v 0 = v 1 then 1 else 0
  let ψ : QubitSpace 4 := cutProductState 2 uB vB; have hψ_eval (x : Fin 4 → Bool) :
      ψ.ofLp x = if x 0 = x 1 ∧ x 2 = x 3 then (2 : ℂ)⁻¹ else 0 := by
    change (if x 0 = x 1 then (2 : ℂ)⁻¹ else 0) * (if x 2 = x 3 then 1 else 0) = _
    by_cases h01 : x 0 = x 1 <;> by_cases h23 : x 2 = x 3 <;> simp [h01, h23]
  have hnorm : IsNormalizedState ψ := by
    rw [isNormalizedState_iff]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    let S := Finset.univ.filter fun x : Fin 4 → Bool ↦ x 0 = x 1 ∧ x 2 = x 3
    have hcard : S.card = 4 := by decide
    rw [one_pow, EuclideanSpace.norm_sq_eq]; simp_rw [show ∀ x : Fin 4 → Bool, ‖ψ.ofLp x‖ ^ 2 =
      if x 0 = x 1 ∧ x 2 = x 3 then (4 : ℝ)⁻¹ else 0 from fun x ↦ by
        rw [hψ_eval x]; split_ifs <;> norm_num]
    rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  have hamp4 : cutAmplitudeMatrix 2 (applyLinearGate g ψ) =
      (2 : ℂ)⁻¹ • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := by
    ext u v; simp only [cutAmplitudeMatrix, Matrix.of_apply, applyLinearGate,
      linearGateToCircuitGate, evalCircuitGate, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      g, Matrix.smul_apply, smul_eq_mul]
    rw [show cutJoinBitstring (n := 4) 2 u v ⟨1, by omega⟩ = u 1 from rfl,
      show cutJoinBitstring (n := 4) 2 u v ⟨2, by omega⟩ = v 0 from rfl,
      Finset.sum_eq_single (v 0, u 1) (fun q _ hq ↦ by
        simp [swapMat, show (u 1, v 0) ≠ q.swap from fun h ↦
          hq (by cases q; exact Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      show swapMat (u 1, v 0) (v 0, u 1) = 1 by simp [swapMat], one_mul, hψ_eval]
    let w := Function.update (Function.update (cutJoinBitstring (n := 4) 2 u v) 1 (v 0)) 2 (u 1)
    have hw : (w 0 = w 1 ∧ w 2 = w 3) ↔ u = v :=
      ⟨fun ⟨e0, e1⟩ ↦ funext fun a ↦ by fin_cases a <;> assumption,
       fun h ↦ ⟨congrFun h 0, congrFun h 1⟩⟩
    change (if w 0 = w 1 ∧ w 2 = w 3 then (2 : ℂ)⁻¹ else 0) = _
    by_cases heq : u = v
    · subst heq; simp [hw]
    · simp [hw, heq, Matrix.one_apply_ne heq]
  have hsr4 : cutSchmidtRank 2 (applyLinearGate g ψ) = 4 := by
    rw [cutSchmidtRank, hamp4,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
      Matrix.rank_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
  have hle1 : cutSchmidtRank 2 ψ ≤ 1 := by
    rw [cutSchmidtRank, cutAmplitudeMatrix_cutProductState (by omega)]
    exact Matrix.rank_vecMulVec_le _ _
  have := cutSchmidtRank_applyLinearGate_le_four_mul (i := 2) (by omega) g ψ
  exact ⟨g, ψ, hnorm, rfl, by omega, hsr4⟩
private lemma cutSchmidtRank_controlledSingleWire_le_two_mul {n i : ℕ} (hi : i ≤ n)
    (ctrl targ : Fin n) (c0 c1 : Bool → ℂ) (T : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hT : ∀ (φ : QubitSpace n) (x : Fin n → Bool), (T φ).ofLp x =
      if x ctrl then c0 (x targ) * φ.ofLp x + c1 (x targ) * φ.ofLp (bitFlip targ x) else φ.ofLp x)
    (ψ : QubitSpace n) : cutSchmidtRank i (T ψ) ≤ 2 * cutSchmidtRank i ψ := by
  let P (bval : Bool) : Matrix Bool Bool ℂ := Matrix.diagonal fun a ↦ if a = bval then 1 else 0
  let L : Matrix Bool Bool ℂ := Matrix.of fun a d ↦ if d = a then c0 a else c1 a
  have hP (bval : Bool) (φ : QubitSpace n) (x : Fin n → Bool) :
      (singleWireMap ctrl (P bval) φ).ofLp x = if x ctrl = bval then φ.ofLp x else 0 := by
    simp only [singleWireMap, P, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    rw [Finset.sum_eq_single (x ctrl) (fun d _ hd ↦ by simp [Matrix.diagonal_apply_ne _ hd.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Matrix.diagonal_apply_eq, Function.update_eq_self]; split_ifs <;> ring
  have hL (φ : QubitSpace n) (x : Fin n → Bool) : (singleWireMap targ L φ).ofLp x =
      c0 (x targ) * φ.ofLp x + c1 (x targ) * φ.ofLp (bitFlip targ x) := by
    have hbf : bitFlip targ x = Function.update x targ (!(x targ)) := by
      ext m; by_cases hm : m = targ <;> simp [hm, bitFlip_eval]
    have hid : Function.update x targ (x targ) = x := Function.update_eq_self targ x
    simp only [singleWireMap, L, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      Matrix.of_apply, Fintype.sum_bool, hbf]
    cases hx : x targ <;> · rw [hx] at hid; simp [hid, add_comm]
  have hT_eq (φ : QubitSpace n) : T φ = singleWireMap ctrl (P false) φ +
      singleWireMap ctrl (P true) (singleWireMap targ L φ) := by
    ext x; rw [hT, PiLp.add_apply, hP, hP, hL]; cases x ctrl <;> simp
  refine cutSchmidtRank_linearMap_le_mul hi T (fun a b ↦ ?_) ψ
  obtain ⟨u₀, v₀, h0⟩ := exists_cutProductState_singleWireMap hi ctrl (P false) a b
  obtain ⟨uL, vL, h1⟩ := exists_cutProductState_singleWireMap hi targ L a b
  obtain ⟨u₁, v₁, h2⟩ := exists_cutProductState_singleWireMap hi ctrl (P true) uL vL
  exact (cutSchmidtRank_le_iff_exists_sum_cutProductState hi _).mpr
    ⟨![u₀, u₁], ![v₀, v₁], by simp [Fin.sum_univ_two, hT_eq, h0, h1, h2]⟩

/-- Controlled-$X$ (`cnotOp`) across cut $i \le n$ increases `cutSchmidtRank i` by at most $2$. -/
theorem cutSchmidtRank_cnotOp_le_two_mul {n i : ℕ} (hi : i ≤ n) (ctrl targ : Fin n)
    (ψ : QubitSpace n) : cutSchmidtRank i (cnotOp ctrl targ ψ) ≤ 2 * cutSchmidtRank i ψ :=
  cutSchmidtRank_controlledSingleWire_le_two_mul hi ctrl targ (fun _ ↦ 0) (fun _ ↦ 1)
    (cnotOp ctrl targ) (fun φ x ↦ by cases h : x ctrl <;> simp [cnotOp_apply, h]) ψ

/-- Controlled-$R_Y$ (`cryOp`) across cut $i \le n$ increases `cutSchmidtRank i` by at most $2$. -/
theorem cutSchmidtRank_cryOp_le_two_mul {n i : ℕ} (hi : i ≤ n) (ctrl targ : Fin n) (θ : ℝ)
    (ψ : QubitSpace n) : cutSchmidtRank i (cryOp ctrl targ θ ψ) ≤ 2 * cutSchmidtRank i ψ :=
  cutSchmidtRank_controlledSingleWire_le_two_mul hi ctrl targ
    (fun _ ↦ (Real.cos (θ / 2) : ℂ)) (fun b ↦ -(Real.sin (θ / 2) : ℂ) * (bitSpin b : ℂ))
    (cryOp ctrl targ θ) (fun φ x ↦ by simp only [cryOp_apply]; split_ifs <;> ring) ψ

/-- Any linear-array gate on $u_L \otimes |0\dots 0\rangle_R$ across cut $i \le n$ yields
`cutSchmidtRank i` at most $2$. -/
theorem cutSchmidtRank_applyLinearGate_cutProductState_ket_false_le_two {n i : ℕ} (hi : i ≤ n)
    (g : LinearArrayGate n) (u : QubitSpace i) : cutSchmidtRank i
      (applyLinearGate g (cutProductState i u (ket (fun _ : Fin (n - i) ↦ false)))) ≤ 2 := by
  by_cases hcross : gateCrossesCut i g = false
  · rw [cutSchmidtRank_applyLinearGate_eq_of_not_cross hi hcross, cutSchmidtRank,
      cutAmplitudeMatrix_cutProductState hi]; exact (Matrix.rank_vecMulVec_le _ _).trans (by omega)
  · cases g with | singleQubit _ _ => simp [gateCrossesCut] at hcross | adjTwoQubit k hk U =>
      have hki : k + 1 = i := of_decide_eq_true (Bool.eq_true_of_not_eq_false hcross)
      have hr0 : 0 < n - i := by omega
      let M := cutAmplitudeMatrix i
        (applyLinearGate (.adjTwoQubit k hk U) (cutProductState i u (ket (fun _ ↦ false))))
      let s : Finset (Fin (n - i) → Bool) := {fun _ ↦ false, oneHotBitstring ⟨0, hr0⟩}
      have hsupp : Function.support Mᵀ.row ⊆ s := fun y hy ↦ by
        by_contra hys; simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          not_or] at hys; apply hy; ext x; simp only [M, Matrix.row_apply, Matrix.transpose_apply,
          cutAmplitudeMatrix_adjTwoQubit_cross hi hk hki U u (ket (fun _ ↦ false)),
          Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.zero_apply]
        refine Finset.sum_eq_zero fun q _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ ↦ ?_)
        have hne : Function.update y ⟨0, hr0⟩ b ≠ fun _ ↦ false := fun hall ↦ by
          have hrest (r : Fin (n - i)) (hr : r ≠ ⟨0, hr0⟩) : y r = false := by
            simpa [hr] using congrFun hall r
          cases hy0 : y ⟨0, hr0⟩
          · exact hys.1 (funext fun r ↦ if hr : r = ⟨0, hr0⟩ then hr ▸ hy0 else hrest r hr)
          · exact hys.2 (funext fun r ↦ by by_cases hr : r = ⟨0, hr0⟩ <;> simp_all)
        simp [ket_apply, hne]
      exact (Matrix.rank_transpose M).symm.le.trans
        ((Matrix.rank_le_card_of_support_subset Mᵀ s hsupp).trans Finset.card_le_two)
private def crossedCuts {n : ℕ} : List (LinearArrayGate n) → List ℕ
  | [] => [] | .singleQubit _ _ :: gs => crossedCuts gs
  | .adjTwoQubit k _ _ :: gs => (k + 1) :: crossedCuts gs

/-- Linear-array gate-count lower bound: preparing $|W_n\rangle$ from $|0\rangle^{\otimes n}$
requires at least $n - 1$ two-qubit gates. -/
theorem linearCircuit_twoQubitGateCount_ge_pred_of_prepares_wState {n : ℕ}
    (C : List (LinearArrayGate n)) (hprep : evalLinearCircuit C (ket (fun _ ↦ false)) = wState n) :
    n - 1 ≤ twoQubitGateCount C := by
  by_cases hn : n ≤ 1
  · omega
  · have hlen (gs : List (LinearArrayGate n)) : (crossedCuts gs).length = twoQubitGateCount gs := by
      induction gs with
      | nil => rfl
      | cons g tl ih => cases g <;> simp [crossedCuts, twoQubitGateCount, ih, Nat.add_comm]
    have hmem (i : ℕ) (gs : List (LinearArrayGate n)) :
        (∃ g ∈ gs, gateCrossesCut i g = true) → i ∈ crossedCuts gs := by
      induction gs with | nil => rintro ⟨_, ⟨⟩, _⟩ | cons g tl ih =>
        rintro ⟨g', hg', hgt⟩; rcases List.mem_cons.mp hg' with rfl | htl
        · cases g' with
          | singleQubit _ _ => simp [gateCrossesCut] at hgt
          | adjTwoQubit k _ _ => exact List.mem_cons.mpr (Or.inl (of_decide_eq_true hgt).symm)
        · cases g <;> simp [crossedCuts, ih ⟨g', htl, hgt⟩]
    have hsub : Finset.Ico 1 n ⊆ (crossedCuts C).toFinset := fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; refine List.mem_toFinset.mpr (hmem i C ?_); by_contra hno
      have h1 := cutSchmidtRank_evalLinearCircuit_eq_one_of_forall_not_cross hi.2.le C
        (fun g hg ↦ Bool.eq_false_iff.mpr fun ht ↦ hno ⟨g, hg, ht⟩)
      rw [hprep, cutSchmidtRank_wState hi.1 hi.2] at h1; omega
    exact (Nat.card_Ico 1 n).symm.le.trans
      ((Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (hlen C).le))

/-- Single-qubit Pauli-$X$ bundled in `Matrix.unitaryGroup Bool ℂ`. -/
def boolPauliXUnitary : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun a b ↦ if a = !b then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext a b; rw [Matrix.mul_apply, Fintype.sum_bool]; cases a <;> cases b <;> simp⟩

/-- Single-qubit phase power $S^m = \mathrm{diag}(1, i^m)$ in `Matrix.unitaryGroup Bool ℂ`. -/
def boolPhasePowUnitary (m : ℕ) : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.diagonal fun a : Bool ↦ if a then Complex.I ^ m else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext a; cases a <;> simp [← mul_pow]⟩

/-- Local $4 \times 4$ excitation-preserving rotation in `Matrix.unitaryGroup (Bool × Bool) ℂ`. -/
noncomputable def xyLocalUnitary (φ : ℝ) : Matrix.unitaryGroup (Bool × Bool) ℂ :=
  ⟨Matrix.of fun p q ↦ if p.1 = p.2 then (if p = q then 1 else 0)
      else if q = p then (Real.cos φ : ℂ)
      else if q = (!p.1, !p.2) then -Complex.I * (Real.sin φ : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    set c : ℂ := (Real.cos φ : ℂ); set s : ℂ := (Real.sin φ : ℂ)
    have hc : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
    have hs : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
    have htr : c ^ 2 + s ^ 2 = 1 := by
      change (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1
      exact_mod_cast Real.cos_sq_add_sin_sq φ
    ext p r; rw [Matrix.mul_apply]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rcases p with ⟨_ | _, _ | _⟩ <;> rcases r with ⟨_ | _, _ | _⟩ <;>
      simp only [Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
        Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, and_self, and_false,
        false_and, ↓reduceIte, star_one, star_zero, star_mul', star_neg, Complex.star_def,
        Complex.conj_I, hc, hs]
    all_goals first | linear_combination | linear_combination htr - s ^ 2 * Complex.I_sq⟩
private lemma applyLinearGate_boolPauliXUnitary {n : ℕ} (j : Fin n) (ψ : QubitSpace n) :
    applyLinearGate (.singleQubit j boolPauliXUnitary) ψ = pauliXOp j ψ := by
  ext x; simp only [applyLinearGate, linearGateToCircuitGate, evalCircuitGate, boolPauliXUnitary,
    LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.of_apply, pauliXOp_apply,
    Fintype.sum_bool]
  rw [show bitFlip j x = Function.update x j (!(x j)) by
    ext m; by_cases hm : m = j <;> simp [hm, bitFlip_eval]]; cases x j <;> simp
private lemma applyLinearGate_xyLocalUnitary {n k : ℕ} (hk : k + 1 < n) (φ : ℝ)
    (ψ : QubitSpace n) : applyLinearGate (.adjTwoQubit k hk (xyLocalUnitary φ)) ψ =
      xyPairRotOp ⟨k, by omega⟩ ⟨k + 1, hk⟩ φ ψ := by
  let j₀ : Fin n := ⟨k, by omega⟩; let j₁ : Fin n := ⟨k + 1, hk⟩
  have hjk : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  ext x; change (∑ p : Bool × Bool, (xyLocalUnitary φ).1 (x j₀, x j₁) p *
      ψ.ofLp (Function.update (Function.update x j₀ p.1) j₁ p.2)) = _
  rw [xyPairRotOp_apply hjk]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hid : Function.update (Function.update x j₀ (x j₀)) j₁ (x j₁) = x := by simp
  have hfl : Function.update (Function.update x j₀ (!(x j₀))) j₁ (!(x j₁)) =
      bitFlip j₁ (bitFlip j₀ x) := by
    ext m; by_cases hm1 : m = j₁ <;> by_cases hm0 : m = j₀ <;> simp_all [bitFlip_eval, hjk.symm]
  cases hx0 : x j₀ <;> cases hx1 : x j₁ <;> rw [hx0, hx1] at hid hfl
  all_goals first | (simp [xyLocalUnitary, hid]; done) |
    (simp only [Bool.not_false, Bool.not_true] at hfl; simp only [xyLocalUnitary, Matrix.of_apply,
      Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Prod.mk.injEq,
      and_self, and_false, false_and, ↓reduceIte, zero_mul, add_zero, zero_add, hid, hfl,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring)

/-- Cascade of $m$ nearest-neighbor $U_M^{(k, k+1)}(\phi_k)$ gates on `LinearArrayGate n`. -/
noncomputable def xyCascadeGates (n : ℕ) : ℕ → List (LinearArrayGate n)
  | 0 => [] | m + 1 => xyCascadeGates n m ++
      if hm : m + 1 < n then [.adjTwoQubit m hm (xyLocalUnitary (wBlockAngle n m))] else []

/-- Single-qubit $S^j$ phase-correction gate list across wires $0, \dots, n - 1$. -/
def phaseGateList (n : ℕ) : List (LinearArrayGate n) :=
  (List.finRange n).map fun j ↦ .singleQubit j (boolPhasePowUnitary j.1)

/-- Optimal ancilla-free linear-array circuit preparing $|W_n\rangle$ with $n - 1$ rotations. -/
noncomputable def wStateLinearCircuit (n : ℕ) : List (LinearArrayGate n) := if hn : 1 ≤ n then
    [.singleQubit ⟨0, hn⟩ boolPauliXUnitary] ++ xyCascadeGates n (n - 1) ++ phaseGateList n else []
private lemma evalLinearCircuit_phaseGateList (n : ℕ) (ψ : QubitSpace n) :
    evalLinearCircuit (phaseGateList n) ψ = sitePhaseCorrectionOp n ψ := by
  have hlist (L : List (Fin n)) (φ : QubitSpace n) :
      evalLinearCircuit (L.map fun j ↦ LinearArrayGate.singleQubit j (boolPhasePowUnitary j.1)) φ =
        WithLp.toLp 2 fun x ↦
          (L.map fun j : Fin n ↦ if x j then Complex.I ^ j.1 else 1).prod * φ.ofLp x := by
    induction L generalizing φ with | nil => ext x; simp | cons j js ih =>
      simp only [List.map_cons, evalLinearCircuit_cons, ih]; ext x
      have happ : (applyLinearGate (.singleQubit j (boolPhasePowUnitary j.1)) φ).ofLp x =
          (if x j then Complex.I ^ j.1 else 1) * φ.ofLp x := by
        simp only [applyLinearGate, linearGateToCircuitGate, evalCircuitGate, boolPhasePowUnitary,
          LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
        rw [Finset.sum_eq_single (x j) (fun b _ hb ↦ by simp [Matrix.diagonal_apply_ne _ hb.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      dsimp only [WithLp.ofLp_toLp]; rw [happ, List.prod_cons]; ring
  rw [phaseGateList, hlist]; ext x; rfl
private lemma evalLinearCircuit_wStateLinearCircuit {n : ℕ} (hn : 1 ≤ n) :
    evalLinearCircuit (wStateLinearCircuit n) (ket (fun _ ↦ false)) = wState n := by
  have hcasc_eval (m : ℕ) (φ : QubitSpace n) : evalLinearCircuit (xyCascadeGates n m) φ =
      cascadeLinearOp n (fun k hk ↦ xyPairRotOp ⟨k, by omega⟩ ⟨k + 1, hk⟩ (wBlockAngle n k))
        m φ := by
    induction m generalizing φ with | zero => rfl | succ m ih =>
      simp only [xyCascadeGates, evalLinearCircuit_append, ih, cascadeLinearOp_succ]
      split_ifs with hm
      · simp [applyLinearGate_xyLocalUnitary hm]
      · rfl
  rw [← oneHotBlockPrepareXYPhased_eq_wState hn]
  simp [wStateLinearCircuit, oneHotBlockPrepareXYPhased_def, oneHotBlockPrepareXYPhasedOp_apply,
    oneHotBlockPrepareXYOp_def, hn, hcasc_eval, applyLinearGate_boolPauliXUnitary,
    evalLinearCircuit_phaseGateList]

/-- Gate-count optimality on a linear array: for every $n \ge 1$, `wStateLinearCircuit n` prepares
$|W_n\rangle$ using $n - 1$ two-qubit rotations, achieving the minimum two-qubit gate count. -/
theorem exists_linearCircuit_prepares_wState_and_min_twoQubitGates {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : List (LinearArrayGate n), evalLinearCircuit C (ket (fun _ ↦ false)) = wState n ∧
      twoQubitGateCount C = n - 1 ∧ ∀ C' : List (LinearArrayGate n),
        evalLinearCircuit C' (ket (fun _ ↦ false)) = wState n →
          twoQubitGateCount C ≤ twoQubitGateCount C' := by
  have hcasc_cnt (m : ℕ) (hm : m ≤ n - 1) : twoQubitGateCount (xyCascadeGates n m) = m := by
    induction m with | zero => rfl | succ m ih =>
      simp [xyCascadeGates, show m + 1 < n by omega, twoQubitGateCount, ih (by omega)]
  have hphase_cnt : twoQubitGateCount (phaseGateList n) = 0 := by
    unfold phaseGateList; generalize List.finRange n = L
    induction L with | nil => rfl | cons _ _ ih => simp [twoQubitGateCount, ih]
  have hcnt : twoQubitGateCount (wStateLinearCircuit n) = n - 1 := by
    simp [wStateLinearCircuit, hn, twoQubitGateCount, hcasc_cnt (n - 1) le_rfl, hphase_cnt]
  exact ⟨wStateLinearCircuit n, evalLinearCircuit_wStateLinearCircuit hn, hcnt,
    fun C' hC' ↦ hcnt ▸ linearCircuit_twoQubitGateCount_ge_pred_of_prepares_wState C' hC'⟩
end LinearArrayOptimality

/-! ### 3. Block-parallel layered circuits and $m$-independent fixed circuit depth -/
section ParallelFixedDepth

/-- Active wire support of `g : CircuitGate N`. -/
def gateSupport {N : ℕ} : CircuitGate N → Finset (Fin N)
  | .oneQubit w _ => {w} | .twoQubit w₁ w₂ _ _ => {w₁, w₂}

/-- A gate list `L` forms a valid parallel clock layer iff gates have pairwise disjoint supports. -/
def IsParallelLayer {N : ℕ} (L : List (CircuitGate N)) : Prop :=
  L.Pairwise fun g₁ g₂ ↦ Disjoint (gateSupport g₁) (gateSupport g₂)

/-- A layered circuit `ℒ` is parallel-scheduled iff every layer satisfies `IsParallelLayer`. -/
def IsParallelLayeredCircuit {N : ℕ} (ℒ : List (List (CircuitGate N))) : Prop :=
  ∀ L ∈ ℒ, IsParallelLayer L

/-- Circuit depth $\mathcal{D}(\mathcal{L})$ of a parallel-layered circuit. -/
def parallelCircuitDepth {N : ℕ} (ℒ : List (List (CircuitGate N))) : ℕ := ℒ.length

/-- Sequential evaluation of the gates inside a single parallel layer. -/
noncomputable def evalCircuitLayer {N : ℕ} (L : List (CircuitGate N)) (ψ : QubitSpace N) :
    QubitSpace N := L.foldl (fun φ g ↦ evalCircuitGate g φ) ψ

/-- Sequential evaluation of a layered circuit from first layer to last layer. -/
noncomputable def evalLayeredCircuit {N : ℕ} (ℒ : List (List (CircuitGate N)))
    (ψ : QubitSpace N) : QubitSpace N := ℒ.foldl (fun φ L ↦ evalCircuitLayer L φ) ψ

/-- Embedding of `g : CircuitGate n` onto block `b : Fin m` via `blockWireEquiv m n`. -/
def liftGateToBlock {m n : ℕ} (b : Fin m) : CircuitGate n → CircuitGate (m * n)
  | .oneQubit j U => .oneQubit (blockWireEquiv m n (b, j)) U
  | .twoQubit j₁ j₂ hne U => .twoQubit (blockWireEquiv m n (b, j₁)) (blockWireEquiv m n (b, j₂))
      (fun h ↦ hne (Prod.mk.inj ((blockWireEquiv m n).injective h)).2) U
private lemma mem_gateSupport_liftGateToBlock {m n : ℕ} (b : Fin m) (g : CircuitGate n)
    (w : Fin (m * n)) :
    w ∈ gateSupport (liftGateToBlock b g) ↔ ∃ j ∈ gateSupport g, blockWireEquiv m n (b, j) = w := by
  cases g with
  | oneQubit j _ => simp only [liftGateToBlock, gateSupport, Finset.mem_singleton]
                    exact ⟨fun h ↦ ⟨j, rfl, h.symm⟩, fun ⟨_, hj, hw⟩ ↦ hj ▸ hw.symm⟩
  | twoQubit j₁ j₂ _ _ =>
    simp only [liftGateToBlock, gateSupport, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (rfl | rfl) <;> [exact ⟨j₁, Or.inl rfl, rfl⟩; exact ⟨j₂, Or.inr rfl, rfl⟩],
      by rintro ⟨_, rfl | rfl, hw⟩ <;> [exact Or.inl hw.symm; exact Or.inr hw.symm]⟩
private lemma evalCircuitGate_liftGateToBlock {m n : ℕ} (b : Fin m) (g : CircuitGate n) :
    evalCircuitGate (liftGateToBlock b g) = liftBlockOp b (evalCircuitGate g) := by
  have hrep1 (x : Fin (m * n) → Bool) (j : Fin n) (a : Bool) :
      blockReplaceBitstring b x (Function.update (blockSlice b x) j a) =
        Function.update x (blockWireEquiv m n (b, j)) a := by
    ext w; obtain ⟨⟨b', j'⟩, rfl⟩ := (blockWireEquiv m n).surjective w
    by_cases hb' : b' = b <;> by_cases hj' : j' = j <;>
      simp [blockReplaceBitstring_apply, blockSlice_apply, hb', hj',
        (blockWireEquiv m n).injective.eq_iff]
  have hs_rep (x : Fin (m * n) → Bool) (y : Fin n → Bool) :
      blockSlice b (blockReplaceBitstring b x y) = y := by
    ext j; simp [blockSlice_apply, blockReplaceBitstring_apply]
  have hr_rep (x : Fin (m * n) → Bool) (y z : Fin n → Bool) :
      blockReplaceBitstring b (blockReplaceBitstring b x y) z = blockReplaceBitstring b x z := by
    ext w; simp only [blockReplaceBitstring_apply]; split_ifs <;> rfl
  cases g with
  | oneQubit j U =>
    ext Ψ x; change (∑ a : Bool, U.1 (x (blockWireEquiv m n (b, j))) a *
        Ψ.ofLp (Function.update x (blockWireEquiv m n (b, j)) a)) = ∑ a : Bool,
      U.1 (blockSlice b x j) a *
        Ψ.ofLp (blockReplaceBitstring b x (Function.update (blockSlice b x) j a))
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hrep1]; rfl
  | twoQubit j₁ j₂ hne U =>
    ext Ψ x; change (∑ p : Bool × Bool,
        U.1 (x (blockWireEquiv m n (b, j₁)), x (blockWireEquiv m n (b, j₂))) p *
          Ψ.ofLp (Function.update (Function.update x (blockWireEquiv m n (b, j₁)) p.1)
            (blockWireEquiv m n (b, j₂)) p.2)) = ∑ p : Bool × Bool,
      U.1 (blockSlice b x j₁, blockSlice b x j₂) p * Ψ.ofLp (blockReplaceBitstring b x
        (Function.update (Function.update (blockSlice b x) j₁ p.1) j₂ p.2))
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [← hrep1 x j₁ p.1, ← hrep1 _ j₂ p.2, hs_rep, hr_rep]; rfl

/-- Parallel replication of a single-block layer `L` across all $m$ disjoint $n$-qubit blocks. -/
def replicateLayerParallel (m : ℕ) {n : ℕ} (L : List (CircuitGate n)) :
    List (CircuitGate (m * n)) := (List.finRange m).flatMap fun b ↦ L.map (liftGateToBlock b)

/-- Parallel replication of a single-block layered circuit `ℒ` across all $m$ disjoint blocks. -/
def replicateBlocksParallel (m : ℕ) {n : ℕ} (ℒ : List (List (CircuitGate n))) :
    List (List (CircuitGate (m * n))) := ℒ.map (replicateLayerParallel m)

/-- Replicating a valid single-block parallel layer across $m$ blocks preserves disjointness. -/
theorem isParallelLayer_replicateLayerParallel (m : ℕ) {n : ℕ} {L : List (CircuitGate n)}
    (hL : IsParallelLayer L) : IsParallelLayer (replicateLayerParallel m L) := by
  have hdisj {b₁ b₂ : Fin m} {g₁ g₂ : CircuitGate n}
      (h : b₁ ≠ b₂ ∨ Disjoint (gateSupport g₁) (gateSupport g₂)) :
      Disjoint (gateSupport (liftGateToBlock b₁ g₁)) (gateSupport (liftGateToBlock b₂ g₂)) := by
    refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
    obtain ⟨j₁, hj₁, rfl⟩ := (mem_gateSupport_liftGateToBlock b₁ g₁ w).mp hw1
    obtain ⟨j₂, hj₂, heq⟩ := (mem_gateSupport_liftGateToBlock b₂ g₂ _).mp hw2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((blockWireEquiv m n).injective heq)
    exact h.elim (fun hne ↦ hne rfl) (fun hd ↦ Finset.disjoint_left.mp hd hj₁ hj₂)
  have haux (bs : List (Fin m)) (hbs : bs.Nodup) :
      IsParallelLayer (bs.flatMap fun b ↦ L.map (liftGateToBlock b)) := by
    induction bs with | nil => simp [IsParallelLayer] | cons b bs ih =>
      rw [List.nodup_cons] at hbs; rw [List.flatMap_cons, IsParallelLayer, List.pairwise_append]
      refine ⟨List.pairwise_map.mpr (hL.imp fun hd ↦ hdisj (Or.inr hd)), ih hbs.2, ?_⟩
      intro _ hg₁ _ hg₂; obtain ⟨g₁, _, rfl⟩ := List.mem_map.mp hg₁
      obtain ⟨b', hb', hg₂⟩ := List.mem_flatMap.mp hg₂
      obtain ⟨g₂, _, rfl⟩ := List.mem_map.mp hg₂; exact hdisj (Or.inl fun h ↦ hbs.1 (h ▸ hb'))
  exact haux (List.finRange m) (List.nodup_finRange m)

/-- Replicating a single-block parallel-layered circuit across $m$ blocks preserves validity. -/
theorem isParallelLayeredCircuit_replicateBlocksParallel (m : ℕ) {n : ℕ}
    {ℒ : List (List (CircuitGate n))} (hℒ : IsParallelLayeredCircuit ℒ) :
    IsParallelLayeredCircuit (replicateBlocksParallel m ℒ) := by
  intro L' hL'; obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hL'
  exact isParallelLayer_replicateLayerParallel m (hℒ L hL)

/-- Under parallel execution across $m$ disjoint blocks, circuit depth equals single-block depth. -/
@[simp] theorem parallelCircuitDepth_replicateBlocksParallel (m : ℕ) {n : ℕ}
    (ℒ : List (List (CircuitGate n))) :
    parallelCircuitDepth (replicateBlocksParallel m ℒ) = parallelCircuitDepth ℒ := List.length_map _

/-- Parallel replication across $m$ blocks evaluates blockwise on `multiBlockTensorState`. -/
theorem evalLayeredCircuit_replicateBlocksParallel_multiBlockTensorState (m : ℕ) {n : ℕ}
    (ℒ : List (List (CircuitGate n))) (ψ : Fin m → QubitSpace n) :
    evalLayeredCircuit (replicateBlocksParallel m ℒ) (multiBlockTensorState ψ) =
      multiBlockTensorState (fun b ↦ evalLayeredCircuit ℒ (ψ b)) := by
  have hbl (b : Fin m) (L : List (CircuitGate n)) (φ : Fin m → QubitSpace n) :
      evalCircuitLayer (L.map (liftGateToBlock b)) (multiBlockTensorState φ) =
        multiBlockTensorState (Function.update φ b (evalCircuitLayer L (φ b))) := by
    induction L generalizing φ with | nil => simp [evalCircuitLayer] | cons g gs ih =>
      change evalCircuitLayer (gs.map (liftGateToBlock b))
        (evalCircuitGate (liftGateToBlock b g) (multiBlockTensorState φ)) = _
      rw [evalCircuitGate_liftGateToBlock, liftBlockOp_multiBlockTensorState, ih]
      simp only [Function.update_self, Function.update_idem]; rfl
  have hfold (L : List (CircuitGate n)) (bs : List (Fin m)) (hbs : bs.Nodup)
      (φ : Fin m → QubitSpace n) :
      evalCircuitLayer (bs.flatMap fun b ↦ L.map (liftGateToBlock b)) (multiBlockTensorState φ) =
        multiBlockTensorState (fun b ↦ if b ∈ bs then evalCircuitLayer L (φ b) else φ b) := by
    induction bs generalizing φ with | nil => simp [evalCircuitLayer] | cons b₀ bs ih =>
      rw [List.nodup_cons] at hbs; rw [List.flatMap_cons]
      have hap : evalCircuitLayer (L.map (liftGateToBlock b₀) ++
          bs.flatMap fun b ↦ L.map (liftGateToBlock b)) (multiBlockTensorState φ) =
        evalCircuitLayer (bs.flatMap fun b ↦ L.map (liftGateToBlock b))
          (evalCircuitLayer (L.map (liftGateToBlock b₀)) (multiBlockTensorState φ)) :=
        List.foldl_append
      rw [hap, hbl, ih hbs.2]; congr 1; ext b; by_cases hb0 : b = b₀ <;> simp_all
  induction ℒ generalizing ψ with | nil => rfl | cons L Ls ih =>
    change evalLayeredCircuit (replicateBlocksParallel m Ls)
        (evalCircuitLayer (replicateLayerParallel m L) (multiBlockTensorState ψ)) = _
    rw [show evalCircuitLayer (replicateLayerParallel m L) (multiBlockTensorState ψ) =
      multiBlockTensorState (fun b ↦ evalCircuitLayer L (ψ b)) by
        simpa [replicateLayerParallel, List.mem_finRange] using
          hfold L (List.finRange m) (List.nodup_finRange m) ψ, ih]; rfl

/-- Parallel single-block $S^j$ phase-correction layer on `Fin n`. -/
def phaseCircuitLayer (n : ℕ) : List (CircuitGate n) :=
  (List.finRange n).map fun j ↦ .oneQubit j (boolPhasePowUnitary j.1)

/-- Single-block parallel-layered $W_n$ state-preparation circuit. -/
noncomputable def wStateBlockLayeredCircuit (n : ℕ) : List (List (CircuitGate n)) :=
  if hn : 1 ≤ n then [[.oneQubit ⟨0, hn⟩ boolPauliXUnitary]] ++
      (xyCascadeGates n (n - 1)).map (fun g ↦ [linearGateToCircuitGate g]) ++ [phaseCircuitLayer n]
  else []

/-- Multi-block parallel-layered $W_n^{\otimes m}$ state-preparation circuit across $m$ blocks. -/
noncomputable def multiBlockPrepLayeredCircuit (m n : ℕ) : List (List (CircuitGate (m * n))) :=
  replicateBlocksParallel m (wStateBlockLayeredCircuit n)

/-- `wStateBlockLayeredCircuit n` is a valid parallel-layered circuit. -/
theorem isParallelLayeredCircuit_wStateBlockLayeredCircuit (n : ℕ) :
    IsParallelLayeredCircuit (wStateBlockLayeredCircuit n) := by
  by_cases hn : 1 ≤ n
  · intro L hL; simp only [wStateBlockLayeredCircuit, hn, ↓reduceDIte, List.mem_append,
      List.mem_singleton, List.mem_map] at hL; rcases hL with (rfl | ⟨g, _, rfl⟩) | rfl
    · simp [IsParallelLayer]
    · simp [IsParallelLayer]
    · rw [phaseCircuitLayer, IsParallelLayer, List.pairwise_map]
      exact (List.nodup_finRange n).imp fun hne ↦ by simp [gateSupport, hne]
  · simp [wStateBlockLayeredCircuit, hn, IsParallelLayeredCircuit]

/-- Multi-block CE-QAOA state preparation has $m$-independent parallel depth and prepares
`ceQaoaInitState m n` for $n \ge 1$. -/
theorem multiBlockPrepLayeredCircuit_fixed_depth (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IsParallelLayeredCircuit (multiBlockPrepLayeredCircuit m n) ∧
      parallelCircuitDepth (multiBlockPrepLayeredCircuit m n) =
        parallelCircuitDepth (wStateBlockLayeredCircuit n) ∧
      evalLayeredCircuit (multiBlockPrepLayeredCircuit m n) (ket (fun _ ↦ false)) =
        ceQaoaInitState m n := by
  refine ⟨isParallelLayeredCircuit_replicateBlocksParallel m
      (isParallelLayeredCircuit_wStateBlockLayeredCircuit n),
    parallelCircuitDepth_replicateBlocksParallel m _, ?_⟩
  have hlin (gs : List (LinearArrayGate n)) (φ : QubitSpace n) :
      evalLayeredCircuit (gs.map fun g ↦ [linearGateToCircuitGate g]) φ =
        evalLinearCircuit gs φ := by
    induction gs generalizing φ with | nil => rfl | cons g _ ih => exact ih (applyLinearGate g φ)
  have hph (φ : QubitSpace n) :
      evalCircuitLayer (phaseCircuitLayer n) φ = evalLinearCircuit (phaseGateList n) φ := by
    rw [phaseCircuitLayer, phaseGateList]; generalize List.finRange n = js
    induction js generalizing φ with | nil => rfl | cons _ _ ih => exact ih _
  have hblock : evalLayeredCircuit (wStateBlockLayeredCircuit n) (ket (fun _ ↦ false)) =
      wState n := by
    rw [show evalLayeredCircuit (wStateBlockLayeredCircuit n) (ket (fun _ ↦ false)) =
      evalCircuitLayer (phaseCircuitLayer n)
        (evalLayeredCircuit ((xyCascadeGates n (n - 1)).map fun g ↦ [linearGateToCircuitGate g])
          (applyLinearGate (.singleQubit ⟨0, hn⟩ boolPauliXUnitary) (ket (fun _ ↦ false)))) by
      simp [wStateBlockLayeredCircuit, hn, evalLayeredCircuit, evalCircuitLayer]; rfl, hlin, hph]
    simpa [wStateLinearCircuit, hn] using evalLinearCircuit_wStateLinearCircuit hn
  simp_rw [multiBlockPrepLayeredCircuit, ← multiBlockTensorState_ket_false,
    evalLayeredCircuit_replicateBlocksParallel_multiBlockTensorState, hblock,
    multiBlockTensorState_wState_eq_ceQaoaInitState]

/-- Single-block Trotterized XY-mixer layered circuit across all ordered pairs $0 \le j < k < n$. -/
noncomputable def blockXYMixerLayeredCircuit (n : ℕ) (β : ℝ) : List (List (CircuitGate n)) :=
  (List.finRange n).flatMap fun j ↦ (List.finRange n).filterMap fun k ↦
    if hjk : j < k then some [.twoQubit j k hjk.ne (xyLocalUnitary β)] else none

/-- Multi-block parallel-layered XY mixer circuit across $m$ disjoint $n$-qubit blocks. -/
noncomputable def multiBlockXYMixerLayeredCircuit (m n : ℕ) (β : ℝ) :
    List (List (CircuitGate (m * n))) := replicateBlocksParallel m (blockXYMixerLayeredCircuit n β)

/-- `blockXYMixerLayeredCircuit n β` is a valid parallel-layered circuit. -/
theorem isParallelLayeredCircuit_blockXYMixerLayeredCircuit (n : ℕ) (β : ℝ) :
    IsParallelLayeredCircuit (blockXYMixerLayeredCircuit n β) := by
  intro L hL; simp only [blockXYMixerLayeredCircuit, List.mem_flatMap, List.mem_filterMap] at hL
  obtain ⟨j, _, k, _, hk⟩ := hL; split_ifs at hk with hjk
  simp only [Option.some.injEq] at hk; subst hk; simp [IsParallelLayer]

/-- Multi-block XY mixer executes in parallel layers of $m$-independent fixed depth. -/
theorem multiBlockXYMixerLayeredCircuit_fixed_depth (m n : ℕ) (β : ℝ) (ψ : Fin m → QubitSpace n) :
    IsParallelLayeredCircuit (multiBlockXYMixerLayeredCircuit m n β) ∧
      parallelCircuitDepth (multiBlockXYMixerLayeredCircuit m n β) =
        parallelCircuitDepth (blockXYMixerLayeredCircuit n β) ∧
      evalLayeredCircuit (multiBlockXYMixerLayeredCircuit m n β) (multiBlockTensorState ψ) =
        multiBlockTensorState (fun b ↦ evalLayeredCircuit (blockXYMixerLayeredCircuit n β) (ψ b)) :=
  ⟨isParallelLayeredCircuit_replicateBlocksParallel m
      (isParallelLayeredCircuit_blockXYMixerLayeredCircuit n β),
    parallelCircuitDepth_replicateBlocksParallel m _,
    evalLayeredCircuit_replicateBlocksParallel_multiBlockTensorState m _ ψ⟩
end ParallelFixedDepth

end Papers.arxiv_2511_14296
