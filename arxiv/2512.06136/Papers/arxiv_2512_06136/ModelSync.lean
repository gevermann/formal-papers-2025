module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongzhang Li, M. Kanat Camlibel,
   "Data-driven Synchronization for Network Systems with Noiseless Data", arXiv:2512.06136 (v1),
   https://arxiv.org/abs/2512.06136. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06136.Defs
public import Papers.arxiv_2512_06136.NetworkDynamics

import PaperLib.Analysis.Matrix.RealSchur
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Modal Characterization of Network Synchronization

This module proves the modal Schur necessary and sufficient criterion for synchronization of
homogeneous discrete-time LTI network systems from Yongzhang Li and M. Kanat Camlibel,
*Data-driven Synchronization for Network Systems with Noiseless Data* (`arXiv:2512.06136v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.06136».isSynchronized_iff_forall_isSchurStable`: Proposition 3, proving
  `IsSynchronized A B C K ↔ ∀ r ∈ spectrum ℝ C \ {μ}, (A + r • (B * K)).IsSchurStable`
  on canonical `Matrix.IsSchurStable`.
- `Papers.«arxiv-2512.06136».exists_openLoopUnstable_synchronized_modal`: explicit two-agent
  open-loop-unstable synchronization witness over `completeGraphLaplacian 2`.

## Source correspondence

- Modal synchronization criterion (`ifacconf.tex`, Proposition 3, lines 183–235):
  `isSynchronized_iff_forall_isSchurStable`.

## Formalization notes

None.
-/

public section

open Filter Polynomial
open scoped Topology Matrix Kronecker

namespace Papers.arxiv_2512_06136

private lemma agentState_kronecker_one_mulVec {p q n : ℕ} (P : Matrix (Fin p) (Fin q) ℝ)
    (x : (Fin q × Fin n) → ℝ) (i : Fin p) :
    agentState ((P ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) i =
      ∑ j : Fin q, P i j • agentState x j := by
  ext r
  simp only [agentState_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]

/-! ### Modal Schur Criterion for Synchronization -/

private lemma blockTriangular_kronecker_upper {d n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.IsUpperTriangular) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A + U ⊗ₖ M).BlockTriangular Prod.fst := by
  intro ir js hlt
  change ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A + U ⊗ₖ M) ir js = 0
  have hne : ir.1 ≠ js.1 := ne_of_gt hlt
  simp [Matrix.one_apply_ne hne, hU hlt]

private lemma charpoly_kronecker_upper {d n : ℕ} (hn : 0 < n)
    (A M : Matrix (Fin n) (Fin n) ℝ) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U.IsUpperTriangular) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A + U ⊗ₖ M).charpoly =
      ∏ r : Fin d, (A + U r r • M).charpoly := by
  let N := (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A + U ⊗ₖ M
  have hbt : N.BlockTriangular Prod.fst := blockTriangular_kronecker_upper hU
  rw [hbt.charpoly]
  have himg : Finset.image Prod.fst (Finset.univ : Finset (Fin d × Fin n)) = Finset.univ := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨(r, ⟨0, hn⟩), rfl⟩
  rw [himg]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  let er : {js : Fin d × Fin n // js.1 = r} ≃ Fin n :=
    { toFun := fun x ↦ x.1.2
      invFun := fun s ↦ ⟨(r, s), rfl⟩
      left_inv := fun ⟨⟨j, s⟩, hj⟩ ↦ by subst hj; rfl
      right_inv := fun _ ↦ rfl }
  have hre : Matrix.reindex er er (N.toSquareBlock Prod.fst r) = A + U r r • M := by
    ext s t
    simp [er, N, Matrix.toSquareBlock_def]
  rw [← Matrix.charpoly_reindex er, hre]

private lemma isSchurStable_kronecker_upper_iff {d n : ℕ}
    (A M : Matrix (Fin n) (Fin n) ℝ) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U.IsUpperTriangular) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A + U ⊗ₖ M).IsSchurStable ↔
      ∀ r : Fin d, (A + U r r • M).IsSchurStable := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ _ ↦ Matrix.isSchurStable_of_isEmpty _,
      fun _ ↦ Matrix.isSchurStable_of_isEmpty _⟩
  · simp_rw [isSchurStable_iff_spectrum]
    have hchar := charpoly_kronecker_upper hn A M hU
    have hmem : ∀ z : ℂ,
        z ∈ spectrum ℂ
            (((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A + U ⊗ₖ M).map Complex.ofRealHom) ↔
          ∃ r : Fin d, z ∈ spectrum ℂ ((A + U r r • M).map Complex.ofRealHom) := by
      intro z
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hchar,
        Polynomial.map_prod, Polynomial.IsRoot.def, Polynomial.eval_prod,
        Finset.prod_eq_zero_iff]
      simp only [Finset.mem_univ, true_and, Matrix.mem_spectrum_iff_isRoot_charpoly,
        Matrix.charpoly_map, Polynomial.IsRoot.def]
    refine ⟨fun h r z hz ↦ h z ((hmem z).mpr ⟨r, hz⟩), fun h z hz ↦ ?_⟩
    obtain ⟨r, hr⟩ := (hmem z).mp hz
    exact h r z hr

/-- Necessary and sufficient spectral condition for synchronization: under
`IsInterconnectionTopology C μ`, the homogeneous network with dynamics
$I_p \otimes A + C \otimes (B K)$ is synchronized if and only if $A + r (B K)$ is Schur stable
for every eigenvalue $r \in \sigma(C) \setminus \{\mu\}$. -/
theorem isSynchronized_iff_forall_isSchurStable
    {p n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin p) ℝ} {K : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ}
    (hC : IsInterconnectionTopology C μ) :
    IsSynchronized A B C K ↔
      ∀ r ∈ spectrum ℝ C \ {μ}, (A + r • (B * K)).IsSchurStable := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hC.pos.ne'
  have hcount : C.charpoly.roots.count μ = 1 := by
    rw [Polynomial.count_roots, hC.rootMultiplicity_eq_one]
  have hμ_mem : μ ∈ C.charpoly.roots := Multiset.count_pos.mp (by omega)
  let rest : Multiset ℝ := C.charpoly.roots.erase μ
  have hcons_roots : μ ::ₘ rest = C.charpoly.roots := Multiset.cons_erase hμ_mem
  have hrest_card : rest.card = d := by
    have hc := congrArg Multiset.card hcons_roots
    rw [Multiset.card_cons, hC.card_roots_charpoly] at hc
    omega
  let L : List ℝ := μ :: rest.toList
  have hL_len : L.length = d + 1 := by simp [L, Multiset.length_toList, hrest_card]
  have hL_coe : (L : Multiset ℝ) = C.charpoly.roots := by
    change μ ::ₘ (rest.toList : Multiset ℝ) = C.charpoly.roots
    rw [Multiset.coe_toList, hcons_roots]
  obtain ⟨Q, hQ, hΛ_lead, hΛ_diag, -, -⟩ :=
    Matrix.exists_mem_orthogonalGroup_block_isUpperTriangular_of_list_le_roots C
      (L := L) hL_coe.le
  have hQ_right : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hQ_left : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  let Λ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Qᵀ * C * Q
  have hCQ : C * Q = Q * Λ := by
    calc C * Q = (Q * Qᵀ) * C * Q := by rw [hQ_right, Matrix.one_mul]
      _ = Q * Λ := by simp only [Λ, Matrix.mul_assoc]
  have hΛ_tri : Λ.IsUpperTriangular := fun i j hij ↦
    Matrix.isLeadingBlockUpperTriangular_iff.mp hΛ_lead i j (by omega) hij
  have hΛ00 : Λ 0 0 = μ := by simpa [Λ, L] using hΛ_diag 0 (by omega)
  let Λ_rest : Matrix (Fin d) (Fin d) ℝ := Λ.submatrix Fin.succ Fin.succ
  have hΛ_rest_tri : Λ_rest.IsUpperTriangular :=
    fun i j hij ↦ hΛ_tri (Fin.succ_lt_succ_iff.mpr hij)
  have hrest_diag_mem : ∀ r : Fin d, Λ_rest r r ∈ spectrum ℝ C \ {μ} := by
    intro r
    have hdiag_r : Λ_rest r r =
        rest.toList[r.1]'(by simp [Multiset.length_toList, hrest_card]) := by
      simpa [Λ_rest, Λ, L] using hΛ_diag r.succ (by simp [hL_len])
    have hmem_list : rest.toList[r.1]'(by simp [Multiset.length_toList, hrest_card]) ∈ rest := by
      rw [← Multiset.mem_toList]
      exact List.getElem_mem _
    rw [hdiag_r]
    exact (hC.mem_erase_roots_iff _).mp hmem_list
  have hspectrum_mem_diag : ∀ a ∈ spectrum ℝ C \ {μ}, ∃ r : Fin d, Λ_rest r r = a := by
    intro a ha
    have ha_rest : a ∈ rest.toList :=
      Multiset.mem_toList.mpr ((hC.mem_erase_roots_iff a).mpr ha)
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem ha_rest
    have hidx_d : idx < d := by simpa [Multiset.length_toList, hrest_card] using hidx_lt
    refine ⟨⟨idx, hidx_d⟩, ?_⟩
    have hval := hΛ_diag ⟨idx + 1, Nat.succ_lt_succ hidx_d⟩ (by simp [hL_len]; omega)
    simpa [Λ_rest, Λ, L] using hval
  -- Show the 0-th column of `Q` is a nonzero scalar multiple of `onesVec (d + 1)`.
  let q₀ : Fin (d + 1) → ℝ := fun i ↦ Q i 0
  have hq₀_eq : Q *ᵥ Pi.single 0 1 = q₀ := by ext i; simp [q₀]
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ by
    have h1 : (Qᵀ *ᵥ q₀) 0 = (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ) 0 := by
      rw [← hq₀_eq, Matrix.mulVec_mulVec, hQ_left, Matrix.one_mulVec]
    simp [h0] at h1
  have hΛ_e0 : Λ *ᵥ Pi.single 0 1 = μ • Pi.single 0 1 := by
    ext i
    refine Fin.cases (by simp [hΛ00]) (fun r ↦ ?_) i
    have h0 : Λ r.succ 0 = 0 := hΛ_tri (Fin.succ_pos r)
    simp [h0]
  have hCq₀ : C *ᵥ q₀ = μ • q₀ := by
    calc C *ᵥ q₀ = (C * Q) *ᵥ Pi.single 0 1 := by rw [← hq₀_eq, Matrix.mulVec_mulVec]
      _ = (Q * Λ) *ᵥ Pi.single 0 1 := by rw [hCQ]
      _ = Q *ᵥ (Λ *ᵥ Pi.single 0 1) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = μ • q₀ := by rw [hΛ_e0, Matrix.mulVec_smul, hq₀_eq]
  obtain ⟨c, hc_ne, hQ_col0⟩ : ∃ c : ℝ, c ≠ 0 ∧ ∀ i : Fin (d + 1), Q i 0 = c := by
    let E := Module.End.eigenspace (Matrix.toLin' C) μ
    let u₁ : E := ⟨onesVec (d + 1),
      Module.End.mem_eigenspace_iff.mpr (by simpa using hC.mulVec_onesVec)⟩
    have hu₁_ne : u₁ ≠ 0 := fun h ↦
      onesVec_ne_zero (Nat.succ_pos d) (congrArg Subtype.val h)
    have hfin_le : Module.finrank ℝ E ≤ 1 := by
      simpa [Matrix.charpoly_toLin', hC.rootMultiplicity_eq_one] using
        LinearMap.finrank_eigenspace_le (Matrix.toLin' C) μ
    have hspan_top : (ℝ ∙ u₁) = (⊤ : Submodule ℝ E) :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
        (by simpa [finrank_span_singleton hu₁_ne] using hfin_le))
    have hq₀_E : q₀ ∈ E := Module.End.mem_eigenspace_iff.mpr (by simpa using hCq₀)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan_top ▸ (Submodule.mem_top : (⟨q₀, hq₀_E⟩ : E) ∈ ⊤))
    have hval : c • onesVec (d + 1) = q₀ := congrArg Subtype.val hc
    have hc_ne : c ≠ 0 := by rintro rfl; simp at hval; exact hq₀_ne hval.symm
    exact ⟨c, hc_ne, fun i ↦ by simpa [q₀] using (congrFun hval i).symm⟩
  -- Column-sum orthogonality of the remaining columns of `Q` against `onesVec`.
  have hQ_col_sum : ∀ r : Fin d, ∑ i : Fin (d + 1), Q i r.succ = 0 := by
    intro r
    have horth : (Qᵀ * Q) 0 r.succ = 0 := by
      rw [hQ_left]
      exact Matrix.one_apply_ne (Fin.succ_ne_zero r).symm
    rw [Matrix.mul_apply] at horth
    have hsum : (∑ i : Fin (d + 1), Qᵀ 0 i * Q i r.succ) =
        c * ∑ i : Fin (d + 1), Q i r.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.transpose_apply, hQ_col0 i]
    rw [hsum, mul_eq_zero] at horth
    exact horth.resolve_left hc_ne
  -- Kronecker similarity between `networkMatrix A B C K` and `networkMatrix A B Λ K`.
  let P_net : Matrix (Fin (d + 1) × Fin n) (Fin (d + 1) × Fin n) ℝ :=
    Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  let P_inv : Matrix (Fin (d + 1) × Fin n) (Fin (d + 1) × Fin n) ℝ :=
    Qᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  have hP_right : P_net * P_inv = 1 := by
    dsimp [P_net, P_inv]
    rw [← Matrix.mul_kronecker_mul, hQ_right, Matrix.mul_one, Matrix.one_kronecker_one]
  let M_net := networkMatrix A B C K
  let N_net := networkMatrix A B Λ K
  have hconj_step : M_net * P_net = P_net * N_net := by
    dsimp [M_net, N_net, P_net]
    rw [networkMatrix_def, networkMatrix_def, add_mul, mul_add,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, hCQ,
      Matrix.mul_one, Matrix.one_mul]
  have hconj_pow : ∀ k : ℕ, (M_net ^ k) * P_net = P_net * (N_net ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc M_net ^ (k + 1) * P_net
          = M_net ^ k * (M_net * P_net) := by rw [pow_succ, Matrix.mul_assoc]
        _ = (M_net ^ k * P_net) * N_net := by rw [hconj_step, Matrix.mul_assoc]
        _ = P_net * N_net ^ (k + 1) := by rw [ih, Matrix.mul_assoc, ← pow_succ]
  -- Autonomous projection onto the `d` non-synchronization modes.
  let restProj : ((Fin (d + 1) × Fin n) → ℝ) → ((Fin d × Fin n) → ℝ) :=
    fun w rs ↦ w (rs.1.succ, rs.2)
  let N_rest : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ :=
    (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ A + Λ_rest ⊗ₖ (B * K)
  have hrest_step : ∀ w : (Fin (d + 1) × Fin n) → ℝ,
      restProj (N_net *ᵥ w) = N_rest *ᵥ restProj w := by
    intro w
    ext ⟨r, s⟩
    simp only [restProj, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Fin.sum_univ_succ]
    have hzero : ∑ t : Fin n, N_net (r.succ, s) (0, t) * w (0, t) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        have hΛ0 : Λ r.succ 0 = 0 := hΛ_tri (Fin.succ_pos r)
        simp [N_net, networkMatrix_apply, hΛ0, Matrix.one_apply_ne (Fin.succ_ne_zero r)]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp [N_net, N_rest, networkMatrix_apply, Λ_rest, Matrix.one_apply]
  have hrest_pow : ∀ (k : ℕ) (z₀ : (Fin (d + 1) × Fin n) → ℝ),
      restProj ((N_net ^ k) *ᵥ z₀) = (N_rest ^ k) *ᵥ restProj z₀ := by
    intro k z₀
    induction k with
    | zero => simp [restProj]
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, hrest_step, ih, Matrix.mulVec_mulVec, ← pow_succ']
  -- Express pairwise state differences purely in terms of `restProj`.
  let diffMap : ((Fin d × Fin n) → ℝ) → Fin (d + 1) → Fin (d + 1) → (Fin n → ℝ) :=
    fun u i j ↦ ∑ r : Fin d, (Q i r.succ - Q j r.succ) • agentState u r
  have hdiff_eq : ∀ (w : (Fin (d + 1) × Fin n) → ℝ) (i j : Fin (d + 1)),
      agentState (P_net *ᵥ w) i - agentState (P_net *ᵥ w) j = diffMap (restProj w) i j := by
    intro w i j
    rw [agentState_kronecker_one_mulVec, agentState_kronecker_one_mulVec,
      Fin.sum_univ_succ, Fin.sum_univ_succ, hQ_col0 i, hQ_col0 j]
    ext s
    simp [diffMap, restProj, sub_smul]
  -- Explicit orthogonal left-inverse recovering `agentState u r₀` from `diffMap u · 0`.
  have hdiff_left_inv : ∀ (u : (Fin d × Fin n) → ℝ) (r₀ : Fin d),
      (∑ i : Fin (d + 1), Q i r₀.succ • diffMap u i 0) = agentState u r₀ := by
    intro u r₀
    have hswap : (∑ i : Fin (d + 1), Q i r₀.succ • diffMap u i 0) =
        ∑ r : Fin d,
          (∑ i : Fin (d + 1), Q i r₀.succ * (Q i r.succ - Q 0 r.succ)) • agentState u r := by
      simp only [diffMap, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_smul]
    rw [hswap]
    have hcoeff : ∀ r : Fin d,
        (∑ i : Fin (d + 1), Q i r₀.succ * (Q i r.succ - Q 0 r.succ)) =
          if r₀ = r then 1 else 0 := by
      intro r
      have hsplit : (∑ i : Fin (d + 1), Q i r₀.succ * (Q i r.succ - Q 0 r.succ)) =
          (Qᵀ * Q) r₀.succ r.succ - (∑ i : Fin (d + 1), Q i r₀.succ) * Q 0 r.succ := by
        rw [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.transpose_apply]
        ring
      rw [hsplit, hQ_left, hQ_col_sum r₀, zero_mul, sub_zero, Matrix.one_apply]
      simp only [Fin.succ_inj]
    simp_rw [hcoeff]
    simp
  -- Equivalence between `IsSynchronized A B C K` and `N_rest.IsSchurStable`.
  have hsync_iff_rest : IsSynchronized A B C K ↔ N_rest.IsSchurStable := by
    rw [isSynchronized_iff_forall_pow]
    refine ⟨fun hsync ↦ ?_, fun hschur x₀ i j ↦ ?_⟩
    · rw [Matrix.isSchurStable_iff]
      refine tendsto_pi_nhds.mpr fun rs₀ ↦ tendsto_pi_nhds.mpr fun rs₁ ↦ ?_
      let u₀ : (Fin d × Fin n) → ℝ := Pi.single rs₁ 1
      let z₀ : (Fin (d + 1) × Fin n) → ℝ :=
        fun lt ↦ Fin.cases (0 : ℝ) (fun r ↦ u₀ (r, lt.2)) lt.1
      have hz₀_proj : restProj z₀ = u₀ := by ext ⟨r, s⟩; simp [restProj, z₀]
      have hdiff_tendsto : ∀ i : Fin (d + 1),
          Tendsto (fun k : ℕ ↦ diffMap ((N_rest ^ k) *ᵥ u₀) i 0) atTop (𝓝 0) := by
        intro i
        refine (hsync (P_net *ᵥ z₀) i 0).congr fun k ↦ ?_
        have hstep : (M_net ^ k) *ᵥ (P_net *ᵥ z₀) = P_net *ᵥ ((N_net ^ k) *ᵥ z₀) := by
          rw [Matrix.mulVec_mulVec, hconj_pow k, ← Matrix.mulVec_mulVec]
        rw [hstep, hdiff_eq, hrest_pow, hz₀_proj]
      have hagent_tendsto :
          Tendsto (fun k : ℕ ↦ agentState ((N_rest ^ k) *ᵥ u₀) rs₀.1) atTop (𝓝 0) := by
        have hlin : Tendsto
            (fun k : ℕ ↦ ∑ i : Fin (d + 1), Q i rs₀.1.succ • diffMap ((N_rest ^ k) *ᵥ u₀) i 0)
            atTop (𝓝 (∑ _i : Fin (d + 1), (0 : Fin n → ℝ))) :=
          tendsto_finsetSum _ fun i _ ↦ by
            simpa using (hdiff_tendsto i).const_smul (Q i rs₀.1.succ)
        rw [Finset.sum_const_zero] at hlin
        exact hlin.congr fun k ↦ hdiff_left_inv ((N_rest ^ k) *ᵥ u₀) rs₀.1
      have hentry := (tendsto_pi_nhds.mp hagent_tendsto) rs₀.2
      exact hentry.congr fun k ↦ by simp [u₀]
    · let z₀ : (Fin (d + 1) × Fin n) → ℝ := P_inv *ᵥ x₀
      have hx₀ : P_net *ᵥ z₀ = x₀ := by
        dsimp [z₀]
        rw [Matrix.mulVec_mulVec, hP_right, Matrix.one_mulVec]
      have hvec_tendsto : Tendsto (fun k : ℕ ↦ (N_rest ^ k) *ᵥ restProj z₀) atTop (𝓝 0) := by
        have hcont : Continuous (fun M : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ ↦
            M *ᵥ restProj z₀) := by fun_prop
        have hcomp := (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hschur)
        rw [Matrix.zero_mulVec] at hcomp
        exact hcomp.congr fun _ ↦ rfl
      have hagent_lim : ∀ r : Fin d,
          Tendsto (fun k : ℕ ↦ agentState ((N_rest ^ k) *ᵥ restProj z₀) r) atTop (𝓝 0) :=
        fun r ↦ tendsto_pi_nhds.mpr fun s ↦ by
          simpa using (tendsto_pi_nhds.mp hvec_tendsto) (r, s)
      have hlim : Tendsto (fun k : ℕ ↦ diffMap ((N_rest ^ k) *ᵥ restProj z₀) i j)
          atTop (𝓝 (∑ _r : Fin d, (0 : Fin n → ℝ))) :=
        tendsto_finsetSum _ fun r _ ↦ by
          simpa using (hagent_lim r).const_smul (Q i r.succ - Q j r.succ)
      rw [Finset.sum_const_zero] at hlim
      refine hlim.congr fun k ↦ ?_
      have hstep : (M_net ^ k) *ᵥ x₀ = P_net *ᵥ ((N_net ^ k) *ᵥ z₀) := by
        rw [← hx₀, Matrix.mulVec_mulVec, hconj_pow k, ← Matrix.mulVec_mulVec]
      rw [← hrest_pow, ← hdiff_eq, ← hstep]
  rw [hsync_iff_rest, isSchurStable_kronecker_upper_iff A (B * K) hΛ_rest_tri]
  refine ⟨fun h a ha ↦ ?_, fun h r ↦ h (Λ_rest r r) (hrest_diag_mem r)⟩
  obtain ⟨r, rfl⟩ := hspectrum_mem_diag a ha
  exact h r

/-! ### Non-Degenerate Modal Synchronization Witness -/

/-- Explicit open-loop-unstable single-input single-output agent synchronized over the two-agent
complete-graph Laplacian `completeGraphLaplacian 2` via
`isSynchronized_iff_forall_isSchurStable`. -/
theorem exists_openLoopUnstable_synchronized_modal :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (B : Matrix (Fin 1) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 1) ℝ),
      IsInterconnectionTopology C 0 ∧
      ¬ A.IsSchurStable ∧
      IsSynchronized A B C K := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := completeGraphLaplacian 2
  let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K : Matrix (Fin 1) (Fin 1) ℝ := -1
  have hC : IsInterconnectionTopology C 0 :=
    isInterconnectionTopology_completeGraphLaplacian (by decide)
  have hA_unstable : ¬ A.IsSchurStable := by
    intro hA
    have hspec : (2 : ℂ) ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
      have htri : (A.map Complex.ofRealHom).IsUpperTriangular := by
        intro i j hij
        fin_cases i
        fin_cases j
        exact absurd hij (lt_irrefl _)
      rw [Matrix.charpoly_of_isUpperTriangular _ htri, Fin.prod_univ_one]
      simp [A, Polynomial.IsRoot.def]
    have hlt := (isSchurStable_iff_spectrum.mp hA) (2 : ℂ) hspec
    norm_num at hlt
  have hsync : IsSynchronized A B C K := by
    rw [isSynchronized_iff_forall_isSchurStable hC]
    intro r hr
    have hr_root : C.charpoly.IsRoot r := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hr.1
    rw [Matrix.charpoly_fin_two] at hr_root
    have htr : C.trace = 2 := by
      simp [C, completeGraphLaplacian_def, Matrix.trace]
      norm_num
    have hdet : C.det = 0 := by
      simp [C, completeGraphLaplacian_def, Matrix.det_fin_two]
      norm_num
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
      htr, hdet, add_zero] at hr_root
    have hr_ne : r ≠ 0 := hr.2
    have hr_eq : r = 2 := by
      have hmul : r * (r - 2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr_ne)
    subst hr_eq
    have hcl : A + (2 : ℝ) • (B * K) = 0 := by ext i j; simp [A, B, K]
    rw [hcl]
    exact Matrix.isSchurStable_zero
  exact ⟨C, A, B, K, hC, hA_unstable, hsync⟩

end Papers.arxiv_2512_06136
