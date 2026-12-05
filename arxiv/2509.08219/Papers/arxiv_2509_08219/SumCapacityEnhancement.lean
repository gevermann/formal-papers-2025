module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Jiyoung
   Yun, Ashutosh Rai, Si-Hyeon Lee, Joonwoo Bae, "Enhancing Sum Capacity via Quantum and
   No-Signaling Cooperation Between Transmitters", arXiv:2509.08219v3,
   https://arxiv.org/abs/2509.08219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08219.ConverseBounds
public import Papers.arxiv_2509_08219.PseudoTelepathyGames
public import Papers.arxiv_2509_08219.ParityGame

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Achievability and Sum-Capacity Enhancement via Quantum and No-Signaling Cooperation

Achievability scheme (`Proposition 2`, `Fig. 5`), main sum-capacity separation theorem
(`Theorem 1`), DM-MAC extension (`Remark 1`), and $K \ge 2$ quantum sum-capacity advantage from
Section III-C of Nam, Park, Yun, Rai, Lee, and Bae (`arXiv:2509.08219v3`):

1. **Cooperative block encoder from a game strategy (`Section III-C2`, `Fig. 5`)**:
   `gameCoopBlockEncoder` pairs local deterministic question encoders
   `f i : Fin (M i) → (Fin n → Q i)` with independent slot-by-slot applications of a game strategy
   `P`, preserving `.classical`, `.quantum`, and `.noSignaling` cooperation
   (`gameCoopBlockEncoder_mem_cooperationSet`).
2. **Parallel subchannel factorization and achievability (`Section III-C2`, `Proposition 2`)**:
   when `gameWinProb G P = 1`, `gameCoopBlockEncoder f P` reduces `W.channel` to the $K$ parallel
   weakly symmetric subchannels `W.subchannel i`, giving
   $\mathcal{C}_s^r(P_{Y_{[K]} \mid X_{[K]}}^G) =
     \sum_{i \in [K]} (\log_2 |\mathcal{Y}_i| - h_i^w)$
   (`GameChannel.coopICSumCapacity_eq_maxWinSumRate`).
3. **Strict sum-capacity enhancement (`Section III-C`, `Theorem 1`)**: for any
   $r$-pseudo-telepathy game $G$ and any $G$-game channel satisfying Definition 3 (unique uniform
   capacity-achieving input distribution on each winning subchannel),
   $\mathcal{C}_s^{\mathrm{C}}(P_{Y_{[K]} \mid X_{[K]}}^G) <
     \mathcal{C}_s^r(P_{Y_{[K]} \mid X_{[K]}}^G)$
   (`GameChannel.coopICSumCapacity_classical_lt`), specialized to `uniformNoiseGameChannel`
   (`Section III-B1`) and instantiated for all $K \ge 2$ via `magicSquareGame` and `parityGame K`
   (`exists_ic_quantum_sumCapacity_enhancement`).

## Main declarations

- `Papers.arxiv_2509_08219.gameCoopBlockEncoder`,
  `Papers.arxiv_2509_08219.gameCoopBlockEncoder_mem_cooperationSet`,
  `Papers.arxiv_2509_08219.GameChannel.gameCoopBlockEncoder_bind_dmcExtend`,
  `Papers.arxiv_2509_08219.GameChannel.icAvgBlockError_gameCoopBlockEncoder_le`,
  `Papers.arxiv_2509_08219.GameChannel.coopICSumCapacity_eq_maxWinSumRate`,
  `Papers.arxiv_2509_08219.GameChannel.coopMACSumCapacity_eq_maxWinSumRate`,
  `Papers.arxiv_2509_08219.GameChannel.coopICSumCapacity_classical_lt`,
  `Papers.arxiv_2509_08219.GameChannel.coopMACSumCapacity_classical_lt`,
  `Papers.arxiv_2509_08219.uniformNoiseGameChannel_coopICSumCapacity_classical_lt`,
  `Papers.arxiv_2509_08219.exists_ic_quantum_sumCapacity_enhancement`.

## Source correspondence

In `2608_final.tex` (`arXiv:2509.08219v3`):
- Section III-C2, Figure 5 and Proposition 2: `gameCoopBlockEncoder`,
  `gameCoopBlockEncoder_mem_cooperationSet`, `GameChannel.gameCoopBlockEncoder_bind_dmcExtend`,
  `GameChannel.coopICSumCapacity_eq_maxWinSumRate`,
  `GameChannel.coopMACSumCapacity_eq_maxWinSumRate`.
- Section III-C, Theorem 1 (and Section III-B1 for uniform-noise $G$-game channels, Section II-A
  Remark 1 for DM-MACs): `GameChannel.coopICSumCapacity_classical_lt`,
  `GameChannel.coopMACSumCapacity_classical_lt`,
  `uniformNoiseGameChannel_coopICSumCapacity_classical_lt`,
  `exists_ic_quantum_sumCapacity_enhancement`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder ENNReal NNReal Matrix Topology
open Finset Function InformationTheory Matrix Set

namespace Papers.arxiv_2509_08219

/-! ### 1. Cooperative block encoder induced by a game strategy (`Fig. 5`) -/

section GameEncoder

/-- Cooperative `(n, M)` block encoder induced by local deterministic question encoders
`f : ∀ i : ι, Fin (M i) → (Fin n → Q i)` and independent slot-by-slot uses of a game
cooperation strategy `P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)` (`Fig. 5`):
on message tuple `m`, at each slot `j : Fin n`, players sample `a j ~ P (fun i ↦ f i (m i) j)`
and transmitter `i` sends `(f i (m i) j, a j i)`. -/
def gameCoopBlockEncoder {ι : Type*} {Q A : ι → Type*}
    {n : ℕ} {M : ι → ℕ}
    (f : ∀ i : ι, Fin (M i) → (Fin n → Q i))
    (P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)) :
    DiscreteChannel (∀ i : ι, Fin (M i)) (∀ i : ι, Fin n → Q i × A i) := fun m ↦
  (PMF.pi (fun j : Fin n ↦ P (fun i ↦ f i (m i) j))).map (fun a i j ↦ (f i (m i) j, a j i))

/-- Definitional expansion of `gameCoopBlockEncoder`. -/
theorem gameCoopBlockEncoder_def {ι : Type*} {Q A : ι → Type*}
    {n : ℕ} {M : ι → ℕ}
    (f : ∀ i : ι, Fin (M i) → (Fin n → Q i))
    (P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)) :
    gameCoopBlockEncoder f P = fun m ↦
      (PMF.pi (fun j : Fin n ↦ P (fun i ↦ f i (m i) j))).map
        (fun a i j ↦ (f i (m i) j, a j i)) := rfl

/-- Explicit transition probability of `gameCoopBlockEncoder f P` at `(m, x)`. -/
theorem gameCoopBlockEncoder_apply {ι : Type*} [Finite ι] {Q A : ι → Type*}
    [∀ i, Finite (A i)]
    {n : ℕ} {M : ι → ℕ}
    (f : ∀ i : ι, Fin (M i) → (Fin n → Q i))
    (P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i))
    (m : ∀ i : ι, Fin (M i)) (x : ∀ i : ι, Fin n → Q i × A i) :
    gameCoopBlockEncoder f P m x =
      @ite ℝ≥0∞ (∀ i j, (x i j).1 = f i (m i) j) (Classical.propDecidable _)
        (∏ j : Fin n, P (fun i ↦ f i (m i) j) (fun i ↦ (x i j).2)) 0 := by
  have := Fintype.ofFinite ι
  have := fun i ↦ Fintype.ofFinite (A i)
  classical
  dsimp [gameCoopBlockEncoder]
  rw [PMF.map_apply, tsum_fintype]
  by_cases hq : ∀ i j, (x i j).1 = f i (m i) j
  · simp only [hq]
    rw [Finset.sum_eq_single (fun j i ↦ (x i j).2)]
    · have heq : x = fun i j ↦ (f i (m i) j, (x i j).2) := by
        ext i j
        · exact hq i j
        · rfl
      rw [heq]
      simp [PMF.pi_apply]
    · intro a _ ha
      have hne : x ≠ fun i j ↦ (f i (m i) j, a j i) := fun heq ↦
        ha (funext fun j ↦ funext fun i ↦ (congrArg Prod.snd (congrFun (congrFun heq i) j)).symm)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [hq, ite_false]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : x ≠ fun i j ↦ (f i (m i) j, a j i) := fun heq ↦
      hq fun i j ↦ congrArg Prod.fst (congrFun (congrFun heq i) j)
    simp [hne]

/-- `gameCoopBlockEncoder f P` preserves classical cooperation. -/
theorem isClassicalCooperation_gameCoopBlockEncoder {ι : Type*} [Fintype ι]
    {Q A : ι → Type*} [∀ i, Finite (A i)]
    {n : ℕ} {M : ι → ℕ}
    (f : ∀ i : ι, Fin (M i) → (Fin n → Q i))
    {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} (hP : IsClassicalCooperation P) :
    IsClassicalCooperation (gameCoopBlockEncoder f P) := by
  have := fun i ↦ Fintype.ofFinite (A i)
  classical
  rcases hP with ⟨m₀, pV, loc, hP⟩
  let eV : (Fin n → Fin m₀) ≃ Fin (m₀ ^ n) :=
    (Fintype.equivFin (Fin n → Fin m₀)).trans (finCongr (by simp))
  let pV_n : PMF (Fin (m₀ ^ n)) := (PMF.pi (fun _ : Fin n ↦ pV)).map eV
  let loc_n : ∀ i : ι, Fin (M i) → Fin (m₀ ^ n) → PMF (Fin n → Q i × A i) := fun i m_i v ↦
    PMF.pi fun j : Fin n ↦
      (loc i (f i m_i j) (eV.symm v j)).map (fun a_ij ↦ (f i m_i j, a_ij))
  refine ⟨m₀ ^ n, pV_n, loc_n, fun m x ↦ ?_⟩
  rw [gameCoopBlockEncoder_apply]
  have hsum_v : (∑ v : Fin (m₀ ^ n), pV_n v * ∏ i : ι, loc_n i (m i) v (x i)) =
      ∑ vVec : Fin n → Fin m₀, (∏ j : Fin n, pV (vVec j)) *
        ∏ i : ι, ∏ j : Fin n,
          ((loc i (f i (m i) j) (vVec j)).map (fun a_ij ↦ (f i (m i) j, a_ij))) (x i j) := by
    rw [← eV.symm.sum_comp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hpV_map : pV_n v = ∏ j : Fin n, pV (eV.symm v j) := by
      dsimp [pV_n]
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (eV.symm v)]
      · simp [PMF.pi_apply]
      · intro v' _ hv'
        have hne : v ≠ eV v' := fun h ↦ hv' (by rw [← eV.symm_apply_apply v', ← h])
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp only [hpV_map, loc_n, PMF.pi_apply]
  rw [hsum_v]
  by_cases hq : ∀ i j, (x i j).1 = f i (m i) j
  · have hite : @ite ℝ≥0∞ (∀ i j, (x i j).1 = f i (m i) j) (Classical.propDecidable _)
        (∏ j : Fin n, P (fun i ↦ f i (m i) j) (fun i ↦ (x i j).2)) 0 =
        ∏ j : Fin n, P (fun i ↦ f i (m i) j) (fun i ↦ (x i j).2) := by split_ifs; rfl
    rw [hite]
    have hmap_eq : ∀ (i : ι) (j : Fin n) (v_j : Fin m₀),
        ((loc i (f i (m i) j) v_j).map (fun a_ij ↦ (f i (m i) j, a_ij))) (x i j) =
          loc i (f i (m i) j) v_j (x i j).2 := fun i j v_j ↦ by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (x i j).2]
      · have hxij : x i j = (f i (m i) j, (x i j).2) := Prod.ext (hq i j) rfl
        rw [hxij]
        simp
      · intro a' _ ha'
        have hne : x i j ≠ (f i (m i) j, a') := fun h ↦ ha' (congrArg Prod.snd h).symm
        simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hmap_eq]
    have hswap : ∀ vVec : Fin n → Fin m₀,
        (∏ j : Fin n, pV (vVec j)) * ∏ i : ι, ∏ j : Fin n, loc i (f i (m i) j) (vVec j) (x i j).2 =
          ∏ j : Fin n, (pV (vVec j) * ∏ i : ι, loc i (f i (m i) j) (vVec j) (x i j).2) :=
      fun vVec ↦ by
        rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    simp_rw [hswap, hP]
    rw [Fintype.prod_sum]
  · simp only [hq, ite_false]
    push Not at hq
    rcases hq with ⟨i₀, j₀, hq₀⟩
    symm
    refine Finset.sum_eq_zero fun vVec _ ↦ ?_
    have hzero_map : ((loc i₀ (f i₀ (m i₀) j₀) (vVec j₀)).map
        (fun a_ij ↦ (f i₀ (m i₀) j₀, a_ij))) (x i₀ j₀) = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun a' _ ↦ ?_
      have hne : x i₀ j₀ ≠ (f i₀ (m i₀) j₀, a') := fun h ↦ hq₀ (congrArg Prod.fst h)
      simp [hne]
    have hzero_j : (∏ j : Fin n, ((loc i₀ (f i₀ (m i₀) j) (vVec j)).map
        (fun a_ij ↦ (f i₀ (m i₀) j, a_ij))) (x i₀ j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) hzero_map
    have hzero_i : (∏ i : ι, ∏ j : Fin n, ((loc i (f i (m i) j) (vVec j)).map
        (fun a_ij ↦ (f i (m i) j, a_ij))) (x i j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_j
    rw [hzero_i, mul_zero]

/-- `gameCoopBlockEncoder f P` preserves quantum cooperation via the $n$-fold tensor product
state $\rho^{\otimes n}$ and slot-by-slot local POVM products. -/
theorem isQuantumCooperation_gameCoopBlockEncoder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    {n : ℕ} {M : ι → ℕ}
    (f : ∀ i : ι, Fin (M i) → (Fin n → Q i))
    {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} (hP : IsQuantumCooperation P) :
    IsQuantumCooperation (gameCoopBlockEncoder f P) := by
  classical
  rcases hP with ⟨d, ρ, M_op, hρ, hM_op, hP⟩
  let d_n : ι → ℕ := fun i ↦ d i ^ n
  let e_i : ∀ i : ι, (Fin n → Fin (d i)) ≃ Fin (d_n i) := fun i ↦
    (Fintype.equivFin (Fin n → Fin (d i))).trans (finCongr (by simp [d_n]))
  let e_all : (Fin n → ∀ i : ι, Fin (d i)) ≃ (∀ i : ι, Fin (d_n i)) :=
    (Equiv.piComm (fun _ i ↦ Fin (d i))).trans (Equiv.piCongrRight e_i)
  let ρ_raw : Matrix (Fin n → ∀ i : ι, Fin (d i)) (Fin n → ∀ i : ι, Fin (d i)) ℂ :=
    Matrix.piKronecker (fun _ : Fin n ↦ ρ)
  let ρ_n : Matrix (∀ i : ι, Fin (d_n i)) (∀ i : ι, Fin (d_n i)) ℂ :=
    ρ_raw.submatrix e_all.symm e_all.symm
  let M_n : ∀ i : ι, Fin (M i) → (Fin n → Q i × A i) →
      Matrix (Fin (d_n i)) (Fin (d_n i)) ℂ := fun i m_i x_i ↦
    if ∀ j : Fin n, (x_i j).1 = f i m_i j then
      (Matrix.piKronecker (fun j : Fin n ↦ M_op i (f i m_i j) (x_i j).2)).submatrix
        (e_i i).symm (e_i i).symm
    else 0
  refine ⟨d_n, ρ_n, M_n, ?_, ?_, ?_⟩
  · dsimp [ρ_n, ρ_raw]
    rw [Matrix.isDensityMatrix_submatrix_equiv]
    refine Matrix.isDensityMatrix_iff.mpr
      ⟨Matrix.PosSemidef.piKronecker fun _ ↦ hρ.posSemidef, ?_⟩
    rw [Matrix.trace_piKronecker, hρ.trace, Finset.prod_const_one]
  · intro i m_i
    refine ⟨fun x_i ↦ ?_, ?_⟩
    · dsimp [M_n]
      split_ifs
      · exact ((Matrix.PosSemidef.piKronecker fun j ↦ (hM_op i (f i m_i j)).1 (x_i j).2).submatrix
          (e_i i).symm)
      · exact Matrix.PosSemidef.zero
    · let emb : (Fin n → A i) → (Fin n → Q i × A i) := fun a_i j ↦ (f i m_i j, a_i j)
      have hemb_inj : Function.Injective emb := fun a₁ a₂ h ↦
        funext fun j ↦ congrArg Prod.snd (congrFun h j)
      have hsum_emb : (∑ x_i : Fin n → Q i × A i, M_n i m_i x_i) =
          ∑ a_i : Fin n → A i, M_n i m_i (emb a_i) := by
        rw [← Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x_i _ hx_not ↦ ?_
        have hq_not : ¬ ∀ j : Fin n, (x_i j).1 = f i m_i j := fun hq ↦
          hx_not (Finset.mem_image.mpr ⟨fun j ↦ (x_i j).2, Finset.mem_univ _, by
            ext j
            · exact (hq j).symm
            · rfl⟩)
        simp [M_n, hq_not]
      rw [hsum_emb]
      have hterm : ∀ a_i : Fin n → A i,
          M_n i m_i (emb a_i) =
            (Matrix.piKronecker (fun j : Fin n ↦ M_op i (f i m_i j) (a_i j))).submatrix
              (e_i i).symm (e_i i).symm := fun a_i ↦ by
        simp [M_n, emb]
      simp_rw [hterm]
      have hsum_sub : (∑ a_i : Fin n → A i,
          (Matrix.piKronecker (fun j : Fin n ↦ M_op i (f i m_i j) (a_i j))).submatrix
            (e_i i).symm (e_i i).symm) =
          (∑ a_i : Fin n → A i,
            Matrix.piKronecker (fun j : Fin n ↦ M_op i (f i m_i j) (a_i j))).submatrix
              (e_i i).symm (e_i i).symm := by
        ext u v; simp [Matrix.sum_apply]
      rw [hsum_sub]
      have hsum_kron : (∑ a_i : Fin n → A i,
          Matrix.piKronecker (fun j : Fin n ↦ M_op i (f i m_i j) (a_i j))) = 1 := by
        ext u v
        rw [Matrix.sum_apply]
        simp_rw [Matrix.piKronecker_apply]
        rw [← Fintype.prod_sum (f := fun (j : Fin n) (a_ij : A i) ↦
          M_op i (f i m_i j) a_ij (u j) (v j))]
        have h1 : ∀ j : Fin n, (∑ a_ij : A i, M_op i (f i m_i j) a_ij (u j) (v j)) =
            (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) (u j) (v j) := fun j ↦ by
          rw [← Matrix.sum_apply, (hM_op i (f i m_i j)).2]
        simp_rw [h1]
        by_cases huv : u = v
        · subst huv; simp
        · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp huv
          simp only [huv, ↓reduceIte, Matrix.one_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      rw [hsum_kron]
      ext u v
      simp [Matrix.one_apply, (e_i i).symm.injective.eq_iff]
  · intro m x
    rw [gameCoopBlockEncoder_apply]
    by_cases hq : ∀ i j, (x i j).1 = f i (m i) j
    · have hite : @ite ℝ≥0∞ (∀ i j, (x i j).1 = f i (m i) j) (Classical.propDecidable _)
          (∏ j : Fin n, P (fun i ↦ f i (m i) j) (fun i ↦ (x i j).2)) 0 =
          ∏ j : Fin n, P (fun i ↦ f i (m i) j) (fun i ↦ (x i j).2) := by split_ifs; rfl
      rw [hite, ENNReal.toReal_prod]
      have hkron_eq : Matrix.piKronecker (fun i : ι ↦ M_n i (m i) (x i)) =
          (Matrix.piKronecker (fun j : Fin n ↦
            Matrix.piKronecker (fun i : ι ↦ M_op i (f i (m i) j) (x i j).2))).submatrix
              e_all.symm e_all.symm := by
        ext σ τ
        have hqi : ∀ i : ι, ∀ j : Fin n, (x i j).1 = f i (m i) j := fun i j ↦ hq i j
        simp only [Matrix.piKronecker_apply, Matrix.submatrix_apply, e_all,
          Equiv.symm_trans_apply, Equiv.piComm_symm, Equiv.piComm_apply]
        have hMn : ∀ i : ι,
            M_n i (m i) (x i) (σ i) (τ i) =
              ∏ j : Fin n,
                M_op i (f i (m i) j) (x i j).2 ((e_i i).symm (σ i) j) ((e_i i).symm (τ i) j) :=
          fun i ↦ by simp [M_n, hqi i, Matrix.piKronecker_apply]
        simp_rw [hMn]
        rw [Finset.prod_comm]
        rfl
      rw [hkron_eq]
      dsimp [ρ_n, ρ_raw]
      rw [Matrix.submatrix_mul_equiv]
      have htr_sub : ∀ Z : Matrix (Fin n → ∀ i : ι, Fin (d i)) (Fin n → ∀ i : ι, Fin (d i)) ℂ,
          (Z.submatrix e_all.symm e_all.symm).trace = Z.trace := fun Z ↦ by
        dsimp [Matrix.trace]
        rw [← e_all.symm.sum_comp]
      rw [htr_sub, Matrix.piKronecker_mul, Matrix.trace_piKronecker]
      have hfac_re : ∀ j : Fin n,
          ((Matrix.piKronecker (fun i : ι ↦ M_op i (f i (m i) j) (x i j).2) * ρ).trace) =
            ((P (fun i ↦ f i (m i) j) (fun i ↦ (x i j).2)).toReal : ℂ) := fun j ↦ by
        have hA_psd := Matrix.PosSemidef.piKronecker fun i ↦ (hM_op i (f i (m i) j)).1 (x i j).2
        have hstar : star ((Matrix.piKronecker (fun i : ι ↦ M_op i (f i (m i) j) (x i j).2) *
            ρ).trace) =
            (Matrix.piKronecker (fun i : ι ↦ M_op i (f i (m i) j) (x i j).2) * ρ).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA_psd.1.eq,
            hρ.isHermitian.eq, Matrix.trace_mul_comm]
        have him_j : ((Matrix.piKronecker (fun i : ι ↦ M_op i (f i (m i) j) (x i j).2) *
            ρ).trace).im = 0 := by
          have hconj := congrArg Complex.im hstar
          simp only [Complex.star_def, Complex.conj_im] at hconj
          linarith
        have hre_j := hP (fun i ↦ f i (m i) j) (fun i ↦ (x i j).2)
        rw [RCLike.re_eq_complex_re] at hre_j
        exact Complex.ext hre_j.symm him_j
      simp_rw [hfac_re]
      rw [← Complex.ofReal_prod, Complex.ofReal_re]
    · simp only [hq, ite_false, ENNReal.toReal_zero]
      push Not at hq
      rcases hq with ⟨i₀, j₀, hq₀⟩
      have hM0 : M_n i₀ (m i₀) (x i₀) = 0 := by
        have hnot_i : ¬ ∀ j : Fin n, (x i₀ j).1 = f i₀ (m i₀) j := fun h ↦ hq₀ (h j₀)
        simp [M_n, hnot_i]
      have hkron0 : Matrix.piKronecker (fun i : ι ↦ M_n i (m i) (x i)) = 0 := by
        ext σ τ
        rw [Matrix.piKronecker_apply, Matrix.zero_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hM0])
      simp [hkron0]

/-- `gameCoopBlockEncoder f P` preserves no-signaling cooperation. -/
theorem isNoSignalingCooperation_gameCoopBlockEncoder {ι : Type*} [Finite ι]
    {Q A : ι → Type*} [∀ i, Finite (A i)]
    {n : ℕ} {M : ι → ℕ}
    (f : ∀ i : ι, Fin (M i) → (Fin n → Q i))
    {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} (hP : IsNoSignalingCooperation P) :
    IsNoSignalingCooperation (gameCoopBlockEncoder f P) := by
  have := Fintype.ofFinite ι
  have := fun i ↦ Fintype.ofFinite (A i)
  intro i m m' hmm'
  dsimp [gameCoopBlockEncoder]
  rw [PMF.map_comp, PMF.map_comp]
  have hfn : ((fun x : ∀ k, Fin n → Q k × A k ↦ x i) ∘
      fun (a : Fin n → ∀ k, A k) k j ↦ (f k (m k) j, a j k)) =
      ((fun x : ∀ k, Fin n → Q k × A k ↦ x i) ∘
      fun (a : Fin n → ∀ k, A k) k j ↦ (f k (m' k) j, a j k)) := by
    funext a j
    exact Prod.ext (by simp [hmm']) rfl
  rw [hfn]
  have hpi_map : ∀ r : ∀ k, Fin (M k),
      (PMF.pi (fun j : Fin n ↦ P (fun k ↦ f k (r k) j))).map (fun a j ↦ a j i) =
        PMF.pi (fun j : Fin n ↦ (P (fun k ↦ f k (r k) j)).map (fun a_j ↦ a_j i)) := by
    intro r
    classical
    ext b
    refine (ENNReal.toReal_eq_toReal_iff'
      (((PMF.pi (fun j : Fin n ↦ P (fun k ↦ f k (r k) j))).map (fun a j ↦ a j i)).apply_ne_top b)
      ((PMF.pi (fun j : Fin n ↦
        (P (fun k ↦ f k (r k) j)).map (fun a_j ↦ a_j i))).apply_ne_top b)).mp ?_
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun a _ ↦ by
        split_ifs with h
        · exact (PMF.pi _).apply_ne_top a
        · exact ENNReal.zero_ne_top]
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, PMF.pi_apply, ENNReal.toReal_prod]
    have hprod_sum : (∑ a : Fin n → ∀ k, A k,
        if b = fun j ↦ a j i then ∏ j : Fin n, (P (fun k ↦ f k (r k) j) (a j)).toReal else 0) =
        ∏ j : Fin n, ∑ a_j : ∀ k, A k,
          if b j = a_j i then (P (fun k ↦ f k (r k) j) (a_j)).toReal else 0 := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hb : b = fun j ↦ a j i
      · simp only [hb, ↓reduceIte]
      · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hb
        simp only [hb, ↓reduceIte]
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])).symm
    rw [hprod_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun a_j _ ↦ by
        split_ifs with h
        · exact (P _).apply_ne_top a_j
        · exact ENNReal.zero_ne_top]
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
  have hcomp_gen : ∀ r r' : ∀ k, Fin (M k),
      (PMF.pi (fun j : Fin n ↦ P (fun k ↦ f k (r k) j))).map
        ((fun x : ∀ k, Fin n → Q k × A k ↦ x i) ∘
          fun (a : Fin n → ∀ k, A k) k j ↦ (f k (r' k) j, a j k)) =
      ((PMF.pi (fun j : Fin n ↦ P (fun k ↦ f k (r k) j))).map (fun a j ↦ a j i)).map
        (fun b j ↦ (f i (r' i) j, b j)) := fun r r' ↦ by
    rw [PMF.map_comp]; rfl
  rw [hcomp_gen m m', hcomp_gen m' m', hpi_map m, hpi_map m']
  congr 2; funext j
  exact hP i (fun k ↦ f k (m k) j) (fun k ↦ f k (m' k) j) (by simp [hmm'])

/-- `gameCoopBlockEncoder f P` belongs to `cooperationSet r` whenever `P ∈ cooperationSet r`. -/
theorem gameCoopBlockEncoder_mem_cooperationSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    {n : ℕ} {M : ι → ℕ}
    (f : ∀ i : ι, Fin (M i) → (Fin n → Q i))
    {r : CooperationType} {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)}
    (hP : P ∈ cooperationSet r) :
    gameCoopBlockEncoder f P ∈ cooperationSet r := by
  cases r with
  | classical => exact isClassicalCooperation_gameCoopBlockEncoder f hP
  | quantum => exact isQuantumCooperation_gameCoopBlockEncoder f hP
  | noSignaling => exact isNoSignalingCooperation_gameCoopBlockEncoder f hP

end GameEncoder

/-! ### 2. Parallel subchannel factorization and achievability (`Section III-C2`, `Proposition
2`) -/

section Achievability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Parallel subchannel reduction (`Fig. 5`, `Proposition 2`)**: when `gameWinProb G P = 1`,
pre-composing `dmcExtend n W.channel` with `gameCoopBlockEncoder f P` yields the exact $n$-fold
product of the parallel weakly symmetric subchannels `W.subchannel i`. -/
theorem GameChannel.gameCoopBlockEncoder_bind_dmcExtend
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (Y i)]
    {G : NonlocalGame ι Q A} (W : GameChannel (Y := Y) G.winningSet)
    {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} (hwin : gameWinProb G P = 1)
    {n : ℕ} {M : ι → ℕ}
    (f : ∀ i : ι, Fin (M i) → (Fin n → Q i))
    (m : ∀ i : ι, Fin (M i)) (y : Fin n → ∀ i : ι, Y i) :
    ((gameCoopBlockEncoder f P m).bind
      (fun x ↦ dmcExtend n W.channel (fun j i ↦ x i j))) y =
      ∏ i : ι, dmcExtend n (W.subchannel i) (f i (m i)) (fun j ↦ y j i) := by
  classical
  have hsupp : ∀ q a, a ∈ (P q).support → (q, a) ∈ G.winningSet :=
    gameWinProb_eq_one_iff_support.mp hwin
  rw [PMF.bind_apply, tsum_fintype]
  have hterm : ∀ x : ∀ i : ι, Fin n → Q i × A i,
      gameCoopBlockEncoder f P m x * dmcExtend n W.channel (fun j i ↦ x i j) y =
        gameCoopBlockEncoder f P m x *
          ∏ j : Fin n, ∏ i : ι, W.subchannel i (f i (m i) j) (y j i) := fun x ↦ by
    by_cases hx0 : gameCoopBlockEncoder f P m x = 0
    · simp [hx0]
    · rw [gameCoopBlockEncoder_apply] at hx0 ⊢
      split_ifs at hx0 with hq
      · simp only [eq_true hq, ↓reduceIte]
        congr 1
        rw [dmcExtend_apply, PMF.pi_apply]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have ha_ne : P (fun i ↦ f i (m i) j) (fun i ↦ (x i j).2) ≠ 0 :=
          fun h0 ↦ hx0 (Finset.prod_eq_zero (Finset.mem_univ j) h0)
        have hwin_j : gameInputSplit (fun i ↦ x i j) ∈ G.winningSet := by
          have hq_j : (fun i ↦ (x i j).1) = fun i ↦ f i (m i) j := funext fun i ↦ hq i j
          rw [gameInputSplit_apply, hq_j]
          exact hsupp _ _ (((P _).mem_support_iff _).mpr ha_ne)
        rw [W.channel_eq_pi_of_mem _ hwin_j, PMF.pi_apply]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [hq i j]
      · exact absurd rfl hx0
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum1 : (∑ x : ∀ i : ι, Fin n → Q i × A i, gameCoopBlockEncoder f P m x) = 1 := by
    simpa only [tsum_fintype] using (gameCoopBlockEncoder f P m).tsum_coe
  rw [hsum1, one_mul, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [dmcExtend_apply, PMF.pi_apply]

/-- Union bound on joint IC block error under `gameCoopBlockEncoder`: when `gameWinProb G P = 1`,
combining single-user block codes `C_sub i` via `gameCoopBlockEncoder` yields joint IC average error
bounded above by the sum `∑ i, avgBlockError (W.subchannel i) (C_sub i)`. -/
theorem GameChannel.icAvgBlockError_gameCoopBlockEncoder_le
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (Y i)]
    {G : NonlocalGame ι Q A} (W : GameChannel (Y := Y) G.winningSet)
    {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)} (hwin : gameWinProb G P = 1)
    {n : ℕ} {M : ι → ℕ} (hM : ∀ i, 1 ≤ M i)
    (C_sub : ∀ i : ι, ChannelBlockCode (Q i) (Y i) n (M i)) :
    icAvgBlockError W.channel
      (gameCoopBlockEncoder (fun i ↦ (C_sub i).encoder) P)
      (fun i y_i ↦ some ((C_sub i).decoder y_i)) ≤
      ∑ i : ι, avgBlockError (W.subchannel i) (C_sub i) := by
  classical
  have _ : ∀ i, Nonempty (Fin (M i)) := fun i ↦ ⟨0, hM i⟩
  have hM_ne : ∀ i : ι, (M i : ℝ) ≠ 0 := fun i ↦
    Nat.cast_ne_zero.mpr (by have := hM i; omega)
  have hcard_msg : (Fintype.card (∀ i : ι, Fin (M i)) : ℝ) = ∏ i : ι, (M i : ℝ) := by
    simp [Fintype.card_pi]
  rw [icAvgBlockError_def]
  have hnum_eq :
      (∑ m : ∀ i, Fin (M i), ∑ x : ∀ i, Fin n → Q i × A i, ∑ y : Fin n → ∀ i, Y i,
        @ite ℝ (∃ i : ι, (some ((C_sub i).decoder (fun j ↦ y j i)) : Option (Fin (M i))) ≠
            some (m i))
          (Classical.propDecidable _)
          ((gameCoopBlockEncoder (fun i ↦ (C_sub i).encoder) P m x).toReal *
            (dmcExtend n W.channel (fun j i ↦ x i j) y).toReal) 0) =
      ∑ m : ∀ i, Fin (M i), ∑ y : Fin n → ∀ i, Y i,
        (@ite ℝ (∃ i : ι, (C_sub i).decoder (fun j ↦ y j i) ≠ m i)
          (Classical.propDecidable _) 1 0) *
          ∏ i : ι,
            (dmcExtend n (W.subchannel i) ((C_sub i).encoder (m i)) (fun j ↦ y j i)).toReal := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases herr : ∃ i : ι, (C_sub i).decoder (fun j ↦ y j i) ≠ m i
    · have herr' : ∃ i : ι,
          (some ((C_sub i).decoder (fun j ↦ y j i)) : Option (Fin (M i))) ≠ some (m i) := by
        simpa only [ne_eq, Option.some.injEq] using herr
      simp only [herr, herr', ↓reduceIte, one_mul]
      have hbind := W.gameCoopBlockEncoder_bind_dmcExtend hwin (fun i ↦ (C_sub i).encoder) m y
      have hbind_real := congrArg ENNReal.toReal hbind
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top
          ((gameCoopBlockEncoder _ P m).apply_ne_top x)
          ((dmcExtend n W.channel _).apply_ne_top y),
        ENNReal.toReal_prod] at hbind_real
      simpa only [ENNReal.toReal_mul] using hbind_real
    · have herr' : ¬ ∃ i : ι,
          (some ((C_sub i).decoder (fun j ↦ y j i)) : Option (Fin (M i))) ≠ some (m i) := by
        simpa only [ne_eq, Option.some.injEq] using herr
      simp only [herr, herr', ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [hnum_eq]
  have hunion : ∀ (m : ∀ i, Fin (M i)) (y : Fin n → ∀ i, Y i),
      (@ite ℝ (∃ i : ι, (C_sub i).decoder (fun j ↦ y j i) ≠ m i)
        (Classical.propDecidable _) 1 0) ≤
        ∑ i : ι, @ite ℝ ((C_sub i).decoder (fun j ↦ y j i) ≠ m i)
          (Classical.propDecidable _) 1 0 := fun m y ↦ by
    by_cases herr : ∃ i : ι, (C_sub i).decoder (fun j ↦ y j i) ≠ m i
    · rcases herr with ⟨i₀, hi₀⟩
      simp only [show ∃ i : ι, (C_sub i).decoder (fun j ↦ y j i) ≠ m i from ⟨i₀, hi₀⟩, ↓reduceIte]
      calc (1 : ℝ) = @ite ℝ ((C_sub i₀).decoder (fun j ↦ y j i₀) ≠ m i₀)
              (Classical.propDecidable _) 1 0 := by simp [hi₀]
        _ ≤ ∑ i : ι, @ite ℝ ((C_sub i).decoder (fun j ↦ y j i) ≠ m i)
              (Classical.propDecidable _) 1 0 :=
            Finset.single_le_sum (fun i _ ↦
              (by split_ifs <;> positivity :
                (0 : ℝ) ≤ @ite ℝ ((C_sub i).decoder (fun j ↦ y j i) ≠ m i)
                  (Classical.propDecidable _) 1 0)) (Finset.mem_univ i₀)
    · simp only [herr, ↓reduceIte]
      exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  have hle_sum :
      (∑ m : ∀ i, Fin (M i), ∑ y : Fin n → ∀ i, Y i,
        (@ite ℝ (∃ i : ι, (C_sub i).decoder (fun j ↦ y j i) ≠ m i)
          (Classical.propDecidable _) 1 0) *
          ∏ i : ι,
            (dmcExtend n (W.subchannel i) ((C_sub i).encoder (m i)) (fun j ↦ y j i)).toReal) ≤
      ∑ i : ι, ∑ m : ∀ i, Fin (M i), ∑ y : Fin n → ∀ i, Y i,
        (@ite ℝ ((C_sub i).decoder (fun j ↦ y j i) ≠ m i)
          (Classical.propDecidable _) 1 0) *
          ∏ k : ι,
            (dmcExtend n (W.subchannel k) ((C_sub k).encoder (m k)) (fun j ↦ y j k)).toReal := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hprod_nn : 0 ≤ ∏ k : ι,
        (dmcExtend n (W.subchannel k) ((C_sub k).encoder (m k)) (fun j ↦ y j k)).toReal :=
      Finset.prod_nonneg fun k _ ↦ ENNReal.toReal_nonneg
    simpa [Finset.sum_mul] using mul_le_mul_of_nonneg_right (hunion m y) hprod_nn
  refine (div_le_div_of_nonneg_right hle_sum (Nat.cast_nonneg _)).trans_eq ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [avgBlockError_def, Finset.sum_div]
  let eM : (∀ k : ι, Fin (M k)) ≃ Fin (M i) × (∀ k : {k : ι // k ≠ i}, Fin (M k.1)) :=
    Equiv.piSplitAt i (fun k ↦ Fin (M k))
  let eY : (Fin n → ∀ k : ι, Y k) ≃
      (Fin n → Y i) × (Fin n → ∀ k : {k : ι // k ≠ i}, Y k.1) :=
    { toFun := fun y ↦ (fun j ↦ y j i, fun j k ↦ y j k.1)
      invFun := fun p j k ↦ if h : k = i then h ▸ p.1 j else p.2 j ⟨k, h⟩
      left_inv := fun y ↦ by
        ext j k
        dsimp
        split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun p ↦ Prod.ext
        (funext fun j ↦ by simp)
        (funext fun j ↦ funext fun k ↦ by simp [k.2]) }
  rw [← eM.symm.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ (m_i : Fin (M i)) (m_rest : ∀ k : {k : ι // k ≠ i}, Fin (M k.1)),
      (∑ y : Fin n → ∀ k : ι, Y k,
        (@ite ℝ ((C_sub i).decoder (fun j ↦ y j i) ≠ eM.symm (m_i, m_rest) i)
          (Classical.propDecidable _) 1 0) *
          ∏ k : ι, (dmcExtend n (W.subchannel k)
            ((C_sub k).encoder (eM.symm (m_i, m_rest) k)) (fun j ↦ y j k)).toReal) =
      codeWordError (W.subchannel i) (C_sub i) m_i := fun m_i m_rest ↦ by
    rw [← eY.symm.sum_comp, Fintype.sum_prod_type]
    have hmi_eq : eM.symm (m_i, m_rest) i = m_i := by simp [eM]
    have hy_rest_sum : (∑ y_rest : Fin n → ∀ k : {k : ι // k ≠ i}, Y k.1,
        ∏ k : {k : ι // k ≠ i}, (dmcExtend n (W.subchannel k.1)
          ((C_sub k.1).encoder (m_rest k)) (fun j ↦ y_rest j k)).toReal) = 1 := by
      let eR : (∀ k : {k : ι // k ≠ i}, Fin n → Y k.1) ≃
          (Fin n → ∀ k : {k : ι // k ≠ i}, Y k.1) :=
        { toFun := fun g j k ↦ g k j
          invFun := fun g k j ↦ g j k
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← eR.sum_comp]
      dsimp [eR]
      symm
      calc (1 : ℝ) = ∏ k : {k : ι // k ≠ i},
              ∑ y_k : Fin n → Y k.1,
                (dmcExtend n (W.subchannel k.1) ((C_sub k.1).encoder (m_rest k)) y_k).toReal :=
            (Finset.prod_eq_one fun k _ ↦ PMF.sum_toReal_eq_one _).symm
        _ = ∑ g : ∀ k : {k : ι // k ≠ i}, Fin n → Y k.1,
              ∏ k : {k : ι // k ≠ i},
                (dmcExtend n (W.subchannel k.1) ((C_sub k.1).encoder (m_rest k)) (g k)).toReal :=
            Fintype.prod_sum (fun (k : {k : ι // k ≠ i}) (y_k : Fin n → Y k.1) ↦
              (dmcExtend n (W.subchannel k.1) ((C_sub k.1).encoder (m_rest k)) y_k).toReal)
    trans ∑ y_i : Fin n → Y i, ∑ y_rest : Fin n → ∀ k : {k : ι // k ≠ i}, Y k.1,
        (if (C_sub i).decoder y_i ≠ m_i then
            (dmcExtend n (W.subchannel i) ((C_sub i).encoder m_i) y_i).toReal else 0) *
          ∏ k : {k : ι // k ≠ i},
            (dmcExtend n (W.subchannel k.1) ((C_sub k.1).encoder (m_rest k))
              (fun j ↦ y_rest j k)).toReal
    · refine Finset.sum_congr rfl fun y_i _ ↦ Finset.sum_congr rfl fun y_rest _ ↦ ?_
      have hyi_eq : (fun j : Fin n ↦ eY.symm (y_i, y_rest) j i) = y_i := by
        ext j; simp [eY]
      have hrest_prod :
          (∏ k : {k : ι // k ≠ i}, (dmcExtend n (W.subchannel k.1)
            ((C_sub k.1).encoder (eM.symm (m_i, m_rest) k.1))
            (fun j ↦ eY.symm (y_i, y_rest) j k.1)).toReal) =
          ∏ k : {k : ι // k ≠ i}, (dmcExtend n (W.subchannel k.1)
            ((C_sub k.1).encoder (m_rest k)) (fun j ↦ y_rest j k)).toReal :=
        Finset.prod_congr rfl fun k _ ↦ by
          have hmk : eM.symm (m_i, m_rest) k.1 = m_rest k := by simp [eM, k.2]
          have hyk : (fun j : Fin n ↦ eY.symm (y_i, y_rest) j k.1) = fun j ↦ y_rest j k := by
            ext j; simp [eY, k.2]
          rw [hmk, hyk]
      rw [hyi_eq, Fintype.prod_eq_mul_prod_subtype_ne _ i, hmi_eq, hyi_eq, hrest_prod]
      by_cases hd : (C_sub i).decoder y_i ≠ m_i <;> simp [hd]
    simp_rw [← Finset.mul_sum, hy_rest_sum, mul_one]
    rw [codeWordError_def]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.sum_div, ← mul_div_assoc, hcard_msg]
  have hcard_split : (∏ k : ι, (M k : ℝ)) =
      (Fintype.card (∀ k : {k : ι // k ≠ i}, Fin (M k.1)) : ℝ) * (M i : ℝ) := by
    have he := Fintype.card_congr eM
    simp only [Fintype.card_pi, Fintype.card_fin, Fintype.card_prod] at he ⊢
    rw [mul_comm]
    exact_mod_cast he
  rw [hcard_split]
  have hrest_ne : (Fintype.card (∀ k : {k : ι // k ≠ i}, Fin (M k.1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_mul_left _ _ hrest_ne]

/-- Every rate tuple `R : ι → ℝ` with `0 ≤ R i` and `R i = 0 ∨ R i < infoCapacity (W.subchannel i)`
for all `i : ι` is `r`-achievable over `W.channel` whenever `G` admits an `r`-winning strategy
(`Proposition 2`). -/
theorem GameChannel.isAchievableCoopICRate_of_lt_infoCapacity
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (Y i)]
    {G : NonlocalGame ι Q A} (W : GameChannel (Y := Y) G.winningSet)
    {r : CooperationType} {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)}
    (hwin : IsWinningStrategy r G P)
    {R : ι → ℝ} (hR0 : ∀ i, 0 ≤ R i)
    (hRlt : ∀ i, R i = 0 ∨ R i < infoCapacity (W.subchannel i)) :
    IsAchievableCoopICRate r W.channel R := by
  have hsub : ∀ i : ι, IsAchievableAvgRate (W.subchannel i) (R i) := fun i ↦ by
    rcases hRlt i with h0 | hlt
    · rw [h0]
      exact (InformationTheory.isAchievableMaxRate_zero (W.subchannel i)).isAchievableAvgRate
    · exact InformationTheory.isAchievableAvgRate_of_lt_infoCapacity (hR0 i) hlt
  choose _ M C_sub hM herr using hsub
  have hsum_tendsto :
      Filter.Tendsto (fun n ↦ ∑ i : ι, avgBlockError (W.subchannel i) (C_sub i n))
        Filter.atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : ι, (0 : ℝ) := by simp
    rw [h0]
    refine Finset.induction_on (Finset.univ : Finset ι) (by simp) fun i s hi ih ↦ ?_
    simp only [Finset.sum_insert hi]
    simpa using (herr i).add ih
  refine ⟨hR0, fun n i ↦ M i n, fun n ↦ {
    encoder := gameCoopBlockEncoder (fun i ↦ (C_sub i n).encoder) P
    encoder_mem := gameCoopBlockEncoder_mem_cooperationSet _ hwin.1
    decoder := fun i y_i ↦ some ((C_sub i n).decoder y_i)
  }, fun n hn1 i ↦ hM i n hn1, ?_⟩
  refine squeeze_zero' ?_ ?_ hsum_tendsto
  · filter_upwards [Filter.eventually_ge_atTop 1] with n _
    exact icAvgBlockError_nonneg W.channel _ _
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    exact W.icAvgBlockError_gameCoopBlockEncoder_le hwin.2 (fun i ↦ (hM i n hn1).1)
      (fun i ↦ C_sub i n)

/-- The winning subchannel capacity vector `fun i ↦ infoCapacity (W.subchannel i)` belongs to
the cooperative capacity region `coopICCapacityRegion r W.channel` whenever `G` admits an
`r`-winning strategy. -/
theorem GameChannel.infoCapacity_subchannel_mem_coopICCapacityRegion
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (Y i)]
    {G : NonlocalGame ι Q A} (W : GameChannel (Y := Y) G.winningSet)
    {r : CooperationType} {P : DiscreteChannel (∀ i : ι, Q i) (∀ i : ι, A i)}
    (hwin : IsWinningStrategy r G P) :
    (fun i : ι ↦ infoCapacity (W.subchannel i)) ∈ coopICCapacityRegion r W.channel := by
  rw [coopICCapacityRegion_def, Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hε) zero_lt_one
  let R' : ι → ℝ := fun i ↦ max 0 (infoCapacity (W.subchannel i) - δ / 2)
  have hR'0 : ∀ i : ι, 0 ≤ R' i := fun i ↦ le_max_left 0 _
  have hR'lt : ∀ i : ι, R' i = 0 ∨ R' i < infoCapacity (W.subchannel i) := fun i ↦ by
    dsimp [R']
    rcases le_max_iff.mp (le_rfl : max 0 (infoCapacity (W.subchannel i) - δ / 2) ≤ _) with _ | _
    · rcases le_total (infoCapacity (W.subchannel i) - δ / 2) 0 with hle | hge
      · exact Or.inl (max_eq_left hle)
      · exact Or.inr ((max_eq_right hge).trans_lt (sub_lt_self _ (half_pos hδ)))
    · rcases le_total (infoCapacity (W.subchannel i) - δ / 2) 0 with hle | hge
      · exact Or.inl (max_eq_left hle)
      · exact Or.inr ((max_eq_right hge).trans_lt (sub_lt_self _ (half_pos hδ)))
  refine ⟨R', W.isAchievableCoopICRate_of_lt_infoCapacity hwin hR'0 hR'lt, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq]
  have hcap_nn : 0 ≤ infoCapacity (W.subchannel i) := infoCapacity_nonneg (W.subchannel i)
  have hR'_le : R' i ≤ infoCapacity (W.subchannel i) :=
    max_le hcap_nn (sub_le_self _ (half_pos hδ).le)
  have hR'_ge : infoCapacity (W.subchannel i) - δ / 2 ≤ R' i := le_max_right _ _
  rw [abs_of_nonneg (sub_nonneg.mpr hR'_le)]
  have hδ_le : δ / 2 ≤ ε / 4 := by
    have : δ ≤ ε / 2 := min_le_left _ _
    linarith
  linarith

private lemma GameChannel.sum_le_maxWinSumRate_of_mem_coopMACCapacityRegion'
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {Wset : Set ((∀ i : ι, Q i) × (∀ i : ι, A i))}
    (W : GameChannel (Y := Y) Wset) (hne : Wset.Nonempty) (r : CooperationType)
    {R : ι → ℝ} (hR : R ∈ coopMACCapacityRegion r W.channel) :
    (∑ i : ι, R i) ≤ W.maxWinSumRate := by
  have hach : ∀ R' : ι → ℝ, IsAchievableCoopMACRate r W.channel R' →
      (∑ i : ι, R' i) ≤ W.maxWinSumRate := by
    rintro R' ⟨_, M, C, hM, herr⟩
    have hev : ∀ᶠ n in Filter.atTop,
        (1 - macAvgBlockError W.channel (C n).encoder (C n).decoder) *
          (∑ i : ι, R' i) ≤ W.maxWinSumRate + 1 / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hM1 : ∀ i, 1 ≤ M n i := fun i ↦ (hM n hn1 i).1
      have hpe_le : macAvgBlockError W.channel (C n).encoder (C n).decoder ≤ 1 :=
        macAvgBlockError_le_one hM1 W.channel _ _
      have hfano := one_sub_macAvgBlockError_mul_sum_logb_le_of_bound hM1 W.channel
        (fun p ↦ W.channelMutualInfo_le_maxWinSumRate hne p) (C n).encoder (C n).decoder
      have hsumR : (∑ i : ι, R' i) ≤ (∑ i : ι, Real.logb 2 (M n i)) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ (le_div_iff₀ hn_pos).mp (hM n hn1 i).2
      calc (1 - macAvgBlockError W.channel (C n).encoder (C n).decoder) * (∑ i : ι, R' i)
          ≤ (1 - macAvgBlockError W.channel (C n).encoder (C n).decoder) *
              ((∑ i : ι, Real.logb 2 (M n i)) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsumR (sub_nonneg.mpr hpe_le)
        _ = ((1 - macAvgBlockError W.channel (C n).encoder (C n).decoder) *
              (∑ i : ι, Real.logb 2 (M n i))) / (n : ℝ) := (mul_div_assoc _ _ _).symm
        _ ≤ ((n : ℝ) * W.maxWinSumRate + 1) / (n : ℝ) :=
            div_le_div_of_nonneg_right hfano hn_pos.le
        _ = W.maxWinSumRate + 1 / (n : ℝ) := by
            rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
    have hlhs : Filter.Tendsto
        (fun n ↦ (1 - macAvgBlockError W.channel (C n).encoder (C n).decoder) *
          (∑ i : ι, R' i)) Filter.atTop (nhds (∑ i : ι, R' i)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub herr).mul_const (∑ i : ι, R' i)
    have hrhs : Filter.Tendsto (fun n : ℕ ↦ W.maxWinSumRate + 1 / (n : ℝ))
        Filter.atTop (nhds W.maxWinSumRate) := by
      simpa [one_div] using
        (tendsto_const_nhds (x := W.maxWinSumRate)).add tendsto_one_div_atTop_nhds_zero_nat
    exact le_of_tendsto_of_tendsto hlhs hrhs hev
  have hsum_cont : Continuous (fun R' : ι → ℝ ↦ ∑ i : ι, R' i) := by
    have haux : ∀ s : Finset ι, Continuous (fun R' : ι → ℝ ↦ ∑ i ∈ s, R' i) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuous_apply a).add ih
    exact haux Finset.univ
  exact closure_minimal (fun _ hA ↦ hach _ hA)
    (isClosed_le hsum_cont continuous_const) hR

/-- **Proposition 2 (DM-IC achievability, `Section III-C2`)**: if `G` admits an `r`-winning
strategy (`∃ P, IsWinningStrategy r G P`), then the $r$-cooperative sum capacity of any $G$-game
channel `W` equals the winning sum rate
$\sum_{i \in [K]} (\log_2 |\mathcal{Y}_i| - h_i^w)$. -/
theorem GameChannel.coopICSumCapacity_eq_maxWinSumRate
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {G : NonlocalGame ι Q A} (W : GameChannel (Y := Y) G.winningSet)
    {r : CooperationType} (hex : ∃ P, IsWinningStrategy r G P) :
    coopICSumCapacity r W.channel = W.maxWinSumRate := by
  obtain ⟨P, hwin⟩ := hex
  have hne : G.winningSet.Nonempty := by
    obtain ⟨q₀⟩ := (inferInstance : Nonempty (∀ i : ι, Q i))
    obtain ⟨a₀, ha₀⟩ := (P q₀).support_nonempty
    exact ⟨(q₀, a₀), gameWinProb_eq_one_iff_support.mp hwin.2 q₀ a₀ ha₀⟩
  refine le_antisymm (W.coopICSumCapacity_le_maxWinSumRate hne r) ?_
  have hbdd : BddAbove ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' coopICCapacityRegion r W.channel) :=
    ⟨W.maxWinSumRate, by
      rintro _ ⟨R, hR, rfl⟩
      exact W.sum_le_maxWinSumRate_of_mem_coopMACCapacityRegion' hne r
        (coopICCapacityRegion_subset_coopMACCapacityRegion r W.channel hR)⟩
  rw [W.maxWinSumRate_eq_sum_infoCapacity, coopICSumCapacity_def]
  exact le_csSup hbdd
    ⟨fun i ↦ infoCapacity (W.subchannel i),
      W.infoCapacity_subchannel_mem_coopICCapacityRegion hwin, rfl⟩

/-- **Proposition 2 (DM-MAC achievability, `Remark 1` + `Section III-C2`)**: if `G` admits an
`r`-winning strategy, then the $r$-cooperative DM-MAC sum capacity of any $G$-game channel `W`
also equals `W.maxWinSumRate`. -/
theorem GameChannel.coopMACSumCapacity_eq_maxWinSumRate
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {G : NonlocalGame ι Q A} (W : GameChannel (Y := Y) G.winningSet)
    {r : CooperationType} (hex : ∃ P, IsWinningStrategy r G P) :
    coopMACSumCapacity r W.channel = W.maxWinSumRate := by
  obtain ⟨P, hwin⟩ := hex
  have hne : G.winningSet.Nonempty := by
    obtain ⟨q₀⟩ := (inferInstance : Nonempty (∀ i : ι, Q i))
    obtain ⟨a₀, ha₀⟩ := (P q₀).support_nonempty
    exact ⟨(q₀, a₀), gameWinProb_eq_one_iff_support.mp hwin.2 q₀ a₀ ha₀⟩
  have hbdd : BddAbove ((fun R : ι → ℝ ↦ ∑ i : ι, R i) '' coopMACCapacityRegion r W.channel) :=
    ⟨W.maxWinSumRate, by
      rintro _ ⟨R, hR, rfl⟩
      exact W.sum_le_maxWinSumRate_of_mem_coopMACCapacityRegion' hne r hR⟩
  refine le_antisymm (W.coopMACSumCapacity_le_maxWinSumRate hne r) ?_
  rw [← W.coopICSumCapacity_eq_maxWinSumRate ⟨P, hwin⟩]
  exact coopICSumCapacity_le_coopMACSumCapacity r W.channel hbdd

end Achievability

/-! ### 3. Main Theorem (`Theorem 1`), uniform-noise separation, and $K \ge 2$ existence -/

section MainTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 1 (DM-IC sum-capacity enhancement, `Section III-C`)**: for any $r$-pseudo-telepathy
game `G` (`IsPseudoTelepathyGame r G`) and any $G$-game channel `W` whose winning subchannels have
unique uniform capacity-achieving input distributions (`Definition 3`, item 2), cooperative sum
capacity under resource `r` strictly exceeds classical cooperative sum capacity:
$\mathcal{C}_s^{\mathrm{C}}(P_{Y_{[K]} \mid X_{[K]}}^G) <
  \mathcal{C}_s^r(P_{Y_{[K]} \mid X_{[K]}}^G)$. -/
theorem GameChannel.coopICSumCapacity_classical_lt
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {G : NonlocalGame ι Q A} (W : GameChannel (Y := Y) G.winningSet)
    {r : CooperationType} (hG : IsPseudoTelepathyGame r G)
    (huniq : ∀ i : ι, optimalInputSet (W.subchannel i) = {PMF.uniformFintype (Q i)}) :
    coopICSumCapacity .classical W.channel < coopICSumCapacity r W.channel := by
  obtain ⟨⟨P, hwin⟩, hclass_lt⟩ := hG
  have hne : G.winningSet.Nonempty := by
    obtain ⟨q₀⟩ := (inferInstance : Nonempty (∀ i : ι, Q i))
    obtain ⟨a₀, ha₀⟩ := (P q₀).support_nonempty
    exact ⟨(q₀, a₀), gameWinProb_eq_one_iff_support.mp hwin.2 q₀ a₀ ha₀⟩
  calc coopICSumCapacity .classical W.channel
      < W.maxWinSumRate := W.coopICSumCapacity_classical_lt_maxWinSumRate hne hclass_lt huniq
    _ = coopICSumCapacity r W.channel := (W.coopICSumCapacity_eq_maxWinSumRate ⟨P, hwin⟩).symm

/-- **Theorem 1 (DM-MAC sum-capacity enhancement, `Remark 1` + `Section III-C`)**: under the
hypotheses of Theorem 1, $r$-cooperative DM-MAC sum capacity strictly exceeds classical cooperative
DM-MAC sum capacity:
$\mathcal{C}_s^{\mathrm{MAC}, \mathrm{C}}(P_{Y_{[K]} \mid X_{[K]}}^G) <
  \mathcal{C}_s^{\mathrm{MAC}, r}(P_{Y_{[K]} \mid X_{[K]}}^G)$. -/
theorem GameChannel.coopMACSumCapacity_classical_lt
    {Q A Y : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
    {G : NonlocalGame ι Q A} (W : GameChannel (Y := Y) G.winningSet)
    {r : CooperationType} (hG : IsPseudoTelepathyGame r G)
    (huniq : ∀ i : ι, optimalInputSet (W.subchannel i) = {PMF.uniformFintype (Q i)}) :
    coopMACSumCapacity .classical W.channel < coopMACSumCapacity r W.channel := by
  obtain ⟨⟨P, hwin⟩, hclass_lt⟩ := hG
  have hne : G.winningSet.Nonempty := by
    obtain ⟨q₀⟩ := (inferInstance : Nonempty (∀ i : ι, Q i))
    obtain ⟨a₀, ha₀⟩ := (P q₀).support_nonempty
    exact ⟨(q₀, a₀), gameWinProb_eq_one_iff_support.mp hwin.2 q₀ a₀ ha₀⟩
  calc coopMACSumCapacity .classical W.channel
      < W.maxWinSumRate := W.coopMACSumCapacity_classical_lt_maxWinSumRate hne hclass_lt huniq
    _ = coopMACSumCapacity r W.channel := (W.coopMACSumCapacity_eq_maxWinSumRate ⟨P, hwin⟩).symm

/-- **Section III-B1 + Theorem 1**: for any $r$-pseudo-telepathy game `G` with nontrivial question
alphabets (`2 ≤ Fintype.card (Q i)`) and any noise parameters $0 \le \eta_l < \eta_w \le 1$, the
parallel uniform-noise $G$-game channel `uniformNoiseGameChannel` exhibits a strict sum-capacity
enhancement under `r`-cooperation over classical cooperation:
$\mathcal{C}_s^{\mathrm{C}}(P^G) < \mathcal{C}_s^r(P^G)$. -/
theorem uniformNoiseGameChannel_coopICSumCapacity_classical_lt
    [Nonempty ι] {Q A : ι → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, DecidableEq (Q i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {G : NonlocalGame ι Q A} {r : CooperationType} (hG : IsPseudoTelepathyGame r G)
    (hcard : ∀ i, 2 ≤ Fintype.card (Q i))
    (η_w η_l : ℝ) (h0 : 0 ≤ η_l) (hlt : η_l < η_w) (h1 : η_w ≤ 1) :
    coopICSumCapacity .classical
        (uniformNoiseGameChannel G.winningSet hcard η_w η_l h0 hlt h1).channel <
      coopICSumCapacity r
        (uniformNoiseGameChannel G.winningSet hcard η_w η_l h0 hlt h1).channel := by
  refine
    (uniformNoiseGameChannel G.winningSet hcard η_w η_l h0 hlt h1).coopICSumCapacity_classical_lt
      hG fun i ↦ ?_
  exact optimalInputSet_depolarizingSubchannel_eq_singleton
    (h0.trans hlt.le) h1 (lt_of_le_of_lt h0 hlt) (hcard i)

/-- **Section III-C existential corollary (`2608_final.tex`, immediately following Theorem 1)**:
for every $K \ge 2$, there exists a $K$-party discrete memoryless interference channel $W$ with
finite nonempty input and output alphabets exhibiting a strict quantum sum-capacity advantage over
classical cooperation:
$\mathcal{C}_s^{\mathrm{C}}(W) < \mathcal{C}_s^{\mathrm{Q}}(W)$.
For $K = 2$, this is witnessed by the Mermin–Peres magic square game channel; for $K \ge 3$, it is
witnessed by the $K$-party parity game channel. -/
theorem exists_ic_quantum_sumCapacity_enhancement (K : ℕ) (hK : 2 ≤ K) :
    ∃ (X Y : Fin K → Type) (_ : ∀ i, Fintype (X i)) (_ : ∀ i, Nonempty (X i))
      (_ : ∀ i, Fintype (Y i)) (_ : ∀ i, Nonempty (Y i))
      (W : DiscreteChannel (∀ i : Fin K, X i) (∀ i : Fin K, Y i)),
      coopICSumCapacity .classical W < coopICSumCapacity .quantum W := by
  rcases eq_or_lt_of_le hK with rfl | hK3
  · let Wg := noiselessUniformGameChannel magicSquareGame.winningSet (fun _ ↦ by decide)
    refine ⟨fun _ ↦ Fin 3 × (Fin 3 → Fin 2), fun _ ↦ Fin 3,
      inferInstance, inferInstance, inferInstance, inferInstance, Wg.channel, ?_⟩
    exact uniformNoiseGameChannel_coopICSumCapacity_classical_lt
      isPseudoTelepathyGame_quantum_magicSquareGame (fun _ ↦ by decide) 1 0
      le_rfl zero_lt_one le_rfl
  · have _ : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    let Wg := noiselessUniformGameChannel (parityGame K).winningSet
      (fun _ ↦ by rw [Fintype.card_fin])
    refine ⟨fun _ ↦ Fin 2 × Fin 2, fun _ ↦ Fin 2,
      inferInstance, inferInstance, inferInstance, inferInstance, Wg.channel, ?_⟩
    exact uniformNoiseGameChannel_coopICSumCapacity_classical_lt
      (isPseudoTelepathyGame_quantum_parityGame hK3) (fun _ ↦ by rw [Fintype.card_fin]) 1 0
      le_rfl zero_lt_one le_rfl

end MainTheorem

end Papers.arxiv_2509_08219

end



