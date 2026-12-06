module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Berenbrink, Robert Elsässer, Tom
   Friedetzky, Hamed Hosseinpour, Dominik Kaaser, Peter Kling, Thomas Sauerwald, "(Almost)
   Perfect Discrete Iterative Load Balancing", arXiv:2510.15473 (v1),
   https://arxiv.org/abs/2510.15473. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15473.MainResults
public import Papers.arxiv_2510_15473.Model
public import Papers.arxiv_2510_15473.SpectralModels

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2510_15473.CollisionEvents
import Papers.arxiv_2510_15473.ProcessProperties

/-!
# Section 2.3 & Section 7: Spectral Gaps and Balancing Circuit Corollaries

Formalizes the spectral gap guarantees on connected graphs and the Balancing Circuit corollary
(Corollary 2, Eq. (2.3), `Camera-Ready-arXiv-long.tex:756, 2277-2282`) from Sections 2.3 and 7 of
`arXiv:2510.15473v1`:
1. Spectral gap strictly below `1` on connected graphs (`symSpectralParam_diffusionMatrix_lt_one`
   and `matrixSpectralParam_covering_lt_one`).
2. Balancing circuit model (Corollary 2, Eq. (2.3)):
   `IsBalancingCircuitModel.isGoodMatchingSeq`, `corBC_standard`, `corBC_hs`,
   `exists_corBC_standard`, `exists_corBC_hs`.

(Random matching and asynchronous model corollaries live in `RandomAsyncModels.lean`; joint
non-vacuity witnesses on `Measure.infinitePi` spaces live in `Witnesses.lean`.)

All proofs use standard Lean axioms only.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

open scoped BigOperators Matrix ENNReal InnerProductSpace

namespace Papers.arxiv_2510_15473

section SpectralGapOfConnected

private lemma sum_ite_adj_eq_nb {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (f : V → ℝ) :
    ∑ v : V, (if G.Adj u v then f v else 0) = ∑ v ∈ G.neighborFinset u, f v := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl

private lemma sum_nb_comm {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ) :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, f u v =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, f v u := by
  classical
  have h : ∀ g : V → V → ℝ, ∑ u : V, ∑ v ∈ G.neighborFinset u, g u v =
      ∑ u : V, ∑ v : V, (if G.Adj u v then g u v else 0) := fun g ↦
    Finset.sum_congr rfl fun u _ ↦ (sum_ite_adj_eq_nb G u (g u)).symm
  rw [h, h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [G.adj_comm]

private lemma const_of_adj_eq_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {y : V → ℝ} (hadj : ∀ u v : V, G.Adj u v → y u = y v) :
    ∀ u v : V, y u = y v := by
  intro u v
  obtain ⟨w⟩ := hconn.preconnected u v
  induction w with
  | nil => rfl
  | @cons a b _ hab _ ih => exact (hadj a b hab).trans ih

private lemma exists_adj_of_connected_card_ge_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) : ∃ u v : V, G.Adj u v := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨w⟩ := hconn.preconnected u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ b _ hab _ => exact ⟨u, b, hab⟩

private lemma symSpectralParam_lt_one_of_eig_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {B : Matrix V V ℝ} (hBds : B ∈ doublyStochastic ℝ V) (hBh : B.IsHermitian)
    (hne_neg : ∀ k : Fin (Fintype.card V), hBh.eigenvalues₀ k ≠ -1)
    (hker : ∀ y : V → ℝ, B *ᵥ y = y → ∀ u v : V, G.Adj u v → y u = y v) :
    symSpectralParam B < 1 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hnot_one : ∀ k : Fin (Fintype.card V), 0 < (k : ℕ) → |hBh.eigenvalues₀ k| < 1 := by
    intro k hkpos
    have hle1 := abs_eigenvalues₀_le_one_of_mem_doublyStochastic hBds hBh k
    refine lt_of_le_of_ne hle1 fun heq ↦ ?_
    have hk_eq : hBh.eigenvalues₀ k = 1 := by
      rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp heq with h1 | hm1
      · exact h1
      · exact absurd hm1 (hne_neg k)
    let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let i := eqv k
    let i₀ := eqv ⟨0, Fintype.card_pos⟩
    have hine : i ≠ i₀ := fun h ↦ by
      have hk0 : k = ⟨0, Fintype.card_pos⟩ := eqv.injective h
      exact (Nat.ne_of_gt hkpos) (congrArg Fin.val hk0)
    let y : V → ℝ := (hBh.eigenvectorBasis i).ofLp
    let y₀ : V → ℝ := (hBh.eigenvectorBasis i₀).ofLp
    have hy_eig : B *ᵥ y = y := by
      have h1 := hBh.mulVec_eigenvectorBasis i
      have h2 : hBh.eigenvalues i = hBh.eigenvalues₀ k := by
        dsimp [Matrix.IsHermitian.eigenvalues, i]
        exact congrArg hBh.eigenvalues₀ (eqv.symm_apply_apply k)
      rw [h2, hk_eq, one_smul] at h1
      exact h1
    have hy₀_eig : B *ᵥ y₀ = y₀ := by
      have h0 : hBh.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 :=
        eigenvalues₀_zero_eq_one_of_mem_doublyStochastic hBds hBh
      have h1 := hBh.mulVec_eigenvectorBasis i₀
      have h2 : hBh.eigenvalues i₀ = hBh.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
        dsimp [Matrix.IsHermitian.eigenvalues, i₀]
        exact congrArg hBh.eigenvalues₀ (eqv.symm_apply_apply ⟨0, Fintype.card_pos⟩)
      rw [h2, h0, one_smul] at h1
      exact h1
    have hy_const := const_of_adj_eq_of_connected hconn (hker y hy_eig)
    have hy₀_const := const_of_adj_eq_of_connected hconn (hker y₀ hy₀_eig)
    have hy_ne0 : y v₀ ≠ 0 := fun h ↦ by
      have h0 : hBh.eigenvectorBasis i = 0 := PiLp.ext fun w ↦ (hy_const w v₀).trans h
      exact hBh.eigenvectorBasis.orthonormal.ne_zero i h0
    have hy₀_ne0 : y₀ v₀ ≠ 0 := fun h ↦ by
      have h0 : hBh.eigenvectorBasis i₀ = 0 := PiLp.ext fun w ↦ (hy₀_const w v₀).trans h
      exact hBh.eigenvectorBasis.orthonormal.ne_zero i₀ h0
    have horth : ⟪hBh.eigenvectorBasis i, hBh.eigenvectorBasis i₀⟫_ℝ = 0 :=
      hBh.eigenvectorBasis.orthonormal.2 hine
    rw [PiLp.inner_apply] at horth
    have hsum_eq : ∑ v : V, inner ℝ (y v) (y₀ v) = (Fintype.card V : ℝ) * (y₀ v₀ * y v₀) := by
      calc ∑ v : V, inner ℝ (y v) (y₀ v)
          = ∑ _ : V, (y₀ v₀ * y v₀) := Finset.sum_congr rfl fun v _ ↦ by
              change y₀ v * y v = y₀ v₀ * y v₀
              rw [hy₀_const v v₀, hy_const v v₀]
        _ = (Fintype.card V : ℝ) * (y₀ v₀ * y v₀) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum_eq] at horth
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases mul_eq_zero.mp horth with hcard0 | hprod0
    · exact hn_ne hcard0
    · rcases mul_eq_zero.mp hprod0 with h0 | h1
      · exact hy₀_ne0 h0
      · exact hy_ne0 h1
  simp only [symSpectralParam_def, hBh, ↓reduceDIte]
  let idx : {i : Fin (Fintype.card V) // 0 < (i : ℕ)} := ⟨⟨1, by omega⟩, Nat.zero_lt_one⟩
  have : Nonempty {i : Fin (Fintype.card V) // 0 < (i : ℕ)} := ⟨idx⟩
  obtain ⟨kmax, _, hkmax⟩ := Finset.exists_max_image (Finset.univ : Finset
      {i : Fin (Fintype.card V) // 0 < (i : ℕ)})
    (fun k ↦ |hBh.eigenvalues₀ k.1|) ⟨idx, Finset.mem_univ idx⟩
  have hsup_le : (⨆ k : {i : Fin (Fintype.card V) // 0 < (i : ℕ)},
      |hBh.eigenvalues₀ k.1|) ≤ |hBh.eigenvalues₀ kmax.1| :=
    ciSup_le fun k ↦ hkmax k (Finset.mem_univ k)
  exact hsup_le.trans_lt (hnot_one kmax.1 kmax.2)

private lemma diffusionMatrix_quadForm_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 0 < Δ) (y : V → ℝ) :
    y ⬝ᵥ (diffusionMatrix G Δ *ᵥ y) =
      ∑ u : V, (1 - (G.degree u : ℝ) / (Δ : ℝ)) * y u ^ 2 +
        (1 / (4 * (Δ : ℝ))) * ∑ u : V, ∑ v ∈ G.neighborFinset u, (y u + y v) ^ 2 := by
  classical
  have hΔ_ne : (Δ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hΔ).ne'
  have hdir := diffusionMatrix_dirichlet_eq G Δ y
  have hdot : y ⬝ᵥ ((1 - diffusionMatrix G Δ) *ᵥ y) =
      (∑ u : V, y u ^ 2) - y ⬝ᵥ (diffusionMatrix G Δ *ᵥ y) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    simp [dotProduct, sq]
  have hquad : ∑ u : V, ∑ v ∈ G.neighborFinset u, (y u - y v) ^ 2 =
      2 * ∑ u : V, (G.degree u : ℝ) * y u ^ 2 -
        2 * ∑ u : V, ∑ v ∈ G.neighborFinset u, y u * y v := by
    have hexp : ∀ u v : V, (y u - y v) ^ 2 = y u ^ 2 + y v ^ 2 - 2 * (y u * y v) :=
      fun u v ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul, ← Finset.mul_sum]
    have hcomm := sum_nb_comm G (fun _ v ↦ y v ^ 2)
    simp_rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul] at hcomm
    rw [hcomm]
    ring
  have hquad_add : ∑ u : V, ∑ v ∈ G.neighborFinset u, (y u + y v) ^ 2 =
      2 * ∑ u : V, (G.degree u : ℝ) * y u ^ 2 +
        2 * ∑ u : V, ∑ v ∈ G.neighborFinset u, y u * y v := by
    have hexp : ∀ u v : V, (y u + y v) ^ 2 = y u ^ 2 + y v ^ 2 + 2 * (y u * y v) :=
      fun u v ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul, ← Finset.mul_sum]
    have hcomm := sum_nb_comm G (fun _ v ↦ y v ^ 2)
    simp_rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul] at hcomm
    rw [hcomm]
    ring
  have hsplit : ∑ u : V, (1 - (G.degree u : ℝ) / (Δ : ℝ)) * y u ^ 2 =
      (∑ u : V, y u ^ 2) - (1 / (Δ : ℝ)) * ∑ u : V, (G.degree u : ℝ) * y u ^ 2 := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hsplit, hquad_add]
  rw [hdot, hquad] at hdir
  have : y ⬝ᵥ (diffusionMatrix G Δ *ᵥ y) = (∑ u : V, y u ^ 2) -
      (1 / (2 * (Δ : ℝ))) * ((1 / 2 : ℝ) * (2 * ∑ u : V, (G.degree u : ℝ) * y u ^ 2 -
        2 * ∑ u : V, ∑ v ∈ G.neighborFinset u, y u * y v)) := by linarith
  rw [this]
  field_simp [hΔ_ne]
  ring

/-- On a connected graph with `|V| ≥ 2` and `∀ u, G.degree u ≤ Δ`, the diffusion matrix
`diffusionMatrix G Δ` satisfies `0 < Δ` and `symSpectralParam (diffusionMatrix G Δ) < 1`. -/
theorem symSpectralParam_diffusionMatrix_lt_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    {Δ : ℕ} (hdeg : ∀ u : V, G.degree u ≤ Δ) :
    0 < Δ ∧ symSpectralParam (diffusionMatrix G Δ) < 1 := by
  classical
  obtain ⟨u₀, v₀, huv⟩ := exists_adj_of_connected_card_ge_two hconn hn
  have hdeg_pos : 0 < G.degree u₀ := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v₀, (G.mem_neighborFinset u₀ v₀).mpr huv⟩
  have hΔ : 0 < Δ := lt_of_lt_of_le hdeg_pos (hdeg u₀)
  refine ⟨hΔ, ?_⟩
  let A := diffusionMatrix G Δ
  have hAds : A ∈ doublyStochastic ℝ V := diffusionMatrix_mem_doublyStochastic hΔ hdeg
  have hAh : A.IsHermitian := diffusionMatrix_isSymm G Δ
  have hpsd : ∀ y : V → ℝ, 0 ≤ y ⬝ᵥ (A *ᵥ y) := fun y ↦ by
    rw [show A = diffusionMatrix G Δ from rfl, diffusionMatrix_quadForm_eq G hΔ y]
    refine add_nonneg (Finset.sum_nonneg fun u _ ↦ mul_nonneg ?_ (sq_nonneg _)) (by positivity)
    have hdu : (G.degree u : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr (hdeg u)
    have hdiv : (G.degree u : ℝ) / (Δ : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hΔ)).mpr hdu
    linarith
  refine symSpectralParam_lt_one_of_eig_one hconn hn hAds hAh (fun k hm1 ↦ ?_)
      (fun y hy u v hadj ↦ ?_)
  · let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let i := eqv k
    have heig := hAh.eigenvalues_eq i
    have hsi : hAh.eigenvalues i = hAh.eigenvalues₀ k := by
      dsimp [Matrix.IsHermitian.eigenvalues, i]
      exact congrArg hAh.eigenvalues₀ (eqv.symm_apply_apply k)
    have hnn := hpsd (hAh.eigenvectorBasis i).ofLp
    simp only [RCLike.re_to_real, star_trivial] at heig
    linarith [hsi ▸ heig]
  · have hzero : y ⬝ᵥ ((1 - A) *ᵥ y) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hy, sub_self, dotProduct_zero]
    rw [show A = diffusionMatrix G Δ from rfl, diffusionMatrix_dirichlet_eq] at hzero
    have hc1 : (1 / (2 * (Δ : ℝ))) ≠ 0 := by positivity
    have hc2 : (1 / 2 : ℝ) ≠ 0 := by norm_num
    have hsum0 : ∑ a : V, ∑ b ∈ G.neighborFinset a, (y a - y b) ^ 2 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hc1)).resolve_left hc2
    have hpt0 : ∑ b ∈ G.neighborFinset u, (y u - y b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 u (Finset.mem_univ u)
    have hterm0 : (y u - y v) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hpt0 v
        ((G.mem_neighborFinset u v).mpr hadj)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm0)

private lemma vecMul_balancingMatrix_eq_self_of_norm_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : Subgraph G} (hM : M.IsMatching) {y : V → ℝ}
    (hnorm : ∑ v : V, ((y ᵥ* balancingMatrix M) v) ^ 2 = ∑ v : V, y v ^ 2) :
    y ᵥ* balancingMatrix M = y ∧ ∀ u v : V, M.Adj u v → y u = y v := by
  classical
  have hdrop := sum_sq_sub_sum_vecMul_balancingMatrix_sq hM y
  rw [hnorm, sub_self] at hdrop
  have hsum0 : ∑ u : V, ∑ v : V, (if M.Adj u v then (y u - y v) ^ 2 else 0) = 0 :=
    (mul_eq_zero.mp hdrop.symm).resolve_left (by norm_num)
  have hadj : ∀ u v : V, M.Adj u v → y u = y v := fun u v huv ↦ by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity).mp hsum0 u (Finset.mem_univ u)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
      split_ifs <;> positivity).mp h1 v (Finset.mem_univ v)
    simp only [huv, ↓reduceIte] at h2
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  refine ⟨funext fun w ↦ ?_, hadj⟩
  by_cases hw : w ∈ M.support
  · obtain ⟨u, hwu, huniq⟩ := matching_partner_exists_unique hM hw
    have huw : M.Adj u w := hwu.symm
    have hne : u ≠ w := (M.adj_sub huw).ne
    have hsum : ∑ a : V, y a * balancingMatrix M a w =
        y w * balancingMatrix M w w + y u * balancingMatrix M u w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩),
        Finset.sum_eq_zero fun b hb ↦ by
          have hbu : b ≠ u := (Finset.mem_erase.mp hb).1
          have hbw : b ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          have hnot : ¬M.Adj b w := fun h ↦ hbu (huniq b h.symm)
          rw [balancingMatrix_of_ne_of_not_adj hbw hnot, mul_zero],
        add_zero]
    simp only [Matrix.vecMul, dotProduct]
    rw [hsum, balancingMatrix_self_of_mem hw, balancingMatrix_of_adj huw, hadj u w huw]
    ring
  · have hsum : ∑ a : V, y a * balancingMatrix M a w = y w * balancingMatrix M w w :=
      Finset.sum_eq_single w (fun a _ haw ↦ by
        have hnot : ¬M.Adj a w := fun h ↦ hw ((Subgraph.mem_support M).mpr ⟨a, h.symm⟩)
        rw [balancingMatrix_of_ne_of_not_adj haw hnot, mul_zero]) (by simp)
    simp only [Matrix.vecMul, dotProduct]
    rw [hsum, balancingMatrix_self_of_not_mem hw, mul_one]

private lemma vecMul_matrixProd_eq_self_of_norm_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching)
    {y : V → ℝ} :
    ∀ k : ℕ, ∑ v : V, ((y ᵥ* matrixProd (fun s ↦ balancingMatrix (M s)) 1 k) v) ^ 2 =
        ∑ v : V, y v ^ 2 →
      y ᵥ* matrixProd (fun s ↦ balancingMatrix (M s)) 1 k = y ∧
        ∀ s, 1 ≤ s → s ≤ k → ∀ u v : V, (M s).Adj u v → y u = y v
  | 0, _ => by
    refine ⟨by simp, fun _ h1 h0 ↦ by omega⟩
  | k + 1, hnorm => by
    let P := fun r ↦ matrixProd (fun s ↦ balancingMatrix (M s)) 1 r
    have hPds : ∀ r, P r ∈ doublyStochastic ℝ V := fun r ↦
      matrixProd_mem_doublyStochastic (fun s ↦ balancingMatrix_mem_doublyStochastic (hM s)) 1 r
    have hstep : P (k + 1) = P k * balancingMatrix (M (k + 1)) :=
      matrixProd_succ_right _ (by omega : 1 ≤ k + 1)
    have hle1 : ∑ v : V, ((y ᵥ* P (k + 1)) v) ^ 2 ≤ ∑ v : V, ((y ᵥ* P k) v) ^ 2 := by
      rw [hstep, ← Matrix.vecMul_vecMul]
      exact sum_sq_vecMul_le_of_mem_doublyStochastic
        (balancingMatrix_mem_doublyStochastic (hM (k + 1))) _
    have hle2 : ∑ v : V, ((y ᵥ* P k) v) ^ 2 ≤ ∑ v : V, y v ^ 2 :=
      sum_sq_vecMul_le_of_mem_doublyStochastic (hPds k) y
    have hnorm_k : ∑ v : V, ((y ᵥ* P k) v) ^ 2 = ∑ v : V, y v ^ 2 :=
      le_antisymm hle2 (hnorm ▸ hle1)
    obtain ⟨ih_vec, ih_adj⟩ := vecMul_matrixProd_eq_self_of_norm_eq M hM k hnorm_k
    have hnorm_last : ∑ v : V, ((y ᵥ* balancingMatrix (M (k + 1))) v) ^ 2 =
        ∑ v : V, y v ^ 2 := by
      have h1 : y ᵥ* P (k + 1) = y ᵥ* balancingMatrix (M (k + 1)) := by
        rw [hstep, ← Matrix.vecMul_vecMul]; exact congrArg (· ᵥ* _) ih_vec
      rwa [← h1]
    obtain ⟨hlast_vec, hlast_adj⟩ :=
      vecMul_balancingMatrix_eq_self_of_norm_eq (hM (k + 1)) hnorm_last
    refine ⟨?_, fun s hs1 hs2 u v huv ↦ ?_⟩
    · change y ᵥ* P (k + 1) = y
      rw [hstep, ← Matrix.vecMul_vecMul]
      change (y ᵥ* P k) ᵥ* balancingMatrix (M (k + 1)) = y
      rw [ih_vec, hlast_vec]
    · rcases eq_or_lt_of_le hs2 with rfl | hlt
      · exact hlast_adj u v huv
      · exact ih_adj s hs1 (Nat.lt_succ_iff.mp hlt) u v huv

/-- For any finite matching sequence `M 1, ..., M Δ` covering all edges of a connected graph `G`
on `|V| ≥ 2` vertices, `matrixSpectralParam (matrixProd (balancingMatrix ∘ M) 1 Δ) < 1`. -/
theorem matrixSpectralParam_covering_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (M : ℕ → Subgraph G) (hM : ∀ s, (M s).IsMatching) (Δ : ℕ)
    (hcov : ∀ u v : V, G.Adj u v → ∃ s ∈ Finset.Icc 1 Δ, (M s).Adj u v) :
    matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ) < 1 := by
  let B := matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ
  have hBds : B ∈ doublyStochastic ℝ V :=
    matrixProd_mem_doublyStochastic (fun s ↦ balancingMatrix_mem_doublyStochastic (hM s)) 1 Δ
  have hBker : ∀ y : V → ℝ, ∑ v : V, ((y ᵥ* B) v) ^ 2 = ∑ v : V, y v ^ 2 →
      y ᵥ* B = y ∧ ∀ u v : V, G.Adj u v → y u = y v := fun y hnorm ↦ by
    obtain ⟨hvec, hadj_s⟩ := vecMul_matrixProd_eq_self_of_norm_eq M hM Δ hnorm
    refine ⟨hvec, fun u v huv ↦ ?_⟩
    obtain ⟨s, hs, hadj⟩ := hcov u v huv
    rw [Finset.mem_Icc] at hs
    exact hadj_s s hs.1 hs.2 u v hadj
  rw [matrixSpectralParam_def]
  split_ifs with hsymm
  · have hBh : B.IsHermitian := hsymm
    have hvec_eq : ∀ y : V → ℝ, y ᵥ* B = B *ᵥ y := fun y ↦ by
      ext v
      have hsym : ∀ u, B u v = B v u := fun u ↦ by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm v) u
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, hsym, mul_comm]
    refine symSpectralParam_lt_one_of_eig_one hconn hn hBds hBh (fun k hm1 ↦ ?_)
        (fun y hy ↦ ?_)
    · let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      let i := eqv k
      let y : V → ℝ := (hBh.eigenvectorBasis i).ofLp
      have hy_eig : B *ᵥ y = (-1 : ℝ) • y := by
        have h1 := hBh.mulVec_eigenvectorBasis i
        have h2 : hBh.eigenvalues i = hBh.eigenvalues₀ k := by
          dsimp [Matrix.IsHermitian.eigenvalues, i]
          exact congrArg hBh.eigenvalues₀ (eqv.symm_apply_apply k)
        rw [h2, hm1] at h1
        exact h1
      have hnorm : ∑ v : V, ((y ᵥ* B) v) ^ 2 = ∑ v : V, y v ^ 2 := by
        rw [hvec_eq, hy_eig]
        simp [Pi.smul_apply]
      obtain ⟨hvec, _⟩ := hBker y hnorm
      have hy_pos : y = (-1 : ℝ) • y := by rw [← hy_eig, ← hvec_eq, hvec]
      have hy0 : y = 0 := funext fun v ↦ by
        have hv := congrFun hy_pos v
        simp only [Pi.smul_apply, smul_eq_mul, neg_mul, one_mul] at hv
        rw [Pi.zero_apply]
        linarith
      exact hBh.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext fun v ↦ congrFun hy0 v)
    · have hnorm : ∑ v : V, ((y ᵥ* B) v) ^ 2 = ∑ v : V, y v ^ 2 := by rw [hvec_eq, hy]
      exact (hBker y hnorm).2
  · let C := B * Bᵀ
    have hCds : C ∈ doublyStochastic ℝ V :=
      (doublyStochastic ℝ V).mul_mem hBds (transpose_mem_doublyStochastic_iff.mpr hBds)
    have hCh : C.IsHermitian := Matrix.isSymm_mul_transpose_self B
    have hCdot : ∀ y : V → ℝ, y ⬝ᵥ (C *ᵥ y) = ∑ v : V, ((y ᵥ* B) v) ^ 2 := fun y ↦ by
      symm
      simp only [C, dotProduct, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply,
        Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    refine symSpectralParam_lt_one_of_eig_one hconn hn hCds hCh (fun k hm1 ↦ ?_)
        (fun y hy ↦ ?_)
    · let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      let i := eqv k
      have heig := hCh.eigenvalues_eq i
      have hsi : hCh.eigenvalues i = hCh.eigenvalues₀ k := by
        dsimp [Matrix.IsHermitian.eigenvalues, i]
        exact congrArg hCh.eigenvalues₀ (eqv.symm_apply_apply k)
      simp only [RCLike.re_to_real, star_trivial] at heig
      have hnn : 0 ≤ (hCh.eigenvectorBasis i).ofLp ⬝ᵥ (C *ᵥ (hCh.eigenvectorBasis i).ofLp) := by
        rw [hCdot]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [hsi ▸ heig]
    · have hnorm : ∑ v : V, ((y ᵥ* B) v) ^ 2 = ∑ v : V, y v ^ 2 := by
        rw [← hCdot y, hy]
        simp [dotProduct, sq]
      exact (hBker y hnorm).2

end SpectralGapOfConnected

section BalancingCircuitCorollary

private lemma iIndepFun_const_fun {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : ι → α) :
    iIndepFun (fun i (_ : Ω) ↦ f i) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hall : ∀ i ∈ S, f i ∈ sets i
  · have hinter : (⋂ i ∈ S, (fun (_ : Ω) ↦ f i) ⁻¹' sets i) = Set.univ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
      exact fun i hi ↦ hall i hi
    have hprod : ∏ i ∈ S, P ((fun (_ : Ω) ↦ f i) ⁻¹' sets i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [show (fun (_ : Ω) ↦ f i) ⁻¹' sets i = Set.univ by
          ext; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact hall i hi, measure_univ]
    rw [hinter, measure_univ, hprod]
  · push Not at hall
    obtain ⟨j, hjS, hjnot⟩ := hall
    have hinter : (⋂ i ∈ S, (fun (_ : Ω) ↦ f i) ⁻¹' sets i) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
        not_forall]; exact ⟨j, hjS, hjnot⟩
    have hj0 : P ((fun (_ : Ω) ↦ f j) ⁻¹' sets j) = 0 := by
      rw [show (fun (_ : Ω) ↦ f j) ⁻¹' sets j = ∅ by ext; simp [hjnot], measure_empty]
    rw [hinter, measure_empty, Finset.prod_eq_zero hjS hj0]

private lemma inv_log11_add_inv_card_le {V : Type*} [Fintype V]
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    (Real.log (Fintype.card V : ℝ) ^ 11)⁻¹ + (Fintype.card V : ℝ)⁻¹ ≤
      (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹ := by
  let x : ℝ := Real.log (Fintype.card V : ℝ)
  have hx14 : (10 ^ 14 : ℝ) ≤ x := hn
  have hx_pos : 0 < x := by linarith
  have hpoly := card_ge_poly14_of_le_log hn
  change (10 ^ 6 : ℝ) * x ^ 14 ≤ (Fintype.card V : ℝ) at hpoly
  have h1 : (x ^ 11)⁻¹ ≤ (1 / 2 : ℝ) * (x ^ 10)⁻¹ := by
    rw [show (1 / 2 : ℝ) * (x ^ 10)⁻¹ = (2 * x ^ 10)⁻¹ by ring]
    exact inv_anti₀ (by positivity) (by nlinarith [pow_pos hx_pos 10])
  have h2 : (Fintype.card V : ℝ)⁻¹ ≤ (1 / 2 : ℝ) * (x ^ 10)⁻¹ := by
    rw [show (1 / 2 : ℝ) * (x ^ 10)⁻¹ = (2 * x ^ 10)⁻¹ by ring]
    refine inv_anti₀ (by positivity) ?_
    have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ (by linarith)
    nlinarith [pow_pos hx_pos 10, show x ^ 14 = x ^ 10 * x ^ 4 by ring]
  linarith

private lemma pow_ceil_exp_le {lam r : ℝ} (b : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hr : 0 < r) :
    lam ^ Nat.ceil (b * Real.log r / (1 - lam)) ≤ r ^ (-b) := by
  let k := Nat.ceil (b * Real.log r / (1 - lam))
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hbase : lam ≤ Real.exp (-(1 - lam)) := by
    rw [show -(1 - lam) = lam - 1 by ring]
    linarith [Real.add_one_le_exp (lam - 1)]
  have hpow : lam ^ k ≤ Real.exp (-(1 - lam) * (k : ℝ)) :=
    (pow_le_pow_left₀ hlam0 hbase k).trans_eq (by rw [← Real.exp_nat_mul, mul_comm])
  have hceil : b * Real.log r / (1 - lam) ≤ (k : ℝ) := Nat.le_ceil _
  have hexp : -(1 - lam) * (k : ℝ) ≤ -b * Real.log r := by
    have hmul := mul_le_mul_of_nonneg_left hceil h1lam.le
    rw [mul_div_cancel₀ _ h1lam.ne'] at hmul
    linarith
  refine hpow.trans ((Real.exp_le_exp.mpr hexp).trans_eq ?_)
  rw [Real.rpow_def_of_pos hr, mul_comm (Real.log r) (-b)]

/-- Any balancing circuit model with spectral parameter `lam < 1` induces a `(τg, τl)`-good
matching sequence (wrt any probability measure `P`) with
`τg = (⌈7 * log n / (1 - lam)⌉ + 1) * Δ` and `τl = (⌈11 * log log n / (1 - lam)⌉ + 1) * Δ`. -/
theorem IsBalancingCircuitModel.isGoodMatchingSeq {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
    {M : ℕ → Subgraph G} {Δ : ℕ} (hM : IsBalancingCircuitModel M Δ)
    (hlam : matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ) < 1)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    let lam := matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ)
    let τg := (Nat.ceil (7 * Real.log n / (1 - lam)) + 1) * Δ
    let τl := (Nat.ceil (11 * Real.log (Real.log n) / (1 - lam)) + 1) * Δ
    IsGoodMatchingSeq (fun s _ ↦ M s) τg τl P := by
  intro n lam τg τl
  have hMr := (isBalancingCircuitModel_iff M Δ).mp hM
  have h3 := three_le_card_of_le_log hn
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : 0 < n := by dsimp only [n]; positivity
  have hlog_pos : 0 < Real.log n := by linarith [hn]
  have hlam0 : 0 ≤ lam := matrixSpectralParam_nonneg _
  rw [isGoodMatchingSeq_iff]
  refine ⟨(isMarginallyGoodMatchingSeq_iff _ _ _ _).mpr ⟨fun t ↦ ?_, fun t u ↦ ?_⟩,
    iIndepFun_const_fun M, fun t _ ↦ hMr.2.1 t, fun _ ↦ measurable_const⟩
  · have hdet : ∀ ω : Ω, ∀ u : V, rowDistSqUniform
        (matrixProd (fun s ↦ balancingMatrix (M s)) (t + 1) (t + τg)) u ≤ (n ^ 7)⁻¹ :=
      fun _ u ↦ by
        refine (rowDistSqUniform_balancingCircuit_shift_le hM t _ u).trans ?_
        exact (pow_ceil_exp_le 7 hlam0 hlam hn_pos).trans_eq (by
          rw [show -(7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
            Real.rpow_natCast])
    rw [show {ω : Ω | ∀ u : V, rowDistSqUniform
        (matrixProd (fun s ↦ balancingMatrix (M s)) (t + 1) (t + τg)) u ≤
          ((Fintype.card V : ℝ) ^ 7)⁻¹} = Set.univ from Set.eq_univ_of_forall hdet,
      probReal_univ]
    linarith [show (0 : ℝ) ≤ (n ^ 3)⁻¹ by positivity]
  · have hdet : ∀ ω : Ω, rowNormSq
        (matrixProd (fun s ↦ balancingMatrix (M s)) (t + 1) (t + τl)) u ≤
          (Real.log n ^ 10)⁻¹ := fun _ ↦ by
      have hds := matrixProd_mem_doublyStochastic
        (fun s ↦ balancingMatrix_mem_doublyStochastic (hMr.2.1 s)) (t + 1) (t + τl)
      have hnorm := rowDistSqUniform_eq_rowNormSq_sub_inv hds u
      have hdist : rowDistSqUniform (matrixProd (fun s ↦ balancingMatrix (M s)) (t + 1)
          (t + τl)) u ≤ (Real.log n ^ 11)⁻¹ := by
        refine (rowDistSqUniform_balancingCircuit_shift_le hM t _ u).trans ?_
        exact (pow_ceil_exp_le 11 hlam0 hlam hlog_pos).trans_eq (by
          rw [show -(11 : ℝ) = -((11 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlog_pos.le,
            Real.rpow_natCast])
      have hcomb := inv_log11_add_inv_card_le hn
      change rowDistSqUniform _ u = rowNormSq _ u - n⁻¹ at hnorm
      linarith
    rw [show {ω : Ω | rowNormSq
        (matrixProd (fun s ↦ balancingMatrix (M s)) (t + 1) (t + τl)) u ≤
          (Real.log (Fintype.card V : ℝ) ^ 10)⁻¹} = Set.univ from Set.eq_univ_of_forall hdet,
      probReal_univ]
    linarith [show (0 : ℝ) ≤ (Real.log n ^ 11)⁻¹ by positivity]

private lemma large_n_thresholds_concrete {δ n : ℝ} (hδ0 : 0 < δ)
    (hcard : Real.exp (Real.exp (20 / δ + 64 / δ ^ 2 + 33)) ≤ n) :
    10 ^ 14 ≤ Real.log n ∧ 20 ≤ δ * Real.log (Real.log n) ∧
      32 * Real.log (Real.log n) ≤ Real.log n ^ δ := by
  let B : ℝ := 20 / δ + 64 / δ ^ 2 + 33
  have hn_pos : 0 < n := lt_of_lt_of_le (Real.exp_pos _) hcard
  have hlog_ge : Real.exp B ≤ Real.log n := (Real.le_log_iff_exp_le hn_pos).mpr hcard
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (Real.exp_pos _) hlog_ge
  have hy_ge : B ≤ Real.log (Real.log n) := (Real.le_log_iff_exp_le hlog_pos).mpr hlog_ge
  have hn14 : 10 ^ 14 ≤ Real.log n := by
    have h33 : (33 : ℝ) ≤ Real.log (Real.log n) := by
      have : 0 ≤ 20 / δ + 64 / δ ^ 2 := by positivity
      linarith [hy_ge]
    have hexp14 : (10 ^ 14 : ℝ) ≤ Real.exp 33 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (10 ^ 14 : ℝ) ≤ (2.7 : ℝ) ^ (33 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (33 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 33
        _ = Real.exp 33 := by rw [← Real.exp_nat_mul]; norm_num
    exact hexp14.trans ((Real.exp_le_exp.mpr h33).trans_eq (Real.exp_log hlog_pos))
  have hy_pos : 0 < Real.log (Real.log n) := by linarith [real_twenty_eight_lt_log hn14]
  have hδ_ll : 20 ≤ δ * Real.log (Real.log n) := by
    have h1 : 20 / δ ≤ Real.log (Real.log n) := by
      have : 0 ≤ 64 / δ ^ 2 + 33 := by positivity
      linarith [hy_ge]
    exact (div_le_iff₀ hδ0).mp h1 |>.trans_eq (mul_comm _ _)
  have hδ_dom : 32 * Real.log (Real.log n) ≤ Real.log n ^ δ := by
    rw [Real.rpow_def_of_pos hlog_pos, mul_comm (Real.log (Real.log n)) δ]
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ δ * Real.log (Real.log n) by positivity) 3
    have hterm : (δ * Real.log (Real.log n)) ^ 2 / (Nat.factorial 2 : ℝ) ≤
        Real.exp (δ * Real.log (Real.log n)) :=
      (Finset.single_le_sum (fun j _ ↦ div_nonneg (pow_nonneg (by positivity) j)
        (Nat.cast_nonneg (Nat.factorial j))) (Finset.mem_range.mpr (by decide))).trans hsum
    have h64 : 64 / δ ^ 2 ≤ Real.log (Real.log n) := by
      have : 0 ≤ 20 / δ + 33 := by positivity
      linarith [hy_ge]
    have hmul : 64 ≤ δ ^ 2 * Real.log (Real.log n) :=
      (div_le_iff₀ (sq_pos_of_pos hδ0)).mp h64 |>.trans_eq (mul_comm _ _)
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac2] at hterm
    have h32 : 32 * Real.log (Real.log n) ≤ (δ * Real.log (Real.log n)) ^ 2 / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hmul hy_pos.le]
    exact h32.trans hterm
  exact ⟨hn14, hδ_ll, hδ_dom⟩

private lemma bc_time_bound {n K lam : ℝ} {Δ : ℕ} (hn_pos : 0 < n) (hK : 1 ≤ K)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hn : 10 ^ 14 ≤ Real.log n) :
    let τg : ℕ := (Nat.ceil (7 * Real.log n / (1 - lam)) + 1) * Δ
    let τl : ℕ := (Nat.ceil (11 * Real.log (Real.log n) / (1 - lam)) + 1) * Δ
    Real.log (K * n) / Real.log n * (τg : ℝ) +
        Real.log n / Real.log (Real.log n) * (τl : ℝ) ≤
      22 * ((Δ : ℝ) * Real.log (K * n) / (1 - lam)) := by
  intro τg τl
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hlog_pos : 0 < Real.log n := by linarith
  have hll : 28 < Real.log (Real.log n) := real_twenty_eight_lt_log hn
  have hll_pos : 0 < Real.log (Real.log n) := by linarith
  have hlog_kn_le : Real.log n ≤ Real.log (K * n) :=
    Real.log_le_log hn_pos (le_mul_of_one_le_left hn_pos.le hK)
  have hlog_kn_pos : 0 < Real.log (K * n) := hlog_pos.trans_le hlog_kn_le
  have hinv_ge : 1 ≤ 1 / (1 - lam) := (one_le_div h1lam).mpr (by linarith)
  have h2_log : 2 ≤ Real.log n / (1 - lam) := by
    rw [div_eq_mul_inv, ← one_div]; nlinarith [hn, hinv_ge]
  have h2_ll : 2 ≤ Real.log (Real.log n) / (1 - lam) := by
    rw [div_eq_mul_inv, ← one_div]; nlinarith [hll, hinv_ge]
  have hceil_g : (Nat.ceil (7 * Real.log n / (1 - lam)) : ℝ) + 1 ≤
      8 * Real.log n / (1 - lam) := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 7 * Real.log n / (1 - lam) by positivity)
    have hsplit : 8 * Real.log n / (1 - lam) =
        7 * Real.log n / (1 - lam) + Real.log n / (1 - lam) := by ring
    linarith
  have hceil_l : (Nat.ceil (11 * Real.log (Real.log n) / (1 - lam)) : ℝ) + 1 ≤
      12 * Real.log (Real.log n) / (1 - lam) := by
    have hlt := Nat.ceil_lt_add_one
      (show 0 ≤ 11 * Real.log (Real.log n) / (1 - lam) by positivity)
    have hsplit : 12 * Real.log (Real.log n) / (1 - lam) =
        11 * Real.log (Real.log n) / (1 - lam) + Real.log (Real.log n) / (1 - lam) := by ring
    linarith
  have hτg_bd : (τg : ℝ) ≤ (8 * Real.log n / (1 - lam)) * (Δ : ℝ) := by
    dsimp only [τg]; push_cast
    exact mul_le_mul_of_nonneg_right hceil_g (Nat.cast_nonneg Δ)
  have hτl_bd : (τl : ℝ) ≤ (12 * Real.log (Real.log n) / (1 - lam)) * (Δ : ℝ) := by
    dsimp only [τl]; push_cast
    exact mul_le_mul_of_nonneg_right hceil_l (Nat.cast_nonneg Δ)
  have hterm1 : Real.log (K * n) / Real.log n * (τg : ℝ) ≤
      8 * ((Δ : ℝ) * Real.log (K * n) / (1 - lam)) := by
    calc Real.log (K * n) / Real.log n * (τg : ℝ)
        ≤ Real.log (K * n) / Real.log n * ((8 * Real.log n / (1 - lam)) * (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left hτg_bd (by positivity)
      _ = 8 * ((Δ : ℝ) * Real.log (K * n) / (1 - lam)) := by
          field_simp [hlog_pos.ne', h1lam.ne']
  have hterm2 : Real.log n / Real.log (Real.log n) * (τl : ℝ) ≤
      12 * ((Δ : ℝ) * Real.log (K * n) / (1 - lam)) := by
    calc Real.log n / Real.log (Real.log n) * (τl : ℝ)
        ≤ Real.log n / Real.log (Real.log n) *
            ((12 * Real.log (Real.log n) / (1 - lam)) * (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left hτl_bd (by positivity)
      _ = 12 * ((Δ : ℝ) * Real.log n / (1 - lam)) := by
          field_simp [hll_pos.ne', h1lam.ne']
      _ ≤ 12 * ((Δ : ℝ) * Real.log (K * n) / (1 - lam)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_kn_le (by positivity))
            h1lam.le
  have hnn : 0 ≤ (Δ : ℝ) * Real.log (K * n) / (1 - lam) := by positivity
  linarith

/-- Corollary 2 (Eq. (2.3), `Camera-Ready-arXiv-long.tex:756, 2277-2282`) for `standardRun` under
explicit large-`n` thresholds. -/
theorem corBC_standard {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    {M : ℕ → Subgraph G} {Δ : ℕ} (hM : IsBalancingCircuitModel M Δ)
    (hlam : matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ) < 1)
    {P : Measure Ω} [IsProbabilityMeasure P] {sCoins : ℕ → Sym2 V → Ω → Bool}
    (hs : IsFairStandardCoinProcess (fun s _ ↦ M s) sCoins P)
    (x₀ : V → ℕ) {K : ℝ} (hK : 1 ≤ K) (hx₀ : natDiscr x₀ ≤ K)
    {c : ℝ} (hc0 : 0 < c) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hδ_ll : min (c / 4) (1 / 4) * Real.log (Real.log (Fintype.card V : ℝ)) ≥ 20)
    (hδ_dom : 32 * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      Real.log (Fintype.card V : ℝ) ^ min (c / 4) (1 / 4)) :
    let n := (Fintype.card V : ℝ)
    let lam := matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ)
    let δ := min (c / 4) (1 / 4)
    let C := 22 * max (15 : ℝ) (12 + 5 / δ)
    ∃ τ : ℕ,
      (τ : ℝ) ≤ C * ((Δ : ℝ) * Real.log (K * n) / (1 - lam)) ∧
      P.real {ω | natDiscr (standardRun M ((isBalancingCircuitModel_iff M Δ).mp hM).2.1
          (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 4} ≥
        1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
      P.real {ω | natDiscr (standardRun M ((isBalancingCircuitModel_iff M Δ).mp hM).2.1
          (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 3} ≥
        1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  intro n lam δ C
  have h3 := three_le_card_of_le_log hn
  have hn_pos : 0 < n := by dsimp only [n]; positivity
  have hM_good := IsBalancingCircuitModel.isGoodMatchingSeq hM hlam P hn
  obtain ⟨τ, hτ_bd, h4, h3_p⟩ :=
    mainResult_standard hM_good hs x₀ hK hx₀ hc0 hn hδ_ll hδ_dom
  have htime := bc_time_bound hn_pos hK (matrixSpectralParam_nonneg _) hlam hn (Δ := Δ)
  have hC₀ : (0 : ℝ) ≤ max (15 : ℝ) (12 + 5 / δ) := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨τ, ?_, h4, h3_p⟩
  calc (τ : ℝ)
      ≤ max (15 : ℝ) (12 + 5 / δ) * (Real.log (K * n) / Real.log n *
          ((Nat.ceil (7 * Real.log n / (1 - lam)) + 1) * Δ : ℕ) +
          Real.log n / Real.log (Real.log n) *
            ((Nat.ceil (11 * Real.log (Real.log n) / (1 - lam)) + 1) * Δ : ℕ)) := hτ_bd
    _ ≤ max (15 : ℝ) (12 + 5 / δ) * (22 * ((Δ : ℝ) * Real.log (K * n) / (1 - lam))) :=
        mul_le_mul_of_nonneg_left htime hC₀
    _ = C * ((Δ : ℝ) * Real.log (K * n) / (1 - lam)) := by dsimp only [C]; ring

/-- Corollary 2 (Eq. (2.3), `Camera-Ready-arXiv-long.tex:756, 2277-2282`) for `hsRun` under explicit
large-`n` thresholds. -/
theorem corBC_hs {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T] [MeasurableSpace Ω]
    {G : SimpleGraph V} [MeasurableSpace (Subgraph G)] [MeasurableSingletonClass (Subgraph G)]
    {M : ℕ → Subgraph G} {Δ : ℕ} (hM : IsBalancingCircuitModel M Δ)
    (hlam : matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ) < 1)
    {P : Measure Ω} [IsProbabilityMeasure P] {coins : ℕ → Sym2 V → ℕ → Ω → Bool}
    (hc : IsFairCoinProcess (fun s _ ↦ M s) coins P)
    {cfg₀ : TokenConfig V T} (hvalid : IsValidConfig cfg₀)
    {K : ℝ} (hK : 1 ≤ K) (hdiscr : natDiscr cfg₀.load ≤ K)
    {c : ℝ} (hc0 : 0 < c) (hn : 10 ^ 14 ≤ Real.log (Fintype.card V : ℝ))
    (hδ_ll : min (c / 4) (1 / 4) * Real.log (Real.log (Fintype.card V : ℝ)) ≥ 20)
    (hδ_dom : 32 * Real.log (Real.log (Fintype.card V : ℝ)) ≤
      Real.log (Fintype.card V : ℝ) ^ min (c / 4) (1 / 4)) :
    let n := (Fintype.card V : ℝ)
    let lam := matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ)
    let δ := min (c / 4) (1 / 4)
    let C := 22 * max (15 : ℝ) (12 + 5 / δ)
    ∃ τ : ℕ,
      (τ : ℝ) ≤ C * ((Δ : ℝ) * Real.log (K * n) / (1 - lam)) ∧
      P.real {ω | natDiscr (hsRun M ((isBalancingCircuitModel_iff M Δ).mp hM).2.1
          (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 4} ≥
        1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
      P.real {ω | natDiscr (hsRun M ((isBalancingCircuitModel_iff M Δ).mp hM).2.1
          (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 3} ≥
        1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  intro n lam δ C
  have h3 := three_le_card_of_le_log hn
  have hn_pos : 0 < n := by dsimp only [n]; positivity
  have hM_good := IsBalancingCircuitModel.isGoodMatchingSeq hM hlam P hn
  obtain ⟨τ, hτ_bd, h4, h3_p⟩ :=
    mainResult_hs hM_good hc hvalid hK hdiscr hc0 hn hδ_ll hδ_dom
  have htime := bc_time_bound hn_pos hK (matrixSpectralParam_nonneg _) hlam hn (Δ := Δ)
  have hC₀ : (0 : ℝ) ≤ max (15 : ℝ) (12 + 5 / δ) := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨τ, ?_, h4, h3_p⟩
  calc (τ : ℝ)
      ≤ max (15 : ℝ) (12 + 5 / δ) * (Real.log (K * n) / Real.log n *
          ((Nat.ceil (7 * Real.log n / (1 - lam)) + 1) * Δ : ℕ) +
          Real.log n / Real.log (Real.log n) *
            ((Nat.ceil (11 * Real.log (Real.log n) / (1 - lam)) + 1) * Δ : ℕ)) := hτ_bd
    _ ≤ max (15 : ℝ) (12 + 5 / δ) * (22 * ((Δ : ℝ) * Real.log (K * n) / (1 - lam))) :=
        mul_le_mul_of_nonneg_left htime hC₀
    _ = C * ((Δ : ℝ) * Real.log (K * n) / (1 - lam)) := by dsimp only [C]; ring

/-- Asymptotic `O(...)` statement of Corollary 2 (`Camera-Ready-arXiv-long.tex:2277-2282`) for
`standardRun`. -/
theorem exists_corBC_standard {c : ℝ} (hc0 : 0 < c) :
    ∃ C > 0, ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
        {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
        [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Subgraph G} {Δ : ℕ}
        (hM : IsBalancingCircuitModel M Δ),
        matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ) < 1 →
        ∀ {P : Measure Ω} [IsProbabilityMeasure P] {sCoins : ℕ → Sym2 V → Ω → Bool},
        IsFairStandardCoinProcess (fun s _ ↦ M s) sCoins P →
        ∀ (x₀ : V → ℕ) {K : ℝ}, 1 ≤ K → natDiscr x₀ ≤ K → n₀ ≤ Fintype.card V →
        let n := (Fintype.card V : ℝ)
        let lam := matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ)
        ∃ τ : ℕ,
          (τ : ℝ) ≤ C * ((Δ : ℝ) * Real.log (K * n) / (1 - lam)) ∧
          P.real {ω | natDiscr (standardRun M ((isBalancingCircuitModel_iff M Δ).mp hM).2.1
              (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 4} ≥
            1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
          P.real {ω | natDiscr (standardRun M ((isBalancingCircuitModel_iff M Δ).mp hM).2.1
              (fun s e ↦ sCoins s e ω) x₀ τ) ≤ 3} ≥
            1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  let δ := min (c / 4) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  let C := 22 * max (15 : ℝ) (12 + 5 / δ)
  have hC0 : 0 < C := by positivity
  let n₀ := Nat.ceil (Real.exp (Real.exp (20 / δ + 64 / δ ^ 2 + 33))) + 16
  refine ⟨C, hC0, n₀, Nat.le_add_left _ _, ?_⟩
  intro V Ω _ _ _ G _ _ M Δ hM hlam P _ sCoins hs x₀ K hK hx₀ hcard
  have hle : Real.exp (Real.exp (20 / δ + 64 / δ ^ 2 + 33)) ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 16) hcard)
  obtain ⟨hn14, hδ_ll, hδ_dom⟩ := large_n_thresholds_concrete hδ0 hle
  exact corBC_standard hM hlam hs x₀ hK hx₀ hc0 hn14 hδ_ll hδ_dom

/-- Asymptotic `O(...)` statement of Corollary 2 (`Camera-Ready-arXiv-long.tex:2277-2282`) for
`hsRun`. -/
theorem exists_corBC_hs {c : ℝ} (hc0 : 0 < c) :
    ∃ C > 0, ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ {V T Ω : Type*} [Fintype V] [DecidableEq V] [Fintype T] [MeasurableSpace Ω]
        {G : SimpleGraph V} [MeasurableSpace (Subgraph G)]
        [MeasurableSingletonClass (Subgraph G)] {M : ℕ → Subgraph G} {Δ : ℕ}
        (hM : IsBalancingCircuitModel M Δ),
        matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ) < 1 →
        ∀ {P : Measure Ω} [IsProbabilityMeasure P] {coins : ℕ → Sym2 V → ℕ → Ω → Bool},
        IsFairCoinProcess (fun s _ ↦ M s) coins P →
        ∀ {cfg₀ : TokenConfig V T}, IsValidConfig cfg₀ →
        ∀ {K : ℝ}, 1 ≤ K → natDiscr cfg₀.load ≤ K → n₀ ≤ Fintype.card V →
        let n := (Fintype.card V : ℝ)
        let lam := matrixSpectralParam (matrixProd (fun s ↦ balancingMatrix (M s)) 1 Δ)
        ∃ τ : ℕ,
          (τ : ℝ) ≤ C * ((Δ : ℝ) * Real.log (K * n) / (1 - lam)) ∧
          P.real {ω | natDiscr (hsRun M ((isBalancingCircuitModel_iff M Δ).mp hM).2.1
              (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 4} ≥
            1 - Real.exp (-(1 / 200 : ℝ) * (Real.log n / Real.log (Real.log n))) ∧
          P.real {ω | natDiscr (hsRun M ((isBalancingCircuitModel_iff M Δ).mp hM).2.1
              (fun s e h ↦ coins s e h ω) cfg₀ τ).load ≤ 3} ≥
            1 - Real.exp (-(Real.log n) ^ (1 - c)) := by
  let δ := min (c / 4) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  let C := 22 * max (15 : ℝ) (12 + 5 / δ)
  have hC0 : 0 < C := by positivity
  let n₀ := Nat.ceil (Real.exp (Real.exp (20 / δ + 64 / δ ^ 2 + 33))) + 16
  refine ⟨C, hC0, n₀, Nat.le_add_left _ _, ?_⟩
  intro V T Ω _ _ _ _ G _ _ M Δ hM hlam P _ coins hc cfg₀ hvalid K hK hdiscr hcard
  have hle : Real.exp (Real.exp (20 / δ + 64 / δ ^ 2 + 33)) ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_add_right _ 16) hcard)
  obtain ⟨hn14, hδ_ll, hδ_dom⟩ := large_n_thresholds_concrete hδ0 hle
  exact corBC_hs hM hlam hc hvalid hK hdiscr hc0 hn14 hδ_ll hδ_dom

end BalancingCircuitCorollary

end Papers.arxiv_2510_15473
