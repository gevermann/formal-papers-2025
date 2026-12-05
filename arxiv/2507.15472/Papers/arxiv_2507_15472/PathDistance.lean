/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Gupta, Gargi Lather, R. Balaji,
   "Trees with extremal Laplacian eigenvalue multiplicity", arXiv:2507.15472v1,
   https://arxiv.org/abs/2507.15472, DOI: https://doi.org/10.1016/j.disc.2026.115314.
   Original paper copyright (c) 2025 Vinayak Gupta, Gargi Lather, R. Balaji, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.TreeLaplacian

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Path Cosine Zero Propagation and Pendant-to-Major Distance Congruences

This module establishes the path-distance and modular congruence primitives needed for the
characterization of trees having a Laplacian eigenvalue of multiplicity $|\mathbf{p}(T)| - 1$:

1. **Neumann cosine zero propagation along paths**: modular zero propagation along
   `SimpleGraph.pathGraph` eigenvectors of odd-denominator rational mode
   (`Papers.«arxiv-2507.15472».pathLaplacianCosVec_eq_zero_iff_of_dist_modEq`, using
   `SimpleGraph.dist_pathGraph` from `PaperLib.Combinatorics.SimpleGraph.GraphBurning`), and
   explicit path and induced-geodesic eigenvector constructions vanishing at a prescribed internal
   vertex (`Papers.«arxiv-2507.15472».exists_mem_laplacianEigenspace_pathGraph_of_dist_modEq`,
   `Papers.«arxiv-2507.15472».exists_mem_laplacianEigenspace_uniquePath_of_dist_modEq`).
2. **Pendant-to-pendant vs. pendant-to-major distance congruences**: equivalence between
   $d(u, w) \equiv 2q \pmod{2q + 1}$ for distinct leaves and $d(u, \theta) \equiv q \pmod{2q + 1}$
   for leaves and major vertices
   (`Papers.«arxiv-2507.15472».forall_leaves_dist_modEq_iff_majorVertices`),
   together with zero-congruence between major vertices and invariance of
   $d(s, \theta) \equiv 0 \pmod{2q + 1}$ across major vertices
   (`Papers.«arxiv-2507.15472».majorVertices_dist_modEq_zero`,
   `Papers.«arxiv-2507.15472».dist_modEq_zero_iff_of_majorVertices`).

## Main declarations

- **Path cosine zero propagation and internal-zero eigenvectors**:
  `Papers.«arxiv-2507.15472».pathLaplacianCosVec_eq_zero_iff_of_dist_modEq`,
  `Papers.«arxiv-2507.15472».cos_odd_div_odd_mul_pi_div_two_ne_zero`,
  `Papers.«arxiv-2507.15472».exists_mem_laplacianEigenspace_pathGraph_of_dist_modEq`,
  `Papers.«arxiv-2507.15472».exists_mem_laplacianEigenspace_uniquePath_of_dist_modEq`.
- **Pendant and major-vertex modular distance congruences**:
  `Papers.«arxiv-2507.15472».forall_leaves_dist_modEq_iff_majorVertices`,
  `Papers.«arxiv-2507.15472».majorVertices_dist_modEq_zero`,
  `Papers.«arxiv-2507.15472».dist_modEq_zero_iff_of_majorVertices`.

## Source correspondence

Corresponds to `journal_submission.tex` (`arXiv:2507.15472v1`):
- `\label{lem1}`: `Papers.«arxiv-2507.15472».pathLaplacianCosVec_eq_zero_iff_of_dist_modEq`.
- `\label{path}`: `Papers.«arxiv-2507.15472».exists_mem_laplacianEigenspace_pathGraph_of_dist_modEq`
  (with lifted geodesic path version
  `Papers.«arxiv-2507.15472».exists_mem_laplacianEigenspace_uniquePath_of_dist_modEq` and endpoint
  nonvanishing `Papers.«arxiv-2507.15472».cos_odd_div_odd_mul_pi_div_two_ne_zero`).
- `\label{equiv}`: `Papers.«arxiv-2507.15472».forall_leaves_dist_modEq_iff_majorVertices` (with
  downstream major-vertex congruence invariance
  `Papers.«arxiv-2507.15472».majorVertices_dist_modEq_zero` and
  `Papers.«arxiv-2507.15472».dist_modEq_zero_iff_of_majorVertices`).
-/

public section

namespace Papers.arxiv_2507_15472

open SimpleGraph

/-! ### 1. Path Graph Distances and Neumann Cosine Zero Propagation -/

section PathDistanceAndCosine

/-- If mode `l : Fin n` satisfies `l / n = (2 * b + 1) / (2 * q + 1)` and two vertices `u, v` of
`pathGraph n` have distance divisible by `2 * q + 1`, then `pathLaplacianCosVec n l` vanishes at
`v` if and only if it vanishes at `u`. -/
theorem pathLaplacianCosVec_eq_zero_iff_of_dist_modEq {n : ℕ} (l : Fin n) {b q : ℤ}
    (hl : (l : ℝ) / (n : ℝ) = (2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) {u v : Fin n}
    (hdist : ((pathGraph n).dist v u : ℤ) ≡ 0 [ZMOD (2 * q + 1)]) :
    pathLaplacianCosVec n l v = 0 ↔ pathLaplacianCosVec n l u = 0 := by
  have hm_ne_int : 2 * q + 1 ≠ 0 := by omega
  have hm_ne_real : (2 * (q : ℝ) + 1) ≠ 0 := by exact_mod_cast hm_ne_int
  rw [dist_pathGraph] at hdist
  have hdvd_abs : 2 * q + 1 ∣ ((Int.natAbs ((v : ℤ) - (u : ℤ)) : ℕ) : ℤ) :=
    Int.modEq_zero_iff_dvd.mp hdist
  have hdvd_diff : 2 * q + 1 ∣ (u : ℤ) - (v : ℤ) := by
    rw [Int.dvd_natAbs] at hdvd_abs
    simpa [neg_sub] using hdvd_abs.neg_right
  obtain ⟨N, hN⟩ := hdvd_diff
  let m : ℤ := (2 * b + 1) * N
  have hu_eq : (u : ℝ) + 1 / 2 = ((v : ℝ) + 1 / 2) + (2 * (q : ℝ) + 1) * (N : ℝ) := by
    have hN_real : (u : ℝ) - (v : ℝ) = (2 * (q : ℝ) + 1) * (N : ℝ) := by exact_mod_cast hN
    linarith
  have harg : (Real.pi * (l : ℝ) / (n : ℝ)) * ((u : ℝ) + 1 / 2) =
      (Real.pi * (l : ℝ) / (n : ℝ)) * ((v : ℝ) + 1 / 2) + (m : ℝ) * Real.pi := by
    have hfrac : Real.pi * (l : ℝ) / (n : ℝ) =
        Real.pi * ((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) := by
      rw [← hl]
      ring
    rw [hu_eq, hfrac]
    have hm_real : (m : ℝ) = (2 * (b : ℝ) + 1) * (N : ℝ) := by
      dsimp [m]
      push_cast
      ring
    rw [hm_real]
    field_simp
  rw [pathLaplacianCosVec_apply, pathLaplacianCosVec_apply, harg, Real.cos_add_int_mul_pi]
  have hpow_ne : (-1 : ℝ) ^ m ≠ 0 := zpow_ne_zero m (by norm_num)
  exact ⟨fun hv ↦ by rw [hv, mul_zero], fun hu0 ↦ (mul_eq_zero.mp hu0).resolve_left hpow_ne⟩

/-- For integers `0 ≤ b < q`, the endpoint cosine value
$\cos\left(\frac{2b + 1}{2q + 1} \cdot \frac{\pi}{2}\right)$ is nonzero. -/
theorem cos_odd_div_odd_mul_pi_div_two_ne_zero {b q : ℤ} (hb₀ : 0 ≤ b) (hbq : b < q) :
    Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * (Real.pi / 2)) ≠ 0 := by
  have hq_pos : (0 : ℝ) < 2 * (q : ℝ) + 1 := by
    have : (0 : ℤ) < 2 * q + 1 := by omega
    exact_mod_cast this
  have hnum_pos : (0 : ℝ) < 2 * (b : ℝ) + 1 := by
    have : (0 : ℤ) < 2 * b + 1 := by omega
    exact_mod_cast this
  have hnum_lt : 2 * (b : ℝ) + 1 < 2 * (q : ℝ) + 1 := by
    have : 2 * b + 1 < 2 * q + 1 := by omega
    exact_mod_cast this
  have hfrac_pos : 0 < (2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1) := div_pos hnum_pos hq_pos
  have hfrac_lt : (2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1) < 1 := (div_lt_one hq_pos).mpr hnum_lt
  set θ : ℝ := ((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * (Real.pi / 2)
  have hθ_pos : 0 < θ := mul_pos hfrac_pos (by positivity)
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp [θ]
    nlinarith [Real.pi_pos]
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).ne'

/-- On `SimpleGraph.pathGraph n` with endpoints `u = 0` and `w = n - 1`, if an internal vertex `v`
satisfies `dist u v ≡ q [ZMOD 2 * q + 1]` and `dist w v ≡ q [ZMOD 2 * q + 1]`, then for every
integer `0 ≤ b < q`, `μ = 2 * (1 - cos ((2 * b + 1) / (2 * q + 1) * π))` lies in
`(pathGraph n).laplacianSpectrum` and admits a nonzero eigenvector vanishing at `v` and at every
vertex at distance `0 mod (2 * q + 1)` from `v`, with explicit value
`cos ((2 * b + 1) / (2 * q + 1) * (π / 2))` at `u`. -/
theorem exists_mem_laplacianEigenspace_pathGraph_of_dist_modEq {n : ℕ} {u v w : Fin n}
    (hu : u.val = 0) (hw : w.val + 1 = n) {q : ℤ}
    (huv : ((pathGraph n).dist u v : ℤ) ≡ q [ZMOD (2 * q + 1)])
    (hwv : ((pathGraph n).dist w v : ℤ) ≡ q [ZMOD (2 * q + 1)])
    {b : ℤ} (hb₀ : 0 ≤ b) (hbq : b < q) :
    let μ := 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi))
    μ ∈ (pathGraph n).laplacianSpectrum ∧
      ∃ y ∈ (pathGraph n).laplacianEigenspace μ, y ≠ 0 ∧ y v = 0 ∧
        y u = Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * (Real.pi / 2)) ∧
        ∀ s : Fin n, ((pathGraph n).dist s v : ℤ) ≡ 0 [ZMOD (2 * q + 1)] → y s = 0 := by
  have hm_pos : 0 < 2 * q + 1 := by omega
  have hm_ne_real : (2 * (q : ℝ) + 1) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have huv_val : ((pathGraph n).dist u v : ℤ) = (v : ℤ) := by
    rw [dist_pathGraph, hu]
    simp
  have hwv_val : ((pathGraph n).dist w v : ℤ) = (w : ℤ) - (v : ℤ) := by
    have hv_lt : v.val < n := v.isLt
    rw [dist_pathGraph]
    omega
  rw [huv_val] at huv
  rw [hwv_val] at hwv
  obtain ⟨N₁, hN₁⟩ := (Int.modEq_iff_dvd.mp huv).neg_right
  obtain ⟨N₂, hN₂⟩ := (Int.modEq_iff_dvd.mp hwv).neg_right
  have hv_eq : (v : ℤ) = (2 * q + 1) * N₁ + q := by linarith
  have hwv_eq : (w : ℤ) - (v : ℤ) = (2 * q + 1) * N₂ + q := by linarith
  let M : ℤ := N₁ + N₂ + 1
  have hn_eq : (n : ℤ) = (2 * q + 1) * M := by
    have hwn : (n : ℤ) = (w : ℤ) + 1 := by omega
    dsimp [M]
    linarith
  have hM_pos : 0 < M := by
    have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast v.pos
    nlinarith
  let l_int : ℤ := (2 * b + 1) * M
  have hl_nn : 0 ≤ l_int := by
    dsimp [l_int]
    nlinarith
  have hl_lt : l_int < (n : ℤ) := by
    dsimp [l_int]
    rw [hn_eq]
    nlinarith
  let l : Fin n := ⟨l_int.toNat, by omega⟩
  have hl_coe : (l : ℤ) = l_int := Int.toNat_of_nonneg hl_nn
  have hl_ratio : (l : ℝ) / (n : ℝ) = (2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1) := by
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hl_real : (l : ℝ) = (2 * (b : ℝ) + 1) * (M : ℝ) := by
      have : (l : ℤ) = (2 * b + 1) * M := hl_coe
      exact_mod_cast this
    have hn_real : (n : ℝ) = (2 * (q : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hn_eq
    rw [hl_real, hn_real]
    field_simp
  have hμ_eq : pathLaplacianEigenvalue n l =
      2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi)) := by
    rw [pathLaplacianEigenvalue_eq_two_sub_two_cos]
    have harg : Real.pi * (l : ℝ) / (n : ℝ) =
        ((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi := by
      rw [← hl_ratio]
      ring
    rw [harg]
    ring
  have hyv : pathLaplacianCosVec n l v = 0 := by
    have hyv_arg : (Real.pi * (l : ℝ) / (n : ℝ)) * ((v : ℝ) + 1 / 2) =
        (((2 * b + 1) * N₁ + b : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
      have hfrac : Real.pi * (l : ℝ) / (n : ℝ) =
          Real.pi * ((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) := by
        rw [← hl_ratio]
        ring
      have hv_real : (v : ℝ) = (2 * (q : ℝ) + 1) * (N₁ : ℝ) + (q : ℝ) := by exact_mod_cast hv_eq
      rw [hfrac, hv_real]
      push_cast
      field_simp
      ring
    rw [pathLaplacianCosVec_apply, hyv_arg, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
  refine ⟨hμ_eq ▸ mem_laplacianSpectrum_pathGraph_iff.mpr ⟨l, rfl⟩, pathLaplacianCosVec n l,
    hμ_eq ▸ pathLaplacianCosVec_mem_laplacianEigenspace n l, pathLaplacianCosVec_ne_zero n l, hyv,
    ?_, ?_⟩
  · rw [pathLaplacianCosVec_apply]
    have hu_real : (u : ℝ) = 0 := by exact_mod_cast hu
    rw [hu_real]
    congr 1
    calc
      Real.pi * (l : ℝ) / (n : ℝ) * (0 + 1 / 2)
          = Real.pi * ((l : ℝ) / (n : ℝ)) * (1 / 2) := by ring
      _ = ((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * (Real.pi / 2) := by rw [hl_ratio]; ring
  · intro s hs
    rw [dist_comm] at hs
    exact (pathLaplacianCosVec_eq_zero_iff_of_dist_modEq l hl_ratio hs).mp hyv

private lemma dist_eq_natAbs_of_mem_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u w x z : V} (hx : x ∈ (hT.uniquePath u w).support) (hz : z ∈ (hT.uniquePath u w).support) :
    T.dist x z = Int.natAbs ((T.dist u x : ℤ) - (T.dist u z : ℤ)) := by
  have hsub : ∀ {a b : V}, a ∈ (hT.uniquePath u w).support → b ∈ (hT.uniquePath u w).support →
      T.dist u a ≤ T.dist u b → T.dist a b = T.dist u b - T.dist u a := by
    intro a b ha hb hle
    have hap : (hT.uniquePath u b).append (hT.uniquePath b w) = hT.uniquePath u w :=
      hT.uniquePath_append_of_mem_support hb
    have ha' : a ∈ (hT.uniquePath u b).support ∨ a ∈ (hT.uniquePath b w).support := by
      rw [← hap] at ha
      exact (Walk.mem_support_append_iff _ _).mp ha
    rcases ha' with ha_ub | ha_bw
    · have := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_ub
      omega
    · have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support ha
      have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hb
      have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_bw
      have hab0 : T.dist b a = 0 := by omega
      have hba : a = b := (hT.connected.dist_eq_zero_iff.mp hab0).symm
      subst hba
      simp
  rcases le_total (T.dist u x) (T.dist u z) with hle | hle
  · rw [hsub hx hz hle]
    omega
  · rw [dist_comm, hsub hz hx hle]
    omega

/-- Lifted geodesic-path eigenvector construction on a finite tree `T`: if `v` lies on the unique
path `hT.uniquePath u w` with `dist u v ≡ q [ZMOD 2 * q + 1]` and `dist w v ≡ q [ZMOD 2 * q + 1]`,
then for every integer `0 ≤ b < q` there is a Laplacian eigenvector `y` of the induced path
`T.induce {r : V | r ∈ (hT.uniquePath u w).support}` with eigenvalue
`2 * (1 - cos ((2 * b + 1) / (2 * q + 1) * π))` vanishing at `v` and at every vertex `s` on the
path with `dist s v ≡ 0 [ZMOD 2 * q + 1]`, and equal to
`cos ((2 * b + 1) / (2 * q + 1) * (π / 2))` at `u`. -/
theorem exists_mem_laplacianEigenspace_uniquePath_of_dist_modEq {V : Type*}
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {u v w : V} (hv : v ∈ (hT.uniquePath u w).support) {q : ℤ}
    (huv : (T.dist u v : ℤ) ≡ q [ZMOD (2 * q + 1)])
    (hwv : (T.dist w v : ℤ) ≡ q [ZMOD (2 * q + 1)])
    {b : ℤ} (hb₀ : 0 ≤ b) (hbq : b < q) :
    let μ := 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi))
    ∃ y ∈ (T.induce {r : V | r ∈ (hT.uniquePath u w).support}).laplacianEigenspace μ,
      y ⟨v, hv⟩ = 0 ∧
      y ⟨u, (hT.uniquePath u w).start_mem_support⟩ =
        Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * (Real.pi / 2)) ∧
      ∀ (s : V) (hs : s ∈ (hT.uniquePath u w).support),
        (T.dist s v : ℤ) ≡ 0 [ZMOD (2 * q + 1)] → y ⟨s, hs⟩ = 0 := by
  let n : ℕ := T.dist u w + 1
  let e := hT.uniquePathGraphIso u w
  let u₀ : Fin n := e ⟨u, (hT.uniquePath u w).start_mem_support⟩
  let v₀ : Fin n := e ⟨v, hv⟩
  let w₀ : Fin n := e ⟨w, (hT.uniquePath u w).end_mem_support⟩
  have hu₀ : u₀.val = 0 := by
    dsimp [u₀]
    rw [hT.uniquePathGraphIso_apply_coe, dist_self]
  have hw₀ : w₀.val + 1 = n := by
    dsimp [w₀, n]
    rw [hT.uniquePathGraphIso_apply_coe]
  have hdist_iso : ∀ {x z : V} (hx : x ∈ (hT.uniquePath u w).support)
      (hz : z ∈ (hT.uniquePath u w).support),
      (pathGraph n).dist (e ⟨x, hx⟩) (e ⟨z, hz⟩) = T.dist x z := by
    intro x z hx hz
    rw [dist_pathGraph, dist_eq_natAbs_of_mem_uniquePath hT hx hz]
    simp only [e, hT.uniquePathGraphIso_apply_coe]
  have huv₀ : ((pathGraph n).dist u₀ v₀ : ℤ) ≡ q [ZMOD (2 * q + 1)] := by
    simpa [u₀, v₀, hdist_iso (hT.uniquePath u w).start_mem_support hv] using huv
  have hwv₀ : ((pathGraph n).dist w₀ v₀ : ℤ) ≡ q [ZMOD (2 * q + 1)] := by
    simpa [w₀, v₀, hdist_iso (hT.uniquePath u w).end_mem_support hv] using hwv
  obtain ⟨-, y₀, hy₀_mem, -, hy₀_v, hy₀_u, hy₀_s⟩ :=
    exists_mem_laplacianEigenspace_pathGraph_of_dist_modEq hu₀ hw₀ huv₀ hwv₀ hb₀ hbq
  refine ⟨y₀ ∘ e, e.mem_laplacianEigenspace_comp_iff.mpr hy₀_mem, hy₀_v, hy₀_u, fun s hs hds ↦ ?_⟩
  apply hy₀_s (e ⟨s, hs⟩)
  simpa [v₀, hdist_iso hs hv] using hds

end PathDistanceAndCosine

/-! ### 2. Pendant-to-Major and Major-to-Major Distance Congruences -/

section MajorVertexCongruences

private lemma isPath_append_of_support_inter {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x ∈ p.support, x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_append]
  refine ⟨hp, hq.tail, ?_⟩
  · cases q with
    | nil => simp
    | cons hadj q' =>
      rw [Walk.support_cons, List.tail_cons, List.disjoint_left]
      intro x hxp hxq
      have hx_ne : x ≠ v := by
        have hnodup := hq.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnodup
        exact fun hxv ↦ hnodup.1 (hxv ▸ hxq)
      exact hx_ne (hinter x hxp (by simp [hxq]))

private lemma eq_of_mem_uniquePath_left_right {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v w x : V} (hv : v ∈ (hT.uniquePath u w).support)
    (hx₁ : x ∈ (hT.uniquePath u v).support) (hx₂ : x ∈ (hT.uniquePath v w).support) :
    x = v := by
  have hp : ((hT.uniquePath u v).append (hT.uniquePath v w)).IsPath := by
    rw [hT.uniquePath_append_of_mem_support hv]
    exact hT.uniquePath_isPath u w
  rw [Walk.isPath_append] at hp
  cases hq : hT.uniquePath v w with
  | nil =>
    rw [hq, Walk.support_nil, List.mem_singleton] at hx₂
    exact hx₂
  | cons hadj q' =>
    by_contra hne
    rw [hq, Walk.support_cons] at hx₂
    have hxt : x ∈ (hT.uniquePath v w).support.tail := by
      rw [hq, Walk.support_cons, List.tail_cons]
      exact (List.mem_cons.mp hx₂).resolve_left hne
    exact List.disjoint_left.mp hp.2.2 hx₁ hxt

private lemma mem_sector_of_isAncestor_ne_root {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {o c x v : V} (hoc : T.Adj o c) (hx : x ∈ hT.sector o c)
    (hv : hT.IsAncestor o v x) (hv_ne : v ≠ o) :
    v ∈ hT.sector o c := by
  rw [hT.mem_sector_iff, hT.isAncestor_def]
  have happ : (hT.uniquePath o v).append (hT.uniquePath v x) = hT.uniquePath o x :=
    hT.uniquePath_append_of_mem_support hv
  have hv_pos : 1 ≤ (hT.uniquePath o v).length := by
    rw [hT.uniquePath_length_eq_dist]
    exact hT.connected.pos_dist_of_ne hv_ne.symm
  have hc_vert : (hT.uniquePath o x).getVert 1 = c := by
    have h1 : T.dist o c = 1 := dist_eq_one_iff_adj.mpr hoc
    simpa [h1] using hT.getVert_dist_uniquePath (hT.mem_sector_iff.mp hx)
  have hc_eq : (hT.uniquePath o v).getVert 1 = c := by
    rw [← hc_vert, ← happ, Walk.getVert_append']
    simp [hv_pos]
  rw [← hc_eq]
  exact (hT.uniquePath o v).getVert_mem_support 1

private lemma mem_uniquePath_of_disjoint_sector_children {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {o c₁ c₂ x y : V} (hc₁ : T.Adj o c₁) (hc₂ : T.Adj o c₂) (hc₁₂ : c₁ ≠ c₂)
    (hx : x ∈ hT.sector o c₁) (hy : y ∈ hT.sector o c₂) :
    o ∈ (hT.uniquePath x y).support := by
  have hdisj : Disjoint (hT.sector o c₁) (hT.sector o c₂) :=
    hT.disjoint_sector_of_isChild_ne ⟨hc₁, hT.isAncestor_root o c₁⟩
      ⟨hc₂, hT.isAncestor_root o c₂⟩ hc₁₂
  have hinter : ∀ v ∈ (hT.uniquePath x o).support, v ∈ (hT.uniquePath o y).support → v = o := by
    intro v hvx hvy
    by_contra hv_ne
    have hvx' : hT.IsAncestor o v x := by
      rw [hT.isAncestor_def, ← hT.uniquePath_reverse x o, Walk.support_reverse, List.mem_reverse]
      exact hvx
    have hv₁ : v ∈ hT.sector o c₁ := mem_sector_of_isAncestor_ne_root hT hc₁ hx hvx' hv_ne
    have hv₂ : v ∈ hT.sector o c₂ := mem_sector_of_isAncestor_ne_root hT hc₂ hy hvy hv_ne
    exact Set.disjoint_left.mp hdisj hv₁ hv₂
  have hp : ((hT.uniquePath x o).append (hT.uniquePath o y)).IsPath :=
    isPath_append_of_support_inter (hT.uniquePath_isPath x o) (hT.uniquePath_isPath o y) hinter
  rw [← hT.uniquePath_eq_of_isPath hp]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inr (hT.uniquePath o y).start_mem_support)

private lemma exists_leaf_in_sector {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {o c : V} (hc : c ≠ o) :
    ∃ l ∈ T.leaves, l ∈ hT.sector o c := by
  classical
  let S : Finset V := Finset.univ.filter fun z ↦ z ∈ hT.sector o c
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hT.self_mem_sector o c⟩
  obtain ⟨l, hlS, hl_max⟩ := Finset.exists_max_image S (fun z ↦ T.dist o z) ⟨c, hcS⟩
  have hl_sec : l ∈ hT.sector o c := (Finset.mem_filter.mp hlS).2
  have hl_ne : l ≠ o := by
    rintro rfl
    exact hc (hT.isAncestor_root_iff.mp (hT.mem_sector_iff.mp hl_sec))
  have hl_leaf : l ∈ T.leaves := by
    refine mem_leaves_iff_isTerminalVertex.mpr ⟨hT.treeParent o l, (hT.adj_treeParent hl_ne).symm,
      fun y hly ↦ ?_⟩
    rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp hly with hch | hpar
    · have hy_sec : y ∈ hT.sector o c :=
        hT.isAncestor_trans (hT.mem_sector_iff.mp hl_sec) hch.isAncestor
      have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_sec⟩
      have hle := hl_max y hyS
      have hinc : T.dist o y = T.dist o l + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hch).2
      omega
    · exact (hT.isAncestor_treeParent_of_isChild hpar).symm
  exact ⟨l, hl_leaf, hl_sec⟩

private lemma modEq_of_pair_sum_modEq {k₁ k₂ k₃ q : ℤ}
    (h₁₂ : k₁ + k₂ ≡ 2 * q [ZMOD (2 * q + 1)])
    (h₁₃ : k₁ + k₃ ≡ 2 * q [ZMOD (2 * q + 1)])
    (h₂₃ : k₂ + k₃ ≡ 2 * q [ZMOD (2 * q + 1)]) :
    k₁ ≡ q [ZMOD (2 * q + 1)] := by
  have d₁₂ : 2 * q + 1 ∣ 2 * q - (k₁ + k₂) := Int.modEq_iff_dvd.mp h₁₂
  have d₁₃ : 2 * q + 1 ∣ 2 * q - (k₁ + k₃) := Int.modEq_iff_dvd.mp h₁₃
  have d₂₃ : 2 * q + 1 ∣ 2 * q - (k₂ + k₃) := Int.modEq_iff_dvd.mp h₂₃
  refine Int.modEq_iff_dvd.mpr ?_
  have hid : q - k₁ =
      (-q) * ((2 * q - (k₁ + k₂)) + (2 * q - (k₁ + k₃)) - (2 * q - (k₂ + k₃))) +
        (2 * q + 1) * (q - k₁) := by ring
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_sub (dvd_add d₁₂ d₁₃) d₂₃) (-q))
    (dvd_mul_right (2 * q + 1) (q - k₁))

/-- On a finite tree `T` with at least one major vertex and for any `q : ℤ`, pairwise leaf
distance congruences `d(u, w) ≡ 2q [ZMOD 2q + 1]` are equivalent to leaf-to-major congruences
`d(u, θ) ≡ q [ZMOD 2q + 1]`. -/
theorem forall_leaves_dist_modEq_iff_majorVertices {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hm : T.majorVertices.Nonempty)
    (q : ℤ) :
    (∀ u ∈ T.leaves, ∀ w ∈ T.leaves, u ≠ w →
        (T.dist u w : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]) ↔
      (∀ u ∈ T.leaves, ∀ θ ∈ T.majorVertices,
        (T.dist u θ : ℤ) ≡ q [ZMOD (2 * q + 1)]) := by
  classical
  constructor
  · intro hleaves u hu θ hθ
    have hdisj_lm : Disjoint T.leaves T.majorVertices := disjoint_leaves_majorVertices T
    have huθ : u ≠ θ := fun h ↦ Finset.disjoint_left.mp hdisj_lm hu (h ▸ hθ)
    let p := hT.uniquePath θ u
    have hp_nil : ¬p.Nil := Walk.not_nil_of_ne huθ.symm
    let n₀ : V := p.snd
    have hadj₀ : T.Adj θ n₀ := p.adj_snd hp_nil
    have hn₀_mem : n₀ ∈ T.neighborFinset θ := (T.mem_neighborFinset θ n₀).mpr hadj₀
    have hdeg_θ : 3 ≤ T.degree θ := mem_majorVertices_iff.mp hθ
    have hcard_erase : 1 < ((T.neighborFinset θ).erase n₀).card := by
      rw [Finset.card_erase_of_mem hn₀_mem, T.card_neighborFinset_eq_degree θ]
      omega
    obtain ⟨b₂, hb₂_mem, b₃, hb₃_mem, hb₂₃⟩ := Finset.one_lt_card.mp hcard_erase
    obtain ⟨hb₂n₀, hb₂_nb⟩ := Finset.mem_erase.mp hb₂_mem
    obtain ⟨hb₃n₀, hb₃_nb⟩ := Finset.mem_erase.mp hb₃_mem
    have hadj₂ : T.Adj θ b₂ := (T.mem_neighborFinset θ b₂).mp hb₂_nb
    have hadj₃ : T.Adj θ b₃ := (T.mem_neighborFinset θ b₃).mp hb₃_nb
    obtain ⟨u₂, hu₂_leaf, hu₂_sec⟩ := exists_leaf_in_sector hT hadj₂.ne.symm
    obtain ⟨u₃, hu₃_leaf, hu₃_sec⟩ := exists_leaf_in_sector hT hadj₃.ne.symm
    have hu_sec : u ∈ hT.sector θ n₀ := p.getVert_mem_support 1
    have hu_ne_u₂ : u ≠ u₂ := fun h ↦ Set.disjoint_left.mp
      (hT.disjoint_sector_of_isChild_ne ⟨hadj₀, hT.isAncestor_root θ n₀⟩
        ⟨hadj₂, hT.isAncestor_root θ b₂⟩ hb₂n₀.symm) hu_sec (h ▸ hu₂_sec)
    have hu_ne_u₃ : u ≠ u₃ := fun h ↦ Set.disjoint_left.mp
      (hT.disjoint_sector_of_isChild_ne ⟨hadj₀, hT.isAncestor_root θ n₀⟩
        ⟨hadj₃, hT.isAncestor_root θ b₃⟩ hb₃n₀.symm) hu_sec (h ▸ hu₃_sec)
    have hu₂_ne_u₃ : u₂ ≠ u₃ := fun h ↦ Set.disjoint_left.mp
      (hT.disjoint_sector_of_isChild_ne ⟨hadj₂, hT.isAncestor_root θ b₂⟩
        ⟨hadj₃, hT.isAncestor_root θ b₃⟩ hb₂₃) hu₂_sec (h ▸ hu₃_sec)
    have hθ₁₂ : θ ∈ (hT.uniquePath u u₂).support :=
      mem_uniquePath_of_disjoint_sector_children hT hadj₀ hadj₂ hb₂n₀.symm hu_sec hu₂_sec
    have hθ₁₃ : θ ∈ (hT.uniquePath u u₃).support :=
      mem_uniquePath_of_disjoint_sector_children hT hadj₀ hadj₃ hb₃n₀.symm hu_sec hu₃_sec
    have hθ₂₃ : θ ∈ (hT.uniquePath u₂ u₃).support :=
      mem_uniquePath_of_disjoint_sector_children hT hadj₂ hadj₃ hb₂₃ hu₂_sec hu₃_sec
    have hd₁₂ : (T.dist u θ : ℤ) + (T.dist u₂ θ : ℤ) = (T.dist u u₂ : ℤ) := by
      have h := hT.dist_add_dist_eq_of_mem_uniquePath_support hθ₁₂
      rw [T.dist_comm (u := θ)] at h
      exact_mod_cast h
    have hd₁₃ : (T.dist u θ : ℤ) + (T.dist u₃ θ : ℤ) = (T.dist u u₃ : ℤ) := by
      have h := hT.dist_add_dist_eq_of_mem_uniquePath_support hθ₁₃
      rw [T.dist_comm (u := θ)] at h
      exact_mod_cast h
    have hd₂₃ : (T.dist u₂ θ : ℤ) + (T.dist u₃ θ : ℤ) = (T.dist u₂ u₃ : ℤ) := by
      have h := hT.dist_add_dist_eq_of_mem_uniquePath_support hθ₂₃
      rw [T.dist_comm (u := θ)] at h
      exact_mod_cast h
    exact modEq_of_pair_sum_modEq
      (hd₁₂ ▸ hleaves u hu u₂ hu₂_leaf hu_ne_u₂)
      (hd₁₃ ▸ hleaves u hu u₃ hu₃_leaf hu_ne_u₃)
      (hd₂₃ ▸ hleaves u₂ hu₂_leaf u₃ hu₃_leaf hu₂_ne_u₃)
  · intro hlm u hu w hw huw
    obtain ⟨θ, hθ_mem, hθ_supp⟩ := hT.exists_majorVertex_mem_uniquePath_of_leaves hm hu hw huw
    have hadd : T.dist u θ + T.dist θ w = T.dist u w :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hθ_supp
    have hadd_z : (T.dist u w : ℤ) = (T.dist u θ : ℤ) + (T.dist w θ : ℤ) := by
      rw [T.dist_comm (u := θ)] at hadd
      exact_mod_cast hadd.symm
    rw [hadd_z]
    have hsum := (hlm u hu θ hθ_mem).add (hlm w hw θ hθ_mem)
    simpa [two_mul] using hsum

/-- On a finite tree `T` satisfying the pairwise leaf distance congruence
`d(u, w) ≡ 2q [ZMOD 2q + 1]`, any two major vertices `z, v ∈ T.majorVertices` satisfy
`d(z, v) ≡ 0 [ZMOD 2q + 1]`. -/
theorem majorVertices_dist_modEq_zero {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q : ℤ}
    (hdist : ∀ u ∈ T.leaves, ∀ w ∈ T.leaves, u ≠ w →
        (T.dist u w : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)])
    {z v : V} (hz : z ∈ T.majorVertices) (hv : v ∈ T.majorVertices) :
    (T.dist z v : ℤ) ≡ 0 [ZMOD (2 * q + 1)] := by
  classical
  by_cases hzv : z = v
  · subst hzv
    simp
  · have hlm := (forall_leaves_dist_modEq_iff_majorVertices hT ⟨z, hz⟩ q).mp hdist
    have hv_deg : 3 ≤ T.degree v := mem_majorVertices_iff.mp hv
    have hcard_erase : 1 ≤ ((T.neighborFinset v).erase (hT.treeParent z v)).card := by
      have hcard := T.card_neighborFinset_eq_degree v
      have hpred :=
        Finset.pred_card_le_card_erase (s := T.neighborFinset v) (a := hT.treeParent z v)
      omega
    obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp hcard_erase
    obtain ⟨hc_ne_par, hc_nb⟩ := Finset.mem_erase.mp hc_mem
    have hadj_vc : T.Adj v c := (T.mem_neighborFinset v c).mp hc_nb
    have hchild : hT.IsChild z v c := by
      rcases (hT.adj_iff_isChild_or_isChild (o := z)).mp hadj_vc with hch | hpar
      · exact hch
      · exact (hc_ne_par (hT.isAncestor_treeParent_of_isChild hpar).symm).elim
    obtain ⟨w, hw_leaf, hw_sec⟩ := exists_leaf_in_sector hT hchild.ne_root
    have hv_supp : v ∈ (hT.uniquePath z w).support :=
      hT.isAncestor_trans hchild.isAncestor (hT.mem_sector_iff.mp hw_sec)
    have hadd : (T.dist z v : ℤ) + (T.dist v w : ℤ) = (T.dist z w : ℤ) := by
      exact_mod_cast hT.dist_add_dist_eq_of_mem_uniquePath_support hv_supp
    have hzw : (T.dist z w : ℤ) ≡ q [ZMOD (2 * q + 1)] := by
      rw [dist_comm]
      exact hlm w hw_leaf z hz
    have hvw : (T.dist v w : ℤ) ≡ q [ZMOD (2 * q + 1)] := by
      rw [dist_comm]
      exact hlm w hw_leaf v hv
    have hsub := hzw.sub hvw
    have heq : (T.dist z w : ℤ) - (T.dist v w : ℤ) = (T.dist z v : ℤ) := by linarith
    simpa [heq, sub_self] using hsub

/-- On a finite tree `T` satisfying the pairwise leaf distance congruence
`d(u, w) ≡ 2q [ZMOD 2q + 1]`, for every vertex `s` and any two major vertices
`z, v ∈ T.majorVertices`, `d(s, z) ≡ 0 [ZMOD 2q + 1]` holds if and only if
`d(s, v) ≡ 0 [ZMOD 2q + 1]`. -/
theorem dist_modEq_zero_iff_of_majorVertices {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {q : ℤ}
    (hdist : ∀ u ∈ T.leaves, ∀ w ∈ T.leaves, u ≠ w →
        (T.dist u w : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)])
    (s : V) {z v : V} (hz : z ∈ T.majorVertices) (hv : v ∈ T.majorVertices) :
    (T.dist s z : ℤ) ≡ 0 [ZMOD (2 * q + 1)] ↔
      (T.dist s v : ℤ) ≡ 0 [ZMOD (2 * q + 1)] := by
  classical
  let C : Finset V := Finset.univ.filter fun x ↦
    x ∈ (hT.uniquePath z v).support ∧ x ∈ (hT.uniquePath z s).support
  have hzC : z ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ z,
    (hT.uniquePath z v).start_mem_support, (hT.uniquePath z s).start_mem_support⟩
  obtain ⟨a, haC, ha_max⟩ := Finset.exists_max_image C (fun x ↦ T.dist z x) ⟨z, hzC⟩
  obtain ⟨ha_zv, ha_zs⟩ := (Finset.mem_filter.mp haC).2
  have ha_sv : a ∈ (hT.uniquePath s v).support := by
    have hinter : ∀ x ∈ (hT.uniquePath s a).support, x ∈ (hT.uniquePath a v).support → x = a := by
      intro x hx_sa hx_av
      have hx_as : x ∈ (hT.uniquePath a s).support := by
        rw [← hT.uniquePath_reverse s a, Walk.support_reverse, List.mem_reverse]
        exact hx_sa
      have hzv_app : (hT.uniquePath z a).append (hT.uniquePath a v) = hT.uniquePath z v :=
        hT.uniquePath_append_of_mem_support ha_zv
      have hzs_app : (hT.uniquePath z a).append (hT.uniquePath a s) = hT.uniquePath z s :=
        hT.uniquePath_append_of_mem_support ha_zs
      have hx_zv : x ∈ (hT.uniquePath z v).support := by
        rw [← hzv_app]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hx_av)
      have hx_zs : x ∈ (hT.uniquePath z s).support := by
        rw [← hzs_app]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hx_as)
      have hle : T.dist z x ≤ T.dist z a :=
        ha_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_zv, hx_zs⟩)
      have hav_app : (hT.uniquePath a x).append (hT.uniquePath x v) = hT.uniquePath a v :=
        hT.uniquePath_append_of_mem_support hx_av
      have hpath_zx : ((hT.uniquePath z a).append (hT.uniquePath a x)).IsPath := by
        have hfull : (((hT.uniquePath z a).append (hT.uniquePath a x)).append
            (hT.uniquePath x v)).IsPath := by
          rw [← Walk.append_assoc, hav_app, hzv_app]
          exact hT.uniquePath_isPath z v
        exact hfull.of_append_left
      have hzx_len : T.dist z x = T.dist z a + T.dist a x := by
        rw [← hT.uniquePath_length_eq_dist z x, ← hT.uniquePath_eq_of_isPath hpath_zx,
          Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist]
      have hax0 : T.dist a x = 0 := by omega
      exact (hT.connected.dist_eq_zero_iff.mp hax0).symm
    have hp : ((hT.uniquePath s a).append (hT.uniquePath a v)).IsPath :=
      isPath_append_of_support_inter (hT.uniquePath_isPath s a) (hT.uniquePath_isPath a v) hinter
    rw [← hT.uniquePath_eq_of_isPath hp]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr (hT.uniquePath a v).start_mem_support)
  have hdv : (T.dist z a : ℤ) + (T.dist a v : ℤ) = (T.dist z v : ℤ) := by
    exact_mod_cast hT.dist_add_dist_eq_of_mem_uniquePath_support ha_zv
  have hdsz : (T.dist s z : ℤ) = (T.dist s a : ℤ) + (T.dist z a : ℤ) := by
    have h := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_zs
    rw [T.dist_comm (u := z) (v := s), T.dist_comm (u := a) (v := s)] at h
    omega
  have hdsv : (T.dist s v : ℤ) = (T.dist s a : ℤ) + (T.dist a v : ℤ) := by
    exact_mod_cast (hT.dist_add_dist_eq_of_mem_uniquePath_support ha_sv).symm
  have hdzv_mod : (T.dist z v : ℤ) ≡ 0 [ZMOD (2 * q + 1)] :=
    majorVertices_dist_modEq_zero hT hdist hz hv
  by_cases haz : a = z
  · have hza0 : (T.dist z a : ℤ) = 0 := by rw [haz, dist_self, Nat.cast_zero]
    have hav_eq : (T.dist a v : ℤ) = (T.dist z v : ℤ) := by linarith
    rw [hdsz, hza0, add_zero, hdsv, hav_eq]
    constructor <;> intro h
    · simpa using h.add hdzv_mod
    · simpa using h.sub hdzv_mod
  · by_cases hav : a = v
    · have hav0 : (T.dist a v : ℤ) = 0 := by rw [hav, dist_self, Nat.cast_zero]
      have hza_eq : (T.dist z a : ℤ) = (T.dist z v : ℤ) := by linarith
      rw [hdsz, hza_eq, hdsv, hav0, add_zero]
      constructor <;> intro h
      · simpa using h.sub hdzv_mod
      · simpa using h.add hdzv_mod
    · by_cases hsa : s = a
      · have hsa0 : (T.dist s a : ℤ) = 0 := by rw [hsa, dist_self, Nat.cast_zero]
        rw [hdsz, hdsv, hsa0, zero_add, zero_add]
        constructor <;> intro h
        · have hsub := hdzv_mod.sub h
          have heq : (T.dist z v : ℤ) - (T.dist z a : ℤ) = (T.dist a v : ℤ) := by linarith
          simpa [heq] using hsub
        · have hsub := hdzv_mod.sub h
          have heq : (T.dist z v : ℤ) - (T.dist a v : ℤ) = (T.dist z a : ℤ) := by linarith
          simpa [heq] using hsub
      · let p₁ := hT.uniquePath a z
        let p₂ := hT.uniquePath a v
        let p₃ := hT.uniquePath a s
        let n₁ := p₁.snd
        let n₂ := p₂.snd
        let n₃ := p₃.snd
        have hadj₁ : T.Adj a n₁ := p₁.adj_snd (Walk.not_nil_of_ne haz)
        have hadj₂ : T.Adj a n₂ := p₂.adj_snd (Walk.not_nil_of_ne hav)
        have hadj₃ : T.Adj a n₃ := p₃.adj_snd (Walk.not_nil_of_ne (Ne.symm hsa))
        have hn₁_p₁ : n₁ ∈ p₁.support := p₁.getVert_mem_support 1
        have hn₂_p₂ : n₂ ∈ p₂.support := p₂.getVert_mem_support 1
        have hn₃_p₃ : n₃ ∈ p₃.support := p₃.getVert_mem_support 1
        have hza_rev : p₁.support = (hT.uniquePath z a).support.reverse := by
          dsimp [p₁]
          rw [← hT.uniquePath_reverse z a, Walk.support_reverse]
        have h₁₂ : n₁ ≠ n₂ := by
          intro h
          have hn_za : n₁ ∈ (hT.uniquePath z a).support := by
            rw [← List.mem_reverse, ← hza_rev]
            exact hn₁_p₁
          have hn_av : n₁ ∈ (hT.uniquePath a v).support := h ▸ hn₂_p₂
          exact hadj₁.ne (eq_of_mem_uniquePath_left_right hT ha_zv hn_za hn_av).symm
        have h₁₃ : n₁ ≠ n₃ := by
          intro h
          have hn_za : n₁ ∈ (hT.uniquePath z a).support := by
            rw [← List.mem_reverse, ← hza_rev]
            exact hn₁_p₁
          have hn_as : n₁ ∈ (hT.uniquePath a s).support := h ▸ hn₃_p₃
          exact hadj₁.ne (eq_of_mem_uniquePath_left_right hT ha_zs hn_za hn_as).symm
        have h₂₃ : n₂ ≠ n₃ := by
          intro h
          have hn_sa : n₂ ∈ (hT.uniquePath s a).support := by
            rw [← hT.uniquePath_reverse a s, Walk.support_reverse, List.mem_reverse]
            exact h ▸ hn₃_p₃
          exact hadj₂.ne (eq_of_mem_uniquePath_left_right hT ha_sv hn_sa hn₂_p₂).symm
        have hcard3 : ({n₁, n₂, n₃} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₁₃]), Finset.card_pair h₂₃]
        have hsub_nb : ({n₁, n₂, n₃} : Finset V) ⊆ T.neighborFinset a := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact (T.mem_neighborFinset a _).mpr hadj₁
          · exact (T.mem_neighborFinset a _).mpr hadj₂
          · exact (T.mem_neighborFinset a _).mpr hadj₃
        have ha_maj : a ∈ T.majorVertices := by
          rw [mem_majorVertices_iff, ← T.card_neighborFinset_eq_degree a, ← hcard3]
          exact Finset.card_le_card hsub_nb
        have hdza_mod : (T.dist z a : ℤ) ≡ 0 [ZMOD (2 * q + 1)] :=
          majorVertices_dist_modEq_zero hT hdist hz ha_maj
        have hdav_mod : (T.dist a v : ℤ) ≡ 0 [ZMOD (2 * q + 1)] :=
          majorVertices_dist_modEq_zero hT hdist ha_maj hv
        rw [hdsz, hdsv]
        constructor <;> intro h
        · have h' := h.sub hdza_mod
          have h'' : (T.dist s a : ℤ) ≡ 0 [ZMOD (2 * q + 1)] := by simpa using h'
          simpa using h''.add hdav_mod
        · have h' := h.sub hdav_mod
          have h'' : (T.dist s a : ℤ) ≡ 0 [ZMOD (2 * q + 1)] := by simpa using h'
          simpa using h''.add hdza_mod

end MajorVertexCongruences

end Papers.arxiv_2507_15472
