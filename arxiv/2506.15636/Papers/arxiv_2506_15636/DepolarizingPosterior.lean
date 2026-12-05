module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2506_15636.BinaryBlockExpansion

/-!
# Depolarizing Channel Capacity, Binary/Nonbinary Syndromes, and Factor-Graph Posteriors

Formalizes the single-qubit and block depolarizing channel distributions and hashing bound
(Section VI.A), the sparse binary conditional posterior factorization (Section VI.C), and the
binary–nonbinary syndrome/degeneracy equivalences together with the $\mathbb{F}_q$ factor-graph
posterior factorization and exact marginal/posterior bridges (Section VI.D) of Kenta Kasai,
*Quantum Error Correction Exploiting Degeneracy to Approach the Hashing Bound* (`arXiv:2506.15636`).

## Main declarations

- `depolarizingHashingBound`, `depolarizingHashingBound_eq_one_sub_two_mul_qaryEntropyBase_four`,
  `strictConcaveOn_one_sub_depolarizingHashingBound`, `strictConvexOn_depolarizingHashingBound`
- `depolarizingBitProb`, `depolarizingBitPMF`, `depolarizingSegProb`, `depolarizingVecProb`,
  `depolarizingVecPMF`, `depolarizingSyndromeMarginal`, `depolarizingPosterior`,
  `depolarizing_unnormalized_posterior_factorization`, `depolarizing_posterior_factorization`
- `binary_nonbinary_syndrome_swapped_erratum_counterexample`, `binary_nonbinary_syndrome_equiv`,
  `binary_nonbinary_syndrome_equiv_symm`, `binary_nonbinary_degenerate_recovery_equiv`
- `depolarizingFieldPairPrior`, `depolarizingFieldVecPrior`,
  `depolarizingField_unnormalized_posterior_factorization`, `depolarizingFieldSyndromeMarginal`,
  `depolarizingFieldPosterior`, `depolarizingField_posterior_factorization`,
  `depolarizingSyndromeMarginal_companion_eq`, `depolarizingPosterior_companion_eq`

## Source correspondence

- `main.tex` Section VI.A (`main.tex:1783–1805`), Section VI.C
  (`\label{subsec:205908_25May25}`, `\eqref{align_p(x,z|s,t)}`, `main.tex:1842–1870`), and Section
  VI.D (`\label{sec:143825_6Jun25}`, `\eqref{031931_14May25}`, `\eqref{eq:binary_nonbinary_equiv}`,
  `\eqref{022413_12May25}`, `\eqref{233428_11May25}`, `main.tex:1871–1908`).

## Formalization Notes

- Section VI.D `\eqref{031931_14May25}` and `\eqref{eq:binary_nonbinary_equiv}`
  (`main.tex:1878–1893`) write $\underline{v}(\xi_j) = x_j$, $\underline{w}(\zeta_j) = z_j$ and
  claim $H_\Delta \underline{\xi} = \underline{\sigma} \iff H_Z \underline{x} = \underline{s}$ and
  $H_\Gamma \underline{\zeta} = \underline{\tau} \iff H_X \underline{z} = \underline{t}$. Because
  $(H_X)_{ij} = A(\gamma_{ij})$ intertwines $\underline{v}$ while $(H_Z)_{ij} = A(\delta_{ij})^\top$
  intertwines $\underline{w}$, the $\underline{v}/\underline{w}$ roles in `\eqref{031931_14May25}`
  are swapped (disproved over $\mathbb{F}_8$ in
  `binary_nonbinary_syndrome_swapped_erratum_counterexample`); under the repaired pairing
  $x = \underline{w}(\xi)$, $z = \underline{v}(\zeta)$, $s = \underline{w}(\sigma)$,
  $t = \underline{v}(\tau)$, both equivalences and the $\mathbb{F}_q$ posterior identity hold.
-/

public section

namespace Papers.arxiv_2506_15636

open Matrix

/-! ### 1. Depolarizing Channel Hashing Bound and Bit/Segment/Block Priors -/

section DepolarizingChannel

/-- Hashing bound $1 - H_2(p_D) - p_D \log_2 3$ of the single-qubit depolarizing channel. -/
noncomputable def depolarizingHashingBound (p_D : ℝ) : ℝ :=
  1 - Real.qaryEntropyBase 2 p_D - p_D * Real.logb 2 3

lemma depolarizingHashingBound_def (p_D : ℝ) :
    depolarizingHashingBound p_D = 1 - Real.qaryEntropyBase 2 p_D - p_D * Real.logb 2 3 := by rfl

/-- Identity $1 - H_2(p_D) - p_D \log_2 3 = 1 - 2 H_4(p_D)$. -/
theorem depolarizingHashingBound_eq_one_sub_two_mul_qaryEntropyBase_four (p_D : ℝ) :
    depolarizingHashingBound p_D = 1 - 2 * Real.qaryEntropyBase 4 p_D := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [depolarizingHashingBound_def, Real.qaryEntropyBase_eq_logb 2, Real.qaryEntropyBase_eq_logb 4]
  simp only [Nat.cast_ofNat, Real.logb, show Real.log (4 : ℝ) = 2 * Real.log 2 by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, zero_div, mul_zero,
    show (4 : ℝ) - 1 = 3 by norm_num]; field_simp [hlog2]; ring

@[simp] theorem depolarizingHashingBound_zero : depolarizingHashingBound 0 = 1 := by
  simp [depolarizingHashingBound_eq_one_sub_two_mul_qaryEntropyBase_four]

@[simp] theorem depolarizingHashingBound_three_quarters :
    depolarizingHashingBound (3 / 4) = -1 := by
  have h4 := Real.qaryEntropyBase_one_sub_inv (q := 4) (by decide); norm_num at h4
  rw [depolarizingHashingBound_eq_one_sub_two_mul_qaryEntropyBase_four, h4]; norm_num

/-- On $[0, 1]$, $1 - \mathrm{depolarizingHashingBound}(p_D)$ is strictly concave. -/
theorem strictConcaveOn_one_sub_depolarizingHashingBound :
    StrictConcaveOn ℝ (Set.Icc 0 1) (fun p_D ↦ 1 - depolarizingHashingBound p_D) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := (Real.strictConcaveOn_qaryEntropyBase (q := 4) (by decide)).2 hx hy hxy ha hb hab
  simp only [depolarizingHashingBound_eq_one_sub_two_mul_qaryEntropyBase_four, smul_eq_mul] at h ⊢
  linarith

/-- On $[0, 1]$, `depolarizingHashingBound` is strictly convex. -/
theorem strictConvexOn_depolarizingHashingBound :
    StrictConvexOn ℝ (Set.Icc 0 1) depolarizingHashingBound := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := strictConcaveOn_one_sub_depolarizingHashingBound.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢; nlinarith

/-- Single-qubit depolarizing channel probability on `ZMod 2 × ZMod 2`. -/
noncomputable def depolarizingBitProb (p_D : ℝ) (xz : ZMod 2 × ZMod 2) : ℝ :=
  if xz = (0, 0) then 1 - p_D else p_D / 3

lemma depolarizingBitProb_def (p_D : ℝ) (xz : ZMod 2 × ZMod 2) :
    depolarizingBitProb p_D xz = if xz = (0, 0) then 1 - p_D else p_D / 3 := by rfl
@[simp, grind =] lemma depolarizingBitProb_zero_zero (p_D : ℝ) :
    depolarizingBitProb p_D (0, 0) = 1 - p_D := by simp [depolarizingBitProb_def]
lemma depolarizingBitProb_of_ne (p_D : ℝ) {xz : ZMod 2 × ZMod 2} (h : xz ≠ (0, 0)) :
    depolarizingBitProb p_D xz = p_D / 3 := by simp [depolarizingBitProb_def, h]

/-- Nonnegativity of `depolarizingBitProb p_D xz` for $0 \le p_D \le 1$. -/
theorem depolarizingBitProb_nonneg {p_D : ℝ} (hp0 : 0 ≤ p_D) (hp1 : p_D ≤ 1)
    (xz : ZMod 2 × ZMod 2) : 0 ≤ depolarizingBitProb p_D xz := by
  rw [depolarizingBitProb_def]; split_ifs <;> linarith

/-- The four single-qubit depolarizing probabilities sum to $1$. -/
@[simp] theorem sum_depolarizingBitProb (p_D : ℝ) :
    ∑ xz : ZMod 2 × ZMod 2, depolarizingBitProb p_D xz = 1 := by
  have hsum2 : ∀ f : ZMod 2 → ℝ, ∑ a : ZMod 2, f a = f 0 + f 1 := fun f ↦ by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  rw [Fintype.sum_prod_type, hsum2]; simp only [hsum2, depolarizingBitProb_def]
  simp only [↓reduceIte, (by decide : ((0 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0)),
    (by decide : ((1 : ZMod 2), (0 : ZMod 2)) ≠ (0, 0)),
    (by decide : ((1 : ZMod 2), (1 : ZMod 2)) ≠ (0, 0))]; ring

/-- Single-qubit depolarizing probability distribution bundled as a `PMF (ZMod 2 × ZMod 2)`. -/
noncomputable def depolarizingBitPMF (p_D : ℝ) (hp0 : 0 ≤ p_D) (hp1 : p_D ≤ 1) :
    PMF (ZMod 2 × ZMod 2) := ⟨fun xz ↦ ENNReal.ofReal (depolarizingBitProb p_D xz), by
  have hsum : ∑ xz : ZMod 2 × ZMod 2, ENNReal.ofReal (depolarizingBitProb p_D xz) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun xz _ ↦ depolarizingBitProb_nonneg hp0 hp1 xz,
      sum_depolarizingBitProb, ENNReal.ofReal_one]
  exact hsum ▸ hasSum_fintype _⟩

@[simp, grind =] lemma depolarizingBitPMF_apply (p_D : ℝ) (hp0 : 0 ≤ p_D) (hp1 : p_D ≤ 1)
    (xz : ZMod 2 × ZMod 2) :
    depolarizingBitPMF p_D hp0 hp1 xz = ENNReal.ofReal (depolarizingBitProb p_D xz) := by rfl

/-- Real-valued probability evaluation of `depolarizingBitPMF`. -/
lemma toReal_depolarizingBitPMF_apply (p_D : ℝ) (hp0 : 0 ≤ p_D) (hp1 : p_D ≤ 1)
    (xz : ZMod 2 × ZMod 2) :
    (depolarizingBitPMF p_D hp0 hp1 xz).toReal = depolarizingBitProb p_D xz :=
  ENNReal.toReal_ofReal (depolarizingBitProb_nonneg hp0 hp1 xz)

private lemma sum_prod_pair_eq_one {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] (g : ι → α → β → ℝ) (hg : ∀ i, ∑ a : α, ∑ b : β, g i a b = 1) :
    ∑ x : ι → α, ∑ z : ι → β, ∏ i : ι, g i (x i) (z i) = 1 := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp ⟨fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2),
    fun xz i ↦ (xz.1 i, xz.2 i), fun _ ↦ rfl, fun _ ↦ rfl⟩]
  refine ((Fintype.prod_sum fun (i : ι) (ab : α × β) ↦ g i ab.1 ab.2).symm).trans ?_
  refine Finset.prod_eq_one fun i _ ↦ ?_; rw [Fintype.sum_prod_type]; exact hg i

section SegAndVec
variable {N : Type*} [Fintype N] {e : ℕ}

/-- Segment probability $p(x_j, z_j) = \prod_{k=0}^{e-1} p(x_{j,k}, z_{j,k})$ on $e$ bits. -/
noncomputable def depolarizingSegProb (p_D : ℝ) (x_j z_j : Fin e → ZMod 2) : ℝ :=
  ∏ k : Fin e, depolarizingBitProb p_D (x_j k, z_j k)

lemma depolarizingSegProb_def (p_D : ℝ) (x_j z_j : Fin e → ZMod 2) :
    depolarizingSegProb p_D x_j z_j = ∏ k : Fin e, depolarizingBitProb p_D (x_j k, z_j k) := by rfl

/-- Nonnegativity of `depolarizingSegProb` for $0 \le p_D \le 1$. -/
theorem depolarizingSegProb_nonneg {p_D : ℝ} (hp0 : 0 ≤ p_D) (hp1 : p_D ≤ 1)
    (x_j z_j : Fin e → ZMod 2) : 0 ≤ depolarizingSegProb p_D x_j z_j :=
  Finset.prod_nonneg fun k _ ↦ depolarizingBitProb_nonneg hp0 hp1 (x_j k, z_j k)

/-- Total segment probability sums to $1$ over $\mathbb{F}_2^e \times \mathbb{F}_2^e$. -/
@[simp] theorem sum_depolarizingSegProb (p_D : ℝ) :
    ∑ x_j : Fin e → ZMod 2, ∑ z_j : Fin e → ZMod 2, depolarizingSegProb p_D x_j z_j = 1 :=
  sum_prod_pair_eq_one (fun _ a b ↦ depolarizingBitProb p_D (a, b)) fun _ ↦ by
    rw [← Fintype.sum_prod_type, sum_depolarizingBitProb]

/-- Block-vector probability $p(\underline{x}, \underline{z}) = \prod_{j \in N} p(x_j, z_j)$. -/
noncomputable def depolarizingVecProb (p_D : ℝ) (x z : N → Fin e → ZMod 2) : ℝ :=
  ∏ j : N, depolarizingSegProb p_D (x j) (z j)

lemma depolarizingVecProb_def (p_D : ℝ) (x z : N → Fin e → ZMod 2) :
    depolarizingVecProb p_D x z = ∏ j : N, depolarizingSegProb p_D (x j) (z j) := by rfl

/-- Nonnegativity of `depolarizingVecProb` for $0 \le p_D \le 1$. -/
theorem depolarizingVecProb_nonneg {p_D : ℝ} (hp0 : 0 ≤ p_D) (hp1 : p_D ≤ 1)
    (x z : N → Fin e → ZMod 2) : 0 ≤ depolarizingVecProb p_D x z :=
  Finset.prod_nonneg fun j _ ↦ depolarizingSegProb_nonneg hp0 hp1 (x j) (z j)

/-- Total block-vector probability sums to $1$ over all $(\underline{x}, \underline{z})$. -/
@[simp] theorem sum_depolarizingVecProb [DecidableEq N] (p_D : ℝ) :
    ∑ x : N → Fin e → ZMod 2, ∑ z : N → Fin e → ZMod 2, depolarizingVecProb p_D x z = 1 :=
  sum_prod_pair_eq_one (fun _ x_j z_j ↦ depolarizingSegProb p_D x_j z_j) fun _ ↦
    sum_depolarizingSegProb p_D

/-- Multi-segment depolarizing channel distribution bundled as a `PMF` over block pairs. -/
noncomputable def depolarizingVecPMF [DecidableEq N] (p_D : ℝ) (hp0 : 0 ≤ p_D) (hp1 : p_D ≤ 1) :
    PMF ((N → Fin e → ZMod 2) × (N → Fin e → ZMod 2)) :=
  ⟨fun xz ↦ ENNReal.ofReal (depolarizingVecProb p_D xz.1 xz.2), by
    have hsum : ∑ xz : (N → Fin e → ZMod 2) × (N → Fin e → ZMod 2),
        ENNReal.ofReal (depolarizingVecProb p_D xz.1 xz.2) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun xz _ ↦ depolarizingVecProb_nonneg hp0 hp1 xz.1 xz.2,
        Fintype.sum_prod_type, sum_depolarizingVecProb, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

@[simp, grind =] lemma depolarizingVecPMF_apply [DecidableEq N] (p_D : ℝ) (hp0 : 0 ≤ p_D)
    (hp1 : p_D ≤ 1) (xz : (N → Fin e → ZMod 2) × (N → Fin e → ZMod 2)) :
    depolarizingVecPMF p_D hp0 hp1 xz = ENNReal.ofReal (depolarizingVecProb p_D xz.1 xz.2) := by
  rfl

lemma toReal_depolarizingVecPMF_apply [DecidableEq N] (p_D : ℝ) (hp0 : 0 ≤ p_D) (hp1 : p_D ≤ 1)
    (xz : (N → Fin e → ZMod 2) × (N → Fin e → ZMod 2)) :
    (depolarizingVecPMF p_D hp0 hp1 xz).toReal = depolarizingVecProb p_D xz.1 xz.2 :=
  ENNReal.toReal_ofReal (depolarizingVecProb_nonneg hp0 hp1 xz.1 xz.2)
end SegAndVec
end DepolarizingChannel

/-! ### 2. Sparse Binary Block Conditional Posterior Factorization -/

private lemma ite_forall_eq_prod_ite {M : Type*} [Fintype M] (P : M → Prop) [DecidablePred P] :
    (if ∀ i : M, P i then (1 : ℝ) else 0) = ∏ i : M, if P i then (1 : ℝ) else 0 := by
  by_cases h : ∀ i : M, P i; · simp [h]
  simp only [h, ↓reduceIte]; push Not at h; obtain ⟨i₀, hi₀⟩ := h
  exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm

section BlockPosterior
variable {M N : Type*} [Fintype M] [Fintype N] {e : ℕ}
  (H_X_blk H_Z_blk : M → N → Matrix (Fin e) (Fin e) (ZMod 2)) (p_D : ℝ) (s t : M → Fin e → ZMod 2)

/-- Sparse binary unnormalized posterior factorization into check indicators and segment priors. -/
theorem depolarizing_unnormalized_posterior_factorization (x z : N → Fin e → ZMod 2) :
    (if ∀ i : M, ∑ j : N, (H_Z_blk i j).mulVec (x j) = s i then (1 : ℝ) else 0) *
        (if ∀ i : M, ∑ j : N, (H_X_blk i j).mulVec (z j) = t i then (1 : ℝ) else 0) *
        depolarizingVecProb p_D x z =
      (∏ i : M, if ∑ j : N, (H_Z_blk i j).mulVec (x j) = s i then (1 : ℝ) else 0) *
        (∏ i : M, if ∑ j : N, (H_X_blk i j).mulVec (z j) = t i then (1 : ℝ) else 0) *
        (∏ j : N, depolarizingSegProb p_D (x j) (z j)) := by
  rw [ite_forall_eq_prod_ite, ite_forall_eq_prod_ite, depolarizingVecProb_def]

/-- Marginal syndrome probability $p(\underline{s}, \underline{t})$ under the block channel. -/
noncomputable def depolarizingSyndromeMarginal : ℝ := by
  classical
  exact ∑ x : N → Fin e → ZMod 2, ∑ z : N → Fin e → ZMod 2,
    (if ∀ i : M, ∑ j : N, (H_Z_blk i j).mulVec (x j) = s i then (1 : ℝ) else 0) *
      (if ∀ i : M, ∑ j : N, (H_X_blk i j).mulVec (z j) = t i then (1 : ℝ) else 0) *
      depolarizingVecProb p_D x z

lemma depolarizingSyndromeMarginal_def [DecidableEq N] :
    depolarizingSyndromeMarginal H_X_blk H_Z_blk p_D s t =
      ∑ x : N → Fin e → ZMod 2, ∑ z : N → Fin e → ZMod 2,
        (if ∀ i : M, ∑ j : N, (H_Z_blk i j).mulVec (x j) = s i then (1 : ℝ) else 0) *
          (if ∀ i : M, ∑ j : N, (H_X_blk i j).mulVec (z j) = t i then (1 : ℝ) else 0) *
          depolarizingVecProb p_D x z := by unfold depolarizingSyndromeMarginal; congr!

/-- Conditional posterior probability $p(\underline{x}, \underline{z} \mid \underline{s},
\underline{t})$. -/
noncomputable def depolarizingPosterior (x z : N → Fin e → ZMod 2) : ℝ :=
  ((if ∀ i : M, ∑ j : N, (H_Z_blk i j).mulVec (x j) = s i then (1 : ℝ) else 0) *
      (if ∀ i : M, ∑ j : N, (H_X_blk i j).mulVec (z j) = t i then (1 : ℝ) else 0) *
      depolarizingVecProb p_D x z) / depolarizingSyndromeMarginal H_X_blk H_Z_blk p_D s t

lemma depolarizingPosterior_def (x z : N → Fin e → ZMod 2) :
    depolarizingPosterior H_X_blk H_Z_blk p_D s t x z =
      ((if ∀ i : M, ∑ j : N, (H_Z_blk i j).mulVec (x j) = s i then (1 : ℝ) else 0) *
          (if ∀ i : M, ∑ j : N, (H_X_blk i j).mulVec (z j) = t i then (1 : ℝ) else 0) *
          depolarizingVecProb p_D x z) /
        depolarizingSyndromeMarginal H_X_blk H_Z_blk p_D s t := by rfl

/-- Sparse binary conditional posterior factorization and normalization when $Z > 0$. -/
theorem depolarizing_posterior_factorization [DecidableEq N]
    (hZ : 0 < depolarizingSyndromeMarginal H_X_blk H_Z_blk p_D s t) :
    (∀ x z : N → Fin e → ZMod 2, depolarizingPosterior H_X_blk H_Z_blk p_D s t x z =
      (depolarizingSyndromeMarginal H_X_blk H_Z_blk p_D s t)⁻¹ *
        ((∏ i : M, if ∑ j : N, (H_Z_blk i j).mulVec (x j) = s i then (1 : ℝ) else 0) *
          (∏ i : M, if ∑ j : N, (H_X_blk i j).mulVec (z j) = t i then (1 : ℝ) else 0) *
          (∏ j : N, depolarizingSegProb p_D (x j) (z j)))) ∧
    (∑ x : N → Fin e → ZMod 2, ∑ z : N → Fin e → ZMod 2,
      depolarizingPosterior H_X_blk H_Z_blk p_D s t x z = 1) :=
  ⟨fun _ _ ↦ by rw [depolarizingPosterior_def, div_eq_inv_mul,
    depolarizing_unnormalized_posterior_factorization],
   by simp_rw [depolarizingPosterior_def, div_eq_mul_inv, ← Finset.sum_mul,
        ← depolarizingSyndromeMarginal_def]; exact mul_inv_cancel₀ hZ.ne'⟩
end BlockPosterior

/-! ### 3. Binary–Nonbinary Syndrome & Degenerate Recovery Equivalences and Erratum Disproof -/

private lemma algebra_zmod_two_add_self {R : Type*} [Ring R] [Algebra (ZMod 2) R] (a : R) :
    a + a = 0 := by
  have h2 : (2 : R) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) R) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  rw [← two_mul, h2, zero_mul]

/-- Concrete counterexample over $\mathbb{F}_8$ (`gf8`) disproving the swapped
$\underline{v}/\underline{w}$ syndrome correspondence in `\eqref{031931_14May25}` on orthogonal
$1 \times 2$ CSS matrices. -/
theorem binary_nonbinary_syndrome_swapped_erratum_counterexample :
    ∃ (H_Γ H_Δ : Matrix (Fin 1) (Fin 2) (AdjoinRoot gf8PrimitivePoly))
      (ξ ζ : Fin 2 → AdjoinRoot gf8PrimitivePoly)
      (σ τ : Fin 1 → AdjoinRoot gf8PrimitivePoly),
      H_Γ * H_Δᵀ = 0 ∧ expandCompanionX gf8 H_Γ * (expandCompanionZ gf8 H_Δ)ᵀ = 0 ∧
      H_Δ.mulVec ξ = σ ∧ H_Γ.mulVec ζ = τ ∧
      (expandCompanionZ gf8 H_Δ).mulVec (expandVecV gf8 (Fin 2) ξ) ≠
        expandVecV gf8 (Fin 1) σ ∧
      (expandCompanionX gf8 H_Γ).mulVec (expandVecW gf8 (Fin 2) ζ) ≠
        expandVecW gf8 (Fin 1) τ := by
  let H : Matrix (Fin 1) (Fin 2) (AdjoinRoot gf8PrimitivePoly) := Matrix.of fun _ _ ↦ gf8.gen
  let ξ : Fin 2 → AdjoinRoot gf8PrimitivePoly := ![gf8.gen, 0]
  have horth : H * Hᵀ = 0 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    exact algebra_zmod_two_add_self (gf8.gen * gf8.gen)
  have hmul0 : (H.mulVec ξ) 0 = gf8.gen ^ 2 := by
    simp only [H, ξ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, sq]
  refine ⟨H, H, ξ, ξ, H.mulVec ξ, H.mulVec ξ, horth,
    (expandCompanionX_mul_transpose_expandCompanionZ_eq_zero_iff gf8 H H).mpr horth,
    rfl, rfl, ?_, ?_⟩
  · intro hZ; apply gf8_companionTransposeRep_mulVec_coordVecV_ne
    ext r; rw [Matrix.mulVec, dotProduct]; have hr := congrFun hZ (0, r)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at hr
    simpa only [H, ξ, expandCompanionZ_apply, Matrix.of_apply, expandVecV_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, hmul0] using hr
  · intro hX; apply gf8_companionRep_mulVec_coordVecW_ne
    ext r; rw [Matrix.mulVec, dotProduct]; have hr := congrFun hX (0, r)
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at hr
    simpa only [H, ξ, expandCompanionX_apply, Matrix.of_apply, expandVecW_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, hmul0] using hr

section BinaryNonbinaryEquiv
variable {Fq M_X M_Z N : Type*} [Field Fq] [Algebra (ZMod 2) Fq] [Fintype N]
  (pb : PowerBasis (ZMod 2) Fq) (H_Γ : Matrix M_X N Fq) (H_Δ : Matrix M_Z N Fq)

/-- Repaired binary–nonbinary CSS syndrome equivalence under $x = \underline{w}(\xi)$,
$z = \underline{v}(\zeta)$, $s = \underline{w}(\sigma)$, $t = \underline{v}(\tau)$. -/
theorem binary_nonbinary_syndrome_equiv (ξ ζ : N → Fq) (σ : M_Z → Fq) (τ : M_X → Fq) :
    (H_Δ.mulVec ξ = σ ∧ H_Γ.mulVec ζ = τ) ↔
      ((expandCompanionZ pb H_Δ).mulVec (expandVecW pb N ξ) = expandVecW pb M_Z σ ∧
        (expandCompanionX pb H_Γ).mulVec (expandVecV pb N ζ) = expandVecV pb M_X τ) := by
  rw [expandCompanionZ_mulVec_expandVecW_eq_iff, expandCompanionX_mulVec_expandVecV_eq_iff]

/-- Inverse-direction binary–nonbinary CSS syndrome equivalence from binary vectors $x, z, s, t$. -/
theorem binary_nonbinary_syndrome_equiv_symm (x z : N × Fin pb.dim → ZMod 2)
    (s : M_Z × Fin pb.dim → ZMod 2) (t : M_X × Fin pb.dim → ZMod 2) :
    ((expandCompanionZ pb H_Δ).mulVec x = s ∧ (expandCompanionX pb H_Γ).mulVec z = t) ↔
      (H_Δ.mulVec ((expandVecW pb N).symm x) = (expandVecW pb M_Z).symm s ∧
        H_Γ.mulVec ((expandVecV pb N).symm z) = (expandVecV pb M_X).symm t) := by
  rw [binary_nonbinary_syndrome_equiv pb H_Γ H_Δ, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Repaired binary–nonbinary degenerate recovery equivalence under $x = \underline{w}(\xi)$ and
$z = \underline{v}(\zeta)$. -/
theorem binary_nonbinary_degenerate_recovery_equiv (ξ ζ ξ_hat ζ_hat : N → Fq) :
    (ξ + ξ_hat ∈ H_Γ.checkedBy.euclideanDual ∧ ζ + ζ_hat ∈ H_Δ.checkedBy.euclideanDual) ↔
      (expandVecW pb N ξ + expandVecW pb N ξ_hat ∈
          (expandCompanionX pb H_Γ).checkedBy.euclideanDual ∧
        expandVecV pb N ζ + expandVecV pb N ζ_hat ∈
          (expandCompanionZ pb H_Δ).checkedBy.euclideanDual) := by
  rw [← map_add (expandVecW pb N), ← map_add (expandVecV pb N),
    mem_euclideanDual_checkedBy_expandCompanionX_iff,
    mem_euclideanDual_checkedBy_expandCompanionZ_iff]
end BinaryNonbinaryEquiv

/-! ### 4. $\mathbb{F}_q$ Factor-Graph Priors, Posterior, and Block-Binary Bridges -/

section FieldPriors
variable {Fq N : Type*} [Field Fq] [Algebra (ZMod 2) Fq]

/-- Non-binary pairwise channel prior $p(\xi_j, \zeta_j) := p(\underline{w}(\xi_j),
\underline{v}(\zeta_j))$. -/
noncomputable def depolarizingFieldPairPrior (pb : PowerBasis (ZMod 2) Fq) (p_D : ℝ)
    (ξ_j ζ_j : Fq) : ℝ := depolarizingSegProb p_D (coordVecW pb ξ_j) (coordVecV pb ζ_j)

lemma depolarizingFieldPairPrior_def (pb : PowerBasis (ZMod 2) Fq) (p_D : ℝ) (ξ_j ζ_j : Fq) :
    depolarizingFieldPairPrior pb p_D ξ_j ζ_j =
      depolarizingSegProb p_D (coordVecW pb ξ_j) (coordVecV pb ζ_j) := by rfl

@[simp, grind =] theorem depolarizingFieldPairPrior_zero_zero (pb : PowerBasis (ZMod 2) Fq)
    (p_D : ℝ) : depolarizingFieldPairPrior pb p_D 0 0 = (1 - p_D) ^ pb.dim := by
  rw [depolarizingFieldPairPrior_def, map_zero, map_zero, depolarizingSegProb_def]; simp

/-- Nonnegativity of `depolarizingFieldPairPrior` for $0 \le p_D \le 1$. -/
theorem depolarizingFieldPairPrior_nonneg (pb : PowerBasis (ZMod 2) Fq) {p_D : ℝ}
    (hp0 : 0 ≤ p_D) (hp1 : p_D ≤ 1) (ξ_j ζ_j : Fq) :
    0 ≤ depolarizingFieldPairPrior pb p_D ξ_j ζ_j :=
  depolarizingSegProb_nonneg hp0 hp1 (coordVecW pb ξ_j) (coordVecV pb ζ_j)

/-- Normalization $\sum_{\xi_j, \zeta_j \in \mathbb{F}_q} p(\xi_j, \zeta_j) = 1$. -/
@[simp] theorem sum_depolarizingFieldPairPrior [Fintype Fq] (pb : PowerBasis (ZMod 2) Fq)
    (p_D : ℝ) : ∑ ξ_j : Fq, ∑ ζ_j : Fq, depolarizingFieldPairPrior pb p_D ξ_j ζ_j = 1 := by
  simp_rw [depolarizingFieldPairPrior_def]
  have hV : ∀ ξ_j : Fq,
      (∑ ζ_j : Fq, depolarizingSegProb p_D (coordVecW pb ξ_j) (coordVecV pb ζ_j)) =
        ∑ z_j : Fin pb.dim → ZMod 2, depolarizingSegProb p_D (coordVecW pb ξ_j) z_j := fun ξ_j ↦
    Equiv.sum_comp (coordVecV pb).toEquiv
      (fun z_j ↦ depolarizingSegProb p_D (coordVecW pb ξ_j) z_j)
  simp_rw [hV]
  exact (Equiv.sum_comp (coordVecW pb).toEquiv
    (fun x_j ↦ ∑ z_j : Fin pb.dim → ZMod 2, depolarizingSegProb p_D x_j z_j)).trans
    (sum_depolarizingSegProb p_D)

/-- Product prior $p(\underline{\xi}, \underline{\zeta}) = \prod_{j \in N} p(\xi_j, \zeta_j)$. -/
noncomputable def depolarizingFieldVecPrior [Fintype N] (pb : PowerBasis (ZMod 2) Fq) (p_D : ℝ)
    (ξ ζ : N → Fq) : ℝ := ∏ j : N, depolarizingFieldPairPrior pb p_D (ξ j) (ζ j)

lemma depolarizingFieldVecPrior_def [Fintype N] (pb : PowerBasis (ZMod 2) Fq) (p_D : ℝ)
    (ξ ζ : N → Fq) : depolarizingFieldVecPrior pb p_D ξ ζ =
      ∏ j : N, depolarizingFieldPairPrior pb p_D (ξ j) (ζ j) := by rfl

/-- Agreement between `depolarizingFieldVecPrior` and `depolarizingVecProb`. -/
theorem depolarizingFieldVecPrior_eq_depolarizingVecProb [Fintype N] (pb : PowerBasis (ZMod 2) Fq)
    (p_D : ℝ) (ξ ζ : N → Fq) : depolarizingFieldVecPrior pb p_D ξ ζ =
      depolarizingVecProb p_D (fun j ↦ coordVecW pb (ξ j)) (fun j ↦ coordVecV pb (ζ j)) := by
  rw [depolarizingFieldVecPrior_def, depolarizingVecProb_def]; rfl

/-- Nonnegativity of `depolarizingFieldVecPrior` for $0 \le p_D \le 1$. -/
theorem depolarizingFieldVecPrior_nonneg [Fintype N] (pb : PowerBasis (ZMod 2) Fq) {p_D : ℝ}
    (hp0 : 0 ≤ p_D) (hp1 : p_D ≤ 1) (ξ ζ : N → Fq) : 0 ≤ depolarizingFieldVecPrior pb p_D ξ ζ :=
  Finset.prod_nonneg fun j _ ↦ depolarizingFieldPairPrior_nonneg pb hp0 hp1 (ξ j) (ζ j)

/-- Normalization $\sum_{\underline{\xi}, \underline{\zeta} \in \mathbb{F}_q^N}
p(\underline{\xi}, \underline{\zeta}) = 1$. -/
@[simp] theorem sum_depolarizingFieldVecPrior [Fintype Fq] [Fintype N] [DecidableEq N]
    (pb : PowerBasis (ZMod 2) Fq) (p_D : ℝ) :
    ∑ ξ : N → Fq, ∑ ζ : N → Fq, depolarizingFieldVecPrior pb p_D ξ ζ = 1 := by
  simp_rw [depolarizingFieldVecPrior_def]
  exact sum_prod_pair_eq_one (fun _ ξ_j ζ_j ↦ depolarizingFieldPairPrior pb p_D ξ_j ζ_j)
    fun _ ↦ sum_depolarizingFieldPairPrior pb p_D
end FieldPriors

section FieldPosterior
variable {Fq M N : Type*} [Field Fq] [Algebra (ZMod 2) Fq] [DecidableEq Fq]
  [Fintype M] [Fintype N]

/-- Unnormalized binary-to-$\mathbb{F}_q$ posterior factorization (`\eqref{022413_12May25}`). -/
theorem depolarizingField_unnormalized_posterior_factorization (pb : PowerBasis (ZMod 2) Fq)
    (H_Γ H_Δ : Matrix M N Fq) (p_D : ℝ) (σ τ : M → Fq) (ξ ζ : N → Fq) :
    (if (expandCompanionZ pb H_Δ).mulVec (expandVecW pb N ξ) = expandVecW pb M σ
        then (1 : ℝ) else 0) *
      (if (expandCompanionX pb H_Γ).mulVec (expandVecV pb N ζ) = expandVecV pb M τ
        then (1 : ℝ) else 0) *
      depolarizingVecProb p_D (fun j ↦ coordVecW pb (ξ j)) (fun j ↦ coordVecV pb (ζ j)) =
    (∏ i : M, if ∑ j : N, H_Δ i j * ξ j = σ i then (1 : ℝ) else 0) *
      (∏ i : M, if ∑ j : N, H_Γ i j * ζ j = τ i then (1 : ℝ) else 0) *
      (∏ j : N, depolarizingFieldPairPrior pb p_D (ξ j) (ζ j)) := by
  have hZ : ((expandCompanionZ pb H_Δ).mulVec (expandVecW pb N ξ) = expandVecW pb M σ) ↔
      (∀ i : M, ∑ j : N, H_Δ i j * ξ j = σ i) := by
    rw [expandCompanionZ_mulVec_expandVecW_eq_iff, funext_iff]; rfl
  have hX : ((expandCompanionX pb H_Γ).mulVec (expandVecV pb N ζ) = expandVecV pb M τ) ↔
      (∀ i : M, ∑ j : N, H_Γ i j * ζ j = τ i) := by
    rw [expandCompanionX_mulVec_expandVecV_eq_iff, funext_iff]; rfl
  rw [if_congr hZ rfl rfl, if_congr hX rfl rfl, ite_forall_eq_prod_ite, ite_forall_eq_prod_ite,
    ← depolarizingFieldVecPrior_eq_depolarizingVecProb, depolarizingFieldVecPrior_def]

private lemma unnormalized_field_eq_factor_prod (pb : PowerBasis (ZMod 2) Fq)
    (H_Γ H_Δ : Matrix M N Fq) (p_D : ℝ) (σ τ : M → Fq) (ξ ζ : N → Fq) :
    (if H_Δ.mulVec ξ = σ then (1 : ℝ) else 0) *
        (if H_Γ.mulVec ζ = τ then (1 : ℝ) else 0) * depolarizingFieldVecPrior pb p_D ξ ζ =
      (∏ i : M, if ∑ j : N, H_Δ i j * ξ j = σ i then (1 : ℝ) else 0) *
        (∏ i : M, if ∑ j : N, H_Γ i j * ζ j = τ i then (1 : ℝ) else 0) *
        (∏ j : N, depolarizingFieldPairPrior pb p_D (ξ j) (ζ j)) := by
  have hΔ : (H_Δ.mulVec ξ = σ) ↔ (∀ i : M, ∑ j : N, H_Δ i j * ξ j = σ i) := funext_iff
  have hΓ : (H_Γ.mulVec ζ = τ) ↔ (∀ i : M, ∑ j : N, H_Γ i j * ζ j = τ i) := funext_iff
  rw [if_congr hΔ rfl rfl, if_congr hΓ rfl rfl, ite_forall_eq_prod_ite, ite_forall_eq_prod_ite,
    depolarizingFieldVecPrior_def]

private lemma unnormalized_companion_block_eq_field (pb : PowerBasis (ZMod 2) Fq)
    (H_Γ H_Δ : Matrix M N Fq) (p_D : ℝ) (σ τ : M → Fq) (ξ ζ : N → Fq) :
    (if ∀ i : M, ∑ j : N, (companionTransposeRep pb (H_Δ i j)).mulVec (coordVecW pb (ξ j)) =
        coordVecW pb (σ i) then (1 : ℝ) else 0) *
      (if ∀ i : M, ∑ j : N, (companionRep pb (H_Γ i j)).mulVec (coordVecV pb (ζ j)) =
        coordVecV pb (τ i) then (1 : ℝ) else 0) *
      depolarizingVecProb p_D (fun j ↦ coordVecW pb (ξ j)) (fun j ↦ coordVecV pb (ζ j)) =
    (if H_Δ.mulVec ξ = σ then (1 : ℝ) else 0) *
      (if H_Γ.mulVec ζ = τ then (1 : ℝ) else 0) * depolarizingFieldVecPrior pb p_D ξ ζ := by
  have hΔ : (∀ i : M, ∑ j : N, (companionTransposeRep pb (H_Δ i j)).mulVec (coordVecW pb (ξ j)) =
      coordVecW pb (σ i)) ↔ H_Δ.mulVec ξ = σ := by
    simp_rw [← sum_mul_eq_iff_sum_companionTransposeRep_mulVec_coordVecW pb (H_Δ _) ξ (σ _)]
    exact funext_iff.symm
  have hΓ : (∀ i : M, ∑ j : N, (companionRep pb (H_Γ i j)).mulVec (coordVecV pb (ζ j)) =
      coordVecV pb (τ i)) ↔ H_Γ.mulVec ζ = τ := by
    simp_rw [← sum_mul_eq_iff_sum_companionRep_mulVec_coordVecV pb (H_Γ _) ζ (τ _)]
    exact funext_iff.symm
  rw [if_congr hΔ rfl rfl, if_congr hΓ rfl rfl, ← depolarizingFieldVecPrior_eq_depolarizingVecProb]

section FintypeFieldPosterior
variable [Fintype Fq] (pb : PowerBasis (ZMod 2) Fq) (H_Γ H_Δ : Matrix M N Fq)
  (p_D : ℝ) (σ τ : M → Fq)

/-- Marginal $\mathbb{F}_q$ syndrome probability $p(\underline{\sigma}, \underline{\tau})$. -/
noncomputable def depolarizingFieldSyndromeMarginal : ℝ := by
  classical
  exact ∑ ξ : N → Fq, ∑ ζ : N → Fq,
    (if H_Δ.mulVec ξ = σ then (1 : ℝ) else 0) *
      (if H_Γ.mulVec ζ = τ then (1 : ℝ) else 0) * depolarizingFieldVecPrior pb p_D ξ ζ

lemma depolarizingFieldSyndromeMarginal_def [DecidableEq N] :
    depolarizingFieldSyndromeMarginal pb H_Γ H_Δ p_D σ τ =
      ∑ ξ : N → Fq, ∑ ζ : N → Fq,
        (if H_Δ.mulVec ξ = σ then (1 : ℝ) else 0) *
          (if H_Γ.mulVec ζ = τ then (1 : ℝ) else 0) * depolarizingFieldVecPrior pb p_D ξ ζ := by
  unfold depolarizingFieldSyndromeMarginal; congr!

/-- Conditional $\mathbb{F}_q$ posterior probability $p(\underline{\xi}, \underline{\zeta} \mid
\underline{\sigma}, \underline{\tau})$. -/
noncomputable def depolarizingFieldPosterior (ξ ζ : N → Fq) : ℝ :=
  ((if H_Δ.mulVec ξ = σ then (1 : ℝ) else 0) * (if H_Γ.mulVec ζ = τ then (1 : ℝ) else 0) *
      depolarizingFieldVecPrior pb p_D ξ ζ) / depolarizingFieldSyndromeMarginal pb H_Γ H_Δ p_D σ τ

lemma depolarizingFieldPosterior_def (ξ ζ : N → Fq) :
    depolarizingFieldPosterior pb H_Γ H_Δ p_D σ τ ξ ζ =
      ((if H_Δ.mulVec ξ = σ then (1 : ℝ) else 0) * (if H_Γ.mulVec ζ = τ then (1 : ℝ) else 0) *
          depolarizingFieldVecPrior pb p_D ξ ζ) /
        depolarizingFieldSyndromeMarginal pb H_Γ H_Δ p_D σ τ := by rfl

/-- Exact marginal bridge: the block-binary syndrome marginal on
$(A(\gamma_{ij}), A^\top(\delta_{ij}))$ equals `depolarizingFieldSyndromeMarginal` under
$s_i = \underline{w}(\sigma_i)$ and $t_i = \underline{v}(\tau_i)$. -/
theorem depolarizingSyndromeMarginal_companion_eq :
    depolarizingSyndromeMarginal
      (fun i j ↦ companionRep pb (H_Γ i j))
      (fun i j ↦ companionTransposeRep pb (H_Δ i j))
      p_D (fun i ↦ coordVecW pb (σ i)) (fun i ↦ coordVecV pb (τ i)) =
    depolarizingFieldSyndromeMarginal pb H_Γ H_Δ p_D σ τ := by
  classical
  rw [depolarizingSyndromeMarginal_def, depolarizingFieldSyndromeMarginal_def]
  let eW : (N → Fq) ≃ (N → Fin pb.dim → ZMod 2) :=
    Equiv.piCongrRight fun _ ↦ (coordVecW pb).toEquiv
  let eV : (N → Fq) ≃ (N → Fin pb.dim → ZMod 2) :=
    Equiv.piCongrRight fun _ ↦ (coordVecV pb).toEquiv
  rw [← Equiv.sum_comp eW]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [← Equiv.sum_comp eV]
  exact Finset.sum_congr rfl fun ζ _ ↦ unnormalized_companion_block_eq_field pb H_Γ H_Δ p_D σ τ ξ ζ

/-- Exact normalized posterior bridge (`\eqref{233428_11May25}`): the block-binary conditional
posterior on $(A(\gamma_{ij}), A^\top(\delta_{ij}))$ equals `depolarizingFieldPosterior` under
$x_j = \underline{w}(\xi_j)$, $z_j = \underline{v}(\zeta_j)$, $s_i = \underline{w}(\sigma_i)$, and
$t_i = \underline{v}(\tau_i)$. -/
theorem depolarizingPosterior_companion_eq (ξ ζ : N → Fq) :
    depolarizingPosterior
      (fun i j ↦ companionRep pb (H_Γ i j))
      (fun i j ↦ companionTransposeRep pb (H_Δ i j))
      p_D (fun i ↦ coordVecW pb (σ i)) (fun i ↦ coordVecV pb (τ i))
      (fun j ↦ coordVecW pb (ξ j)) (fun j ↦ coordVecV pb (ζ j)) =
    depolarizingFieldPosterior pb H_Γ H_Δ p_D σ τ ξ ζ := by
  rw [depolarizingPosterior_def, depolarizingFieldPosterior_def,
    depolarizingSyndromeMarginal_companion_eq,
    unnormalized_companion_block_eq_field pb H_Γ H_Δ p_D σ τ ξ ζ]

/-- Conditional $\mathbb{F}_q$ factor-graph posterior factorization (`\eqref{233428_11May25}`) and
normalization when $Z = p(\underline{\sigma}, \underline{\tau}) > 0$. -/
theorem depolarizingField_posterior_factorization [DecidableEq N]
    (hZ : 0 < depolarizingFieldSyndromeMarginal pb H_Γ H_Δ p_D σ τ) :
    (∀ ξ ζ : N → Fq, depolarizingFieldPosterior pb H_Γ H_Δ p_D σ τ ξ ζ =
      (depolarizingFieldSyndromeMarginal pb H_Γ H_Δ p_D σ τ)⁻¹ *
        ((∏ i : M, if ∑ j : N, H_Δ i j * ξ j = σ i then (1 : ℝ) else 0) *
          (∏ i : M, if ∑ j : N, H_Γ i j * ζ j = τ i then (1 : ℝ) else 0) *
          (∏ j : N, depolarizingFieldPairPrior pb p_D (ξ j) (ζ j)))) ∧
    (∑ ξ : N → Fq, ∑ ζ : N → Fq, depolarizingFieldPosterior pb H_Γ H_Δ p_D σ τ ξ ζ = 1) ∧
    (∑ p : (N → Fq) × (N → Fq), depolarizingFieldPosterior pb H_Γ H_Δ p_D σ τ p.1 p.2 = 1) := by
  have hsum : ∑ ξ : N → Fq, ∑ ζ : N → Fq,
      depolarizingFieldPosterior pb H_Γ H_Δ p_D σ τ ξ ζ = 1 := by
    simp_rw [depolarizingFieldPosterior_def, div_eq_mul_inv, ← Finset.sum_mul,
      ← depolarizingFieldSyndromeMarginal_def]; exact mul_inv_cancel₀ hZ.ne'
  refine ⟨fun ξ ζ ↦ ?_, hsum, by rw [Fintype.sum_prod_type]; exact hsum⟩
  rw [depolarizingFieldPosterior_def, div_eq_inv_mul,
    unnormalized_field_eq_factor_prod pb H_Γ H_Δ p_D σ τ ξ ζ]
end FintypeFieldPosterior
end FieldPosterior

end Papers.arxiv_2506_15636
